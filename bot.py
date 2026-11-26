import asyncio
import html
import json
import logging
import math
import os
import re
import shutil
import subprocess
import tempfile
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import parse_qs, urlparse

import yt_dlp
from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.client.telegram import TelegramAPIServer
from aiogram.exceptions import TelegramAPIError
from aiogram.filters import CommandStart
from aiogram.filters.callback_data import CallbackData
from aiogram.types import (
    CallbackQuery,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
)
from aiogram.utils.keyboard import InlineKeyboardBuilder
from yt_dlp.utils import DownloadError


# Максимальный размер одного отправляемого файла — около 1.95 ГБ.
MAX_FILE_SIZE = 1_950_000_000

# Целевой размер части. Оставлен запас для VBR-видео.
TARGET_PART_SIZE = 1_650_000_000

# На диске 10 ГБ нельзя безопасно обрабатывать исходники произвольного размера.
# Во время склейки/нарезки временно могут существовать почти две копии файла.
MAX_SOURCE_SIZE = 4_250_000_000
MIN_FREE_DISK_SPACE = 300_000_000

# Всего до 10 задач: проверяются, стоят в очереди или выполняются.
MAX_USERS = 100

# Одновременно можно получать метаданные максимум для двух запросов.
METADATA_REQUESTS = 2

# Ограничение скачивания: 2 МБ/с ≈ 16 Мбит/с.
# Можно увеличить, но на слабом VPS лучше не упираться в канал и диск.
DOWNLOAD_RATE_LIMIT = 2_000_000

# Значения для приблизительного расчёта времени.
ESTIMATED_DOWNLOAD_SPEED = 1_600_000
ESTIMATED_UPLOAD_SPEED = 4_000_000

DEFAULT_BOT_API_URL = "http://127.0.0.1:8081"
WORK_ROOT = Path(os.getenv("WORK_DIR", tempfile.gettempdir()))
WORK_ROOT.mkdir(parents=True, exist_ok=True)

YOUTUBE_VIDEO_ID_PATTERN = re.compile(r"^[A-Za-z0-9_-]{11}$")
MEDIA_SUFFIXES = {
    ".mp4", ".mkv", ".webm", ".mov", ".flv", ".ts",
    ".mp3", ".m4a", ".aac", ".ogg", ".opus", ".wav",
}

router = Router()


class UserFacingError(RuntimeError):
    """Ошибка, текст которой можно безопасно показать пользователю."""


class VideoChoiceCallback(CallbackData, prefix="yt"):
    video_id: str
    action: str  # audio, best, cancel или высота видео: 360, 720, 2160 и т.д.


@dataclass(frozen=True)
class SelectionEstimate:
    title: str
    download_size: int | None
    output_size: int | None
    seconds: int | None


@dataclass(eq=False)
class DownloadJob:
    user_id: int
    chat_id: int
    message_id: int
    video_id: str
    action: str
    title: str
    estimated_size: int | None
    eta: int | None

    @property
    def url(self) -> str:
        return f"https://youtu.be/{self.video_id}"


# Тяжёлые операции выполняет только один worker.
jobs_queue: asyncio.Queue[DownloadJob] = asyncio.Queue()
waiting_jobs: list[DownloadJob] = []
active_job: DownloadJob | None = None

# Пользователь не может поставить несколько задач одновременно.
busy_users: set[int] = set()
metadata_semaphore = asyncio.Semaphore(METADATA_REQUESTS)


def normalize_youtube_url(value: str) -> tuple[str | None, str | None]:
    """Извлекает video_id и формирует каноническую ссылку."""
    try:
        parsed = urlparse(value.strip())
        if parsed.scheme.lower() != "https":
            return None, None

        host = (parsed.hostname or "").lower().rstrip(".")
        video_id = ""

        if host == "youtu.be":
            parts = [part for part in parsed.path.split("/") if part]
            if len(parts) == 1:
                video_id = parts[0]

        
        elif host == "youtube.com" or host.endswith(".youtube.com"):
            path = parsed.path.rstrip("/")

            if path == "/watch":
                video_id = parse_qs(parsed.query).get("v", [""])[0]
            else:
                parts = [part for part in path.split("/") if part]
                if (
                    len(parts) == 2
                    and parts[0] in {"shorts", "embed", "live"}
                ):
                    video_id = parts[1]

        if not YOUTUBE_VIDEO_ID_PATTERN.fullmatch(video_id):
            return None, None

        return video_id, f"https://youtu.be/{video_id}"

    except (TypeError, ValueError):
        return None, None


def base_ydl_options() -> dict:
    return {
        "noplaylist": True,
        "quiet": True,
        "no_warnings": True,
        "cachedir": False,
        "socket_timeout": 30,
        "retries": 4,
        "fragment_retries": 4,
        "concurrent_fragment_downloads": 1,
    }


def build_format_selector(action: str) -> str:
    if action == "audio":
        return "bestaudio/best"

    if action == "best":
        return "bestvideo+bestaudio/best"

    height = int(action)
    return (
        f"bestvideo[height<={height}][ext=mp4]+bestaudio[ext=m4a]/"
        f"bestvideo[height<={height}]+bestaudio/"
        f"best[height<={height}]/best"
    )


def is_high_quality(action: str) -> bool:
    return action == "best" or (
        action.isdigit() and int(action) > 1080
    )


def quality_label(action: str) -> str:
    if action == "audio":
        return "аудио MP3, 192 кбит/с"
    if action == "best":
        return "максимальное доступное качество"
    return f"видео до {action}p"


def get_video_info(url: str) -> dict:
    with yt_dlp.YoutubeDL(base_ydl_options()) as ydl:
        return ydl.extract_info(url, download=False)


def build_resolution_keyboard(
    video_id: str,
    formats: list[dict],
) -> InlineKeyboardMarkup:
    builder = InlineKeyboardBuilder()
    heights: set[int] = set()

    for media_format in formats:
        height = media_format.get("height")
        video_codec = media_format.get("vcodec", "none")

        if (
            isinstance(height, int)
            and height > 0
            and video_codec != "none"
        ):
            heights.add(height)

    quality_names = {
        1080: "1080p Full HD",
        1440: "1440p 2K",
        2160: "2160p 4K",
        4320: "4320p 8K",
    }

    for height in sorted(heights):
        builder.button(
            text=f"🎬 {quality_names.get(height, f'{height}p')}",
            callback_data=VideoChoiceCallback(
                video_id=video_id,
                action=str(height),
            ),
        )

    builder.adjust(3)

    builder.row(
        InlineKeyboardButton(
            text="🏆 Максимальное качество",
            callback_data=VideoChoiceCallback(
                video_id=video_id,
                action="best",
            ).pack(),
        )
    )
    builder.row(
        InlineKeyboardButton(
            text="🎵 Только аудио MP3",
            callback_data=VideoChoiceCallback(
                video_id=video_id,
                action="audio",
            ).pack(),
        )
    )
    builder.row(
        InlineKeyboardButton(
            text="❌ Отмена",
            callback_data=VideoChoiceCallback(
                video_id=video_id,
                action="cancel",
            ).pack(),
        )
    )

    return builder.as_markup()


def estimate_format_size(
    media_format: dict,
    default_duration: float,
) -> int | None:
    filesize = (
        media_format.get("filesize")
        or media_format.get("filesize_approx")
    )
    if filesize:
        return int(filesize)

    duration = float(
        media_format.get("duration")
        or default_duration
        or 0
    )
    if duration <= 0:
        return None

    bitrate_kbps = media_format.get("tbr")
    if not bitrate_kbps:
        bitrate_kbps = (
            float(media_format.get("vbr") or 0)
            + float(media_format.get("abr") or 0)
        )

    if not bitrate_kbps:
        return None

    return int(float(bitrate_kbps) * 1000 / 8 * duration)


def fallback_download_size(
    action: str,
    duration: float,
) -> int | None:
    """Грубая оценка, если YouTube не сообщил размер и битрейт."""
    if duration <= 0:
        return None

    if action == "audio":
        bitrate = 160_000
    else:
        height = 4320 if action == "best" else int(action)

        if height <= 360:
            bitrate = 1_000_000
        elif height <= 480:
            bitrate = 1_800_000
        elif height <= 720:
            bitrate = 3_500_000
        elif height <= 1080:
            bitrate = 7_000_000
        elif height <= 1440:
            bitrate = 14_000_000
        elif height <= 2160:
            bitrate = 30_000_000
        else:
            bitrate = 50_000_000

    return int(duration * bitrate / 8)
free_space = shutil.disk_usage(WORK_ROOT).free

def probe_selection(url: str, action: str) -> SelectionEstimate:
    """
    Проверяет выбранный формат и оценивает объём/время без скачивания.
    """
    options = base_ydl_options()
    options["format"] = build_format_selector(action)
    WORK_ROOT = Path(os.getenv("WORK_DIR", tempfile.gettempdir()))	
    free_space = shutil.disk_usage(WORK_ROOT).free	

    with yt_dlp.YoutubeDL(options) as ydl:
        info = ydl.extract_info(url, download=False)

    if info.get("is_live"):
        raise UserFacingError("Прямые трансляции не поддерживаются.")

    title = str(info.get("title") or "YouTube Media")
    duration = float(info.get("duration") or 0)

    selected_formats = info.get("requested_formats") or [info]
    sizes = [
        estimate_format_size(media_format, duration)
        for media_format in selected_formats
    ]


    if sizes and all(size is not None for size in sizes):
        download_size = sum(sizes)
    else:
        download_size = fallback_download_size(action, duration)

    if action == "audio" and duration > 0:
        # MP3 192 кбит/с плюс небольшой запас на метаданные.
        output_size = int(duration * 192_000 / 8 * 1.03)
    else:
        output_size = download_size

    if download_size is None:
        download_size = output_size
    if output_size is None:
        output_size = download_size

    if (
        download_size is not None
        and download_size > free_space * 0.5
    ) or (
        output_size is not None
        and output_size > MAX_SOURCE_SIZE
    ):
        raise UserFacingError(
            "По предварительной оценке файл слишком большой для диска VPS. "
            f"Выберите качество ниже. Текущий предел: "
            f"{MAX_SOURCE_SIZE / 1_000_000_000:.1f} ГБ."
        )

    seconds = None
    if download_size and output_size:
        seconds_float = (
            20
            + download_size / ESTIMATED_DOWNLOAD_SPEED
            + output_size / ESTIMATED_UPLOAD_SPEED
        )

        if action == "audio" and duration > 0:
            # Запас на перекодирование MP3 одним потоком.
            seconds_float += duration / 15

        if output_size > MAX_FILE_SIZE:
            # Примерное время нарезки без перекодирования.
            seconds_float += output_size / 80_000_000

        seconds = max(30, int(seconds_float))

    return SelectionEstimate(
        title=title,
        download_size=download_size,
        output_size=output_size,
        seconds=seconds,
    )


def format_size(size: int | None) -> str:
    if size is None:
        return "не удалось оценить"
    if size >= 1_000_000_000:
        return f"≈ {size / 1_000_000_000:.2f} ГБ"
    return f"≈ {size / 1_000_000:.0f} МБ"


def format_duration(seconds: int) -> str:
    if seconds < 90:
        return f"{seconds} сек."

    minutes = max(1, round(seconds / 60))
    if minutes < 60:
        return f"{minutes} мин."

    hours, remaining_minutes = divmod(minutes, 60)
    if remaining_minutes:
        return f"{hours} ч. {remaining_minutes} мин."
    return f"{hours} ч."


def eta_text(seconds: int | None) -> str:
    if seconds is None:
        return "точную оценку дать нельзя"
    return f"≈ {format_duration(seconds)}"


def get_media_duration(file_path: Path) -> float:
    command = [
        "ffprobe",
        "-v", "error",
        "-show_entries", "format=duration",
        "-of", "json",
        str(file_path),
    ]

    try:
        result = subprocess.run(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=60,
        )
        if result.returncode != 0:
            return 0.0

        data = json.loads(result.stdout)
        return float(data.get("format", {}).get("duration") or 0)

    except (
        subprocess.TimeoutExpired,
        json.JSONDecodeError,
        TypeError,
        ValueError,
    ):
        return 0.0


def split_media(file_path: Path, output_dir: Path) -> list[Path]:
    """Нарезает файл без перекодирования."""
    file_size = file_path.stat().st_size
    duration = get_media_duration(file_path)

    if duration <= 0:
        raise UserFacingError(
            "Не удалось определить длительность файла для нарезки."
        )

    parts_count = math.ceil(file_size / TARGET_PART_SIZE)
    segment_duration = duration / parts_count
    extension = file_path.suffix
    output_files: list[Path] = []

    for index in range(parts_count):
        start_time = index * segment_duration
        part_name = (
            f"{file_path.stem}_part{index + 1:02d}{extension}"
        )
        output_path = output_dir / part_name

        command = [
            "ffmpeg",
            "-y",
            "-ss", str(start_time),
            "-i", str(file_path),
            "-t", str(segment_duration),
            "-map", "0",
            "-c", "copy",
            "-avoid_negative_ts", "make_zero",
            "-threads", "1",
            str(output_path),
        ]

        result = subprocess.run(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=1800,
        )

        if result.returncode != 0 or not output_path.exists():
            error_text = result.stderr.decode(
                "utf-8",
                errors="ignore",
            )[-2000:]
            raise RuntimeError(
                f"Ошибка FFmpeg при нарезке: {error_text}"
            )

        part_size = output_path.stat().st_size
        if part_size <= 0:
            raise RuntimeError("FFmpeg создал пустую часть файла.")

        if part_size > MAX_FILE_SIZE:
            raise UserFacingError(
                "Из-за неравномерного битрейта одна из частей получилась "
                "больше лимита Telegram. Попробуйте качество ниже."
            )

        output_files.append(output_path)

    return output_files


def download_selected(
    url: str,
    action: str,
    work_dir: Path,
) -> tuple[Path, str, bool]:
    is_audio = action == "audio"
    next_disk_check = 0

    def progress_hook(progress: dict) -> None:
        nonlocal next_disk_check

        if progress.get("status") not in {"downloading", "finished"}:
            return

        downloaded = int(progress.get("downloaded_bytes") or 0)
        total = int(
            progress.get("total_bytes")
            or progress.get("total_bytes_estimate")
            or 0
        )

        if downloaded > MAX_SOURCE_SIZE or total > MAX_SOURCE_SIZE:
            raise UserFacingError(
                "Файл превысил допустимый размер для этого VPS."
            )

        # statvfs не вызывается на каждый небольшой сетевой блок.
        if downloaded >= next_disk_check:
            next_disk_check = downloaded + 64_000_000
            free_space = shutil.disk_usage(work_dir).free

            if free_space < MIN_FREE_DISK_SPACE:
                raise UserFacingError(
                    "Загрузка остановлена: на диске заканчивается место."
                )

    options = base_ydl_options()
    options.update({
        "outtmpl": str(work_dir / "%(id)s.%(ext)s"),
        "format": build_format_selector(action),
        "ratelimit": DOWNLOAD_RATE_LIMIT,
        "max_filesize": MAX_SOURCE_SIZE,
        "progress_hooks": [progress_hook],
    })

    if is_audio:
        options.update({
            "postprocessors": [{
                "key": "FFmpegExtractAudio",
                "preferredcodec": "mp3",
                "preferredquality": "192",
            }],
            # Не создаём лишнюю нагрузку на единственное ядро.
            "postprocessor_args": ["-threads", "1"],
        })
    else:
        # Для 2K/4K/8K MKV поддерживает больше комбинаций кодеков.
        # Перекодирование не выполняется.
        options["merge_output_format"] = (
            "mkv" if is_high_quality(action) else "mp4"
        )

    with yt_dlp.YoutubeDL(options) as ydl:
        info = ydl.extract_info(url, download=True)

    files = [
        path
        for path in work_dir.iterdir()
        if path.is_file()
        and path.suffix.lower() in MEDIA_SUFFIXES
    ]

    if not files:
        raise RuntimeError("yt-dlp не создал медиафайл.")

    file_path = max(files, key=lambda path: path.stat().st_size)
    file_size = file_path.stat().st_size

    if file_size <= 0:
        raise RuntimeError("Скачанный файл пуст.")

    if file_size > MAX_SOURCE_SIZE:
        raise UserFacingError(
            "Итоговый файл превысил допустимый размер для VPS."
        )

    title = str(info.get("title") or "YouTube Media")
    return file_path, title, is_audio


def process_and_prepare_files(
    url: str,
    action: str,
    work_dir: Path,
) -> tuple[list[Path], str, bool]:
    file_path, title, is_audio = download_selected(
        url,
        action,
        work_dir,
    )

    if file_path.stat().st_size <= MAX_FILE_SIZE:
        return [file_path], title, is_audio

    file_size = file_path.stat().st_size
    free_space = shutil.disk_usage(work_dir).free

    if free_space < file_size + MIN_FREE_DISK_SPACE:
        raise UserFacingError(
            "Недостаточно свободного места для безопасной нарезки файла."
        )

    parts_dir = work_dir / "parts"
    parts_dir.mkdir(exist_ok=True)
    parts = split_media(file_path, parts_dir)

    # Исходник больше не нужен: освобождаем место до отправки частей.
    file_path.unlink(missing_ok=True)
    return parts, title, is_audio


async def set_job_text(
    bot: Bot,
    job: DownloadJob,
    text: str,
) -> None:
    with suppress(TelegramAPIError):
        await bot.edit_message_text(
            chat_id=job.chat_id,
            message_id=job.message_id,
            text=text,
            parse_mode="HTML",
        )


async def refresh_queue_positions(bot: Bot) -> None:
    """Обновляет позиции после начала или завершения задачи."""
    active_count = 1 if active_job is not None else 0

    for index, job in enumerate(list(waiting_jobs)):
        ahead = active_count + index
        position = ahead + 1

        await set_job_text(
            bot,
            job,
            "⏳ <b>Ваша задача в очереди</b>\n\n"
            f"Позиция: <b>{position}</b>\n"
            f"Задач перед вами: <b>{ahead}</b>\n"
            f"Время после начала загрузки: {eta_text(job.eta)}\n\n"
            "Тяжёлые задачи выполняются по одной, чтобы не переполнить "
            "память и диск сервера.",
        )


async def download_worker(bot: Bot) -> None:
    global active_job

    while True:
        job = await jobs_queue.get()

        if job in waiting_jobs:
            waiting_jobs.remove(job)

        active_job = job
        await refresh_queue_positions(bot)

        try:
            await set_job_text(
                bot,
                job,
                f"🚀 <b>Начинаю загрузку</b>\n\n"
                f"{html.escape(job.title)}\n"
                f"Режим: {html.escape(quality_label(job.action))}\n"
                f"Ориентировочный размер: "
                f"{format_size(job.estimated_size)}\n"
                f"Ориентировочное время: {eta_text(job.eta)}\n\n"
                "Оценка включает скачивание, обработку и отправку, "
                "но фактическое время может отличаться.",
            )

            with tempfile.TemporaryDirectory(
                prefix="yt_dl_",
                dir=WORK_ROOT,
            ) as temporary_directory:
                files_to_send, title, is_audio = await asyncio.to_thread(
                    process_and_prepare_files,
                    job.url,
                    job.action,
                    Path(temporary_directory),
                )

                total_files = len(files_to_send)

                for index, file_path in enumerate(
                    files_to_send,
                    start=1,
                ):
                    size_mb = file_path.stat().st_size / 1_000_000

                    if total_files > 1:
                        part_suffix = f" [Часть {index}/{total_files}]"
                        status_text = (
                            f"📤 Отправляю часть {index} из {total_files} "
                            f"({size_mb:.1f} МБ)..."
                        )
                    else:
                        part_suffix = ""
                        status_text = (
                            f"📤 Отправляю файл ({size_mb:.1f} МБ)..."
                        )

                    await set_job_text(bot, job, status_text)

                    send_as_document = (
                        not is_audio
                        and (
                            is_high_quality(job.action)
                            or file_path.suffix.lower() != ".mp4"
                        )
                    )

                    if is_audio:
                        chat_action = "upload_voice"
                    elif send_as_document:
                        chat_action = "upload_document"
                    else:
                        chat_action = "upload_video"

                    with suppress(TelegramAPIError):
                        await bot.send_chat_action(
                            chat_id=job.chat_id,
                            action=chat_action,
                        )

                    input_file = FSInputFile(file_path)

                    if is_audio:
                        audio_title = (
                            title
                            if total_files == 1
                            else f"{index}/{total_files} — {title}"
                        )
                        await bot.send_audio(
                            chat_id=job.chat_id,
                            audio=input_file,
                            title=audio_title[:64],
                            caption=(
                                f"🎵 {title[:700]}{part_suffix}"
                            ),
                        )

                    elif send_as_document:
                        await bot.send_document(
                            chat_id=job.chat_id,
                            document=input_file,
                            caption=(
                                f"🎬 {title[:700]}\n"
                                f"Качество: {quality_label(job.action)}"
                                f"{part_suffix}"
                            ),
                        )

                    else:
                        await bot.send_video(
                            chat_id=job.chat_id,
                            video=input_file,
                            caption=(
                                f"🎬 {title[:700]}\n"
                                f"Качество: {quality_label(job.action)}"
                                f"{part_suffix}"
                            ),
                            supports_streaming=True,
                        )

            await set_job_text(
                bot,
                job,
                f"✅ <b>Готово</b>\n\n{html.escape(title)}",
            )

        except UserFacingError as error:
            await set_job_text(
                bot,
                job,
                f"❌ {html.escape(str(error))}",
            )

        except DownloadError as error:
            logging.warning("Ошибка yt-dlp: %s", error)
            await set_job_text(
                bot,
                job,
                "❌ Не удалось скачать выбранный формат. "
                "Возможно, видео недоступно или YouTube временно "
                "отклонил запрос.",
            )

        except Exception:
            logging.exception("Ошибка обработки задачи")
            await set_job_text(
                bot,
                job,
                "❌ Произошла ошибка при скачивании, обработке "
                "или отправке файла.",
            )

        finally:
            active_job = None
            busy_users.discard(job.user_id)
            jobs_queue.task_done()
            await refresh_queue_positions(bot)


@router.message(CommandStart())
async def start_handler(message: Message) -> None:
    await message.answer(
        "Пришлите ссылку на YouTube.\n\n"
        "Можно выбрать доступное разрешение, максимальное качество "
        "или только аудио MP3.\n\n"
        "На сервере одновременно выполняется одна тяжёлая загрузка. "
        "Остальные задачи ставятся в FIFO-очередь — бот сообщит вашу "
        "позицию и примерное время обработки.\n\n"
        "Файлы больше 1.95 ГБ автоматически нарезаются на части."
    )


@router.message(F.text)
async def youtube_link_handler(message: Message) -> None:
    video_id, url = normalize_youtube_url(message.text)

    if not video_id or not url:
        await message.answer(
            "Нужна корректная HTTPS-ссылка на YouTube: "
            "youtube.com/watch?v=..., youtu.be/... или Shorts."
        )
        return

    status = await message.answer(
        "🔍 Получаю информацию о видео..."
    )

    try:
        async with metadata_semaphore:
            info = await asyncio.to_thread(get_video_info, url)

        if info.get("is_live"):
            await status.edit_text(
                "Прямые трансляции не поддерживаются."
            )
            return

        formats = info.get("formats") or []
        title = str(info.get("title") or "Видео")
        keyboard = build_resolution_keyboard(video_id, formats)

        await status.edit_text(
            f"🎬 <b>{html.escape(title)}</b>\n\n"
            "Контент доступен. Выберите качество.\n"
            "Чем выше качество, тем больше файл и дольше загрузка.\n\n"
            "После выбора бот проверит формат и сообщит примерные "
            "размер и время.",
            parse_mode="HTML",
            reply_markup=keyboard,
        )

    except DownloadError as error:
        logging.warning("Ошибка метаданных yt-dlp: %s", error)
        await status.edit_text(
            "Не удалось получить информацию о видео. "
            "Возможно, оно ограничено или недоступно."
        )

    except Exception:
        logging.exception("Ошибка получения метаданных")
        await status.edit_text(
            "Произошла ошибка при обработке ссылки."
        )


@router.callback_query(VideoChoiceCallback.filter())
async def process_choice(
    callback: CallbackQuery,
    callback_data: VideoChoiceCallback,
) -> None:
    action = callback_data.action

    if action == "cancel":
        await callback.answer("Отменено")
        with suppress(TelegramAPIError):
            await callback.message.delete()
        return

    valid_action = (
        action in {"audio", "best"}
        or (
            action.isdigit()
            and 1 <= int(action) <= 10000
        )
    )
    if not valid_action:
        await callback.answer(
            "Неизвестный формат.",
            show_alert=True,
        )
        return

    user_id = callback.from_user.id

    if user_id in busy_users:
        await callback.answer(
            "У вас уже есть активная задача или задача в очереди.",
            show_alert=True,
        )
        return

    if len(busy_users) >= MAX_USERS:
        await callback.answer(
            "Сервер сейчас занят. Попробуйте позже.",
            show_alert=True,
        )
        with suppress(TelegramAPIError):
            await callback.message.edit_text(
                f"Сейчас уже обрабатывается или ожидает {MAX_USERS} задач. "
                "Попробуйте ещё раз позже."
            )
        return

    # Резервируем место до первого await, чтобы двойной клик не создал
    # две задачи.
    busy_users.add(user_id)

    try:
        await callback.answer("Проверяю выбранный формат...")

        await callback.message.edit_text(
            "🔍 Проверяю доступность формата и рассчитываю "
            "примерное время..."
        )

        url = f"https://youtu.be/{callback_data.video_id}"

        async with metadata_semaphore:
            estimate = await asyncio.to_thread(
                probe_selection,
                url,
                action,
            )

        job = DownloadJob(
            user_id=user_id,
            chat_id=callback.message.chat.id,
            message_id=callback.message.message_id,
            video_id=callback_data.video_id,
            action=action,
            title=estimate.title,
            estimated_size=(
                estimate.output_size or estimate.download_size
            ),
            eta=estimate.seconds,
        )

        ahead = (
            len(waiting_jobs)
            + (1 if active_job is not None else 0)
        )
        position = ahead + 1

        await set_job_text(
            callback.bot,
            job,
            "✅ <b>Контент и выбранный формат доступны</b>\n\n"
            f"{html.escape(estimate.title)}\n"
            f"Режим: {html.escape(quality_label(action))}\n"
            f"Ориентировочный размер: "
            f"{format_size(job.estimated_size)}\n"
            f"Время после начала загрузки: {eta_text(job.eta)}\n\n"
            f"Позиция в очереди: <b>{position}</b>\n"
            f"Задач перед вами: <b>{ahead}</b>\n\n"
            "Оценка времени не включает ожидание очереди.",
        )

        waiting_jobs.append(job)
        jobs_queue.put_nowait(job)

    except UserFacingError as error:
        busy_users.discard(user_id)
        with suppress(TelegramAPIError):
            await callback.message.edit_text(str(error))

    except DownloadError as error:
        busy_users.discard(user_id)
        logging.warning("Выбранный формат недоступен: %s", error)
        with suppress(TelegramAPIError):
            await callback.message.edit_text(
                "Выбранный формат недоступен. "
                "Попробуйте другое качество."
            )

    except Exception:
        busy_users.discard(user_id)
        logging.exception("Ошибка постановки задачи в очередь")
        with suppress(TelegramAPIError):
            await callback.message.edit_text(
                "Не удалось подготовить задачу. Попробуйте позже."
            )


async def main() -> None:
    token = os.getenv("BOT_TOKEN")
    if not token:
        raise RuntimeError("Не задана переменная BOT_TOKEN")

    api_url = os.getenv(
        "BOT_API_URL",
        DEFAULT_BOT_API_URL,
    ).rstrip("/")

    api_server = TelegramAPIServer.from_base(api_url)
    session = AiohttpSession(
        api=api_server,
        timeout=3600,
    )
    bot = Bot(token=token, session=session)

    dispatcher = Dispatcher()
    dispatcher.include_router(router)

    worker_task = asyncio.create_task(download_worker(bot))

    free_space = shutil.disk_usage(WORK_ROOT).free
    logging.info(
        "Свободно на рабочем диске: %.2f ГБ",
        free_space / 1_000_000_000,
    )

    try:
        logging.info("Бот запущен. Bot API: %s", api_url)
        await bot.delete_webhook(drop_pending_updates=False)
        await dispatcher.start_polling(
            bot,
            close_bot_session=False,
            allowed_updates=["message", "callback_query"],
        )
    finally:
        worker_task.cancel()
        with suppress(asyncio.CancelledError):
            await worker_task
        await bot.session.close()


if __name__ == "__main__":
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s | %(levelname)s | %(message)s",
    )
    asyncio.run(main())
