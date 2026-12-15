"""Ephemeral localhost PostgreSQL 19 cluster fixture for Codex Studio integration tests."""

from __future__ import annotations

import os
import socket
import subprocess
from collections.abc import Generator
from pathlib import Path
from uuid import uuid4

import pytest
from alembic import command
from alembic.config import Config as AlembicConfig
from sqlalchemy import Engine, create_engine, text

from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence import (
    PersistenceConfig,
    PostgresCorpusIngestRepository,
    PostgresStudioRepository,
    create_session_factory,
    create_studio_engine,
)

PG19_BIN_DIR = Path(os.environ.get("CODEX_STUDIO_PG_BIN", r"C:\Program Files\PostgreSQL\19\bin"))
ALEMBIC_INI_PATH = Path(__file__).resolve().parents[2] / "alembic.ini"


def _find_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return int(sock.getsockname()[1])


def _run_pg_cmd(exe_name: str, args: list[str]) -> subprocess.CompletedProcess[str]:
    exe_path = PG19_BIN_DIR / exe_name
    if not exe_path.is_file():
        raise RuntimeError(f"Required PostgreSQL binary missing: {exe_path}")
    return subprocess.run(
        [str(exe_path), *args],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )


@pytest.fixture(scope="session")
def pg_database_url(tmp_path_factory: pytest.TempPathFactory) -> Generator[str, None, None]:
    """Start an isolated localhost PostgreSQL 19 instance, run Alembic head, and stop cleanly."""
    cluster_root = tmp_path_factory.mktemp("pg19_codex_studio")
    data_dir = cluster_root / "data"
    log_file = cluster_root / "postgres.log"
    port = _find_free_port()

    _run_pg_cmd(
        "initdb.exe",
        [
            "-D",
            str(data_dir),
            "-U",
            "postgres",
            "--auth=trust",
            "--encoding=UTF8",
            "--locale=C",
            "--no-sync",
        ],
    )

    conf_path = data_dir / "postgresql.conf"
    with conf_path.open("a", encoding="utf-8") as fh:
        fh.write(
            "\n"
            "listen_addresses = '127.0.0.1'\n"
            f"port = {port}\n"
            "unix_socket_directories = ''\n"
            "fsync = off\n"
            "synchronous_commit = off\n"
            "full_page_writes = off\n"
            "max_connections = 32\n"
        )

    started = False
    try:
        try:
            subprocess.run(
                [
                    str(PG19_BIN_DIR / "pg_ctl.exe"),
                    "-D",
                    str(data_dir),
                    "-l",
                    str(log_file),
                    "-w",
                    "start",
                ],
                check=True,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                close_fds=True,
            )
            started = True
        except subprocess.CalledProcessError as exc:
            log_text = log_file.read_text(encoding="utf-8", errors="replace") if log_file.exists() else ""
            raise RuntimeError(
                f"pg_ctl start failed (exit {exc.returncode}), log={log_text!r}"
            ) from exc

        _run_pg_cmd(
            "psql.exe",
            [
                "-h",
                "127.0.0.1",
                "-p",
                str(port),
                "-U",
                "postgres",
                "-d",
                "postgres",
                "-c",
                "CREATE DATABASE codex_studio;",
            ],
        )
        _run_pg_cmd(
            "psql.exe",
            [
                "-h",
                "127.0.0.1",
                "-p",
                str(port),
                "-U",
                "postgres",
                "-d",
                "postgres",
                "-c",
                "CREATE DATABASE codex_studio_corpus;",
            ],
        )

        db_url = f"postgresql+psycopg://postgres@127.0.0.1:{port}/codex_studio"
        corpus_db_url = f"postgresql+psycopg://postgres@127.0.0.1:{port}/codex_studio_corpus"
        for target_url in (db_url, corpus_db_url):
            alembic_cfg = AlembicConfig(str(ALEMBIC_INI_PATH))
            alembic_cfg.set_main_option("sqlalchemy.url", target_url)
            os.environ["CODEX_STUDIO_DATABASE_URL"] = target_url
            try:
                command.upgrade(alembic_cfg, "head")
            finally:
                os.environ.pop("CODEX_STUDIO_DATABASE_URL", None)

        yield db_url
    finally:
        if started:
            subprocess.run(
                [str(PG19_BIN_DIR / "pg_ctl.exe"), "-D", str(data_dir), "-m", "immediate", "-w", "stop"],
                check=False,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                close_fds=True,
            )


@pytest.fixture(scope="session")
def pg_engine(pg_database_url: str) -> Generator[Engine, None, None]:
    """Provide a SQLAlchemy 2.0 Engine bound to the ephemeral PostgreSQL 19 instance."""
    engine = create_studio_engine(PersistenceConfig(database_url=pg_database_url))
    try:
        yield engine
    finally:
        engine.dispose()


@pytest.fixture(scope="session")
def studio_repo(pg_engine: Engine) -> PostgresStudioRepository:
    """Provide PostgresStudioRepository backed by the migrated ephemeral database."""
    return PostgresStudioRepository(
        engine=pg_engine,
        session_factory=create_session_factory(pg_engine),
    )


@pytest.fixture(scope="session")
def pg_corpus_engine(pg_database_url: str) -> Generator[Engine, None, None]:
    """Provide an isolated SQLAlchemy 2.0 Engine for Slice 2 full-corpus tests."""
    corpus_url = pg_database_url.rsplit("/", 1)[0] + "/codex_studio_corpus"
    engine = create_studio_engine(PersistenceConfig(database_url=corpus_url))
    try:
        yield engine
    finally:
        engine.dispose()


@pytest.fixture(scope="session")
def corpus_audit_repo(pg_corpus_engine: Engine) -> PostgresStudioRepository:
    """Provide PostgresStudioRepository over the isolated codex_studio_corpus database."""
    return PostgresStudioRepository(
        engine=pg_corpus_engine,
        session_factory=create_session_factory(pg_corpus_engine),
    )


@pytest.fixture(scope="session")
def corpus_ingest_repo(pg_corpus_engine: Engine) -> PostgresCorpusIngestRepository:
    """Provide PostgresCorpusIngestRepository over codex_studio_corpus."""
    return PostgresCorpusIngestRepository(
        engine=pg_corpus_engine,
        session_factory=create_session_factory(pg_corpus_engine),
    )


@pytest.fixture
def clean_corpus_engine(pg_database_url: str) -> Generator[Engine, None, None]:
    """Clone a clean Alembic head for tests whose transactions must be independent."""
    db_root = pg_database_url.rsplit("/", 1)[0]
    admin = create_engine(db_root + "/postgres", isolation_level="AUTOCOMMIT")
    template_url = db_root + "/codex_studio_template"
    name = f"studio_check_{uuid4().hex}"
    with admin.connect() as conn:
        if not conn.scalar(text("SELECT 1 FROM pg_database WHERE datname = 'codex_studio_template'")):
            conn.execute(text("CREATE DATABASE codex_studio_template"))
            cfg = AlembicConfig(str(ALEMBIC_INI_PATH))
            cfg.set_main_option("sqlalchemy.url", template_url)
            command.upgrade(cfg, "head")
        conn.execute(text(f"CREATE DATABASE {name} TEMPLATE codex_studio_template"))
    engine = create_studio_engine(PersistenceConfig(database_url=f"{db_root}/{name}"))
    try:
        yield engine
    finally:
        engine.dispose()
        with admin.connect() as conn:
            conn.execute(text(f"DROP DATABASE {name}"))
        admin.dispose()
