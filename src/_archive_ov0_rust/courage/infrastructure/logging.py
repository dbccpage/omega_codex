"""
Centralized structlog configuration for anomalon_kernel.

MANDATORY: All modules must use get_logger(__name__) for logging.
FORBIDDEN: print(), logging.basicConfig(), custom logger classes.

Usage:
    from anomalon_kernel.courage.infrastructure.logging import get_logger, set_context

    log = get_logger(__name__)
    log.info("message", key="value")

    with set_context(session_id="abc123"):
        log.info("contextualized message")
"""

import logging
import sys
from contextlib import contextmanager
from typing import Any, Dict, Optional

import structlog


# Global flag to track if logging has been configured
_CONFIGURED = False


def configure_logging(
    level: str = "INFO",
    json_output: bool = False,
    dev_mode: bool = True
) -> None:
    """
    Configure structlog for the entire application.

    Should be called ONCE at application startup.

    Args:
        level: Logging level (DEBUG, INFO, WARNING, ERROR, CRITICAL)
        json_output: If True, output JSON lines; if False, use colored console
        dev_mode: If True, use human-friendly output; if False, use production format
    """
    global _CONFIGURED

    if _CONFIGURED:
        # Already configured - skip to avoid duplicate handlers
        return

    # Convert string level to logging constant
    numeric_level = getattr(logging, level.upper(), logging.INFO)

    # Configure standard library logging to work with structlog
    logging.basicConfig(
        format="%(message)s",
        stream=sys.stdout,
        level=numeric_level,
    )

    # Set level for structlog loggers
    logging.getLogger().setLevel(numeric_level)

    # Shared processors for all configurations
    shared_processors = [
        structlog.contextvars.merge_contextvars,
        structlog.stdlib.add_log_level,
        structlog.stdlib.add_logger_name,
        structlog.processors.TimeStamper(fmt="iso"),
        structlog.processors.StackInfoRenderer(),
    ]

    if dev_mode and not json_output:
        # Development mode: human-friendly colored output
        processors = shared_processors + [
            structlog.dev.ConsoleRenderer(
                colors=True,
                exception_formatter=structlog.dev.plain_traceback,
            )
        ]
    elif json_output:
        # Production mode: JSON lines
        processors = shared_processors + [
            structlog.processors.format_exc_info,
            structlog.processors.JSONRenderer()
        ]
    else:
        # Production mode: key=value format
        processors = shared_processors + [
            structlog.processors.format_exc_info,
            structlog.processors.KeyValueRenderer(key_order=["timestamp", "level", "event"])
        ]

    structlog.configure(
        processors=processors,
        wrapper_class=structlog.stdlib.BoundLogger,
        context_class=dict,
        logger_factory=structlog.stdlib.LoggerFactory(),
        cache_logger_on_first_use=True,
    )

    _CONFIGURED = True


def get_logger(name: str) -> structlog.stdlib.BoundLogger:
    """
    Get a configured structlog logger.

    Args:
        name: Logger name (typically __name__ of the calling module)

    Returns:
        Configured structlog logger
    """
    # Auto-configure with defaults if not yet configured
    if not _CONFIGURED:
        configure_logging()

    return structlog.get_logger(name)


@contextmanager
def set_context(**kwargs: Any):
    """
    Context manager to add contextual information to all log messages.

    Usage:
        with set_context(session_id="abc123", user_id=42):
            log.info("operation")  # Will include session_id and user_id

    Args:
        **kwargs: Key-value pairs to add to logging context
    """
    # Clear context on entry and exit to avoid pollution
    structlog.contextvars.clear_contextvars()
    structlog.contextvars.bind_contextvars(**kwargs)
    try:
        yield
    finally:
        structlog.contextvars.clear_contextvars()


@contextmanager
def log_execution(
    logger: structlog.stdlib.BoundLogger,
    operation: str,
    level: str = "info",
    **context: Any
):
    """
    Context manager for logging operation execution with timing.

    Usage:
        with log_execution(log, "rg_solver", module="26"):
            # ... operation code ...
            pass

    Args:
        logger: structlog logger instance
        operation: Name of the operation being executed
        level: Log level for start/complete messages (default: info)
        **context: Additional context to include in log messages
    """
    import time

    log_func = getattr(logger, level.lower())

    log_func(f"{operation}_start", operation=operation, **context)
    start_time = time.perf_counter()

    try:
        yield
        elapsed = time.perf_counter() - start_time
        log_func(
            f"{operation}_complete",
            operation=operation,
            elapsed_seconds=elapsed,
            status="success",
            **context
        )
    except Exception as e:
        elapsed = time.perf_counter() - start_time
        logger.error(
            f"{operation}_failed",
            operation=operation,
            elapsed_seconds=elapsed,
            status="error",
            error_type=type(e).__name__,
            error_message=str(e),
            **context,
            exc_info=True
        )
        raise


class ValidationError(Exception):
    """Raised when input validation fails."""
    pass


class NumericalError(Exception):
    """Raised when numerical computation fails (overflow, singularity, etc.)."""
    pass


class ConvergenceError(Exception):
    """Raised when iterative solver fails to converge."""
    pass
