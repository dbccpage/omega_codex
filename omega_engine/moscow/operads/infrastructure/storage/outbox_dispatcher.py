from __future__ import annotations

"""Outbox message dispatcher delivering queued events with at-least-once semantics."""
import logging
import math
import time
from dataclasses import dataclass
from typing import Callable, Dict, List
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...domain.errors.domain_errors import OeopDomainError
from .sqlite_unit_of_work import SqliteUnitOfWork
from .outbox_dispatcher_support import logger
from .outbox_dispatcher_support import Subscriber
from .outbox_dispatcher_support import _invoke_subscriber
from .dispatch_report import DispatchReport
from .outbox_message_dispatcher import OutboxMessageDispatcher
