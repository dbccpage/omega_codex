from __future__ import annotations

"""protocols.py: Domain ports and interfaces for python development office scanning and architecture review.

Clean Architecture Layer: Domain Ports / Interfaces
AuthorityEffect: None
"""
from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from omega_engine.moscow.operads.domain.python_development_office.antipattern_finding import (
    AntipatternFinding,
)
from omega_engine.moscow.operads.domain.python_development_office.errors import SourceReadError
from omega_engine.moscow.operads.domain.python_development_office.module_info import ModuleInfo
from omega_engine.moscow.operads.domain.python_development_office.scan_result import ScanResult
from .ast_scanner_protocol import AstScannerProtocol
from .antipattern_rule_protocol import AntipatternRuleProtocol
from .architecture_auditor_protocol import ArchitectureAuditorProtocol
from .python_code_reviewer_protocol import PythonCodeReviewerProtocol
from .source_repository_protocol import SourceRepositoryProtocol
