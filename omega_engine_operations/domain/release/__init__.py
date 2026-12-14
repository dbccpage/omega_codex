"""Release bounded context domain package.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine_operations.domain.release.errors import ReleaseMeasurementError, VersionPinError
    from omega_engine_operations.domain.release.lggr import classify_gluing
    from omega_engine_operations.domain.release.models import DeferredLists, GateResult, GateStatus, LggrAuditReport, RcGateReceipt, SurfaceReport, ToolchainInfo
    from omega_engine_operations.domain.release.ports import IGitProvider, IHeadCheckout, ILggrHost, IProcessExecutor, MeasurementPorts
    from omega_engine_operations.domain.release.version import assert_version_pinning, get_cargo_workspace_version, get_pyproject_version, get_train_version, pep440_to_semver, semver_to_pep440

__all__ = ['DeferredLists', 'GateResult', 'GateStatus', 'IGitProvider', 'IHeadCheckout', 'ILggrHost', 'IProcessExecutor', 'LggrAuditReport', 'MeasurementPorts', 'RcGateReceipt', 'ReleaseMeasurementError', 'SurfaceReport', 'ToolchainInfo', 'VersionPinError', 'assert_version_pinning', 'classify_gluing', 'get_cargo_workspace_version', 'get_pyproject_version', 'get_train_version', 'pep440_to_semver', 'semver_to_pep440']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ReleaseMeasurementError': ('omega_engine_operations.domain.release.errors', 'ReleaseMeasurementError'),
    'VersionPinError': ('omega_engine_operations.domain.release.errors', 'VersionPinError'),
    'classify_gluing': ('omega_engine_operations.domain.release.lggr', 'classify_gluing'),
    'DeferredLists': ('omega_engine_operations.domain.release.models', 'DeferredLists'),
    'GateResult': ('omega_engine_operations.domain.release.models', 'GateResult'),
    'GateStatus': ('omega_engine_operations.domain.release.models', 'GateStatus'),
    'LggrAuditReport': ('omega_engine_operations.domain.release.models', 'LggrAuditReport'),
    'RcGateReceipt': ('omega_engine_operations.domain.release.models', 'RcGateReceipt'),
    'SurfaceReport': ('omega_engine_operations.domain.release.models', 'SurfaceReport'),
    'ToolchainInfo': ('omega_engine_operations.domain.release.models', 'ToolchainInfo'),
    'IGitProvider': ('omega_engine_operations.domain.release.ports', 'IGitProvider'),
    'IHeadCheckout': ('omega_engine_operations.domain.release.ports', 'IHeadCheckout'),
    'ILggrHost': ('omega_engine_operations.domain.release.ports', 'ILggrHost'),
    'IProcessExecutor': ('omega_engine_operations.domain.release.ports', 'IProcessExecutor'),
    'MeasurementPorts': ('omega_engine_operations.domain.release.ports', 'MeasurementPorts'),
    'assert_version_pinning': ('omega_engine_operations.domain.release.version', 'assert_version_pinning'),
    'get_cargo_workspace_version': ('omega_engine_operations.domain.release.version', 'get_cargo_workspace_version'),
    'get_pyproject_version': ('omega_engine_operations.domain.release.version', 'get_pyproject_version'),
    'get_train_version': ('omega_engine_operations.domain.release.version', 'get_train_version'),
    'pep440_to_semver': ('omega_engine_operations.domain.release.version', 'pep440_to_semver'),
    'semver_to_pep440': ('omega_engine_operations.domain.release.version', 'semver_to_pep440'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
