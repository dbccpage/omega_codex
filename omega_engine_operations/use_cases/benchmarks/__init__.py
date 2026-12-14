"""Use cases package for benchmark simulation, adapters, search baselines, and scaling runners.

AuthorityEffect: None.
Clean Architecture Layer: Use Cases
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine_operations.use_cases.benchmarks.ablation_runner import AblationDifferentialMetrics, AblationSuiteReport, AblationSuiteRunner
    from omega_engine_operations.use_cases.benchmarks.baseline_search import BaselineSearchPolicy, MCTSNode
    from omega_engine_operations.use_cases.benchmarks.live_adapter import LiveLlmAdapter, MachineBlockParser, MockLlmProvider
    from omega_engine_operations.use_cases.benchmarks.scaling_runner import ScalingCurvesReport, ScalingCurvesRunner
    from omega_engine_operations.use_cases.benchmarks.simulation_engine import DeterministicSimulationEngine
    from omega_engine_operations.use_cases.benchmarks.woland_adapter import WolandBenchmarkAdapter

__all__ = ['AblationDifferentialMetrics', 'AblationSuiteReport', 'AblationSuiteRunner', 'BaselineSearchPolicy', 'DeterministicSimulationEngine', 'LiveLlmAdapter', 'MCTSNode', 'MachineBlockParser', 'MockLlmProvider', 'ScalingCurvesReport', 'ScalingCurvesRunner', 'WolandBenchmarkAdapter']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'AblationDifferentialMetrics': ('omega_engine_operations.use_cases.benchmarks.ablation_runner', 'AblationDifferentialMetrics'),
    'AblationSuiteReport': ('omega_engine_operations.use_cases.benchmarks.ablation_runner', 'AblationSuiteReport'),
    'AblationSuiteRunner': ('omega_engine_operations.use_cases.benchmarks.ablation_runner', 'AblationSuiteRunner'),
    'BaselineSearchPolicy': ('omega_engine_operations.use_cases.benchmarks.baseline_search', 'BaselineSearchPolicy'),
    'MCTSNode': ('omega_engine_operations.use_cases.benchmarks.baseline_search', 'MCTSNode'),
    'LiveLlmAdapter': ('omega_engine_operations.use_cases.benchmarks.live_adapter', 'LiveLlmAdapter'),
    'MachineBlockParser': ('omega_engine_operations.use_cases.benchmarks.live_adapter', 'MachineBlockParser'),
    'MockLlmProvider': ('omega_engine_operations.use_cases.benchmarks.live_adapter', 'MockLlmProvider'),
    'ScalingCurvesReport': ('omega_engine_operations.use_cases.benchmarks.scaling_runner', 'ScalingCurvesReport'),
    'ScalingCurvesRunner': ('omega_engine_operations.use_cases.benchmarks.scaling_runner', 'ScalingCurvesRunner'),
    'DeterministicSimulationEngine': ('omega_engine_operations.use_cases.benchmarks.simulation_engine', 'DeterministicSimulationEngine'),
    'WolandBenchmarkAdapter': ('omega_engine_operations.use_cases.benchmarks.woland_adapter', 'WolandBenchmarkAdapter'),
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
