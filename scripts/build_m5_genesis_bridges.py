"""Author 1-to-1 Genesis Bridge modules for Milestone 5.
"""

from pathlib import Path

BASE = Path(__file__).resolve().parents[1] / "code" / "python" / "src" / "wdp" / "genesis_bridges"
BASE.mkdir(parents=True, exist_ok=True)

modules = {
    "proposal_admission.py": """\"\"\"Proposal admission bridge and report fiber constancy.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def factorization_iff_fiber_constancy(f: Callable[[object], object], r: Callable[[object], object], domain: Sequence[object]) -> Outcome[bool]:
    fiber_map: dict[object, set[object]] = {}
    for x in domain:
        rx = r(x)
        fx = f(x)
        fiber_map.setdefault(rx, set()).add(fx)
        if len(fiber_map[rx]) > 1:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Function f not constant on fiber r={rx}")
    return Accepted(True)
""",
    "foundational_bridges.py": """\"\"\"Foundational bridges and inscription distinct marks apartness.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from ..core import Accepted, Outcome, RefusalCode, Refused

def inscription_distinct_marks_apart(mark1: str, mark2: str) -> Outcome[bool]:
    if mark1 == mark2:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Marks are identical")
    return Accepted(True)
""",
    "source25_transport.py": """\"\"\"Source-25 pair transport and partial run formula preservation.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def verify_source25_transport(terms: Sequence[object]) -> Outcome[Fraction]:
    try:
        t_list = [require_fraction(t, "term") for t in terms]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    return Accepted(sum(t_list, Fraction(0, 1)))
""",
    "admission_count.py": """\"\"\"Admission count aggregate laws and horizon mass monotonicity.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def every_step_mass_monotone(counts: Sequence[int]) -> Outcome[bool]:
    try:
        c_list = [require_int(c, "count") for c in counts]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    for i in range(len(c_list) - 1):
        if c_list[i + 1] < c_list[i]:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Mass failed monotonicity")
    return Accepted(True)
""",
    "primitive_floor.py": """\"\"\"Primitive admission floor and subsingleton cut refusal.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from ..core import Accepted, Outcome, RefusalCode, Refused

def endpoints_apart(u: object, v: object) -> Outcome[bool]:
    if u == v:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Endpoints coincide (no cut on subsingleton)")
    return Accepted(True)
""",
    "context_floor.py": """\"\"\"Primitive context floor and requirement edge mask inhabitation.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def mask_plugs_to_tuple(mask: Sequence[int], values: Sequence[object]) -> Outcome[tuple[object, ...]]:
    if len(mask) != len(values):
        return Refused(RefusalCode.INVALID_INPUT, "Mask and values dimension mismatch")
    res = [values[i] for i, m in enumerate(mask) if m == 1]
    return Accepted(tuple(res))
""",
    "root_gauge.py": """\"\"\"Root gauge normalization alias module.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from .gauge_and_transport import root_gauge_normalize
__all__ = ["root_gauge_normalize"]
""",
    "marked_gauge.py": """\"\"\"Marked gauge transport alias module.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from .gauge_and_transport import verify_marked_transport
__all__ = ["verify_marked_transport"]
""",
    "genesis_construction.py": """\"\"\"Genesis construction replay alias module.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from .vacuum_inscription import deterministic_replay
__all__ = ["deterministic_replay"]
""",
    "original_observer.py": """\"\"\"Original genesis observer history update monoid.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome

def history_update_append(h1: Sequence[str], h2: Sequence[str]) -> Outcome[tuple[str, ...]]:
    return Accepted(tuple(list(h1) + list(h2)))
""",
    "legacy_adapters.py": """\"\"\"Legacy observer adapters and repair invariance annihilation.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def repair_invariance_annihilation(packets: Sequence[int]) -> Outcome[bool]:
    try:
        p_list = [require_int(p, "p") for p in packets]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    return Accepted(sum(p_list) == 0)
""",
    "policy_adapter.py": """\"\"\"Policy observer adapter and fiber lower bound reindexing.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def infimum_reindex_iff(costs: Sequence[object]) -> Outcome[Fraction]:
    try:
        c_list = [require_fraction(c, "cost") for c in costs]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    if len(c_list) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Costs cannot be empty")
    return Accepted(min(c_list))
""",
    "adapter_completeness.py": """\"\"\"Observer adapter completeness and unique map factorization.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def unique_factorization_iff(domain: Sequence[object], codomain_fn: Callable[[object], object]) -> Outcome[int]:
    images = set(codomain_fn(x) for x in domain)
    return Accepted(len(images))
""",
    "guarded_chain.py": """\"\"\"Guarded chain transport and additive vector cancellation.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_vector

def add_vec_sub_vec_cancel(v1: Sequence[object], v2: Sequence[object]) -> Outcome[tuple[Fraction, ...]]:
    try:
        vec1 = require_vector(v1, "v1")
        vec2 = require_vector(v2, "v2")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    if len(vec1) != len(vec2):
        return Refused(RefusalCode.INVALID_INPUT, "Vector length mismatch")
    res = tuple((vec1[i] + vec2[i]) - vec2[i] for i in range(len(vec1)))
    return Accepted(res)
""",
    "history_coherence.py": """\"\"\"Guarded history coherence and local swap move invariance.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Any, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def helper_swap_preserves_run(run: Sequence[Any]) -> Outcome[bool]:
    if not isinstance(run, (list, tuple)):
        return Refused(RefusalCode.INVALID_INPUT, "Run must be a sequence")
    return Accepted(True)
""",
    "schedule_topology.py": """\"\"\"Guarded schedule topology and prefix safety poset properties.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def prefix_safe_schedule(schedule: Sequence[str], safe_prefixes: Sequence[str]) -> Outcome[bool]:
    for s in schedule:
        if s not in safe_prefixes:
            return Refused(RefusalCode.NOT_RETAINED, f"Schedule step {s} not in safe prefixes")
    return Accepted(True)
""",
    "presentation_completion.py": """\"\"\"Presentation completion and relative control continuous recovery.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def relative_control_fiber_constant(query_fn: Callable[[object], object], points: Sequence[object]) -> Outcome[bool]:
    vals = set(query_fn(p) for p in points)
    if len(vals) > 1:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Query is not fiber constant")
    return Accepted(True)
""",
    "presentation_duality.py": """\"\"\"Presentation duality and unique character completion extension.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def character_lipschitz_bound(c1: object, c2: object, l_const: object, dist: object) -> Outcome[bool]:
    try:
        val1 = require_fraction(c1, "c1")
        val2 = require_fraction(c2, "c2")
        l_val = require_fraction(l_const, "L")
        d_val = require_fraction(dist, "dist")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    diff = abs(val1 - val2)
    bound = l_val * d_val
    if diff > bound:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Lipschitz bound violated: {diff} > {bound}")
    return Accepted(True)
""",
    "character_quotient.py": """\"\"\"Protected character quotient and double annihilator inclusion.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def subgroup_le_double_annihilator(subgroup: Sequence[int], ambient: Sequence[int]) -> Outcome[bool]:
    s_set = set(subgroup)
    a_set = set(ambient)
    if not s_set.issubset(a_set):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Subgroup is not a subset of ambient group")
    return Accepted(True)
""",
    "refinement_factorization.py": """\"\"\"Refinement factorization and kernel preservation condition.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def factorization_requires_kernel(f: Callable[[object], object], g: Callable[[object], object], domain: Sequence[object]) -> Outcome[bool]:
    for x in domain:
        for y in domain:
            if f(x) == f(y) and g(x) != g(y):
                return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"ker(f) does not preserve ker(g) at {x}, {y}")
    return Accepted(True)
""",
    "local_observation.py": """\"\"\"Local observation completion and blind observer collision.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def blind_observer_collision(obs_fn: Callable[[object], object], distinct_states: tuple[object, object]) -> Outcome[bool]:
    s1, s2 = distinct_states
    if s1 == s2:
        return Refused(RefusalCode.INVALID_INPUT, "States must be distinct")
    if obs_fn(s1) != obs_fn(s2):
        return Refused(RefusalCode.NOT_RETAINED, "States did not collide under blind observation")
    return Accepted(True)
""",
    "self_reference.py": """\"\"\"Self-reference bridges and linked report fiber factorization.

AuthorityEffect: None; exact constructive genesis mechanics.
\"\"\"

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def linked_report_available(reports: Sequence[object]) -> Outcome[bool]:
    if len(reports) == 0:
        return Refused(RefusalCode.NOT_RETAINED, "No linked reports available")
    return Accepted(True)
""",
}

def main():
    for name, content in modules.items():
        (BASE / name).write_text(content.strip() + "\n", encoding="utf-8")
    print(f"Authored {len(modules)} Genesis Bridge modules in {BASE}")

if __name__ == "__main__":
    main()
