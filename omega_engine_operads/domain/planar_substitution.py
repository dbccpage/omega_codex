r"""Planar substitution over the skill garden's coloured operad.

`EPIC-OE-OEWAS-003` deliverable 1 asks for a `PlanarSubstitutionEvaluator` for
$n$-ary compositions $\theta \circ_i \phi$, and deliverable 2 for an
`AssociativityWitnessRegistry` "verifying that every declared composition path
possesses an exact witness composite operation".

The two are one thing. Substitution is admissible exactly when the colour
$\phi$ produces matches the colour $\theta$ expects at slot $i$; associativity
is the statement that two ways of nesting three admissible substitutions land on
the same composite. A registry that stored witnesses without deciding
admissibility would be a list of claims, so this computes the composite and the
witness is the composite itself.

Every skill in the garden declares `operad_source_colours`,
`operad_target_colour` and `operad_arity`. Measured across 110 skills: no field
is missing, no arity disagrees with its own source list, and exactly ten colours
appear in either position. The vocabulary is closed and the declarations are
self-consistent, which is what makes composition decidable at all.

**This module does not grade.** Skills do declare `invocation:` as `entry` or
`discipline`. A missing line is not entry. There is no
`TwoLayerGradingValidator` and no grade field on `OperadOperation`.
Entry-over-entry refusal is `validate_composition_grading` over that declared
field, and `ENTRY_OVER_ENTRY` in the Rust kernel. An omitted Rust
`InvocationGrade` defaults to `Discipline`.

The immune-guarded variants of `substitute` are in the application layer
(`application/immune_guards.py`), which asks the Epistemic Immune System through
a port; this domain module does not import it.

`AuthorityEffect: None`.
"""

from __future__ import annotations

from .operad_operation import OperadOperation as OperadOperation
from .planar_substitution_support import (
    _EXPORTS,
)
from .planar_substitution_support import (
    ADMITTED_PORT_COLOURS as ADMITTED_PORT_COLOURS,
)
from .planar_substitution_support import (
    OPERAD_COLOURS as OPERAD_COLOURS,
)
from .planar_substitution_support import (
    SETTLED_SUBCOLOURS as SETTLED_SUBCOLOURS,
)
from .planar_substitution_support import (
    admissible_substitutions as admissible_substitutions,
)
from .planar_substitution_support import (
    associativity_witness as associativity_witness,
)
from .planar_substitution_support import (
    erase as erase,
)
from .planar_substitution_support import (
    is_admissible as is_admissible,
)
from .planar_substitution_support import (
    parse_port as parse_port,
)
from .planar_substitution_support import (
    parse_subcolour as parse_subcolour,
)
from .planar_substitution_support import (
    refines as refines,
)
from .planar_substitution_support import (
    substitute as substitute,
)
from .port_colour import PortColour as PortColour
from .substitution_error import SubstitutionError as SubstitutionError

__all__ = list(_EXPORTS)
