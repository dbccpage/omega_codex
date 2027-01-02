"""3NF synthesis, dependency projection and BCNF decomposition.

AuthorityEffect: None.

The algorithms run in the native host action `relational_normal_form_evaluate`
(`omega_solvers::cert_normal_forms::relational`); this module shapes the
requests and rebuilds the value objects.
"""

from __future__ import annotations

from collections.abc import Iterable

from .relational import (
    FunctionalDependency,
    RelationalSchema,
    _call,
    _fds,
    _from_fd,
    _schema,
)


def synthesize_3nf_bernstein(schema: RelationalSchema) -> list[frozenset[str]]:
    """Bernstein's 3NF synthesis: dependency preserving and lossless."""
    return [frozenset(part) for part in _call("bernstein", schema=_schema(schema))]


def project_functional_dependencies(
    dependencies: Iterable[FunctionalDependency],
    subset: frozenset[str],
) -> list[FunctionalDependency]:
    """A minimal cover of the dependencies implied on an attribute subset."""
    wire = _call("project_dependencies", dependencies=_fds(dependencies), subset=sorted(subset))
    return [_from_fd(fd) for fd in wire]


def decompose_bcnf_tree(schema: RelationalSchema) -> list[RelationalSchema]:
    """Lossless BCNF decomposition, splitting on the first violating dependency in name order."""
    return [
        RelationalSchema(
            attributes=frozenset(part["attributes"]),
            dependencies=frozenset(_from_fd(fd) for fd in part["dependencies"]),
        )
        for part in _call("bcnf_tree", schema=_schema(schema))
    ]
