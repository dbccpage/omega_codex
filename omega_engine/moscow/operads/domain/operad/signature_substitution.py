"""Finite single-slot substitution of typed signatures."""


def check_operad_compose(
    outer: tuple[tuple[str, ...], str],
    slot: int,
    inner: tuple[tuple[str, ...], str],
) -> tuple[tuple[str, ...], str]:
    """Check one typed substitution without claiming the full operad laws."""
    inputs, output = outer
    inner_inputs, inner_output = inner
    if not (0 <= slot < len(inputs) and inputs[slot] == inner_output):
        raise ValueError("operad slot color mismatch")
    return inputs[:slot] + inner_inputs + inputs[slot + 1 :], output
