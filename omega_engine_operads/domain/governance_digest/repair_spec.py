"""RepairSpec record for governance digest and apply.

AuthorityEffect: None. Validated domain values expressing permitted edits.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import validate_sha256
from .edit_locator import EditLocator


@dataclass(frozen=True)
class RepairSpec:
    """One permitted repair. The applier trusts this table, not the receipt."""

    repair_id: str
    edit_kind: str
    target_path: str
    target_section: str
    pattern_ids: tuple[str, ...]
    locator: EditLocator
    replacement_text: str
    pre_fingerprint: str
    post_fingerprint: str
    pattern_sha256: tuple[tuple[str, str], ...]

    def __post_init__(self) -> None:
        # 1. Defensively convert collections to immutable tuples (Gap 2)
        object.__setattr__(self, "pattern_ids", tuple(str(x) for x in self.pattern_ids))

        converted_pins: list[tuple[str, str]] = []
        for item in self.pattern_sha256:
            if not isinstance(item, (tuple, list)) or len(item) != 2:
                raise ValueError(
                    f"Each pattern_sha256 entry must be a (pattern_id, sha256) pair, got {item!r}"
                )
            converted_pins.append((str(item[0]), str(item[1])))
        object.__setattr__(self, "pattern_sha256", tuple(converted_pins))

        # 2. String field and locator type validations
        for name, val in (
            ("repair_id", self.repair_id),
            ("edit_kind", self.edit_kind),
            ("target_path", self.target_path),
            ("target_section", self.target_section),
        ):
            if not isinstance(val, str) or not val:
                raise ValueError(f"RepairSpec {name} must be a non-empty string, got {val!r}")

        if not isinstance(self.locator, EditLocator):
            raise TypeError(f"locator must be an EditLocator, got {type(self.locator).__name__}")

        if not isinstance(self.replacement_text, str):
            raise TypeError(
                f"replacement_text must be a string, got {type(self.replacement_text).__name__}"
            )

        # 3. Evidence pin requirements (Gap 1)
        if len(self.pattern_ids) != len(set(self.pattern_ids)):
            raise ValueError(f"Duplicate pattern_ids declared in RepairSpec: {self.pattern_ids}")

        pin_ids = tuple(k for k, _ in self.pattern_sha256)
        if len(pin_ids) != len(set(pin_ids)):
            raise ValueError(f"Duplicate pattern_id in pattern_sha256: {pin_ids}")

        if set(pin_ids) != set(self.pattern_ids):
            raise ValueError(
                f"pattern_sha256 keys {set(pin_ids)} do not match declared pattern_ids {set(self.pattern_ids)}"
            )

        # 4. Digest syntax validation (Gap 4)
        validate_sha256(self.pre_fingerprint, "pre_fingerprint")
        validate_sha256(self.post_fingerprint, "post_fingerprint")
        for p_id, p_hash in self.pattern_sha256:
            validate_sha256(p_hash, f"pattern_sha256[{p_id}]")
