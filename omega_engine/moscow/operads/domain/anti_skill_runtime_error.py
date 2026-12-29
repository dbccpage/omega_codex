"""An activation runtime received an unsupported subject value."""

from .domain_error import DomainError


class AntiSkillRuntimeError(DomainError):
    code = "ANTISKILL_RUNTIME_SUBJECT_INVALID"
