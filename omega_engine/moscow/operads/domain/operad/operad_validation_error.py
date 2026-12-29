from .operad_domain_error import OperadDomainError


class OperadValidationError(OperadDomainError):
    def __init__(self, details: tuple[str, ...]) -> None:
        self.details = details
        super().__init__("OPERAD_VALIDATION_REFUSED", "; ".join(details))
