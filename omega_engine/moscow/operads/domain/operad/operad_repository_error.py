from .operad_domain_error import OperadDomainError


class OperadRepositoryError(OperadDomainError):
    def __init__(self, message: str) -> None:
        super().__init__("OPERAD_REPOSITORY_REFUSED", message)
