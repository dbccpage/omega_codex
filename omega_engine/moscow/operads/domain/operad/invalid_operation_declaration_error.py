from .operad_domain_error import OperadDomainError


class InvalidOperationDeclarationError(OperadDomainError):
    def __init__(self, message: str) -> None:
        super().__init__("INVALID_OPERATION_DECLARATION", message)
