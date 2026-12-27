"""Python marker for contract implementers; not a runtime security boundary.

AuthorityEffect: None.
"""

class Sealed:
    """Marker class mirroring Rust's Sealed trait."""

    pass

# Historical Rust reference metadata, not a parity certificate.

RUST_SOURCE_PATH = "src/sealed.rs"
RUST_SOURCE_SHA256 = "ab99ca14cc11ed2a4e18d5f1178df34604f4b43e384f2d2a49bb7a72a7db0c39"
PORT_STATUS = "python_foundation_relocated_rust_parity_unproven"


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }


__all__ = [
    "Sealed",
    "RUST_SOURCE_PATH",
    "RUST_SOURCE_SHA256",
    "PORT_STATUS",
    "source_identity",
]
