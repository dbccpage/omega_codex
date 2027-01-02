"""
test_ast_cochain_extractor.py
=============================

Unit and integration tests for ASTCochainExtractor and its integration with
omega_engine.crates.functional (Phi1 and Gamma2 kernels).
"""

import pytest
from omega_engine.moscow.symbol_game.domain.ast_cochain.ast_cochain_extractor import (
    ASTCochainExtractor,
)
from omega_engine.moscow.symbol_game.functional_boundary import RustFunctionalRequired
import omega_engine.moscow.symbol_game.infrastructure.adapters.rust_pfp_math  # noqa: F401  (binds PfpMathPort)


def test_ast_extractor_clean_code():
    """Verify that AST cochain extraction refuses Python metric evaluation."""
    extractor = ASTCochainExtractor()
    clean_sources = {
        "domain.user": "class User:\n    def __init__(self, name: str):\n        self.name = name\n",
        "use_cases.get_user": "from domain.user import User\n\ndef get_user() -> User:\n    return User('Alice')\n",
    }
    with pytest.raises(RustFunctionalRequired):
        extractor.extract_from_source_dict(clean_sources)


def test_ast_extractor_circular_import_detection():
    """Verify that circular import extraction refuses Python metric evaluation."""
    extractor = ASTCochainExtractor()
    circular_sources = {
        "module_a": "from module_b import func_b\ndef func_a(): pass\n",
        "module_b": "from module_a import func_a\ndef func_b(): pass\n",
    }
    with pytest.raises(RustFunctionalRequired):
        extractor.extract_from_source_dict(circular_sources)


def test_ast_extractor_clean_architecture_violation():
    """Verify that clean arch violation extraction refuses Python metric evaluation."""
    extractor = ASTCochainExtractor()
    violation_sources = {
        "domain.entity": "from infrastructure.db import query_db\nclass Entity: pass\n",
        "infrastructure.db": "def query_db(): pass\n",
    }
    with pytest.raises(RustFunctionalRequired):
        extractor.extract_from_source_dict(violation_sources)


def test_ast_extractor_syntax_error_handling():
    """Verify that syntax error extraction refuses Python metric evaluation."""
    extractor = ASTCochainExtractor()
    broken_sources = {
        "domain.broken": "def invalid_syntax( \n",
        "domain.valid": "x = 42\n",
    }
    with pytest.raises(RustFunctionalRequired):
        extractor.extract_from_source_dict(broken_sources)

