from __future__ import annotations

"""Decomposed 50 canonical Python pitfall rules implemented as modular AstRules."""
import ast
from omega_engine.moscow.operads.application.python_development_office.ast_utils import (
    get_decorator_names,
    has_len_call_in_args,
)
from omega_engine.moscow.operads.application.python_development_office.rules.base import (
    AstRule,
    RuleContext,
)
from .python_pitfalls_support import BUILTIN_SHADOW_NAMES
from .python_pitfalls_support import MUTATING_METHODS
from .mutable_default_rule import MutableDefaultRule
from .mutating_method_assignment_rule import MutatingMethodAssignmentRule
from .list_concat_aug_assign_rule import ListConcatAugAssignRule
from .chained_assignment_rule import ChainedAssignmentRule
from .mutable_class_attribute_rule import MutableClassAttributeRule
from .literal_identity_rule import LiteralIdentityRule
from .none_equality_rule import NoneEqualityRule
from .explicit_boolean_comparison_rule import ExplicitBooleanComparisonRule
from .type_check_rule import TypeCheckRule
from .dict_keys_membership_rule import DictKeysMembershipRule
from .builtin_shadowing_rule import BuiltinShadowingRule
from .wildcard_import_rule import WildcardImportRule
from .exception_hygiene_rule import ExceptionHygieneRule
from .raise_string_literal_rule import RaiseStringLiteralRule
from .global_declaration_rule import GlobalDeclarationRule
from .range_len_indexing_rule import RangeLenIndexingRule
from .missing_super_init_rule import MissingSuperInitRule
from .missing_self_rule import MissingSelfRule
from .static_method_cls_rule import StaticMethodClsRule
from .complex_lambda_rule import ComplexLambdaRule
from .assert_in_production_rule import AssertInProductionRule
from .subprocess_shell_rule import SubprocessShellRule
from .os_system_deprecated_rule import OsSystemDeprecatedRule
from .naive_datetime_now_rule import NaiveDatetimeNowRule
from .python_pitfalls_all_pitfall_rules_binding import ALL_PITFALL_RULES
