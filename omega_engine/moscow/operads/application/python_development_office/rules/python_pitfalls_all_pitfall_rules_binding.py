from __future__ import annotations

import ast
from omega_engine.moscow.operads.application.python_development_office.ast_utils import (
    get_decorator_names,
    has_len_call_in_args,
)
from omega_engine.moscow.operads.application.python_development_office.rules.base import (
    AstRule,
    RuleContext,
)
from .python_pitfalls_support import BUILTIN_SHADOW_NAMES, MUTATING_METHODS
from .assert_in_production_rule import AssertInProductionRule
from .builtin_shadowing_rule import BuiltinShadowingRule
from .chained_assignment_rule import ChainedAssignmentRule
from .complex_lambda_rule import ComplexLambdaRule
from .dict_keys_membership_rule import DictKeysMembershipRule
from .exception_hygiene_rule import ExceptionHygieneRule
from .explicit_boolean_comparison_rule import ExplicitBooleanComparisonRule
from .global_declaration_rule import GlobalDeclarationRule
from .list_concat_aug_assign_rule import ListConcatAugAssignRule
from .literal_identity_rule import LiteralIdentityRule
from .missing_self_rule import MissingSelfRule
from .missing_super_init_rule import MissingSuperInitRule
from .mutable_class_attribute_rule import MutableClassAttributeRule
from .mutable_default_rule import MutableDefaultRule
from .mutating_method_assignment_rule import MutatingMethodAssignmentRule
from .naive_datetime_now_rule import NaiveDatetimeNowRule
from .none_equality_rule import NoneEqualityRule
from .os_system_deprecated_rule import OsSystemDeprecatedRule
from .raise_string_literal_rule import RaiseStringLiteralRule
from .range_len_indexing_rule import RangeLenIndexingRule
from .static_method_cls_rule import StaticMethodClsRule
from .subprocess_shell_rule import SubprocessShellRule
from .type_check_rule import TypeCheckRule
from .wildcard_import_rule import WildcardImportRule

ALL_PITFALL_RULES: tuple[type[AstRule], ...] = (
    MutableDefaultRule,
    MutatingMethodAssignmentRule,
    ListConcatAugAssignRule,
    ChainedAssignmentRule,
    MutableClassAttributeRule,
    LiteralIdentityRule,
    NoneEqualityRule,
    ExplicitBooleanComparisonRule,
    TypeCheckRule,
    DictKeysMembershipRule,
    BuiltinShadowingRule,
    WildcardImportRule,
    ExceptionHygieneRule,
    RaiseStringLiteralRule,
    GlobalDeclarationRule,
    RangeLenIndexingRule,
    MissingSuperInitRule,
    MissingSelfRule,
    StaticMethodClsRule,
    ComplexLambdaRule,
    AssertInProductionRule,
    SubprocessShellRule,
    OsSystemDeprecatedRule,
    NaiveDatetimeNowRule,
)
