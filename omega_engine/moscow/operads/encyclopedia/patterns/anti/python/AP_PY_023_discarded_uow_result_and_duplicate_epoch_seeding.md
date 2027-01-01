---
pattern_id: AP_PY_023
name: discarded_uow_result_and_duplicate_epoch_seeding
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_PY_023_uow_test_fixture_epoch_parameterization_and_result_assertion
language: python
authority_effect: None
---

# Anti-Pattern: Discarded UoW Result and Duplicate Epoch Seeding (`AP_PY_023`)

## Description

In integration and unit tests interacting with transactional persistence engines (such as `SqliteUnitOfWork`), helper methods that execute persistence calls like `uow.save_catalog(...)` without checking or asserting the returned `Result` silently discard persistence failures. When test suites seed multiple domain events or catalogs using hardcoded identifiers (`estate_ref="canonical"`, `epoch=1`), subsequent calls violate database unique constraints (e.g. `(estate_ref, epoch)`), failing silently and leaving downstream outbox/inbox poll assertions starved.

## Detection Signature

- AST Pattern: Calls to `uow.save_catalog(...)` or `uow.append_events(...)` where the return value is not captured or asserted.
- Hardcoded `epoch=1` in seed helper functions called repeatedly within a single test method without distinct database isolation or distinct `estate_ref`/`epoch` parameters.

## Hazard & Failure Mode

- Concurrency and unique constraint violations (such as `CONCURRENCY_CONFLICT: Catalog epoch already exists`) are silently suppressed when ignoring the `Result` monad.
- Tests fail later with mysterious assertions (e.g., `report.delivered_count: 0 != 1`) because rows were never inserted into the database.
- Developers waste time debugging downstream consumers rather than identifying upstream persistence rejections.

## Dual Healthy Pattern

See [HP_PY_023_uow_test_fixture_epoch_parameterization_and_result_assertion](../../helpful/python/HP_PY_023_uow_test_fixture_epoch_parameterization_and_result_assertion.md).
