# Omega Engine Components & Crates Dependency DAG

## 1. Executive Summary

> **Historical snapshot:** This inventory predates the crate cull included in
> PR #263. It is retained for provenance and is not a current or exhaustive
> estate census.

This document records the **55 crates** that existed under
`omega_engine/crates/` when the snapshot was authored.
It details the precise Directed Acyclic Graph (DAG) of the system, capturing all incoming dependencies (consumers), outgoing dependencies (imports), and the full file inventory for each crate directory.

---

## 2. High-Level Subsystem Architecture DAG

```mermaid
flowchart TD
    subgraph T1 ["1. Mathematical & Category Foundations"]
        category_theory --> higher_category_theory
        category_theory --> topos_theory
        homology_theory --> obstruction_theory
        sheaf_theory --> topos_theory
        linear_algebra_theory --> functional
    end

    subgraph T2 ["2. State, Carrier & Symbol Game Primitives"]
        carrier --> state
        symbol_game --> packet
        contract_core --> symbol_game
        packet --> functional
    end

    subgraph T3 ["3. Functional Evaluation & Residuals"]
        functional --> residuals
        coboundary --> residuals
        residuals --> certificate
        evaluator --> functional
        witness --> certificate
    end

    subgraph T4 ["4. Operators, Solvers & Runtime Engine"]
        operator --> solver
        solver --> pipeline
        dda --> engine
        engine --> runtime
        trace --> replay
    end

    subgraph T5 ["5. Observables, Physics & Extensions"]
        observable --> observer
        quantum_physics --> majorana
        mub --> quantum_physics
    end

    T1 --> T3
    T2 --> T3
    T3 --> T4
    T2 --> T4
    T5 --> T3
```

---

## 3. Comprehensive Inter-Crate Dependency Matrix

| Crate Folder | Outgoing Arrows (Imports) | Incoming Arrows (Imported By) | File Count | Primary Responsibility |
| :--- | :--- | :--- | :--- | :--- |
| [`abstract_algebra_theory`](../../../../omega_engine/crates/abstract_algebra_theory) | **2**: `homology_theory`, `type` | **1**: `homotopy_type_theory` | 10 files | Pure Mathematical & Category Foundations |
| [`applications`](../../../../omega_engine/crates/applications) | **3**: `contract_core`, `pipeline`, `symbol_game` | **3**: `engine`, `pipeline`, `runtime` | 12 files | Observables, Physics & Domain Extensions |
| [`boundary`](../../../../omega_engine/crates/boundary) | _None (Leaf)_ | _None (Root/Driver)_ | 2 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`carrier`](../../../../omega_engine/crates/carrier) | **2**: `homology_theory`, `state` | **5**: `pipeline`, `projection_obstruction`, `solver`, `state`, `symbol_game` | 6 files | State, Carrier & Symbol Game Primitives |
| [`category_theory`](../../../../omega_engine/crates/category_theory) | **2**: `homotopy_type_theory`, `type` | **2**: `epk`, `higher_category_theory` | 145 files | Pure Mathematical & Category Foundations |
| [`certificate`](../../../../omega_engine/crates/certificate) | **2**: `packet`, `replay` | **6**: `dda`, `engine`, `evaluator`, `pipeline`, `projection_obstruction`... | 6 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`coboundary`](../../../../omega_engine/crates/coboundary) | _None (Leaf)_ | **1**: `solver` | 0 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`conformance`](../../../../omega_engine/crates/conformance) | **5**: `functional`, `holonomy_theory`, `homology_theory`, `quantum_physics`, `solver` | _None (Root/Driver)_ | 12 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`contract_core`](../../../../omega_engine/crates/contract_core) | **2**: `terminalizers`, `type` | **5**: `applications`, `epk`, `packet`, `runtime`, `symbol_game` | 17 files | State, Carrier & Symbol Game Primitives |
| [`dda`](../../../../omega_engine/crates/discrete_deformation_algebra) | **16**: `certificate`, `engine`, `functional`, `homology_theory`, `majorana`... | **5**: `engine`, `pipeline`, `runtime`, `solver`, `trace` | 30 files | Operators, Solvers & Execution Runtime |
| [`deformation_theory`](../../../../omega_engine/crates/deformation_theory) | _None (Leaf)_ | _None (Root/Driver)_ | 2 files | Pure Mathematical & Category Foundations |
| [`diagnostic`](../../../../omega_engine/crates/diagnostic) | **2**: `operator`, `type` | **1**: `engine` | 6 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`dual_home`](../../../../omega_engine/crates/dual_home) | **2**: `functional`, `linear_algebra_theory` | _None (Root/Driver)_ | 1 files | Observables, Physics & Domain Extensions |
| [`engine`](../../../../omega_engine/crates/engine) | **13**: `applications`, `certificate`, `dda`, `diagnostic`, `evaluator`... | **6**: `dda`, `epk`, `pipeline`, `runtime`, `symbol_game`... | 24 files | Operators, Solvers & Execution Runtime |
| [`epk`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red) | **5**: `category_theory`, `contract_core`, `engine`, `sheaf_theory`, `type` | **1**: `invariant` | 44 files | Operators, Solvers & Execution Runtime |
| [`evaluator`](../../../../omega_engine/crates/evaluator) | **3**: `certificate`, `operator`, `type` | **3**: `engine`, `functional`, `pipeline` | 12 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`functional`](../../../../omega_engine/crates/functional) | **8**: `evaluator`, `homology_theory`, `linear_algebra_theory`, `operator`, `quantum_physics`... | **9**: `conformance`, `dda`, `dual_home`, `engine`, `operator`... | 51 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`higher_category_theory`](../../../../omega_engine/crates/higher_category_theory) | **4**: `category_theory`, `homology_theory`, `homotopy_type_theory`, `type` | _None (Root/Driver)_ | 74 files | Pure Mathematical & Category Foundations |
| [`holonomy_theory`](../../../../omega_engine/crates/holonomy_theory) | _None (Leaf)_ | **2**: `conformance`, `pipeline` | 8 files | Pure Mathematical & Category Foundations |
| [`homology_theory`](../../../../omega_engine/crates/homology_theory) | **5**: `linear_algebra_theory`, `majorana`, `quantum_physics`, `residuals`, `type` | **17**: `abstract_algebra_theory`, `carrier`, `conformance`, `dda`, `functional`... | 90 files | Pure Mathematical & Category Foundations |
| [`homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory) | **3**: `abstract_algebra_theory`, `homology_theory`, `type` | **2**: `category_theory`, `higher_category_theory` | 23 files | Pure Mathematical & Category Foundations |
| [`invariant`](../../../../omega_engine/crates/invariant) | **2**: `epk`, `type` | _None (Root/Driver)_ | 2 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`lift`](../../../../omega_engine/crates/lift) | **1**: `type` | _None (Root/Driver)_ | 7 files | Operators, Solvers & Execution Runtime |
| [`linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory) | **5**: `homology_theory`, `operator`, `quantum_physics`, `solver`, `type` | **13**: `dual_home`, `engine`, `functional`, `homology_theory`, `observable`... | 53 files | Pure Mathematical & Category Foundations |
| [`majorana`](../../../../omega_engine/crates/majorana) | **2**: `homology_theory`, `residuals` | **2**: `dda`, `homology_theory` | 32 files | State, Carrier & Symbol Game Primitives |
| [`measurement`](../../../../omega_engine/crates/measurement) | _None (Leaf)_ | _None (Root/Driver)_ | 2 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`meta`](../../../../omega_engine/crates/meta) | **2**: `operator`, `trace` | _None (Root/Driver)_ | 3 files | Miscellaneous Crates |
| [`mub`](../../../../omega_engine/crates/mub) | _None (Leaf)_ | _None (Root/Driver)_ | 3 files | Observables, Physics & Domain Extensions |
| [`observable`](../../../../omega_engine/crates/observable) | **1**: `linear_algebra_theory` | **1**: `pipeline` | 3 files | Observables, Physics & Domain Extensions |
| [`observer`](../../../../omega_engine/crates/observer) | **2**: `homology_theory`, `linear_algebra_theory` | **1**: `projection_obstruction` | 3 files | Observables, Physics & Domain Extensions |
| [`obstruction_theory`](../../../../omega_engine/crates/obstruction_theory) | **2**: `quantum_physics`, `solver` | **2**: `pipeline`, `residuals` | 3 files | Pure Mathematical & Category Foundations |
| [`ontology_pd`](../../../../omega_engine/crates/ontology_pd) | _None (Leaf)_ | **2**: `dda`, `runtime` | 6 files | State, Carrier & Symbol Game Primitives |
| [`operator`](../../../../omega_engine/crates/operator) | **5**: `functional`, `homology_theory`, `linear_algebra_theory`, `symbol_game`, `type` | **12**: `dda`, `diagnostic`, `engine`, `evaluator`, `functional`... | 32 files | Operators, Solvers & Execution Runtime |
| [`packet`](../../../../omega_engine/crates/packet) | **2**: `contract_core`, `solver` | **2**: `certificate`, `solver` | 3 files | State, Carrier & Symbol Game Primitives |
| [`pipeline`](../../../../omega_engine/crates/pipeline) | **19**: `applications`, `carrier`, `certificate`, `dda`, `engine`... | **4**: `applications`, `dda`, `engine`, `runtime` | 16 files | Operators, Solvers & Execution Runtime |
| [`prime`](../../../../omega_engine/crates/prime) | _None (Leaf)_ | **1**: `solver` | 6 files | State, Carrier & Symbol Game Primitives |
| [`projection_obstruction`](../../../../omega_engine/crates/projection_obstruction) | **11**: `carrier`, `certificate`, `homology_theory`, `linear_algebra_theory`, `observer`... | **2**: `solver`, `symbol_game` | 7 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`prompt_civilization`](../../../../omega_engine/crates/prompt_civilization) | **1**: `symbol_game` | _None (Root/Driver)_ | 9 files | Observables, Physics & Domain Extensions |
| [`q`](../../../../omega_engine/crates/q) | _None (Leaf)_ | _None (Root/Driver)_ | 1 files | State, Carrier & Symbol Game Primitives |
| [`quantum_physics`](../../../../omega_engine/crates/quantum_physics) | **2**: `homology_theory`, `linear_algebra_theory` | **10**: `conformance`, `dda`, `functional`, `homology_theory`, `linear_algebra_theory`... | 16 files | Observables, Physics & Domain Extensions |
| [`replay`](../../../../omega_engine/crates/replay) | _None (Leaf)_ | **6**: `certificate`, `dda`, `projection_obstruction`, `runtime`, `symbol_game`... | 2 files | Operators, Solvers & Execution Runtime |
| [`representation_theory`](../../../../omega_engine/crates/representation_theory) | _None (Leaf)_ | _None (Root/Driver)_ | 2 files | Pure Mathematical & Category Foundations |
| [`residuals`](../../../../omega_engine/crates/residuals) | **2**: `obstruction_theory`, `quantum_physics` | **8**: `dda`, `homology_theory`, `majorana`, `pipeline`, `projection_obstruction`... | 5 files | Functional Evaluation, Residuals & Obstruction Algebra |
| [`runtime`](../../../../omega_engine/crates/runtime) | **16**: `applications`, `certificate`, `contract_core`, `dda`, `engine`... | **1**: `pipeline` | 15 files | Operators, Solvers & Execution Runtime |
| [`search`](../../../../omega_engine/crates/search) | **1**: `functional` | _None (Root/Driver)_ | 28 files | Operators, Solvers & Execution Runtime |
| [`sheaf_theory`](../../../../omega_engine/crates/sheaf_theory) | **4**: `homology_theory`, `residuals`, `solver`, `type` | **1**: `epk` | 27 files | Pure Mathematical & Category Foundations |
| [`solver`](../../../../omega_engine/crates/solver) | **14**: `carrier`, `coboundary`, `dda`, `functional`, `homology_theory`... | **10**: `conformance`, `dda`, `engine`, `functional`, `linear_algebra_theory`... | 52 files | Operators, Solvers & Execution Runtime |
| [`state`](../../../../omega_engine/crates/state) | **1**: `carrier` | **4**: `carrier`, `projection_obstruction`, `solver`, `symbol_game` | 28 files | State, Carrier & Symbol Game Primitives |
| [`symbol_game`](../../../../omega_engine/crates/symbol_game) | **8**: `carrier`, `contract_core`, `engine`, `operator`, `projection_obstruction`... | **10**: `applications`, `dda`, `engine`, `operator`, `pipeline`... | 29 files | State, Carrier & Symbol Game Primitives |
| [`terminalizers`](../../../../omega_engine/crates/terminalizers) | **1**: `type` | **2**: `contract_core`, `dda` | 7 files | Operators, Solvers & Execution Runtime |
| [`topology_theory`](../../../../omega_engine/crates/topology_theory) | **2**: `homology_theory`, `quantum_physics` | _None (Root/Driver)_ | 7 files | Pure Mathematical & Category Foundations |
| [`topos_theory`](../../../../omega_engine/crates/topos_theory) | _None (Leaf)_ | _None (Root/Driver)_ | 18 files | Pure Mathematical & Category Foundations |
| [`trace`](../../../../omega_engine/crates/trace) | **1**: `dda` | **6**: `dda`, `engine`, `functional`, `meta`, `pipeline`... | 12 files | Operators, Solvers & Execution Runtime |
| [`type`](../../../../omega_engine/crates/type) | **5**: `engine`, `linear_algebra_theory`, `operator`, `replay`, `symbol_game` | **22**: `abstract_algebra_theory`, `category_theory`, `contract_core`, `dda`, `diagnostic`... | 45 files | State, Carrier & Symbol Game Primitives |
| [`witness`](../../../../omega_engine/crates/witness) | _None (Leaf)_ | _None (Root/Driver)_ | 2 files | Functional Evaluation, Residuals & Obstruction Algebra |

---

## 4. Exhaustive Crate Catalog (Folders, Files & Exact I/O Arrows)

### 1. Pure Mathematical & Category Foundations

#### Crate: [`omega_engine.crates.abstract_algebra_theory`](../../../../omega_engine/crates/abstract_algebra_theory)

- **Directory Path**: [`omega_engine/crates/abstract_algebra_theory`](../../../../omega_engine/crates/abstract_algebra_theory)
- **File Count**: `10` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_abstract_algebra_doc1.py`](../../../../py/omega_engine/_tests_unit/test_abstract_algebra_doc1.py)
  - [`omega_engine/_tests_unit/test_core_gaps.py`](../../../../py/omega_engine/_tests_unit/test_core_gaps.py)
  - [`omega_engine/_tests_unit/test_fidelity_identity.py`](../../../../py/omega_engine/_tests_unit/test_fidelity_identity.py)
  - [`omega_engine/_tests_unit/test_glue_wiring.py`](../../../../py/omega_engine/_tests_unit/test_glue_wiring.py)
  - [`omega_engine/_tests_unit/test_holonomy_package.py`](../../../../py/omega_engine/_tests_unit/test_holonomy_package.py)
  - [`omega_engine/_tests_unit/test_math_contracts_build.py`](../../../../py/omega_engine/_tests_unit/test_math_contracts_build.py)
  - [`omega_engine/_tests_unit/test_omega_py.py`](../../../../py/omega_engine/_tests_unit/test_omega_py.py)
  - [`omega_engine/_tests_unit/test_quotient_exact_cert.py`](../../../../py/omega_engine/_tests_unit/test_quotient_exact_cert.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/abstract_algebra_theory/
  ├── algebraic_field.py
  ├── algebraic_k_theory.py
  ├── cochain_complex.py
  ├── f29.py
  ├── finite_carrier.py
  ├── lawvere_impossibility.py
  ├── lie_algebras.py
  ├── phi1.py
  ├── quotient.py
  ├── smith_normal_form.py
  ```

#### Crate: [`omega_engine.crates.category_theory`](../../../../omega_engine/crates/category_theory)

- **Directory Path**: [`omega_engine/crates/category_theory`](../../../../omega_engine/crates/category_theory)
- **File Count**: `145` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
  - $\leftarrow$ [`omega_engine.crates.higher_category_theory`](../../../../omega_engine/crates/higher_category_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_categorical_swarm.py`](../../../../py/omega_engine/_tests_unit/test_categorical_swarm.py)
  - [`omega_engine/_tests_unit/test_evaluated_path_kernel_math_spine.py`](../../../../py/omega_engine/_tests_unit/test_evaluated_path_kernel_math_spine.py)
  - [`omega_engine/_tests_unit/test_higher_category_doc4.py`](../../../../py/omega_engine/_tests_unit/test_higher_category_doc4.py)
  - [`omega_engine/_tests_unit/test_hms_fukaya_seidel.py`](../../../../py/omega_engine/_tests_unit/test_hms_fukaya_seidel.py)
  - [`omega_engine/_tests_unit/test_omega_py.py`](../../../../py/omega_engine/_tests_unit/test_omega_py.py)
  - [`omega_engine/_tests_unit/test_transport_axis_refusals.py`](../../../../py/omega_engine/_tests_unit/test_transport_axis_refusals.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/category_theory/
  ├── abelian/abelian_category.py
  ├── abelian/additivity.py
  ├── abelian/chain_complex_category.py
  ├── abelian/derived_category.py
  ├── abelian/exact_category.py
  ├── abelian/homological_algebra.py
  ├── adjunction.py
  ├── adjunction/adjoint_functor_theorem.py
  ├── adjunction/adjunction.py
  ├── adjunction/coreflective_subcategory.py
  ├── adjunction/counit.py
  ├── adjunction/galois_connection.py
  ├── adjunction/hom_set_adjunction.py
  ├── adjunction/reflective_subcategory.py
  ├── adjunction/unit.py
  ├── arrow.py
  ├── bridges.py
  ├── cat_functor.py
  ├── category.py
  ├── category/arrow_category.py
  ├── category/category.py
  ├── category/coslice_category.py
  ├── category/discrete_category.py
  ├── category/discrete_fibration.py
  ├── category/fibered_category.py
  ├── category/opfibration.py
  ├── category/opposite.py
  ├── category/product_category.py
  ├── category/slice_category.py
  ├── category/small_category.py
  ├── category/sum_category.py
  ├── category/terminal_category.py
  ├── cauchy.py
  ├── coend.py
  ├── colimits.py
  ├── condensation.py
  ├── density_matrix_functor.py
  ├── eilenberg_moore.py
  ├── enriched/base_category.py
  ├── enriched/enriched_adjunction.py
  ├── enriched/enriched_category.py
  ├── enriched/enriched_functor.py
  ├── enriched/enriched_natural_transformation.py
  ├── enriched/enriched_presheaf.py
  ├── enriched/weighted_colimit.py
  ├── enriched/weighted_limit.py
  ├── family_category.py
  ├── finite_category.py
  ├── finite_category_builder.py
  ├── finite_category_validation.py
  ├── finite_profunctor.py
  ├── foundations/finite_set.py
  ├── foundations/function.py
  ├── foundations/hlevel.py
  ├── foundations/set.py
  ├── foundations/truncation.py
  ├── foundations/universe.py
  ├── free_category_instance.py
  ├── functor.py
  ├── functor/constant_functor.py
  ├── functor/copresheaf.py
  ├── functor/diagonal_functor.py
  ├── functor/equivalence_of_categories.py
  ├── functor/essentially_surjective.py
  ├── functor/faithful_functor.py
  ├── functor/forgetful_functor.py
  ├── functor/free_functor.py
  ├── functor/full_functor.py
  ├── functor/functor.py
  ├── functor/functor_category.py
  ├── functor/hom_functor.py
  ├── functor/horizontal_composition.py
  ├── functor/identity_functor.py
  ├── functor/isomorphism_of_categories.py
  ├── functor/nat_trans_components.py
  ├── functor/natural_transformation.py
  ├── functor/presheaf.py
  ├── functor/representable_functor.py
  ├── functor/vertical_composition.py
  ├── functor/yoneda.py
  ├── functor_composition.py
  ├── functor_runtime.py
  ├── grothendieck_construction.py
  ├── higher.py
  ├── higher_functor.py
  ├── hms_fukaya_seidel.py
  ├── hom_adjunction.py
  ├── hott_topos_bridge.py
  ├── invariants.py
  ├── kleisli_category.py
  ├── langlands_packet.py
  ├── lawvere.py
  ├── limits.py
  ├── limits_colimits/coend.py
  ├── limits_colimits/coequalizer.py
  ├── limits_colimits/cokernel_pair.py
  ├── limits_colimits/colimit.py
  ├── limits_colimits/cone.py
  ├── limits_colimits/coproduct.py
  ├── limits_colimits/density_comonad.py
  ├── limits_colimits/end.py
  ├── limits_colimits/equalizer.py
  ├── limits_colimits/initial_object.py
  ├── limits_colimits/kan_extension.py
  ├── limits_colimits/kernel_pair.py
  ├── limits_colimits/limit.py
  ├── limits_colimits/pointwise_kan_extension.py
  ├── limits_colimits/product.py
  ├── limits_colimits/pullback.py
  ├── limits_colimits/pushout.py
  ├── limits_colimits/terminal_object.py
  ├── monad.py
  ├── monad/algebra_for_monad.py
  ├── monad/coalgebra_for_comonad.py
  ├── monad/comonad.py
  ├── monad/distributive_law.py
  ├── monad/eilenberg_moore.py
  ├── monad/kleisli_category.py
  ├── monad/monad.py
  ├── monad/monad_transformer.py
  ├── monoidal/braided_monoidal.py
  ├── monoidal/cartesian_closed.py
  ├── monoidal/closed_monoidal.py
  ├── monoidal/cohomology_in_monoidal.py
  ├── monoidal/compact_closed.py
  ├── monoidal/monoidal_category.py
  ├── monoidal/monoidal_functor.py
  ├── monoidal/rigid_category.py
  ├── monoidal/symmetric_monoidal.py
  ├── monoidal/symmetric_monoidal_functor.py
  ├── monoidal/traced_monoidal.py
  ├── morphism.py
  ├── mssn_functor_bridge.py
  ├── natural_trans.py
  ├── natural_trans_composition.py
  ├── natural_transformation.py
  ├── nerve.py
  ├── operad.py
  ├── opposite_category.py
  ├── rewriting.py
  ├── simplicial_hott_bridge.py
  ├── topos_hott_model.py
  ├── transport.py
  ├── validation.py
  ├── zeta_functor.py
  ```

#### Crate: [`omega_engine.crates.deformation_theory`](../../../../omega_engine/crates/deformation_theory)

- **Directory Path**: [`omega_engine/crates/deformation_theory`](../../../../omega_engine/crates/deformation_theory)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - _Internal crate usage only_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/deformation_theory/
  ├── deformation_degree_conventions.md
  ├── mathematical_conventions.md
  ```

#### Crate: [`omega_engine.crates.higher_category_theory`](../../../../omega_engine/crates/higher_category_theory)

- **Directory Path**: [`omega_engine/crates/higher_category_theory`](../../../../omega_engine/crates/higher_category_theory)
- **File Count**: `74` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.category_theory`](../../../../omega_engine/crates/category_theory)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_categorical_swarm.py`](../../../../py/omega_engine/_tests_unit/test_categorical_swarm.py)
  - [`omega_engine/_tests_unit/test_higher_category_doc4.py`](../../../../py/omega_engine/_tests_unit/test_higher_category_doc4.py)
  - [`omega_engine/_tests_unit/test_omega_py.py`](../../../../py/omega_engine/_tests_unit/test_omega_py.py)
  - [`omega_engine/_tests_unit/test_transport_axis_refusals.py`](../../../../py/omega_engine/_tests_unit/test_transport_axis_refusals.py)
  - [`omega_engine/_tests_unit/test_transport_cone.py`](../../../../py/omega_engine/_tests_unit/test_transport_cone.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/higher_category_theory/
  ├── dg_categories/dg_category.py
  ├── dg_categories/dg_functor.py
  ├── dg_categories/dg_nerve.py
  ├── dg_categories/morita_equivalence.py
  ├── dg_categories/pretriangulated_dg_category.py
  ├── fibration.py
  ├── higher_category/bicategory.py
  ├── higher_category/infinity_category.py
  ├── higher_category/infinity_functor.py
  ├── higher_category/infinity_groupoid.py
  ├── higher_category/infinity_natural_transformation.py
  ├── higher_category/join.py
  ├── higher_category/omega_category.py
  ├── higher_category/opposite_infinity_category.py
  ├── higher_category/slice_infinity_category.py
  ├── higher_category/tetracategory.py
  ├── higher_category/tricategory.py
  ├── higher_category/two_category.py
  ├── higher_category/weak_omega_category.py
  ├── higher_category_boundary.py
  ├── infinity_one/ambient.py
  ├── infinity_one/cofiber.py
  ├── infinity_one/limits.py
  ├── infinity_one/pushout.py
  ├── model_category/bousfield_localization.py
  ├── model_category/cofibrant_replacement.py
  ├── model_category/cofibration.py
  ├── model_category/combinatorial_model_category.py
  ├── model_category/derived_functor.py
  ├── model_category/fibrant_replacement.py
  ├── model_category/fibration.py
  ├── model_category/homotopy_category.py
  ├── model_category/model_category.py
  ├── model_category/monoidal_model_category.py
  ├── model_category/quillen_adjunction.py
  ├── model_category/quillen_equivalence.py
  ├── model_category/simplicial_model_category.py
  ├── model_category/weak_equivalence.py
  ├── operads/algebra_over_operad.py
  ├── operads/bimodule_over_operad.py
  ├── operads/colored_operad.py
  ├── operads/infinity_operad.py
  ├── operads/kosa_duality.py
  ├── operads/little_cubes_operad.py
  ├── operads/nonsymmetric_operad.py
  ├── operads/operad.py
  ├── pro_objects/limit_cone.py
  ├── pro_objects/shadow_tower.py
  ├── simplicial/categorical_pattern.py
  ├── simplicial/complete_segal_space.py
  ├── simplicial/cosimplicial_object.py
  ├── simplicial/degeneracy_map.py
  ├── simplicial/face_map.py
  ├── simplicial/homotopy_nerve.py
  ├── simplicial/horn.py
  ├── simplicial/horn_lifting.py
  ├── simplicial/internal_hom_simplicial.py
  ├── simplicial/kan_complex.py
  ├── simplicial/nerve.py
  ├── simplicial/quasi_category_fibration.py
  ├── simplicial/quasicategory.py
  ├── simplicial/segal_space.py
  ├── simplicial/simplex.py
  ├── simplicial/simplicial_object.py
  ├── simplicial/simplicial_set.py
  ├── stable_infinity/heart.py
  ├── stable_infinity/loop_space.py
  ├── stable_infinity/spectrum.py
  ├── stable_infinity/stable_infinity_category.py
  ├── stable_infinity/suspension.py
  ├── stable_infinity/t_structure.py
  ├── stable_infinity/triangulated_category.py
  ├── tower.py
  ├── transport_cone.py
  ```

#### Crate: [`omega_engine.crates.holonomy_theory`](../../../../omega_engine/crates/holonomy_theory)

- **Directory Path**: [`omega_engine/crates/holonomy_theory`](../../../../omega_engine/crates/holonomy_theory)
- **File Count**: `8` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.conformance`](../../../../omega_engine/crates/conformance)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_engines_quantum.py`](../../../../py/omega_engine/_tests_unit/test_engines_quantum.py)
  - [`omega_engine/_tests_unit/test_holonomy_package.py`](../../../../py/omega_engine/_tests_unit/test_holonomy_package.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/holonomy_theory/
  ├── connection.py
  ├── covariant_derivative.py
  ├── curvature.py
  ├── diagnostics.py
  ├── gauge_transform.py
  ├── holonomy_curvature.py
  ├── laplacian.py
  ├── path_holonomy.py
  ```

#### Crate: [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)

- **Directory Path**: [`omega_engine/crates/homology_theory`](../../../../omega_engine/crates/homology_theory)
- **File Count**: `90` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.majorana`](../../../../omega_engine/crates/majorana)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.abstract_algebra_theory`](../../../../omega_engine/crates/abstract_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
  - $\leftarrow$ [`omega_engine.crates.conformance`](../../../../omega_engine/crates/conformance)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.higher_category_theory`](../../../../omega_engine/crates/higher_category_theory)
  - $\leftarrow$ [`omega_engine.crates.homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)
  - $\leftarrow$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.majorana`](../../../../omega_engine/crates/majorana)
  - $\leftarrow$ [`omega_engine.crates.observer`](../../../../omega_engine/crates/observer)
  - $\leftarrow$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\leftarrow$ [`omega_engine.crates.sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.topology_theory`](../../../../omega_engine/crates/topology_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py)
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_integration/test_network_coda_integration.py`](../../../../py/omega_engine/_tests_integration/test_network_coda_integration.py)
  - [`omega_engine/_tests_unit/test_airy_lefschetz_demo.py`](../../../../py/omega_engine/_tests_unit/test_airy_lefschetz_demo.py)
  - [`omega_engine/_tests_unit/test_cascade_solver.py`](../../../../py/omega_engine/_tests_unit/test_cascade_solver.py)
  - [`omega_engine/_tests_unit/test_cech_gate.py`](../../../../py/omega_engine/_tests_unit/test_cech_gate.py)
  - [`omega_engine/_tests_unit/test_chart_infinitesimal_gauge.py`](../../../../py/omega_engine/_tests_unit/test_chart_infinitesimal_gauge.py)
  - _...and 28 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/homology_theory/
  ├── adjacency.py
  ├── airy_lefschetz_demo.py
  ├── barcode.py
  ├── bottleneck_distance.py
  ├── boundary.py
  ├── boundary_map.py
  ├── boundary_trace.py
  ├── carrier.py
  ├── carrier_manifest.py
  ├── cech_gate.py
  ├── certificates.py
  ├── chain.py
  ├── chain_complex.py
  ├── chain_map.py
  ├── coboundary.py
  ├── cochain.py
  ├── cochain_adapter.py
  ├── cochain_complex.py
  ├── cochain_presentation.py
  ├── cochain_primitive_difference.py
  ├── cocycle.py
  ├── coefficient_domain.py
  ├── cohomology.py
  ├── cohomology_h1.py
  ├── contract_property_witnesses.py
  ├── covering_edge.py
  ├── cup_product.py
  ├── cycle.py
  ├── cycle_aware.py
  ├── cycle_space_projector.py
  ├── dgla.py
  ├── discrete_derham.py
  ├── error.py
  ├── errors.py
  ├── exact_carrier.py
  ├── exact_solve.py
  ├── family_bound.py
  ├── filtration.py
  ├── finite_cochain_complex.py
  ├── finite_directed_graph.py
  ├── finite_graph.py
  ├── finite_transport.py
  ├── genus_2_surface_hodge_benchmark.py
  ├── gf2_chain_complex.py
  ├── gf2_cochain_complex.py
  ├── gf2_homology.py
  ├── gf2_matrix.py
  ├── graph_carrier.py
  ├── graph_coloring_cohomology.py
  ├── graph_complex.py
  ├── hash.py
  ├── hashing.py
  ├── hodge_l1_l2_comparison_benchmark.py
  ├── homological_perturbation.py
  ├── homology.py
  ├── homology_class.py
  ├── ids.py
  ├── incidence.py
  ├── l_infinity_operad.py
  ├── lambda_graph.py
  ├── lefschetz.py
  ├── lefschetz_mc.py
  ├── lefschetz_thimble.py
  ├── matrix.py
  ├── maurer_cartan.py
  ├── numerical_dual_witness.py
  ├── observer_gauge.py
  ├── persistence_diagram.py
  ├── primal_residual.py
  ├── primitive_decomposition.py
  ├── qmatrix.py
  ├── quantum_states.py
  ├── quotient.py
  ├── replica_hierarchy.py
  ├── replica_hierarchy_validation.py
  ├── residual_gate.py
  ├── retraction_geometry.py
  ├── scalar.py
  ├── serialization.py
  ├── simplicial.py
  ├── smith_normal_form.py
  ├── snf_betti.py
  ├── thimble_state.py
  ├── transfer.py
  ├── transition_scorer.py
  ├── trichotomy_witness.py
  ├── upper_triangular_pairs.py
  ├── vietoris_rips.py
  ├── weighted_l1_norm.py
  ├── witness.py
  ```

#### Crate: [`omega_engine.crates.homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)

- **Directory Path**: [`omega_engine/crates/homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)
- **File Count**: `23` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.abstract_algebra_theory`](../../../../omega_engine/crates/abstract_algebra_theory)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.category_theory`](../../../../omega_engine/crates/category_theory)
  - $\leftarrow$ [`omega_engine.crates.higher_category_theory`](../../../../omega_engine/crates/higher_category_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_fidelity_identity.py`](../../../../py/omega_engine/_tests_unit/test_fidelity_identity.py)
  - [`omega_engine/_tests_unit/test_glue_wiring.py`](../../../../py/omega_engine/_tests_unit/test_glue_wiring.py)
  - [`omega_engine/_tests_unit/test_homotopy_doc5.py`](../../../../py/omega_engine/_tests_unit/test_homotopy_doc5.py)
  - [`omega_engine/_tests_unit/test_omega_py.py`](../../../../py/omega_engine/_tests_unit/test_omega_py.py)
  - [`omega_engine/_tests_unit/test_primitive_difference.py`](../../../../py/omega_engine/_tests_unit/test_primitive_difference.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/homotopy_type_theory/
  ├── a_infinity.py
  ├── difference.py
  ├── empty_type.py
  ├── higher_inductive_type.py
  ├── hott_boundary.py
  ├── identity.py
  ├── identity_type.py
  ├── natural_numbers.py
  ├── pi_type.py
  ├── primitive_difference.py
  ├── propositional_truncation.py
  ├── quasi_category.py
  ├── quotient_identity.py
  ├── set_quotient.py
  ├── sigma_type.py
  ├── substitution.py
  ├── sum_type.py
  ├── tower.py
  ├── truncation.py
  ├── truncation_hlevel.py
  ├── types.py
  ├── unit_type.py
  ├── univalence.py
  ```

#### Crate: [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)

- **Directory Path**: [`omega_engine/crates/linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
- **File Count**: `53` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.dual_home`](../../../../omega_engine/crates/dual_home)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\leftarrow$ [`omega_engine.crates.observable`](../../../../omega_engine/crates/observable)
  - $\leftarrow$ [`omega_engine.crates.observer`](../../../../omega_engine/crates/observer)
  - $\leftarrow$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_coda_foc_10_derivations.py`](../../../../py/omega_engine/_tests_unit/test_coda_foc_10_derivations.py)
  - [`omega_engine/_tests_unit/test_dual_home_gates_wave_e.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_gates_wave_e.py)
  - [`omega_engine/_tests_unit/test_dual_home_wave_a.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_wave_a.py)
  - [`omega_engine/_tests_unit/test_engine_ports.py`](../../../../py/omega_engine/_tests_unit/test_engine_ports.py)
  - [`omega_engine/_tests_unit/test_fqm_engine.py`](../../../../py/omega_engine/_tests_unit/test_fqm_engine.py)
  - [`omega_engine/_tests_unit/test_linear_algebra_doc5.py`](../../../../py/omega_engine/_tests_unit/test_linear_algebra_doc5.py)
  - [`omega_engine/_tests_unit/test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_omega_engines_audit.py`](../../../../py/omega_engine/_tests_unit/test_omega_engines_audit.py)
  - _...and 9 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/linear_algebra_theory/
  ├── basic_matrix.py
  ├── basis.py
  ├── change_basis.py
  ├── channel.py
  ├── choice.py
  ├── complex_matrix.py
  ├── connection_laplacian.py
  ├── contract_property_witnesses.py
  ├── coordinate_additivity.py
  ├── covariant_matrix.py
  ├── density.py
  ├── dual_certificate.py
  ├── eigen.py
  ├── exact.py
  ├── gram_schmidt.py
  ├── gram_schmidt_proto.py
  ├── graph_laplacian.py
  ├── hermitian_mul.py
  ├── hermitian_mul_blocked.py
  ├── hodge_decomposition.py
  ├── holonomy.py
  ├── homology_basis.py
  ├── image_kernel.py
  ├── incidence_matrix.py
  ├── l1_additivity.py
  ├── l1_classification_theorems.py
  ├── l1_native_decomposition.py
  ├── l1_seminorm.py
  ├── l1_universality.py
  ├── lawvere_impossibility.py
  ├── lie_algebras.py
  ├── linear_map.py
  ├── matrix_props.py
  ├── module.py
  ├── norm.py
  ├── operator_distance.py
  ├── primitive_difference.py
  ├── projector.py
  ├── proof.py
  ├── rank.py
  ├── scalars.py
  ├── schatten.py
  ├── sealed_matrix_recovery.py
  ├── self_adjoint.py
  ├── similarity.py
  ├── smith_normal_form.py
  ├── sparse_operator.py
  ├── support_operations.py
  ├── vec_category.py
  ├── vec_monoidal.py
  ├── vec_types.py
  ├── vector.py
  ├── vector_space.py
  ```

#### Crate: [`omega_engine.crates.obstruction_theory`](../../../../omega_engine/crates/obstruction_theory)

- **Directory Path**: [`omega_engine/crates/obstruction_theory`](../../../../omega_engine/crates/obstruction_theory)
- **File Count**: `3` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
- **External Repository Consumers**:
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_unit/test_coda_foc_10_derivations.py`](../../../../py/omega_engine/_tests_unit/test_coda_foc_10_derivations.py)
  - [`omega_engine/_tests_unit/test_fw5_verify_coherence_at.py`](../../../../py/omega_engine/_tests_unit/test_fw5_verify_coherence_at.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/obstruction_theory/
  ├── coherence.py
  ├── levels_crosswalk.py
  ├── projection_obstruction_engine.py
  ```

#### Crate: [`omega_engine.crates.representation_theory`](../../../../omega_engine/crates/representation_theory)

- **Directory Path**: [`omega_engine/crates/representation_theory`](../../../../omega_engine/crates/representation_theory)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_unit/test_so_k_3cell_benchmark.py`](../../../../py/omega_engine/_tests_unit/test_so_k_3cell_benchmark.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/representation_theory/
  ├── mathematical_conventions.md
  ├── so_k_3cell_benchmark.py
  ```

#### Crate: [`omega_engine.crates.sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)

- **Directory Path**: [`omega_engine/crates/sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)
- **File Count**: `27` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_unit/test_cascade_solver.py`](../../../../py/omega_engine/_tests_unit/test_cascade_solver.py)
  - [`omega_engine/_tests_unit/test_cech_gate.py`](../../../../py/omega_engine/_tests_unit/test_cech_gate.py)
  - [`omega_engine/_tests_unit/test_coda_foc_10_derivations.py`](../../../../py/omega_engine/_tests_unit/test_coda_foc_10_derivations.py)
  - [`omega_engine/_tests_unit/test_evaluated_path_kernel_math_spine.py`](../../../../py/omega_engine/_tests_unit/test_evaluated_path_kernel_math_spine.py)
  - [`omega_engine/_tests_unit/test_restriction_commute.py`](../../../../py/omega_engine/_tests_unit/test_restriction_commute.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/sheaf_theory/
  ├── cech_gate.py
  ├── finite.py
  ├── presheaf_colimit_benchmark.py
  ├── sheaf/cech_cohomology.py
  ├── sheaf/cech_complex.py
  ├── sheaf/coverage.py
  ├── sheaf/covering_sieve.py
  ├── sheaf/grothendieck_topology.py
  ├── sheaf/hypercover.py
  ├── sheaf/pretopology.py
  ├── sheaf/separated_presheaf.py
  ├── sheaf/sheaf_cohomology.py
  ├── sheaf/sheaf_of_abelian_groups.py
  ├── sheaf/sheaf_of_chain_complexes.py
  ├── sheaf/sheaf_of_modules.py
  ├── sheaf/sheaf_of_rings.py
  ├── sheaf/sheaf_on_site.py
  ├── sheaf/sheafification.py
  ├── sheaf/site.py
  ├── sheaf_theory/presheaf/finite_category.py
  ├── sheaf_theory/presheaf/kripke_joyal.py
  ├── sheaf_theory/presheaf/sieve.py
  ├── sheaf_theory/presheaf/sieve_algebra.py
  ├── sheaf_theory/restriction.py
  ├── sheaf_theory/section.py
  ├── sheaf_theory/sheaf_complex.py
  ├── sheaf_theory/stalk.py
  ```

#### Crate: [`omega_engine.crates.topology_theory`](../../../../omega_engine/crates/topology_theory)

- **Directory Path**: [`omega_engine/crates/topology_theory`](../../../../omega_engine/crates/topology_theory)
- **File Count**: `7` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_hms_fukaya_seidel.py`](../../../../py/omega_engine/_tests_unit/test_hms_fukaya_seidel.py)
  - [`omega_engine/_tests_unit/test_math_contracts_build.py`](../../../../py/omega_engine/_tests_unit/test_math_contracts_build.py)
  - [`omega_engine/_tests_unit/test_picard_lefschetz.py`](../../../../py/omega_engine/_tests_unit/test_picard_lefschetz.py)
  - [`omega_engine/_tests_unit/test_stub_modules.py`](../../../../py/omega_engine/_tests_unit/test_stub_modules.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/topology_theory/
  ├── atiyah_hirzebruch_spectral_sequence.py
  ├── fiber.py
  ├── fiber_bundle.py
  ├── fiber_sequence.py
  ├── fibration.py
  ├── picard_lefschetz.py
  ├── postnikov_tower.py
  ```

#### Crate: [`omega_engine.crates.topos_theory`](../../../../omega_engine/crates/topos_theory)

- **Directory Path**: [`omega_engine/crates/topos_theory`](../../../../omega_engine/crates/topos_theory)
- **File Count**: `18` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - _Internal crate usage only_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/topos_theory/
  ├── stacks/descent_data.py
  ├── stacks/effective_descent.py
  ├── stacks/gerbe.py
  ├── stacks/moduli_stack.py
  ├── stacks/monoidal_stack.py
  ├── stacks/prestack.py
  ├── stacks/stack.py
  ├── topos/classifying_topos.py
  ├── topos/cohomology_of_topos.py
  ├── topos/elementary_topos.py
  ├── topos/geometric_morphism.py
  ├── topos/grothendieck_topos.py
  ├── topos/lawvere_tierney_topology.py
  ├── topos/logical_morphism.py
  ├── topos/point_of_topos.py
  ├── topos/power_object.py
  ├── topos/sheafification_modality.py
  ├── topos/subobject_classifier.py
  ```

### 2. State, Carrier & Symbol Game Primitives

#### Crate: [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)

- **Directory Path**: [`omega_engine/crates/carrier`](../../../../omega_engine/crates/carrier)
- **File Count**: `6` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.state`](../../../../omega_engine/crates/state)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.state`](../../../../omega_engine/crates/state)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_engine_carrier.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_carrier.py)
  - [`omega_engine/_tests_unit/test_omega_engine_factories.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_factories.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_trace_norm_and_holonomy_vectors.py`](../../../../py/omega_engine/_tests_unit/test_trace_norm_and_holonomy_vectors.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/carrier/
  ├── airy_carrier.py
  ├── base/car_base.py
  ├── carrier.py
  ├── cochain_carrier.py
  ├── codaq_carriers.py
  ├── factory.py
  ```

#### Crate: [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)

- **Directory Path**: [`omega_engine/crates/contract_core`](../../../../omega_engine/crates/contract_core)
- **File Count**: `17` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.terminalizers`](../../../../omega_engine/crates/terminalizers)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)
  - $\leftarrow$ [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
  - $\leftarrow$ [`omega_engine.crates.packet`](../../../../omega_engine/crates/packet)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_atlas_reconciliation_python.py`](../../../../py/omega_engine/_tests_unit/test_atlas_reconciliation_python.py)
  - [`omega_engine/_tests_unit/test_contract_core.py`](../../../../py/omega_engine/_tests_unit/test_contract_core.py)
  - [`omega_engine/_tests_unit/test_nomos_urn.py`](../../../../py/omega_engine/_tests_unit/test_nomos_urn.py)
  - [`omega_engine/_tests_unit/test_replay_authority_firewall.py`](../../../../py/omega_engine/_tests_unit/test_replay_authority_firewall.py)
  - [`omega_engine/_tests_unit/test_validate.py`](../../../../py/omega_engine/_tests_unit/test_validate.py)
  - [`omega_engine/moscow/govt/contracts/kinds.py`](../../../../py/omega_engine_governance/contracts/kinds.py)
  - [`omega_engine/moscow/govt/contracts/schema.py`](../../../../py/omega_engine_governance/contracts/schema.py)
  - [`omega_engine/moscow/govt/contracts/sealed.py`](../../../../py/omega_engine_governance/contracts/sealed.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/contract_core/
  ├── atlas_reconciliation/cochain_validity.py
  ├── atlas_reconciliation/congruence_core.py
  ├── atlas_reconciliation/governance.py
  ├── atlas_reconciliation/identity_witness.py
  ├── atlas_reconciliation/primitive_difference.py
  ├── atlas_reconciliation/row.py
  ├── atlas_reconciliation/terminalize.py
  ├── atlas_reconciliation/validator.py
  ├── kinds.py
  ├── nomos_urn.py
  ├── registry/v1_loader.py
  ├── registry/v1_types.py
  ├── registry/v1_validate.py
  ├── registry/v1_vocabulary.py
  ├── schema.py
  ├── sealed.py
  ├── validate.py
  ```

#### Crate: [`omega_engine.crates.majorana`](../../../../omega_engine/crates/majorana)

- **Directory Path**: [`omega_engine/crates/majorana`](../../../../omega_engine/crates/majorana)
- **File Count**: `32` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_integration/test_codaq_omega_engine_integration.py`](../../../../py/omega_engine/_tests_integration/test_codaq_omega_engine_integration.py)
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_integration/test_quantum_coda_integration.py`](../../../../py/omega_engine/_tests_integration/test_quantum_coda_integration.py)
  - [`omega_engine/_tests_unit/test_classifier.py`](../../../../py/omega_engine/_tests_unit/test_classifier.py)
  - [`omega_engine/_tests_unit/test_exact_algebraic_verifier.py`](../../../../py/omega_engine/_tests_unit/test_exact_algebraic_verifier.py)
  - [`omega_engine/_tests_unit/test_gf2_matrix.py`](../../../../py/omega_engine/_tests_unit/test_gf2_matrix.py)
  - [`omega_engine/_tests_unit/test_graph_complex.py`](../../../../py/omega_engine/_tests_unit/test_graph_complex.py)
  - _...and 10 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/majorana/
  ├── adapters/graph_to_complex.py
  ├── artifacts/certificate_ledger.jsonl
  ├── artifacts/demo_output.json
  ├── artifacts/ledger_verification.json
  ├── artifacts/local_test_receipt.json
  ├── artifacts/microsoft_bridge_note.md
  ├── artifacts/tetron_homology_report.json
  ├── carriers/parity_carrier.py
  ├── carriers/surface_carrier.py
  ├── carriers/tetron_carrier.py
  ├── certificates/diff.py
  ├── certificates/ledger.py
  ├── core/basic_matrix.py
  ├── core/gf2_matrix.py
  ├── core/gf2_schema.py
  ├── demos/ambiguity_demo.py
  ├── demos/demo.py
  ├── demos/gallery_demo.py
  ├── demos/ising_demo.py
  ├── demos/kitaev_majorana_benchmark.py
  ├── demos/kitaev_ring_majorana_benchmark.py
  ├── demos/microsoft_majorana_braiding_benchmark.py
  ├── demos/tetron_homology_benchmark.py
  ├── demos/tgp_demo.py
  ├── engines/classifier.py
  ├── engines/exact_algebraic_verifier.py
  ├── engines/harmonic.py
  ├── engines/terminalizer.py
  ├── engines/trace.py
  ├── evaluators/dashboard.py
  ├── majorana_cohomology_bridge.py
  ├── operators/demo.py
  ```

#### Crate: [`omega_engine.crates.ontology_pd`](../../../../omega_engine/crates/ontology_pd)

- **Directory Path**: [`omega_engine/crates/ontology_pd`](../../../../omega_engine/crates/ontology_pd)
- **File Count**: `6` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_oe_v03_god_code.py`](../../../../py/omega_engine/_tests_unit/test_oe_v03_god_code.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/ontology_pd/
  ├── cell_attach_req.py
  ├── dda_record.py
  ├── lex_score.py
  ├── productivity_gate.py
  ├── residual_declaration.py
  ├── two_rule_tick.py
  ```

#### Crate: [`omega_engine.crates.packet`](../../../../omega_engine/crates/packet)

- **Directory Path**: [`omega_engine/crates/packet`](../../../../omega_engine/crates/packet)
- **File Count**: `3` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_replay_authority_firewall.py`](../../../../py/omega_engine/_tests_unit/test_replay_authority_firewall.py)
  - [`omega_engine_operations/tests/swarm_control/test_pass4_authority_fences.py`](../../../../py/omega_engine_operations/tests/swarm_control/test_pass4_authority_fences.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/packet/
  ├── base/pkt_base.py
  ├── oesos_dda_lifecycle.py
  ├── packet.py
  ```

#### Crate: [`omega_engine.crates.prime`](../../../../omega_engine/crates/prime)

- **Directory Path**: [`omega_engine/crates/prime`](../../../../omega_engine/crates/prime)
- **File Count**: `6` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_dda_prime.py`](../../../../py/omega_engine/_tests_unit/test_dda_prime.py)
  - [`omega_engine/_tests_unit/test_prime_triad_oesos.py`](../../../../py/omega_engine/_tests_unit/test_prime_triad_oesos.py)
  - [`omega_engine/_tests_unit/test_rabbit_intake.py`](../../../../py/omega_engine/_tests_unit/test_rabbit_intake.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/prime/
  ├── conventions.md
  ├── intake_trace.py
  ├── prime_000.py
  ├── prime_001.py
  ├── prime_002.py
  ├── prime_minus_one.py
  ```

#### Crate: [`omega_engine.crates.q`](../../../../omega_engine/crates/q)

- **Directory Path**: [`omega_engine/crates/q`](../../../../omega_engine/crates/q)
- **File Count**: `1` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_gtq_ascent_replay.py`](../../../../py/omega_engine/_tests_unit/test_gtq_ascent_replay.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/q/
  ├── gtq_ascent.py
  ```

#### Crate: [`omega_engine.crates.state`](../../../../omega_engine/crates/state)

- **Directory Path**: [`omega_engine/crates/state`](../../../../omega_engine/crates/state)
- **File Count**: `28` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_stub_modules.py`](../../../../py/omega_engine/_tests_unit/test_stub_modules.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/state/
  ├── airy_state.py
  ├── application_convergence.py
  ├── cochain_state.py
  ├── delta2_closure.py
  ├── gtla_t26_glue.py
  ├── gtoc1_classifier.py
  ├── gtoc2_degree_shift.py
  ├── gtoc3_lift_license.py
  ├── gtoc4_transition_coverage.py
  ├── gtoc6_defect_terminalization.py
  ├── gtoc7_migration_bundle.py
  ├── gtoc8_import_oracle_firewall.py
  ├── gtoc_corpus_migration.py
  ├── gtoc_foundations_registry.py
  ├── gtoc_gtla_protocol.py
  ├── gtoc_gtla_run_receipt.py
  ├── published_series_agreement.py
  ├── research_claim_binding.py
  ├── research_program_common.py
  ├── residual_receipt.py
  ├── software_change_profile.py
  ├── sprint_governance.py
  ├── task_admission.py
  ├── terminal_status.py
  ├── tests/README.md
  ├── tolerance_profile.py
  ├── unknown_status.py
  ├── witness_receipt_dag.py
  ```

#### Crate: [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)

- **Directory Path**: [`omega_engine/crates/symbol_game`](../../../../omega_engine/crates/symbol_game)
- **File Count**: `29` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
  - $\to$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\to$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\to$ [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)
  - $\to$ [`omega_engine.crates.state`](../../../../omega_engine/crates/state)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.prompt_civilization`](../../../../omega_engine/crates/prompt_civilization)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_canonical_packets.py`](../../../../py/omega_engine/_tests_unit/test_canonical_packets.py)
  - [`omega_engine/_tests_unit/test_coda_adapter.py`](../../../../py/omega_engine/_tests_unit/test_coda_adapter.py)
  - [`omega_engine/_tests_unit/test_code_change_proposal_packets.py`](../../../../py/omega_engine/_tests_unit/test_code_change_proposal_packets.py)
  - [`omega_engine/_tests_unit/test_fable_long_horizon_task_packet.py`](../../../../py/omega_engine/_tests_unit/test_fable_long_horizon_task_packet.py)
  - [`omega_engine/_tests_unit/test_gate11_residual_dual.py`](../../../../py/omega_engine/_tests_unit/test_gate11_residual_dual.py)
  - [`omega_engine/_tests_unit/test_llm_turn_packets.py`](../../../../py/omega_engine/_tests_unit/test_llm_turn_packets.py)
  - [`omega_engine/_tests_unit/test_oesos_evidence_bundle.py`](../../../../py/omega_engine/_tests_unit/test_oesos_evidence_bundle.py)
  - [`omega_engine/_tests_unit/test_orchestrator.py`](../../../../py/omega_engine/_tests_unit/test_orchestrator.py)
  - _...and 21 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/symbol_game/
  ├── canonical.py
  ├── code_change_proposal_cli.py
  ├── code_change_proposal_packets.py
  ├── demo.py
  ├── evidence/autoskill_self_audit.md
  ├── evidence/verification_receipt.md
  ├── fixtures/finite_csp.py
  ├── fixtures/gate11_residual_dual.py
  ├── gate11_loop_cli.py
  ├── learning_policy.py
  ├── llm_turn_cli.py
  ├── llm_turn_packets.py
  ├── obstruction.py
  ├── oesos_evidence_bundle.py
  ├── packets.py
  ├── problem_builders/airy_problem.py
  ├── problem_builders/coda_problem.py
  ├── research_claim_packets.py
  ├── research_packets.py
  ├── research_run_root.py
  ├── retained_profile_cec_bridge.py
  ├── schemas/candidate_artifact_v1.schema.json
  ├── schemas/code_change_proposal_v1.schema.json
  ├── schemas/evaluation_receipt_v1.schema.json
  ├── schemas/llm_turn_v1.schema.json
  ├── schemas/packet_envelope_v2.schema.json
  ├── schemas/rust_prime_host_description_v1.schema.json
  ├── schemas/rust_prime_host_outcome_v1.schema.json
  ├── schemas/rust_prime_host_request_v1.schema.json
  ```

#### Crate: [`omega_engine.crates.type`](../../../../omega_engine/crates/type)

- **Directory Path**: [`omega_engine/crates/type`](../../../../omega_engine/crates/type)
- **File Count**: `45` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.abstract_algebra_theory`](../../../../omega_engine/crates/abstract_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.category_theory`](../../../../omega_engine/crates/category_theory)
  - $\leftarrow$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.diagnostic`](../../../../omega_engine/crates/diagnostic)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
  - $\leftarrow$ [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.higher_category_theory`](../../../../omega_engine/crates/higher_category_theory)
  - $\leftarrow$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\leftarrow$ [`omega_engine.crates.homotopy_type_theory`](../../../../omega_engine/crates/homotopy_type_theory)
  - $\leftarrow$ [`omega_engine.crates.invariant`](../../../../omega_engine/crates/invariant)
  - $\leftarrow$ [`omega_engine.crates.lift`](../../../../omega_engine/crates/lift)
  - $\leftarrow$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\leftarrow$ [`omega_engine.crates.terminalizers`](../../../../omega_engine/crates/terminalizers)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/epk_test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/epk_test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_abstract_algebra_doc1.py`](../../../../py/omega_engine/_tests_unit/test_abstract_algebra_doc1.py)
  - [`omega_engine/_tests_unit/test_authority_guards.py`](../../../../py/omega_engine/_tests_unit/test_authority_guards.py)
  - [`omega_engine/_tests_unit/test_axis_adapter.py`](../../../../py/omega_engine/_tests_unit/test_axis_adapter.py)
  - [`omega_engine/_tests_unit/test_budget_unknown_legality.py`](../../../../py/omega_engine/_tests_unit/test_budget_unknown_legality.py)
  - [`omega_engine/_tests_unit/test_cech_gate.py`](../../../../py/omega_engine/_tests_unit/test_cech_gate.py)
  - [`omega_engine/_tests_unit/test_coda_domain_worker_wave_c.py`](../../../../py/omega_engine/_tests_unit/test_coda_domain_worker_wave_c.py)
  - [`omega_engine/_tests_unit/test_dda_experimental_z.py`](../../../../py/omega_engine/_tests_unit/test_dda_experimental_z.py)
  - _...and 44 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/type/
  ├── algo_prime.py
  ├── alpha_types.py
  ├── anomalon.py
  ├── banach_presheaf_types.py
  ├── base/typ_base.py
  ├── base_types.py
  ├── causal_poset.py
  ├── coda_engine.py
  ├── constants.py
  ├── cycle_aware.py
  ├── engine_invariants.py
  ├── engine_io.py
  ├── everett.py
  ├── evidence.py
  ├── finite_directed_graph.py
  ├── finite_poset.py
  ├── gauge_types.py
  ├── network_simplex_error.py
  ├── network_simplex_graph.py
  ├── network_simplex_solution.py
  ├── obs_ledger.py
  ├── obstruction_branch.py
  ├── obstruction_runtime.py
  ├── outcome.py
  ├── packed_hermitian.py
  ├── packets.py
  ├── primitive_difference.py
  ├── prompt_diagnosis.py
  ├── prompt_intake.py
  ├── qm_density.py
  ├── qm_engine.py
  ├── quantum_states.py
  ├── quotient.py
  ├── refusal.py
  ├── residual.py
  ├── runtime_axes.py
  ├── solver_evidence.py
  ├── solver_kernel.py
  ├── structural_compress.py
  ├── structural_manifest.py
  ├── symgame.py
  ├── terminal.py
  ├── type.py
  ├── wired.py
  ├── witness.py
  ```

### 3. Functional Evaluation, Residuals & Obstruction Algebra

#### Crate: [`omega_engine.crates.boundary`](../../../../omega_engine/crates/boundary)

- **Directory Path**: [`omega_engine/crates/boundary`](../../../../omega_engine/crates/boundary)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/boundary/
  ├── base/bnd_base.py
  ├── boundary.py
  ```

#### Crate: [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)

- **Directory Path**: [`omega_engine/crates/certificate`](../../../../omega_engine/crates/certificate)
- **File Count**: `6` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.packet`](../../../../omega_engine/crates/packet)
  - $\to$ [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_po000_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_po000_e2e.py)
  - [`omega_engine/_tests_e2e/test_workflow_replay_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_workflow_replay_e2e.py)
  - [`omega_engine/_tests_integration/test_po000_integration.py`](../../../../py/omega_engine/_tests_integration/test_po000_integration.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py`](../../../../py/omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py)
  - [`omega_engine/_tests_unit/test_po000_unit.py`](../../../../py/omega_engine/_tests_unit/test_po000_unit.py)
  - [`omega_engine/_tests_unit/test_rabbit_intake_decomposition_smoke.py`](../../../../py/omega_engine/_tests_unit/test_rabbit_intake_decomposition_smoke.py)
  - [`omega_engine/_tests_unit/test_replay_authority_firewall.py`](../../../../py/omega_engine/_tests_unit/test_replay_authority_firewall.py)
  - _...and 1 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/certificate/
  ├── base/cert_base.py
  ├── cert_dual_witness.py
  ├── cert_hodge_checker.py
  ├── certificate.py
  ├── rabbit_intake_certificates.py
  ├── verify_certificate.py
  ```

#### Crate: [`omega_engine.crates.coboundary`](../../../../omega_engine/crates/coboundary)

- **Directory Path**: [`omega_engine/crates/coboundary`](../../../../omega_engine/crates/coboundary)
- **File Count**: `0` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **External Repository Consumers**:
  - _Internal crate usage only_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/coboundary/
  ```

#### Crate: [`omega_engine.crates.conformance`](../../../../omega_engine/crates/conformance)

- **Directory Path**: [`omega_engine/crates/conformance`](../../../../omega_engine/crates/conformance)
- **File Count**: `12` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.holonomy_theory`](../../../../omega_engine/crates/holonomy_theory)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_catches_the_historical_defects.py`](../../../../py/omega_engine/_tests_unit/test_catches_the_historical_defects.py)
  - [`omega_engine/_tests_unit/test_gate_is_report_only.py`](../../../../py/omega_engine/_tests_unit/test_gate_is_report_only.py)
  - [`omega_engine/_tests_unit/test_trace_norm_and_holonomy_vectors.py`](../../../../py/omega_engine/_tests_unit/test_trace_norm_and_holonomy_vectors.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/conformance/
  ├── decode.py
  ├── gate.py
  ├── readme.md
  ├── residuals.py
  ├── runner.py
  ├── vectors/betti.json
  ├── vectors/dda_cascade.json
  ├── vectors/holonomy.json
  ├── vectors/interference.json
  ├── vectors/phi1.json
  ├── vectors/trace_norm_quotient.json
  ├── vectors/wigner_yanase.json
  ```

#### Crate: [`omega_engine.crates.diagnostic`](../../../../omega_engine/crates/diagnostic)

- **Directory Path**: [`omega_engine/crates/diagnostic`](../../../../omega_engine/crates/diagnostic)
- **File Count**: `6` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_engine_ports.py`](../../../../py/omega_engine/_tests_unit/test_engine_ports.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py`](../../../../py/omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py)
  - [`omega_engine/_tests_unit/test_po000_unit.py`](../../../../py/omega_engine/_tests_unit/test_po000_unit.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/diagnostic/
  ├── base/diag_base.py
  ├── diag_primal_dual_lp.py
  ├── diag_qm_density.py
  ├── diag_qm_gomc.py
  ├── diagnostic.py
  ├── generate_figures.py
  ```

#### Crate: [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)

- **Directory Path**: [`omega_engine/crates/evaluator`](../../../../omega_engine/crates/evaluator)
- **File Count**: `12` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/epk_test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/epk_test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_dual_witness_solver.py`](../../../../py/omega_engine/_tests_unit/test_dual_witness_solver.py)
  - [`omega_engine/_tests_unit/test_engine_domain_worker_spine.py`](../../../../py/omega_engine/_tests_unit/test_engine_domain_worker_spine.py)
  - [`omega_engine/_tests_unit/test_finite_cochain_obstruction.py`](../../../../py/omega_engine/_tests_unit/test_finite_cochain_obstruction.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_omega_solvers.py`](../../../../py/omega_engine/_tests_unit/test_omega_solvers.py)
  - [`omega_engine/_tests_unit/test_solver_hardening.py`](../../../../py/omega_engine/_tests_unit/test_solver_hardening.py)
  - _...and 3 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/evaluator/
  ├── base/eval_base.py
  ├── base/evaluator_base.py
  ├── dual_acceptance.py
  ├── eval_dual_witness.py
  ├── eval_engine_output.py
  ├── eval_hodge_certificate.py
  ├── eval_lggr_soundness.py
  ├── eval_obstruction.py
  ├── eval_projection_obstruction.py
  ├── eval_qm_state.py
  ├── eval_solver_evidence.py
  ├── evaluator.py
  ```

#### Crate: [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)

- **Directory Path**: [`omega_engine/crates/functional`](../../../../omega_engine/crates/functional)
- **File Count**: `51` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.conformance`](../../../../omega_engine/crates/conformance)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.dual_home`](../../../../omega_engine/crates/dual_home)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.search`](../../../../omega_engine/crates/search)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_codaq_pipeline_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_codaq_pipeline_e2e.py)
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_integration/test_network_coda_integration.py`](../../../../py/omega_engine/_tests_integration/test_network_coda_integration.py)
  - [`omega_engine/_tests_unit/epk_test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/epk_test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_core_gaps.py`](../../../../py/omega_engine/_tests_unit/test_core_gaps.py)
  - [`omega_engine/_tests_unit/test_degree_generic_residual.py`](../../../../py/omega_engine/_tests_unit/test_degree_generic_residual.py)
  - [`omega_engine/_tests_unit/test_degree_k_phi_lp.py`](../../../../py/omega_engine/_tests_unit/test_degree_k_phi_lp.py)
  - [`omega_engine/_tests_unit/test_dual_home_gates_wave_e.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_gates_wave_e.py)
  - _...and 23 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/functional/
  ├── aggregation.py
  ├── base/fn_base.py
  ├── base/functional_base.py
  ├── base/functional_factory.py
  ├── born_probabilities.py
  ├── closure_defect.py
  ├── closure_regime.py
  ├── cohomology_norms.py
  ├── contract_descriptors.py
  ├── contract_property_witnesses.py
  ├── degree_k_phi.py
  ├── density_from_h1.py
  ├── density_lift.py
  ├── diagnostic_vector.py
  ├── distinguishability.py
  ├── dual_verification.py
  ├── dual_witness.py
  ├── dual_witness_proto.py
  ├── evaluation_hierarchy.py
  ├── exact_repair.py
  ├── factory.py
  ├── fn_obstruction.py
  ├── fn_qm_entropy.py
  ├── fn_xi_witness.py
  ├── gamma2.py
  ├── geometry.py
  ├── hashes.py
  ├── higher_simplex_assembly.py
  ├── l1_l2_boundary.py
  ├── l1_norm.py
  ├── l1_seminorm.py
  ├── localization.py
  ├── mub_feasibility_wall.py
  ├── nonlinear_obstruction.py
  ├── norms.py
  ├── observer.py
  ├── observer_comparison.py
  ├── observer_family.py
  ├── observer_quotient.py
  ├── obstruction_mass.py
  ├── phi.py
  ├── phi1.py
  ├── po014_minimax.py
  ├── quantum_gaps.py
  ├── quotient_mass.py
  ├── trace_norm_quotient.py
  ├── transport_amplitude.py
  ├── trichotomy.py
  ├── xi.py
  ├── xi_diagnostic.py
  ├── xi_proto.py
  ```

#### Crate: [`omega_engine.crates.invariant`](../../../../omega_engine/crates/invariant)

- **Directory Path**: [`omega_engine/crates/invariant`](../../../../omega_engine/crates/invariant)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/epk_test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/epk_test_omega_engines.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/invariant/
  ├── inv_engine.py
  ├── invariants.py
  ```

#### Crate: [`omega_engine.crates.measurement`](../../../../omega_engine/crates/measurement)

- **Directory Path**: [`omega_engine/crates/measurement`](../../../../omega_engine/crates/measurement)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_stub_modules.py`](../../../../py/omega_engine/_tests_unit/test_stub_modules.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/measurement/
  ├── base/meas_base.py
  ├── measurement.py
  ```

#### Crate: [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)

- **Directory Path**: [`omega_engine/crates/projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
- **File Count**: `7` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
  - $\to$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.observer`](../../../../omega_engine/crates/observer)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.state`](../../../../omega_engine/crates/state)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_po000_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_po000_e2e.py)
  - [`omega_engine/_tests_e2e/test_workflow_replay_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_workflow_replay_e2e.py)
  - [`omega_engine/_tests_integration/test_po000_integration.py`](../../../../py/omega_engine/_tests_integration/test_po000_integration.py)
  - [`omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py`](../../../../py/omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py)
  - [`omega_engine/_tests_unit/test_po000_unit.py`](../../../../py/omega_engine/_tests_unit/test_po000_unit.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/projection_obstruction/
  ├── airy_projector.py
  ├── artifact_bundle.py
  ├── claim_coverage.py
  ├── cochain_projector.py
  ├── evidence.py
  ├── po000_replay.py
  ├── worked_examples.py
  ```

#### Crate: [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)

- **Directory Path**: [`omega_engine/crates/residuals`](../../../../omega_engine/crates/residuals)
- **File Count**: `5` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.obstruction_theory`](../../../../omega_engine/crates/obstruction_theory)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\leftarrow$ [`omega_engine.crates.majorana`](../../../../omega_engine/crates/majorana)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
- **External Repository Consumers**:
  - [`omega_engine/_tests_integration/test_dda_certified_pipeline_integration.py`](../../../../py/omega_engine/_tests_integration/test_dda_certified_pipeline_integration.py)
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_integration/test_network_coda_integration.py`](../../../../py/omega_engine/_tests_integration/test_network_coda_integration.py)
  - [`omega_engine/_tests_unit/test_cascade_solver.py`](../../../../py/omega_engine/_tests_unit/test_cascade_solver.py)
  - [`omega_engine/_tests_unit/test_coda_d1_orientation.py`](../../../../py/omega_engine/_tests_unit/test_coda_d1_orientation.py)
  - [`omega_engine/_tests_unit/test_coda_foc_10_derivations.py`](../../../../py/omega_engine/_tests_unit/test_coda_foc_10_derivations.py)
  - [`omega_engine/_tests_unit/test_degree_generic_residual.py`](../../../../py/omega_engine/_tests_unit/test_degree_generic_residual.py)
  - [`omega_engine/_tests_unit/test_degree_generic_window_lift.py`](../../../../py/omega_engine/_tests_unit/test_degree_generic_window_lift.py)
  - _...and 11 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/residuals/
  ├── base/res_base.py
  ├── benchmark_higher_simplices.py
  ├── network_residual.py
  ├── residual_composition.py
  ├── residuals.py
  ```

#### Crate: [`omega_engine.crates.witness`](../../../../omega_engine/crates/witness)

- **Directory Path**: [`omega_engine/crates/witness`](../../../../omega_engine/crates/witness)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/witness/
  ├── base/wit_base.py
  ├── witness.py
  ```

### 4. Operators, Solvers & Execution Runtime

#### Crate: [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)

- **Directory Path**: [`omega_engine/crates/discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
- **File Count**: `30` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\to$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.majorana`](../../../../omega_engine/crates/majorana)
  - $\to$ [`omega_engine.crates.ontology_pd`](../../../../omega_engine/crates/ontology_pd)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\to$ [`omega_engine.crates.terminalizers`](../../../../omega_engine/crates/terminalizers)
  - $\to$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_integration/test_codaq_omega_engine_integration.py`](../../../../py/omega_engine/_tests_integration/test_codaq_omega_engine_integration.py)
  - [`omega_engine/_tests_integration/test_dda_certified_pipeline_integration.py`](../../../../py/omega_engine/_tests_integration/test_dda_certified_pipeline_integration.py)
  - [`omega_engine/_tests_unit/test_axis_adapter.py`](../../../../py/omega_engine/_tests_unit/test_axis_adapter.py)
  - [`omega_engine/_tests_unit/test_coda_foc_10_derivations.py`](../../../../py/omega_engine/_tests_unit/test_coda_foc_10_derivations.py)
  - [`omega_engine/_tests_unit/test_dda_dag_builder.py`](../../../../py/omega_engine/_tests_unit/test_dda_dag_builder.py)
  - [`omega_engine/_tests_unit/test_dda_experimental_z.py`](../../../../py/omega_engine/_tests_unit/test_dda_experimental_z.py)
  - [`omega_engine/_tests_unit/test_dda_prime.py`](../../../../py/omega_engine/_tests_unit/test_dda_prime.py)
  - _...and 22 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/discrete_deformation_algebra/
  ├── README.md
  ├── axis_adapter.py
  ├── base/dda_base.py
  ├── cochain.py
  ├── cross_validate_dda_claims.py
  ├── dda.py
  ├── dda_cascade_router.py
  ├── dda_dag_builder.py
  ├── dda_demos.py
  ├── dda_engine.py
  ├── dda_hodge_solver.py
  ├── dda_trace_logger.py
  ├── dda_trace_recorder.py
  ├── degree_generic_residual.py
  ├── demo_real_dda.py
  ├── god_code_trace.py
  ├── integer_lattice_solver.py
  ├── lce.py
  ├── oesos_v03_inspection_dda.jsonl
  ├── ort_trajectory_emitter.py
  ├── pfp.py
  ├── qm_020_dda_bridge.py
  ├── rabbit_intake.py
  ├── receipt_emission.py
  ├── research_campaigns.py
  ├── round9.py
  ├── sprint_trajectory_gate.py
  ├── symbol_game_bridge.py
  ├── tower_boundary.py
  ├── trajectory_recorder.py
  ```

#### Crate: [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)

- **Directory Path**: [`omega_engine/crates/engine`](../../../../omega_engine/crates/engine)
- **File Count**: `24` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)
  - $\to$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\to$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\to$ [`omega_engine.crates.diagnostic`](../../../../omega_engine/crates/diagnostic)
  - $\to$ [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\to$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\leftarrow$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py)
  - [`omega_engine/_tests_unit/epk_test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/epk_test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_canonical_packets.py`](../../../../py/omega_engine/_tests_unit/test_canonical_packets.py)
  - [`omega_engine/_tests_unit/test_coda_adapter.py`](../../../../py/omega_engine/_tests_unit/test_coda_adapter.py)
  - [`omega_engine/_tests_unit/test_coda_domain_worker_wave_c.py`](../../../../py/omega_engine/_tests_unit/test_coda_domain_worker_wave_c.py)
  - [`omega_engine/_tests_unit/test_coda_engine.py`](../../../../py/omega_engine/_tests_unit/test_coda_engine.py)
  - [`omega_engine/_tests_unit/test_engine_domain_worker_spine.py`](../../../../py/omega_engine/_tests_unit/test_engine_domain_worker_spine.py)
  - [`omega_engine/_tests_unit/test_engine_ports.py`](../../../../py/omega_engine/_tests_unit/test_engine_ports.py)
  - _...and 13 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/engine/
  ├── base/eng_base.py
  ├── base/engine_base.py
  ├── eng_anomalon.py
  ├── eng_async.py
  ├── eng_base.py
  ├── eng_coda.py
  ├── eng_cycle_aware.py
  ├── eng_invariants.py
  ├── eng_obstruction.py
  ├── eng_obstruction_branch_search.py
  ├── eng_obstruction_runtime.py
  ├── eng_omega_algo_prime_0.py
  ├── eng_operator_algebra.py
  ├── eng_prompt_diagnosis.py
  ├── eng_prompt_intake.py
  ├── eng_qm_complex_quantum_density.py
  ├── eng_qm_process_matrix.py
  ├── eng_qm_quantum_density.py
  ├── eng_qm_quantum_information.py
  ├── eng_qm_reasoning_density.py
  ├── eng_rabbit_intake.py
  ├── eng_stream.py
  ├── eng_symbol_game.py
  ├── eng_wired.py
  ```

#### Crate: [`omega_engine.crates.evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)

- **Directory Path**: [`omega_engine/crates/evaluated_path_kernels_local_green_global_red`](../../../../omega_engine/crates/evaluated_path_kernels_local_green_global_red)
- **File Count**: `44` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.category_theory`](../../../../omega_engine/crates/category_theory)
  - $\to$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\to$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\to$ [`omega_engine.crates.sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.invariant`](../../../../omega_engine/crates/invariant)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py)
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_unit/test_composition_analyze.py`](../../../../py/omega_engine/_tests_unit/test_composition_analyze.py)
  - [`omega_engine/_tests_unit/test_core_validation.py`](../../../../py/omega_engine/_tests_unit/test_core_validation.py)
  - [`omega_engine/_tests_unit/test_defects.py`](../../../../py/omega_engine/_tests_unit/test_defects.py)
  - [`omega_engine/_tests_unit/test_doc3_firewall.py`](../../../../py/omega_engine/_tests_unit/test_doc3_firewall.py)
  - [`omega_engine/_tests_unit/test_epk_overlay.py`](../../../../py/omega_engine/_tests_unit/test_epk_overlay.py)
  - [`omega_engine/_tests_unit/test_evaluated_path_kernel_math_spine.py`](../../../../py/omega_engine/_tests_unit/test_evaluated_path_kernel_math_spine.py)
  - _...and 13 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/evaluated_path_kernels_local_green_global_red/
  ├── adequacy.py
  ├── base/epk_base.py
  ├── bound_measurement.py
  ├── cli.py
  ├── composition.py
  ├── core.py
  ├── defects.py
  ├── epk.py
  ├── epk_overlay.py
  ├── error.py
  ├── evaluated_path.py
  ├── evaluation_harness.py
  ├── examples/activation_density.py
  ├── examples/density_matrix_worked_example.py
  ├── examples/hwe_cross_artifact.py
  ├── examples/poe_vs_moe.py
  ├── examples/swe_patch.py
  ├── examples/tau_policy.py
  ├── fixtures.py
  ├── ledger.py
  ├── lggr_overlay.py
  ├── metrics.py
  ├── prime_seam.py
  ├── reports.py
  ├── reports/activation_report.csv
  ├── reports/activation_report.md
  ├── reports/demo_report.csv
  ├── reports/demo_report.json
  ├── reports/demo_report.md
  ├── reports/hwe_report.csv
  ├── reports/hwe_report.json
  ├── reports/hwe_report.md
  ├── reports/poe_moe_report.csv
  ├── reports/poe_moe_report.md
  ├── reports/swe_report.csv
  ├── reports/swe_report.json
  ├── reports/swe_report.md
  ├── reports/tau_report.csv
  ├── reports/tau_report.json
  ├── reports/tau_report.md
  ├── research_ledger.py
  ├── schemas.py
  ├── simulation.py
  ├── verdict.py
  ```

#### Crate: [`omega_engine.crates.lift`](../../../../omega_engine/crates/lift)

- **Directory Path**: [`omega_engine/crates/lift`](../../../../omega_engine/crates/lift)
- **File Count**: `7` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_classical_quantum_lift.py`](../../../../py/omega_engine/_tests_unit/test_classical_quantum_lift.py)
  - [`omega_engine/_tests_unit/test_core_gaps.py`](../../../../py/omega_engine/_tests_unit/test_core_gaps.py)
  - [`omega_engine/_tests_unit/test_lifts_consolidation.py`](../../../../py/omega_engine/_tests_unit/test_lifts_consolidation.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/lift/
  ├── algebra_lift.py
  ├── base/lift_base.py
  ├── classical_quantum_lift.py
  ├── emergence.py
  ├── forced_lift.py
  ├── lift.py
  ├── row_sparsity_descent.py
  ```

#### Crate: [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)

- **Directory Path**: [`omega_engine/crates/operator`](../../../../omega_engine/crates/operator)
- **File Count**: `32` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.diagnostic`](../../../../omega_engine/crates/diagnostic)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.meta`](../../../../omega_engine/crates/meta)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\leftarrow$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/epk_test_omega_engines.py`](../../../../py/omega_engine/_tests_unit/epk_test_omega_engines.py)
  - [`omega_engine/_tests_unit/test_core_gaps.py`](../../../../py/omega_engine/_tests_unit/test_core_gaps.py)
  - [`omega_engine/_tests_unit/test_density_builder.py`](../../../../py/omega_engine/_tests_unit/test_density_builder.py)
  - [`omega_engine/_tests_unit/test_density_builder_forge.py`](../../../../py/omega_engine/_tests_unit/test_density_builder_forge.py)
  - [`omega_engine/_tests_unit/test_engine_ports.py`](../../../../py/omega_engine/_tests_unit/test_engine_ports.py)
  - [`omega_engine/_tests_unit/test_finite_cochain_obstruction.py`](../../../../py/omega_engine/_tests_unit/test_finite_cochain_obstruction.py)
  - [`omega_engine/_tests_unit/test_fundamental_math.py`](../../../../py/omega_engine/_tests_unit/test_fundamental_math.py)
  - [`omega_engine/_tests_unit/test_golden_fixture.py`](../../../../py/omega_engine/_tests_unit/test_golden_fixture.py)
  - _...and 13 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/operator/
  ├── base/ctor_base.py
  ├── base/generator_base.py
  ├── base/lambda_base.py
  ├── base/operator_base.py
  ├── base/operator_factory.py
  ├── base/projector_base.py
  ├── base/reducer_base.py
  ├── base/retractor_base.py
  ├── base/transform_base.py
  ├── constructor/ctor_adapt_qm_channel.py
  ├── constructor/ctor_incidence_matrix.py
  ├── constructor/ctor_qm_density.py
  ├── constructor/ctor_qm_density_from_h1.py
  ├── constructor/ctor_qm_harmonic_density.py
  ├── generator/gen_cycle_aware.py
  ├── generator/gen_everett.py
  ├── generator/gen_obstruction.py
  ├── lambda_op/lamb_affine_feasibility.py
  ├── lambda_op/lamb_bitwise.py
  ├── lambda_op/lamb_chain_obstruction.py
  ├── lambda_op/lamb_cycle_correction.py
  ├── lambda_op/lamb_fixpoint.py
  ├── lambda_op/lamb_network_simplex_basis.py
  ├── lambda_op/lamb_obstruction_candidates.py
  ├── lambda_op/lamb_qm_cycle_space.py
  ├── operator_algebra.py
  ├── projector/proj_symbol_game.py
  ├── transforms/quantum_maps.py
  ├── transforms/trans_coordinate.py
  ├── transforms/trans_presentation_axis.py
  ├── transforms/trans_qm_residual_density.py
  ├── transforms/transport.py
  ```

#### Crate: [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)

- **Directory Path**: [`omega_engine/crates/pipeline`](../../../../omega_engine/crates/pipeline)
- **File Count**: `16` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)
  - $\to$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
  - $\to$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\to$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\to$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\to$ [`omega_engine.crates.evaluator`](../../../../omega_engine/crates/evaluator)
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.holonomy_theory`](../../../../omega_engine/crates/holonomy_theory)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.observable`](../../../../omega_engine/crates/observable)
  - $\to$ [`omega_engine.crates.obstruction_theory`](../../../../omega_engine/crates/obstruction_theory)
  - $\to$ [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\to$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_codaq_pipeline_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_codaq_pipeline_e2e.py)
  - [`omega_engine/_tests_integration/test_codaq_omega_engine_integration.py`](../../../../py/omega_engine/_tests_integration/test_codaq_omega_engine_integration.py)
  - [`omega_engine/_tests_integration/test_dda_certified_pipeline_integration.py`](../../../../py/omega_engine/_tests_integration/test_dda_certified_pipeline_integration.py)
  - [`omega_engine/_tests_unit/test_catches_the_historical_defects.py`](../../../../py/omega_engine/_tests_unit/test_catches_the_historical_defects.py)
  - [`omega_engine/_tests_unit/test_categorical_swarm.py`](../../../../py/omega_engine/_tests_unit/test_categorical_swarm.py)
  - [`omega_engine/_tests_unit/test_certified_pipeline_smoke.py`](../../../../py/omega_engine/_tests_unit/test_certified_pipeline_smoke.py)
  - [`omega_engine/_tests_unit/test_finite_qm_engine.py`](../../../../py/omega_engine/_tests_unit/test_finite_qm_engine.py)
  - [`omega_engine/_tests_unit/test_fqm_engine.py`](../../../../py/omega_engine/_tests_unit/test_fqm_engine.py)
  - _...and 8 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/pipeline/
  ├── base/pipe_base.py
  ├── certified_pipeline.py
  ├── certified_residual_integration.py
  ├── corpus.py
  ├── import_ledger.py
  ├── omega_engine_prompt_intake_pipeline.py
  ├── paper_registry.py
  ├── pipe_oe_master_v0_1.py
  ├── pipeline.py
  ├── prompt_improvement.py
  ├── prompt_runner_v1.py
  ├── rabbit_intake_pipeline.py
  ├── research_pipeline.py
  ├── text_to_proposal.py
  ├── universe_anomalonicqam.py
  ├── worker_plane_v1.py
  ```

#### Crate: [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)

- **Directory Path**: [`omega_engine/crates/replay`](../../../../omega_engine/crates/replay)
- **File Count**: `2` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\leftarrow$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_authority_guards.py`](../../../../py/omega_engine/_tests_unit/test_authority_guards.py)
  - [`omega_engine/_tests_unit/test_axis_adapter.py`](../../../../py/omega_engine/_tests_unit/test_axis_adapter.py)
  - [`omega_engine/_tests_unit/test_gtla_receipt.py`](../../../../py/omega_engine/_tests_unit/test_gtla_receipt.py)
  - [`omega_engine/_tests_unit/test_gtla_receipt_emission.py`](../../../../py/omega_engine/_tests_unit/test_gtla_receipt_emission.py)
  - [`omega_engine/_tests_unit/test_gtla_receipt_golden.py`](../../../../py/omega_engine/_tests_unit/test_gtla_receipt_golden.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_replay_authority_firewall.py`](../../../../py/omega_engine/_tests_unit/test_replay_authority_firewall.py)
  - [`omega_engine/_tests_unit/test_stub_modules.py`](../../../../py/omega_engine/_tests_unit/test_stub_modules.py)
  - _...and 1 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/replay/
  ├── base/rply_base.py
  ├── replay.py
  ```

#### Crate: [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)

- **Directory Path**: [`omega_engine/crates/runtime`](../../../../omega_engine/crates/runtime)
- **File Count**: `15` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)
  - $\to$ [`omega_engine.crates.certificate`](../../../../omega_engine/crates/certificate)
  - $\to$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\to$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\to$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.ontology_pd`](../../../../omega_engine/crates/ontology_pd)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\to$ [`omega_engine.crates.replay`](../../../../omega_engine/crates/replay)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\to$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_universe_anomalonica_full_stack_e2e.py)
  - [`omega_engine/_tests_unit/test_anomalon_engine.py`](../../../../py/omega_engine/_tests_unit/test_anomalon_engine.py)
  - [`omega_engine/_tests_unit/test_coda_domain_worker_wave_c.py`](../../../../py/omega_engine/_tests_unit/test_coda_domain_worker_wave_c.py)
  - [`omega_engine/_tests_unit/test_dual_home_gates_wave_e.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_gates_wave_e.py)
  - [`omega_engine/_tests_unit/test_dual_home_wave_f.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_wave_f.py)
  - [`omega_engine/_tests_unit/test_engine_domain_worker_spine.py`](../../../../py/omega_engine/_tests_unit/test_engine_domain_worker_spine.py)
  - [`omega_engine/_tests_unit/test_engine_ports.py`](../../../../py/omega_engine/_tests_unit/test_engine_ports.py)
  - [`omega_engine/_tests_unit/test_functional_domain_worker_wave_b.py`](../../../../py/omega_engine/_tests_unit/test_functional_domain_worker_wave_b.py)
  - _...and 9 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/runtime/
  ├── prompt_receipt_store.py
  ├── rt_algo_prime_0.py
  ├── rt_anomalon_review.py
  ├── rt_async_homological.py
  ├── rt_coda_domain_worker.py
  ├── rt_domain_worker.py
  ├── rt_functional_domain_worker.py
  ├── rt_general_solver.py
  ├── rt_linear_algebra_domain_worker.py
  ├── rt_omega_v03.py
  ├── rt_prompt_diagnosis.py
  ├── rt_rabbit_intake.py
  ├── rt_streaming.py
  ├── rt_universal_obstruction.py
  ├── rt_wired.py
  ```

#### Crate: [`omega_engine.crates.search`](../../../../omega_engine/crates/search)

- **Directory Path**: [`omega_engine/crates/search`](../../../../omega_engine/crates/search)
- **File Count**: `28` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_dual_home_wave_f.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_wave_f.py)
  - [`omega_engine/_tests_unit/test_dual_home_wave_g.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_wave_g.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_search_contract.py`](../../../../py/omega_engine/_tests_unit/test_search_contract.py)
  - [`omega_engine/_tests_unit/test_stub_modules.py`](../../../../py/omega_engine/_tests_unit/test_stub_modules.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/search/
  ├── README.md
  ├── base/srch_base.py
  ├── beam.py
  ├── beam_proto.py
  ├── constraint_satisfaction.py
  ├── deterministic_sampling.py
  ├── generator_graph_topology.py
  ├── genetic.py
  ├── grammar.py
  ├── metamorphic.py
  ├── phi_descent_beam_search.py
  ├── search.py
  ├── search_catalog.py
  ├── search_mcts.py
  ├── search_mcts_anf_synthesis.py
  ├── search_mcts_bisimulation.py
  ├── search_mcts_curvature.py
  ├── search_mcts_distributed_coordinator.py
  ├── search_mcts_distributed_worker.py
  ├── search_mcts_everett_a20.py
  ├── search_mcts_scheduler.py
  ├── search_mcts_unsat_ucb1.py
  ├── search_mcts_unsat_ucb1_adapter.py
  ├── semantic_dag_planner.py
  ├── simulated_annealing.py
  ├── topos_search.py
  ├── upper_triangular_pairs.py
  ├── vertex_flip_history.py
  ```

#### Crate: [`omega_engine.crates.solver`](../../../../omega_engine/crates/solver)

- **Directory Path**: [`omega_engine/crates/solver`](../../../../omega_engine/crates/solver)
- **File Count**: `52` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.carrier`](../../../../omega_engine/crates/carrier)
  - $\to$ [`omega_engine.crates.coboundary`](../../../../omega_engine/crates/coboundary)
  - $\to$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.packet`](../../../../omega_engine/crates/packet)
  - $\to$ [`omega_engine.crates.prime`](../../../../omega_engine/crates/prime)
  - $\to$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\to$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\to$ [`omega_engine.crates.state`](../../../../omega_engine/crates/state)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.conformance`](../../../../omega_engine/crates/conformance)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.obstruction_theory`](../../../../omega_engine/crates/obstruction_theory)
  - $\leftarrow$ [`omega_engine.crates.packet`](../../../../omega_engine/crates/packet)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
  - $\leftarrow$ [`omega_engine.crates.sheaf_theory`](../../../../omega_engine/crates/sheaf_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_dda_solver_cascade_e2e.py)
  - [`omega_engine/_tests_integration/test_codaq_omega_engine_integration.py`](../../../../py/omega_engine/_tests_integration/test_codaq_omega_engine_integration.py)
  - [`omega_engine/_tests_unit/test_alpha_residual_path.py`](../../../../py/omega_engine/_tests_unit/test_alpha_residual_path.py)
  - [`omega_engine/_tests_unit/test_cascade_solver.py`](../../../../py/omega_engine/_tests_unit/test_cascade_solver.py)
  - [`omega_engine/_tests_unit/test_discrete_deformation_algebra.py`](../../../../py/omega_engine/_tests_unit/test_discrete_deformation_algebra.py)
  - [`omega_engine/_tests_unit/test_fermion_and_cosmological_constant_derivations.py`](../../../../py/omega_engine/_tests_unit/test_fermion_and_cosmological_constant_derivations.py)
  - [`omega_engine/_tests_unit/test_finite_cochain_law_solver.py`](../../../../py/omega_engine/_tests_unit/test_finite_cochain_law_solver.py)
  - [`omega_engine/_tests_unit/test_finite_quotient_norm.py`](../../../../py/omega_engine/_tests_unit/test_finite_quotient_norm.py)
  - _...and 28 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/solver/
  ├── base/solver_base.py
  ├── solv_airy_newton_proposal.py
  ├── solv_alpha_residual_path.py
  ├── solv_base.py
  ├── solv_cadical_unsat_core.py
  ├── solv_coda_cascade_proposal.py
  ├── solv_cohomological_l1_norm.py
  ├── solv_cohomological_split_lp.py
  ├── solv_cut_duality.py
  ├── solv_dual_observability_lp.py
  ├── solv_finite_cochain_law.py
  ├── solv_finite_cochain_obstruction.py
  ├── solv_finite_quotient_norm.py
  ├── solv_fixpoint_converge.py
  ├── solv_gauge_higgs_susy.py
  ├── solv_gauge_higgs_susy_derivation.py
  ├── solv_gomory_hu.py
  ├── solv_groebner_basis.py
  ├── solv_hilbert_basis.py
  ├── solv_hodge_primal_dual.py
  ├── solv_l1_obstruction_witness.py
  ├── solv_l1_topological_defects.py
  ├── solv_langlands_automorphic_matcher.py
  ├── solv_lefschetz_thimble.py
  ├── solv_max_flow.py
  ├── solv_mayer_vietoris_gluing.py
  ├── solv_network_simplex.py
  ├── solv_omega_engine_solver_of_solvers/EXACT_DUAL_PRICING_BRIEF.md
  ├── solv_omega_engine_solver_of_solvers/cascade.py
  ├── solv_omega_engine_solver_of_solvers/network_obstruction_adapter.py
  ├── solv_omega_engine_solver_of_solvers/network_to_obstruction.py
  ├── solv_omega_engine_solver_of_solvers/obstruction_evaluator.py
  ├── solv_omega_engine_solver_of_solvers/problem.py
  ├── solv_omega_engine_solver_of_solvers/receipt.py
  ├── solv_omega_engine_solver_of_solvers/registry.py
  ├── solv_omega_engine_solver_of_solvers/solv_exact_dual_pricing.py
  ├── solv_omega_engine_solver_of_solvers/solv_network_to_obstruction.py
  ├── solv_omega_engine_solver_of_solvers/solv_obstruction_evaluator.py
  ├── solv_omega_engine_solver_of_solvers/solv_oesos.py
  ├── solv_omega_engine_solver_of_solvers/solv_queue.py
  ├── solv_omega_engine_solver_of_solvers/stage.py
  ├── solv_phi1_l1_boundary.py
  ├── solv_phi_l1_lp.py
  ├── solv_pontryagin_residual_dual.py
  ├── solv_q_obstruction.py
  ├── solv_regge_monte_carlo.py
  ├── solv_regge_susy_saturation.py
  ├── solv_rge_unification.py
  ├── solv_seiberg_witten_resurgence.py
  ├── solv_single_edge_indicator.py
  ├── solv_subgradient_l1.py
  ├── solv_yang_mills.py
  ```

#### Crate: [`omega_engine.crates.terminalizers`](../../../../omega_engine/crates/terminalizers)

- **Directory Path**: [`omega_engine/crates/terminalizers`](../../../../omega_engine/crates/terminalizers)
- **File Count**: `7` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.type`](../../../../omega_engine/crates/type)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_budget_unknown_legality.py`](../../../../py/omega_engine/_tests_unit/test_budget_unknown_legality.py)
  - [`omega_engine/_tests_unit/test_dda_prime.py`](../../../../py/omega_engine/_tests_unit/test_dda_prime.py)
  - [`omega_engine/_tests_unit/test_lift_license_gate.py`](../../../../py/omega_engine/_tests_unit/test_lift_license_gate.py)
  - [`omega_engine/_tests_unit/test_pointed_and_boundary.py`](../../../../py/omega_engine/_tests_unit/test_pointed_and_boundary.py)
  - [`omega_engine/_tests_unit/test_trichotomy_well_formedness.py`](../../../../py/omega_engine/_tests_unit/test_trichotomy_well_formedness.py)
  - [`omega_engine/_tests_unit/test_witness_dominance.py`](../../../../py/omega_engine/_tests_unit/test_witness_dominance.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/terminalizers/
  ├── termz_boundary_closure.py
  ├── termz_debt.py
  ├── termz_finite_obstruction_calculus.py
  ├── termz_pointed_classifier.py
  ├── termz_public.py
  ├── termz_refusals.py
  ├── termz_terminal.py
  ```

#### Crate: [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)

- **Directory Path**: [`omega_engine/crates/trace`](../../../../omega_engine/crates/trace)
- **File Count**: `12` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.meta`](../../../../omega_engine/crates/meta)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_rabbit_intake_decomposition_smoke.py`](../../../../py/omega_engine/_tests_unit/test_rabbit_intake_decomposition_smoke.py)
  - [`omega_engine/_tests_unit/test_run_trace.py`](../../../../py/omega_engine/_tests_unit/test_run_trace.py)
  - [`omega_engine/_tests_unit/test_stub_modules.py`](../../../../py/omega_engine/_tests_unit/test_stub_modules.py)
  - [`tests/test_functional_subsystem.py`](../../../../py/tests/test_functional_subsystem.py)
  - [`tests/test_meta_architecture.py`](../../../../py/tests/test_meta_architecture.py)
  - [`tests/test_trace_subsystem.py`](../../../../py/tests/test_trace_subsystem.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/trace/
  ├── base/trace_artifact.py
  ├── base/trace_assembler.py
  ├── base/trace_capture_policy.py
  ├── base/trace_config.py
  ├── base/trace_replay.py
  ├── base/trace_signal.py
  ├── base/trace_writer.py
  ├── base/trc_base.py
  ├── rabbit_intake_trace.py
  ├── run_trace.py
  ├── trace.py
  ├── trace_types.py
  ```

### 5. Observables, Physics & Domain Extensions

#### Crate: [`omega_engine.crates.applications`](../../../../omega_engine/crates/applications)

- **Directory Path**: [`omega_engine/crates/applications`](../../../../omega_engine/crates/applications)
- **File Count**: `12` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.contract_core`](../../../../omega_engine/crates/contract_core)
  - $\to$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.engine`](../../../../omega_engine/crates/engine)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.runtime`](../../../../omega_engine/crates/runtime)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_falsification_sandbox_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_falsification_sandbox_e2e.py)
  - [`omega_engine/_tests_integration/test_po000_integration.py`](../../../../py/omega_engine/_tests_integration/test_po000_integration.py)
  - [`omega_engine/_tests_unit/test_categorical_swarm.py`](../../../../py/omega_engine/_tests_unit/test_categorical_swarm.py)
  - [`omega_engine/_tests_unit/test_layered_contracts_and_services.py`](../../../../py/omega_engine/_tests_unit/test_layered_contracts_and_services.py)
  - [`omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py`](../../../../py/omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py)
  - [`omega_engine/_tests_unit/test_po000_unit.py`](../../../../py/omega_engine/_tests_unit/test_po000_unit.py)
  - [`omega_engine/_tests_unit/test_replay_authority_firewall.py`](../../../../py/omega_engine/_tests_unit/test_replay_authority_firewall.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/applications/
  ├── conftest.py
  ├── falsification_sandbox.py
  ├── inline_code_companion.py
  ├── omega_agent_registry.py
  ├── omega_business_contracts.py
  ├── omega_facade.py
  ├── omega_hashes.py
  ├── omega_layer_applications.py
  ├── omega_layer_infrastructure.py
  ├── omega_layer_presentation.py
  ├── omega_paper_hygiene.py
  ├── omega_runtimes.py
  ```

#### Crate: [`omega_engine.crates.dual_home`](../../../../omega_engine/crates/dual_home)

- **Directory Path**: [`omega_engine/crates/dual_home`](../../../../omega_engine/crates/dual_home)
- **File Count**: `1` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_dual_home_parity_hooks_wave_d.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_parity_hooks_wave_d.py)
  - [`omega_engine/_tests_unit/test_dual_home_wave_f.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_wave_f.py)
  - [`omega_engine/_tests_unit/test_dual_home_wave_g.py`](../../../../py/omega_engine/_tests_unit/test_dual_home_wave_g.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/dual_home/
  ├── parity_hooks.py
  ```

#### Crate: [`omega_engine.crates.mub`](../../../../omega_engine/crates/mub)

- **Directory Path**: [`omega_engine/crates/mub`](../../../../omega_engine/crates/mub)
- **File Count**: `3` files
- **Outgoing Arrows (Imports from other crates)**:
  - _None (Autonomous base crate / no intra-crate dependencies)_
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_omega_mub_native.py`](../../../../py/omega_engine/_tests_unit/test_omega_mub_native.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/mub/
  ├── deep_run.py
  ├── primitive_map.py
  ├── runtime_adapter.py
  ```

#### Crate: [`omega_engine.crates.observable`](../../../../omega_engine/crates/observable)

- **Directory Path**: [`omega_engine/crates/observable`](../../../../omega_engine/crates/observable)
- **File Count**: `3` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_density_builder_forge.py`](../../../../py/omega_engine/_tests_unit/test_density_builder_forge.py)
  - [`omega_engine/_tests_unit/test_golden_fixture.py`](../../../../py/omega_engine/_tests_unit/test_golden_fixture.py)
  - [`omega_engine/_tests_unit/test_observables.py`](../../../../py/omega_engine/_tests_unit/test_observables.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/observable/
  ├── base/obsv_base.py
  ├── observable.py
  ├── obsv_qm_density.py
  ```

#### Crate: [`omega_engine.crates.observer`](../../../../omega_engine/crates/observer)

- **Directory Path**: [`omega_engine/crates/observer`](../../../../omega_engine/crates/observer)
- **File Count**: `3` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
- **External Repository Consumers**:
  - [`omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py`](../../../../py/omega_engine/_tests_integration/test_majorana_levels_crosswalk_integration.py)
  - [`omega_engine/_tests_unit/test_omega_engine_subsystems.py`](../../../../py/omega_engine/_tests_unit/test_omega_engine_subsystems.py)
  - [`omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py`](../../../../py/omega_engine/_tests_unit/test_po000_soviet_deep_coverage.py)
  - [`omega_engine/_tests_unit/test_po000_unit.py`](../../../../py/omega_engine/_tests_unit/test_po000_unit.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/observer/
  ├── base/obsr_base.py
  ├── observer.py
  ├── observer_carriers.py
  ```

#### Crate: [`omega_engine.crates.prompt_civilization`](../../../../omega_engine/crates/prompt_civilization)

- **Directory Path**: [`omega_engine/crates/prompt_civilization`](../../../../omega_engine/crates/prompt_civilization)
- **File Count**: `9` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.symbol_game`](../../../../omega_engine/crates/symbol_game)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`omega_engine/_tests_unit/test_prompt_civilization_cli.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_cli.py)
  - [`omega_engine/_tests_unit/test_prompt_civilization_dialogue.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_dialogue.py)
  - [`omega_engine/_tests_unit/test_prompt_civilization_evals.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_evals.py)
  - [`omega_engine/_tests_unit/test_prompt_civilization_json_schema.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_json_schema.py)
  - [`omega_engine/_tests_unit/test_prompt_civilization_operad.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_operad.py)
  - [`omega_engine/_tests_unit/test_prompt_civilization_registry.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_registry.py)
  - [`omega_engine/_tests_unit/test_prompt_civilization_review.py`](../../../../py/omega_engine/_tests_unit/test_prompt_civilization_review.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/prompt_civilization/
  ├── README.md
  ├── cli.py
  ├── dialogue.py
  ├── evals.py
  ├── json_wire.py
  ├── models.py
  ├── operad.py
  ├── registry.py
  ├── review.py
  ```

#### Crate: [`omega_engine.crates.quantum_physics`](../../../../omega_engine/crates/quantum_physics)

- **Directory Path**: [`omega_engine/crates/quantum_physics`](../../../../omega_engine/crates/quantum_physics)
- **File Count**: `16` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\to$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
- **Incoming Arrows (Imported by other crates)**:
  - $\leftarrow$ [`omega_engine.crates.conformance`](../../../../omega_engine/crates/conformance)
  - $\leftarrow$ [`omega_engine.crates.discrete_deformation_algebra`](../../../../omega_engine/crates/discrete_deformation_algebra)
  - $\leftarrow$ [`omega_engine.crates.functional`](../../../../omega_engine/crates/functional)
  - $\leftarrow$ [`omega_engine.crates.homology_theory`](../../../../omega_engine/crates/homology_theory)
  - $\leftarrow$ [`omega_engine.crates.linear_algebra_theory`](../../../../omega_engine/crates/linear_algebra_theory)
  - $\leftarrow$ [`omega_engine.crates.obstruction_theory`](../../../../omega_engine/crates/obstruction_theory)
  - $\leftarrow$ [`omega_engine.crates.pipeline`](../../../../omega_engine/crates/pipeline)
  - $\leftarrow$ [`omega_engine.crates.projection_obstruction`](../../../../omega_engine/crates/projection_obstruction)
  - $\leftarrow$ [`omega_engine.crates.residuals`](../../../../omega_engine/crates/residuals)
  - $\leftarrow$ [`omega_engine.crates.topology_theory`](../../../../omega_engine/crates/topology_theory)
- **External Repository Consumers**:
  - [`omega_engine/_tests_e2e/test_codaq_pipeline_e2e.py`](../../../../py/omega_engine/_tests_e2e/test_codaq_pipeline_e2e.py)
  - [`omega_engine/_tests_integration/test_codaq_omega_engine_integration.py`](../../../../py/omega_engine/_tests_integration/test_codaq_omega_engine_integration.py)
  - [`omega_engine/_tests_integration/test_quantum_coda_integration.py`](../../../../py/omega_engine/_tests_integration/test_quantum_coda_integration.py)
  - [`omega_engine/_tests_unit/test_born_lift.py`](../../../../py/omega_engine/_tests_unit/test_born_lift.py)
  - [`omega_engine/_tests_unit/test_catches_the_historical_defects.py`](../../../../py/omega_engine/_tests_unit/test_catches_the_historical_defects.py)
  - [`omega_engine/_tests_unit/test_chern_simons.py`](../../../../py/omega_engine/_tests_unit/test_chern_simons.py)
  - [`omega_engine/_tests_unit/test_coda_foc_10_derivations.py`](../../../../py/omega_engine/_tests_unit/test_coda_foc_10_derivations.py)
  - [`omega_engine/_tests_unit/test_engines_quantum.py`](../../../../py/omega_engine/_tests_unit/test_engines_quantum.py)
  - _...and 11 more repository files_
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/quantum_physics/
  ├── bipartite_carrier.py
  ├── bipartite_retraction.py
  ├── born_normalization.py
  ├── chern_simons.py
  ├── composition_sandbox.py
  ├── contextuality_f2.py
  ├── cptp_channel.py
  ├── diagonal_density.py
  ├── finite_qm_engine.py
  ├── interference.py
  ├── lattice_simulation.py
  ├── primitives.py
  ├── quantum_carriers.py
  ├── quantum_correlation.py
  ├── quantum_lattice.py
  ├── short_time_defect_numerical_certificate.py
  ```

### 6. Miscellaneous Crates

#### Crate: [`omega_engine.crates.meta`](../../../../omega_engine/crates/meta)

- **Directory Path**: [`omega_engine/crates/meta`](../../../../omega_engine/crates/meta)
- **File Count**: `3` files
- **Outgoing Arrows (Imports from other crates)**:
  - $\to$ [`omega_engine.crates.operator`](../../../../omega_engine/crates/operator)
  - $\to$ [`omega_engine.crates.trace`](../../../../omega_engine/crates/trace)
- **Incoming Arrows (Imported by other crates)**:
  - _None (Top-level aggregate / driver crate)_
- **External Repository Consumers**:
  - [`tests/test_meta_architecture.py`](../../../../py/tests/test_meta_architecture.py)
- **Folder & File Inventory**:

  ```text
  omega_engine/crates/meta/
  ├── base/meta_base.py
  ├── base/meta_rules.py
  ├── meta_symbol_game.py
  ```
