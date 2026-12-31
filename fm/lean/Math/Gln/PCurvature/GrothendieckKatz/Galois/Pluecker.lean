import Gln.PCurvature.GrothendieckKatz.Basic.Construction

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace Pluecker

open Finset Function Module

variable {k K ι : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

theorem derivation_prod [DecidableEq ι] (D : Derivation k K K) (t : Finset ι) (f : ι → K) :
    D (∏ a ∈ t, f a) = ∑ a ∈ t, D (f a) * ∏ b ∈ t.erase a, f b := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha, erase_insert ha, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      add_comm, mul_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun b hb => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm, prod_insert (by simp [ha])]
    ring

def pureTensor (u : Fin m → ι → K) (s : Fin m → ι) : K := ∏ a, u a (s a)

def wedge : (ι → K) [⋀^Fin m]→ₗ[K] ((Fin m → ι) → K) :=
  AlternatingMap.pi fun s => Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft K K s)

theorem wedge_eq_sum (u : Fin m → ι → K) :
    wedge u = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • pureTensor (u ∘ σ) := by
  ext s
  rw [Finset.sum_apply]
  exact Matrix.det_apply (Matrix.of fun a b => u a (s b))

theorem pureTensor_update (u : Fin m → ι → K) (a : Fin m) (x : ι → K) (s : Fin m → ι) :
    pureTensor (update u a x) s = x (s a) * ∏ b ∈ univ.erase a, u b (s b) := by
  rw [pureTensor, ← mul_prod_erase _ _ (mem_univ a), update_self]
  exact congrArg _ (prod_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)])

theorem pureTensor_apply_update (u : Fin m → ι → K) (s : Fin m → ι) (a : Fin m) (j : ι) :
    pureTensor u (update s a j) = u a j * ∏ b ∈ univ.erase a, u b (s b) := by
  rw [pureTensor, ← mul_prod_erase _ _ (mem_univ a), update_self]
  exact congrArg _ (prod_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)])

theorem map_wedge (Φ : ((Fin m → ι) → K) →+ (Fin m → ι) → K) (f : (ι → K) → ι → K)
    (h : ∀ u, Φ (pureTensor u) = ∑ a, pureTensor (update u a (f (u a)))) (u : Fin m → ι → K) :
    Φ (wedge u) = ∑ a, wedge (update u a (f (u a))) := by
  simp only [wedge_eq_sum, map_sum, map_zsmul, h, smul_sum]
  refine (sum_congr rfl fun σ _ => Fintype.sum_equiv σ _ _ fun a => ?_).trans sum_comm
  rw [update_comp_eq_of_injective _ σ.injective, Function.comp_apply]

theorem derivation_wedge (D : Derivation k K K) (u : Fin m → ι → K) :
    D ∘ wedge u = ∑ a, wedge (update u a (D ∘ u a)) := by
  refine map_wedge (D.toLinearMap.toAddMonoidHom.compLeft _) (D ∘ ·) (fun u => ?_) u
  ext s
  simp only [Finset.sum_apply, pureTensor_update]
  exact derivation_prod D univ fun a => u a (s a)

theorem wedge_update_mem_span {u : Fin m → ι → K} {x : ι → K}
    (hx : x ∈ Submodule.span K (Set.range u)) (a : Fin m) :
    wedge (update u a x) ∈ K ∙ wedge u := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  rw [AlternatingMap.map_update_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [AlternatingMap.map_update_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain rfl | hab := eq_or_ne a b
  · simp
  · simp [AlternatingMap.map_update_self _ _ hab]

variable [Fintype ι]

theorem exists_dual_families (W : Submodule K (ι → K)) :
    ∃ (m : ℕ) (u : Fin m → ι → K) (φ : Fin m → Dual K (ι → K)),
      Submodule.span K (Set.range u) = W ∧ ∀ a b, φ b (u a) = if a = b then 1 else 0 := by
  have e := finBasis K W
  refine ⟨_, W.subtype ∘ e, fun b => Subspace.dualLift W (e.coord b), ?_, fun a b => ?_⟩
  · rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_subtype_top]
  · simp [Finsupp.single_apply]

variable [DecidableEq ι]

theorem tensorPowerLie_wedge (N : Matrix ι ι K) (u : Fin m → ι → K) :
    tensorPowerLie m N *ᵥ wedge u = ∑ a, wedge (update u a (N *ᵥ u a)) := by
  refine map_wedge (tensorPowerLie m N).mulVecLin.toAddMonoidHom (N *ᵥ ·) (fun u => ?_) u
  ext s
  refine (tensorPowerLie_mulVec m N _ s).trans ?_
  simp only [Finset.sum_apply, pureTensor_update, pureTensor_apply_update, Matrix.mulVec,
    dotProduct, sum_mul, mul_assoc]

def contract (φ : Fin m → Dual K (ι → K)) : Dual K ((Fin m → ι) → K) :=
  Fintype.linearCombination K (pureTensor fun a i => φ a fun j => if i = j then 1 else 0)

theorem contract_pureTensor (φ : Fin m → Dual K (ι → K)) (u : Fin m → ι → K) :
    contract φ (pureTensor u) = ∏ a, φ a (u a) := by
  rw [prod_congr rfl fun a _ => (φ a).pi_apply_eq_sum_univ (u a), prod_univ_sum]
  simp only [contract, Fintype.linearCombination_apply, pureTensor, smul_eq_mul, prod_mul_distrib,
    Fintype.piFinset_univ]

theorem contract_wedge (φ : Fin m → Dual K (ι → K)) (u : Fin m → ι → K) :
    contract φ (wedge u) = (Matrix.of fun a b => φ b (u a)).det := by
  simp only [wedge_eq_sum, map_sum, map_zsmul, contract_pureTensor, Matrix.det_apply,
    Units.smul_def, Matrix.of_apply, Function.comp_apply]

variable {u : Fin m → ι → K} {φ : Fin m → Dual K (ι → K)}

theorem contract_wedge_update {i : Fin m} (hφ : ∀ a ≠ i, ∀ b, φ b (u a) = if a = b then 1 else 0)
    (x : ι → K) : contract φ (wedge (update u i x)) = φ i x := by
  have h : (Matrix.of fun a b => φ b (update u i x a)) = Matrix.updateRow 1 i (φ · x) := by
    ext a b
    by_cases ha : a = i <;> simp [ha, hφ, Matrix.one_apply]
  rw [contract_wedge, h, ← Matrix.cramer_transpose_apply]
  simp

theorem wedge_ne_zero (hφ : ∀ a b, φ b (u a) = if a = b then 1 else 0) : wedge u ≠ 0 := by
  intro h
  have hone : (Matrix.of fun a b => φ b (u a)) = 1 := Matrix.ext hφ
  simpa [h, hone] using contract_wedge φ u

theorem mem_span_of_sum_wedge_update (hφ : ∀ a b, φ b (u a) = if a = b then 1 else 0)
    {x : Fin m → ι → K} {c : K} (h : ∑ a, wedge (update u a (x a)) = c • wedge u) (i : Fin m) :
    x i ∈ Submodule.span K (Set.range u) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun ℓ hℓ => ?_
  have hℓu (a) : ℓ (u a) = 0 :=
    (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hzero (v : Fin m → ι → K) (hv : v i = u i) : contract (update φ i ℓ) (wedge v) = 0 := by
    rw [contract_wedge]
    refine Matrix.det_eq_zero_of_row_eq_zero i fun b => ?_
    obtain rfl | hb := eq_or_ne b i
    · simp [hv, hℓu]
    · simp [hv, hφ, hb, hb.symm]
  have hdual : ∀ a ≠ i, ∀ b, update φ i ℓ b (u a) = if a = b then 1 else 0 := fun a ha b => by
    by_cases hb : b = i <;> simp [ha, hb, hφ, hℓu]
  have hcontract := congrArg (contract (update φ i ℓ)) h
  rw [map_sum, Fintype.sum_eq_single i] at hcontract
  · simpa [contract_wedge_update hdual, hzero u rfl] using hcontract
  · exact fun a ha => hzero _ (update_of_ne ha.symm _ _)

end Pluecker

open Pluecker in
theorem exists_pluecker (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule K (ι → K)) :
    ∃ (m : ℕ) (v : (Fin m → ι) → K), v ≠ 0 ∧
      (∀ (D : Derivation k K K) (N : Matrix ι ι K), (∀ w ∈ W, D ∘ w + N *ᵥ w ∈ W) →
        ∃ a : K, D ∘ v + tensorPowerLie m N *ᵥ v = a • v) ∧
      ∀ (N : Matrix ι ι K) (a : K), tensorPowerLie m N *ᵥ v = a • v → ∀ w ∈ W, N *ᵥ w ∈ W := by
  obtain ⟨m, u, φ, rfl, hφ⟩ := exists_dual_families W
  refine ⟨m, wedge u, wedge_ne_zero hφ, fun D N h => ?_, fun N a h => ?_⟩
  · refine (Submodule.mem_span_singleton.mp ?_).imp fun _ => Eq.symm
    rw [derivation_wedge, tensorPowerLie_wedge, ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← AlternatingMap.map_update_add]
    exact wedge_update_mem_span (h _ (Submodule.subset_span ⟨a, rfl⟩)) a
  · rw [tensorPowerLie_wedge] at h
    change Submodule.span K (Set.range u) ≤ (Submodule.span K (Set.range u)).comap N.mulVecLin
    rw [Submodule.span_le, Set.range_subset_iff]
    exact mem_span_of_sum_wedge_update hφ h

theorem Construction.exists_line (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (c : Construction) (W : Submodule K (c.Index n → K)) :
    ∃ (c' : Construction) (v : c'.Index n → K), v ≠ 0 ∧
      (∀ (D : Derivation k K K) (N : Matrix (Fin n) (Fin n) K),
        (∀ w ∈ W, D ∘ w + c.lieAct N *ᵥ w ∈ W) → ∃ a : K, D ∘ v + c'.lieAct N *ᵥ v = a • v) ∧
      ∀ N : Matrix (Fin n) (Fin n) K,
        (∀ w ∈ W, c.lieAct N *ᵥ w ∈ W) ↔ ∃ a : K, c'.lieAct N *ᵥ v = a • v := by
  obtain ⟨m, v, hv, hline, hspace⟩ := exists_pluecker k W
  obtain ⟨c', e, he⟩ := c.exists_tensorPower n m
  have hact (N : Matrix (Fin n) (Fin n) K) :
      c'.lieAct N *ᵥ (v ∘ e) = (tensorPowerLie m (c.lieAct N) *ᵥ v) ∘ e := by
    simp [he, Matrix.submatrix_mulVec_equiv, Function.comp_assoc]
  refine ⟨c', v ∘ e, fun h => hv (e.surjective.injective_comp_right h), ?_⟩
  simp only [hact]
  refine ⟨fun D N h => ?_, fun N => ⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩⟩
  · obtain ⟨a, ha⟩ := hline D _ h
    exact ⟨a, congrArg (· ∘ e) ha⟩
  · obtain ⟨a, ha⟩ := hline 0 (c.lieAct N) (by simpa using h)
    exact ⟨a, funext fun i => by simpa using congrFun ha (e i)⟩
  · exact hspace _ a (e.surjective.injective_comp_right ha)

end GrothendieckKatz
