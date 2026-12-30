import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Forms

variable {K : Type} [Field K] {m : ℕ}

def killing {L : Type} [Field L] (ρ : K →+* L) (w : Fin m → L) : Submodule K (Fin m → K) where
  carrier := {v | ∑ l, ρ (v l) * w l = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

theorem killing_ne_top {L : Type} [Field L] (ρ : K →+* L) {w : Fin m → L} (hw : w ≠ 0) : killing ρ w ≠ ⊤ := by
  intro h
  refine hw (funext fun l => ?_)
  have e : ∑ j, ρ ((Pi.single l 1 : Fin m → K) j) * w j = 0 := show Pi.single l 1 ∈ killing ρ w from h ▸ Submodule.mem_top
  rw [Finset.sum_eq_single l (fun j _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)] at e
  simpa using e

def kernel {L : Type} [Field L] (ρ : K →+* L) (v : Fin m → K) : Submodule L (Fin m → L) where
  carrier := {w | ∑ l, ρ (v l) * w l = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

theorem exists_rows [Infinite K] {Z : Type} [TopologicalSpace Z] [NoetherianSpace Z] (P : Z → Submodule K (Fin m → K)) (ne : ∀ x, P x ≠ ⊤)
    (shut : ∀ v, IsClosed {x | v ∈ P x}) {I : Type} [Finite I] {L : I → Type} [∀ i, Field (L i)] (ρ : ∀ i, K →+* L i) (r : ℕ) :
    ∀ (C : Set Z), IsClosed C → (∀ t : IrreducibleCloseds Z, (t : Set Z) ⊆ C → Order.height t < r) →
      ∀ W : ∀ i, Submodule (L i) (Fin m → L i), (∀ i, Module.finrank (L i) (W i) ≤ r) →
        ∃ M : Fin r → Fin m → K, (∀ i, ∀ w ∈ W i, (∀ j, ∑ l, ρ i (M j l) * w l = 0) → w = 0) ∧ ∀ x ∈ C, ∃ j, M j ∉ P x := by
  induction r with
  | zero =>
    intro C hC dim W hW
    refine ⟨fun j => j.elim0, fun i w hw _ => ?_, fun x hx => ?_⟩
    · have : W i = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hW i))
      simpa [this] using hw
    · have := dim ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩ (hC.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx))
      simp at this
  | succ r ih =>
    intro C hC dim W hW
    obtain ⟨S, fin, hSc, hSi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC
    have : Finite S := fin
    choose x hx using fun t : S => (hSi t.1 t.2).nonempty
    choose u hu hu' using fun i : {i // W i ≠ ⊥} => (Submodule.ne_bot_iff _).mp i.2
    obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (Sum.elim (fun t : S => P (x t)) fun i : {i // W i ≠ ⊥} => killing (ρ i) (u i))
      (by rintro (t | i); exacts [ne _, killing_ne_top _ (hu' i)])
    obtain ⟨M, hM, hM'⟩ := ih (⋃₀ S ∩ {x | v ∈ P x}) (hC.inter (shut v)) (fun t ht => by
      obtain ⟨s, hs, le⟩ := isIrreducible_iff_sUnion_isClosed.mp t.isIrreducible fin.toFinset (fun z hz => hSc z (fin.mem_toFinset.mp hz))
        (by simpa using ht.trans Set.inter_subset_left)
      have hs := fin.mem_toFinset.mp hs
      have lt : t < ⟨s, hSi s hs, hSc s hs⟩ := by
        refine lt_of_le_of_ne le fun e => hv (.inl ⟨s, hs⟩) ?_
        subst e
        exact (ht (hx ⟨s, hs⟩)).2
      have h1 := (Order.height_add_one_le lt).trans_lt (dim _ (Set.subset_sUnion_of_mem hs))
      push_cast at h1
      exact lt_of_add_lt_add_right h1) (fun i => W i ⊓ kernel (ρ i) v) (fun i => by
      by_cases h : W i = ⊥
      · have e0 : Module.finrank (L i) (W i) = 0 := Submodule.finrank_eq_zero.mpr h
        exact (Submodule.finrank_mono inf_le_left).trans (e0.le.trans r.zero_le)
      · have lt : W i ⊓ kernel (ρ i) v < W i := by
          refine lt_of_le_of_ne inf_le_left fun e => hv (.inr ⟨i, h⟩) ?_
          exact (e.ge (hu ⟨i, h⟩)).2
        have := Submodule.finrank_lt_finrank_of_lt lt
        have := hW i
        omega)
    refine ⟨Fin.cons v M, fun i w hw h => hM i w ⟨hw, h 0⟩ fun j => h j.succ, fun y hy => ?_⟩
    by_cases h : v ∈ P y
    · obtain ⟨j, hj⟩ := hM' y ⟨hy, h⟩
      exact ⟨j.succ, hj⟩
    · exact ⟨0, h⟩

def form : (Fin m → K) →ₗ[K] MvPolynomial (Fin m) K := Fintype.linearCombination K MvPolynomial.X

theorem form_homogeneous (v : Fin m → K) : (form v).IsHomogeneous 1 := by
  rw [form, Fintype.linearCombination_apply]
  exact (MvPolynomial.homogeneousSubmodule (Fin m) K 1).sum_mem fun l _ => Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X K l)

theorem form_eval {L : Type} [Field L] (ρ : K →+* L) (v : Fin m → K) (a : Fin m → L) : (form v).eval₂ ρ a = ∑ l, ρ (v l) * a l := by
  rw [form, Fintype.linearCombination_apply, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]

theorem form_single (l : Fin m) : form (Pi.single l (1 : K)) = MvPolynomial.X l := by
  rw [form, Fintype.linearCombination_apply_single, one_smul]

end Forms

attribute [local instance] MvPolynomial.gradedAlgebra

open Forms in
theorem st_forms : St_forms := by
  intro K _ _ d n Z e _ dim I _ L _ ρ W hW
  have := Space.isProper K n
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (e ≫ Space.π K n)
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian (e ≫ Space.π K n) }
  let P (x : Z) : Submodule K (Fin (n + 1) → K) := ((e x).asHomogeneousIdeal.toIdeal.restrictScalars K).comap form
  have hP (x : Z) (v) : v ∉ P x ↔ e x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (form v) := Iff.rfl
  obtain ⟨M, hM, hM'⟩ := exists_rows P (fun x h => by
      obtain ⟨l, hl⟩ := HomogeneousCoordinates.exists_chart (e x)
      rw [← form_single, ← hP] at hl
      exact hl (h ▸ Submodule.mem_top))
    (fun v => isOpen_compl_iff.mp (e ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (form v)).isOpen)
    ρ (d + 1) Set.univ isClosed_univ (fun t _ => by
      have h : ((Order.height t : ℕ∞) : WithBot ℕ∞) ≤ ((d : ℕ∞) : WithBot ℕ∞) := (Order.height_le_krullDim t).trans dim
      exact (WithBot.coe_le_coe.mp h).trans_lt (by exact_mod_cast Nat.lt_succ_self d)) W hW
  refine ⟨Matrix.of M, fun i w hw h => hM i w hw fun j => congrFun h j, fun F _ τ s a base ha h => ?_⟩
  obtain ⟨z⟩ : Nonempty (Sp F) := ⟨IsLocalRing.closedPoint F⟩
  obtain ⟨j, hj⟩ := hM' (s z) trivial
  rw [hP, ← Scheme.Hom.comp_apply] at hj
  refine (ha.mem_basicOpen (ρ := τ) ((Category.assoc _ _ _).trans base) (form_homogeneous _) one_pos _).mp hj ?_
  have e0 : (form (M j)).eval₂ τ a = 0 := (form_eval τ _ a).trans (congrFun h j)
  exact e0 ▸ zero_mem _

end MainClauses.ArithmeticGeometry.Chow
