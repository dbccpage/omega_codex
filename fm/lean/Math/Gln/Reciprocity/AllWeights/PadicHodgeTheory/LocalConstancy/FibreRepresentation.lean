import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FrobeniusFixedRing
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.MatchingIsomorphisms

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "𝕂" => PadicAlgCl p

variable {A : Type} [CommRing A] (𝓕 : Family p A) {d : ℕ} {I : Type}

def IsRep {B : Type} [CommRing B] (a : A →+* B) (γ : I → B →+* B) (ρ : I → Matrix (Fin d) (Fin d) ℚ_[p]) : Prop :=
  ∃ c : 𝓕.T a →ₗ[ℤ_[p]] Fin d → ℚ_[p], IsBaseChange ℚ_[p] c ∧ ∀ i, ∃ h : (γ i).comp a = a, ∀ t, c (𝓕.map (γ i) h t) = ρ i *ᵥ c t

theorem Rep.matrix_ext {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {c : M →ₗ[ℤ_[p]] Fin d → ℚ_[p]} (h : IsBaseChange ℚ_[p] c)
    {P Q : Matrix (Fin d) (Fin d) ℚ_[p]} (e : ∀ t, P *ᵥ c t = Q *ᵥ c t) : P = Q :=
  Matrix.toLin'.injective (h.algHom_ext _ _ fun t => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, e])

theorem exists_integral {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] {c : M →ₗ[ℤ_[p]] Fin d → ℚ_[p]}
    (h : IsBaseChange ℚ_[p] c) : ∃ c' : M →ₗ[ℤ_[p]] Fin d → ℚ_[p], IsBaseChange ℚ_[p] c' ∧ ∀ v, v ∈ LinearMap.range c' ↔ ‖v‖ ≤ 1 := by
  have span : ∀ v, v ∈ Submodule.span ℚ_[p] (LinearMap.range c : Set (Fin d → ℚ_[p])) := fun v =>
    h.inductionOn v (motive := fun v => v ∈ Submodule.span ℚ_[p] (LinearMap.range c : Set (Fin d → ℚ_[p])))
      (fun m => Submodule.subset_span ⟨m, rfl⟩) (fun s _ hn => Submodule.smul_mem _ s hn) fun _ _ => Submodule.add_mem _
  haveI : Submodule.IsLattice ℚ_[p] (LinearMap.range c) := ⟨Module.Finite.iff_fg.1 inferInstance, eq_top_iff.2 fun v _ => span v⟩
  let b := Module.finBasisOfFinrankEq ℤ_[p] (LinearMap.range c)
    ((Submodule.IsLattice.finrank_of_pi ℚ_[p] _).trans (Fintype.card_fin d))
  let E := (b.extendOfIsLattice ℚ_[p]).equivFun
  have hE : ∀ w : Fin d → ℤ_[p], E (b.equivFun.symm w : LinearMap.range c) = fun i => (w i : ℚ_[p]) := fun w => by
    rw [← E.eq_symm_apply, Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.extendOfIsLattice_apply]
    rfl
  refine ⟨(E.toLinearMap.restrictScalars _).comp c, h.comp (IsBaseChange.ofEquiv E), fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨t, rfl⟩
    have e := hE (b.equivFun ⟨c t, t, rfl⟩)
    rw [LinearEquiv.symm_apply_apply] at e
    change ‖E (c t)‖ ≤ 1
    rw [e]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (b.equivFun ⟨c t, t, rfl⟩ i).2
  · obtain ⟨t, ht⟩ := (b.equivFun.symm fun i => ⟨v i, (norm_le_pi_norm v i).trans hv⟩).2
    exact ⟨t, (congrArg E ht).trans (hE _)⟩

theorem existsUnique_matrix {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {c : M →ₗ[ℤ_[p]] Fin d → ℚ_[p]} (h : IsBaseChange ℚ_[p] c)
    (c' : M →ₗ[ℤ_[p]] Fin d → ℚ_[p]) : ∃! P : Matrix (Fin d) (Fin d) ℚ_[p], ∀ t, c' t = P *ᵥ c t := by
  have e : ∀ t, c' t = LinearMap.toMatrix' (h.lift c') *ᵥ c t := fun t => by rw [LinearMap.toMatrix'_mulVec, h.lift_eq]
  exact ⟨_, e, fun P hP => Rep.matrix_ext h fun t => (hP t).symm.trans (e t)⟩

variable {𝓕} {B B' : Type} [CommRing B] [CommRing B'] {a : A →+* B} {b : A →+* B'} {γ : I → B →+* B} {γ' : I → B' →+* B'}
  {ρ ρ' : I → Matrix (Fin d) (Fin d) ℚ_[p]}

theorem IsRep.sim (h : IsRep 𝓕 a γ ρ) (h' : IsRep 𝓕 a γ ρ') (g : I → PadicAbsoluteGaloisGroup₃ p) : Sim g ρ ρ' := by
  obtain ⟨c, hc, H⟩ := h
  obtain ⟨c', hc', H'⟩ := h'
  obtain ⟨P, hP, -⟩ := existsUnique_matrix hc' c
  obtain ⟨Q, hQ, -⟩ := existsUnique_matrix hc c'
  have PQ : P * Q = 1 := Rep.matrix_ext hc fun t => by rw [← mulVec_mulVec, ← hQ, ← hP, one_mulVec]
  refine sim_of_conj (P := P) ⟨⟨P, Q, PQ, mul_eq_one_comm.1 PQ⟩, rfl⟩ fun i => Rep.matrix_ext hc' fun t => ?_
  obtain ⟨h, H⟩ := H i
  obtain ⟨h', H'⟩ := H' i
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hP, ← H, ← H', ← hP]

theorem IsRep.of_matches (h : IsRep 𝓕 a γ ρ) (e : 𝓕.T a ≃ₗ[ℤ_[p]] 𝓕.T b) (m : ∀ i, 𝓕.Matches e (γ i) (γ' i)) : IsRep 𝓕 b γ' ρ := by
  obtain ⟨c, hc, H⟩ := h
  refine ⟨c.comp e.symm.toLinearMap, IsBaseChange.comp_equiv e.symm c hc, fun i => ?_⟩
  obtain ⟨h, H⟩ := H i
  obtain ⟨h', H'⟩ := m i h
  refine ⟨h', fun t => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective t
  rw [← H']
  change c (e.symm (e _)) = _ *ᵥ c (e.symm (e t))
  rw [e.symm_apply_apply, e.symm_apply_apply, H]

variable (𝓕) in
abbrev IsFibre (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) (a : A →+* 𝕂) (ρ : Γ → Matrix (Fin d) (Fin d) ℚ_[p]) : Prop :=
  IsRep 𝓕 a (fun g : Γ => ((g : PadicAbsoluteGaloisGroup₃ p) : 𝕂 →+* 𝕂)) ρ

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
