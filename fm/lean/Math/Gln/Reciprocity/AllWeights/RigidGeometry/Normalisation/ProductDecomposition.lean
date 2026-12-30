import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Maps
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.SplitEtaleAlgebras
import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.SeparabilityIdempotent

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {R₀ A A' : Type} [CommRing R₀] [CommRing A] [CommRing A'] {R : Type} [CommRing R] [Algebra R₀ R]

theorem Hull.exists_pieces (h : FiniteEtale p R₀ R) (c : Closed p A) (y : R₀ →+* A) :
    ∃ (n : ℕ) (e : Fin n → A), (∀ i, IsIdempotentElem (e i)) ∧ Nonempty (Hull p R y ≃ₐ[A] ∀ i, A ⧸ Ideal.span {1 - e i}) := by
  obtain ⟨_, _⟩ := Gen.finite_etale h y
  have hs : HasSections (Via p y) := c.sec
  obtain ⟨n, f, hf, ⟨Φ⟩⟩ := hs.exists_pieces (B := Gen p R y)
  have := c.ic
  obtain ⟨e, he⟩ := HullSplit.closure_pieces (A := A) (HullSplit.injective_away (Via p y) c.tf)
    (fun b hb => IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := A) (A := Localization.Away (p : A)) hb) f hf Φ
  exact ⟨n, e, he⟩

theorem Hull.exists_bound [Module.Finite R₀ R] (h : FiniteEtale p R₀ R) : ∃ k : ℕ, ∀ (A : Type) [CommRing A], Closed p A →
    ∀ (y : R₀ →+* A) (x : Hull p R y), (p : A) ^ k • x ∈ Submodule.span A (Set.range (Hull.r p R y)) := by
  have := h.et
  obtain ⟨k, F, sep⟩ := HullSplit.separability (R₀ := R₀) (R := R) p
  refine ⟨k, fun A _ c y x => ?_⟩
  obtain ⟨n, e, he, ⟨Φ⟩⟩ := Hull.exists_pieces h c y
  have h2 : ∀ i x a, Φ x i = Ideal.Quotient.mk _ a →
      Φ.symm (Pi.single i 1) * x = Φ.symm (Pi.single i 1) * algebraMap A _ a := fun i x a ha => Φ.injective <| by
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    funext l
    by_cases hl : l = i
    · subst hl
      rw [Pi.mul_apply, Pi.mul_apply, ha]; rfl
    · rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul, zero_mul]
  have h3 : ∀ i, (p : A) ^ k • Φ.symm (Pi.single i 1) ∈ Submodule.span A (Set.range (Hull.r p R y)) := fun i =>
    HullSplit.unit_mem sep (Hull.tf y) y (Hull.r p R y) (Hull.r_alg y) (he i) ((Pi.evalAlgHom A _ i).comp Φ.toAlgHom) _
      (by simp) (h2 i) (Hull.exists_pow_mem y _).choose_spec
  choose a ha using fun i => Ideal.Quotient.mk_surjective (Φ x i)
  have h4 : ∑ i, Φ.symm (Pi.single i 1) = 1 := by
    rw [← map_sum, ← map_one Φ.symm]
    exact congrArg _ (Finset.univ_sum_single 1)
  have h5 : (p : A) ^ k • x = ∑ i, a i • (p : A) ^ k • Φ.symm (Pi.single i 1) := by
    conv_lhs => rw [← one_mul x, ← h4, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2 i x _ (ha i).symm, smul_comm, mul_comm, ← Algebra.smul_def]
  rw [h5]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h3 i)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
