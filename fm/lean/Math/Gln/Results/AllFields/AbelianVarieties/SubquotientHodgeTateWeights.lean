import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Matrix PeriodRingTheory FontaineMazurTheory FontaineMazurTheory.Automorphy.Serre.Tate ReciprocityAllWeights.LocalGlobalCompatibility
open FontaineMazurTheory.DeRham.Kummer (decomposition decomposition_apply)

namespace MainClauses.ArithmeticGeometry.AbelGeometry.Local

section
variable {G C : Type} [Group G] [TopologicalSpace G] [Field C] [MulSemiringAction G C] {χ : G →* C} {r : ℕ} {R : G → Matrix (Fin r) (Fin r) C} {a : Fin r → ℤ}

theorem entry (s : Splits χ R a) : ∃ X Y : Matrix (Fin r) (Fin r) C, ∀ᶠ g in 𝓝 1, ∀ p q, R g p q = ∑ j, X j p * (χ g ^ a j * g • Y q j) := by
  obtain ⟨X, ne, eigen⟩ := s
  refine ⟨X, X⁻¹, (eventually_all.2 eigen).mono fun g eq p q => Eq.symm ?_⟩
  calc ∑ j, X j p * (χ g ^ a j * g • X⁻¹ q j) = ∑ j, g • X⁻¹ q j * ∑ l, R g p l * g • X j l := Finset.sum_congr rfl fun j _ => by rw [eq]; ring
    _ = ∑ l, R g p l * g • (X⁻¹ * X) q l := by
      simp only [mul_apply, Finset.smul_sum, smul_mul', Finset.mul_sum]
      exact Finset.sum_comm.trans (by simp only [mul_left_comm])
    _ = R g p q := by simp [nonsing_inv_mul X ne.isUnit, one_apply]

theorem mem_weights [NonarchimedeanGroup G] [CharZero C] (T : HasNoPeriod χ) (s : Splits χ R a) {τ : G → C} {h : Multiset ℤ} (w : HasTraceWeights χ τ h)
    (u : Fin r → Fin r → C) (eq : ∀ᶠ g in 𝓝 1, τ g = ∑ p, ∑ q, R g p q * u p q) {m : ℤ} (mem : m ∈ h) : ∃ j, a j = m := by
  obtain ⟨ι, _, n, b, c, near, one⟩ := w
  obtain ⟨X, Y, entries⟩ := entry s
  by_contra no
  have zero := T.sum_eq_zero (ι := ι ⊕ Fin r × Fin r × Fin r) (Sum.elim n fun x => a x.2.2) (Sum.elim b fun x => -(X x.2.2 x.1 * u x.1 x.2.1)) (Sum.elim c fun x => Y x.2.1 x.2.2)
    (by
      filter_upwards [near, entries, eq] with g k₁ k₂ k₃
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, k₁, k₃, k₂, Fintype.sum_prod_type, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun j _ => by ring) (Pi.single m 1)
  have off (j) : (Pi.single m 1 : ℤ → C) (a j) = 0 := Pi.single_eq_of_ne (fun e => no ⟨j, e⟩) _
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, off, mul_zero, Finset.sum_const_zero, add_zero, one] at zero
  rw [Multiset.sum_map_eq_nsmul_single m fun _ ne _ => Pi.single_eq_of_ne ne _] at zero
  exact Multiset.count_eq_zero.1 (by simpa using zero) mem
end

attribute [local instance] nonarchimedean_gal

theorem weights_subset {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r n : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {T : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin n) (PadicAlgCl ℓ)}
    {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (sub : IsSubquotient T R) {a b : Multiset ℤ} (h : HasWeights R e a) (w : HasWeights T e b) : ∀ m ∈ b, m ∈ a := fun m mem => by
  obtain ⟨x, a, rfl, near⟩ := h
  obtain ⟨f, eq, act⟩ := exists_fromComplex ℓ
  obtain ⟨s, near⟩ := near.choice
  have splits : Splits (tateCharacter ℓ) (fun g => (R (s g)).val.map (toC ℤ_[ℓ] ℚ_[ℓ])) a := by
    refine ⟨_, det_map_ne_zero f x, fun j => near.mono fun g k i => ?_⟩
    have key := congrArg f (congrFun (k.2 j) i)
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_zpow₀, map_inv₀, IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ], eq, mulVec, dotProduct,
      map_sum] at key
    rw [tateCharacter_apply, map_units_inv, map_inv₀, map_inv₀]
    refine .trans (Finset.sum_congr rfl fun l _ => ?_) key
    rw [map_mul, act]
    exact congrArg (· * _) (eq _).symm
  obtain ⟨u, hu⟩ := (PureGeometricRepresentations.isImage_of_isSubquotient sub).exists_sum
  obtain ⟨_, -, S⟩ := exists_hasSection e
  obtain ⟨j, rfl⟩ := mem_weights S.hasNoPeriod splits w.hasWeightsAt (fun p q => toC ℤ_[ℓ] ℚ_[ℓ] (u p q).trace) (near.mono fun g k => by
    have same : Traces.Galois.inclusion CharactersWithLocalConditions.Qb F (s g) = decomposition e g :=
      AlgEquiv.ext fun y => e.injective ((k.1 y).trans (decomposition_apply e g y).symm)
    rw [← same, Character.Euler.extendedTrace_inclusion, hu]
    simp only [trace_sum, trace_smul, smul_eq_mul, map_sum, map_mul, map_apply]) mem
  exact Multiset.mem_map_of_mem a (Finset.mem_univ_val j)

end MainClauses.ArithmeticGeometry.AbelGeometry.Local
