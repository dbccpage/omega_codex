import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.HyperplaneInduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.AllWeights.Schemes.Bertini.HyperplaneReductions
import Gln.Reciprocity.AllWeights.Schemes.Bertini.DiscreteValuationRing

noncomputable section

open AlgebraicGeometry CategoryTheory Finset Filter MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.HyperplaneSectionBound

local notation "Qb" => AlgebraicClosure ℚ

theorem map_ne_zero {O K σ : Type} [CommRing O] [IsLocalRing O] [Field K] {res : O →+* K}
    (ker : RingHom.ker res = IsLocalRing.maximalIdeal O) {Δ : MvPolynomial σ O} (ne : Δ.map (IsLocalRing.residue O) ≠ 0) :
    Δ.map res ≠ 0 := by
  intro eq
  refine ne (CompatibilityTheory.MvPolynomial.ext _ _ fun m => ?_)
  have := congrArg (MvPolynomial.coeff m) eq
  rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero, ← RingHom.mem_ker, ker] at this
  rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).2 this

theorem totalDegree_map_le {O K σ : Type} [CommRing O] [CommRing K] (res : O →+* K) (Δ : MvPolynomial σ O) :
    (Δ.map res).totalDegree ≤ Δ.totalDegree :=
  Finset.sup_mono (support_map_subset res Δ)

theorem local_step {ℓ : ℕ} (𝓣 : Theory ℓ) (zeta : ZetaRiemann) {d : ℕ}
    (ih : ∀ (R K : Type) [CommRing R] [Field K] (φ : R →+* Qb) (res : R →+* K) (g : Gal(Qb/ℚ)) (X : Scheme.{0})
      (f : X ⟶ Spec (.of R)), IsVariety d f → IsDatum ℓ φ res g → ∀ i, ∀ α ∈ 𝓣.E f φ g i, ‖α‖ ≤ √(Nat.card K) ^ (i + 1))
    {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] {φ : O →+* Qb} {res : O →+* K} {g : Gal(Qb/ℚ)}
    {X : Scheme.{0}} {f : X ⟶ Spec (.of O)} (h : IsVariety (d + 1) f) (δ : IsDatum ℓ φ res g)
    (ker : RingHom.ker res = IsLocalRing.maximalIdeal O) (i : ℕ) :
    ∀ α ∈ 𝓣.E f φ g i, ‖α‖ ≤ √(Nat.card K) ^ (i + 1) := by
  classical
  haveI := finite δ
  obtain ⟨N, e, closed, rfl⟩ : ∃ (N : ℕ) (e : X ⟶ Space O N), IsClosedImmersion e ∧ e ≫ Space.π O N = f := h.2
  haveI := h.1
  obtain ⟨Δ, ne, bertini⟩ := exists_bertini (d := d) e
  have ne' := map_ne_zero ker ne
  obtain ⟨X₁, Y, f₁, p, c, sec⟩ := exists_isSection e
    ((algebraMap (MvPolynomial (Fin (N + 1)) O) (Localization.Away Δ)).comp C)
    fun l => algebraMap (MvPolynomial (Fin (N + 1)) O) (Localization.Away Δ) (MvPolynomial.X l)
  have hY : IsVariety d (c ≫ f₁) := by
    refine bertini ?_ sec
    have := eval₂_comp_left (algebraMap (MvPolynomial (Fin (N + 1)) O) (Localization.Away Δ)) C MvPolynomial.X Δ
    rw [eval₂_eta] at this
    have unit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Δ) Δ
    rw [this] at unit
    exact unit
  have hX : IsVariety (d + 1) f₁ := h.baseChange sec.square
  obtain ⟨m, φ₀, pos, sections⟩ := δ.exists_sections ne'
  obtain ⟨A, weil⟩ := zeta.exists_weilNumbers h res
  obtain ⟨C, hC, few⟩ := weil.exists_bound
  intro α mem
  have hs := one_lt_sqrt K
  refine le_of_frequently (C := 1 + 2 * (√(2 * C) + 3 * (∑ i ∈ range (2 * (d + 1) + 1), ((𝓣.E (e ≫ Space.π O N) φ g i).card : ℝ)) +
    ‖alternating d (𝓣.E (c ≫ f₁) φ₀ 1) 0‖)) (by positivity) ?_
  have large : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 * Δ.totalDegree ≤ Nat.card K ^ n := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * Δ.totalDegree)] with n h0 h1
    exact ⟨h0, h1.trans (Nat.lt_pow_self Finite.one_lt_card).le⟩
  refine ((frequently_re_pow ((range (2 * (d + 1) + 1)).biUnion fun i => (𝓣.E (e ≫ Space.π O N) φ g i).toFinset) pos).and_eventually
    large).mono ?_
  rintro n ⟨⟨dvd, real⟩, n0, degree⟩
  obtain ⟨K', _, e', card⟩ := exists_extension K n0
  haveI : Finite K' := Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ Nat.card_pos.ne')
  obtain ⟨co, co0, independent, count⟩ := sec.points (e'.comp res)
  have ne'' : Δ.map (e'.comp res) ≠ 0 := by
    rw [← MvPolynomial.map_map]
    exact fun eq => ne' (MvPolynomial.map_injective e' e'.injective (eq.trans (map_zero _).symm))
  obtain ⟨a, good, near⟩ := exists_small_deviation co co0 independent ne''
    (((Nat.mul_le_mul_left 2 (totalDegree_map_le _ Δ)).trans degree).trans card.ge)
  rw [MvPolynomial.eval_map] at good
  obtain ⟨φ₁, res₁, lifts, lifts', δ₁, K'', _, res'', g', δ', δ₀⟩ := sections n dvd K' e' card a good
  have base : res₁.comp ((algebraMap (MvPolynomial (Fin (N + 1)) O) (Localization.Away Δ)).comp MvPolynomial.C) = e'.comp res := by
    rw [← RingHom.comp_assoc, lifts', eval₂Hom_comp_C]
  have coeff : ∀ l, res₁ (algebraMap (MvPolynomial (Fin (N + 1)) O) (Localization.Away Δ) (MvPolynomial.X l)) = a l := fun l => by
    rw [← RingHom.comp_apply, lifts', eval₂Hom_X']
  have count' := count res₁ base
  simp only [coeff] at count'
  have points : Nat.card (Points f₁ res₁) = Nat.card (Points (e ≫ Space.π O N) (e'.comp res)) := by
    rw [card_points_baseChange sec.square, base]
  have G : ∀ i, 𝓣.E f₁ φ₁ (g ^ n) i = (𝓣.E (e ≫ Space.π O N) φ g i).map (· ^ n) := fun i => by
    rw [𝓣.base sec.square (fixes δ₁), lifts, 𝓣.pow _ (fixes δ)]
  have key := one_section 𝓣 zeta hX hY sec.ample δ₁ (ih _ _ _ _ _ _ _ hY δ₁) ?_ hC ?_ ?_ i (α ^ n)
    (by rw [G]; exact Multiset.mem_map_of_mem _ mem)
  · simp only [G, Multiset.card_map] at key
    have root : √(Nat.card K') = √(Nat.card K) ^ n := by
      rw [card, Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [euler 𝓣 zeta hY δ' δ₀ (g ^ n) 1, norm_pow, root, pow_right_comm] at key
    exact key
  · intro j γ memγ
    rw [G] at memγ
    obtain ⟨β, memβ, rfl⟩ := Multiset.mem_map.1 memγ
    by_cases le : j ≤ 2 * (d + 1)
    · exact real β (mem_biUnion.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le le), Multiset.mem_toFinset.2 memβ⟩)
    · rw [𝓣.above h φ g j (not_le.1 le)] at memβ
      exact absurd memβ (Multiset.notMem_zero _)
  · have := few n
    rw [← weil.counts n K' e' card, Complex.norm_natCast] at this
    rw [points, card, Nat.cast_pow]
    exact this
  · rw [points, count']
    exact near

theorem norm_le {ℓ : ℕ} (𝓣 : Theory ℓ) (zeta : ZetaRiemann) (d : ℕ) :
    ∀ (R K : Type) [CommRing R] [Field K] (φ : R →+* Qb) (res : R →+* K) (g : Gal(Qb/ℚ)) (X : Scheme.{0})
      (f : X ⟶ Spec (.of R)), IsVariety d f → IsDatum ℓ φ res g → ∀ i, ∀ α ∈ 𝓣.E f φ g i, ‖α‖ ≤ √(Nat.card K) ^ (i + 1) := by
  induction d with
  | zero => exact fun R K _ _ φ res g X f h δ => dim_zero 𝓣 zeta h δ
  | succ d ih =>
    rintro R K _ _ φ res g X f h ⟨P, j, δ⟩ i
    obtain ⟨k, _, w, ψ, φ', res', -, -, -, rfl, rfl, -, ker, δ'⟩ := δ.exists_local
    haveI : IsDiscreteValuationRing (Localization.AtPrime w.asIdeal) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ w.ne_bot _
    have square := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ψ))
    rw [← 𝓣.base square δ'.fixes]
    exact local_step 𝓣 zeta ih (h.baseChange square) ⟨P, j, δ'⟩ ker i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.HyperplaneSectionBound
