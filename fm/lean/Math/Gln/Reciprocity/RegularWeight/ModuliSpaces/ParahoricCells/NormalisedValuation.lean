import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ClosedSubschemeCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
set_option linter.unusedSectionVars false
open IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {L : 𝒪} (hL0 : L ≠ 0) (hLu : ¬ IsUnit L)
  (hP : ∀ a : 𝒪, a ≠ 0 → ∃ m k : ℕ, 0 < m ∧ Associated (a ^ m) (L ^ k))
include hL0 hLu hP

omit hP in
theorem ratEq {a : 𝒪} {m k m' k' : ℕ} (hm : 0 < m) (hm' : 0 < m') (h : Associated (a ^ m) (L ^ k))
    (h' : Associated (a ^ m') (L ^ k')) : (k : ℝ) / m = k' / m' := by
  have e1 := h.pow_pow (n := m')
  have e2 := h'.pow_pow (n := m)
  rw [← pow_mul, ← pow_mul] at e1 e2
  rw [mul_comm m m'] at e1
  have := powInj hL0 hLu (e1.symm.trans e2)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast this

omit hL0 hLu in
def associatedPowerValuation (a : 𝒪) : ℝ := by classical exact if h : a = 0 then 0 else
  ((Classical.choose (Classical.choose_spec (hP a h)) : ℕ) : ℝ) / (Classical.choose (hP a h) : ℕ)

theorem associatedPowerValuation_eq {a : 𝒪} (ha : a ≠ 0) {m k : ℕ} (hm : 0 < m) (h : Associated (a ^ m) (L ^ k)) :
    associatedPowerValuation hP a = k / m := by
  unfold associatedPowerValuation
  rw [dif_neg ha]
  have s := Classical.choose_spec (Classical.choose_spec (hP a ha))
  exact ratEq hL0 hLu s.1 hm s.2 h

theorem associatedPowerValuation_mul (a b : 𝒪) (ha : a ≠ 0) (hb : b ≠ 0) : associatedPowerValuation hP (a * b) = associatedPowerValuation hP a + associatedPowerValuation hP b := by
  obtain ⟨m, k, hm, h⟩ := hP a ha
  obtain ⟨n, j, hn, h'⟩ := hP b hb
  have hab : Associated ((a * b) ^ (m * n)) (L ^ (k * n + j * m)) := by
    rw [mul_pow, pow_add, pow_mul, mul_comm m n, pow_mul, pow_mul, pow_mul]
    exact (h.pow_pow (n := n)).mul_mul (h'.pow_pow (n := m))
  rw [associatedPowerValuation_eq hL0 hLu hP (mul_ne_zero ha hb) (Nat.mul_pos hm hn) hab, associatedPowerValuation_eq hL0 hLu hP ha hm h,
    associatedPowerValuation_eq hL0 hLu hP hb hn h']
  push_cast
  field_simp

theorem dvd_iff_associatedPowerValuation_le (a b : 𝒪) (ha : a ≠ 0) (hb : b ≠ 0) : a ∣ b ↔ associatedPowerValuation hP a ≤ associatedPowerValuation hP b := by
  obtain ⟨m, k, hm, h⟩ := hP a ha
  obtain ⟨n, j, hn, h'⟩ := hP b hb
  rw [associatedPowerValuation_eq hL0 hLu hP ha hm h, associatedPowerValuation_eq hL0 hLu hP hb hn h', div_le_div_iff₀ (by positivity) (by positivity),
    ← IsIntegrallyClosed.pow_dvd_pow_iff (Nat.mul_pos hm hn).ne']
  have e1 := h.pow_pow (n := n)
  have e2 := h'.pow_pow (n := m)
  rw [← pow_mul, ← pow_mul] at e1 e2
  rw [mul_comm n m] at e2
  rw [e1.dvd_iff_dvd_left, e2.dvd_iff_dvd_right, pow_dvd_pow_iff hL0 hLu]
  constructor
  · intro h; exact_mod_cast (by linarith [h] : k * n ≤ j * m)
  · intro h; exact_mod_cast h

theorem exists_associatedPowerValuation_eq [IsAlgClosed Ω] (q : ℚ) (hq : 0 ≤ q) : ∃ a, a ≠ 0 ∧ associatedPowerValuation hP a = q := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((L : Ω) ^ q.num.toNat) q.den_pos
  have hxO : x ∈ 𝒪 := by
    apply 𝒪.mem_of_valuation_le_one
    have h1 : 𝒪.valuation x ^ q.den ≤ 1 := by
      rw [← map_pow, hx]
      exact (𝒪.valuation_le_one_iff _).2 (pow_mem L.2 _)
    exact (pow_le_one_iff q.den_pos.ne').1 h1
  let a : 𝒪 := ⟨x, hxO⟩
  have hapow : a ^ q.den = L ^ q.num.toNat := Subtype.ext (by simp [a, hx])
  have ha0 : a ≠ 0 := fun h => pow_ne_zero q.num.toNat hL0 (by rw [← hapow, h, zero_pow q.den_pos.ne'])
  refine ⟨a, ha0, ?_⟩
  rw [associatedPowerValuation_eq hL0 hLu hP ha0 q.den_pos (by rw [hapow])]
  have h2 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [h2, Rat.cast_def]

def normalisedTraitValuation [IsAlgClosed Ω] : NearbyCycles.TraitValuation 𝒪 :=
  ⟨associatedPowerValuation hP, associatedPowerValuation_mul hL0 hLu hP, dvd_iff_associatedPowerValuation_le hL0 hLu hP, exists_associatedPowerValuation_eq hL0 hLu hP⟩

theorem normalisedTraitValuation_apply_eq_one [IsAlgClosed Ω] : (normalisedTraitValuation hL0 hLu hP).v L = 1 := by
  change associatedPowerValuation hP L = 1
  rw [associatedPowerValuation_eq hL0 hLu hP hL0 one_pos (k := 1) (Associated.refl _)]
  norm_num

end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open NearbyCycles
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]

theorem mapId {A : IntegralModel₂ O K} (y : A.Pt) : y.map (𝟙 _) (Category.id_comp _) = y :=
  Subtype.ext (Category.comp_id _)

theorem finDiag (A : IntegralModel₂ O K) : IsFinite (pullback.lift (𝟙 A.M) (𝟙 A.M)
    ((Category.id_comp A.f).trans (Category.id_comp A.f).symm)) := by
  have : IsClosedImmersion (pullback.diagonal A.f) := inferInstance
  exact ((IsClosedImmersion.iff_isFinite_and_mono _).1 this).1

def idCorrespondence (A : IntegralModel₂ O K) : ModelCorrespondence A A where
  C := A
  c₁ := 𝟙 _
  c₂ := 𝟙 _
  o₁ := Category.id_comp _
  o₂ := Category.id_comp _
  fin := finDiag A
  d₁ := 𝟙 _
  d₂ := 𝟙 _
  w₁ := by simp
  w₂ := by simp

theorem sumId (A : IntegralModel₂ O K) (y : A.Pt) :
    ∑ᶠ z : {z : A.Pt // z.map (𝟙 _) (Category.id_comp _) = y},
      Finsupp.single (z.1.map (𝟙 _) (Category.id_comp _)) (1 : ℤ) = Finsupp.single y 1 := by
  have : Unique {z : A.Pt // z.map (𝟙 _) (Category.id_comp _) = y} :=
    ⟨⟨⟨y, mapId y⟩⟩, fun z => Subtype.ext (by rw [← mapId z.1]; exact z.2)⟩
  rw [finsum_unique]
  exact congrArg (fun w => Finsupp.single w (1 : ℤ))
    (default : {z : A.Pt // z.map (𝟙 _) (Category.id_comp _) = y}).2

theorem idCorrespondence_spec (A : IntegralModel₂ O K) : (idCorrespondence A).hk = LinearMap.id ∧ (idCorrespondence A).kh = LinearMap.id ∧
    (∀ y' y, (idCorrespondence A).Rel y' y ↔ y' = y) ∧ IsIso (idCorrespondence A).d₂ ∧ (idCorrespondence A).d₁ = (idCorrespondence A).d₂ := by
  refine ⟨?_, ?_, fun y' y => ⟨?_, ?_⟩, by change IsIso (𝟙 _); infer_instance, rfl⟩
  · apply Finsupp.lhom_ext
    intro y b
    simp only [ModelCorrespondence.hk, Finsupp.linearCombination_single, LinearMap.id_apply]
    erw [sumId A y]
    simp
  · apply Finsupp.lhom_ext
    intro y b
    simp only [ModelCorrespondence.kh, Finsupp.linearCombination_single, LinearMap.id_apply]
    erw [sumId A y]
    simp
  · rintro ⟨z, h1, h2⟩
    erw [mapId] at h1 h2
    rw [← h1, h2]
  · rintro rfl
    exact ⟨y', mapId y', mapId y'⟩

end UnitaryVanishing.GenericFibreDensity
end
end
