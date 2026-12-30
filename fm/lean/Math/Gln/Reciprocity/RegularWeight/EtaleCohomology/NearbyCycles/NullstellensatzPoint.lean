import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace NearbyCycles
namespace NullstellensatzPointLocalization
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem nullPt (F : Type) [Field F] [Algebra O F] [Algebra.FiniteType O F]
    (hm : ∀ c ∈ maximalIdeal O, algebraMap O F c = 0) :
    ∃ ψ : F →+* ResidueField O, ψ.comp (algebraMap O F) = residue O := by
  haveI := (inferInstance : Trait O K).cl'
  let κ : ResidueField O →+* F := Ideal.Quotient.lift _ (algebraMap O F) hm
  letI : Algebra (ResidueField O) F := κ.toAlgebra
  haveI : IsScalarTower O (ResidueField O) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (Ideal.Quotient.lift_mk _ _ _).symm)
  haveI : Algebra.FiniteType (ResidueField O) F := Algebra.FiniteType.of_restrictScalars_finiteType O _ F
  haveI : Module.Finite (ResidueField O) F := finite_of_finite_type_of_isJacobsonRing _ _
  have hs : Function.Surjective κ := IsSepClosed.algebraMap_surjective (ResidueField O) F
  let e := RingEquiv.ofBijective κ ⟨κ.injective, hs⟩
  refine ⟨e.symm.toRingHom, ?_⟩
  ext c
  change e.symm (algebraMap O F c) = residue O c
  rw [e.symm_apply_eq]
  exact (Ideal.Quotient.lift_mk (maximalIdeal O) (algebraMap O F) hm).symm

variable (O) in
abbrev LocalizationAtConstants (R : Type) [CommRing R] [Algebra O R] : Type :=
  Localization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O))

section
variable [IsDomain O] {R : Type} [CommRing R] [Algebra O R]

theorem isUnit_algebraMap_of_ne_zero {c : O} (hc : c ≠ 0) : IsUnit (algebraMap O (LocalizationAtConstants O R) c) := by
  rw [IsScalarTower.algebraMap_apply O R]
  exact IsLocalization.map_units _
    (⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩ : Algebra.algebraMapSubmonoid R (nonZeroDivisors O))

variable (K) in
def extendIntegralPoint (σ : R →+* O) (hσ : σ.comp (algebraMap O R) = RingHom.id O) : LocalizationAtConstants O R →+* K :=
  IsLocalization.lift (M := Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) (g := (algebraMap O K).comp σ) (by
    rintro ⟨_, c, hc, rfl⟩
    have h1 : σ (algebraMap O R c) = c := by rw [← RingHom.comp_apply, hσ, RingHom.id_apply]
    change IsUnit (algebraMap O K (σ (algebraMap O R c)))
    rw [h1, isUnit_iff_ne_zero]
    have := (inferInstance : Trait O K).fr
    exact (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 (nonZeroDivisors.ne_zero hc))

theorem extendIntegralPoint_algebraMap (σ : R →+* O) (hσ : σ.comp (algebraMap O R) = RingHom.id O) (r : R) :
    extendIntegralPoint K σ hσ (algebraMap R (LocalizationAtConstants O R) r) = algebraMap O K (σ r) :=
  IsLocalization.lift_eq _ _

theorem extendIntegralPoint_const (σ : R →+* O) (hσ : σ.comp (algebraMap O R) = RingHom.id O) (c : O) :
    extendIntegralPoint K σ hσ (algebraMap O (LocalizationAtConstants O R) c) = algebraMap O K c := by
  rw [IsScalarTower.algebraMap_apply O R, extendIntegralPoint_algebraMap, ← RingHom.comp_apply σ, hσ, RingHom.id_apply]

def constantInverse {c : O} (hc : c ≠ 0) : LocalizationAtConstants O R := ((isUnit_algebraMap_of_ne_zero (R := R) hc).unit⁻¹ : (LocalizationAtConstants O R)ˣ)

theorem constantInverse_mul {c : O} (hc : c ≠ 0) : constantInverse (R := R) hc * algebraMap O (LocalizationAtConstants O R) c = 1 :=
  (isUnit_algebraMap_of_ne_zero hc).val_inv_mul

theorem algebraMap_injective_fractionField : Function.Injective (algebraMap O K) := by
  have := (inferInstance : Trait O K).fr
  exact IsFractionRing.injective O K

structure UniformGrowthData (R : Type) [CommRing R] [Algebra O R] where
  f₁ : R
  f₂ : R
  g₁ : R
  g₂ : R
  t₁ : O
  t₂ : O
  pa : O
  pb : O
  ht₁ : t₁ ≠ 0
  ht₂ : t₂ ≠ 0
  hpa : pa ≠ 0
  hpb : pb ≠ 0
  e₁ : f₁ * g₁ = algebraMap O R t₁
  e₂ : f₂ * g₂ = algebraMap O R t₂

namespace UniformGrowthData
variable (D : UniformGrowthData (O := O) R)
def gu : LocalizationAtConstants O R := algebraMap R _ D.f₁ * constantInverse D.hpa
def gw : LocalizationAtConstants O R := algebraMap O _ D.pb * algebraMap R _ D.g₁ * constantInverse D.ht₁
def gx : LocalizationAtConstants O R := algebraMap R _ D.f₁ * algebraMap R _ D.g₂ * constantInverse D.ht₂
def GeneratedLocalizationSubalgebra : Subalgebra O (LocalizationAtConstants O R) := Algebra.adjoin O (Set.range (algebraMap R (LocalizationAtConstants O R)) ∪ {D.gu, D.gw, D.gx})

theorem u_eq : D.gu * algebraMap O _ D.pa = algebraMap R _ D.f₁ := by
  rw [gu, mul_assoc, constantInverse_mul, mul_one]

theorem w_eq : D.gw * algebraMap R _ D.f₁ = algebraMap O _ D.pb := by
  have h : algebraMap R (LocalizationAtConstants O R) D.f₁ * algebraMap R _ D.g₁ = algebraMap O _ D.t₁ := by
    rw [← map_mul, D.e₁, ← IsScalarTower.algebraMap_apply]
  calc D.gw * algebraMap R _ D.f₁ = algebraMap O _ D.pb * (algebraMap R (LocalizationAtConstants O R) D.f₁ * algebraMap R _ D.g₁) * constantInverse D.ht₁ := by
        rw [gw]; ring
    _ = _ := by rw [h, mul_assoc, mul_comm (algebraMap O _ D.t₁), constantInverse_mul, mul_one]

theorem x_eq : D.gx * algebraMap R _ D.f₂ = algebraMap R _ D.f₁ := by
  have h : algebraMap R (LocalizationAtConstants O R) D.f₂ * algebraMap R _ D.g₂ = algebraMap O _ D.t₂ := by
    rw [← map_mul, D.e₂, ← IsScalarTower.algebraMap_apply]
  calc D.gx * algebraMap R _ D.f₂ = algebraMap R _ D.f₁ * (algebraMap R (LocalizationAtConstants O R) D.f₂ * algebraMap R _ D.g₂) * constantInverse D.ht₂ := by
        rw [gx]; ring
    _ = _ := by rw [h, mul_assoc, mul_comm (algebraMap O _ D.t₂), constantInverse_mul, mul_one]

theorem f₁_ne (σ : R →+* O) (hσ : σ.comp (algebraMap O R) = RingHom.id O) : σ D.f₁ ≠ 0 := by
  intro h
  have := congrArg σ D.e₁
  rw [map_mul, h, zero_mul, ← RingHom.comp_apply, hσ, RingHom.id_apply] at this
  exact D.ht₁ this.symm

theorem f₂_ne (σ : R →+* O) (hσ : σ.comp (algebraMap O R) = RingHom.id O) : σ D.f₂ ≠ 0 := by
  intro h
  have := congrArg σ D.e₂
  rw [map_mul, h, zero_mul, ← RingHom.comp_apply, hσ, RingHom.id_apply] at this
  exact D.ht₂ this.symm

theorem bound {s : LocalizationAtConstants O R} (hs : s ∈ D.GeneratedLocalizationSubalgebra) : ∃ N : ℕ, ∀ (σ : R →+* O) (hσ : σ.comp (algebraMap O R) = RingHom.id O)
    (q : O), D.pa ∣ σ D.f₁ → σ D.f₁ ∣ D.pb → σ D.f₂ = σ D.f₁ * q →
    ∃ o : O, extendIntegralPoint K σ hσ s * algebraMap O K q ^ N = algebraMap O K o := by
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩ | hy
    · exact ⟨0, fun σ hσ q _ _ _ => ⟨σ r, by rw [pow_zero, mul_one, extendIntegralPoint_algebraMap]⟩⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · refine ⟨0, fun σ hσ q ha _ _ => ?_⟩
      obtain ⟨e, he⟩ := ha
      refine ⟨e, ?_⟩
      rw [pow_zero, mul_one]
      have h := congrArg (extendIntegralPoint K σ hσ) D.u_eq
      rw [map_mul, extendIntegralPoint_const, extendIntegralPoint_algebraMap, he, map_mul] at h
      exact mul_right_cancel₀ ((map_ne_zero_iff _ algebraMap_injective_fractionField).2 D.hpa) (h.trans (mul_comm _ _))
    · refine ⟨0, fun σ hσ q _ hb _ => ?_⟩
      obtain ⟨e, he⟩ := hb
      refine ⟨e, ?_⟩
      rw [pow_zero, mul_one]
      have h := congrArg (extendIntegralPoint K σ hσ) D.w_eq
      rw [map_mul, extendIntegralPoint_const, extendIntegralPoint_algebraMap, he, map_mul] at h
      exact mul_right_cancel₀ ((map_ne_zero_iff _ algebraMap_injective_fractionField).2 (D.f₁_ne σ hσ)) (h.trans (mul_comm _ _))
    · refine ⟨1, fun σ hσ q _ _ hq => ⟨1, ?_⟩⟩
      have h := congrArg (extendIntegralPoint K σ hσ) D.x_eq
      rw [map_mul, extendIntegralPoint_algebraMap, extendIntegralPoint_algebraMap, hq, map_mul, ← mul_assoc, mul_comm _ (algebraMap O K (σ D.f₁)), mul_assoc] at h
      have h2 := mul_left_cancel₀ ((map_ne_zero_iff _ algebraMap_injective_fractionField).2 (D.f₁_ne σ hσ)) (h.trans (mul_one _).symm)
      rw [pow_one, h2, map_one]
  | algebraMap c => exact ⟨0, fun σ hσ q _ _ _ => ⟨c, by rw [pow_zero, mul_one, extendIntegralPoint_const]⟩⟩
  | add y z _ _ hy hz =>
    obtain ⟨N₁, k₁⟩ := hy
    obtain ⟨N₂, k₂⟩ := hz
    refine ⟨N₁ + N₂, fun σ hσ q ha hb hq => ?_⟩
    obtain ⟨o₁, l₁⟩ := k₁ σ hσ q ha hb hq
    obtain ⟨o₂, l₂⟩ := k₂ σ hσ q ha hb hq
    refine ⟨o₁ * q ^ N₂ + o₂ * q ^ N₁, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← l₁, ← l₂, pow_add]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨N₁, k₁⟩ := hy
    obtain ⟨N₂, k₂⟩ := hz
    refine ⟨N₁ + N₂, fun σ hσ q ha hb hq => ?_⟩
    obtain ⟨o₁, l₁⟩ := k₁ σ hσ q ha hb hq
    obtain ⟨o₂, l₂⟩ := k₂ σ hσ q ha hb hq
    refine ⟨o₁ * o₂, ?_⟩
    rw [map_mul, map_mul, ← l₁, ← l₂, pow_add]
    ring

end UniformGrowthData
end
end NullstellensatzPointLocalization
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace NearbyCycles
namespace ValuedPointFiniteness
open NullstellensatzPointLocalization
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem v_one (ν : TraitValuation O) [IsDomain O] : ν.v 1 = 0 := by
  have h := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

theorem v_pow (ν : TraitValuation O) [IsDomain O] {q : O} (hq : q ≠ 0) (N : ℕ) : ν.v (q ^ N) = N * ν.v q := by
  induction N with
  | zero => rw [pow_zero, v_one, Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, ν.mul _ _ (pow_ne_zero _ hq) hq, ih]; push_cast; ring

section
variable [IsDomain O] {R : Type} [CommRing R] [Algebra O R]

theorem one_eq [ValuationRing O] (D : UniformGrowthData (O := O) R) (h : (maximalIdeal O).map (algebraMap O D.GeneratedLocalizationSubalgebra) = ⊤) :
    ∃ m ∈ maximalIdeal O, ∃ s ∈ D.GeneratedLocalizationSubalgebra, algebraMap O (LocalizationAtConstants O R) m * s = 1 := by
  have h1 : (1 : D.GeneratedLocalizationSubalgebra) ∈ (maximalIdeal O).map (algebraMap O D.GeneratedLocalizationSubalgebra) := h ▸ Submodule.mem_top
  have key : ∃ m ∈ maximalIdeal O, ∃ s : D.GeneratedLocalizationSubalgebra, (1 : D.GeneratedLocalizationSubalgebra) = algebraMap O D.GeneratedLocalizationSubalgebra m * s := by
    refine Submodule.span_induction (p := fun y _ => ∃ m ∈ maximalIdeal O, ∃ s : D.GeneratedLocalizationSubalgebra, y = algebraMap O D.GeneratedLocalizationSubalgebra m * s)
      ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨m, hm, 1, (mul_one _).symm⟩
    · exact ⟨0, (maximalIdeal O).zero_mem, 0, by rw [mul_zero]⟩
    · rintro _ _ _ _ ⟨m₁, hm₁, s₁, rfl⟩ ⟨m₂, hm₂, s₂, rfl⟩
      obtain ⟨c, hc | hc⟩ := ValuationRing.cond m₁ m₂
      · exact ⟨m₁, hm₁, s₁ + algebraMap O D.GeneratedLocalizationSubalgebra c * s₂, by rw [← hc, map_mul]; ring⟩
      · exact ⟨m₂, hm₂, algebraMap O D.GeneratedLocalizationSubalgebra c * s₁ + s₂, by rw [← hc, map_mul]; ring⟩
    · rintro r _ _ ⟨m, hm, s, rfl⟩
      exact ⟨m, hm, r * s, by rw [smul_eq_mul]; ring⟩
  obtain ⟨m, hm, s, e⟩ := key
  refine ⟨m, hm, s.1, s.2, ?_⟩
  have := congrArg Subtype.val e
  simp only [Subalgebra.coe_one, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at this
  exact this.symm

theorem nzd (D : UniformGrowthData (O := O) R) {c : O} (hc : c ≠ 0) : algebraMap O D.GeneratedLocalizationSubalgebra c ∈ nonZeroDivisors D.GeneratedLocalizationSubalgebra := by
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => ?_
  have h := congrArg Subtype.val hy
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero] at h
  exact Subtype.ext ((isUnit_algebraMap_of_ne_zero hc).mul_left_eq_zero.1 h)

theorem fin_S [Algebra.FiniteType O R] (D : UniformGrowthData (O := O) R) : Algebra.FiniteType O D.GeneratedLocalizationSubalgebra := by
  classical
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType O R).out
  let T : Finset (LocalizationAtConstants O R) := t.image (algebraMap R _) ∪ {D.gu, D.gw, D.gx}
  have hST : D.GeneratedLocalizationSubalgebra = Algebra.adjoin O (T : Set (LocalizationAtConstants O R)) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro y (⟨r, rfl⟩ | hy)
      · have hr : r ∈ Algebra.adjoin O (t : Set R) := ht ▸ Algebra.mem_top
        have := Algebra.adjoin_image O (IsScalarTower.toAlgHom O R (LocalizationAtConstants O R)) (t : Set R)
        have h2 : algebraMap R (LocalizationAtConstants O R) r ∈ (Algebra.adjoin O (t : Set R)).map (IsScalarTower.toAlgHom O R (LocalizationAtConstants O R)) :=
          ⟨r, hr, rfl⟩
        rw [← this] at h2
        refine Algebra.adjoin_mono ?_ h2
        intro z hz
        simp only [T, Finset.coe_union, Finset.coe_image, Set.mem_union]
        left
        obtain ⟨r', hr', rfl⟩ := hz
        exact ⟨r', hr', rfl⟩
      · apply Algebra.subset_adjoin
        simp only [T, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union]
        right; exact hy
    · apply Algebra.adjoin_mono
      intro z hz
      simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.mem_union] at hz
      rcases hz with ⟨r, _, rfl⟩ | hz
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr hz
  have hfg : D.GeneratedLocalizationSubalgebra.FG := hST ▸ Subalgebra.fg_adjoin_finset T
  exact (Subalgebra.fg_iff_finiteType _).1 hfg

theorem pt_S [Algebra.FiniteType O R] (hL : LiftP O K) (D : UniformGrowthData (O := O) R)
    (h : (maximalIdeal O).map (algebraMap O D.GeneratedLocalizationSubalgebra) ≠ ⊤) :
    ∃ σ : D.GeneratedLocalizationSubalgebra →+* O, σ.comp (algebraMap O D.GeneratedLocalizationSubalgebra) = RingHom.id O := by
  haveI := fin_S D
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal D.GeneratedLocalizationSubalgebra)) (J := Q) bot_le
  haveI : P.IsPrime := hP.1.1
  have hdis := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP
  have hinj : Function.Injective (algebraMap O (D.GeneratedLocalizationSubalgebra ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    rw [IsScalarTower.algebraMap_apply O D.GeneratedLocalizationSubalgebra, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hc
    exact Set.disjoint_left.1 hdis hc (nzd D hc0)
  have hm : ∀ c ∈ maximalIdeal O, algebraMap O (D.GeneratedLocalizationSubalgebra ⧸ Q) c = 0 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply O D.GeneratedLocalizationSubalgebra, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hQle (Ideal.mem_map_of_mem _ hc)
  letI := Ideal.Quotient.field Q
  obtain ⟨ψF, hψF⟩ := nullPt (K := K) (D.GeneratedLocalizationSubalgebra ⧸ Q) hm
  let ψ : D.GeneratedLocalizationSubalgebra ⧸ P →+* ResidueField O := ψF.comp (Ideal.Quotient.factor hPQ)
  have hψ : ψ.comp (algebraMap O (D.GeneratedLocalizationSubalgebra ⧸ P)) = residue O := by
    rw [← hψF]
    ext c
    rfl
  obtain ⟨σD, hσD, -⟩ := AffineModelIntegralRoots.lift_red hL (D.GeneratedLocalizationSubalgebra ⧸ P) hinj algebraMap_injective_fractionField ψ hψ ⊤ (by rw [TopologicalSpace.Opens.coe_top]; exact dense_univ)
  refine ⟨σD.comp (Ideal.Quotient.mk P), ?_⟩
  rw [RingHom.comp_assoc, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq, hσD]

end
end ValuedPointFiniteness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
namespace NearbyCycles
namespace UniformValuationBound
open NullstellensatzPointLocalization ValuedPointFiniteness
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem keyU [IsDomain O] [ValuationRing O] (hL : LiftP O K) (ν : TraitValuation O) {R : Type} [CommRing R] [Algebra O R]
    [Algebra.FiniteType O R] (D : UniformGrowthData (O := O) R) (a b : ℝ) (hpa : ν.v D.pa = a) (hpb : ν.v D.pb = b)
    (H : ∀ σ : R →+* O, σ.comp (algebraMap O R) = RingHom.id O → a ≤ ν.v (σ D.f₁) → ν.v (σ D.f₁) ≤ b →
      ν.v (σ D.f₁) < ν.v (σ D.f₂)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : R →+* O, σ.comp (algebraMap O R) = RingHom.id O → a ≤ ν.v (σ D.f₁) →
      ν.v (σ D.f₁) ≤ b → ν.v (σ D.f₁) + ε ≤ ν.v (σ D.f₂) := by
  by_cases h : (maximalIdeal O).map (algebraMap O D.GeneratedLocalizationSubalgebra) = ⊤
  · obtain ⟨m, hm, s, hs, hms⟩ := one_eq (K := K) D h
    obtain ⟨N, hN⟩ := D.bound (K := K) hs
    by_cases hm0 : m = 0
    · refine ⟨1, one_pos, fun σ hσ _ _ => ?_⟩
      exfalso
      have := congrArg (extendIntegralPoint K σ hσ) hms
      rw [map_mul, extendIntegralPoint_const, hm0, map_zero, zero_mul, map_one] at this
      exact zero_ne_one this
    have hvm : 0 < ν.v m := by
      have hnd : ¬ m ∣ 1 := fun hd => (mem_maximalIdeal _).1 hm (isUnit_of_dvd_one hd)
      rw [ν.dvd m 1 hm0 one_ne_zero, v_one] at hnd
      linarith [not_le.1 hnd]
    refine ⟨ν.v m / (N + 1), by positivity, fun σ hσ ha hb => ?_⟩
    have h1 := D.f₁_ne σ hσ
    have h2 := D.f₂_ne σ hσ
    have hlt := H σ hσ ha hb
    have hda : D.pa ∣ σ D.f₁ := (ν.dvd _ _ D.hpa h1).2 (hpa ▸ ha)
    have hdb : σ D.f₁ ∣ D.pb := (ν.dvd _ _ h1 D.hpb).2 (hpb ▸ hb)
    obtain ⟨q, hq⟩ := (ν.dvd _ _ h1 h2).2 hlt.le
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact h2 hq
    obtain ⟨o, ho⟩ := hN σ hσ q hda hdb hq
    have e := congrArg (extendIntegralPoint K σ hσ) hms
    rw [map_mul, extendIntegralPoint_const, map_one] at e
    have e2 : algebraMap O K (q ^ N) = algebraMap O K (m * o) := by
      rw [map_mul, ← ho, map_pow, ← mul_assoc, e, one_mul]
    have hdv : m ∣ q ^ N := ⟨o, algebraMap_injective_fractionField e2⟩
    rw [ν.dvd m _ hm0 (pow_ne_zero _ hq0), v_pow ν hq0] at hdv
    have hvq : ν.v (σ D.f₂) = ν.v (σ D.f₁) + ν.v q := by rw [hq, ν.mul _ _ h1 hq0]
    have hqpos : 0 < ν.v q := by linarith
    rw [hvq, add_le_add_iff_left, div_le_iff₀ (by positivity)]
    nlinarith
  · exfalso
    obtain ⟨σS, hσS⟩ := pt_S hL D h
    let rS : R →+* D.GeneratedLocalizationSubalgebra := (algebraMap R (LocalizationAtConstants O R)).codRestrict D.GeneratedLocalizationSubalgebra (fun r => Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩))
    have hσA : ∀ c, σS (algebraMap O D.GeneratedLocalizationSubalgebra c) = c := fun c => by rw [← RingHom.comp_apply, hσS, RingHom.id_apply]
    let σ := σS.comp rS
    have hσ : σ.comp (algebraMap O R) = RingHom.id O := by
      ext c
      change σS (rS (algebraMap O R c)) = c
      have : rS (algebraMap O R c) = algebraMap O D.GeneratedLocalizationSubalgebra c :=
        Subtype.ext (IsScalarTower.algebraMap_apply O R (LocalizationAtConstants O R) c).symm
      rw [this, hσA]
    have h1 := D.f₁_ne σ hσ
    have h2 := D.f₂_ne σ hσ
    have mu : D.gu ∈ D.GeneratedLocalizationSubalgebra := Algebra.subset_adjoin (Or.inr (by simp))
    have mw : D.gw ∈ D.GeneratedLocalizationSubalgebra := Algebra.subset_adjoin (Or.inr (by simp))
    have mx : D.gx ∈ D.GeneratedLocalizationSubalgebra := Algebra.subset_adjoin (Or.inr (by simp))
    have eu : (⟨D.gu, mu⟩ : D.GeneratedLocalizationSubalgebra) * algebraMap O D.GeneratedLocalizationSubalgebra D.pa = rS D.f₁ := Subtype.ext D.u_eq
    have ew : (⟨D.gw, mw⟩ : D.GeneratedLocalizationSubalgebra) * rS D.f₁ = algebraMap O D.GeneratedLocalizationSubalgebra D.pb := Subtype.ext D.w_eq
    have ex : (⟨D.gx, mx⟩ : D.GeneratedLocalizationSubalgebra) * rS D.f₂ = rS D.f₁ := Subtype.ext D.x_eq
    have eu' := congrArg σS eu
    have ew' := congrArg σS ew
    have ex' := congrArg σS ex
    rw [map_mul, hσA] at eu' ew'
    rw [map_mul] at ex'
    have ha : D.pa ∣ σ D.f₁ := ⟨σS ⟨D.gu, mu⟩, by rw [mul_comm]; exact eu'.symm⟩
    have hb : σ D.f₁ ∣ D.pb := ⟨σS ⟨D.gw, mw⟩, by rw [mul_comm]; exact ew'.symm⟩
    have hx : σ D.f₂ ∣ σ D.f₁ := ⟨σS ⟨D.gx, mx⟩, by rw [mul_comm]; exact ex'.symm⟩
    have va := (ν.dvd _ _ D.hpa h1).1 ha
    have vb := (ν.dvd _ _ h1 D.hpb).1 hb
    have vx := (ν.dvd _ _ h2 h1).1 hx
    have := H σ hσ (hpa ▸ va) (hpb ▸ vb)
    linarith

end UniformValuationBound
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
namespace NearbyCycles
namespace LocalUniformBound
open IntegralModel₂ IntegralPointsAffineSections
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem locU [IsDomain O] [ValuationRing O] (hL : LiftP O K) (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J)
    (γ : ModelCorrespondence A A) (j : J) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : ∀ y' y, γ.Rel y' y → (a : ℝ) ≤ Δ.deg j y → Δ.deg j y ≤ b → Δ.deg j y < Δ.deg j y') (x : γ.C.M) :
    ∃ V : γ.C.M.Opens, x ∈ V ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : γ.C.Pt, ⊤ ≤ z.1 ⁻¹ᵁ V →
      (a : ℝ) ≤ Δ.deg j (z.map γ.c₂ γ.o₂) → Δ.deg j (z.map γ.c₂ γ.o₂) ≤ b →
      Δ.deg j (z.map γ.c₂ γ.o₂) + ε ≤ Δ.deg j (z.map γ.c₁ γ.o₁) := by
  obtain ⟨a₁, hx₁⟩ := Δ.cov (γ.c₁ x)
  obtain ⟨a₂, hx₂⟩ := Δ.cov (γ.c₂ x)
  obtain ⟨V, hVa, hxV, hVN⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens γ.C.M)
    (show x ∈ γ.c₁ ⁻¹ᵁ Δ.U a₁ ⊓ γ.c₂ ⁻¹ᵁ Δ.U a₂ from ⟨hx₁, hx₂⟩)
  have hV : IsAffineOpen V := hVa
  have h₁ : V ≤ γ.c₁ ⁻¹ᵁ Δ.U a₁ := hVN.trans inf_le_left
  have h₂ : V ≤ γ.c₂ ⁻¹ᵁ Δ.U a₂ := hVN.trans inf_le_right
  letI := openSectionsAlgebra γ.C V
  have := fin_V γ.C hV
  obtain ⟨t₁, ht₁, g₁, hg₁⟩ := Δ.dv a₂ j
  obtain ⟨t₂, ht₂, g₂, hg₂⟩ := Δ.dv a₁ j
  obtain ⟨pa, hpa0, hpa⟩ := ν.sur a ha
  obtain ⟨pb, hpb0, hpb⟩ := ν.sur b hb
  let D : NullstellensatzPointLocalization.UniformGrowthData (O := O) Γ(γ.C.M, V) :=
    { f₁ := γ.c₂.appLE _ V h₂ (Δ.δ a₂ j)
      f₂ := γ.c₁.appLE _ V h₁ (Δ.δ a₁ j)
      g₁ := γ.c₂.appLE _ V h₂ g₁
      g₂ := γ.c₁.appLE _ V h₁ g₂
      t₁ := t₁
      t₂ := t₂
      pa := pa
      pb := pb
      ht₁ := ht₁
      ht₂ := ht₂
      hpa := hpa0
      hpb := hpb0
      e₁ := by rw [← map_mul, ← hg₁, cst_map γ.c₂ γ.o₂ h₂]; rfl
      e₂ := by rw [← map_mul, ← hg₂, cst_map γ.c₁ γ.o₁ h₁]; rfl }
  have hv : ∀ (z : γ.C.Pt) (h : ⊤ ≤ z.1 ⁻¹ᵁ V), Δ.deg j (z.map γ.c₂ γ.o₂) = ν.v (integralPointRingHom z h D.f₁) ∧
      Δ.deg j (z.map γ.c₁ γ.o₁) = ν.v (integralPointRingHom z h D.f₂) := by
    intro z h
    have h₂' : ⊤ ≤ (z.map γ.c₂ γ.o₂).1 ⁻¹ᵁ Δ.U a₂ := fun p hp => h₂ (h hp)
    have h₁' : ⊤ ≤ (z.map γ.c₁ γ.o₁).1 ⁻¹ᵁ Δ.U a₁ := fun p hp => h₁ (h hp)
    rw [Δ.deg_eq a₂ j _ h₂', Δ.deg_eq a₁ j _ h₁', ev_map γ.c₂ γ.o₂ h₂ z h h₂', ev_map γ.c₁ γ.o₁ h₁ z h h₁']
    exact ⟨rfl, rfl⟩
  obtain ⟨ε, hε, hk⟩ := UniformValuationBound.keyU hL ν D a b hpa hpb (fun σ hσ ha' hb' => by
    let z : γ.C.Pt := ⟨ptOf hV σ, ptOf_sec hV σ hσ⟩
    have hz : integralPointRingHom z (ptOf_pre hV σ) = σ := ptOf_eq hV σ hσ
    obtain ⟨e1, e2⟩ := hv z (ptOf_pre hV σ)
    rw [hz] at e1 e2
    have := H _ _ ⟨z, rfl, rfl⟩ (e1 ▸ ha') (e1 ▸ hb')
    rw [e1, e2] at this
    exact this)
  refine ⟨V, hxV, ε, hε, fun z h ha' hb' => ?_⟩
  obtain ⟨e1, e2⟩ := hv z h
  rw [e1] at ha' hb' ⊢
  rw [e2]
  exact hk (integralPointRingHom z h) (integralPointRingHom_section z h) ha' hb'

end LocalUniformBound

theorem uniform_strict_growth_degree (l : ℕ) : UniformStrictGrowth l := by
  intro O K _ _ _ _ _ _ hL ν A J Δ γ j a b ha H
  haveI : IsDomain O := (inferInstance : Trait O K).dom
  haveI : ValuationRing O := ModelValuativeCriterion.valuationRing_of_pointLifting hL
  by_cases hb : 0 ≤ b
  swap
  · refine ⟨1, one_pos, fun y' y _ h1 h2 => absurd (h1.trans h2) ?_⟩
    have : b < a := lt_of_lt_of_le (not_le.1 hb) ha
    exact_mod_cast not_le.2 this
  choose V hxV ε hε hP using LocalUniformBound.locU hL ν Δ γ j a b ha hb H
  have hcov : (Set.univ : Set γ.C.M) ⊆ ⋃ x, (V x : Set γ.C.M) := fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set γ.C.M)) (fun x => (V x).isOpen) hcov
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := s.exists_min_image ε hne
    refine ⟨ε x₀, hε x₀, ?_⟩
    rintro y' y ⟨z, rfl, rfl⟩ h1 h2
    have hp : z.1 (closedPoint O) ∈ ⋃ x ∈ s, (V x : Set γ.C.M) := hs (Set.mem_univ _)
    obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 hp
    have hz : ⊤ ≤ z.1 ⁻¹ᵁ V x := (ModelValuativeCriterion.red_mem (V x) z).1 (by rw [ModelValuativeCriterion.red_pt]; exact hpx)
    have := hP x z hz h1 h2
    linarith [hmin x hx]
  · refine ⟨1, one_pos, ?_⟩
    rintro y' y ⟨z, rfl, rfl⟩ _ _
    exfalso
    have := hs (Set.mem_univ (z.1 (closedPoint O)))
    rw [Finset.not_nonempty_iff_eq_empty.1 hne] at this
    simp at this

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IteratedPullbackColimit
open AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {X U T : SmallScheme₂}
theorem exists_pullback_comp_comparison (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) :
    ∃ β : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ b).obj ((derivedEtalePullback Λ u).obj K)) ((derivedEtalePullback Λ (b ≫ u)).obj K),
      β.comp (DerivedArrowOver.cartesianArrow (b ≫ u) K) (b ≫ u) 0 = (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ u).obj K)).comp (DerivedArrowOver.cartesianArrow u K) (b ≫ u) 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree (b ≫ u) K).bij (𝟙 T) (b ≫ u) (by simp) 0 0 (by simp) _).2 _
def pullbackCompComparison₂ (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) :
    DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ b).obj ((derivedEtalePullback Λ u).obj K)) ((derivedEtalePullback Λ (b ≫ u)).obj K) := Classical.choose (exists_pullback_comp_comparison K u b)
theorem pullbackComp_spec (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) :
    (pullbackCompComparison₂ K u b).comp (DerivedArrowOver.cartesianArrow (b ≫ u) K) (b ≫ u) 0 = (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ u).obj K)).comp (DerivedArrowOver.cartesianArrow u K) (b ≫ u) 0 :=
  Classical.choose_spec (exists_pullback_comp_comparison K u b)
theorem pullbackComp_cart (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) : (pullbackCompComparison₂ K u b).IsCartesianOfDegree := by
  refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := b ≫ u) (k := 0) (by simp) (by simp) ?_ (DerivedArrowOver.cart_isCartesianOfDegree (b ≫ u) K)
  rw [pullbackComp_spec]
  exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
theorem pullbackComp_nat {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (u : U ⟶ X) (b : T ⟶ U) :
    (auxTermNine Λ (auxTermNine Λ α u) b).comp (pullbackCompComparison₂ L u b) (𝟙 T) 0 = (pullbackCompComparison₂ K u b).comp (auxTermNine Λ α (b ≫ u)) (𝟙 T) 0 := by
  refine ((DerivedArrowOver.cart_isCartesianOfDegree (b ≫ u) L).bij (𝟙 T) (b ≫ u) (Category.id_comp _) 0 0 (add_zero 0) _).1 ?_
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), pullbackComp_spec,
    ← DerivedArrowOver.comp_assoc (ef := b) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), apb_comp_cart₂,
    DerivedArrowOver.comp_assoc (ef := b) (fg := u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), apb_comp_cart₂,
    ← DerivedArrowOver.comp_assoc (ef := b ≫ u) (fg := u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), ← pullbackComp_spec,
    DerivedArrowOver.comp_assoc (ef := b ≫ u) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), ← apb_comp_cart₂,
    ← DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0)]
def ppM (S : DerivedDirectSystem Λ X) (u : U ⟶ X) (b : T ⟶ U) : DerivedSystemHom (pull (pull S u) b) (pull S (b ≫ u)) 0 where
  φ m := pullbackCompComparison₂ (S.W m) u b
  φ₀ := pullbackCompComparison₂ S.W₀ u b
  hr m m' h := pullbackComp_nat (S.ρ m m' h) u b
  hb m := pullbackComp_nat (S.β m) u b
theorem ci_on (hS : StalkwiseColimitIsGlobal Λ) (S : DerivedDirectSystem Λ X) (a : ℤ) (hW : ∀ m, (S.W m).IsGE a) (h0 : S.W₀.IsGE a)
    (u : U ⟶ X) [IsQuasiCompactSeparated U] (hx : ∀ x : GPt U, IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β (x.map u).x) (n : ℤ) : (pull S u).IsColimitInDegree n := by
  have h1 : IsCohomologyColimitAt Λ (pull S u).W (pull S u).W₀ (pull S u).ρ (pull S u).β (𝟙 U) :=
    hS (pull S u).W (pull S u).W₀ (pull S u).ρ (pull S u).β a
      (fun m => by have := hW m; exact EtaleCohomologyTheory.derivedEtalePullback_isGE u (S.W m) a)
      (by have := h0; exact EtaleCohomologyTheory.derivedEtalePullback_isGE u S.W₀ a) (pull S u).hβ (pull S u).hρ
      (fun y => (isCohomologyColimitAt_iff (pull S u) y.x).2 fun k =>
        ((ppM S u y.x).ci_iff (fun _ => pullbackComp_cart _ _ _) (pullbackComp_cart _ _ _) k k (zero_add k)).1
          ((isCohomologyColimitAt_iff S (y.map u).x).1 (hx y) k))
  exact ((idM (pull S u)).ci_iff (fun _ => DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) n n (zero_add n)).2
    ((isCohomologyColimitAt_iff (pull S u) (𝟙 U)).1 h1 n)
end IteratedPullbackColimit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace StalkColimitRestriction
open AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {X U T : SmallScheme₂}
theorem isCohomologyColimitAt_iff_of_bijective (S : DerivedDirectSystem Λ X) {a : T ⟶ X} {a' : U ⟶ X} (b : U ⟶ T) (h : b ≫ a = a')
    (hW : ∀ m n, Function.Bijective fun y : PullbackHypercohomologyAlong (S.W m) a n => y.res b a' h)
    (h₀ : ∀ n, Function.Bijective fun y : PullbackHypercohomologyAlong S.W₀ a n => y.res b a' h) :
    IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β a ↔ IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β a' := by
  constructor
  · intro H n
    refine ⟨fun z' => ?_, fun m y' hy' => ?_⟩
    · obtain ⟨z, rfl⟩ := (h₀ n).2 z'
      obtain ⟨m, y, hy⟩ := (H n).1 z
      exact ⟨m, y.res b a' h, by rw [ChartPullbackRestriction.apb_act_res, hy]⟩
    · obtain ⟨y, rfl⟩ := (hW m n).2 y'
      rw [ChartPullbackRestriction.apb_act_res] at hy'
      have h1 : (auxTermNine Λ (S.β m) a).act y n = 0 := (h₀ n).1 (by simp only; rw [hy', PullbackHypercohomologyAlong.res_zero])
      obtain ⟨m', hm, H'⟩ := (H n).2 m y h1
      exact ⟨m', hm, by simp only; rw [ChartPullbackRestriction.apb_act_res, H', PullbackHypercohomologyAlong.res_zero]⟩
  · intro H n
    refine ⟨fun z => ?_, fun m y hy => ?_⟩
    · obtain ⟨m, y', hy'⟩ := (H n).1 (z.res b a' h)
      obtain ⟨y, rfl⟩ := (hW m n).2 y'
      refine ⟨m, y, (h₀ n).1 ?_⟩
      simp only
      rw [← ChartPullbackRestriction.apb_act_res]; exact hy'
    · obtain ⟨m', hm, H2⟩ := (H n).2 m (y.res b a' h) (by rw [ChartPullbackRestriction.apb_act_res, hy, PullbackHypercohomologyAlong.res_zero])
      rw [ChartPullbackRestriction.apb_act_res] at H2
      exact ⟨m', hm, (hW m' n).1 (by simp only; rw [H2, PullbackHypercohomologyAlong.res_zero])⟩
theorem act_bij {Y : SmallScheme₂} {K L : D Λ Y} {φ : DerivedArrowOver (𝟙 Y) 0 K L} (hφ : φ.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology L n => φ.act c n :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 hφ).acyc n n (zero_add n)
def RkOff (Y : X.Opens) (F : Set X) (M : D Λ X) : Prop :=
  ∃ (N : D Λ X) (φ : DerivedArrowOver Y.ι 0 ((derivedEtalePullback Λ Y.ι).obj M) N) (η : DerivedArrowOver (𝟙 X) 0 N M), φ.IsPush ∧
    φ.comp η Y.ι 0 = DerivedArrowOver.cartesianArrow Y.ι M ∧ ∀ z : GPt X, z.pt ∉ F → ((DerivedArrowOver.cartesianArrow z.x N).comp η z.x 0).IsCartesianOfDegree
end StalkColimitRestriction
end NearbyCycles

namespace NearbyCycles
namespace StalkColimitRestriction
open AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {X T : SmallScheme₂}
theorem res_bij_open [IsQuasiCompactSeparated X] {s : T ⟶ X} (hs : IsProEt s) (Y : X.Opens) [IsQuasiCompactSeparated Y] {F : Set X}
    (hsF : ∀ p, s p ∉ F) {M : D Λ X} (hM : Bdd M) (hR : RkOff Y F M) (n : ℤ) :
    Function.Bijective fun y : PullbackHypercohomologyAlong M s n => y.res (s ⁻¹ᵁ Y).ι ((s ⁻¹ᵁ Y).ι ≫ s) rfl := by
  obtain ⟨N, φ, η, hφ, hη, hc⟩ := hR
  obtain ⟨b⟩ := ChartPullbackRestriction.nonempty_baseChangedDirectImage M hM s (isPullback_morphismRestrict s Y) (bcAlong_of_isProEt Y.ι s hs) φ hφ
  have e1 : b.φ'.comp (auxTermNine Λ η s) (s ⁻¹ᵁ Y).ι 0 = DerivedArrowOver.cartesianArrow (s ⁻¹ᵁ Y).ι ((derivedEtalePullback Λ s).obj M) := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree s M).cancel ?_
    have t1 := congrArg DerivedArrowOver.ce (apb_comp_cart₂ η s)
    have t2 := congrArg DerivedArrowOver.ce hη
    have t3 := b.w
    have t4 := b.hψ
    simp only [DerivedArrowOver.comp_ce, Category.assoc] at t1 t2 t3 t4 ⊢
    rw [t1, reassoc_of% t3, t2, t4]
  have hA : (auxTermNine Λ η s).IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun y _ => ?_
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := y.x ≫ s) (k := 0) (by simp) (by simp) ?_ (DerivedArrowOver.cart_isCartesianOfDegree s M)
    have hc' : ((DerivedArrowOver.cartesianArrow (y.x ≫ s) N).comp η (y.x ≫ s) 0).IsCartesianOfDegree := hc (y.map s) (hsF _)
    refine DerivedArrowOver.IsCartesianOfDegree.of_ce_comp_eq (IteratedPullbackColimit.pullbackComp_cart N s y.x) hc' ?_
    have t1 := congrArg DerivedArrowOver.ce (IteratedPullbackColimit.pullbackComp_spec N s y.x)
    have t2 := congrArg DerivedArrowOver.ce (apb_comp_cart₂ η s)
    simp only [DerivedArrowOver.comp_ce, Category.assoc] at t1 t2 ⊢
    rw [reassoc_of% t1, t2]
  obtain ⟨ι, hι⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (s ⁻¹ᵁ Y).ι ((derivedEtalePullback Λ s).obj M)).bij (𝟙 _) (s ⁻¹ᵁ Y).ι (by simp) 0 0 (by simp) _).2
    (DerivedArrowOver.tr M (s ⁻¹ᵁ Y).ι s ((s ⁻¹ᵁ Y).ι ≫ s) rfl)
  have cι : ι.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := (s ⁻¹ᵁ Y).ι) (k := 0) (by simp) (by simp)
    (by simp only at hι; rw [hι]; exact DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have e2 : (ι.comp b.φ' (s ⁻¹ᵁ Y).ι 0).comp (auxTermNine Λ η s) (s ⁻¹ᵁ Y).ι 0 =
      DerivedArrowOver.tr M (s ⁻¹ᵁ Y).ι s ((s ⁻¹ᵁ Y).ι ≫ s) rfl := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree s M).cancel ?_
    have t1 := congrArg DerivedArrowOver.ce e1
    have t2 := congrArg DerivedArrowOver.ce hι
    simp only [DerivedArrowOver.comp_ce, Category.assoc] at t1 t2 ⊢
    rw [reassoc_of% t1, reassoc_of% t2]
  have key : (fun y : PullbackHypercohomologyAlong M s n => y.res (s ⁻¹ᵁ Y).ι ((s ⁻¹ᵁ Y).ι ≫ s) rfl) =
      fun y => ι.act (b.φ'.act ((auxTermNine Λ η s).act y n) n) n := by
    funext y
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0),
      DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add n) (zero_add n) (add_zero 0), e2]
    rfl
  rw [key]
  exact (act_bij cι n).comp ((b.push.acyc n n (zero_add n)).comp (act_bij hA n))
end StalkColimitRestriction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceRestrictionBijection
open AbelianDirectSystem StalkColimitRestriction
variable {Λ : Type} [CommRing Λ] {X X' T : SmallScheme₂}
theorem rkOff_piece (hP : PieceCalculus Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : RkOff s.Y s.F (s.ob K) := by
  obtain ⟨a, ha⟩ := hK
  have hI : Bdd (s.inn K) := ⟨a, (hP.bdd s a ha).2.1⟩
  have hr := hP.res s ⟨a, ha⟩
  obtain ⟨ι, hι⟩ := (hr.bij (𝟙 _) s.Y.ι (by simp) 0 0 (by simp) ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K))).2 (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob K))
  have cι : ι.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := s.Y.ι) (k := 0) (by simp) (by simp)
    (by simp only at hι; rw [hι]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _) hr
  let φ : DerivedArrowOver s.Y.ι 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K)) (s.mid K) := ι.comp (derivedPushArrow s.Y.ι (s.inn K)) s.Y.ι 0
  have e : φ.comp (s.out K) s.Y.ι 0 = ι.comp (s.res K) s.Y.ι 0 :=
    DerivedArrowOver.comp_assoc ι (derivedPushArrow s.Y.ι (s.inn K)) (s.out K) (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0)
  refine ⟨s.mid K, φ, s.out K, ?_, ?_, (hP.out s K).2⟩
  · exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).2 cι).comp (derivedPushArrow_push _ hI) (by simp) (by simp)
  · rw [e]; exact hι
end PieceRestrictionBijection
end NearbyCycles

namespace NearbyCycles
namespace PieceRestrictionBijection
open AbelianDirectSystem StalkColimitRestriction
variable {Λ : Type} [CommRing Λ] {X X' T T' : SmallScheme₂}
theorem res_bij_V [IsQuasiCompactSeparated X] {s : T ⟶ X} (hs : IsProEt s) (Y : X.Opens) [IsQuasiCompactSeparated Y] {F : Set X}
    (hsF : ∀ p, s p ∉ F) {M : D Λ X} (hM : Bdd M) (hR : RkOff Y F M) (V : T.Opens) (hV : V = s ⁻¹ᵁ Y) (n : ℤ) :
    Function.Bijective fun y : PullbackHypercohomologyAlong M s n => y.res V.ι (V.ι ≫ s) rfl := by
  subst hV; exact res_bij_open hs Y hsF hM hR n
theorem res_bij_push [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated T] {r : X' ⟶ X} (hr : UniversalPushforwardBaseChange Λ r) {M' : D Λ X'} (hM' : Bdd M') {W : D Λ X}
    (φ : DerivedArrowOver r 0 M' W) (hφ : φ.IsPush) {s : T ⟶ X} (hs : IsProEt s) {q₁ : T' ⟶ X'} {p' : T' ⟶ T}
    (sq₁ : IsPullback q₁ p' r s) (Y : X.Opens) [IsQuasiCompactSeparated (s ⁻¹ᵁ Y : SmallScheme₂)] (Y' : X'.Opens) [IsQuasiCompactSeparated Y'] (hY : Y' = r ⁻¹ᵁ Y)
    {F' : Set X'} (hsF : ∀ p t, r p = s t → p ∉ F') (hR : RkOff Y' F' M') (n : ℤ) :
    Function.Bijective fun y : PullbackHypercohomologyAlong W s n => y.res (s ⁻¹ᵁ Y).ι ((s ⁻¹ᵁ Y).ι ≫ s) rfl := by
  have hq : IsProEt q₁ := hs.bc sq₁.flip
  have hb1 : BCAlong Λ r s := hr r (𝟙 _) (𝟙 _) IsPullback.of_id_fst s
  obtain ⟨φ₁, h₁⟩ := exists_isBC sq₁ φ (DerivedArrowOver.cartesianArrow q₁ M') (DerivedArrowOver.cartesianArrow s W) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pu₁ : φ₁.IsPush := hb1 φ₁ φ _ _ h₁ hM' hφ
  have sq₂ : IsPullback ((p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι ≫ q₁) (p' ∣_ (s ⁻¹ᵁ Y)) r ((s ⁻¹ᵁ Y).ι ≫ s) :=
    (isPullback_morphismRestrict p' (s ⁻¹ᵁ Y)).flip.paste_horiz sq₁
  have hb2 : BCAlong Λ r ((s ⁻¹ᵁ Y).ι ≫ s) := hr r (𝟙 _) (𝟙 _) IsPullback.of_id_fst _
  obtain ⟨φ₂, h₂⟩ := exists_isBC sq₂ φ (DerivedArrowOver.cartesianArrow _ M') (DerivedArrowOver.cartesianArrow ((s ⁻¹ᵁ Y).ι ≫ s) W) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pu₂ : φ₂.IsPush := hb2 φ₂ φ _ _ h₂ hM' hφ
  have e : φ₂.comp (DerivedArrowOver.tr W (s ⁻¹ᵁ Y).ι s ((s ⁻¹ᵁ Y).ι ≫ s) rfl) ((p' ∣_ (s ⁻¹ᵁ Y)) ≫ (s ⁻¹ᵁ Y).ι) 0 =
      (DerivedArrowOver.tr M' (p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι q₁ ((p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι ≫ q₁) rfl).comp φ₁
        ((p' ∣_ (s ⁻¹ᵁ Y)) ≫ (s ⁻¹ᵁ Y).ι) 0 (morphismRestrict_ι p' (s ⁻¹ᵁ Y)).symm := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree s W).cancel ?_
    have t1 := congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart W (s ⁻¹ᵁ Y).ι s ((s ⁻¹ᵁ Y).ι ≫ s) rfl)
    have t2 := congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart M' (p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι q₁ ((p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι ≫ q₁) rfl)
    have t3 := congrArg DerivedArrowOver.ce h₁.w
    have t4 := congrArg DerivedArrowOver.ce h₂.w
    simp only [DerivedArrowOver.comp_ce, Category.assoc] at t1 t2 t3 t4 ⊢
    rw [t1, t4, t3, reassoc_of% t2]
  have key : (fun c => φ₂.act c n) ∘ (fun y : PullbackHypercohomologyAlong W s n => y.res (s ⁻¹ᵁ Y).ι ((s ⁻¹ᵁ Y).ι ≫ s) rfl) =
      (fun c => PullbackHypercohomologyAlong.res c (p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι ((p' ⁻¹ᵁ (s ⁻¹ᵁ Y)).ι ≫ q₁) rfl) ∘ (fun c => φ₁.act c n) := by
    funext y
    simp only [Function.comp]
    unfold PullbackHypercohomologyAlong.res
    rw [DerivedArrowOver.act_act _ _ _ rfl (zero_add n) (zero_add n) (add_zero 0), e]
    exact (DerivedArrowOver.act_act _ _ _ _ (zero_add n) (zero_add n) (add_zero 0)).symm
  have hV : p' ⁻¹ᵁ (s ⁻¹ᵁ Y) = q₁ ⁻¹ᵁ Y' := by
    rw [hY, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq₁.w]
  have hF : ∀ p, q₁ p ∉ F' := fun p => hsF _ (p' p) (by
    rw [← Scheme.Hom.comp_apply, sq₁.w, Scheme.Hom.comp_apply])
  have b3 := res_bij_V hq Y' hF hM' hR _ hV n
  rw [← Function.Bijective.of_comp_iff' (pu₂.acyc n n (zero_add n)), key]
  exact b3.comp (pu₁.acyc n n (zero_add n))
end PieceRestrictionBijection
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace StalkColimitPushforward
open AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {X Y U T : SmallScheme₂}
theorem isCohomologyColimitAt_of_comp (S : DerivedDirectSystem Λ X) {a : T ⟶ X} {a' : U ⟶ X} (b : U ⟶ T) (h : b ≫ a = a')
    (hW : ∀ m n, Function.Bijective fun y : PullbackHypercohomologyAlong (S.W m) a n => y.res b a' h)
    (h₀ : ∀ n, Function.Injective fun y : PullbackHypercohomologyAlong S.W₀ a n => y.res b a' h)
    (H : IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β a') : IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β a := by
  intro n
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨m, y', hy'⟩ := (H n).1 (z.res b a' h)
    obtain ⟨y, rfl⟩ := (hW m n).2 y'
    refine ⟨m, y, (h₀ n) ?_⟩
    simp only
    rw [← ChartPullbackRestriction.apb_act_res]; exact hy'
  · obtain ⟨m', hm, H2⟩ := (H n).2 m (y.res b a' h) (by rw [ChartPullbackRestriction.apb_act_res, hy, PullbackHypercohomologyAlong.res_zero])
    rw [ChartPullbackRestriction.apb_act_res] at H2
    exact ⟨m', hm, (hW m' n).1 (by simp only; rw [H2, PullbackHypercohomologyAlong.res_zero])⟩
theorem push_isGE {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsPush) (a : ℤ) (hK : K.IsGE a) :
    L.IsGE a := by
  obtain ⟨L', φ', hL', hφ'⟩ := DerivedArrowOver.exists_push f K a
  obtain ⟨w, hw⟩ := (hφ.bij (𝟙 Y) f (by simp) 0 0 (by simp) L').2 φ'
  have hc : w.IsCartesianOfDegree := isCartesianOfDegree_of_push_comm hφ hφ' (DerivedArrowOver.id_isCartesianOfDegree K) (w := w) (by simp only at hw; rw [hw, DerivedArrowOver.id_comp])
  have := hL'
  exact EtaleCohomologyTheory.IsCartesianOfDegree.isGE hc a a (add_zero a)
theorem spec_pt {A : Type} [CommRing A] [SH A] {Ω : Type} [Field Ω] (r : ResidueField A →+* Ω) (p : Sp A) :
    p ⤳ specMapOfRingHom₂ (r.comp (residue A)) (closedPoint Ω) := by
  have : IsLocalHom (r.comp (residue A)) := inferInstance
  have e : specMapOfRingHom₂ (r.comp (residue A)) (closedPoint Ω) = closedPoint A :=
    Spec_closedPoint (f := CommRingCat.ofHom (r.comp (residue A)))
  rw [e]
  exact specializes_closedPoint p
theorem quasiSeparated_open [IsQuasiCompactSeparated X] [TopologicalSpace.NoetherianSpace X] (V : X.Opens) : IsQuasiCompactSeparated V :=
  ⟨isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact _),
    ⟨by rw [← terminal.comp_from V.ι]; infer_instance⟩⟩
theorem qs_preimage_of_isProEt {A : Type} [CommRing A] {s : Sp A ⟶ X} (hs : IsProEt s) (V : X.Opens) [IsQuasiCompactSeparated V] : IsQuasiCompactSeparated (s ⁻¹ᵁ V : SmallScheme₂) := by
  have : QuasiCompact s := by have := hs.isAffineHom; infer_instance
  have : QuasiCompact (s ∣_ V) := inferInstance
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (s ∣_ V), ⟨by rw [← terminal.comp_from (s ⁻¹ᵁ V).ι]; infer_instance⟩⟩
end StalkColimitPushforward
end NearbyCycles
end
end
