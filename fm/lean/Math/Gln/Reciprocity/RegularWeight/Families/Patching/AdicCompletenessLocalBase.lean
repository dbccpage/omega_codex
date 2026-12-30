import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.IwahoriMonoid
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.Pi
section

noncomputable section
namespace ChangeOfWeight.LoLb
open IsLocalRing

theorem isAdicComplete_pow {R : Type} [CommRing R] (I : Ideal R) [h : IsAdicComplete I R] {n : ℕ} (hn : 0 < n) :
    IsAdicComplete (I ^ n) R := by
  let _ : WithIdeal R := ⟨I⟩
  have hI : IsAdic I := rfl
  exact (IsAdic.isAdicComplete_iff (is_ideal_adic_pow hI hn)).2 ((IsAdic.isAdicComplete_iff hI).1 h)

section
set_option linter.unusedSectionVars false
variable {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing S] (oe : R ≃+* S)
  {ϖ : R} (hϖ : Irreducible ϖ)
include oe hϖ

theorem fac_of (x : S) (hx : x ≠ 0) : ∃ (k : ℕ) (u : Sˣ), x = u * oe ϖ ^ k := by
  have hx' : oe.symm x ≠ 0 := by simpa using hx
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx' hϖ
  refine ⟨k, Units.map oe.toMonoidHom u, ?_⟩
  have := congrArg oe hu
  simpa [map_mul, map_pow] using this

theorem fac_pos (x : S) (hx : x ≠ 0) (hu : ¬ IsUnit x) : ∃ (k : ℕ) (u : Sˣ), 0 < k ∧ x = u * oe ϖ ^ k := by
  obtain ⟨k, u, rfl⟩ := fac_of oe hϖ x hx
  refine ⟨k, u, Nat.pos_of_ne_zero fun h => hu ?_, rfl⟩
  simp [h]

theorem isAdicComplete_span_singleton [hc : IsAdicComplete (maximalIdeal R) R] (x : S) (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    IsAdicComplete (Ideal.span {x}) S := by
  obtain ⟨k, u, hk, rfl⟩ := fac_pos oe hϖ x hx hu
  have hm : maximalIdeal R = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h1 : IsAdicComplete (maximalIdeal R ^ k) R := isAdicComplete_pow _ hk
  rw [hm, Ideal.span_singleton_pow] at h1
  have h2 := (IsAdicComplete.congr_ringEquiv (Ideal.span {ϖ ^ k}) oe).2 h1
  rw [Ideal.map_span, Set.image_singleton, map_pow] at h2
  rwa [Ideal.span_singleton_mul_left_unit u.isUnit]

theorem not_unit : ¬ IsUnit (oe ϖ) := fun h => hϖ.not_isUnit ((isUnit_map_iff oe ϖ).1 h)

theorem ne_zero' : oe ϖ ≠ 0 := by simpa using hϖ.ne_zero

theorem isAdicComplete_span_uniformizer [IsAdicComplete (maximalIdeal R) R] : IsAdicComplete (Ideal.span {oe ϖ}) S :=
  isAdicComplete_span_singleton oe hϖ _ (ne_zero' oe hϖ) (not_unit oe hϖ)

theorem mem_span (x : S) (hu : ¬ IsUnit x) : x ∈ Ideal.span {oe ϖ} := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, u, hk, rfl⟩ := fac_pos oe hϖ x hx hu
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem dvd_pow (x : S) (hx : x ≠ 0) : ∃ c : ℕ, x ∣ oe ϖ ^ c := by
  obtain ⟨k, u, rfl⟩ := fac_of oe hϖ x hx
  exact ⟨k, ⟨(u⁻¹ : Sˣ), by rw [mul_comm (u : S), mul_assoc, Units.mul_inv, mul_one]⟩⟩
end

theorem pid_of {R S : Type} [CommRing R] [IsPrincipalIdealRing R] [CommRing S] (oe : R ≃+* S) :
    IsPrincipalIdealRing S := IsPrincipalIdealRing.of_surjective oe.toRingHom oe.surjective

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
namespace ChangeOfWeight
section
variable {O : Type} [CommRing O] (L : LocalDataAtP O)

namespace IwahoriGroupReduction
abbrev redMod : L.IntegralMatrix₂ →+* Matrix (Fin L.m) (Fin L.m) (L.Op ⧸ Ideal.span {L.ϖp}) :=
  (Ideal.Quotient.mk (Ideal.span {L.ϖp})).mapMatrix

theorem tri_iff (g : L.IntegralMatrix₂) : (∀ i j : Fin L.m, j < i → g i j ∈ Ideal.span {L.ϖp}) ↔
    (redMod L g).BlockTriangular id := by
  constructor
  · intro h i j hij
    simp only [redMod, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h i j hij)
  · intro h i j hij
    have := h hij
    simp only [redMod, RingHom.mapMatrix_apply, Matrix.map_apply] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem one_mem : (1 : L.IntegralMatrix₂) ∈ L.IwahoriSet₂ := by
  refine ⟨by simp, fun i j hij => ?_⟩
  rw [Matrix.one_apply_ne (Fin.ne_of_gt hij)]
  exact Ideal.zero_mem _

theorem mul_mem {g h : L.IntegralMatrix₂} (hg : g ∈ L.IwahoriSet₂) (hh : h ∈ L.IwahoriSet₂) : g * h ∈ L.IwahoriSet₂ := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, ?_⟩
  rw [tri_iff, map_mul]
  exact ((tri_iff L g).1 hg.2).mul ((tri_iff L h).1 hh.2)

theorem unit_det (u : Matrix.GeneralLinearGroup (Fin L.m) L.Op) : IsUnit (u : L.IntegralMatrix₂).det :=
  Matrix.isUnit_det_of_left_inverse u.inv_val

theorem inv_mem (u : Matrix.GeneralLinearGroup (Fin L.m) L.Op) (hu : (u : L.IntegralMatrix₂) ∈ L.IwahoriSet₂) :
    ((u⁻¹ : Matrix.GeneralLinearGroup (Fin L.m) L.Op) : L.IntegralMatrix₂) ∈ L.IwahoriSet₂ := by
  refine ⟨unit_det L _, ?_⟩
  rw [tri_iff]
  have hAB : redMod L (u : L.IntegralMatrix₂) * redMod L ((u⁻¹ : Matrix.GeneralLinearGroup (Fin L.m) L.Op) : L.IntegralMatrix₂) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse hAB)
  rw [← Matrix.inv_eq_right_inv hAB]
  exact Matrix.blockTriangular_inv_of_blockTriangular ((tri_iff L _).1 hu.2)

end IwahoriGroupReduction

def LocalDataAtP.IwahoriUnitSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin L.m) L.Op) where
  carrier := {u | (u : L.IntegralMatrix₂) ∈ L.IwahoriSet₂}
  mul_mem' := fun ha hb => IwahoriGroupReduction.mul_mem L ha hb
  one_mem' := IwahoriGroupReduction.one_mem L
  inv_mem' := fun {u} hu => IwahoriGroupReduction.inv_mem L u hu

theorem LocalDataAtP.mem_iwahoriUnitSubgroup_iff (u : Matrix.GeneralLinearGroup (Fin L.m) L.Op) :
    u ∈ L.IwahoriUnitSubgroup ↔ (u : L.IntegralMatrix₂) ∈ L.IwahoriSet₂ := Iff.rfl

def LocalDataAtP.iwahoriToMonoidInclusion : L.IwahoriUnitSubgroup →* L.IwahoriTorusMonoid where
  toFun k := ⟨((k : Matrix.GeneralLinearGroup (Fin L.m) L.Op) : L.IntegralMatrix₂), Submonoid.subset_closure (Or.inl k.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem LocalDataAtP.iwahoriToMonoidInclusion_val (k : L.IwahoriUnitSubgroup) :
    ((L.iwahoriToMonoidInclusion k : L.IwahoriTorusMonoid) : L.IntegralMatrix₂) = ((k : Matrix.GeneralLinearGroup (Fin L.m) L.Op) : L.IntegralMatrix₂) := rfl

theorem LocalDataAtP.cls_iwahoriToMonoidInclusion (k : L.IwahoriUnitSubgroup) : L.cls (L.iwahoriToMonoidInclusion k) = 1 :=
  (Quot.sound ⟨_, k.2, 1, IwahoriGroupReduction.one_mem L, by
    show ((k : Matrix.GeneralLinearGroup (Fin L.m) L.Op) : L.IntegralMatrix₂) = _ * 1 * 1
    rw [mul_one, mul_one]⟩).symm

abbrev LocalDataAtP.UniformizerLocalization : Type := Localization.Away L.ϖp

def LocalDataAtP.eG : L.IwahoriTorusMonoid →* Matrix (Fin L.m) (Fin L.m) L.UniformizerLocalization :=
  (RingHom.mapMatrix (m := Fin L.m) (algebraMap L.Op L.UniformizerLocalization)).toMonoidHom.comp L.IwahoriTorusMonoid.subtype

theorem LocalDataAtP.eG_apply_eq_algebraMap (d : L.IwahoriTorusMonoid) (i j : Fin L.m) :
    L.eG d i j = algebraMap L.Op L.UniformizerLocalization ((d : L.IntegralMatrix₂) i j) := rfl

end
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
section
variable {O : Type} [CommRing O] (L : LocalDataAtP O)

namespace LoDf

theorem exists_unit_of_mem_iwahoriSet {g : L.IntegralMatrix₂} (hg : g ∈ L.IwahoriSet₂) :
    ∃ u : Matrix.GeneralLinearGroup (Fin L.m) L.Op, u ∈ L.IwahoriUnitSubgroup ∧ (u : L.IntegralMatrix₂) = g := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det g).2 hg.1
  exact ⟨u, (L.mem_iwahoriUnitSubgroup_iff u).2 (hu ▸ hg), hu⟩

theorem inv_mem_iwahoriSet {g : L.IntegralMatrix₂} (hg : g ∈ L.IwahoriSet₂) : g⁻¹ ∈ L.IwahoriSet₂ := by
  obtain ⟨u, hu, rfl⟩ := exists_unit_of_mem_iwahoriSet L hg
  rw [← Matrix.coe_units_inv]
  exact IwahoriGroupReduction.inv_mem L u hu

theorem inv_mul {g : L.IntegralMatrix₂} (hg : g ∈ L.IwahoriSet₂) : g⁻¹ * g = 1 :=
  Matrix.nonsing_inv_mul g hg.1

theorem mul_inv {g : L.IntegralMatrix₂} (hg : g ∈ L.IwahoriSet₂) : g * g⁻¹ = 1 :=
  Matrix.mul_nonsing_inv g hg.1

theorem doubleCosetRel_equivalence : Equivalence L.DcR where
  refl δ := ⟨1, IwahoriGroupReduction.one_mem L, 1, IwahoriGroupReduction.one_mem L, by rw [one_mul, mul_one]⟩
  symm := by
    rintro δ δ' ⟨k, hk, k', hk', h⟩
    refine ⟨k⁻¹, inv_mem_iwahoriSet L hk, k'⁻¹, inv_mem_iwahoriSet L hk', ?_⟩
    rw [h, ← mul_assoc, ← mul_assoc, inv_mul L hk, one_mul, mul_assoc, mul_inv L hk', mul_one]
  trans := by
    rintro δ δ' δ'' ⟨k, hk, k', hk', h⟩ ⟨l, hl, l', hl', h'⟩
    refine ⟨l * k, IwahoriGroupReduction.mul_mem L hl hk, k' * l', IwahoriGroupReduction.mul_mem L hk' hl', ?_⟩
    rw [h', h]
    simp only [mul_assoc]

end LoDf

theorem LocalDataAtP.cls_eq_iff (δ δ' : L.IwahoriTorusMonoid) : L.cls δ = L.cls δ' ↔ L.DcR δ δ' :=
  ⟨fun h => (LoDf.doubleCosetRel_equivalence L).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem LocalDataAtP.cls_eq_one_iff (k : L.IwahoriTorusMonoid) : L.cls k = 1 ↔ (k : L.IntegralMatrix₂) ∈ L.IwahoriSet₂ := by
  rw [show (1 : L.IwahoriDoubleCoset₃) = L.cls 1 from rfl, LocalDataAtP.cls_eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    have h1 : (1 : L.IntegralMatrix₂) = a * (k : L.IntegralMatrix₂) * b := h
    have hk : (k : L.IntegralMatrix₂) = a⁻¹ * b⁻¹ := by
      have := congrArg (fun x => a⁻¹ * x * b⁻¹) h1
      simp only [mul_one] at this
      rw [this, ← mul_assoc, ← mul_assoc, LoDf.inv_mul L ha, one_mul, mul_assoc,
        LoDf.mul_inv L hb, mul_one]
    rw [hk]
    exact IwahoriGroupReduction.mul_mem L (LoDf.inv_mem_iwahoriSet L ha) (LoDf.inv_mem_iwahoriSet L hb)
  · intro hk
    refine ⟨(k : L.IntegralMatrix₂)⁻¹, LoDf.inv_mem_iwahoriSet L hk, 1, IwahoriGroupReduction.one_mem L, ?_⟩
    show (1 : L.IntegralMatrix₂) = _
    rw [mul_one, LoDf.inv_mul L hk]

theorem LocalDataAtP.cls_mul_mul (k δ k' : L.IwahoriTorusMonoid) (hk : L.cls k = 1) (hk' : L.cls k' = 1) :
    L.cls (k * δ * k') = L.cls δ :=
  ((L.cls_eq_iff _ _).2 ⟨k, (L.cls_eq_one_iff k).1 hk, k', (L.cls_eq_one_iff k').1 hk', rfl⟩).symm

end
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ConeExactSequence

section
variable {R : Type} [CommRing R] (S : Submonoid R) {X Y Z : Type} [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z]

def localizedLinearMap (g : X →ₗ[R] Y) : LocalizedModule S X →ₗ[Localization S] LocalizedModule S Y :=
  LinearMap.extendScalarsOfIsLocalization S (Localization S)
    (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S X) (LocalizedModule.mkLinearMap S Y) g)

theorem localizedLinearMap_apply (g : X →ₗ[R] Y) (x : LocalizedModule S X) :
    localizedLinearMap S g x = IsLocalizedModule.map S (LocalizedModule.mkLinearMap S X)
      (LocalizedModule.mkLinearMap S Y) g x := by
  simp only [localizedLinearMap, LinearMap.extendScalarsOfIsLocalization_apply']

theorem sq_kill (g : X →ₗ[R] Y) (h : Y →ₗ[R] Z) (e : LinearMap.range g = LinearMap.ker h)
    (c : Localization S) (hX : ∀ x : LocalizedModule S X, c • x = 0)
    (hZ : ∀ z : LocalizedModule S Z, c • z = 0) (y : LocalizedModule S Y) : c ^ 2 • y = 0 := by
  have ex := LocalizedModule.map_exact S g h (LinearMap.exact_iff.mpr e.symm)
  have h1 : localizedLinearMap S h (c • y) = 0 := by rw [map_smul, hZ]
  rw [localizedLinearMap_apply] at h1
  obtain ⟨x, hx⟩ := (ex (c • y)).1 h1
  rw [← localizedLinearMap_apply] at hx
  rw [pow_two, mul_smul, ← hx, ← map_smul, hX, map_zero]

theorem sq_smul_eq_zero_of_injective (h : Y →ₗ[R] Z) (hi : Function.Injective h) (c : Localization S)
    (hZ : ∀ z : LocalizedModule S Z, c • z = 0) (y : LocalizedModule S Y) : c ^ 2 • y = 0 := by
  have h1 : c • y = 0 := by
    have hinj : Function.Injective (localizedLinearMap S h) := by
      intro a b hab
      rw [localizedLinearMap_apply, localizedLinearMap_apply] at hab
      exact IsLocalizedModule.map_injective S (LocalizedModule.mkLinearMap S Y)
        (LocalizedModule.mkLinearMap S Z) h hi hab
    apply hinj
    rw [map_smul, hZ, map_zero]
  rw [pow_two, mul_smul, h1, smul_zero]
end

end ConeExactSequence
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

namespace ChangeOfWeight.LocalDimensionBounds
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ptUnder (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (q : Ideal A.R) (hq : q.IsPrime)
    (hl : (l : A.R) ∉ q) : ∃ y : Pt A, q ≤ RingHom.ker y := by
  have hlt : q < q ⊔ lam A := lt_of_le_of_ne le_sup_left fun e =>
    hl (e ▸ Ideal.mem_sup_right PolarisedDeformation.ca1.l_lam)
  have h1 := PolarisedDeformation.ca1.kd_add_one_le_of_prime_lt hq hlt
  obtain ⟨n, hn⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top hq.ne_top
  obtain ⟨m, hm⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top (I := q ⊔ lam A) (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal _).ne_top (sup_le (le_maximalIdeal hq.ne_top) PolarisedDeformation.ca1.lam_le))
  rw [hn, hm] at h1
  have h2 : m + 1 ≤ n := by exact_mod_cast h1
  obtain ⟨e, he, s, hs, hmax⟩ := PolarisedDeformation.ca1.sop (A := A) (I := q ⊔ lam A) (d := m) hm.le
  have hfin : Module.Finite (OE E) (A.R ⧸ (q ⊔ Ideal.span (Set.range s))) :=
    PolarisedDeformation.ca1.fin_quot fd fun p hp h => by
      have hle : q ⊔ lam A ⊔ Ideal.span (Set.range s) ≤ p :=
        sup_le (sup_le (le_sup_left.trans (le_sup_left.trans h)) (le_sup_right.trans h))
          ((le_sup_right : Ideal.span (Set.range s) ≤ q ⊔ Ideal.span (Set.range s)).trans
            (le_sup_left.trans h))
      exact hmax.trans ((Ideal.radical_mono hle).trans hp.radical.le)
  have h3 : ((e + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim A q := by
    rw [hn]; exact_mod_cast (show e + 1 ≤ n by omega)
  obtain ⟨y, hy⟩ := PolarisedDeformation.C.ptEx l E A q e s fd hs h3 hfin
  exact ⟨y, le_sup_left.trans hy⟩

end ChangeOfWeight.LocalDimensionBounds
end
section

namespace ChangeOfWeight.StableSubringClosure
variable {A E : Type} [CommRing A] [CommRing E] (φ : A →+* E) {C : ℕ} (x : Fin C → E)

def mono (e : Fin C → Fin C) : E := ∏ k, x k ^ (e k : ℕ)

def pv (a : (Fin C → Fin C) → A) : E := ∑ e : Fin C → Fin C, φ (a e) * mono x e

def CombinationSet : Set E := Set.range (pv φ x)

theorem pv_add_pv (a a' : (Fin C → Fin C) → A) : pv φ x a + pv φ x a' = pv φ x (a + a') := by
  simp only [pv, ← Finset.sum_add_distrib, Pi.add_apply, map_add, add_mul]

theorem pv_neg (a : (Fin C → Fin C) → A) : -pv φ x a = pv φ x (-a) := by
  simp only [pv, ← Finset.sum_neg_distrib, Pi.neg_apply, map_neg, neg_mul]

theorem monomialCombination_zero : pv φ x 0 = 0 := by
  simp only [pv, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

theorem mul_monomialCombination (c : A) (a : (Fin C → Fin C) → A) : φ c * pv φ x a = pv φ x (fun e => c * a e) := by
  simp only [pv, Finset.mul_sum, map_mul, mul_assoc]

theorem zero_mem : (0 : E) ∈ CombinationSet φ x := ⟨0, monomialCombination_zero φ x⟩

theorem add_mem {z w : E} (hz : z ∈ CombinationSet φ x) (hw : w ∈ CombinationSet φ x) : z + w ∈ CombinationSet φ x := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hw
  exact ⟨a + b, (pv_add_pv φ x a b).symm⟩

theorem neg_mem {z : E} (hz : z ∈ CombinationSet φ x) : -z ∈ CombinationSet φ x := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨-a, (pv_neg φ x a).symm⟩

theorem smul_mem (c : A) {z : E} (hz : z ∈ CombinationSet φ x) : φ c * z ∈ CombinationSet φ x := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨_, (mul_monomialCombination φ x c a).symm⟩

theorem sum_mem {ι : Type} (s : Finset ι) (F : ι → E) (hF : ∀ i ∈ s, F i ∈ CombinationSet φ x) :
    ∑ i ∈ s, F i ∈ CombinationSet φ x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_mem φ x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem φ x (hF i (Finset.mem_insert_self i s)) (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem mono_mem (c : A) (e : Fin C → Fin C) : φ c * mono x e ∈ CombinationSet φ x := by
  classical
  refine ⟨fun e' => if e' = e then c else 0, ?_⟩
  simp only [pv, apply_ite φ, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def e0 : Fin C → Fin C := fun k => ⟨0, Nat.zero_lt_of_lt k.2⟩

theorem mono_e0 : mono x (e0 (C := C)) = 1 := by
  simp only [mono, e0, pow_zero, Finset.prod_const_one]

theorem one_mem : (1 : E) ∈ CombinationSet φ x := by
  have h := mono_mem φ x 1 e0
  rwa [mono_e0, map_one, one_mul] at h

theorem pow_red [Finite E] (hC : Nat.card E ≤ C) (y : E) : ∃ i, i < C ∧ y ^ C = y ^ i := by
  have hni : ¬ Function.Injective (fun i : Fin (C + 1) => y ^ (i : ℕ)) := by
    intro hinj
    have := Nat.card_le_card_of_injective _ hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
  have key : ∀ a b : Fin (C + 1), y ^ (a : ℕ) = y ^ (b : ℕ) → (a : ℕ) < b → ∃ i, i < C ∧ y ^ C = y ^ i := by
    intro a b h hlt
    have hb := b.2
    refine ⟨C - b + a, by omega, ?_⟩
    calc y ^ C = y ^ (C - b) * y ^ (b : ℕ) := by rw [← pow_add]; congr 1; omega
      _ = y ^ (C - b) * y ^ (a : ℕ) := by rw [h]
      _ = y ^ (C - b + a) := by rw [← pow_add]
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact key a b hab h
  · exact key b a hab.symm h

theorem monomial_update (e : Fin C → Fin C) (k : Fin C) (v : Fin C) :
    mono x (Function.update e k v) = x k ^ (v : ℕ) * ∏ k' ∈ ({k}ᶜ : Finset (Fin C)), x k' ^ (e k' : ℕ) := by
  classical
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl k, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k' hk' => ?_
  rw [Function.update_of_ne]
  simpa using hk'

theorem mono_eq (e : Fin C → Fin C) (k : Fin C) :
    mono x e = x k ^ (e k : ℕ) * ∏ k' ∈ ({k}ᶜ : Finset (Fin C)), x k' ^ (e k' : ℕ) := by
  classical
  have := monomial_update x e k (e k)
  rwa [Function.update_eq_self] at this

theorem x_mul_mono [Finite E] (hC : Nat.card E ≤ C) (k : Fin C) (e : Fin C → Fin C) :
    ∃ e', x k * mono x e = mono x e' := by
  classical
  rw [mono_eq x e k, ← mul_assoc, ← pow_succ']
  by_cases h : (e k : ℕ) + 1 < C
  · exact ⟨Function.update e k ⟨e k + 1, h⟩, by rw [monomial_update]⟩
  · have h2 : (e k : ℕ) + 1 = C := by have := (e k).2; omega
    obtain ⟨i, hi, hpow⟩ := pow_red hC (x k)
    refine ⟨Function.update e k ⟨i, hi⟩, ?_⟩
    rw [monomial_update, h2, hpow]

theorem x_mul [Finite E] (hC : Nat.card E ≤ C) (k : Fin C) {z : E} (hz : z ∈ CombinationSet φ x) : x k * z ∈ CombinationSet φ x := by
  obtain ⟨a, rfl⟩ := hz
  unfold pv
  rw [Finset.mul_sum]
  refine sum_mem φ x _ _ fun e _ => ?_
  obtain ⟨e', he'⟩ := x_mul_mono x hC k e
  rw [mul_left_comm, he']
  exact mono_mem φ x _ _

def multiplierSubring₂ : Subring E where
  carrier := {z | ∀ w ∈ CombinationSet φ x, z * w ∈ CombinationSet φ x}
  mul_mem' := fun {z z'} hz hz' w hw => by rw [mul_assoc]; exact hz _ (hz' w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {z z'} hz hz' w hw => by rw [add_mul]; exact add_mem φ x (hz w hw) (hz' w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem φ x
  neg_mem' := fun {z} hz w hw => by rw [neg_mul]; exact neg_mem φ x (hz w hw)

theorem closure_sub [Finite E] (hC : Nat.card E ≤ C) {z : E}
    (hz : z ∈ Subring.closure (Set.range φ ∪ Set.range x)) : z ∈ CombinationSet φ x := by
  have hle : Subring.closure (Set.range φ ∪ Set.range x) ≤ multiplierSubring₂ φ x := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨k, rfl⟩)
    · exact fun w hw => smul_mem φ x c hw
    · exact fun w hw => x_mul φ x hC k hw
  have := hle hz (1 : E) (one_mem φ x)
  rwa [mul_one] at this

end ChangeOfWeight.StableSubringClosure
end
section

namespace ChangeOfWeight.QuotientRepresentativeCover
open StableSubringClosure

noncomputable def rep {A : Type} [CommRing A] (m : Ideal A) : A ⧸ m → A :=
  Function.surjInv (Ideal.Quotient.mk_surjective (I := m))

theorem rep_spec {A : Type} [CommRing A] (m : Ideal A) (y : A ⧸ m) : Ideal.Quotient.mk m (rep m y) = y :=
  Function.surjInv_eq _ y

noncomputable def shp {A H : Type} [CommRing A] [CommRing H] (s : A →+* H) (m : Ideal A) {C : ℕ}
    (y : (Fin C → Fin C) → A ⧸ m) (τ : Fin C → H) : H :=
  ∑ e : Fin C → Fin C, s (rep m (y e)) * ∏ k, τ k ^ (e k : ℕ)

section
variable {A H : Type} [CommRing A] [CommRing H] (s : A →+* H) {Q : Type} [Fintype Q] (X : Q → Type)
  [∀ q, AddCommGroup (X q)] [∀ q, Module H (X q)]

noncomputable def rho : H →+* (∀ q, Module.End H (X q)) := RingHom.pi fun q => algebraMap H (Module.End H (X q))

omit [Fintype Q] in
theorem mem_ker (x : H) : x ∈ RingHom.ker (rho X) ↔ ∀ q (v : X q), x • v = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h q v
    have := LinearMap.congr_fun (congrFun h q) v
    exact this
  · intro h
    funext q
    exact LinearMap.ext fun v => h q v

theorem card_quo [∀ q, Finite (X q)] (C1 : ℕ) (hX : ∀ q, Nat.card (X q) ≤ C1) :
    Finite (H ⧸ RingHom.ker (rho X)) ∧
      Nat.card (H ⧸ RingHom.ker (rho X)) ≤ ∏ q : Q, (C1 + 1) ^ (C1 + 1) := by
  classical
  let ι' : H ⧸ RingHom.ker (rho X) → ∀ q, X q → X q := fun z q => ⇑(RingHom.kerLift (rho X) z q)
  have hinj : Function.Injective ι' := fun z z' h => RingHom.kerLift_injective _
    (funext fun q => LinearMap.ext fun v => congrFun (congrFun h q) v)
  refine ⟨Finite.of_injective ι' hinj, (Nat.card_le_card_of_injective ι' hinj).trans ?_⟩
  rw [Nat.card_pi]
  refine Finset.prod_le_prod' fun q _ => ?_
  rw [Nat.card_fun]
  have h1 := hX q
  have h2 : 1 ≤ Nat.card (X q) := Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩)
  calc Nat.card (X q) ^ Nat.card (X q)
      ≤ (C1 + 1) ^ Nat.card (X q) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (C1 + 1) ^ (C1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
end

theorem cover {H E : Type} (π : H → E) (S : Set H) (hS : S.Nonempty) (C : ℕ) [Finite E] (hE : Nat.card E ≤ C) :
    ∃ τ : Fin C → S, ∀ x ∈ S, ∃ k, π (τ k) = π x := by
  classical
  let T : Type := {e : E // ∃ x ∈ S, π x = e}
  have hT : Nat.card T ≤ C := (Nat.card_le_card_of_injective (Subtype.val : T → E) Subtype.val_injective).trans hE
  let eq := Finite.equivFin T
  obtain ⟨x0, hx0⟩ := hS
  refine ⟨fun k => if hk : (k : ℕ) < Nat.card T then
      ⟨(eq.symm ⟨k, hk⟩).2.choose, (eq.symm ⟨k, hk⟩).2.choose_spec.1⟩ else ⟨x0, hx0⟩, fun x hx => ?_⟩
  let i := eq ⟨π x, x, hx, rfl⟩
  refine ⟨⟨i, lt_of_lt_of_le i.2 hT⟩, ?_⟩
  have hi : ((⟨i, lt_of_lt_of_le i.2 hT⟩ : Fin C) : ℕ) < Nat.card T := i.2
  simp only [dif_pos hi]
  have h1 := (eq.symm ⟨i, hi⟩).2.choose_spec.2
  rw [h1]
  have : (⟨(i : ℕ), hi⟩ : Fin (Nat.card T)) = i := rfl
  rw [this, Equiv.symm_apply_apply]

end ChangeOfWeight.QuotientRepresentativeCover
end
section

namespace ChangeOfWeight.InversePowerLevel
open StableSubringClosure QuotientRepresentativeCover

variable {A H : Type} [CommRing A] [CommRing H] (s : A →+* H) {Q : Type} [Fintype Q] (X : Q → Type)
  [∀ q, AddCommGroup (X q)] [∀ q, Module H (X q)]

omit [Fintype Q] in
theorem inv_pow {E : Type} [CommRing E] [Finite E] (u v : E) (huv : u * v = 1) : ∃ N : ℕ, v = u ^ N := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => u ^ i)
  have key : ∀ a b : ℕ, a < b → u ^ a = u ^ b → ∃ N : ℕ, v = u ^ N := by
    intro a b hlt h
    have h1 : u ^ (b - a) = 1 := by
      have e : u ^ b = u ^ a * u ^ (b - a) := by rw [← pow_add]; congr 1; omega
      have h2 : v ^ a * u ^ a = 1 := by rw [← mul_pow, mul_comm, huv, one_pow]
      calc u ^ (b - a) = (v ^ a * u ^ a) * u ^ (b - a) := by rw [h2, one_mul]
        _ = v ^ a * u ^ b := by rw [mul_assoc, ← e]
        _ = 1 := by rw [← h, h2]
    refine ⟨b - a - 1, ?_⟩
    calc v = v * u ^ (b - a) := by rw [h1, mul_one]
      _ = v * (u * u ^ (b - a - 1)) := by rw [← pow_succ']; congr 2; omega
      _ = u ^ (b - a - 1) := by rw [← mul_assoc, mul_comm v u, huv, one_mul]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

theorem level [∀ q, Finite (X q)] (C1 : ℕ) (hX : ∀ q, Nat.card (X q) ≤ C1) (m : Ideal A)
    (hm : ∀ r ∈ m, ∀ q (v : X q), s r • v = 0) (S : Set H) (hS : S.Nonempty) (h h' : H)
    (hh' : h' ∈ Subring.closure (Set.range s ∪ S ∪ {y | ∃ x ∈ S, x * y = 1})) (hact : ∀ q (v : X q), h • v = h' • v) :
    ∃ (y : (Fin (∏ q : Q, (C1 + 1) ^ (C1 + 1)) → Fin (∏ q : Q, (C1 + 1) ^ (C1 + 1))) → A ⧸ m)
      (τ : Fin (∏ q : Q, (C1 + 1) ^ (C1 + 1)) → S),
      ∀ q (v : X q), (h - shp s m y (fun k => (τ k : H))) • v = 0 := by
  classical
  set C := ∏ q : Q, (C1 + 1) ^ (C1 + 1)
  obtain ⟨hfin, hcard⟩ := card_quo (H := H) X C1 hX
  let π := Ideal.Quotient.mk (RingHom.ker (rho (H := H) X))
  obtain ⟨τ, hτ⟩ := cover π S hS C hcard
  let x : Fin C → H ⧸ RingHom.ker (rho (H := H) X) := fun k => π (τ k)
  have hle : Subring.closure (Set.range s ∪ S ∪ {y | ∃ x ∈ S, x * y = 1}) ≤
      (Subring.closure (Set.range (π.comp s) ∪ Set.range x)).comap π := by
    rw [Subring.closure_le]
    rintro z ((⟨c, rfl⟩ | hz) | ⟨w, hw, hwz⟩)
    · exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
    · obtain ⟨k, hk⟩ := hτ z hz
      exact Subring.subset_closure (Or.inr ⟨k, hk⟩)
    · obtain ⟨k, hk⟩ := hτ w hw
      obtain ⟨N, hN⟩ := inv_pow (π w) (π z) (by rw [← map_mul, hwz, map_one])
      rw [SetLike.mem_coe, Subring.mem_comap]
      rw [hN, ← hk]
      have hx : π (τ k : H) ∈ Subring.closure (Set.range (π.comp s) ∪ Set.range x) :=
        Subring.subset_closure (Or.inr ⟨k, rfl⟩)
      exact pow_mem hx N
  have hcl : π h' ∈ Subring.closure (Set.range (π.comp s) ∪ Set.range x) := hle hh'
  obtain ⟨a, ha⟩ := closure_sub (π.comp s) x hcard hcl
  refine ⟨fun e => Ideal.Quotient.mk m (a e), τ, ?_⟩
  have hker : h - shp s m (fun e => Ideal.Quotient.mk m (a e)) (fun k => (τ k : H)) ∈ RingHom.ker (rho (H := H) X) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have e1 : π h = π h' := by
      rw [Ideal.Quotient.eq, mem_ker]
      intro q v
      rw [sub_smul, hact, sub_self]
    have e2 : ∀ e, π (s (rep m (Ideal.Quotient.mk m (a e)))) = π (s (a e)) := by
      intro e
      rw [Ideal.Quotient.eq, mem_ker]
      intro q v
      rw [← map_sub]
      refine hm _ ?_ q v
      rw [← Ideal.Quotient.eq, rep_spec]
    show π h = π (shp s m _ _)
    rw [e1, ← ha]
    simp only [shp, pv, mono, map_sum, map_mul, map_prod, map_pow, e2]
    rfl
  intro q v
  exact (mem_ker (H := H) X _).1 hker q v

end ChangeOfWeight.InversePowerLevel
end
