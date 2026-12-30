import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.GaussianModel.Foundations.Ideles.Adeles

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

def ct (v : Pl F) (𝔞 : Ideals F) : ℤ := FractionalIdeal.count F v 𝔞.val
theorem ct_mul (v : Pl F) (𝔞 𝔟 : Ideals F) : ct v (𝔞 * 𝔟) = ct v 𝔞 + ct v 𝔟 := FractionalIdeal.count_mul F v 𝔞.ne_zero 𝔟.ne_zero
theorem ct_one (v : Pl F) : ct v 1 = 0 := FractionalIdeal.count_one F v
theorem ct_inv (v : Pl F) (𝔞 : Ideals F) : ct v 𝔞⁻¹ = -ct v 𝔞 := by
  have := ct_mul v 𝔞⁻¹ 𝔞
  rw [inv_mul_cancel, ct_one] at this
  omega
theorem idealCount_div (v : Pl F) (𝔞 𝔟 : Ideals F) : ct v (𝔞 / 𝔟) = ct v 𝔞 - ct v 𝔟 := by rw [div_eq_mul_inv, ct_mul, ct_inv, sub_eq_add_neg]
theorem ct_ext {𝔞 𝔟 : Ideals F} (h : ∀ v, ct v 𝔞 = ct v 𝔟) : 𝔞 = 𝔟 := Units.ext (by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F 𝔞.ne_zero, ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F 𝔟.ne_zero]
  exact finprod_congr fun v => congrArg _ (h v))
macro "ideal_eq" : tactic => `(tactic| (refine ct_ext fun v => ?_; simp only [ct_mul, idealCount_div, ct_inv, ct_one, map_mul, map_inv, map_div, map_one] <;> omega))

def Integral (𝔠 : Ideals F) : Prop := ∀ v, 0 ≤ ct v 𝔠
theorem Integral.one : Integral (1 : Ideals F) := fun v => (ct_one v).ge
theorem Integral.mul {𝔞 𝔟 : Ideals F} (a : Integral 𝔞) (b : Integral 𝔟) : Integral (𝔞 * 𝔟) := fun v => by rw [ct_mul]; exact add_nonneg (a v) (b v)
theorem Integral.le {𝔠 : Ideals F} (h : Integral 𝔠) : 𝔠.val ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F 𝔠.ne_zero, FractionalIdeal.le_one_iff_exists_coeIdeal]
  refine finprod_induction (fun J : FractionalIdeal (𝓞 F)⁰ F => ∃ I : Ideal (𝓞 F), (I : FractionalIdeal (𝓞 F)⁰ F) = J) ⟨⊤, rfl⟩ ?_ fun v => ?_
  · rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    exact ⟨I * J, FractionalIdeal.coeIdeal_mul I J⟩
  · obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (h v)
    refine ⟨v.asIdeal ^ m, ?_⟩
    rw [show FractionalIdeal.count F v 𝔠.val = m from e, zpow_natCast, FractionalIdeal.coeIdeal_pow]
theorem integral_of {𝔠 : Ideals F} {I : Ideal (𝓞 F)} (h : 𝔠.val = I) : Integral 𝔠 := fun v => by
  rw [ct, h]; exact FractionalIdeal.count_coe_nonneg F v I
theorem idealCount_eq_multiplicity {𝔠 : Ideals F} {I : Ideal (𝓞 F)} (h : 𝔠.val = I) (v : Pl F) : ct v 𝔠 = multiplicity v.asIdeal I := by
  have hI : I ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.1 (h ▸ 𝔠.ne_zero)
  rw [ct, h, FractionalIdeal.count_coe F v hI, Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot,
    HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hI]
theorem le_iff {𝔞 𝔟 : Ideals F} : 𝔞.val ≤ 𝔟.val ↔ ∀ v, ct v 𝔟 ≤ ct v 𝔞 := by
  refine ⟨fun h v => FractionalIdeal.count_mono F v 𝔞.ne_zero h, fun h => ?_⟩
  have i : Integral (𝔞 / 𝔟) := fun v => by rw [idealCount_div]; exact sub_nonneg.2 (h v)
  have := mul_le_mul_right i.le 𝔟.val
  rwa [mul_one, ← Units.val_mul, mul_div_cancel] at this

def num (𝔠 : Ideals F) : Ideal (𝓞 F) := Function.invFun (fun I : Ideal (𝓞 F) => (I : FractionalIdeal (𝓞 F)⁰ F)) 𝔠.val
theorem Integral.val {𝔠 : Ideals F} (h : Integral 𝔠) : 𝔠.val = num 𝔠 :=
  (Function.invFun_eq (f := fun I : Ideal (𝓞 F) => (I : FractionalIdeal (𝓞 F)⁰ F)) (FractionalIdeal.le_one_iff_exists_coeIdeal.1 h.le)).symm
theorem num_eq {𝔠 : Ideals F} {I : Ideal (𝓞 F)} (h : 𝔠.val = I) : num 𝔠 = I :=
  (FractionalIdeal.coeIdeal_inj (K := F)).1 ((integral_of h).val.symm.trans h)
theorem num_mul {𝔞 𝔟 : Ideals F} (a : Integral 𝔞) (b : Integral 𝔟) : num (𝔞 * 𝔟) = num 𝔞 * num 𝔟 :=
  num_eq (by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul, ← a.val, ← b.val])
theorem num_one : num (1 : Ideals F) = 1 := num_eq (by rw [Ideal.one_eq_top]; rfl)
theorem exists_ideal {I : Ideal (𝓞 F)} (h : I ≠ ⊥) : ∃ 𝔠 : Ideals F, 𝔠.val = I := ⟨Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.2 h), rfl⟩

def at' (v : Pl F) : FiniteAdeleRingOf F →+* v.adicCompletion F where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def vl (v : Pl F) : Valuation (FiniteAdeleRingOf F) (WithZero (Multiplicative ℤ)) := Valued.v.comap (at' v)
theorem finiteAdeleValuation_def (v : Pl F) (x : FiniteAdeleRingOf F) : vl v x = Valued.v (x v) := rfl
def MemIdealClosure (𝔞 : Ideals F) (x : FiniteAdeleRingOf F) : Prop := ∀ v, vl v x ≤ WithZero.exp (-ct v 𝔞)

section
variable {𝔞 𝔟 𝔠 : Ideals F} {x y : FiniteAdeleRingOf F}
theorem MemIdealClosure.zero : MemIdealClosure 𝔞 0 := fun v => by rw [map_zero]; exact zero_le
theorem MemIdealClosure.add (a : MemIdealClosure 𝔞 x) (b : MemIdealClosure 𝔞 y) : MemIdealClosure 𝔞 (x + y) := fun v => Valuation.map_add_le _ (a v) (b v)
theorem MemIdealClosure.neg (a : MemIdealClosure 𝔞 x) : MemIdealClosure 𝔞 (-x) := fun v => by rw [Valuation.map_neg]; exact a v
theorem MemIdealClosure.sub (a : MemIdealClosure 𝔞 x) (b : MemIdealClosure 𝔞 y) : MemIdealClosure 𝔞 (x - y) := fun v => Valuation.map_sub_le _ (a v) (b v)
theorem MemIdealClosure.mul (a : MemIdealClosure 𝔞 x) (b : MemIdealClosure 𝔟 y) : MemIdealClosure (𝔞 * 𝔟) (x * y) := fun v => by
  rw [map_mul, ct_mul, neg_add, WithZero.exp_add]; exact mul_le_mul' (a v) (b v)
theorem MemIdealClosure.cast (a : MemIdealClosure 𝔞 x) (e : 𝔞 = 𝔟 := by ideal_eq) : MemIdealClosure 𝔟 x := e ▸ a
theorem MemIdealClosure.of_eq (a : MemIdealClosure 𝔞 x) (e : x = y) : MemIdealClosure 𝔞 y := e ▸ a
theorem MemIdealClosure.drop (c : Integral 𝔠) (a : MemIdealClosure (𝔠 * 𝔞) x) : MemIdealClosure 𝔞 x := fun v => (a v).trans (by
  have := c v
  rw [ct_mul, WithZero.exp_le_exp]; omega)
theorem in_one : MemIdealClosure 1 x ↔ ∀ v, vl v x ≤ 1 := by simp only [MemIdealClosure, ct_one, neg_zero, WithZero.exp_zero]
theorem MemIdealClosure.one : MemIdealClosure 1 (1 : FiniteAdeleRingOf F) := in_one.2 fun _ => (map_one _).le
theorem MemIdealClosure.int (c : Integral 𝔠) (a : MemIdealClosure 𝔠 x) : MemIdealClosure 1 x := MemIdealClosure.drop c a.cast
theorem MemIdealClosure.inter (a : MemIdealClosure 𝔞 x) (b : MemIdealClosure 𝔟 x) (p : MemIdealClosure 𝔞 y) (r : MemIdealClosure 𝔟 (y - 1)) : MemIdealClosure (𝔞 * 𝔟) x :=
  ((p.mul b).sub (a.mul r)).of_eq (by ring)
end

theorem valuation_unit_ne_zero (v : Pl F) (t : (FiniteAdeleRingOf F)ˣ) : vl v t.val ≠ 0 := (t.isUnit.map (vl v)).ne_zero
theorem exists_fractionalIdeal (t : (FiniteAdeleRingOf F)ˣ) : ∃ 𝔞 : Ideals F, ∀ v, vl v t.val = WithZero.exp (-ct v 𝔞) := by
  have h : ∀ᶠ v : Pl F in cofinite, -WithZero.log (vl v t.val) = 0 :=
    (FiniteAdeleRing.isUnit_iff.1 t.isUnit).2.mono fun v e => by rw [finiteAdeleValuation_def, e, WithZero.log_one, neg_zero]
  refine ⟨Units.mk0 (∏ᶠ v : Pl F, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (-WithZero.log (vl v t.val)))
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)), fun v => ?_⟩
  rw [ct, Units.val_mk0, FractionalIdeal.count_finprod F v _ h, neg_neg, WithZero.exp_log (valuation_unit_ne_zero v t)]
def idealOfIdele : (FiniteAdeleRingOf F)ˣ →* Ideals F := MonoidHom.mk' (fun t => (exists_fractionalIdeal t).choose) fun s t => ct_ext fun v => by
  have := (exists_fractionalIdeal (s * t)).choose_spec v
  rw [show vl v (s * t).val = vl v s.val * vl v t.val from map_mul _ _ _, (exists_fractionalIdeal s).choose_spec v, (exists_fractionalIdeal t).choose_spec v,
    ← WithZero.exp_add, WithZero.exp_inj] at this
  rw [ct_mul]; omega
theorem vl_fractionalIdeal (v : Pl F) (t : (FiniteAdeleRingOf F)ˣ) : vl v t.val = WithZero.exp (-ct v (idealOfIdele t)) := (exists_fractionalIdeal t).choose_spec v
theorem fractionalIdeal_iff {t : (FiniteAdeleRingOf F)ˣ} {𝔞 : Ideals F} : idealOfIdele t = 𝔞 ↔ ∀ v, vl v t.val = WithZero.exp (-ct v 𝔞) :=
  ⟨fun e v => e ▸ vl_fractionalIdeal v t, fun h => ct_ext fun v => neg_inj.1 (WithZero.exp_inj.1 ((vl_fractionalIdeal v t).symm.trans (h v)))⟩
theorem MemIdealClosure.self (t : (FiniteAdeleRingOf F)ˣ) : MemIdealClosure (idealOfIdele t) t.val := fun v => (vl_fractionalIdeal v t).le
theorem in_unit {t : (FiniteAdeleRingOf F)ˣ} {𝔞 : Ideals F} : MemIdealClosure 𝔞 t.val ↔ ∀ v, ct v 𝔞 ≤ ct v (idealOfIdele t) := by
  simp only [MemIdealClosure, vl_fractionalIdeal, WithZero.exp_le_exp, neg_le_neg_iff]
theorem MemIdealClosure.integral {t : (FiniteAdeleRingOf F)ˣ} {𝔞 : Ideals F} (h : MemIdealClosure 𝔞 t.val) : Integral (idealOfIdele t / 𝔞) := fun v => by
  rw [idealCount_div]; exact sub_nonneg.2 (in_unit.1 h v)
theorem fractionalIdeal_surj (𝔞 : Ideals F) : ∃ t, idealOfIdele t = 𝔞 := by
  choose x hx using fun v : Pl F => HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-ct v 𝔞))
  have h : ∀ᶠ v : Pl F in cofinite, Valued.v (x v) = 1 :=
    (FractionalIdeal.finite_factors 𝔞.val).mono fun v e => by rw [hx, ct, e, neg_zero, WithZero.exp_zero]
  let a : FiniteAdeleRingOf F := ⟨x, h.mono fun v e => e.le⟩
  have u : IsUnit a := FiniteAdeleRing.isUnit_iff.2 ⟨fun v e => WithZero.exp_ne_zero ((hx v).symm.trans (by rw [show x v = 0 from e, map_zero])), h⟩
  exact ⟨u.unit, fractionalIdeal_iff.2 hx⟩

abbrev ι : F →+* FiniteAdeleRingOf F := algebraMap F (FiniteAdeleRingOf F)
abbrev ιu : Fˣ →* (FiniteAdeleRingOf F)ˣ := Units.map (ι (F := F)).toMonoidHom
theorem fractionalIdeal_int (a : 𝓞 F) (u : Fˣ) (e : u.val = a) : idealOfIdele (ιu u) = toPrincipalIdeal (𝓞 F) F u := fractionalIdeal_iff.2 fun v => by
  have h : a ≠ 0 := fun h => u.ne_zero (by rw [e, h]; rfl)
  have c : (toPrincipalIdeal (𝓞 F) F u).val = (Ideal.span {a} : Ideal (𝓞 F)) := by
    rw [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton, e]
  rw [idealCount_eq_multiplicity c, ← v.intValuation_eq_exp_neg_multiplicity h, ← v.valuation_of_algebraMap (K := F), ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  show Valued.v ((u.val : F) : v.adicCompletion F) = _
  rw [e]
theorem fractionalIdeal_principal (u : Fˣ) : idealOfIdele (ιu u) = toPrincipalIdeal (𝓞 F) F u := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) u.val
  have b0 : (b : F) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have h := fractionalIdeal_int a (u * Units.mk0 _ b0) (by rw [Units.val_mul, ← e, Units.val_mk0]; exact div_mul_cancel₀ _ b0)
  rwa [map_mul, map_mul, map_mul, fractionalIdeal_int b (Units.mk0 _ b0) rfl, mul_left_inj] at h
theorem mem_iff {𝔞 : Ideals F} {x : F} : x ∈ 𝔞.val ↔ MemIdealClosure 𝔞 (ι x) := by
  by_cases h : x = 0
  · subst h
    rw [map_zero]
    exact iff_of_true (FractionalIdeal.zero_mem _) MemIdealClosure.zero
  · rw [← FractionalIdeal.spanSingleton_le_iff_mem, show ι x = (ιu (Units.mk0 x h)).val from rfl, in_unit, fractionalIdeal_principal, ← le_iff, coe_toPrincipalIdeal, Units.val_mk0]

theorem approx (𝔞 : Ideals F) (x : FiniteAdeleRingOf F) : ∃ m : Fˣ, MemIdealClosure 𝔞 (ι m.val - x) := by
  obtain ⟨a, a0, ha⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger 𝔞.ne_zero
  have a1 : algebraMap (𝓞 F) F a ≠ 0 := by simpa using a0
  obtain ⟨m, hm⟩ := GaussianFoundations.Ideles.exists_add_integral (K := F) (0, ι (algebraMap (𝓞 F) F a)⁻¹ * -x)
  have h : MemIdealClosure 1 (ι (algebraMap (𝓞 F) F a)⁻¹ * -x + ι m) := in_one.2 fun v => GaussianFoundations.Ideles.mem_integers.2 (hm v)
  have k : MemIdealClosure 𝔞 (ι (algebraMap (𝓞 F) F a * m) - x) := ((mem_iff.1 ha).mul h).cast.of_eq (by
    rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ a1, map_one, map_mul]; ring)
  by_cases z : m = 0
  · refine ⟨Units.mk0 _ a1, ((mem_iff.1 ha).add k).of_eq ?_⟩
    rw [z, mul_zero, map_zero, Units.val_mk0]; ring
  · exact ⟨Units.mk0 _ (mul_ne_zero a1 z), k⟩

theorem gcd {a b c d : FiniteAdeleRingOf F} (h : IsUnit (a * d - b * c)) : ∃ (𝔢 : Ideals F) (u w : FiniteAdeleRingOf F),
    MemIdealClosure 𝔢 c ∧ MemIdealClosure 𝔢 d ∧ MemIdealClosure 𝔢⁻¹ u ∧ MemIdealClosure 𝔢⁻¹ w ∧ u * c + w * d = 1 ∧ (MemIdealClosure 1 c → MemIdealClosure 1 d → Integral 𝔢) := by
  have hε (v : Pl F) : Valued.v (if vl v d ≤ vl v c then 1 else 0 : v.adicCompletion F) ≤ 1 := by split_ifs <;> simp
  let ε : FiniteAdeleRingOf F := ⟨fun v => if vl v d ≤ vl v c then 1 else 0, .of_forall hε⟩
  have i : MemIdealClosure 1 ε := in_one.2 hε
  have e (v : Pl F) : vl v (ε * c + (1 - ε) * d) = max (vl v c) (vl v d) := by
    show Valued.v (at' v _) = _
    rw [map_add, map_mul, map_mul, map_sub, map_one, show at' v ε = if vl v d ≤ vl v c then 1 else 0 from rfl]
    split_ifs with l
    · rw [max_eq_left l, sub_self, zero_mul, add_zero, one_mul]; rfl
    · rw [max_eq_right (not_le.1 l).le, sub_zero, zero_mul, zero_add, one_mul]; rfl
  have u : IsUnit (ε * c + (1 - ε) * d) := by
    refine FiniteAdeleRing.isUnit_iff.2 ⟨fun v z => (h.map (vl v)).ne_zero ?_, ?_⟩
    · have := e v
      rw [finiteAdeleValuation_def, z, map_zero] at this
      have c0 : vl v c = 0 := le_zero_iff.1 ((le_max_left _ _).trans this.ge)
      have d0 : vl v d = 0 := le_zero_iff.1 ((le_max_right _ _).trans this.ge)
      exact le_zero_iff.1 (Valuation.map_sub_le _ (by rw [map_mul, d0, mul_zero]) (by rw [map_mul, c0, mul_zero]))
    · filter_upwards [a.2, b.2, c.2, d.2, (FiniteAdeleRing.isUnit_iff.1 h).2] with v ha hb hc hd hu
      rw [← finiteAdeleValuation_def, e]
      refine le_antisymm (max_le hc hd) (le_of_eq_of_le hu.symm (Valuation.map_sub_le (vl v) ?_ ?_)) <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' ha).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left' hb).trans (le_max_left _ _)
  obtain ⟨t, ht⟩ := u
  refine ⟨idealOfIdele t, t⁻¹.val * ε, t⁻¹.val * (1 - ε), fun v => ?_, fun v => ?_, ((MemIdealClosure.self t⁻¹).mul i).cast, ((MemIdealClosure.self t⁻¹).mul (MemIdealClosure.one.sub i)).cast, ?_, fun p r => ?_⟩
  · rw [← vl_fractionalIdeal, ht, e]; exact le_max_left _ _
  · rw [← vl_fractionalIdeal, ht, e]; exact le_max_right _ _
  · rw [mul_assoc, mul_assoc, ← mul_add, ← ht, Units.inv_mul]
  · have : MemIdealClosure 1 t.val := ((i.mul p).add ((MemIdealClosure.one.sub i).mul r)).cast.of_eq ht.symm
    simpa only [div_one] using this.integral

theorem isOpen_in (𝔞 : Ideals F) : IsOpen {x | MemIdealClosure 𝔞 x} := by
  obtain ⟨t, rfl⟩ := fractionalIdeal_surj 𝔞
  have ho : IsOpen {y : FiniteAdeleRingOf F | ∀ v : Pl F, y v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_mem (R := fun v : Pl F => v.adicCompletion F) (A := fun v => v.adicCompletionIntegers F)
      fun v => Valued.isOpen_valuationSubring _
  convert ho.preimage (continuous_const_mul t⁻¹.val) using 1
  ext x
  refine Iff.trans ⟨fun h => ((MemIdealClosure.self t⁻¹).mul h).cast, fun h => ((MemIdealClosure.self t).mul h).cast.of_eq (Units.mul_inv_cancel_left t x)⟩ (in_one (x := t⁻¹.val * x))

end MainClauses.ArithmeticGeometry.Congruence.Fam
