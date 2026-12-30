import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.BlockInvariantLaurent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.EigenvalueMultisets
section

namespace Classicality
theorem integralPointOverWeightSpace_holds : UnitTorsionStatements.IntegralPointOverWeightSpace := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ
  exact (ApZ_holds l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ).1
end Classicality
end
section

namespace Classicality
theorem torsPOf_holds (h1 : UnitTorsionStatements.ConeLimitFiniteOfInputs) (h3 : UnitTorsionStatements.KillingUnitOfInputs) (h4 : UnitTorsionStatements.GeneratorsSmallOfInputs) : T.TorsPOf :=
  TorsionAtPointAssembly.torsOf_of h1 integralPointOverWeightSpace_holds h3 h4
end Classicality

end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidualPigeonholeDefs
open T UnitTorsionStatements SatakeSubmultiset
def ResiduallyEqual {l : ℕ} [Fact l.Prime] (x y : Ql l) : Prop := ‖x - y‖ < 1
def Twist : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∀ (w : ℕ → Pl L) (φ : ℕ → G) (i : ∀ n, F.𝒬₂.I n),
  (∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n) ∧ F.ix₂ n (i n) = (w n, Rank.r, true)) →
  ∃ ζ : Ql l, ζ ^ 𝒢.l₂ = 1 ∧ ζ ≠ 1 ∧ ∀ e : ℕ, ∃ c a b : Multiset (Ql l), c.card = Rank.r ∧
    ‖c.prod - (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (Rank.r * (Rank.r - 1) / 2) * valueAtOperators z' i‖ < 1 ∧ c ≤ a + b ∧
    Multiset.Rel ResiduallyEqual a (eig (𝒢.ρ fun n => (φ n)⁻¹).val) ∧
    Multiset.Rel ResiduallyEqual b ((eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val).map
      fun x => ((𝒢.χU (fun n => (φ n)⁻¹) : Ql l) * x)⁻¹ * ζ ^ e)
def TwistOf : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → PointsOverIntegral → PrincipalDivisorValue → SatSub → Twist
def FrobeniusEigenvaluesNormOne : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (w : ℕ → Pl L) (φ : ℕ → G),
  (∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n)) → ‖(𝒢.χU (fun n => (φ n)⁻¹) : Ql l)‖ = 1 ∧
    (∀ x ∈ eig (𝒢.ρ fun n => (φ n)⁻¹).val, ‖x‖ = 1) ∧ ∀ x ∈ eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val, ‖x‖ = 1
def ResidualPigeonhole : Prop := ∀ (l : ℕ) [Fact l.Prime] (m l₂ : ℕ) (a b : Multiset (Ql l)) (ζ X : Ql l), l₂.Prime →
  (2 * m).choose m ≤ l₂ → m < l₂ → l₂ ≠ l → ζ ^ l₂ = 1 → ζ ≠ 1 → a.card = m → b.card = m →
  (∀ x ∈ a, ‖x‖ = 1) → (∀ x ∈ b, ‖x‖ = 1) →
  (∀ e : ℕ, ∃ c a' b' : Multiset (Ql l), c.card = m ∧ ‖c.prod - X‖ < 1 ∧ c ≤ a' + b' ∧ Multiset.Rel ResiduallyEqual a' a ∧
    Multiset.Rel ResiduallyEqual b' (b.map (· * ζ ^ e))) → ‖X - a.prod‖ < 1
def ResidualPigeonholeOfPigeonhole : Prop := PigeonholeProduct → ResidualPigeonhole
end ResidualPigeonholeDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PigeonholeSequenceAssembly
open T UnitTorsionStatements SatakeSubmultiset ResidualPigeonholeDefs

theorem lt_of_choose {m l₂ : ℕ} (hp : l₂.Prime) (hc : (2 * m).choose m ≤ l₂) : m < l₂ := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; exact hp.pos
  · have h1 : (2 * m).choose 1 ≤ (2 * m).choose m := by
      have := Nat.choose_le_middle 1 (2 * m)
      rwa [Nat.mul_div_cancel_left m (by norm_num)] at this
    rw [Nat.choose_one_right] at h1
    omega

theorem centralValueResiduallyDet_of (hT : Twist) (hU : FrobeniusEigenvaluesNormOne) (hR : ResidualPigeonhole) : CentralValueResiduallyDet := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO w φ i hw
  obtain ⟨ζ, hζ, hζ1, hc⟩ := hT l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO w φ i hw
  obtain ⟨hχ, hA, hB'⟩ := hU l E L q U F Z hF hZ hB 𝒢 h𝒢 w φ fun n => ⟨(hw n).1, (hw n).2.1⟩
  rw [← EigenvalueMultisetRestriction.eig_prod]
  refine hR l Rank.r 𝒢.l₂ _ ((eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val).map
      fun x => ((𝒢.χU (fun n => (φ n)⁻¹) : Ql l) * x)⁻¹) ζ _ h𝒢.th.1 h𝒢.th.2.1
    (lt_of_choose h𝒢.th.1 h𝒢.th.2.1) h𝒢.th.2.2.1 hζ hζ1 (EigenvalueMultisetRestriction.eig_card _)
    (by rw [Multiset.card_map, EigenvalueMultisetRestriction.eig_card]) hA ?_ fun e => ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_inv, norm_mul, hχ, hB' y hy, one_mul, inv_one]
  · obtain ⟨c, a, b, h1, h2, h3, h4, h5⟩ := hc e
    refine ⟨c, a, b, h1, h2, h3, h4, ?_⟩
    rwa [Multiset.map_map]

end PigeonholeSequenceAssembly
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol kl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidueOfIntegralElements
variable {l : ℕ} [Fact l.Prime]

theorem mem_integers_iff_norm_le_one₆ {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem isUnit_iff (a : Ol l) : IsUnit a ↔ ‖(a : Ql l)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : Ol l) : Ql l)‖ * ‖(((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ = 1 := by
      rw [← norm_mul, ← norm_one (α := Ql l)]
      exact congrArg norm (congrArg Subtype.val u.mul_inv)
    have h2 := mem_integers_iff_norm_le_one₆.mp (u : Ol l).2
    have h3 := mem_integers_iff_norm_le_one₆.mp ((u⁻¹ : (Ol l)ˣ) : Ol l).2
    nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]
  · intro h
    have h0 : (a : Ql l) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hm : a * ⟨(a : Ql l)⁻¹, mem_integers_iff_norm_le_one₆.mpr (by rw [norm_inv, h, inv_one])⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    exact ⟨⟨a, _, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

def res (x : Ql l) : kl l := if h : ‖x‖ ≤ 1 then IsLocalRing.residue (Ol l) ⟨x, mem_integers_iff_norm_le_one₆.mpr h⟩ else 0

theorem res_of {x : Ql l} (h : ‖x‖ ≤ 1) : res x = IsLocalRing.residue (Ol l) ⟨x, mem_integers_iff_norm_le_one₆.mpr h⟩ := dif_pos h

theorem res_eq_iff {x y : Ql l} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : res x = res y ↔ ‖x - y‖ < 1 := by
  have hd : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean l x (-y)).trans (by rw [norm_neg]; exact max_le hx hy)
  rw [res_of hx, res_of hy, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff]
  show ¬ ‖x - y‖ = 1 ↔ _
  constructor
  · intro h; exact lt_of_le_of_ne hd h
  · intro h h'; rw [h'] at h; exact lt_irrefl _ h

theorem res_mul {x y : Ql l} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : res (x * y) = res x * res y := by
  have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  rw [res_of hx, res_of hy, res_of hxy, ← map_mul]
  rfl

theorem res_one : res (1 : Ql l) = 1 := by
  rw [res_of (by rw [norm_one]), ← map_one (IsLocalRing.residue (Ol l))]
  rfl

theorem norm_prod_le (s : Multiset (Ql l)) (h : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (h a (Multiset.mem_cons_self a s)) (norm_nonneg _)
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem res_prod (s : Multiset (Ql l)) (h : ∀ x ∈ s, ‖x‖ ≤ 1) : res s.prod = (s.map res).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [res_one]
  | cons a s ih =>
    have h' : ∀ x ∈ s, ‖x‖ ≤ 1 := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      res_mul (h a (Multiset.mem_cons_self a s)) (norm_prod_le s h'), ih h']

theorem res_ne_zero {x : Ql l} (h : ‖x‖ = 1) : res x ≠ 0 := by
  intro h0
  have : res x = res (0 : Ql l) := by rw [h0, res_of (by rw [norm_zero]; exact zero_le_one)]; exact (map_zero _).symm
  rw [res_eq_iff h.le (by rw [norm_zero]; exact zero_le_one), sub_zero, h] at this
  exact lt_irrefl _ this

end ResidueOfIntegralElements
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol kl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidueRootOfUnity
open ResidueOfIntegralElements
variable {l : ℕ} [Fact l.Prime]

theorem res_pow {x : Ql l} (h : ‖x‖ ≤ 1) (k : ℕ) : res (x ^ k) = res x ^ k := by
  have hk : ‖x ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  rw [res_of h, res_of hk, ← map_pow]
  rfl

theorem norm_le_of_cl {x y : Ql l} (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : ‖x‖ ≤ 1 := by
  have : x = (x - y) + y := by ring
  rw [this]
  exact (PadicAlgCl.isNonarchimedean l _ _).trans (max_le h.le hy)

theorem norm_natCast_prime {l₂ : ℕ} (hp : l₂.Prime) (hne : l₂ ≠ l) : ‖(l₂ : Ql l)‖ = 1 := by
  have hl : l.Prime := Fact.out
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes hl hp).mpr (Ne.symm hne)

theorem zeta_prim {l₂ : ℕ} {ζ : Ql l} (hp : l₂.Prime) (hne : l₂ ≠ l) (hζ : ζ ^ l₂ = 1) (hζ1 : ζ ≠ 1) :
    IsPrimitiveRoot (res ζ) l₂ := by
  have hn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp h
  set z : Ol l := ⟨ζ, mem_integers_iff_norm_le_one₆.mpr hn.le⟩ with hz
  have hz1 : z ^ l₂ = 1 := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hζ)
  have hzne : z - 1 ≠ 0 := by
    intro h
    apply hζ1
    have := congrArg Subtype.val h
    rw [AddSubgroupClass.coe_sub] at this
    exact sub_eq_zero.mp this
  have hsum : (∑ i ∈ Finset.range l₂, z ^ i) = 0 := by
    have h := geom_sum_mul z l₂
    rw [hz1, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right hzne
  have hr : res ζ = IsLocalRing.residue (Ol l) z := res_of hn.le
  have hne1 : res ζ ≠ 1 := by
    intro h1
    have h := congrArg (IsLocalRing.residue (Ol l)) hsum
    rw [map_sum, map_zero] at h
    simp only [map_pow, ← hr, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    have h2 : IsLocalRing.residue (Ol l) (l₂ : Ol l) = 0 := by rw [map_natCast]; exact h
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff] at h2
    apply h2
    rw [show ((l₂ : Ol l) : Ql l) = (l₂ : Ql l) from map_natCast (Ol l).subtype l₂]
    exact norm_natCast_prime hp hne
  rw [IsPrimitiveRoot.iff_orderOf]
  have hpow : res ζ ^ l₂ = 1 := by rw [← res_pow hn.le, hζ, res_one]
  exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    fun h => hne1 (orderOf_eq_one_iff.mp h)

end ResidueRootOfUnity
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol kl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidualPigeonholeDerivation
open ResidueOfIntegralElements ResidueRootOfUnity ResidualPigeonholeDefs T

theorem map_res_of_rel {l : ℕ} [Fact l.Prime] {s t : Multiset (Ql l)} (ht : ∀ y ∈ t, ‖y‖ ≤ 1)
    (h : Multiset.Rel ResiduallyEqual s t) : s.map res = t.map res := by
  rw [← Multiset.rel_eq, Multiset.rel_map]
  exact h.mono fun x _ y hy hxy => (res_eq_iff (norm_le_of_cl (ht y hy) hxy) (ht y hy)).mpr hxy

theorem norm_of_rel {l : ℕ} [Fact l.Prime] {s t : Multiset (Ql l)} (ht : ∀ y ∈ t, ‖y‖ ≤ 1)
    (h : Multiset.Rel ResiduallyEqual s t) : ∀ x ∈ s, ‖x‖ ≤ 1 := fun x hx => by
  obtain ⟨y, hy, hxy⟩ := Multiset.exists_mem_of_rel_of_mem h hx
  exact norm_le_of_cl (ht y hy) hxy

theorem residualPigeonhole_of : ResidualPigeonholeOfPigeonhole := by
  intro hPig l _ m l₂ a b ζ X hp hch hml hne hζ hζ1 ha hb han hbn hc
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp h
  have hbe : ∀ e : ℕ, ∀ y ∈ b.map (· * ζ ^ e), ‖y‖ ≤ 1 := fun e y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [norm_mul, norm_pow, hζn, one_pow, mul_one, hbn x hx]
  have hae : ∀ y ∈ a, ‖y‖ ≤ 1 := fun y hy => (han y hy).le
  have step : ∀ e : ℕ, ‖X‖ ≤ 1 ∧ ∃ c : Multiset (kl l), c.card = m ∧
      c ≤ a.map res + (b.map res).map (· * res ζ ^ e) ∧ c.prod = res X := by
    intro e
    obtain ⟨c, a', b', hcard, hcX, hle, ha', hb'⟩ := hc e
    have hcint : ∀ x ∈ c, ‖x‖ ≤ 1 := fun x hx => by
      rcases Multiset.mem_add.mp (Multiset.mem_of_le hle hx) with h | h
      · exact norm_of_rel hae ha' x h
      · exact norm_of_rel (hbe e) hb' x h
    have hcp := norm_prod_le c hcint
    have hX : ‖X‖ ≤ 1 := by
      have : X = c.prod + -(c.prod - X) := by ring
      rw [this]
      exact (PadicAlgCl.isNonarchimedean l _ _).trans (max_le hcp (by rw [norm_neg]; exact hcX.le))
    refine ⟨hX, c.map res, by rw [Multiset.card_map, hcard], ?_, ?_⟩
    · refine (Multiset.map_le_map hle).trans_eq ?_
      rw [Multiset.map_add, map_res_of_rel hae ha', map_res_of_rel (hbe e) hb', Multiset.map_map,
        Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun x hx => ?_
      simp only [Function.comp_apply]
      rw [res_mul (hbn x hx).le (by rw [norm_pow, hζn, one_pow]), res_pow hζn.le]
    · rw [← res_prod c hcint]
      exact (res_eq_iff hcp hX).mpr hcX
  have hX := (step 0).1
  have key := hPig (kl l) m l₂ (a.map res) (b.map res) (res ζ) (res X) hp hch hml (zeta_prim hp hne hζ hζ1)
    (by rw [Multiset.card_map, ha]) (by rw [Multiset.card_map, hb])
    (fun h => by
      obtain ⟨x, hx, h0⟩ := Multiset.mem_map.mp h
      exact res_ne_zero (hbn x hx) h0)
    (fun h => by
      obtain ⟨x, hx, h0⟩ := Multiset.mem_map.mp h
      exact res_ne_zero (han x hx) h0)
    fun e => (step e).2
  rw [← res_prod a hae] at key
  exact (res_eq_iff hX (norm_prod_le a hae)).mp key

end ResidualPigeonholeDerivation
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions Filter Topology
open AutomorphyLiftingStatement hiding Pl
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IntegralUnitEigenvalueNormOne

theorem mem_padicIntegers_iff_norm_le_one {l : ℕ} [Fact l.Prime] (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem unit_norm {l : ℕ} [Fact l.Prime] (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  have h : ((u : Ol l) : Ql l) * ((u⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  have h1 := (mem_padicIntegers_iff_norm_le_one _).1 (u : Ol l).2
  have h2 := (mem_padicIntegers_iff_norm_le_one _).1 (u⁻¹ : (Ol l)ˣ).1.2
  have h3 : ‖((u : Ol l) : Ql l)‖ * ‖(((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]

theorem lim_norm {l : ℕ} [Fact l.Prime] (U : Ultrafilter ℕ) (f : ℕ → (Ol l)ˣ) (y : Ql l)
    (h : Tendsto (fun n => ((f n : Ol l) : Ql l)) (U : Filter ℕ) (𝓝 y)) : ‖y‖ = 1 := by
  have h1 := (continuous_norm.tendsto y).comp h
  have h2 : ((fun x : Ql l => ‖x‖) ∘ fun n => ((f n : Ol l) : Ql l)) = fun _ => (1 : ℝ) := by
    funext n; exact unit_norm (f n)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

def integralMatrixOfMem {l : ℕ} [Fact l.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, A i j ∈ Ol l) :
    Matrix (Fin m) (Fin m) (Ol l) := fun i j => ⟨A i j, h i j⟩

theorem map_integralMatrixOfMem {l : ℕ} [Fact l.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, A i j ∈ Ol l) :
    (integralMatrixOfMem A h).map (algebraMap (Ol l) (Ql l)) = A := by
  ext i j; rfl

theorem det_le {l : ℕ} [Fact l.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, A i j ∈ Ol l) :
    ‖A.det‖ ≤ 1 := by
  have e := RingHom.map_det (algebraMap (Ol l) (Ql l)) (integralMatrixOfMem A h)
  rw [RingHom.mapMatrix_apply, map_integralMatrixOfMem] at e
  rw [← e]
  exact (mem_padicIntegers_iff_norm_le_one _).1 (integralMatrixOfMem A h).det.2

theorem eig_le {l : ℕ} [Fact l.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, A i j ∈ Ol l)
    (x : Ql l) (hx : x ∈ eig A) : ‖x‖ ≤ 1 := by
  rw [eig, ← map_integralMatrixOfMem A h, Matrix.charpoly_map] at hx
  have hr := (Polynomial.mem_roots'.1 hx).2
  have hi : IsIntegral (Ol l) x := ⟨(integralMatrixOfMem A h).charpoly, (integralMatrixOfMem A h).charpoly_monic, by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hr; exact hr⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact (mem_padicIntegers_iff_norm_le_one _).1 y.2

theorem prod_le {l : ℕ} [Fact l.Prime] (t : Multiset (Ql l)) (h : ∀ x ∈ t, ‖x‖ ≤ 1) : ‖t.prod‖ ≤ 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (h a (Multiset.mem_cons_self a t)) (norm_nonneg _)
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

theorem all_one {l : ℕ} [Fact l.Prime] (s : Multiset (Ql l)) (h : ∀ x ∈ s, ‖x‖ ≤ 1) (hp : ‖s.prod‖ = 1) :
    ∀ x ∈ s, ‖x‖ = 1 := by
  intro x hx
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.prod_cons, norm_mul] at hp
  have ht := prod_le t fun y hy => h y (Multiset.mem_cons_of_mem hy)
  have hx1 := h x hx
  nlinarith [norm_nonneg x, norm_nonneg t.prod]

theorem eig_one {l : ℕ} [Fact l.Prime] {m : ℕ} (A : GL (Fin m) (Ql l)) (h : ∀ i j, A.val i j ∈ Ol l)
    (h' : ∀ i j, (A⁻¹ : GL (Fin m) (Ql l)).val i j ∈ Ol l) : ∀ x ∈ eig A.val, ‖x‖ = 1 := by
  refine all_one _ (eig_le _ h) ?_
  rw [EigenvalueMultisetRestriction.eig_prod]
  have e : A.val.det * (A⁻¹ : GL (Fin m) (Ql l)).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h1 := det_le _ h
  have h2 := det_le _ h'
  have h3 : ‖A.val.det‖ * ‖(A⁻¹ : GL (Fin m) (Ql l)).val.det‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg A.val.det, norm_nonneg (A⁻¹ : GL (Fin m) (Ql l)).val.det]

end IntegralUnitEigenvalueNormOne
end Classicality
end
end
