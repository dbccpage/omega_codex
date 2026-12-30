import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PowerSumLimit
section
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace CharactersSeparatePoints₂
variable {L : Type} [Field L] [IsAlgClosed L] [CharZero L]

def unitsDivisibleByInt₂ : DivisibleBy (Additive Lˣ) ℤ where
  div a n := if h : n = 0 then 0 else
    Additive.ofMul ((Units.mk0 ((IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Lˣ) : L)
      (Int.natAbs_pos.2 h)).choose) (by
        intro e
        have := (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Lˣ) : L) (Int.natAbs_pos.2 h)).choose_spec
        rw [e, zero_pow (Int.natAbs_pos.2 h).ne'] at this
        exact (Additive.toMul a).ne_zero this.symm)) ^ (Int.sign n))
  div_zero _ := dif_pos rfl
  div_cancel {n} a hn := by
    rw [dif_neg hn]
    have hs := (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Lˣ) : L) (Int.natAbs_pos.2 hn)).choose_spec
    apply Additive.toMul.injective
    rw [toMul_zsmul, toMul_ofMul, ← zpow_mul]
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_comm, Int.mul_sign_self, zpow_natCast, hs]

theorem sep {H : Type} [CommGroup H] (a : H) (ha : a ≠ 1) : ∃ φ : H →* Lˣ, φ a ≠ 1 := by
  letI := unitsDivisibleByInt₂ (L := L)
  set d := orderOf a
  have hζ : ∃ ζ : Lˣ, ζ ^ d = 1 ∧ ζ ≠ 1 := by
    by_cases hd : d = 0
    · refine ⟨Units.mk0 2 two_ne_zero, by rw [hd, pow_zero], fun e => ?_⟩
      have := congrArg Units.val e
      simp only [Units.val_mk0, Units.val_one] at this
      norm_num at this
    · have hd1 : d ≠ 1 := fun e => ha (orderOf_eq_one_iff.1 e)
      haveI : NeZero (d : L) := ⟨Nat.cast_ne_zero.2 hd⟩
      obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.prim (M := L) (n := d)
      have hu : IsUnit z := hz.isUnit hd
      refine ⟨hu.unit, Units.ext (by simpa using hz.pow_eq_one), fun e => ?_⟩
      have : z = 1 := by simpa using congrArg Units.val e
      exact hz.ne_one (by omega) this
  obtain ⟨ζ, hζd, hζ1⟩ := hζ
  let f : ZMod d →+ Additive H := ZMod.lift d ⟨zmultiplesHom _ (Additive.ofMul a), by
    simp only [zmultiplesHom_apply]; rw [natCast_zsmul, ← ofMul_pow, pow_orderOf_eq_one]; rfl⟩
  let g : ZMod d →+ Additive Lˣ := ZMod.lift d ⟨zmultiplesHom _ (Additive.ofMul ζ), by
    simp only [zmultiplesHom_apply]; rw [natCast_zsmul, ← ofMul_pow, hζd]; rfl⟩
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe] at hx
    simp only [zmultiplesHom_apply] at hx
    have : a ^ k = 1 := by
      apply Additive.ofMul.injective
      rw [ofMul_zpow]; exact hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k d).2 (orderOf_dvd_iff_zpow_eq_one.2 this)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Lˣ)).extension_property_addMonoidHom f hf g
  refine ⟨MonoidHom.mk' (fun x => Additive.toMul (h (Additive.ofMul x))) (fun x y => by simp [ofMul_mul]), fun e => hζ1 ?_⟩
  have h1 : h (f 1) = g 1 := by rw [← AddMonoidHom.comp_apply, hh]
  have hf1 : f 1 = Additive.ofMul a := by
    have := ZMod.lift_coe d ⟨zmultiplesHom _ (Additive.ofMul a), by
      simp only [zmultiplesHom_apply]; rw [natCast_zsmul, ← ofMul_pow, pow_orderOf_eq_one]; rfl⟩ 1
    simpa using this
  have hg1 : g 1 = Additive.ofMul ζ := by
    have := ZMod.lift_coe d ⟨zmultiplesHom _ (Additive.ofMul ζ), by
      simp only [zmultiplesHom_apply]; rw [natCast_zsmul, ← ofMul_pow, hζd]; rfl⟩ 1
    simpa using this
  rw [hf1, hg1] at h1
  have : Additive.toMul (h (Additive.ofMul a)) = ζ := by rw [h1]; rfl
  rw [← this]; exact e

def evC (H : Type) [CommGroup H] (a : H) : (H →* Lˣ) →* L where
  toFun φ := (φ a : L)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evC_injective (H : Type) [CommGroup H] : Function.Injective (evC (L := L) H) := by
  intro a b e
  by_contra hne
  obtain ⟨φ, hφ⟩ := sep (L := L) (a * b⁻¹) (fun h => hne (mul_inv_eq_one.1 h))
  apply hφ
  have := congrArg (fun f : (H →* Lˣ) →* L => f φ) e
  simp only [evC, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [map_mul, map_inv, Units.ext this, mul_inv_cancel]

theorem indep (H : Type) [CommGroup H] (s : Finset H) (x : H → L)
    (hx : ∀ φ : H →* Lˣ, ∑ a ∈ s, x a * (φ a : L) = 0) : ∀ a ∈ s, x a = 0 := by
  have hli := (linearIndependent_monoidHom (H →* Lˣ) L).comp _ (evC_injective (L := L) H)
  intro a ha
  refine linearIndependent_iff'.1 hli s x ?_ a ha
  funext φ
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
  exact hx φ
end CharactersSeparatePoints₂
end IntegralDuality
end
end
section
open MvPolynomial
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace AbelianDegreeTwistIdentity
variable {Γ : Type} [Group Γ]

def dg (m : Γ →₀ ℕ) : Abelianization Γ := m.prod fun γ e => Abelianization.of γ ^ e

def prt (Q : MvPolynomial Γ ℤ) (a : Abelianization Γ) : MvPolynomial Γ ℤ :=
  ∑ m ∈ Q.support.filter (fun m => dg m = a), monomial m (Q.coeff m)

theorem eval_prt_eq_sum_filter {R : Type} [CommRing R] (Q : MvPolynomial Γ ℤ) (a : Abelianization Γ) (X : Γ → R) :
    eval X ((prt Q a).map (Int.castRingHom R)) =
      ∑ m ∈ Q.support.filter (fun m => dg m = a), ((Q.coeff m : ℤ) : R) * m.prod fun n e => X n ^ e := by
  simp [prt, map_sum, map_monomial, eval_monomial]

theorem prod_w {R : Type} [CommRing R] (ψ : Γ →* Rˣ) (m : Γ →₀ ℕ) :
    (m.prod fun n e => ((ψ n : Rˣ) : R) ^ e) = ((Abelianization.lift ψ (dg m) : Rˣ) : R) := by
  rw [dg, map_finsuppProd, ← Units.coeHom_apply, map_finsuppProd]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp

theorem evalTw {R : Type} [CommRing R] (Q : MvPolynomial Γ ℤ) (ψ : Γ →* Rˣ) (X : Γ → R) :
    eval (fun g => (ψ g : R) * X g) (Q.map (Int.castRingHom R)) = ∑ a ∈ Q.support.image dg,
      ((Abelianization.lift ψ a : Rˣ) : R) * eval X ((prt Q a).map (Int.castRingHom R)) := by
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, map_monomial, eval_monomial, eval_prt_eq_sum_filter, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := dg) (t := Q.support.image dg) (fun m hm => Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m hm => ?_
  rw [← (Finset.mem_filter.1 hm).2, ← prod_w]
  have : (m.prod fun n e => ((ψ n : R) * X n) ^ e) = (m.prod fun n e => (ψ n : R) ^ e) * m.prod fun n e => X n ^ e := by
    rw [← Finsupp.prod_mul]; exact Finset.prod_congr rfl fun n _ => mul_pow _ _ _
  rw [this]; simp only [eq_intCast]; ring

theorem eval_alg {L L' : Type} [Field L] [Field L'] [Algebra L L'] (P : MvPolynomial Γ ℤ) (f : Γ → L) :
    algebraMap L L' (eval f (P.map (Int.castRingHom L))) = eval (fun g => algebraMap L L' (f g)) (P.map (Int.castRingHom L')) := by
  rw [eval_map, eval_map, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

def twR {L L' : Type} [Field L] [Field L'] [Algebra L L'] {N : ℕ} (ψ : Γ →* L'ˣ) (ρ : Γ →* Matrix (Fin N) (Fin N) L) :
    Γ →* Matrix (Fin N) (Fin N) L' where
  toFun g := ((ψ g : L'ˣ) : L') • (ρ g).map (algebraMap L L')
  map_one' := by simp [Matrix.map_one]
  map_mul' g h := by
    rw [map_mul, map_mul, Matrix.map_mul, Units.val_mul, smul_mul_smul_comm]

theorem trace_twR {L L' : Type} [Field L] [Field L'] [Algebra L L'] {N : ℕ} (ψ : Γ →* L'ˣ) (ρ : Γ →* Matrix (Fin N) (Fin N) L)
    (g : Γ) : (twR ψ ρ g).trace = (ψ g : L') * algebraMap L L' (ρ g).trace := by
  simp [twR, Matrix.trace, map_sum, Finset.mul_sum]

theorem prt_trace_identity (N : ℕ) (Q : MvPolynomial Γ ℤ) (hQ : ∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L),
    eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom L)) = 0) (a : Abelianization Γ) (ha : a ∈ Q.support.image dg) :
    ∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L),
      eval (fun g => (ρ g).trace) ((prt Q a).map (Int.castRingHom L)) = 0 := by
  intro L _ _ ρ
  let L' := AlgebraicClosure L
  haveI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  have key := CharactersSeparatePoints₂.indep (L := L') (Abelianization Γ) (Q.support.image dg)
    (fun b => algebraMap L L' (eval (fun g => (ρ g).trace) ((prt Q b).map (Int.castRingHom L)))) (fun φ => by
      have h := hQ L' (twR (φ.comp Abelianization.of) ρ)
      simp only [trace_twR] at h
      rw [evalTw] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [eval_alg, ← Abelianization.lift_unique (φ.comp Abelianization.of) φ (fun _ => rfl)]
      ring) a ha
  exact (algebraMap L L').injective (by rw [key, map_zero])

theorem idZ_character_mul {K : Type} [Field K] (N : ℕ) (T : Γ → K) (c : Γ →* Kˣ) (hT : WeightedShifting.BlockTraceLimitStatements.IdZ N T) :
    WeightedShifting.BlockTraceLimitStatements.IdZ N (fun g => (c g : K) * T g) := by
  intro Q hQ
  rw [evalTw]
  exact Finset.sum_eq_zero fun a ha => by rw [hT (prt Q a) (prt_trace_identity N Q hQ a ha), mul_zero]
end AbelianDegreeTwistIdentity
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IntegralUnitClassValue
open WeightedShifting
variable {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]

theorem mem_Ol' {x : Ql p} : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

def clR (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U := (hL p U hU).1.choose

theorem clR_apply (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (f : ℕ → Ol p) : clR hL hU f = ultraproductClass U f :=
  (hL p U hU).1.choose_spec f

theorem ev_ge (hU : (U : Filter ℕ) ≤ Filter.cofinite) (K : ℕ) : ∀ᶠ n in (U : Filter ℕ), K ≤ n :=
  hU (Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop K)

theorem cl_eq (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (f g : ℕ → Ol p)
    (h : ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((f n - g n : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) : ultraproductClass U f = ultraproductClass U g := by
  have h0 : ultraproductClass U (f - g) = 0 := ((hL p U hU).2.1 _).2 h
  rw [← clR_apply hL hU, map_sub, clR_apply hL hU, clR_apply hL hU] at h0
  exact sub_eq_zero.1 h0

theorem cl_ne (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (f g : ℕ → Ol p) (K : ℕ)
    (h : ∀ n, ‖(p : Ql p)‖ ^ K < ‖((f n - g n : Ol p) : Ql p)‖) : ultraproductClass U f ≠ ultraproductClass U g := by
  intro e
  have h0 : ultraproductClass U (f - g) = 0 := by rw [← clR_apply hL hU, map_sub, clR_apply hL hU, clR_apply hL hU, e, sub_self]
  have := ((hL p U hU).2.1 _).1 h0 K
  obtain ⟨n, hn⟩ := this.exists
  exact absurd hn (not_le.2 (h n))

def padicIntToIntegers₆ : ℤ_[p] →+* Ol p :=
  RingHom.codRestrict (algebraMap ℤ_[p] (Ql p)) (Ol p) fun y => mem_Ol'.2 (by
    have : algebraMap ℤ_[p] (Ql p) y = algebraMap ℚ_[p] (Ql p) (y : ℚ_[p]) := rfl
    rw [this, PadicAlgCl.norm_extends]; exact y.2)

theorem coe_zo_eq_algebraMap (y : ℤ_[p]) : ((padicIntToIntegers₆ y : Ol p) : Ql p) = algebraMap ℚ_[p] (Ql p) (y : ℚ_[p]) := rfl

def chO (χ : G →* ℤ_[p]ˣ) (g : G) : Ol p := padicIntToIntegers₆ ((χ g : ℤ_[p]ˣ) : ℤ_[p])

theorem chO_val (χ : G →* ℤ_[p]ˣ) (g : G) : ((chO χ g : Ol p) : Ql p) = sQ χ g := rfl

theorem chO_mul (χ : G →* ℤ_[p]ˣ) (g h : G) : chO χ (g * h) = chO χ g * chO χ h := by
  simp [chO, map_mul]

theorem chO_one (χ : G →* ℤ_[p]ˣ) : chO χ 1 = 1 := by simp [chO]

variable {F : Fld}

def cU (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (χ : G →* ℤ_[p]ˣ) : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ :=
  MonoidHom.mk' (fun γ => ⟨ultraproductClass U fun n => chO χ (γ n), ultraproductClass U fun n => chO χ (γ n)⁻¹, by
      rw [← clR_apply hL hU, ← clR_apply hL hU, ← map_mul, ← map_one (clR hL hU)]
      congr 1; funext n; simp [← chO_mul, chO_one],
    by
      rw [← clR_apply hL hU, ← clR_apply hL hU, ← map_mul, ← map_one (clR hL hU)]
      congr 1; funext n; simp [← chO_mul, chO_one]⟩)
    fun γ δ => Units.ext (by
      show ultraproductClass U _ = ultraproductClass U _ * ultraproductClass U _
      rw [← clR_apply hL hU, ← clR_apply hL hU, ← clR_apply hL hU, ← map_mul]
      congr 1; funext n; simp [chO_mul])

theorem characterClass_val (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (χ : G →* ℤ_[p]ˣ) (γ : ℕ → Gal F) :
    ((cU hL hU χ γ : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) = ultraproductClass U fun n => chO χ (γ n) := rfl

theorem s_eq (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (χ : G →* ℤ_[p]ˣ) (s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ)
    (hs : ∀ (γ : ℕ → Gal F) (o : ℕ → Ol p), (∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) → (s γ : UltraproductAlgebraicClosure p U) = ultraproductClass U o)
    (γ : ℕ → Gal F) : (s γ : UltraproductAlgebraicClosure p U) = (cU hL hU χ γ : UltraproductAlgebraicClosure p U) ^ 2 := by
  rw [hs γ (fun n => chO χ (γ n) ^ 2) (fun n => by simp [chO_val]), characterClass_val, ← clR_apply hL hU, ← clR_apply hL hU,
    ← map_pow]
  rfl
end IntegralUnitClassValue
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace SatakeImageFirstHeckeOperator
open WeightedShifting
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem absNorm_conjugatePlace₂ (w : Pl F) : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal := by
  have := UnitaryLift.residueCard_conjPlace₅ w
  simp only [SymplecticTransfer.qv] at this
  exact_mod_cast this

theorem qu_conjugatePlace (w : Pl F) : qu p (cP w) = qu p w := by
  simp only [qu, absNorm_conjugatePlace₂]

theorem conjugatePlace_conjugatePlace_ne {w : Pl F} (h : cP w ≠ w) : cP (cP w) ≠ cP w := by
  rw [UnitaryLift.conjPlace_conjPlace₆]; exact fun e => h e.symm

theorem conjugatePlace_notMem {S : Finset (Pl F)} (hS : ∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S) {w : Pl F} (hw : w ∉ S) : cP w ∉ S :=
  fun h => hw (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hS _ h).2)

theorem splitE_conjugatePlace {E₀ : Fld} (h0 : UnitarySimilitudeShimura.Base F E₀) {w : Pl F} (h : UnitarySimilitudeShimura.SplitE E₀ w) : UnitarySimilitudeShimura.SplitE E₀ (cP w) :=
  UnitarySimilitudeShimura.E.splitE_c h0.iq h

def firstHeckeOperatorIndex (a : ℕ) (ha : 0 < a) (S : Finset (Pl F)) (w : Pl F) (hw : w ∉ S) (hc : cP w ≠ w) (b : Bool) : IxG a S :=
  (⟨w, hw, hc⟩, ⟨1, by omega⟩, b)

theorem heckeVariable_one (a : ℕ) (ha : 0 < a) (S : Finset (Pl F)) (w : Pl F) (hw : w ∉ S) (hc : cP w ≠ w) (b : Bool) :
    tv p a S w 1 b = X (firstHeckeOperatorIndex a ha S w hw hc b) := by
  unfold tv; rw [if_neg one_ne_zero, dif_pos ⟨hw, hc, ha⟩]; rfl

theorem heckeVariable_zero (a : ℕ) (S : Finset (Pl F)) (w : Pl F) (b : Bool) : tv p a S w 0 b = 1 := by
  unfold tv; rw [if_pos rfl]

theorem sum_range_sum_range_ite_add_eq_one {R : Type} [AddCommMonoid R] (a : ℕ) (ha : 0 < a) (f : ℕ → ℕ → R) :
    (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (a + 1), if x + y = 1 then f x y else 0) = f 1 0 + f 0 1 := by
  rw [Finset.sum_range_succ']
  have h1 : ∀ x, (∑ y ∈ Finset.range (a + 1), if x + 1 + y = 1 then f (x + 1) y else 0) = if x = 0 then f 1 0 else 0 := by
    intro x
    rw [Finset.sum_eq_single 0]
    · by_cases hx : x = 0 <;> simp [hx]
    · intro y _ hy; rw [if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  simp_rw [h1]
  rw [Finset.sum_ite_eq' (Finset.range a) 0 (fun _ => f 1 0), if_pos (Finset.mem_range.2 ha)]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp
  · intro y _ hy; rw [if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem satake_firstHeckeOperator (a : ℕ) (ha : 0 < a) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (hw : w ∉ S) (hc : cP w ≠ w)
    (hcS : cP w ∉ S) : siegelSatake p a S j (tu p (2 * a) S w 1) =
      C (((qu p w : Ol p) ^ a) * ((qu p w ^ j : (Ol p)ˣ) : Ol p)) * X (firstHeckeOperatorIndex a ha S w hw hc true) +
      C ((qu p w ^ (-j) : (Ol p)ˣ) : Ol p) * X (firstHeckeOperatorIndex a ha S (cP w) hcS (conjugatePlace_conjugatePlace_ne hc) false) := by
  have htu : tu p (2 * a) S w 1 = X (⟨w, hw, hc⟩, ⟨1, by omega⟩) := by
    unfold tu; rw [if_neg one_ne_zero, dif_pos ⟨hw, hc, by omega⟩]
  rw [htu, siegelSatake, AlgHom.comp_apply, aeval_X]
  simp only [Fin.val_mk]
  rw [sum_range_sum_range_ite_add_eq_one a ha]
  rw [heckeVariable_zero, heckeVariable_zero, heckeVariable_one (p := p) a ha S w hw hc, heckeVariable_one (p := p) a ha S (cP w) hcS (conjugatePlace_conjugatePlace_ne hc)]
  simp only [mul_one, one_mul, Nat.sub_zero, zero_mul, pow_zero, map_one, map_add, map_mul, pow_one]
  simp only [tw, aeval_X, aeval_C, firstHeckeOperatorIndex, MvPolynomial.algebraMap_eq, if_true, Bool.false_eq_true, if_false,
    mul_one, qu_conjugatePlace, Fin.val_mk, C_mul]
  ring

def lf {E : Cf p} (x : Ol p) (hx : (x : Ql p) ∈ E) : OE E := ⟨x, Subring.mem_inf.2 ⟨hx, x.2⟩⟩

theorem integersInclusion_lf {E : Cf p} (x : Ol p) (hx : (x : Ql p) ∈ E) : integersInclusion E (lf x hx) = x := rfl

theorem val_inv_mem {E : Cf p} (u : (Ol p)ˣ) (hu : ((u : Ol p) : Ql p) ∈ E) : (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) ∈ E := by
  have h : (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) * ((u : Ol p) : Ql p) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl
  rw [eq_inv_of_mul_eq_one_left h]
  exact inv_mem hu

theorem zpow_mem {E : Cf p} (u : (Ol p)ˣ) (hu : ((u : Ol p) : Ql p) ∈ E) (m : ℤ) : (((u ^ m : (Ol p)ˣ) : Ol p) : Ql p) ∈ E := by
  induction m using Int.induction_on with
  | zero => simpa using E.one_mem
  | succ k ih => rw [zpow_add_one, Units.val_mul, Subring.coe_mul]; exact mul_mem ih hu
  | pred k ih => rw [zpow_sub_one, Units.val_mul, Subring.coe_mul]; exact mul_mem ih (val_inv_mem u hu)

theorem residueCardUnit_mem₂ (E : Cf p) (w : Pl F) : ((qu p w : Ol p) : Ql p) ∈ E := by
  unfold qu
  split_ifs with h
  · rw [IsUnit.unit_spec]
    have : (((Ideal.absNorm w.asIdeal : ℕ) : Ol p) : Ql p) = algebraMap ℚ_[p] (Ql p) (Ideal.absNorm w.asIdeal : ℚ_[p]) := by
      simp
    rw [this]; exact E.algebraMap_mem _
  · simpa using E.one_mem

def quZpowInIntegers (E : Cf p) (w : Pl F) (m : ℤ) : OE E := lf ((qu p w ^ m : (Ol p)ˣ) : Ol p) (zpow_mem _ (residueCardUnit_mem₂ E w) m)

theorem integersInclusion_quE (E : Cf p) (w : Pl F) (m : ℤ) : integersInclusion E (quZpowInIntegers E w m) = ((qu p w ^ m : (Ol p)ˣ) : Ol p) := rfl
end SatakeImageFirstHeckeOperator
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace UnitValueAevalHom
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator
variable {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]

def uK (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) : (ℕ → (Ol p)ˣ) →* (UltraproductAlgebraicClosure p U)ˣ :=
  MonoidHom.mk' (fun u => ⟨ultraproductClass U fun n => u n, ultraproductClass U fun n => ((u n)⁻¹ : (Ol p)ˣ), by
      rw [← clR_apply hL hU, ← clR_apply hL hU, ← map_mul, ← map_one (clR hL hU)]
      (try (congr 1; funext n; simp)),
    by
      rw [← clR_apply hL hU, ← clR_apply hL hU, ← map_mul, ← map_one (clR hL hU)]
      (try (congr 1; funext n; simp))⟩)
    fun u v => Units.ext (by
      show ultraproductClass U _ = ultraproductClass U _ * ultraproductClass U _
      rw [← clR_apply hL hU, ← clR_apply hL hU, ← clR_apply hL hU, ← map_mul]
      exact congrArg _ (funext fun n => by simp))

theorem coe_uK_eq_clsU (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (u : ℕ → (Ol p)ˣ) :
    ((uK hL hU u : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) = ultraproductClass U fun n => (u n : Ol p) := rfl

variable {F : Fld} [NumberField F] [IsCMField F] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ}
  {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ} {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)]
  {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)} {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))}
  {y : B →+* UltraproductAlgebraicClosure p U}

abbrev SequencePointHypothesis (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E₀ : Fld) (W : ℕ) (j₀ : ℤ) (k : ℕ → ℕ)
    (Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)) (B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E)))
    (y : B →+* UltraproductAlgebraicClosure p U) : Prop :=
  SeqPt U (fun n v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0) (fun n => (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1),
    (galoisPointVanishingIdeal p ι (Xf n j)).map (siegelSatake p a (S n) j)) ⊔ Ideal.span {(p : HeckeRingGLAwayS p a (S n)) ^ k n}) B y

def Gd (E₀ : Fld) (S : ℕ → Finset (Pl F)) (w : ℕ → Pl F) : Prop := ∀ n, w n ∉ S n ∧ cP (w n) ≠ w n ∧ UnitarySimilitudeShimura.SplitE E₀ (w n)

def cB (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (o : ℕ → OE E) : B := ⟨fun n => C (o n), (hP.con o).choose⟩

theorem y_cB_eq_clsU (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (o : ℕ → OE E) : y (cB hP o) = ultraproductClass U fun n => integersInclusion E (o n) :=
  (hP.con o).choose_spec

def bP (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a) (w : ℕ → Pl F) (hw : Gd E₀ S w) : B :=
  ⟨fun n => X (firstHeckeOperatorIndex a ha (S n) (w n) (hw n).1 (hw n).2.1 true), hP.var _ fun n => ⟨(hw n).2.2, one_ne_zero⟩⟩

def bM (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a) (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (w : ℕ → Pl F)
    (hw : Gd E₀ S w) : B :=
  ⟨fun n => X (firstHeckeOperatorIndex a ha (S n) (cP (w n)) (conjugatePlace_notMem (hS n).1 (hw n).1) (conjugatePlace_conjugatePlace_ne (hw n).2.1) false),
    hP.var _ fun n => ⟨splitE_conjugatePlace h0 (hw n).2.2, one_ne_zero⟩⟩

def residueCardClass (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (w : ℕ → Pl F) : (UltraproductAlgebraicClosure p U)ˣ := uK hL hU fun n => qu p (w n)

def SatakeHeckeValue (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
    (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (w : ℕ → Pl F) (hw : Gd E₀ S w) (j : ℤ) : UltraproductAlgebraicClosure p U :=
  ((residueCardClass hL hU w ^ ((a : ℤ) + j) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * y (bP hP ha w hw) +
    ((residueCardClass hL hU w ^ (-j) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * y (bM hP ha h0 hS w hw)

def sg (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a) (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (w : ℕ → Pl F)
    (hw : Gd E₀ S w) (j : ℤ) : B :=
  cB hP (fun n => quZpowInIntegers E (w n) ((a : ℤ) + j)) * bP hP ha w hw + cB hP (fun n => quZpowInIntegers E (w n) (-j)) * bM hP ha h0 hS w hw

theorem y_sg_eq_satakeHeckeValue (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
    (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (w : ℕ → Pl F) (hw : Gd E₀ S w) (j : ℤ) :
    y (sg hP ha h0 hS w hw j) = SatakeHeckeValue hL hU hP ha h0 hS w hw j := by
  simp only [sg, SatakeHeckeValue, map_add, map_mul, y_cB_eq_clsU, integersInclusion_quE, residueCardClass, ← map_zpow, coe_uK_eq_clsU]
  rfl

theorem sg_map_eq_satake (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a) (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (w : ℕ → Pl F)
    (hw : Gd E₀ S w) (j : ℤ) (n : ℕ) :
    ((sg hP ha h0 hS w hw j).1 n).map (integersInclusion E) = siegelSatake p a (S n) j (tu p (2 * a) (S n) (w n) 1) := by
  rw [satake_firstHeckeOperator a ha (S n) j (w n) (hw n).1 (hw n).2.1 (conjugatePlace_notMem (hS n).1 (hw n).1)]
  simp only [sg, cB, bP, bM, Subring.coe_add, Subring.coe_mul, Pi.add_apply, Pi.mul_apply, map_add, map_mul, map_C,
    map_X, integersInclusion_quE, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, C_mul]

theorem aeval_hom {A A' I : Type} [CommRing A] [CommRing A'] [Algebra ℤ A] [Algebra ℤ A'] (φ : A →+* A') (x : I → A) (Q : MvPolynomial I ℤ) :
    φ (aeval x Q) = aeval (fun i => φ (x i)) Q := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem kl (hA : GaloisValueApproximation) (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
    (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (j : ℤ) (hj : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1))
    (Mf : ℕ → Fld) (hM : ∀ n, ∀ (I : Type) (g : I → G) (w : I → Pl F) (P : I → Ideal Zb) (φ : I → G) (Q : MvPolynomial I ℤ),
      (∀ i, g i ∈ Gal F ∧ w i ∉ S n ∧ cP (w i) ≠ w i ∧ UnitarySimilitudeShimura.SplitE E₀ (w i) ∧ TameTaylorWilesSystems.Ov (w i) (P i) ∧ IsFrob F (P i) (φ i) ∧
        φ i * g i ∈ Gal (Mf n)) →
      (∀ m, aeval (fun i => (AutomorphyLiftingStatement.gen (Xf n j m).r (g i)).val.trace) Q = 0) →
      aeval (fun i => tu p (2 * a) (S n) (w i) 1) Q ∈ galoisPointVanishingIdeal p ι (Xf n j) ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ k n})
    (I : Type) (Q : MvPolynomial I ℤ) (g : I → ℕ → Gal F) (w : I → ℕ → Pl F) (hw : ∀ i, Gd E₀ S (w i))
    (P : I → ℕ → Ideal Zb) (φ : I → ℕ → G)
    (hg : ∀ i n, TameTaylorWilesSystems.Ov (w i n) (P i n) ∧ IsFrob F (P i n) (φ i n) ∧ φ i n * g i n ∈ Gal (Mf n))
    (hQ : ∀ n m, aeval (fun i => (AutomorphyLiftingStatement.gen (Xf n j m).r (g i n)).val.trace) Q = 0) :
    aeval (fun i => SatakeHeckeValue hL hU hP ha h0 hS (w i) (hw i) j) Q = 0 := by
  have hf := fun n => hM n I (fun i => g i n) (fun i => w i n) (fun i => P i n) (fun i => φ i n) Q
    (fun i => ⟨(g i n).2, (hw i n).1, (hw i n).2.1, (hw i n).2.2, (hg i n).1, (hg i n).2.1, (hg i n).2.2⟩) (hQ n)
  let f : B := aeval (fun i => sg hP ha h0 hS (w i) (hw i) j) Q
  have hy : y f = 0 := by
    refine hP.eqZeroOfEventuallyMem f (Filter.Eventually.of_forall fun n => ?_)
    have e1 : (f.1 n).map (integersInclusion E) = siegelSatake p a (S n) j (aeval (fun i => tu p (2 * a) (S n) (w i n) 1) Q) := by
      have h1 : f.1 n = aeval (fun i => (sg hP ha h0 hS (w i) (hw i) j).1 n) Q :=
        aeval_hom ((Pi.evalRingHom _ n).comp B.subtype) _ Q
      rw [h1, aeval_hom (map (integersInclusion E)), show siegelSatake p a (S n) j (aeval (fun i => tu p (2 * a) (S n) (w i n) 1) Q) =
        aeval (fun i => siegelSatake p a (S n) j (tu p (2 * a) (S n) (w i n) 1)) Q from aeval_hom (siegelSatake p a (S n) j).toRingHom _ Q]
      exact congrArg (fun x => aeval x Q) (funext fun i => sg_map_eq_satake hP ha h0 hS (w i) (hw i) j n)
    rw [e1]
    have hm := Ideal.mem_map_of_mem (siegelSatake p a (S n) j) (hf n)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at hm
    exact (sup_le_sup_right (le_iSup₂_of_le (f := fun (j : ℤ) (_ : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1)) =>
      (galoisPointVanishingIdeal p ι (Xf n j)).map (siegelSatake p a (S n) j)) j hj le_rfl) _) hm
  rw [← hy]
  simp only [f]
  rw [aeval_hom y]
  exact congrArg (fun x => aeval x Q) (funext fun i => (y_sg_eq_satakeHeckeValue hL hU hP ha h0 hS (w i) (hw i) j).symm)
end UnitValueAevalHom
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CharacterClassAtFrobenius
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom

section norms
variable {p : ℕ} [Fact p.Prime]
theorem norm_natCast_Ql (m : ℕ) : ‖((m : Ol p) : Ql p)‖ = ‖(m : ℚ_[p])‖ := by
  have : ((m : Ol p) : Ql p) = algebraMap ℚ_[p] (Ql p) (m : ℚ_[p]) := by simp
  rw [this, PadicAlgCl.norm_extends]

theorem norm_prime_Ql : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_p_le : ‖(p : Ql p)‖ ≤ 1 := by
  rw [norm_prime_Ql]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem norm_pow_lt_of_not_dvd (m c : ℕ) (h : ¬ p ^ (c + 1) ∣ m) : ‖(p : Ql p)‖ ^ (c + 1) < ‖((m : Ol p) : Ql p)‖ := by
  rw [norm_natCast_Ql, norm_prime_Ql]
  by_contra h'
  push_neg at h'
  apply h
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) (m : ℤ) (c + 1)).1 (by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; exact_mod_cast h')
  exact_mod_cast this
end norms

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]

theorem prime_notMem_asIdeal_of_notMem₂ {S : Finset (Pl F)} (hS : OkS p S) {w : Pl F} (hw : w ∉ S) : (p : 𝓞 F) ∉ w.asIdeal :=
  fun h => hw (hS.2 (show w ∈ UnitaryTraceFormula.ovP F p from h))

theorem chO_frobenius_inv {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {w : Pl F} {P : Ideal Zb} {φ : G} (hp : (p : 𝓞 F) ∉ w.asIdeal)
    (hP : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) : chO χ φ⁻¹ = (Ideal.absNorm w.asIdeal : Ol p) := by
  unfold chO; rw [hχ.frob w P φ hp hP hφ, map_natCast]

theorem qu_eq_absNorm {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {w : Pl F} {P : Ideal Zb} {φ : G} (hp : (p : 𝓞 F) ∉ w.asIdeal)
    (hP : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) : (qu p w : Ol p) = (Ideal.absNorm w.asIdeal : Ol p) := by
  have hu : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
    rw [← chO_frobenius_inv hχ hp hP hφ]
    have h : chO χ φ⁻¹ * chO χ φ = 1 := by rw [← chO_mul, inv_mul_cancel, chO_one]
    exact ⟨⟨_, chO χ φ, h, by rw [mul_comm]; exact h⟩, rfl⟩
  unfold qu; rw [dif_pos hu]; rfl

theorem c_frob (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ)
    {S : ℕ → Finset (Pl F)} (hS : ∀ n, OkS p (S n)) (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F)
    (h : ∀ n, w n ∉ S n ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) : cU hL hU χ φ⁻¹ = residueCardClass hL hU w := by
  apply Units.ext
  rw [characterClass_val, residueCardClass, coe_uK_eq_clsU]
  congr 1; funext n
  rw [qu_eq_absNorm hχ (prime_notMem_asIdeal_of_notMem₂ (hS n) (h n).1) (h n).2.1 (h n).2.2, ← chO_frobenius_inv hχ (prime_notMem_asIdeal_of_notMem₂ (hS n) (h n).1) (h n).2.1 (h n).2.2]
  rfl

theorem c_one (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (χ : G →* ℤ_[p]ˣ) (Mc : ℕ → Fld)
    (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1) (δ : ℕ → Gal F) (hδ : ∀ n, ((δ n : Gal F) : G) ∈ Gal (Mc n)) :
    cU hL hU χ δ = 1 := by
  apply Units.ext
  rw [characterClass_val, Units.val_one, ← map_one (clR hL hU), clR_apply]
  refine cl_eq hL hU _ _ fun K => ?_
  filter_upwards [ev_ge hU K] with n hn
  have h1 := hMc n _ (hδ n)
  unfold Cg at h1
  refine le_trans ?_ ((pow_le_pow_of_le_one (norm_nonneg _) norm_p_le hn))
  have e : ((chO χ (δ n : G) - (1 : ℕ → Ol p) n : Ol p) : Ql p) = sQ χ (δ n : G) - 1 := by
    rw [Pi.one_apply, ← chO_val]; push_cast; rfl
  rw [e]; exact h1

def sequenceMemberRep {N : ℕ} (r : Rep N (Ol p)) (hr : IsRep (Gal F) r) (n : ℕ) : (ℕ → Gal F) →* Matrix (Fin N) (Fin N) (Ql p) where
  toFun γ := (AutomorphyLiftingStatement.gen r ((γ n : Gal F) : G)).val
  map_one' := by
    have h := hr.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    have h1 : r 1 = 1 := mul_eq_left.1 h.symm
    simp [AutomorphyLiftingStatement.gen, h1]
  map_mul' γ δ := by
    simp [AutomorphyLiftingStatement.gen, hr.1 _ (γ n).2 _ (δ n).2]
end CharacterClassAtFrobenius
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace GaloisPointApproximation
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
  (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
  (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n))

def ApproximatingFieldsProperty (Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)) (k : ℕ → ℕ) (E₀ : Fld) (j : ℤ) (M : ℕ → Fld) : Prop :=
  ∀ n, ∀ (I : Type) (g : I → G) (w : I → Pl F) (P : I → Ideal Zb) (φ : I → G) (Q : MvPolynomial I ℤ),
    (∀ i, g i ∈ Gal F ∧ w i ∉ S n ∧ cP (w i) ≠ w i ∧ UnitarySimilitudeShimura.SplitE E₀ (w i) ∧ TameTaylorWilesSystems.Ov (w i) (P i) ∧ IsFrob F (P i) (φ i) ∧
      φ i * g i ∈ Gal (M n)) →
    (∀ m, aeval (fun i => (AutomorphyLiftingStatement.gen (Xf n j m).r (g i)).val.trace) Q = 0) →
    aeval (fun i => tu p (2 * a) (S n) (w i) 1) Q ∈ galoisPointVanishingIdeal p ι (Xf n j) ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ k n}

theorem idZ_satake_frobenius (hA : GaloisValueApproximation) (j : ℤ) (hj : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1)) (Mf : ℕ → Fld)
    (hM : ApproximatingFieldsProperty Xf k E₀ j Mf) (wf : (ℕ → Gal F) → ℕ → Pl F) (hw : ∀ γ, Gd E₀ S (wf γ))
    (Pf : (ℕ → Gal F) → ℕ → Ideal Zb) (φf : (ℕ → Gal F) → ℕ → G)
    (hg : ∀ γ n, TameTaylorWilesSystems.Ov (wf γ n) (Pf γ n) ∧ IsFrob F (Pf γ n) (φf γ n) ∧ φf γ n * (γ n : G) ∈ Gal (Mf n)) :
    BlockTraceLimitStatements.IdZ (2 * a) (fun γ => SatakeHeckeValue hL hU hP ha h0 hS (wf γ) (hw γ) j) := by
  intro Q hQ
  have h := kl hA hL hU hP ha h0 hS j hj Mf hM (ℕ → Gal F) Q (fun γ n => γ n) wf hw Pf φf hg (fun n m => by
    have := hQ (Ql p) (sequenceMemberRep (Xf n j m).r (Xf n j m).at'.1 n)
    rwa [eval_map, ← algebraMap_int_eq, ← aeval_def] at this)
  have e : algebraMap ℤ (UltraproductAlgebraicClosure p U) = Int.castRingHom _ := RingHom.ext_int _ _
  rw [aeval_def, e, ← eval_map] at h
  exact h

theorem ch (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (hF : FrobAp) (N : ℕ → Fld)
    (hNf : ∀ n, FiniteDimensional ℚ (N n)) (γ : ℕ → Gal F) (n : ℕ) :
    ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S n ∧ cP w ∉ S n ∧ cP w ≠ w ∧
    UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.SplitE E₀ (cP w) ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ φ * (γ n : G) ∈ Gal (N n) :=
  hF F E₀ (N n) (S n) (γ n : G) h0 (hNf n) (γ n).2

variable (hF : FrobAp) (N : ℕ → Fld) (hNf : ∀ n, FiniteDimensional ℚ (N n))

def wOf (γ : ℕ → Gal F) (n : ℕ) : Pl F := (ch h0 hS hF N hNf γ n).choose
def POf (γ : ℕ → Gal F) (n : ℕ) : Ideal Zb := (ch h0 hS hF N hNf γ n).choose_spec.choose
def φOf (γ : ℕ → Gal F) (n : ℕ) : G := (ch h0 hS hF N hNf γ n).choose_spec.choose_spec.choose

theorem sp (γ : ℕ → Gal F) (n : ℕ) : wOf h0 hS hF N hNf γ n ∉ S n ∧ cP (wOf h0 hS hF N hNf γ n) ∉ S n ∧
    cP (wOf h0 hS hF N hNf γ n) ≠ wOf h0 hS hF N hNf γ n ∧ UnitarySimilitudeShimura.SplitE E₀ (wOf h0 hS hF N hNf γ n) ∧
    UnitarySimilitudeShimura.SplitE E₀ (cP (wOf h0 hS hF N hNf γ n)) ∧ TameTaylorWilesSystems.Ov (wOf h0 hS hF N hNf γ n) (POf h0 hS hF N hNf γ n) ∧
    IsFrob F (POf h0 hS hF N hNf γ n) (φOf h0 hS hF N hNf γ n) ∧ φOf h0 hS hF N hNf γ n * (γ n : G) ∈ Gal (N n) :=
  (ch h0 hS hF N hNf γ n).choose_spec.choose_spec.choose_spec

theorem good_chosenPlaces (γ : ℕ → Gal F) : Gd E₀ S (wOf h0 hS hF N hNf γ) := fun n =>
  ⟨(sp h0 hS hF N hNf γ n).1, (sp h0 hS hF N hNf γ n).2.2.1, (sp h0 hS hF N hNf γ n).2.2.2.1⟩

def φS (γ : ℕ → Gal F) : ℕ → Gal F := fun n => ⟨φOf h0 hS hF N hNf γ n, (sp h0 hS hF N hNf γ n).2.2.2.2.2.2.1.1⟩

theorem cq {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) (Mc : ℕ → Fld) (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1)
    (hNc : ∀ n, Gal (N n) ≤ Gal (Mc n)) (γ : ℕ → Gal F) :
    cU hL hU χ γ = residueCardClass hL hU (wOf h0 hS hF N hNf γ) := by
  have h1 : cU hL hU χ (φS h0 hS hF N hNf γ * γ) = 1 :=
    c_one hL hU χ Mc hMc _ fun n => hNc n (sp h0 hS hF N hNf γ n).2.2.2.2.2.2.2
  have h2 := c_frob hL hU hχ hS (wOf h0 hS hF N hNf γ) (POf h0 hS hF N hNf γ) (φS h0 hS hF N hNf γ)
    fun n => ⟨(sp h0 hS hF N hNf γ n).1, (sp h0 hS hF N hNf γ n).2.2.2.2.2.1, (sp h0 hS hF N hNf γ n).2.2.2.2.2.2.1⟩
  rw [map_mul] at h1
  rw [← h2, map_inv]
  exact eq_inv_of_mul_eq_one_right h1
end GaloisPointApproximation
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace TwistedTraceThreeTermRelation
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
  (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
  (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n))

theorem form (C : (UltraproductAlgebraicClosure p U)ˣ) (w : ℕ → Pl F) (hw : Gd E₀ S w) (hq : residueCardClass hL hU w = C) (e i : ℕ) :
    ((C ^ ((i : ℤ) + e - a - j₀) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * SatakeHeckeValue hL hU hP ha h0 hS w hw (j₀ + i) =
      (((C ^ 2 : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) ^ i * ((C ^ (e : ℤ) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U)) * y (bP hP ha w hw) +
      ((C ^ ((e : ℤ) - a - 2 * j₀) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * y (bM hP ha h0 hS w hw) := by
  unfold SatakeHeckeValue
  rw [hq, mul_add, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  have h1 : (i : ℤ) + e - a - j₀ + (a + (j₀ + i)) = 2 * i + e := by ring
  have h2 : (i : ℤ) + e - a - j₀ + -(j₀ + i) = e - a - 2 * j₀ := by ring
  have h3 : (C ^ (2 * (i : ℤ) + e) : (UltraproductAlgebraicClosure p U)ˣ) = (C ^ 2) ^ i * C ^ (e : ℤ) := by
    rw [zpow_add, zpow_mul]; norm_cast
  rw [h1, h2, h3]

variable (hF : FrobAp) (N : ℕ → Fld) (hNf : ∀ n, FiniteDimensional ℚ (N n)) (χ : G →* ℤ_[p]ˣ)

def HeckeValueAtChosenPlaces (j : ℤ) (γ : ℕ → Gal F) : UltraproductAlgebraicClosure p U :=
  SatakeHeckeValue hL hU hP ha h0 hS (wOf h0 hS hF N hNf γ) (good_chosenPlaces h0 hS hF N hNf γ) j

def tt (e i : ℕ) (γ : ℕ → Gal F) : UltraproductAlgebraicClosure p U :=
  (((cU hL hU χ ^ ((i : ℤ) + e - a - j₀)) γ : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * HeckeValueAtChosenPlaces hL hU hP ha h0 hS hF N hNf (j₀ + i) γ

variable {χ} (hχ : IsCyc F χ) (Mc : ℕ → Fld) (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1)
  (hNc : ∀ n, Gal (N n) ≤ Gal (Mc n))

include hχ hMc hNc in
theorem tt_form (e i : ℕ) (γ : ℕ → Gal F) : tt hL hU hP ha h0 hS hF N hNf χ e i γ =
    ((((cU hL hU χ γ) ^ 2 : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) ^ i * ((cU hL hU χ γ ^ (e : ℤ) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U)) *
      y (bP hP ha (wOf h0 hS hF N hNf γ) (good_chosenPlaces h0 hS hF N hNf γ)) +
    ((cU hL hU χ γ ^ ((e : ℤ) - a - 2 * j₀) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) *
      y (bM hP ha h0 hS (wOf h0 hS hF N hNf γ) (good_chosenPlaces h0 hS hF N hNf γ)) := by
  unfold tt HeckeValueAtChosenPlaces
  rw [MonoidHom.zpow_apply]
  exact form hL hU hP ha h0 hS _ _ _ (cq hL hU h0 hS hF N hNf hχ Mc hMc hNc γ).symm e i

include hχ hMc hNc in
theorem tt_three {s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ}
    (hs : ∀ (γ : ℕ → Gal F) (o : ℕ → Ol p), (∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) → (s γ : UltraproductAlgebraicClosure p U) = ultraproductClass U o)
    (e i : ℕ) (g : ℕ → Gal F) :
    (1 - (s g : UltraproductAlgebraicClosure p U)) * (tt hL hU hP ha h0 hS hF N hNf χ e 0 g - tt hL hU hP ha h0 hS hF N hNf χ e i g) =
      (1 - (s g : UltraproductAlgebraicClosure p U) ^ i) * (tt hL hU hP ha h0 hS hF N hNf χ e 0 g - tt hL hU hP ha h0 hS hF N hNf χ e 1 g) := by
  rw [tt_form hL hU hP ha h0 hS hF N hNf hχ Mc hMc hNc, tt_form hL hU hP ha h0 hS hF N hNf hχ Mc hMc hNc,
    tt_form hL hU hP ha h0 hS hF N hNf hχ Mc hMc hNc, s_eq hL hU χ s hs g, Units.val_pow_eq_pow_val]
  ring
end TwistedTraceThreeTermRelation
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace TraceIdentitiesInvariance
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation TwistedTraceThreeTermRelation

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
  (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
  (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (hF : FrobAp) (N : ℕ → Fld) (hNf : ∀ n, FiniteDimensional ℚ (N n))
  (hA : GaloisValueApproximation) (Mf : ℤ → ℕ → Fld) (hMf : ∀ j, ApproximatingFieldsProperty Xf k E₀ j (Mf j))
  (hNA : ∀ n (i : ℕ), i ≤ 2 * a + 1 → Gal (N n) ≤ Gal (Mf (j₀ + i) n)) (haW : a ≤ W)

theorem hj (i : ℕ) (hi : i ≤ 2 * a + 1) (haW : a ≤ W) : j₀ + i ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1) :=
  Finset.mem_Icc.2 ⟨by omega, by omega⟩

include hA hMf hNA haW in
theorem idZ_tt (χ : G →* ℤ_[p]ˣ) (e i : ℕ) (hi : i ≤ 2 * a + 1) :
    BlockTraceLimitStatements.IdZ (2 * a) (tt hL hU hP ha h0 hS hF N hNf χ e i) :=
  AbelianDegreeTwistIdentity.idZ_character_mul (2 * a) _ (cU hL hU χ ^ ((i : ℤ) + e - a - j₀))
    (idZ_satake_frobenius hL hU hP ha h0 hS hA (j₀ + i) (hj i hi haW) (Mf (j₀ + i)) (hMf _) (wOf h0 hS hF N hNf) (good_chosenPlaces h0 hS hF N hNf)
      (POf h0 hS hF N hNf) (φOf h0 hS hF N hNf) fun γ n =>
        ⟨(sp h0 hS hF N hNf γ n).2.2.2.2.2.1, (sp h0 hS hF N hNf γ n).2.2.2.2.2.2.1,
          hNA n i hi (sp h0 hS hF N hNf γ n).2.2.2.2.2.2.2⟩)

include hA hMf hNA haW in
theorem Tj_indep_of_places (i : ℕ) (hi : i ≤ 2 * a + 1) (g : ℕ → Gal F) (w : ℕ → Pl F) (hw : Gd E₀ S w) (P : ℕ → Ideal Zb)
    (φ : ℕ → G) (h : ∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n) ∧ φ n * (g n : G) ∈ Gal (N n)) :
    HeckeValueAtChosenPlaces hL hU hP ha h0 hS hF N hNf (j₀ + i) g = SatakeHeckeValue hL hU hP ha h0 hS w hw (j₀ + i) := by
  have key := kl hA hL hU hP ha h0 hS (j₀ + i) (hj i hi haW) (Mf (j₀ + i)) (hMf _) Bool (X true - X false)
    (fun _ => g) (fun b => bif b then wOf h0 hS hF N hNf g else w)
    (fun b => by cases b; exact hw; exact good_chosenPlaces h0 hS hF N hNf g)
    (fun b => bif b then POf h0 hS hF N hNf g else P) (fun b => bif b then φOf h0 hS hF N hNf g else φ)
    (fun b n => by
      cases b
      · exact ⟨(h n).1, (h n).2.1, hNA n i hi (h n).2.2⟩
      · exact ⟨(sp h0 hS hF N hNf g n).2.2.2.2.2.1, (sp h0 hS hF N hNf g n).2.2.2.2.2.2.1,
          hNA n i hi (sp h0 hS hF N hNf g n).2.2.2.2.2.2.2⟩)
    (fun n m => by simp)
  simp only [map_sub, aeval_X] at key
  exact sub_eq_zero.1 key

variable {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) (Mc : ℕ → Fld) (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1)
  (hNc : ∀ n, Gal (N n) ≤ Gal (Mc n))

include hA hMf hNA haW hMc hNc in
theorem tt_inv (e i : ℕ) (hi : i ≤ 2 * a + 1) (g δ : ℕ → Gal F) (hδ : δ ∈ BlockTraceLimitStatements.GaloisSequences N) :
    tt hL hU hP ha h0 hS hF N hNf χ e i (g * δ) = tt hL hU hP ha h0 hS hF N hNf χ e i g := by
  have h1 : cU hL hU χ δ = 1 := c_one hL hU χ Mc hMc δ fun n => hNc n (hδ n)
  unfold tt
  rw [map_mul, MonoidHom.zpow_apply (cU hL hU χ) _ δ, h1, one_zpow, mul_one]
  congr 1
  rw [Tj_indep_of_places hL hU hP ha h0 hS hF N hNf hA Mf hMf hNA haW i hi g (wOf h0 hS hF N hNf (g * δ))
    (good_chosenPlaces h0 hS hF N hNf (g * δ)) (POf h0 hS hF N hNf (g * δ)) (φOf h0 hS hF N hNf (g * δ)) fun n => ?_]
  · rfl
  refine ⟨(sp h0 hS hF N hNf (g * δ) n).2.2.2.2.2.1, (sp h0 hS hF N hNf (g * δ) n).2.2.2.2.2.2.1, ?_⟩
  have h2 := (sp h0 hS hF N hNf (g * δ) n).2.2.2.2.2.2.2
  have h3 : ((δ n : Gal F) : G) ∈ Gal (N n) := hδ n
  have h4 : φOf h0 hS hF N hNf (g * δ) n * (g n : G) =
      φOf h0 hS hF N hNf (g * δ) n * (((g * δ) n : Gal F) : G) * ((δ n : Gal F) : G)⁻¹ := by
    simp [mul_assoc]
  rw [h4]
  exact mul_mem h2 (inv_mem h3)
end TraceIdentitiesInvariance
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace IntegerInclusionInjective
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation TwistedTraceThreeTermRelation TraceIdentitiesInvariance

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
  (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
  (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ)

include hχ hS in
theorem sq_ne (c : ℕ) (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → G)
    (h : ∀ n, w n ∉ S n ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n) ∧ ¬ p ^ (c + 1) ∣ Ideal.absNorm (w n).asIdeal ^ 2 - 1) :
    ((residueCardClass hL hU w : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) ^ 2 ≠ 1 := by
  rw [residueCardClass, coe_uK_eq_clsU, ← clR_apply hL hU, ← map_pow, ← map_one (clR hL hU), clR_apply, clR_apply]
  refine cl_ne hL hU _ _ (c + 1) fun n => ?_
  have hq := qu_eq_absNorm hχ (prime_notMem_asIdeal_of_notMem₂ (hS n) (h n).1) (h n).2.1 (h n).2.2.1
  have h2 : 1 ≤ Ideal.absNorm (w n).asIdeal ^ 2 := by
    by_contra h3
    exact (h n).2.2.2 (by rw [show Ideal.absNorm (w n).asIdeal ^ 2 - 1 = 0 by omega]; exact dvd_zero _)
  have e : ((((fun n => (qu p (w n) : Ol p)) ^ 2) n - (1 : ℕ → Ol p) n : Ol p) : Ql p) =
      (((Ideal.absNorm (w n).asIdeal ^ 2 - 1 : ℕ) : Ol p) : Ql p) := by
    simp only [Pi.pow_apply, Pi.one_apply, hq]
    rw [Nat.cast_sub h2]; push_cast; rfl
  rw [e]
  exact norm_pow_lt_of_not_dvd _ c (h n).2.2.2

theorem integersInclusion_inj (E : Cf p) : Function.Injective (integersInclusion E) := fun x y h =>
  Subtype.ext (congrArg (fun z : Ol p => (z : Ql p)) h)

include hχ hS in
theorem y_f (w : ℕ → Pl F) (hw : Gd E₀ S w) (P : ℕ → Ideal Zb) (φ : ℕ → G)
    (hfr : ∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) (e : ℕ) (f : B)
    (hf : ∀ n, (f.1 n).map (integersInclusion E) = (Ideal.absNorm (w n).asIdeal : HeckeRingGLAwayS p a (S n)) ^ e * tv p a (S n) (w n) 1 true) :
    y f = ((residueCardClass hL hU w ^ (e : ℤ) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * y (bP hP ha w hw) := by
  have hfe : f = cB hP (fun n => quZpowInIntegers E (w n) e) * bP hP ha w hw := by
    apply Subtype.ext; funext n
    apply map_injective (integersInclusion E) (integersInclusion_inj E)
    rw [hf n, heckeVariable_one a ha (S n) (w n) (hw n).1 (hw n).2.1]
    simp only [cB, bP, Subring.coe_mul, Pi.mul_apply, map_mul, map_C, map_X, integersInclusion_quE, zpow_natCast,
      Units.val_pow_eq_pow_val, qu_eq_absNorm hχ (prime_notMem_asIdeal_of_notMem₂ (hS n) (hw n).1) (hfr n).1 (hfr n).2, map_pow, map_natCast]
  rw [hfe, map_mul, y_cB_eq_clsU]
  simp only [integersInclusion_quE, residueCardClass, ← map_zpow, coe_uK_eq_clsU]
  rfl
end IntegerInclusionInjective
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ClassMapValue
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation TwistedTraceThreeTermRelation TraceIdentitiesInvariance IntegerInclusionInjective

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
  (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
  (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (hF : FrobAp) (N : ℕ → Fld) (hNf : ∀ n, FiniteDimensional ℚ (N n))
  (hA : GaloisValueApproximation) (Mf : ℤ → ℕ → Fld) (hMf : ∀ j, ApproximatingFieldsProperty Xf k E₀ j (Mf j))
  (hNA : ∀ n (i : ℕ), i ≤ 2 * a + 1 → Gal (N n) ≤ Gal (Mf (j₀ + i) n)) (haW : a ≤ W)
  {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) (Mc : ℕ → Fld) (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1)
  (hNc : ∀ n, Gal (N n) ≤ Gal (Mc n)) {s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ}
  (hs : ∀ (γ : ℕ → Gal F) (o : ℕ → Ol p), (∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) → (s γ : UltraproductAlgebraicClosure p U) = ultraproductClass U o)

def PositiveHeckePart (χ : G →* ℤ_[p]ˣ) (e : ℕ) (s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ) (g : ℕ → Gal F) : UltraproductAlgebraicClosure p U :=
  (tt hL hU hP ha h0 hS hF N hNf χ e 1 g - tt hL hU hP ha h0 hS hF N hNf χ e 0 g) / ((s g : UltraproductAlgebraicClosure p U) - 1)

include hχ hs in
theorem phi_cl (c e : ℕ) : ∀ g ∈ BlockTraceLimitStatements.InverseFrobeniusSequences p c E₀ S, (s g : UltraproductAlgebraicClosure p U) ≠ 1 ∧ ∃ Ym : UltraproductAlgebraicClosure p U, ∀ i ≤ 1,
    tt hL hU hP ha h0 hS hF N hNf χ e i g = Ym + (s g : UltraproductAlgebraicClosure p U) ^ i * PositiveHeckePart hL hU hP ha h0 hS hF N hNf χ e s g := by
  rintro g ⟨w, P, φ, h, rfl⟩
  have hc := c_frob hL hU hχ hS w P φ fun n => ⟨(h n).1.1, (h n).2.1, (h n).2.2⟩
  have hs1 : (s φ⁻¹ : UltraproductAlgebraicClosure p U) ≠ 1 := by
    rw [s_eq hL hU χ s hs, hc]
    exact sq_ne hL hU hS hχ c w P (fun n => (φ n : G)) fun n => ⟨(h n).1.1, (h n).2.1, (h n).2.2, (h n).1.2.2.2⟩
  refine ⟨hs1, tt hL hU hP ha h0 hS hF N hNf χ e 0 φ⁻¹ - PositiveHeckePart hL hU hP ha h0 hS hF N hNf χ e s φ⁻¹, fun i hi => ?_⟩
  have hs2 : (s φ⁻¹ : UltraproductAlgebraicClosure p U) - 1 ≠ 0 := sub_ne_zero.2 hs1
  interval_cases i
  · simp
  · simp only [PositiveHeckePart, pow_one]
    field_simp
    ring

include hA hMf hNA haW hχ hMc hNc hs in
theorem positiveHeckePart_frobenius_inv (c e : ℕ) (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F) (f : B)
    (h : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n) ∧
      (f.1 n).map (integersInclusion E) = (Ideal.absNorm (w n).asIdeal : HeckeRingGLAwayS p a (S n)) ^ e * tv p a (S n) (w n) 1 true) :
    PositiveHeckePart hL hU hP ha h0 hS hF N hNf χ e s φ⁻¹ = y f := by
  have hw : Gd E₀ S w := fun n => ⟨(h n).1.1, (h n).1.2.1, (h n).1.2.2.1⟩
  have hc := c_frob hL hU hχ hS w P φ fun n => ⟨(h n).1.1, (h n).2.1, (h n).2.2.1⟩
  have hT : ∀ i : ℕ, i ≤ 2 * a + 1 → tt hL hU hP ha h0 hS hF N hNf χ e i φ⁻¹ =
      ((((residueCardClass hL hU w) ^ 2 : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) ^ i * ((residueCardClass hL hU w ^ (e : ℤ) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U)) *
        y (bP hP ha w hw) + ((residueCardClass hL hU w ^ ((e : ℤ) - a - 2 * j₀) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * y (bM hP ha h0 hS w hw) := by
    intro i hi
    unfold tt
    rw [Tj_indep_of_places hL hU hP ha h0 hS hF N hNf hA Mf hMf hNA haW i hi φ⁻¹ w hw P (fun n => (φ n : G)) fun n =>
      ⟨(h n).2.1, (h n).2.2.1, by simp⟩, MonoidHom.zpow_apply, hc]
    exact form hL hU hP ha h0 hS _ w hw rfl e i
  have hq2 : (((residueCardClass hL hU w : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U)) ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.2 (sq_ne hL hU hS hχ c w P (fun n => (φ n : G)) fun n =>
      ⟨(h n).1.1, (h n).2.1, (h n).2.2.1, (h n).1.2.2.2⟩)
  unfold PositiveHeckePart
  rw [hT 1 (by omega), hT 0 (by omega), s_eq hL hU χ s hs, hc,
    y_f hL hU hP ha hS hχ w hw P (fun n => (φ n : G)) (fun n => ⟨(h n).2.1, (h n).2.2.1⟩) e f (fun n => (h n).2.2.2)]
  simp only [Units.val_pow_eq_pow_val, pow_one, pow_zero, one_mul]
  field_simp
  ring
end ClassMapValue
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace PowerSumNonvanishing
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation TwistedTraceThreeTermRelation TraceIdentitiesInvariance IntegerInclusionInjective

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
  (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
  (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (hF : FrobAp) (N : ℕ → Fld) (hNf : ∀ n, FiniteDimensional ℚ (N n))
  {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) (Mc : ℕ → Fld) (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1)
  (hNc : ∀ n, Gal (N n) ≤ Gal (Mc n)) {s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ}
  (hs : ∀ (γ : ℕ → Gal F) (o : ℕ → Ol p), (∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) → (s γ : UltraproductAlgebraicClosure p U) = ultraproductClass U o)

theorem zk {K : Type} [Field K] (C : Kˣ) (m : ℕ) (z : ℤ) : ((C ^ m) ^ z : Kˣ) = (C ^ z) ^ m := by
  rw [← zpow_natCast, ← zpow_natCast (C ^ z), ← zpow_mul, ← zpow_mul, mul_comm]

theorem sum_mul_pow {K : Type} [Field K] (c : K) (u : Multiset K) (m : ℕ) :
    ((u.map (c * ·)).map (· ^ m)).sum = c ^ m * (u.map (· ^ m)).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun x _ => by simp [mul_pow]

theorem nz {K : Type} [Field K] (c : Kˣ) (u : Multiset K) (hu : (0 : K) ∉ u) : (0 : K) ∉ u.map ((c : K) * ·) := by
  intro hm
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 hm
  rcases mul_eq_zero.1 hx0 with h | h
  · exact c.ne_zero h
  · exact hu (h ▸ hx)

include hχ hMc hNc hs in
theorem pw (e : ℕ) (g : G) (hg : g ∈ Gal F) (q₀ : ℕ) (hq₀ : chO χ g = (q₀ : Ol p)) (h2 : 2 ≤ q₀) (Mp : ℕ → Fld)
    (hNp : ∀ n, Gal (N n) ≤ Gal (Mp n)) (u v : Multiset (UltraproductAlgebraicClosure p U)) (hu : u.card = a) (hv : v.card = a) (hu0 : 0 ∉ u)
    (hv0 : 0 ∉ v) (hpow : ∀ (m : ℕ) (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → G) (fp fm : B), 0 < m →
      (∀ n, w n ∉ S n ∧ cP (w n) ≠ w n ∧ UnitarySimilitudeShimura.SplitE E₀ (w n) ∧ UnitarySimilitudeShimura.SplitE E₀ (cP (w n)) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧
        IsFrob F (P n) (φ n) ∧ φ n * g ^ m ∈ Gal (Mp n)) →
      (∀ n, (fp.1 n).map (integersInclusion E) = tv p a (S n) (w n) 1 true) →
      (∀ n, (fm.1 n).map (integersInclusion E) = tv p a (S n) (cP (w n)) 1 false) →
      y fp = (u.map (· ^ m)).sum ∧ y fm = (v.map (· ^ m)).sum) :
    ∃ (g₀ : ℕ → Gal F) (u' v' : Multiset (UltraproductAlgebraicClosure p U)), u'.card = a ∧ v'.card = a ∧ 0 ∉ u' ∧ 0 ∉ v' ∧
      (∀ m : ℕ, 0 < m → (s g₀ : UltraproductAlgebraicClosure p U) ^ m ≠ 1) ∧ ∀ m : ℕ, 0 < m → ∀ i ≤ 1,
        tt hL hU hP ha h0 hS hF N hNf χ e i (g₀ ^ m) = (v'.map (· ^ m)).sum + (s g₀ : UltraproductAlgebraicClosure p U) ^ (i * m) * (u'.map (· ^ m)).sum := by
  let g₀ : ℕ → Gal F := fun _ => ⟨g, hg⟩
  have hC : ((cU hL hU χ g₀ : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) = clR hL hU (fun _ => (q₀ : Ol p)) := by
    rw [characterClass_val, ← clR_apply hL hU]; congr 1; funext n; exact hq₀
  refine ⟨g₀, u.map (((cU hL hU χ g₀ ^ (e : ℤ) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * ·),
    v.map (((cU hL hU χ g₀ ^ ((e : ℤ) - a - 2 * j₀) : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) * ·), by simp [hu], by simp [hv],
    nz _ u hu0, nz _ v hv0, fun m hm => ?_, fun m hm i hi => ?_⟩
  · rw [s_eq hL hU χ s hs, hC, ← map_pow, ← map_pow, ← map_one (clR hL hU), clR_apply, clR_apply]
    have h1 : 1 < q₀ ^ (2 * m) := Nat.one_lt_pow (by omega) (by omega)
    refine cl_ne hL hU _ _ (q₀ ^ (2 * m) - 1 + 1) fun n => ?_
    have e1 : ((((fun _ => (q₀ : Ol p)) ^ 2) ^ m) n - (1 : ℕ → Ol p) n : Ol p) = ((q₀ ^ (2 * m) - 1 : ℕ) : Ol p) := by
      simp only [Pi.pow_apply, Pi.one_apply]
      rw [Nat.cast_sub h1.le]; push_cast; ring
    rw [e1]
    refine norm_pow_lt_of_not_dvd _ _ fun hd => ?_
    have h3 := Nat.le_of_dvd (by omega) hd
    have h4 : q₀ ^ (2 * m) - 1 + 1 < p ^ (q₀ ^ (2 * m) - 1 + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    omega
  · have hgm : ∀ n, (((g₀ ^ m) n : Gal F) : G) = g ^ m := fun n => by simp [g₀]
    have hf := hpow m (wOf h0 hS hF N hNf (g₀ ^ m)) (POf h0 hS hF N hNf (g₀ ^ m)) (φOf h0 hS hF N hNf (g₀ ^ m))
      (bP hP ha _ (good_chosenPlaces h0 hS hF N hNf (g₀ ^ m))) (bM hP ha h0 hS _ (good_chosenPlaces h0 hS hF N hNf (g₀ ^ m))) hm
      (fun n => ⟨(sp h0 hS hF N hNf (g₀ ^ m) n).1, (sp h0 hS hF N hNf (g₀ ^ m) n).2.2.1,
        (sp h0 hS hF N hNf (g₀ ^ m) n).2.2.2.1, (sp h0 hS hF N hNf (g₀ ^ m) n).2.2.2.2.1,
        (sp h0 hS hF N hNf (g₀ ^ m) n).2.2.2.2.2.1, (sp h0 hS hF N hNf (g₀ ^ m) n).2.2.2.2.2.2.1,
        by rw [← hgm n]; exact hNp n (sp h0 hS hF N hNf (g₀ ^ m) n).2.2.2.2.2.2.2⟩)
      (fun n => by
        show (X _).map (integersInclusion E) = _
        rw [map_X, heckeVariable_one a ha])
      (fun n => by
        show (X _).map (integersInclusion E) = _
        rw [map_X, heckeVariable_one a ha])
    rw [tt_form hL hU hP ha h0 hS hF N hNf hχ Mc hMc hNc, hf.1, hf.2, map_pow, zk, zk, sum_mul_pow, sum_mul_pow,
      s_eq hL hU χ s hs, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    ring
end PowerSumNonvanishing
end IntegralDuality
end
end
