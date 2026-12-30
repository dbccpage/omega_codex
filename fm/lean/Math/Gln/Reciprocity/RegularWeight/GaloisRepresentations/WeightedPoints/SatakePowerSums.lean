import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelSatakeProduct
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.IntegralForm
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.LyingOver
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.SeparatePoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PowerSumLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.FrobeniusApproximation
import Gln.Reciprocity.RegularWeight.Algebra.Ultraproducts.LosLimit
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace RescaledHeckePolynomial
open HeckePolynomialMonicScaling SiegelSatakeProduct HeckeCompanionMatrixTrace IntegralSatakeForm

def rescaledHeckeCoeff {R : Type} [CommRing R] (q : R) (t : ℕ → R) (i : ℕ) : R := q ^ (i * (i - 1) / 2) * t i

theorem heckePolynomial_eq_rescale {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) : UnitarySimilitudeShimura.hpoly N q t = UnitarySimilitudeShimura.hpoly N 1 (rescaledHeckeCoeff (q : R) t) := by
  unfold UnitarySimilitudeShimura.hpoly
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rescaledHeckeCoeff, mul_assoc]

def psm {R : Type} [CommRing R] (N k : ℕ) (q : R) (t : ℕ → R) : R := (companionMatrix₂ N (UnitarySimilitudeShimura.hpoly N 1 (rescaledHeckeCoeff q t)) ^ k).trace

theorem map_powerSumRoots {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N k : ℕ) (q : A) (t : ℕ → A) :
    f (psm N k q t) = psm N k (f q) (fun i => f (t i)) := by
  unfold psm
  rw [map_trace_companion_heckePolynomial_pow]
  congr 4
  funext i
  simp [rescaledHeckeCoeff]

theorem powerSumRoots_natCast_eq_trace {R : Type} [CommRing R] (N k q : ℕ) (t : ℕ → R) :
    psm N k (q : R) t = (companionMatrix₂ N (UnitarySimilitudeShimura.hpoly N q t) ^ k).trace := by
  unfold psm; rw [← heckePolynomial_eq_rescale]

theorem powerSumRoots_congr {R : Type} [CommRing R] (N k : ℕ) (q : R) (t t' : ℕ → R) (h : ∀ i ≤ N, t i = t' i) :
    psm N k q t = psm N k q t' := by
  unfold psm
  rw [hpoly_congr N 1 (rescaledHeckeCoeff q t) (rescaledHeckeCoeff q t') fun i hi => by simp [rescaledHeckeCoeff, h i hi]]

theorem powerSum_sv_eq_add {R : Type} [CommRing R] {q : ℕ} (u : Rˣ) (hu : (q : R) = u) (m k : ℕ) (j : ℤ) (tp tm : ℕ → R)
    (hp0 : tp 0 = 1) (hm0 : tm 0 = 1) :
    psm (2 * m) k (q : R) (sv u m j tp tm) =
      cu u (((m : ℤ) + j) * k) * psm m k (q : R) tp + cu u (-j * k) * psm m k (q : R) tm := by
  rw [powerSumRoots_natCast_eq_trace, powerSumRoots_natCast_eq_trace, powerSumRoots_natCast_eq_trace, hpoly_mul u hu m j]
  nontriviality R
  obtain ⟨h1, h1d⟩ := hpoly_monic m q (fun a => cu u ((m : ℤ) + j) ^ a * tp a) (by simp [hp0])
  obtain ⟨h2, h2d⟩ := hpoly_monic m q (fun b => cu u (-j) ^ b * tm b) (by simp [hm0])
  obtain ⟨h3, h3d⟩ := hpoly_monic m q _ hp0
  obtain ⟨h4, h4d⟩ := hpoly_monic m q _ hm0
  rw [BlockPowerTrace.tr_prod m _ _ _ _ (cu u ((m : ℤ) + j)) (cu u (-j)) h1 h1d h2 h2d h3 h3d h4 h4d
    (coeff_scale m _ _ _) (coeff_scale m _ _ _) k, unitZPow_pow, unitZPow_pow]

theorem sv_two_mul_eq_mul {R : Type} [CommRing R] (u : Rˣ) (m : ℕ) (j : ℤ) (tp tm : ℕ → R) :
    sv u m j tp tm (2 * m) = tp m * tm m := by
  unfold sv
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.2 (by omega)),
    Finset.sum_eq_single_of_mem m (Finset.mem_range.2 (by omega)), if_pos (by omega)]
  · have h := unitZPow_mul u (j * (m : ℕ)) (-(j * (m : ℕ)))
    rw [add_neg_cancel] at h
    have h0 : cu u 0 = 1 := by simp [cu]
    rw [Nat.sub_self, mul_zero, Nat.cast_zero, h0]
    linear_combination (tp m * tm m) * (h.trans h0)
  · intro b hb hb'; rw [if_neg (by omega)]
  · intro a ha ha'
    have := Finset.mem_range.1 ha
    exact Finset.sum_eq_zero fun b hb => by
      have := Finset.mem_range.1 hb
      rw [if_neg (by omega)]

theorem roots_ex {K : Type} [Field K] [IsAlgClosed K] (a : ℕ) (q : K) (t : ℕ → K) (h0 : t 0 = 1) (hq : q ≠ 0)
    (ht : t a ≠ 0) : ∃ u : Multiset K, u.card = a ∧ 0 ∉ u ∧ ∀ k, psm a k q t = (u.map (· ^ k)).sum := by
  classical
  obtain ⟨hm, hd⟩ := hpoly_monic a 1 (rescaledHeckeCoeff q t) (by simp [rescaledHeckeCoeff, h0])
  set P := UnitarySimilitudeShimura.hpoly a 1 (rescaledHeckeCoeff q t) with hP
  have hc : P.roots.card = a := by rw [← hd]; exact IsAlgClosed.card_roots_eq_natDegree
  have hs : P = (P.roots.map fun x => X - C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hm
  refine ⟨P.roots, hc, fun h => ?_, fun k => ?_⟩
  · have h1 := (mem_roots hm.ne_zero).1 h
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero] at h1
    have h2 := UnitarySimilitudeShimura.Cg.hpoly_coeff a 1 (rescaledHeckeCoeff q t) le_rfl
    rw [Nat.sub_self, ← hP, h1] at h2
    simp [rescaledHeckeCoeff, hq, ht] at h2
  · obtain ⟨l, hl⟩ := Quotient.exists_rep P.roots
    have hl' : (l : Multiset K) = P.roots := hl
    have hlen : l.length = a := by rw [← hc, ← hl', Multiset.coe_card]
    subst hlen
    have hf : P.roots = Multiset.map l.get Finset.univ.val := by
      rw [← hl', Fin.univ_val_map, List.ofFn_get]
    unfold psm
    rw [← hP, TracePowerScaling.tr_pow_scale (companionMatrix₂ l.length P) (Matrix.diagonal l.get) 1 rfl (fun i => by
      rw [one_pow, one_mul, CompanionCharpolyMonic.charpoly_companionMatrix _ _ hm hd, Matrix.charpoly_diagonal]
      conv_lhs => rw [hs, hf, Multiset.map_map]
      rfl) k, one_pow, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal, hf, Multiset.map_map]
    rfl

theorem solve {K : Type} [Field K] (Z : Kˣ) (a j : ℤ) (A B A' B' : K) (hZ : Z ^ 2 ≠ 1)
    (h1 : cu Z (a + j) * A + cu Z (-j) * B = cu Z (a + j) * A' + cu Z (-j) * B')
    (h2 : cu Z (a + (j + 1)) * A + cu Z (-(j + 1)) * B = cu Z (a + (j + 1)) * A' + cu Z (-(j + 1)) * B') :
    A = A' ∧ B = B' := by
  have e1 : cu Z (a + (j + 1)) = cu Z (a + j) * Z := by simp only [cu, ← add_assoc, zpow_add_one, Units.val_mul]
  have e2 : cu Z (-j) = cu Z (-(j + 1)) * Z := by
    simp only [cu, ← Units.val_mul, ← zpow_add_one]; congr 2; ring
  have hz : (Z : K) ^ 2 - 1 ≠ 0 := fun h => hZ (Units.ext (by simpa using sub_eq_zero.1 h))
  have n1 : cu Z (a + j) ≠ 0 := Units.ne_zero _
  have n2 : cu Z (-j) ≠ 0 := Units.ne_zero _
  have hA : cu Z (a + j) * ((Z : K) ^ 2 - 1) * (A - A') = 0 := by
    rw [e1] at h2; rw [e2] at h1
    linear_combination (Z : K) * h2 - h1
  have hA' : A = A' := sub_eq_zero.1 ((mul_eq_zero.1 hA).resolve_left (mul_ne_zero n1 hz))
  refine ⟨hA', ?_⟩
  rw [hA'] at h1
  exact mul_left_cancel₀ n2 (add_left_cancel h1)

end RescaledHeckePolynomial
end WeightedShifting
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
namespace WeightedShifting
namespace FrobeniusCharpolyRelation
open RescaledHeckePolynomial HeckeCompanionMatrixTrace
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N : ℕ}
  {S : Finset (Pl F)}

def IsGoodPlaceWithFrobenius (E₀ : Fld) (S : Finset (Pl F)) (w : Pl F) (φ : G) : Prop :=
  w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ ∃ P : Ideal Zb, TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ

theorem chp (Y : GPt p ι E₀ N S) {w : Pl F} {φ : G} (h : IsGoodPlaceWithFrobenius E₀ S w φ) :
    (Y.r φ⁻¹).val.charpoly = UnitarySimilitudeShimura.hpoly N (Ideal.absNorm w.asIdeal) (fun i => eval Y.b (tu p N S w i)) := by
  obtain ⟨hw, hcw, hs, P, hP, hφ⟩ := h
  set f : Ol p →+* ℂ := ι.toRingHom.comp (algebraMap (Ol p) (Ql p)) with hf
  have hinj : Function.Injective f := ι.injective.comp Subtype.val_injective
  apply Polynomial.map_injective f hinj
  have hF := (Y.at'.2.2 w ⟨P, hP.1, hP.2.symm⟩ (by simpa using hw) hs).2 φ hφ
  have hcard : (Y.lam w).card = N := (Y.ev (⟨w, hw, hcw⟩, 0)).1
  have ht : ∀ i ≤ N, (f ∘ fun i => eval Y.b (tu p N S w i)) i = UnitaryTraceFormula.ev w N i (Y.lam w) := by
    intro i hi
    simp only [Function.comp_apply, tu]
    by_cases h0 : i = 0
    · subst h0; simp [UnitaryTraceFormula.ev, Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [if_neg h0, dif_pos ⟨hw, hcw, hi⟩]
      have := (Y.ev (⟨w, hw, hcw⟩, ⟨i, by omega⟩)).2
      rw [eval_X]
      exact this
  rw [UnitarySimilitudeShimura.CC.hpoly_map, ← GaloisTraceResidueCardinality.residueCard_eq_absNorm₃, ← UnitaryTraceFormula.HeckePolynomialLimits.HP_eq w hcard ht, ← hF, hf, ← Polynomial.map_map,
    ← Matrix.charpoly_map]
  rfl

theorem unitaryHeckeOperator_zero (w : Pl F) : tu p N S w 0 = 1 := by simp [tu]

theorem eval_powerSumRoots_eq_trace_frobenius (Y : GPt p ι E₀ N S) {w : Pl F} {φ : G} (h : IsGoodPlaceWithFrobenius E₀ S w φ) (k : ℕ) :
    eval Y.b (psm N k (Ideal.absNorm w.asIdeal : HeckeRingUnitaryAwayS p N S) (tu p N S w)) = ((Y.r φ⁻¹).val ^ k).trace := by
  rw [map_powerSumRoots, map_natCast, powerSumRoots_natCast_eq_trace]
  obtain ⟨hm, hd⟩ := HeckePolynomialMonicScaling.hpoly_monic N (Ideal.absNorm w.asIdeal) (fun i => eval Y.b (tu p N S w i))
    (by simp [unitaryHeckeOperator_zero])
  rw [TracePowerScaling.tr_pow_scale _ (Y.r φ⁻¹).val 1 rfl (fun i => by
    rw [one_pow, one_mul, CompanionCharpolyMonic.charpoly_companionMatrix _ _ hm hd, chp Y h]) k, one_pow, one_mul]

theorem ev_one (hN : 0 < N) (Y : GPt p ι E₀ N S) {w : Pl F} {φ : G} (h : IsGoodPlaceWithFrobenius E₀ S w φ) :
    eval Y.b (tu p N S w 1) = (Y.r φ⁻¹).val.trace := by
  obtain ⟨hw, hcw, hs, P, hP, hφ⟩ := h
  have hb := EsymmTraceFormula.trB Y hN ⟨hw, hcw⟩ ⟨1, by omega⟩ rfl hs hP hφ
  rw [TraceCongruenceModPrimePower.trace_gen] at hb
  simp only [tu]
  rw [if_neg one_ne_zero, dif_pos ⟨hw, hcw, by omega⟩, eval_X]
  exact Subtype.ext hb

theorem ev_top (Y : GPt p ι E₀ N S) {w : Pl F} {φ : G} (h : IsGoodPlaceWithFrobenius E₀ S w φ) :
    eval Y.b ((Ideal.absNorm w.asIdeal : HeckeRingUnitaryAwayS p N S) ^ (N * (N - 1) / 2) * tu p N S w N) = (Y.r φ⁻¹).val.det := by
  have h2 := UnitarySimilitudeShimura.Cg.hpoly_coeff N (Ideal.absNorm w.asIdeal) (fun i => eval Y.b (tu p N S w i)) le_rfl
  rw [Nat.sub_self, ← chp Y h] at h2
  rw [Matrix.det_eq_sign_charpoly_coeff, h2, Fintype.card_fin, map_mul, map_pow, map_natCast, ← mul_assoc, ← mul_assoc,
    ← mul_pow]
  simp

theorem red_eq {K : ℕ} {r : Rep N (Ol p)} (hr : IsHom (Gal F) r) {φ g : G} (hφ : φ ∈ Gal F) (hg : g ∈ Gal F)
    (hc : ∀ a b, (p : Ol p) ^ K ∣ ((r (φ * g)).val a b - (1 : Matrix (Fin N) (Fin N) (Ol p)) a b)) :
    (r φ⁻¹).val.map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K})) =
      (r g).val.map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K})) := by
  have e : r g = r φ⁻¹ * r (φ * g) := by rw [← hr _ (inv_mem hφ) _ (mul_mem hφ hg), inv_mul_cancel_left]
  have h1 : (r (φ * g)).val.map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K})) =
      (1 : Matrix (Fin N) (Fin N) (Ol p)).map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ K})) := by
    ext a b
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hc a b))
  rw [e, Units.val_mul, Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _), mul_one]

theorem hom_pow {r : Rep N (Ol p)} (hr : IsHom (Gal F) r) {g : G} (hg : g ∈ Gal F) (m : ℕ) : r (g ^ m) = r g ^ m := by
  induction m with
  | zero => simpa using GaloisRepTrivialModPrimePower.rep_one hr
  | succ m ih => rw [pow_succ, hr _ (pow_mem hg m) _ hg, ih, pow_succ]

def Rel {J : Type} (Y : J → GPt p ι E₀ N S) (k : ℕ) (M : Fld) : Prop := ∀ g ∈ Gal F, ∀ (w₀ w : Pl F) (φ₀ φ : G),
  IsGoodPlaceWithFrobenius E₀ S w₀ φ₀ → IsGoodPlaceWithFrobenius E₀ S w φ → φ₀ * g ∈ Gal M →
  (∀ m : ℕ, φ * g ^ m ∈ Gal M → tu p N S w 1 - psm N m (Ideal.absNorm w₀.asIdeal : HeckeRingUnitaryAwayS p N S) (tu p N S w₀) ∈
    galoisPointVanishingIdeal p ι Y ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p N S) ^ k}) ∧
  (φ * g⁻¹ ∈ Gal M → ((Ideal.absNorm w₀.asIdeal : HeckeRingUnitaryAwayS p N S) ^ (N * (N - 1) / 2) * tu p N S w₀ N) *
    ((Ideal.absNorm w.asIdeal : HeckeRingUnitaryAwayS p N S) ^ (N * (N - 1) / 2) * tu p N S w N) - 1 ∈
    galoisPointVanishingIdeal p ι Y ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p N S) ^ k})

theorem frobenius_mem_gal₂ {w : Pl F} {φ : G} (h : IsGoodPlaceWithFrobenius E₀ S w φ) : φ ∈ Gal F := by
  obtain ⟨-, -, -, P, -, hφ⟩ := h
  exact hφ.1

theorem rel_ex (hN : 0 < N) {J : Type} [Fintype J] (Y : J → GPt p ι E₀ N S) (k : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ Rel Y k M := by
  obtain ⟨c, hc⟩ := SeparatingPolynomials.lift (p := p) (fun j => (Y j).b)
  obtain ⟨M, hM, hMr⟩ := GaloisRepTrivialModPrimePower.exM (p := p) F (fun j => (Y j).r) (fun j => (Y j).at'.1) (k + c)
  refine ⟨M, hM, fun g hg w₀ w φ₀ φ h₀ h hφ₀ => ⟨fun m hφ => hc k _ fun j => ?_, fun hφ => hc k _ fun j => ?_⟩⟩
  · have hr := (Y j).at'.1.1
    have e0 := red_eq hr (frobenius_mem_gal₂ h₀) hg (hMr _ (mul_mem (frobenius_mem_gal₂ h₀) hg) hφ₀ j)
    have e1 := red_eq hr (frobenius_mem_gal₂ h) (pow_mem hg m) (hMr _ (mul_mem (frobenius_mem_gal₂ h) (pow_mem hg m)) hφ j)
    rw [map_sub, ev_one hN _ h, eval_powerSumRoots_eq_trace_frobenius _ h₀, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← trace_map, ← trace_map,
      e1, Matrix.map_pow, e0, hom_pow hr hg, Units.val_pow_eq_pow_val, Matrix.map_pow]
  · have hr := (Y j).at'.1.1
    have e0 := red_eq hr (frobenius_mem_gal₂ h₀) hg (hMr _ (mul_mem (frobenius_mem_gal₂ h₀) hg) hφ₀ j)
    have e1 := red_eq hr (frobenius_mem_gal₂ h) (inv_mem hg) (hMr _ (mul_mem (frobenius_mem_gal₂ h) (inv_mem hg)) hφ j)
    have e2 : ((Y j).r g).val * ((Y j).r g⁻¹).val = 1 := by
      rw [← Units.val_mul, ← hr _ hg _ (inv_mem hg), mul_inv_cancel, GaloisRepTrivialModPrimePower.rep_one hr, Units.val_one]
    rw [map_sub, map_mul, ev_top _ h₀, ev_top _ h, map_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul,
      RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, e0, e1, ← Matrix.det_mul,
      ← Matrix.map_mul, e2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one, map_one]

theorem rel_mono {J : Type} {Y : J → GPt p ι E₀ N S} {k : ℕ} {M M' : Fld} (h : Gal M' ≤ Gal M) (hR : Rel Y k M) :
    Rel Y k M' := fun g hg w₀ w φ₀ φ h₀ h₁ hφ₀ =>
  ⟨fun m hφ => (hR g hg w₀ w φ₀ φ h₀ h₁ (h hφ₀)).1 m (h hφ), fun hφ => (hR g hg w₀ w φ₀ φ h₀ h₁ (h hφ₀)).2 (h hφ)⟩

end FrobeniusCharpolyRelation
end WeightedShifting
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
namespace WeightedShifting
namespace SatakePowerSums
open RescaledHeckePolynomial HeckePolynomialMonicScaling SiegelSatakeProduct IntegralSatakeForm IntegralDuality.SatakeImageFirstHeckeOperator
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {a : ℕ} {S : Finset (Pl F)}

def qT (p : ℕ) [Fact p.Prime] (a : ℕ) (S : Finset (Pl F)) (w : Pl F) : (HeckeRingGLAwayS p a S)ˣ :=
  Units.map (C : Ol p →+* HeckeRingGLAwayS p a S).toMonoidHom (qu p w)

theorem cu_qT_eq_C_zpow (w : Pl F) (e : ℤ) : cu (qT p a S w) e = C ((qu p w ^ e : (Ol p)ˣ) : Ol p) := by
  unfold cu qT; rw [← map_zpow]; rfl

theorem twist_heckeVariable₃ (j : ℤ) (w : Pl F) (i : ℕ) (b : Bool) :
    tw p a S j (tv p a S w i b) = cu (qT p a S w) (if b then j * (i : ℕ) else -(j * (i : ℕ))) * tv p a S w i b := by
  unfold tv
  split_ifs with h0 hb h1 hb hb
  · subst h0; simp [cu]
  · subst h0; simp [cu]
  · rw [tw, aeval_X, cu_qT_eq_C_zpow]; simp [hb]
  · rw [tw, aeval_X, cu_qT_eq_C_zpow]; simp [hb]
  · simp
  · simp

theorem satake_unitaryHeckeOperator (j : ℤ) {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w) (i : ℕ) (hi : i ≤ 2 * a) :
    siegelSatake p a S j (tu p (2 * a) S w i) =
      sv (qT p a S w) a j (fun i => tv p a S w i true) (fun i => tv p a S (cP w) i false) i := by
  by_cases h0 : i = 0
  · subst h0
    rw [sv_zero_eq_one _ _ _ _ _ (heckeVariable_zero _ _ _ _) (heckeVariable_zero _ _ _ _)]; simp [tu]
  unfold tu
  rw [if_neg h0, dif_pos ⟨hw, hc, hi⟩, siegelSatake, AlgHom.comp_apply, aeval_X]
  unfold sv
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · have hq : qT p a S (cP w) = qT p a S w := by unfold qT; rw [qu_conjugatePlace]
    rw [map_mul, map_mul, twist_heckeVariable₃, twist_heckeVariable₃, hq, cu_qT_eq_C_zpow w ((x * (a - y) : ℕ) : ℤ), zpow_natCast, Units.val_pow_eq_pow_val]
    simp only [if_true, Bool.false_eq_true, if_false]
    congr 2
    exact (tw p a S j).commutes _
  · exact map_zero _

theorem satake_powerSumRoots (j : ℤ) {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w)
    (hq : (qu p w : Ol p) = (Ideal.absNorm w.asIdeal : Ol p)) (m : ℕ) :
    siegelSatake p a S j (psm (2 * a) m (Ideal.absNorm w.asIdeal : HeckeRingUnitaryAwayS p (2 * a) S) (tu p (2 * a) S w)) =
      C ((qu p w ^ (((a : ℤ) + j) * m) : (Ol p)ˣ) : Ol p) *
        psm a m (C ((qu p w ^ (1 : ℤ) : (Ol p)ˣ) : Ol p)) (fun i => tv p a S w i true) +
      C ((qu p w ^ (-j * m) : (Ol p)ˣ) : Ol p) *
        psm a m (C ((qu p w ^ (1 : ℤ) : (Ol p)ˣ) : Ol p)) (fun i => tv p a S (cP w) i false) := by
  have e := map_powerSumRoots (siegelSatake p a S j).toRingHom (2 * a) m (Ideal.absNorm w.asIdeal : HeckeRingUnitaryAwayS p (2 * a) S) (tu p (2 * a) S w)
  have hq' : (Ideal.absNorm w.asIdeal : HeckeRingGLAwayS p a S) = C ((qu p w ^ (1 : ℤ) : (Ol p)ˣ) : Ol p) := by
    rw [zpow_one, hq, map_natCast]
  rw [map_natCast, powerSumRoots_congr _ _ _ (fun i => (siegelSatake p a S j).toRingHom (tu p (2 * a) S w i)) _
      (fun i hi => satake_unitaryHeckeOperator j hw hc i hi),
    powerSum_sv_eq_add (qT p a S w) (by rw [hq', zpow_one]; rfl) a m j _ _ (heckeVariable_zero _ _ _ _) (heckeVariable_zero _ _ _ _), cu_qT_eq_C_zpow, cu_qT_eq_C_zpow, hq'] at e
  exact e

theorem sat_top (j : ℤ) {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w)
    (hq : (qu p w : Ol p) = (Ideal.absNorm w.asIdeal : Ol p)) (e : ℕ) :
    siegelSatake p a S j ((Ideal.absNorm w.asIdeal : HeckeRingUnitaryAwayS p (2 * a) S) ^ e * tu p (2 * a) S w (2 * a)) =
      C ((qu p w ^ (1 : ℤ) : (Ol p)ˣ) : Ol p) ^ e * (tv p a S w a true * tv p a S (cP w) a false) := by
  rw [map_mul, map_pow, map_natCast, satake_unitaryHeckeOperator j hw hc _ le_rfl, sv_two_mul_eq_mul, zpow_one, hq, map_natCast]

end SatakePowerSums
end WeightedShifting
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
namespace WeightedShifting
namespace SequenceEvaluationRelations
open RescaledHeckePolynomial FrobeniusCharpolyRelation SatakePowerSums HeckePolynomialMonicScaling IntegralDuality.IntegralUnitClassValue IntegralDuality.SatakeImageFirstHeckeOperator IntegralDuality.UnitValueAevalHom
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]
  {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a W : ℕ} {j₀ : ℤ} {S : ℕ → Finset (Pl F)} {E : Cf p} {k : ℕ → ℕ}
  {J : ℕ → ℤ → Type} [∀ n j, Fintype (J n j)] {Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n)}
  {B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}

def evB (B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))) (n : ℕ) : B →+* HeckeRingGLAwayS p a (S n) :=
  (MvPolynomial.map (integersInclusion E)).comp ((Pi.evalRingHom _ n).comp B.subtype)

theorem evalSequence_apply (n : ℕ) (f : B) : evB B n f = (f.1 n).map (integersInclusion E) := rfl

def tvB (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (w : ℕ → Pl F) (hw : Gd E₀ S w) (b : Bool) (i : ℕ) : B :=
  if h0 : i = 0 then 1 else if h : i ≤ a then
    ⟨fun n => X (⟨w n, (hw n).1, (hw n).2.1⟩, ⟨i, by omega⟩, b), hP.var _ fun n => ⟨(hw n).2.2, h0⟩⟩ else 0

theorem heckeVariableSequence_zero (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (w : ℕ → Pl F) (hw : Gd E₀ S w) (b : Bool) : tvB hP w hw b 0 = 1 := by
  simp [tvB]

theorem eval_heckeVariableSequence (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (w : ℕ → Pl F) (hw : Gd E₀ S w) (b : Bool) (i n : ℕ) :
    evB B n (tvB hP w hw b i) = tv p a (S n) (w n) i b := by
  unfold tvB tv
  by_cases h0 : i = 0
  · rw [dif_pos h0, if_pos h0, map_one]
  · rw [dif_neg h0, if_neg h0]
    by_cases h : i ≤ a
    · rw [dif_pos h, dif_pos ⟨(hw n).1, (hw n).2.1, h⟩, evalSequence_apply, map_X]
    · rw [dif_neg h, dif_neg (fun h' => h h'.2.2), map_zero]

def quPowerSequence (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (w : ℕ → Pl F) (e : ℤ) : B := cB hP fun n => quZpowInIntegers E (w n) e

theorem eval_quPowerSequence (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (w : ℕ → Pl F) (e : ℤ) (n : ℕ) :
    evB B n (quPowerSequence hP w e) = C ((qu p (w n) ^ e : (Ol p)ˣ) : Ol p) := by
  rw [evalSequence_apply]; simp only [quPowerSequence, cB, map_C, integersInclusion_quE]

theorem point_quPowerSequence (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (w : ℕ → Pl F) (e : ℤ) :
    y (quPowerSequence hP w e) = cu (residueCardClass hL hU w) e := by
  simp only [quPowerSequence, cu, y_cB_eq_clsU, integersInclusion_quE, residueCardClass, ← map_zpow, coe_uK_eq_clsU]
  rfl

theorem kill (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (j : ℤ) (hj : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1)) (f : B)
    (t : ∀ n, HeckeRingUnitaryAwayS p (2 * a) (S n)) (ht : ∀ n, t n ∈ galoisPointVanishingIdeal p ι (Xf n j) ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ k n})
    (hf : ∀ n, evB B n f = siegelSatake p a (S n) j (t n)) : y f = 0 := by
  refine hP.eqZeroOfEventuallyMem f (Filter.Eventually.of_forall fun n => ?_)
  rw [← evalSequence_apply, hf]
  have hm := Ideal.mem_map_of_mem (siegelSatake p a (S n) j) (ht n)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at hm
  exact (sup_le_sup_right (le_iSup₂_of_le (f := fun (j : ℤ) (_ : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1)) =>
    (galoisPointVanishingIdeal p ι (Xf n j)).map (siegelSatake p a (S n) j)) j hj le_rfl) _) hm

theorem goodSequence_conjPlace (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) {w : ℕ → Pl F} (hw : Gd E₀ S w) : Gd E₀ S fun n => cP (w n) :=
  fun n => ⟨conjugatePlace_notMem (hS n).1 (hw n).1, conjugatePlace_conjugatePlace_ne (hw n).2.1, splitE_conjugatePlace h0 (hw n).2.2⟩

theorem powerSum_relation_heckeSequence (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y) (ha : 0 < a)
    (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (j : ℤ) (hj : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1))
    (w₀ w : ℕ → Pl F) (hw₀ : Gd E₀ S w₀) (hw : Gd E₀ S w) (m : ℕ)
    (hq : ∀ n, (qu p (w₀ n) : Ol p) = (Ideal.absNorm (w₀ n).asIdeal : Ol p))
    (ht : ∀ n, tu p (2 * a) (S n) (w n) 1 - psm (2 * a) m (Ideal.absNorm (w₀ n).asIdeal : HeckeRingUnitaryAwayS p (2 * a) (S n))
      (tu p (2 * a) (S n) (w₀ n)) ∈ galoisPointVanishingIdeal p ι (Xf n j) ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ k n}) :
    SatakeHeckeValue hL hU hP ha h0 hS w hw j =
      cu (residueCardClass hL hU w₀) (((a : ℤ) + j) * m) * psm a m (cu (residueCardClass hL hU w₀) 1) (fun i => y (tvB hP w₀ hw₀ true i)) +
      cu (residueCardClass hL hU w₀) (-j * m) * psm a m (cu (residueCardClass hL hU w₀) 1) (fun i => y (tvB hP _ (goodSequence_conjPlace h0 hS hw₀) false i)) := by
  have h := kill hP j hj (sg hP ha h0 hS w hw j -
    (quPowerSequence hP w₀ (((a : ℤ) + j) * m) * psm a m (quPowerSequence hP w₀ 1) (tvB hP w₀ hw₀ true) +
      quPowerSequence hP w₀ (-j * m) * psm a m (quPowerSequence hP w₀ 1) (tvB hP _ (goodSequence_conjPlace h0 hS hw₀) false))) _ ht (fun n => by
    rw [map_sub, map_sub, evalSequence_apply, sg_map_eq_satake, satake_powerSumRoots j (hw₀ n).1 (hw₀ n).2.1 (hq n), map_add, map_mul, map_mul,
      map_powerSumRoots, map_powerSumRoots]
    simp only [eval_quPowerSequence, eval_heckeVariableSequence])
  rw [map_sub, y_sg_eq_satakeHeckeValue hL hU, map_add, map_mul, map_mul, map_powerSumRoots, map_powerSumRoots] at h
  simp only [point_quPowerSequence hL hU] at h
  exact sub_eq_zero.1 h

theorem topCoeff_heckeSequence_ne_zero (hP : SequencePointHypothesis U E₀ W j₀ k Xf B y)
    (h0 : UnitarySimilitudeShimura.Base F E₀) (hS : ∀ n, OkS p (S n)) (j : ℤ) (hj : j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1))
    (w₀ w : ℕ → Pl F) (hw₀ : Gd E₀ S w₀) (hw : Gd E₀ S w) (e : ℕ)
    (hq₀ : ∀ n, (qu p (w₀ n) : Ol p) = (Ideal.absNorm (w₀ n).asIdeal : Ol p))
    (hq : ∀ n, (qu p (w n) : Ol p) = (Ideal.absNorm (w n).asIdeal : Ol p))
    (ht : ∀ n, ((Ideal.absNorm (w₀ n).asIdeal : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ e * tu p (2 * a) (S n) (w₀ n) (2 * a)) *
      ((Ideal.absNorm (w n).asIdeal : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ e * tu p (2 * a) (S n) (w n) (2 * a)) - 1 ∈
      galoisPointVanishingIdeal p ι (Xf n j) ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * a) (S n)) ^ k n}) :
    y (tvB hP w₀ hw₀ true a) ≠ 0 ∧ y (tvB hP _ (goodSequence_conjPlace h0 hS hw₀) false a) ≠ 0 := by
  have h := kill hP j hj ((quPowerSequence hP w₀ 1 ^ e * (tvB hP w₀ hw₀ true a * tvB hP _ (goodSequence_conjPlace h0 hS hw₀) false a)) *
    (quPowerSequence hP w 1 ^ e * (tvB hP w hw true a * tvB hP _ (goodSequence_conjPlace h0 hS hw) false a)) - 1) _ ht (fun n => by
    rw [map_sub, map_sub, map_mul (siegelSatake p a (S n) j), sat_top j (hw₀ n).1 (hw₀ n).2.1 (hq₀ n),
      sat_top j (hw n).1 (hw n).2.1 (hq n)]
    simp only [map_mul, map_pow, map_one, eval_quPowerSequence, eval_heckeVariableSequence])
  simp only [map_sub, map_mul, map_one] at h
  constructor <;> intro h' <;> simp [h'] at h

end SequenceEvaluationRelations
end WeightedShifting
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
namespace WeightedShifting
namespace SatakeTracePowerIdentity
open RescaledHeckePolynomial FrobeniusCharpolyRelation SequenceEvaluationRelations HeckePolynomialMonicScaling IntegralDuality.IntegralUnitClassValue IntegralDuality.SatakeImageFirstHeckeOperator IntegralDuality.UnitValueAevalHom IntegralDuality.CharacterClassAtFrobenius
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime]

theorem q_eq (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ)
    {S : ℕ → Finset (Pl F)} (hS : ∀ n, OkS p (S n)) (Mc : ℕ → Fld) (hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1)
    (γ : ℕ → Gal F) (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → G)
    (h : ∀ n, w n ∉ S n ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n) ∧ φ n * (γ n : G) ∈ Gal (Mc n)) :
    residueCardClass hL hU w = cU hL hU χ γ := by
  let φ' : ℕ → Gal F := fun n => ⟨φ n, (h n).2.2.1.1⟩
  have h1 : cU hL hU χ (φ' * γ) = 1 := c_one hL hU χ Mc hMc _ fun n => (h n).2.2.2
  have h2 := c_frob hL hU hχ hS w P φ' fun n => ⟨(h n).1, (h n).2.1, (h n).2.2.1⟩
  rw [map_mul] at h1
  rw [← h2, map_inv]
  exact (eq_inv_of_mul_eq_one_right h1).symm

theorem c_ne (hL : LosUniformVanishing) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (χ : G →* ℤ_[p]ˣ) (g : Gal F) (hg : χ g ≠ 1) :
    cU hL hU χ (fun _ => g) ≠ 1 := by
  intro e
  have e1 : ultraproductClass U (fun _ => chO χ (g : G)) = ultraproductClass U (1 : ℕ → Ol p) := by
    rw [← characterClass_val hL hU χ (fun _ => g), e, Units.val_one, ← clR_apply hL hU, map_one]
  have hx : ((chO χ (g : G) - 1 : Ol p) : Ql p) ≠ 0 := by
    intro h
    have h1 : chO χ (g : G) = 1 := sub_eq_zero.1 (Subtype.ext h)
    have h2 := congrArg (fun x : Ol p => (x : Ql p)) h1
    simp only [chO, coe_zo_eq_algebraMap] at h2
    have h3 : (((χ g : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 :=
      (algebraMap ℚ_[p] (Ql p)).injective (by rw [h2, map_one]; rfl)
    exact hg (Units.ext (Subtype.ext h3))
  have hp : ‖(p : Ql p)‖ < 1 := by
    rw [norm_prime_Ql]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) hp
  exact cl_ne hL hU _ _ K (fun n => hK) e1

theorem main : LimitPowerSums.PowerIdentityLimitInfiniteOrder := by
  intro a W F _ _ p _ ι E₀ χ j₀ S U _ E k J _ Xf B y ha haW h0 hχ hS hU hP g hg hinf
  have hL := IntegralDuality.losUniformVanishing_holds
  have hN : 0 < 2 * a := by omega
  choose M₀ hM₀ hR₀ using fun n => rel_ex hN (Xf n j₀) (k n)
  choose M₁ hM₁ hR₁ using fun n => rel_ex hN (Xf n (j₀ + 1)) (k n)
  choose Mc hMc hχc using hχ.lc
  let Mp : ℕ → Fld := fun n => (M₀ n ⊔ M₁ n) ⊔ Mc n
  have hMp : ∀ n, FiniteDimensional ℚ (Mp n) := fun n => by
    haveI := hM₀ n; haveI := hM₁ n; haveI := hMc n
    exact IntermediateField.finiteDimensional_sup _ _
  have hl₀ : ∀ n, Gal (Mp n) ≤ Gal (M₀ n) := fun n => Gal_sup_le_left.trans Gal_sup_le_left
  have hl₁ : ∀ n, Gal (Mp n) ≤ Gal (M₁ n) := fun n => Gal_sup_le_left.trans Gal_sup_le_right
  have hlc : ∀ n, Gal (Mp n) ≤ Gal (Mc n) := fun n => Gal_sup_le_right
  have hj₀ : j₀ ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hj₁ : j₀ + 1 ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  choose w₀ P₀ φ₀ a1 a2 a3 a4 a5 a6 a7 a8 using fun n => frobAp_holds F E₀ (Mp n) (S n) g h0 (hMp n) hg
  choose w₁ P₁ φ₁ b1 b2 b3 b4 b5 b6 b7 b8 using fun n => frobAp_holds F E₀ (Mp n) (S n) g⁻¹ h0 (hMp n) (inv_mem hg)
  have hw₀ : Gd E₀ S w₀ := fun n => ⟨a1 n, a3 n, a4 n⟩
  have hw₁ : Gd E₀ S w₁ := fun n => ⟨b1 n, b3 n, b4 n⟩
  have f₀ : ∀ n, IsGoodPlaceWithFrobenius E₀ (S n) (w₀ n) (φ₀ n) := fun n => ⟨a1 n, a3 n, a4 n, P₀ n, a6 n, a7 n⟩
  have f₁ : ∀ n, IsGoodPlaceWithFrobenius E₀ (S n) (w₁ n) (φ₁ n) := fun n => ⟨b1 n, b3 n, b4 n, P₁ n, b6 n, b7 n⟩
  have q₀ := fun n => qu_eq_absNorm hχ (prime_notMem_asIdeal_of_notMem₂ (hS n) (a1 n)) (a6 n) (a7 n)
  have q₁ := fun n => qu_eq_absNorm hχ (prime_notMem_asIdeal_of_notMem₂ (hS n) (b1 n)) (b6 n) (b7 n)
  obtain ⟨n1, n2⟩ := topCoeff_heckeSequence_ne_zero hP h0 hS j₀ hj₀ w₀ w₁ hw₀ hw₁ _ q₀ q₁ fun n =>
    (rel_mono (hl₀ n) (hR₀ n) g hg _ _ _ _ (f₀ n) (f₁ n) (a8 n)).2 (b8 n)
  obtain ⟨u, hu, hu0, hus⟩ := roots_ex a (cu (residueCardClass hL hU w₀) 1) (fun i => y (tvB hP w₀ hw₀ true i))
    (by simp [heckeVariableSequence_zero]) (Units.ne_zero _) n1
  obtain ⟨v, hv, hv0, hvs⟩ := roots_ex a (cu (residueCardClass hL hU w₀) 1) (fun i => y (tvB hP _ (goodSequence_conjPlace h0 hS hw₀) false i))
    (by simp [heckeVariableSequence_zero]) (Units.ne_zero _) n2
  refine ⟨Mp, u, v, hMp, hu, hv, hu0, hv0, fun m w P φ fp fm hm hw hfp hfm => ?_⟩
  have gw : Gd E₀ S w := fun n => ⟨(hw n).1, (hw n).2.1, (hw n).2.2.1⟩
  have fw : ∀ n, IsGoodPlaceWithFrobenius E₀ (S n) (w n) (φ n) := fun n =>
    ⟨(hw n).1, (hw n).2.1, (hw n).2.2.1, P n, (hw n).2.2.2.2.1, (hw n).2.2.2.2.2.1⟩
  have r₀ := powerSum_relation_heckeSequence hL hU hP ha h0 hS j₀ hj₀ w₀ w hw₀ gw m q₀ fun n =>
    (rel_mono (hl₀ n) (hR₀ n) g hg _ _ _ _ (f₀ n) (fw n) (a8 n)).1 m (hw n).2.2.2.2.2.2
  have r₁ := powerSum_relation_heckeSequence hL hU hP ha h0 hS (j₀ + 1) hj₁ w₀ w hw₀ gw m q₀ fun n =>
    (rel_mono (hl₁ n) (hR₁ n) g hg _ _ _ _ (f₀ n) (fw n) (a8 n)).1 m (hw n).2.2.2.2.2.2
  let γ : ℕ → Gal F := fun _ => ⟨g, hg⟩
  have e₀ : (residueCardClass hL hU w₀ : (UltraproductAlgebraicClosure p U)ˣ) = cU hL hU χ γ :=
    q_eq hL hU hχ hS Mc hχc γ w₀ P₀ φ₀ fun n => ⟨a1 n, a6 n, a7 n, hlc n (a8 n)⟩
  have e₁ : (residueCardClass hL hU w : (UltraproductAlgebraicClosure p U)ˣ) = residueCardClass hL hU w₀ ^ m := by
    rw [e₀, ← map_pow]
    exact q_eq hL hU hχ hS Mc hχc (γ ^ m) w P φ fun n =>
      ⟨(hw n).1, (hw n).2.2.2.2.1, (hw n).2.2.2.2.2.1, hlc n (hw n).2.2.2.2.2.2⟩
  have hZ : (residueCardClass hL hU w : (UltraproductAlgebraicClosure p U)ˣ) ^ 2 ≠ 1 := by
    rw [e₁, e₀, ← pow_mul, ← map_pow]
    refine c_ne hL hU χ ((⟨g, hg⟩ : Gal F) ^ (m * 2)) ?_
    have := hinf (m * 2) (by omega)
    rwa [← map_pow] at this
  have ec : ∀ e : ℤ, cu (residueCardClass hL hU w₀ : (UltraproductAlgebraicClosure p U)ˣ) (e * m) = cu (residueCardClass hL hU w) e := fun e => by
    rw [e₁, cu, cu, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [ec, ec, hus, hvs] at r₀ r₁
  have hp : fp = bP hP ha w gw := Subtype.ext (funext fun n => MvPolynomial.map_injective _ (IntegralSatakeForm.integersInclusion_inj E) (by
    rw [hfp, heckeVariable_one a ha _ _ (gw n).1 (gw n).2.1]; simp only [bP, map_X]))
  have hm' : fm = bM hP ha h0 hS w gw := Subtype.ext (funext fun n => MvPolynomial.map_injective _ (IntegralSatakeForm.integersInclusion_inj E) (by
    rw [hfm, heckeVariable_one a ha _ _ (conjugatePlace_notMem (hS n).1 (gw n).1) (conjugatePlace_conjugatePlace_ne (gw n).2.1)]; simp only [bM, map_X]))
  rw [hp, hm']
  exact solve (residueCardClass hL hU w) a j₀ _ _ _ _ hZ r₀ r₁

end SatakeTracePowerIdentity

theorem limit_power_sums_holds : LimitPowerSums.PowerIdentityLimitInfiniteOrder := SatakeTracePowerIdentity.main

end WeightedShifting
end
end
