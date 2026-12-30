import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.AdjugateRankOne
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.PseudoDivision
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LiftTraceCloseness
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.TaylorRootUniqueness FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ReducedTraceIdentities FramedDeformation.ExtendedDatumBounds FramedDeformation.DenominatorCongruence FramedDeformation.SmallProductIndependence

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem map_trace_eq_trace_map {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (A : Matrix (Fin m) (Fin m) K) :
    f A.trace = (A.map f).trace := by
  simp [Matrix.trace, map_sum]

theorem dpow {E' : Cf l} (c N : ℕ) (d : OE E') (hd : ‖(l : Ql l)‖ ^ c ≤ ‖(d : Ql l)‖) :
    ‖(l : Ql l)‖ ^ (N * c) ≤ ‖((d ^ N : OE E') : Ql l)‖ := by
  push_cast; rw [norm_pow, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (pw_pos c).le hd N

theorem dn_split {E' : Cf l} (x : TraceWordIndex m → OE E') (t : OE E') (V : Matrix (Fin m) (Fin m) (OE E')) (c : ℕ)
    (hdnb : ‖(l : Ql l)‖ ^ (c + c) ≤ ‖((gammaRatioDenominator x t V : OE E') : Ql l)‖) :
    ‖(l : Ql l)‖ ^ (c + c) ≤ ‖(((g1Y x t).det : OE E') : Ql l)‖ ∧ ((V.det : OE E') : Ql l) ≠ 0 := by
  rw [gammaRatioDenominator] at hdnb; push_cast at hdnb; rw [norm_mul] at hdnb
  refine ⟨hdnb.trans (mul_le_of_le_one_right (norm_nonneg _) (nle _)), fun h0 => ?_⟩
  rw [h0, norm_zero, mul_zero] at hdnb
  exact absurd hdnb (not_le.2 (pw_pos _))

section Tr
variable {E' : Cf l} {k : ℕ} (τ : G → Trc E' k) (h : G) (γ γ' : Fin m → G)

theorem trace_close (g : G) (Q : (Trc E' k)[X])
    (hQ : C (dsc m (hvT τ h)) ^ nId m * traceDefectPolynomial m τ h γ γ' g = Q * hankelScaledCharpoly m (hvT τ h))
    (x : TraceWordIndex m → OE E') (hx : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x w) = τ (wd h γ γ' g w)) (tN : OE E')
    (hr : (chY x).eval tN = 0) (V : Matrix (Fin m) (Fin m) (OE E')) (c : ℕ)
    (hds : ‖(l : Ql l)‖ ^ c ≤ ‖((dsc m (hvY x) : OE E') : Ql l)‖)
    (hdnb : ‖(l : Ql l)‖ ^ (c + c) ≤ ‖((gammaRatioDenominator x tN V : OE E') : Ql l)‖)
    (o : Matrix (Fin m) (Fin m) (OE E')) (ho : gammaRatioDenominator x tN V • o = gammaRatioNumerator x tN V) (hk : nId m * c + 2 * c ≤ k) :
    ‖((o.trace : OE E') : Ql l) - (x (Sum.inr (Sum.inr ())) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - nId m * c - 2 * c) := by
  set f := FramedDeformation.DefiniteSystemTruncation.mkT E' k
  have hy : ∀ w, (f ∘ x) w = τ (wd h γ γ' g w) := hx
  have ht : (hankelScaledCharpoly m (hvT τ h)).eval (f tN) = 0 := by
    rw [← coordScaledCharpoly_eq_hankelScaledCharpoly τ h γ γ' g _ hy, coordScaledCharpoly_comp, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]
  have idt := id_tr τ h γ γ' g (f tN) Q hQ ht
  rw [← g1_red τ h γ γ' g _ hy, ← gammaMatrixEval_eq_gammaWordMatrix_eval τ h γ γ' g _ hy, ← leadingFactor_coordPowerValues_eq τ h γ γ' g _ hy,
    ← coord_inr_inr_eq τ h γ γ' g _ hy, gammaMatrixEvalOne_comp, gammaMatrixEval_comp, coordPowerValues_comp, dsc_comp_eq_map] at idt
  set G1 := g1Y x tN
  set Gg := gammaMatrixEval x tN
  have hz : f (dsc m (hvY x) ^ nId m * ((G1.adjugate * Gg).trace - G1.det * x (Sum.inr (Sum.inr ())))) = 0 := by
    have hA : (G1.adjugate * Gg).map f = (G1.map f).adjugate * Gg.map f := by
      rw [Matrix.map_mul]; congr 1; exact RingHom.map_adjugate f G1
    rw [map_mul, map_pow, map_sub, map_mul, map_trace_eq_trace_map, RingHom.map_det, hA]
    exact idt
  have hz2 := (mk_zero_iff _).1 hz
  have hZ := norm_le_pow_sub_of_norm_mul_le (dpow c (nId m) _ hds) (by push_cast at hz2 ⊢; exact hz2) (by omega)
  obtain ⟨hG1, hV⟩ := dn_split x tN V c hdnb
  have e1 : V.det * (G1.det * o.trace - (G1.adjugate * Gg).trace) = 0 := by
    have := congrArg Matrix.trace ho
    rw [Matrix.trace_smul, gammaRatioNumerator, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, gammaRatioDenominator] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  have e2 : G1.det * o.trace = (G1.adjugate * Gg).trace := by
    have hV' : V.det ≠ 0 := fun h0 => hV (by rw [h0]; rfl)
    exact sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hV')
  have e3 : ((G1.det : OE E') : Ql l) * (((o.trace : OE E') : Ql l) -
      ((x (Sum.inr (Sum.inr ())) : OE E') : Ql l)) =
      (((G1.adjugate * Gg).trace - G1.det * x (Sum.inr (Sum.inr ())) : OE E') : Ql l) := by
    rw [← e2]; push_cast; ring
  have := norm_le_pow_sub_of_norm_mul_le hG1 (by rw [e3]; exact hZ) (by omega)
  rwa [show k - nId m * c - (c + c) = k - nId m * c - 2 * c by omega] at this
end Tr
end FramedDeformation.LiftTraceCloseness
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LiftMultiplicativity
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.TaylorRootUniqueness FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ReducedTraceIdentities FramedDeformation.ExtendedDatumBounds FramedDeformation.DenominatorCongruence FramedDeformation.SmallProductIndependence
  FramedDeformation.LiftTraceCloseness

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mat_id {K : Type} [CommRing K] (V A B B1 B2 o o1 o2 : Matrix (Fin m) (Fin m) K) (d1 : K)
    (ho : (d1 * V.det) • o = V * A * B * V.adjugate) (ho1 : (d1 * V.det) • o1 = V * A * B1 * V.adjugate)
    (ho2 : (d1 * V.det) • o2 = V * A * B2 * V.adjugate) :
    ((d1 * V.det) * (d1 * V.det)) • (o * o1 - o2) = V.det • (V * A * (B * A * B1 - d1 • B2) * V.adjugate) := by
  have h1 : ((d1 * V.det) * (d1 * V.det)) • (o * o1 - o2) =
      ((d1 * V.det) • o) * ((d1 * V.det) • o1) - (d1 * V.det) • ((d1 * V.det) • o2) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  have hadj : ∀ X : Matrix (Fin m) (Fin m) K, V.adjugate * (V * X) = V.det • X := fun X => by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, ho, ho1, ho2]
  simp only [Matrix.mul_assoc, hadj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub, smul_smul]
  congr 1
  rw [mul_comm d1 V.det]

section Mul
variable {E' : Cf l} {k : ℕ} (τ : G → Trc E' k) (h : G) (γ γ' : Fin m → G)

theorem mul_close (g g' : G) (Q : Fin m → Fin m → (Trc E' k)[X])
    (hQ : ∀ a b, C (dsc m (hvT τ h)) ^ nId m * fMul m τ h γ γ' g g' a b = Q a b * hankelScaledCharpoly m (hvT τ h))
    (x x1 x2 : TraceWordIndex m → OE E') (hx : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x w) = τ (wd h γ γ' g w))
    (hx1 : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x1 w) = τ (wd h γ γ' g' w))
    (hx2 : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x2 w) = τ (wd h γ γ' (g * g') w))
    (tN : OE E') (hr : (chY x).eval tN = 0) (V : Matrix (Fin m) (Fin m) (OE E')) (c : ℕ)
    (hds : ‖(l : Ql l)‖ ^ c ≤ ‖((dsc m (hvY x) : OE E') : Ql l)‖)
    (hdnb : ‖(l : Ql l)‖ ^ (c + c) ≤ ‖((gammaRatioDenominator x tN V : OE E') : Ql l)‖)
    (o o1 o2 : Matrix (Fin m) (Fin m) (OE E')) (ho : gammaRatioDenominator x tN V • o = gammaRatioNumerator x tN V)
    (ho1 : gammaRatioDenominator x tN V • o1 = V * (g1Y x tN).adjugate * gammaMatrixEval x1 tN * V.adjugate)
    (ho2 : gammaRatioDenominator x tN V • o2 = V * (g1Y x tN).adjugate * gammaMatrixEval x2 tN * V.adjugate)
    (hk : nId m * c + 4 * c ≤ k) :
    ∀ i j, ‖(((o * o1) i j : OE E') : Ql l) - (o2 i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - nId m * c - 4 * c) := by
  set f := FramedDeformation.DefiniteSystemTruncation.mkT E' k
  have hy : ∀ w, (f ∘ x) w = τ (wd h γ γ' g w) := hx
  have hy1 : ∀ w, (f ∘ x1) w = τ (wd h γ γ' g' w) := hx1
  have hy2 : ∀ w, (f ∘ x2) w = τ (wd h γ γ' (g * g') w) := hx2
  have ht : (hankelScaledCharpoly m (hvT τ h)).eval (f tN) = 0 := by
    rw [← coordScaledCharpoly_eq_hankelScaledCharpoly τ h γ γ' g _ hy, coordScaledCharpoly_comp, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]
  set G1 := g1Y x tN
  set P := gammaMatrixEval x tN * G1.adjugate * gammaMatrixEval x1 tN - G1.det • gammaMatrixEval x2 tN
  have hP : ∀ a b, ‖((P a b : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - nId m * c) := by
    intro a b
    have idm := id_mul τ h γ γ' g g' a b (f tN) (Q a b) (hQ a b) ht
    rw [← g1_red τ h γ γ' g _ hy, ← gammaMatrixEval_eq_gammaWordMatrix_eval τ h γ γ' g _ hy, ← gammaMatrixEval_eq_gammaWordMatrix_eval τ h γ γ' g' _ hy1,
      ← gammaMatrixEval_eq_gammaWordMatrix_eval τ h γ γ' (g * g') _ hy2, ← leadingFactor_coordPowerValues_eq τ h γ γ' g _ hy, gammaMatrixEvalOne_comp, gammaMatrixEval_comp, gammaMatrixEval_comp, gammaMatrixEval_comp,
      coordPowerValues_comp, dsc_comp_eq_map] at idm
    have hz : f (dsc m (hvY x) ^ nId m * P a b) = 0 := by
      have e : ∀ M : Matrix (Fin m) (Fin m) (OE E'), M.map f = f.mapMatrix M := fun _ => rfl
      have hPm : (P.map f) a b = f (P a b) := rfl
      rw [map_mul, map_pow, ← hPm]
      simp only [P, e, map_sub, map_mul, mapMatrix_smul, RingHom.map_adjugate, RingHom.map_det] at idm ⊢
      exact idm
    have hz2 := (mk_zero_iff _).1 hz
    exact norm_le_pow_sub_of_norm_mul_le (dpow c (nId m) _ hds) (by push_cast at hz2 ⊢; exact hz2) (by omega)
  have key := mat_id V G1.adjugate (gammaMatrixEval x tN) (gammaMatrixEval x1 tN) (gammaMatrixEval x2 tN) o o1 o2 G1.det
    (by rw [← gammaRatioDenominator]; exact ho) (by rw [← gammaRatioDenominator]; exact ho1) (by rw [← gammaRatioDenominator]; exact ho2)
  rw [← gammaRatioDenominator] at key
  intro i j
  have e := congrFun (congrFun key i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at e
  have hs : ‖((((V * G1.adjugate * P * V.adjugate) i j) : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - nId m * c) :=
    mul_small_r _ _ (pw_pos _).le (mul_small_l _ _ (pw_pos _).le hP) i j
  have h4 : ‖((gammaRatioDenominator x tN V * gammaRatioDenominator x tN V : OE E') : Ql l) * ((((o * o1) i j : OE E') : Ql l) - (o2 i j : Ql l))‖ ≤
      ‖(l : Ql l)‖ ^ (k - nId m * c) := by
    have e' := congrArg (fun z : OE E' => (z : Ql l)) e
    push_cast at e' ⊢
    rw [e', norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (nle _)).trans hs
  have hd4 : ‖(l : Ql l)‖ ^ (4 * c) ≤ ‖((gammaRatioDenominator x tN V * gammaRatioDenominator x tN V : OE E') : Ql l)‖ := by
    push_cast; rw [norm_mul, show 4 * c = (c + c) + (c + c) by ring, pow_add]
    exact mul_le_mul hdnb hdnb (pw_pos _).le (norm_nonneg _)
  have := norm_le_pow_sub_of_norm_mul_le hd4 h4 (by omega)
  rwa [show k - nId m * c - 4 * c = k - nId m * c - 4 * c from rfl] at this

theorem one_eq (x : TraceWordIndex m → OE E') (tN : OE E') (V : Matrix (Fin m) (Fin m) (OE E')) (c : ℕ)
    (hdnb : ‖(l : Ql l)‖ ^ (c + c) ≤ ‖((gammaRatioDenominator x tN V : OE E') : Ql l)‖) (hgv : wordCoordValues x true = wordCoordValues x false)
    (o : Matrix (Fin m) (Fin m) (OE E')) (ho : gammaRatioDenominator x tN V • o = gammaRatioNumerator x tN V) : o = 1 := by
  have hdn0 : gammaRatioDenominator x tN V ≠ 0 := fun h0 => by
    rw [h0] at hdnb; simp at hdnb; exact absurd hdnb (not_le.2 (pw_pos _))
  have e : gammaRatioNumerator x tN V = gammaRatioDenominator x tN V • (1 : Matrix (Fin m) (Fin m) (OE E')) := by
    rw [gammaRatioNumerator, gammaRatioDenominator, show gammaMatrixEval x tN = g1Y x tN by rw [gammaMatrixEval, g1Y, hgv], Matrix.mul_assoc V,
      Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_adjugate,
      smul_smul]
  rw [e] at ho
  exact smul_right_injective _ hdn0 ho
end Mul
end FramedDeformation.LiftMultiplicativity
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.MixedLiftValidity
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ExtendedDatumBounds

variable {m : ℕ} {K : Type} [CommRing K]

def mix (x z : TraceWordIndex m → K) : TraceWordIndex m → K
  | Sum.inl n => x (Sum.inl n)
  | Sum.inr (Sum.inl (c, p)) => if c then z (Sum.inr (Sum.inl (c, p))) else x (Sum.inr (Sum.inl (c, p)))
  | Sum.inr (Sum.inr u) => z (Sum.inr (Sum.inr u))

def one (x : TraceWordIndex m → K) : TraceWordIndex m → K
  | Sum.inl n => x (Sum.inl n)
  | Sum.inr (Sum.inl (_, p)) => x (Sum.inr (Sum.inl (false, p)))
  | Sum.inr (Sum.inr u) => x (Sum.inr (Sum.inr u))

theorem hvY_mix (x z : TraceWordIndex m → K) : hvY (mix x z) = hvY x := by
  funext n; simp only [hvY]; split_ifs <;> rfl

theorem wordCoordValues_mix_false (x z : TraceWordIndex m → K) : wordCoordValues (mix x z) false = wordCoordValues x false := by
  funext a b n; simp only [wordCoordValues]; split_ifs <;> simp [mix]

theorem wordCoordValues_mix_true (x z : TraceWordIndex m → K) : wordCoordValues (mix x z) true = wordCoordValues z true := by
  funext a b n; simp only [wordCoordValues]; split_ifs <;> simp [mix]

theorem chY_mix (x z : TraceWordIndex m → K) : chY (mix x z) = chY x := by rw [chY, chY, hvY_mix]

theorem g1Y_mix (x z : TraceWordIndex m → K) (t : K) : g1Y (mix x z) t = g1Y x t := by
  rw [g1Y, g1Y, hvY_mix, wordCoordValues_mix_false]

theorem gammaRatioDenominator_mix (x z : TraceWordIndex m → K) (t : K) (V : Matrix (Fin m) (Fin m) K) : gammaRatioDenominator (mix x z) t V = gammaRatioDenominator x t V := by
  rw [gammaRatioDenominator, gammaRatioDenominator, g1Y_mix]

theorem gammaRatioNumerator_mix (x z : TraceWordIndex m → K) (t : K) (V : Matrix (Fin m) (Fin m) K) :
    gammaRatioNumerator (mix x z) t V = V * (g1Y x t).adjugate * gammaMatrixEval (mix x z) t * V.adjugate := by
  rw [gammaRatioNumerator, g1Y_mix]

theorem wordCoordValues_one (x : TraceWordIndex m → K) : wordCoordValues (one x) true = wordCoordValues (one x) false := by
  funext a b n; simp only [wordCoordValues]; split_ifs <;> simp [one]

section Valid
variable {A : Type} [CommRing A] (τ : G → A) (h : G) (γ γ' : Fin m → G) (f : K →+* A)

theorem mix_valid (g g' : G) (x z : TraceWordIndex m → K) (hx : ∀ w, f (x w) = τ (wd h γ γ' g w))
    (hz : ∀ w, f (z w) = τ (wd h γ γ' g' w)) : ∀ w, f (mix x z w) = τ (wd h γ γ' g' w) := by
  intro w
  rcases w with n | ⟨c, p⟩ | u
  · simp [mix, hx, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord]
  · cases c
    · simp [mix, hx, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord]
    · simp [mix, hz]
  · simp [mix, hz]

theorem one_valid (x : TraceWordIndex m → K) (hx : ∀ w, f (x w) = τ (wd h γ γ' 1 w)) :
    ∀ w, f (one x w) = τ (wd h γ γ' 1 w) := by
  intro w
  rcases w with n | ⟨c, p⟩ | u
  · simp [one, hx]
  · obtain ⟨a, b, n⟩ := p
    cases c <;> simp [one, hx, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord]
  · simp [one, hx]
end Valid
end FramedDeformation.MixedLiftValidity
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.GoodLiftIndependence
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ExtendedDatumBounds FramedDeformation.GoodLiftExistence FramedDeformation.SmallProductIndependence

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

section GO
variable {E E' : Cf l} (hE : E ≤ E') {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)}
  (D : Dat m E H R')

def IsWordValueLift (g : G) (x : TraceWordIndex m → OE E') (n0 : ℕ) (tN : OE E') (o : Matrix (Fin m) (Fin m) (OE E')) : Prop :=
  (chY x).eval tN = 0 ∧ ‖((tN - integerRingInclusion hE D.t1 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n0 - D.c) ∧
  ‖(l : Ql l)‖ ^ D.c ≤ ‖(((chY x).derivative.eval (integerRingInclusion hE D.t1) : OE E') : Ql l)‖ ∧
  nearbyCharpolyRoot ((OE E').subtype ∘ x) (D.t1 : Ql l) D.c = tN ∧
  ‖(l : Ql l)‖ ^ (D.c + D.c) ≤ ‖((gammaRatioDenominator x tN (D.V0.map (integerRingInclusion hE)) : OE E') : Ql l)‖ ∧
  ‖(l : Ql l)‖ ^ D.c ≤ ‖((dsc m (hvY x) : OE E') : Ql l)‖ ∧
  o.map (OE E').subtype = psi ((OE E').subtype ∘ x) (D.t1 : Ql l) D.c (D.V0.map (OE E).subtype) ∧
  gammaRatioDenominator x tN (D.V0.map (integerRingInclusion hE)) • o = gammaRatioNumerator x tN (D.V0.map (integerRingInclusion hE)) ∧
  ∀ i j, ‖(o i j : Ql l) - ((R' g i j : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n0 - 3 * D.c)

theorem lift_go (hN : T.NewtonLemmaIntegral) (hE' : FiniteDimensional ℚ_[l] E') {k M : ℕ} (τ : G → Trc E' k)
    (hcl : ∀ w ∈ H, ∃ o : OE E', FramedDeformation.DefiniteSystemTruncation.mkT E' k o = τ w ∧
      ‖(o : Ql l) - (((R' w).trace : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M)
    (hn0 : 3 * D.c + 1 ≤ min k M) (g : G) (hg : g ∈ H) (x : TraceWordIndex m → OE E')
    (hx : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x w) = τ (wd D.h D.γ D.γ' g w)) :
    ∃ tN o, IsWordValueLift hE D g x (min k M) tN o := by
  obtain ⟨tN, a1, a2, a3, a4, a5, a6, o, b1, b2, b3⟩ := lift_good hE D τ hN hE' hcl hn0 g hg x hx
  exact ⟨tN, o, a1, a2, a3, a4, a5, a6, b1, b2, b3⟩

theorem go_indep {k : ℕ} (n0 : ℕ) (hk : 3 * D.c + 1 ≤ k) (hn : 2 * D.c + 1 ≤ n0) (g g' : G)
    (x x' : TraceWordIndex m → OE E') (hxx : (FramedDeformation.DefiniteSystemTruncation.mkT E' k) ∘ x = (FramedDeformation.DefiniteSystemTruncation.mkT E' k) ∘ x')
    (tN tN' : OE E') (o o' : Matrix (Fin m) (Fin m) (OE E'))
    (h1 : IsWordValueLift hE D g x n0 tN o) (h2 : IsWordValueLift hE D g' x' n0 tN' o') :
    ∀ i j, ‖(o i j : Ql l) - (o' i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - 3 * D.c) := by
  obtain ⟨a1, a2, a3, -, a5, -, -, a8, -⟩ := h1
  obtain ⟨b1, b2, -, -, -, -, -, b8, -⟩ := h2
  exact indep k D.c hk (integerRingInclusion hE D.t1) (D.V0.map (integerRingInclusion hE)) x x' hxx tN tN' o o' a1 b1
    (a2.trans (norm_prime_pow_le_of_le (by omega))) (b2.trans (norm_prime_pow_le_of_le (by omega))) a3 a5 a8 b8
end GO

theorem mk_close {E' : Cf l} {n n' : ℕ} (a b : OE E') (h : ‖(a : Ql l) - b‖ ≤ ‖(l : Ql l)‖ ^ n)
    (hn : n' ≤ n) : FramedDeformation.DefiniteSystemTruncation.mkT E' n' a = FramedDeformation.DefiniteSystemTruncation.mkT E' n' b :=
  (mk_eq_iff a b).2 (h.trans (norm_prime_pow_le_of_le hn))
end FramedDeformation.GoodLiftIndependence
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.PseudoRepLiftAssembly
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ExtendedDatumBounds FramedDeformation.GoodLiftExistence FramedDeformation.SmallProductIndependence FramedDeformation.GoodLiftIndependence

theorem core_of (hN : T.NewtonLemmaIntegral) : T.Core := by
  intro l _ m E H R' hE hm hR hR1 D
  obtain ⟨P, hP⟩ : ∃ P, P = nId m * D.c := ⟨_, rfl⟩
  set c := D.c with hc
  set e := (nId m + 8) * (c + 1) with he
  have he1 : P + 4 * c ≤ e := by rw [hP, he]; nlinarith
  have he2 : 3 * c + 1 ≤ e := by rw [he]; nlinarith
  let eqv := Fintype.equivFin (TraceWordIndex m)
  refine ⟨e, Fintype.card (TraceWordIndex m), fun i => wu D.γ' (eqv.symm i), fun i => wv D.h D.γ (eqv.symm i),
    fun i => wc (eqv.symm i), fun z => psi (fun w => z (eqv w)) (D.t1 : Ql l) c (D.V0.map (OE E).subtype), ?_⟩
  intro E' hEE' hE' k M hk hM τ hcl hI1 hI2
  have hn0 : 3 * c + 1 ≤ min k M := le_min (he2.trans hk) (he2.trans hM)
  have hsurj : ∀ g, ∃ x : TraceWordIndex m → OE E', ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x w) = τ (wd D.h D.γ D.γ' g w) := fun g =>
    ⟨fun w => (Ideal.Quotient.mk_surjective (τ (wd D.h D.γ D.γ' g w))).choose,
      fun w => (Ideal.Quotient.mk_surjective (τ (wd D.h D.γ D.γ' g w))).choose_spec⟩
  choose X hX using hsurj
  have hO : ∀ g, ∃ o : Matrix (Fin m) (Fin m) (OE E'), g ∈ H → ∃ tN, IsWordValueLift hEE' D g (X g) (min k M) tN o := by
    intro g
    by_cases hg : g ∈ H
    · obtain ⟨tN, o, h⟩ := lift_go hEE' D hN hE' τ hcl hn0 g hg (X g) (hX g)
      exact ⟨o, fun _ => ⟨tN, h⟩⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose O hO using hO
  have hind : ∀ g ∈ H, ∀ x : TraceWordIndex m → OE E', (∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x w) = τ (wd D.h D.γ D.γ' g w)) →
      ∀ tN o, IsWordValueLift hEE' D g x (min k M) tN o →
      ∀ i j, ‖(o i j : Ql l) - (O g i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - 3 * c) := by
    intro g hg x hx tN o hgo
    obtain ⟨tN', h'⟩ := hO g hg
    exact go_indep hEE' D (min k M) (by omega) (by omega) g g x (X g)
      (funext fun w => (hx w).trans (hX g w).symm) tN tN' o (O g) hgo h'
  refine ⟨fun g => (O g).map (FramedDeformation.DefiniteSystemTruncation.mkT E' (k - e)), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    show (O (a * b)).map _ = (O a).map _ * (O b).map _
    rw [← Matrix.map_mul]
    obtain ⟨tA, hA⟩ := hO a ha
    have hv1 := FramedDeformation.MixedLiftValidity.mix_valid τ D.h D.γ D.γ' (FramedDeformation.DefiniteSystemTruncation.mkT E' k) a b (X a) (X b) (hX a) (hX b)
    have hv2 := FramedDeformation.MixedLiftValidity.mix_valid τ D.h D.γ D.γ' (FramedDeformation.DefiniteSystemTruncation.mkT E' k) a (a * b) (X a) (X (a * b))
      (hX a) (hX (a * b))
    obtain ⟨t1, o1, g1⟩ := lift_go hEE' D hN hE' τ hcl hn0 b hb _ hv1
    obtain ⟨t2, o2, g2⟩ := lift_go hEE' D hN hE' τ hcl hn0 (a * b) (H.mul_mem ha hb) _ hv2
    have hrtz : ∀ z : TraceWordIndex m → OE E', nearbyCharpolyRoot ((OE E').subtype ∘ FramedDeformation.MixedLiftValidity.mix (X a) z) (D.t1 : Ql l) c =
        nearbyCharpolyRoot ((OE E').subtype ∘ X a) (D.t1 : Ql l) c := by
      intro z; simp only [nearbyCharpolyRoot, coordScaledCharpoly_comp, FramedDeformation.MixedLiftValidity.chY_mix]
    have hr1 : t1 = tA := Subtype.ext (by rw [← g1.2.2.2.1, ← hA.2.2.2.1, hrtz])
    have hr2 : t2 = tA := Subtype.ext (by rw [← g2.2.2.2.1, ← hA.2.2.2.1, hrtz])
    have ho1 := g1.2.2.2.2.2.2.2.1
    have ho2 := g2.2.2.2.2.2.2.2.1
    rw [hr1, FramedDeformation.MixedLiftValidity.gammaRatioDenominator_mix, FramedDeformation.MixedLiftValidity.gammaRatioNumerator_mix] at ho1
    rw [hr2, FramedDeformation.MixedLiftValidity.gammaRatioDenominator_mix, FramedDeformation.MixedLiftValidity.gammaRatioNumerator_mix] at ho2
    choose Q hQ using hI1 a ha b hb
    have hmc := FramedDeformation.LiftMultiplicativity.mul_close τ D.h D.γ D.γ' a b Q hQ (X a) _ _ (hX a) hv1 hv2 tA hA.1
      (D.V0.map (integerRingInclusion hEE')) c hA.2.2.2.2.2.1 hA.2.2.2.2.1 (O a) o1 o2 hA.2.2.2.2.2.2.2.1 ho1 ho2
      (by rw [← hP]; omega)
    have hi1 := hind b hb _ hv1 t1 o1 g1
    have hi2 := hind (a * b) (H.mul_mem ha hb) _ hv2 t2 o2 g2
    ext i j
    simp only [Matrix.map_apply]
    refine mk_close _ _ ?_ le_rfl
    have e3 : ((O (a * b) i j : OE E') : Ql l) - (((O a * O b) i j : OE E') : Ql l) =
        (((O (a * b) i j : OE E') : Ql l) - (o2 i j : Ql l)) +
        (((o2 i j : OE E') : Ql l) - (((O a * o1) i j : OE E') : Ql l)) +
        (((O a * (o1 - O b)) i j : OE E') : Ql l) := by
      rw [Matrix.mul_sub, Matrix.sub_apply]; push_cast; ring
    have hs : ‖(((O a * (o1 - O b)) i j : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - 3 * c) :=
      mul_small_l _ _ (pw_pos _).le (fun p q => by push_cast; exact hi1 p q) i j
    have b1 : ‖((O (a * b) i j : OE E') : Ql l) - (o2 i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - e) := by
      rw [norm_sub_rev]; exact (hi2 i j).trans (norm_prime_pow_le_of_le (by omega))
    have b2 : ‖((o2 i j : OE E') : Ql l) - (((O a * o1) i j : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - e) := by
      rw [norm_sub_rev]; exact (hmc i j).trans (norm_prime_pow_le_of_le (by rw [← hP]; omega))
    rw [e3]
    exact norm_add_le_of_le_ultrametric (norm_add_le_of_le_ultrametric b1 b2) (hs.trans (norm_prime_pow_le_of_le (by omega)))
  · obtain ⟨t0, h0⟩ := hO 1 H.one_mem
    have hv := FramedDeformation.MixedLiftValidity.one_valid τ D.h D.γ D.γ' (FramedDeformation.DefiniteSystemTruncation.mkT E' k) (X 1) (hX 1)
    obtain ⟨ty, oy, gy⟩ := lift_go hEE' D hN hE' τ hcl hn0 1 H.one_mem _ hv
    have h1 : oy = 1 := FramedDeformation.LiftMultiplicativity.one_eq _ ty _ c gy.2.2.2.2.1 (FramedDeformation.MixedLiftValidity.wordCoordValues_one _) oy
      gy.2.2.2.2.2.2.2.1
    have hcc := hind 1 H.one_mem _ hv ty oy gy
    rw [h1] at hcc
    show (O 1).map _ = 1
    ext i j
    simp only [Matrix.map_apply]
    rw [mk_close (O 1 i j) ((1 : Matrix (Fin m) (Fin m) (OE E')) i j)
      (by rw [norm_sub_rev]; exact hcc i j) (by omega)]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · intro g hg
    obtain ⟨tN, hg'⟩ := hO g hg
    obtain ⟨Q, hQ⟩ := hI2 g hg
    have htr := FramedDeformation.LiftTraceCloseness.trace_close τ D.h D.γ D.γ' g Q hQ (X g) (hX g) tN hg'.1 (D.V0.map (integerRingInclusion hEE')) c
      hg'.2.2.2.2.2.1 hg'.2.2.2.2.1 (O g) hg'.2.2.2.2.2.2.2.1 (by rw [← hP]; omega)
    show ((O g).map _).trace = _
    rw [← FramedDeformation.LiftTraceCloseness.map_trace_eq_trace_map, mk_close _ _ htr (by rw [← hP]; omega)]
    have : FramedDeformation.DefiniteSystemTruncation.mkT E' k (X g (Sum.inr (Sum.inr ()))) = τ g := by
      rw [hX g]; simp [wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord]
    rw [← this, FramedDeformation.DefiniteSystemTruncation.rdc, Ideal.Quotient.factor_mk]
  · intro g hg i j
    obtain ⟨tN, hg'⟩ := hO g hg
    have hcl' := hg'.2.2.2.2.2.2.2.2 i j
    rcases le_total M k with hMk | hkM
    · refine ⟨O g i j, rfl, hcl'.trans (norm_prime_pow_le_of_le ?_)⟩
      rw [min_eq_right hMk]; omega
    · refine ⟨integerRingInclusion hEE' (R' g i j), ?_, by simp [coe_integerRingInclusion, (pw_pos _).le]⟩
      rw [min_eq_left hkM] at hcl'
      exact mk_close _ _ (by rw [norm_sub_rev]; exact hcl') (by omega)
  · intro g hg
    refine ⟨fun i => wd_mem H D.h D.γ D.γ' D.hH D.γH D.γ'H g hg (eqv.symm i), fun x hx => ?_⟩
    have hv : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x (eqv w)) = τ (wd D.h D.γ D.γ' g w) := by
      intro w
      have := hx (eqv w) (by simpa [wd] using wd_mem H D.h D.γ D.γ' D.hH D.γH D.γ'H g hg w)
      simpa [wd] using this
    obtain ⟨tN, o, hgo⟩ := lift_go hEE' D hN hE' τ hcl hn0 g hg (fun w => x (eqv w)) hv
    refine ⟨o, hgo.2.2.2.2.2.2.1, ?_⟩
    ext i j
    exact mk_close _ _ (hind g hg _ hv tN o hgo i j) (by omega)
end FramedDeformation.PseudoRepLiftAssembly
end
end
section

open scoped Matrix

namespace FramedDeformation.AdjugateGramIdentity

variable {K : Type} [CommRing K] {m : ℕ}

def vecMulRowMatrix₂ (w : Fin m → K) (U : Fin m → Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a i => (w ᵥ* U a) i

def columnsMulVecMatrix (x : Fin m → K) (V : Fin m → Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i b => (V b *ᵥ x) i

theorem trace_vecMulVec₂ (M : Matrix (Fin m) (Fin m) K) (x w : Fin m → K) :
    (M * Matrix.vecMulVec x w).trace = w ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem vecMulRowMatrix_mul_columns_apply (x w : Fin m → K) (U V : Fin m → Matrix (Fin m) (Fin m) K)
    (Z : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (vecMulRowMatrix₂ w U * Z * columnsMulVecMatrix x V) a b = ((w ᵥ* U a) ᵥ* Z) ⬝ᵥ (V b *ᵥ x) := rfl

theorem gm_eq (x w : Fin m → K) (U V : Fin m → Matrix (Fin m) (Fin m) K)
    (Z : Matrix (Fin m) (Fin m) K) :
    FramedDeformation.PseudoRepStatements.gmM m U V (Matrix.vecMulVec x w) Z = vecMulRowMatrix₂ w U * Z * columnsMulVecMatrix x V := by
  ext a b
  rw [vecMulRowMatrix_mul_columns_apply]
  simp only [FramedDeformation.PseudoRepStatements.gmM, Matrix.of_apply, trace_vecMulVec₂, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

theorem gamId : FramedDeformation.PseudoRepStatements.T.GamId := by
  intro K _ m x w U V Y Y'
  simp only [gm_eq, Matrix.mul_one, Matrix.adjugate_mul_distrib, Matrix.det_mul]
  set P := vecMulRowMatrix₂ w U
  set Q := columnsMulVecMatrix x V
  constructor
  · calc P * Y * Q * (Q.adjugate * P.adjugate) * (P * Y' * Q)
          = P * Y * (Q * Q.adjugate) * (P.adjugate * P) * Y' * Q := by
            simp only [Matrix.mul_assoc]
      _ = (P.det * Q.det) • (P * (Y * Y') * Q) := by
            rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
              Matrix.mul_assoc]
  · calc (Q.adjugate * P.adjugate * (P * Y * Q)).trace
          = (Q.adjugate * ((P.adjugate * P) * (Y * Q))).trace := by simp only [Matrix.mul_assoc]
      _ = P.det * (Q.adjugate * (Y * Q)).trace := by
            rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
              Matrix.trace_smul, smul_eq_mul]
      _ = P.det * Q.det * Y.trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
              Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_assoc]

end FramedDeformation.AdjugateGramIdentity
end
section

theorem FramedDeformation.PseudoRepStatements.adjOne_holds : FramedDeformation.PseudoRepStatements.T.AdjOne := FramedDeformation.AdjugateRankOne.adjOne

theorem FramedDeformation.PseudoRepStatements.gamId_holds : FramedDeformation.PseudoRepStatements.T.GamId := FramedDeformation.AdjugateGramIdentity.gamId

end
section

open Polynomial

theorem FramedDeformation.PseudoRepStatements.divTr_holds : FramedDeformation.PseudoRepStatements.T.DivTr := by
  intro S _ J K _ ev hinj m n χ F hχ hF hdiv
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨C (χ.coeff 0) ^ (n + 1) * F, ?_⟩
    set c := χ.coeff 0
    have hc : χ = C c := eq_C_of_natDegree_le_zero hχ
    rw [hc]; ring
  obtain ⟨Q, R, hQR, hR⟩ := FramedDeformation.PolynomialPseudoDivision.pdiv m hm χ hχ n F hF
  have hcR : C (χ.coeff m) * R = 0 := by
    ext i
    rw [coeff_C_mul, coeff_zero]
    apply hinj
    intro j
    rw [map_mul]
    by_cases hc : ev j (χ.coeff m) = 0
    · rw [hc, zero_mul]
    · have hd := hdiv j hc
      have hχj : (χ.map (ev j)).natDegree = m :=
        le_antisymm (natDegree_map_le.trans hχ) (le_natDegree_of_ne_zero (by rwa [coeff_map]))
      have hRj : R.map (ev j) = C (ev j (χ.coeff m)) ^ (n + 1) * F.map (ev j) - Q.map (ev j) * χ.map (ev j) := by
        have := congrArg (Polynomial.map (ev j)) hQR
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_C] at this
        rw [this]; ring
      have h0 : R.map (ev j) = 0 := by
        apply eq_zero_of_dvd_of_natDegree_lt (p := χ.map (ev j))
        · rw [hRj]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
        · rw [hχj]; exact lt_of_le_of_lt natDegree_map_le hR
      have := congrArg (fun p => p.coeff i) h0
      simp only [coeff_map, coeff_zero] at this
      rw [this, mul_zero]
  refine ⟨C (χ.coeff m) * Q, ?_⟩
  have e : C (χ.coeff m) ^ (n + 2) * F = C (χ.coeff m) * (C (χ.coeff m) ^ (n + 1) * F) := by ring
  rw [e, hQR, mul_add, hcR]; ring

end
section

open Polynomial

noncomputable section
namespace FramedDeformation.HankelAdjugateExpansion

variable {K : Type} [Field K] {m : ℕ}

def pAdj (B : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K[X] :=
  ∑ i ∈ Finset.range (m + 1), C (B.charpoly.coeff i) •
    ∑ j ∈ Finset.range i, Matrix.scalar (Fin m) (X : K[X]) ^ j *
      (B.map (C : K →+* K[X])) ^ (i - 1 - j)

theorem cayley_map (B : Matrix (Fin m) (Fin m) K) :
    ∑ i ∈ Finset.range (m + 1), C (B.charpoly.coeff i) • (B.map (C : K →+* K[X])) ^ i = 0 := by
  have h := Matrix.aeval_self_charpoly (B.map (C : K →+* K[X]))
  rw [aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Matrix.charpoly_map] at h
  simpa only [coeff_map] using h

theorem charmatrix_eq_scalar_sub_map (B : Matrix (Fin m) (Fin m) K) :
    Matrix.charmatrix B = Matrix.scalar (Fin m) (X : K[X]) - B.map (C : K →+* K[X]) := rfl

theorem mul_pAdj (B : Matrix (Fin m) (Fin m) K) :
    Matrix.charmatrix B * pAdj B = B.charpoly • (1 : Matrix (Fin m) (Fin m) K[X]) := by
  have hc : Commute (Matrix.scalar (Fin m) (X : K[X])) (B.map (C : K →+* K[X])) :=
    Matrix.scalar_commute _ (fun r => Commute.all _ r) _
  have e1 : B.charpoly • (1 : Matrix (Fin m) (Fin m) K[X]) =
      ∑ i ∈ Finset.range (m + 1), C (B.charpoly.coeff i) • Matrix.scalar (Fin m) (X : K[X]) ^ i := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow B.charpoly, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, mul_smul]
    ext a b
    simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e1, ← sub_zero (∑ i ∈ Finset.range (m + 1), _), ← cayley_map B, ← Finset.sum_sub_distrib,
    charmatrix_eq_scalar_sub_map, pAdj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, hc.mul_geom_sum₂, smul_sub]

theorem adj_eq (B : Matrix (Fin m) (Fin m) K) : (Matrix.charmatrix B).adjugate = pAdj B := by
  have h1 := congrArg (fun N => (Matrix.charmatrix B).adjugate * N) (mul_pAdj B)
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul] at h1
  have hne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  refine Matrix.ext fun a b => ?_
  have h2 := congrFun (congrFun h1 a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at h2
  exact (mul_left_cancel₀ hne h2).symm

theorem ev_smul (t c : K) (N : Matrix (Fin m) (Fin m) K[X]) :
    (evalRingHom t).mapMatrix (C c • N) = c • (evalRingHom t).mapMatrix N := by
  ext a b
  simp [Matrix.smul_apply]

theorem ev_scalar (t : K) :
    (evalRingHom t).mapMatrix (Matrix.scalar (Fin m) (X : K[X])) = Matrix.scalar (Fin m) t := by
  ext a b
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem ev_B (t : K) (B : Matrix (Fin m) (Fin m) K) :
    (evalRingHom t).mapMatrix (B.map (C : K →+* K[X])) = B := by
  ext a b
  simp

theorem ev_adj (t : K) (B : Matrix (Fin m) (Fin m) K) :
    (Matrix.scalar (Fin m) t - B).adjugate =
      ∑ i ∈ Finset.range (m + 1), B.charpoly.coeff i •
        ∑ j ∈ Finset.range i, Matrix.scalar (Fin m) t ^ j * B ^ (i - 1 - j) := by
  have h := congrArg (evalRingHom t).mapMatrix (adj_eq B)
  rw [RingHom.map_adjugate, charmatrix_eq_scalar_sub_map, map_sub, ev_scalar, ev_B, pAdj, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, ev_scalar, ev_B]

theorem adjExp (t : K) (B : Matrix (Fin m) (Fin m) K) :
    (Matrix.scalar (Fin m) t - B).adjugate =
      ∑ k ∈ Finset.range m, t ^ k • ∑ i ∈ Finset.Ioc k m, B.charpoly.coeff i • B ^ (i - k - 1) := by
  rw [ev_adj]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm' (t' := Finset.range m) (s' := fun k => Finset.Ioc k m)]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    rw [← map_pow, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, smul_comm,
      show i - 1 - k = i - k - 1 by omega]
  · intro i k
    simp only [Finset.mem_range, Finset.mem_Ioc]
    omega

end FramedDeformation.HankelAdjugateExpansion
end
end
section

open Polynomial
open scoped Matrix

noncomputable section
namespace FramedDeformation.HankelCayleyHamiltonProof

variable {K : Type} [CommRing K] {m : ℕ}

theorem cayleyHamilton_sum [Nontrivial K] (B : Matrix (Fin m) (Fin m) K) :
    ∑ i ∈ Finset.range m, B.charpoly.coeff i • B ^ i + B ^ m = 0 := by
  have h := Matrix.aeval_self_charpoly B
  rw [aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Finset.sum_range_succ] at h
  have hm : B.charpoly.coeff m = 1 := by
    have := (Matrix.charpoly_monic B).coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rwa [hm, one_smul] at h

theorem tr_rel [Nontrivial K] (B : Matrix (Fin m) (Fin m) K) (a : ℕ) :
    ∑ i ∈ Finset.range m, (B ^ (a + i)).trace * B.charpoly.coeff i = -(B ^ (a + m)).trace := by
  have h := congrArg (fun N => (B ^ a * N).trace) (cayleyHamilton_sum B)
  simp only [Matrix.mul_add, Finset.mul_sum, Matrix.mul_smul, ← pow_add, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_smul, Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem hankel_trace_mulVec_charpoly_coeff [Nontrivial K] (B : Matrix (Fin m) (Fin m) K) :
    FramedDeformation.PseudoRepStatements.hankelMatrix m (fun n => (B ^ n).trace) *ᵥ (fun i : Fin m => B.charpoly.coeff i) =
      -FramedDeformation.PseudoRepStatements.hankelRightHandSide m (fun n => (B ^ n).trace) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, FramedDeformation.PseudoRepStatements.hankelMatrix, FramedDeformation.PseudoRepStatements.hankelRightHandSide, Matrix.of_apply,
    Pi.neg_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => (B ^ ((a : ℕ) + i)).trace * B.charpoly.coeff i) m]
  exact tr_rel B a

theorem hankelScaledCharpolyCoeff_trace_eq_dsc_mul (B : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    FramedDeformation.PseudoRepStatements.hankelScaledCharpolyCoeff m (fun n => (B ^ n).trace) i =
      FramedDeformation.PseudoRepStatements.dsc m (fun n => (B ^ n).trace) * B.charpoly.coeff i := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  · have h : FramedDeformation.PseudoRepStatements.hankelScaledCharpolyCoeff m (fun n => (B ^ n).trace) =
        FramedDeformation.PseudoRepStatements.dsc m (fun n => (B ^ n).trace) • (fun i : Fin m => B.charpoly.coeff i) := by
      have hb : FramedDeformation.PseudoRepStatements.hankelRightHandSide m (fun n => (B ^ n).trace) =
          -(FramedDeformation.PseudoRepStatements.hankelMatrix m (fun n => (B ^ n).trace) *ᵥ (fun i : Fin m => B.charpoly.coeff i)) := by
        rw [hankel_trace_mulVec_charpoly_coeff, neg_neg]
      rw [FramedDeformation.PseudoRepStatements.hankelScaledCharpolyCoeff, hb, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, FramedDeformation.PseudoRepStatements.dsc]
    rw [h]
    rfl

end FramedDeformation.HankelCayleyHamiltonProof
end
end
section

theorem FramedDeformation.PseudoRepStatements.adjExp_holds : FramedDeformation.PseudoRepStatements.T.AdjExp := by
  intro K _ m B t
  exact FramedDeformation.HankelAdjugateExpansion.adjExp t B

theorem FramedDeformation.PseudoRepStatements.hankelCayleyHamilton_holds : FramedDeformation.PseudoRepStatements.T.HankelCayleyHamiltonCramer := by
  intro K _ m B i
  exact FramedDeformation.HankelCayleyHamiltonProof.hankelScaledCharpolyCoeff_trace_eq_dsc_mul B i

end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace FramedDeformation.CharpolyCoeffDiscriminant
open FramedDeformation.PseudoRepStatements

section Ring
variable {K : Type} [CommRing K] [Nontrivial K] {m : ℕ}

theorem cramerCoeff_eq (B : Matrix (Fin m) (Fin m) K) {i : ℕ} (hi : i ≤ m) :
    cfn m (fun n => (B ^ n).trace) i = dsc m (fun n => (B ^ n).trace) * B.charpoly.coeff i := by
  rcases hi.lt_or_eq with h | rfl
  · rw [cfn, dif_pos h]; exact hankelCayleyHamilton_holds K m B ⟨i, h⟩
  · have h1 : B.charpoly.coeff i = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    rw [cfn, dif_neg (lt_irrefl _), h1, mul_one]

theorem chiT_trace_pow_eq_mul_charpoly (B : Matrix (Fin m) (Fin m) K) :
    hankelScaledCharpoly m (fun n => (B ^ n).trace) = C (dsc m (fun n => (B ^ n).trace)) * B.charpoly := by
  ext i
  rw [coeff_C_mul, hankelScaledCharpoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with h
  · exact cramerCoeff_eq B (Nat.lt_succ_iff.1 (Finset.mem_range.1 h))
  · rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem exact_alg (hm : 0 < m) (D : K) (W Z X : Matrix (Fin m) (Fin m) K) :
    X * (D • (W * X)).adjugate * (D • (W * Z * X)) * X.adjugate =
      ((D • (W * X)).det * X.det) • Z := by
  rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
    Fintype.card_fin]
  have e : X * (D ^ (m - 1) • (X.adjugate * W.adjugate)) * (D • (W * Z * X)) * X.adjugate =
      (D ^ (m - 1) * D) • ((X * X.adjugate) * (W.adjugate * W) * Z * (X * X.adjugate)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm D]
  rw [e, Matrix.mul_adjugate, Matrix.adjugate_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1
  rw [← pow_succ, Nat.sub_add_cancel hm]; ring

theorem trace_vecMulVec₂ (P : Matrix (Fin m) (Fin m) K) (x w : Fin m → K) :
    (P * Matrix.vecMulVec x w).trace = w ⬝ᵥ (P *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem vecMul_mul_mulVec_apply (U V : Fin m → Matrix (Fin m) (Fin m) K) (Z : Matrix (Fin m) (Fin m) K)
    (x w : Fin m → K) (a b : Fin m) :
    ((Matrix.of fun a q => Matrix.vecMul w (U a) q) * Z * Matrix.of fun p b => (V b *ᵥ x) p) a b =
      w ⬝ᵥ ((U a * Z * V b) *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.vecMul]

theorem discr_map {S : Type} [CommRing S] [Nontrivial S] (φ : K →+* S) (p : K[X]) (hp : p.Monic)
    (h0 : 0 < p.natDegree) : (p.map φ).discr = φ p.discr := by
  have hq : (p.map φ).Monic := hp.map φ
  have hd : (p.map φ).natDegree = p.natDegree := hp.natDegree_map φ
  have h1 := resultant_deriv (f := p) (natDegree_pos_iff_degree_pos.1 h0)
  have h2 := resultant_deriv (f := p.map φ) (natDegree_pos_iff_degree_pos.1 (hd ▸ h0))
  rw [hq.leadingCoeff, hd, derivative_map, resultant_map_map, h1, hp.leadingCoeff] at h2
  simp only [map_mul, map_pow, map_neg, map_one, mul_one] at h2
  exact (((isUnit_neg_one (α := S)).pow _).mul_left_cancel h2).symm

theorem swap_sum {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.Ioc k m, f k i =
      ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range i, f k i := by
  refine Finset.sum_comm' fun k i => ?_
  simp only [Finset.mem_range, Finset.mem_Ioc]
  constructor <;> intro h <;> omega

end Ring

end FramedDeformation.CharpolyCoeffDiscriminant
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace FramedDeformation.AdjugateTraceAtRoot
open FramedDeformation.PseudoRepStatements FramedDeformation.CharpolyCoeffDiscriminant

variable {K : Type} [Field K] {m : ℕ}

theorem gpol_trace_eval_eq_dsc_mul_trace_adjugate (B M : Matrix (Fin m) (Fin m) K) (t : K) :
    (adjugateTracePolynomial m (fun n => (B ^ n).trace) (fun n => (M * B ^ n).trace)).eval t =
      dsc m (fun n => (B ^ n).trace) * (M * (Matrix.scalar (Fin m) t - B).adjugate).trace := by
  rw [adjExp_holds K m B t, adjugateTracePolynomial]
  simp only [eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
  rw [cramerCoeff_eq B (Finset.mem_Ioc.1 hi).2]; ring

def charpolyDividedDifference (B : Matrix (Fin m) (Fin m) K) (y s : K) : K :=
  ∑ k ∈ Finset.range m, y ^ k * ∑ i ∈ Finset.Ioc k m, B.charpoly.coeff i * s ^ (i - k - 1)

theorem tr_adj_sum (B : Matrix (Fin m) (Fin m) K) (t : Fin m → K)
    (hB : B.charpoly = ∏ i, (X - C (t i))) (y : K) :
    (Matrix.scalar (Fin m) y - B).adjugate.trace = ∑ j, charpolyDividedDifference B y (t j) := by
  rw [adjExp_holds K m B y]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, FramedDeformation.TracePowEqPowerSum.tr_pow K B t hB, charpolyDividedDifference,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

theorem deg_lt (B : Matrix (Fin m) (Fin m) K) : B.charpoly.natDegree < m + 1 := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega

theorem sub_mul_charpolyDividedDifference (B : Matrix (Fin m) (Fin m) K) (y s : K) :
    (y - s) * charpolyDividedDifference B y s = B.charpoly.eval y - B.charpoly.eval s := by
  rw [eval_eq_sum_range' (deg_lt B), eval_eq_sum_range' (deg_lt B), ← Finset.sum_sub_distrib, charpolyDividedDifference]
  simp only [Finset.mul_sum]
  rw [swap_sum (fun k i => (y - s) * (y ^ k * (B.charpoly.coeff i * s ^ (i - k - 1))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := Finset.sum_range_sub (fun k => y ^ k * s ^ (i - k)) i
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at ht
  rw [← mul_sub, ← ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  obtain ⟨e, he1⟩ : ∃ e, i - k - 1 = e := ⟨_, rfl⟩
  rw [he1, show i - (k + 1) = e by omega, show i - k = e + 1 by omega]
  ring

theorem charpolyDividedDifference_self (B : Matrix (Fin m) (Fin m) K) (s : K) :
    charpolyDividedDifference B s s = B.charpoly.derivative.eval s := by
  rw [derivative_eval, sum_over_range' _ (fun n => by simp) (m + 1) (deg_lt B), charpolyDividedDifference]
  simp only [Finset.mul_sum]
  rw [swap_sum (fun k i => s ^ k * (B.charpoly.coeff i * s ^ (i - k - 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => B.charpoly.coeff i * s ^ (i - 1)) fun k hk => ?_]
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · have hk := Finset.mem_range.1 hk
    rw [mul_left_comm, ← pow_add, show k + (i - k - 1) = i - 1 by omega]

theorem tr_adj_root (B : Matrix (Fin m) (Fin m) K) (t : Fin m → K)
    (hB : B.charpoly = ∏ i, (X - C (t i))) (i0 : Fin m) (hd : ∀ j, j ≠ i0 → t i0 ≠ t j) :
    (Matrix.scalar (Fin m) (t i0) - B).adjugate.trace = B.charpoly.derivative.eval (t i0) := by
  rw [tr_adj_sum B t hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), charpolyDividedDifference_self,
    Finset.sum_eq_zero, add_zero]
  intro j hj
  have hne := hd j (Finset.ne_of_mem_erase hj)
  have h0 := sub_mul_charpolyDividedDifference B (t i0) (t j)
  have hz : ∀ i, B.charpoly.eval (t i) = 0 := fun i => by
    rw [hB, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hz, hz, sub_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)

end FramedDeformation.AdjugateTraceAtRoot
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.RootDifferenceBound
open FramedDeformation.PseudoRepStatements FramedDeformation.CharpolyCoeffDiscriminant FramedDeformation.AdjugateTraceAtRoot

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

abbrev inc (E : Cf l) : OE E →+* Ql l := (OE E).subtype

theorem norm_ell_pow_le_of_le {a c : ℕ} (h : a ≤ c) : ‖(l : Ql l)‖ ^ c ≤ ‖(l : Ql l)‖ ^ a :=
  pow_le_pow_of_le_one (norm_nonneg _) norm_l.le h

theorem norm_ell_pow_pos (a : ℕ) : 0 < ‖(l : Ql l)‖ ^ a := pow_pos (norm_pos_iff.2 l_ne) a

theorem ev_map (q : (OE E)[X]) (x : OE E) : (q.map (inc E)).eval (inc E x) = inc E (q.eval x) := by
  rw [eval_map, eval₂_at_apply]

section Maps
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

theorem tr_map (M : Matrix (Fin m) (Fin m) R) : φ M.trace = (M.map φ).trace := by
  simp [Matrix.trace, map_sum]

theorem matrix_map_pow (M : Matrix (Fin m) (Fin m) R) (n : ℕ) : (M ^ n).map φ = (M.map φ) ^ n := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]

theorem comp_trace_pow (M : Matrix (Fin m) (Fin m) R) :
    φ ∘ (fun n => (M ^ n).trace) = fun n => ((M.map φ) ^ n).trace := by
  funext n; simp only [Function.comp_apply, tr_map, matrix_map_pow]

theorem adj_map (M : Matrix (Fin m) (Fin m) R) (t : R) :
    (Matrix.scalar (Fin m) t - M).adjugate.map φ =
      (Matrix.scalar (Fin m) (φ t) - M.map φ).adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, map_sub]
  split_ifs <;> simp
end Maps

theorem split_map (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E)
    (hs : M.charpoly = ∏ i, (X - C (t i))) :
    (M.map (inc E)).charpoly = ∏ i, (X - C (inc E (t i))) := by
  rw [Matrix.charpoly_map, hs, Polynomial.map_prod]
  simp

theorem inc_dsc_trace_pow (M : Matrix (Fin m) (Fin m) (OE E)) :
    inc E (dsc m (fun n => (M ^ n).trace)) = dsc m (fun n => ((M.map (inc E)) ^ n).trace) := by
  rw [← FramedDeformation.HankelDiscriminantFunctoriality.dsc_comp_eq_map, comp_trace_pow]

theorem discr_sq_eq_det_vandermonde_pow (hm : 0 < m) (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E)
    (hs : M.charpoly = ∏ i, (X - C (t i))) :
    (inc E (dsc m (fun n => (M ^ n).trace))) ^ 2 = (Matrix.vandermonde (fun i => inc E (t i))).det ^ 4 ∧
    (inc E M.charpoly.discr) ^ 2 = (Matrix.vandermonde (fun i => inc E (t i))).det ^ 4 := by
  constructor
  · rw [inc_dsc_trace_pow, hankelVandermonde_holds (Ql l) m _ _ (split_map M t hs)]; ring
  · rw [← discV_holds (Ql l) m (fun i => inc E (t i)), ← split_map M t hs, Matrix.charpoly_map,
      discr_map (inc E) _ (Matrix.charpoly_monic M)]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hm

theorem norm_eq_of_sq {x y : Ql l} (h : x ^ 2 = y ^ 2) : ‖x‖ = ‖y‖ := by
  have h2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [← norm_pow, h, norm_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem norm_dsc_eq_norm_charpoly_discr (hm : 0 < m) (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E)
    (hs : M.charpoly = ∏ i, (X - C (t i))) :
    ‖inc E (dsc m (fun n => (M ^ n).trace))‖ = ‖inc E M.charpoly.discr‖ := by
  obtain ⟨h1, h2⟩ := discr_sq_eq_det_vandermonde_pow hm M t hs
  exact norm_eq_of_sq (h1.trans h2.symm)

def pdf (t : Fin m → Ql l) (i : Fin m) : Ql l := ∏ j ∈ Finset.univ.erase i, (t i - t j)

theorem pdf_le (t : Fin m → OE E) (i : Fin m) : ‖pdf (fun j => inc E (t j)) i‖ ≤ 1 := by
  rw [pdf, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have e : inc E (t i) - inc E (t j) = ((t i - t j : OE E) : Ql l) := rfl
  rw [e]; exact nle _

theorem pdf_bound (hm : 0 < m) (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E)
    (hs : M.charpoly = ∏ i, (X - C (t i))) (i0 : Fin m) :
    ‖inc E (dsc m (fun n => (M ^ n).trace))‖ ≤ ‖pdf (fun j => inc E (t j)) i0‖ := by
  obtain ⟨h1, -⟩ := discr_sq_eq_det_vandermonde_pow hm M t hs
  have h3 := FramedDeformation.DiscriminantRootProduct.prod_sq (fun j => inc E (t j))
  have h4 : ‖inc E (dsc m (fun n => (M ^ n).trace))‖ = ‖∏ i, pdf (fun j => inc E (t j)) i‖ :=
    norm_eq_of_sq (h1.trans h3.symm)
  rw [h4, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => pdf_le t i

end FramedDeformation.RootDifferenceBound
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DerivativeAtRootBound
open FramedDeformation.PseudoRepStatements FramedDeformation.CharpolyCoeffDiscriminant FramedDeformation.AdjugateTraceAtRoot FramedDeformation.RootDifferenceBound

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem root_eq (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E)
    (hs : M.charpoly = ∏ i, (X - C (t i))) (i0 : Fin m) :
    (hankelScaledCharpoly m (fun n => (M ^ n).trace)).eval (t i0) = 0 := by
  rw [chiT_trace_pow_eq_mul_charpoly, eval_mul, hs, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i0) (by simp), mul_zero]

theorem der_eq (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E)
    (hs : M.charpoly = ∏ i, (X - C (t i))) (i0 : Fin m) :
    inc E ((hankelScaledCharpoly m (fun n => (M ^ n).trace)).derivative.eval (t i0)) =
      inc E (dsc m (fun n => (M ^ n).trace)) * pdf (fun j => inc E (t j)) i0 := by
  rw [chiT_trace_pow_eq_mul_charpoly, derivative_C_mul, eval_mul, eval_C, map_mul, ← ev_map, ← derivative_map,
    ← Matrix.charpoly_map, split_map M t hs,
    derRoot_holds (Ql l) m (fun j => inc E (t j)) i0, pdf]

theorem der_bound (hm : 0 < m) (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E) (a : ℕ)
    (hs : M.charpoly = ∏ i, (X - C (t i))) (hd : ‖(l : Ql l)‖ ^ a ≤ ‖inc E M.charpoly.discr‖)
    (i0 : Fin m) :
    ‖(l : Ql l)‖ ^ (2 * a) ≤ ‖inc E ((hankelScaledCharpoly m (fun n => (M ^ n).trace)).derivative.eval (t i0))‖ := by
  rw [der_eq M t hs i0, norm_mul, two_mul, pow_add]
  have h1 := (norm_dsc_eq_norm_charpoly_discr hm M t hs).symm ▸ hd
  exact mul_le_mul h1 (h1.trans (pdf_bound hm M t hs i0)) (norm_ell_pow_pos a).le (norm_nonneg _)

theorem adj_fac (hm : 0 < m) (M : Matrix (Fin m) (Fin m) (OE E)) (t : Fin m → OE E) (a : ℕ)
    (hs : M.charpoly = ∏ i, (X - C (t i))) (hd : ‖(l : Ql l)‖ ^ a ≤ ‖inc E M.charpoly.discr‖)
    (i0 : Fin m) :
    ∃ (x : Fin m → OE E) (w : Fin m → Ql l),
      (Matrix.scalar (Fin m) (t i0) - M).adjugate.map (inc E) = Matrix.vecMulVec (fun p => inc E (x p)) w ∧
      (∀ q, ‖w q‖ ≤ 1) ∧ (∃ q, ‖(l : Ql l)‖ ^ 0 ≤ ‖w q‖) ∧ ∃ p, ‖(l : Ql l)‖ ^ a ≤ ‖inc E (x p)‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set B := M.map (inc E) with hBdef
  set t' : Fin m → Ql l := fun j => inc E (t j) with ht'
  have hB : B.charpoly = ∏ i, (X - C (t' i)) := split_map M t hs
  set A := (Matrix.scalar (Fin m) (t' i0) - B).adjugate with hAdef
  have hAm : (Matrix.scalar (Fin m) (t i0) - M).adjugate.map (inc E) = A := adj_map _ _ _
  have hP : ‖(l : Ql l)‖ ^ a ≤ ‖pdf t' i0‖ := ((norm_dsc_eq_norm_charpoly_discr hm M t hs).symm ▸ hd).trans (pdf_bound hm M t hs i0)
  have hP0 : pdf t' i0 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hP; exact absurd hP (not_le.2 (norm_ell_pow_pos a))
  have hdist : ∀ j, j ≠ i0 → t' i0 ≠ t' j := fun j hj h => by
    exact (Finset.prod_ne_zero_iff.1 hP0) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (sub_eq_zero.2 h)
  have htr : A.trace = pdf t' i0 := by
    rw [hAdef, tr_adj_root B t' hB i0 hdist, hB, derRoot_holds (Ql l) m t' i0, pdf]
  have hdet : (Matrix.scalar (Fin m) (t' i0) - B).det = 0 := by
    rw [← Matrix.eval_charpoly, hB, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)]
  obtain ⟨x', w', hxw⟩ := adjOne_holds (Ql l) m _ hdet
  obtain ⟨⟨p0, q0⟩, hmax⟩ := Finite.exists_max (fun pq : Fin m × Fin m => ‖A pq.1 pq.2‖)
  have htrle : ‖A.trace‖ ≤ ‖A p0 q0‖ := by
    obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      Finset.univ_nonempty (fun i => A i i)
    exact hi.trans (hmax (i, i))
  have norms_le_uniformBound : ‖(l : Ql l)‖ ^ a ≤ ‖A p0 q0‖ := hP.trans (htr ▸ htrle)
  have hA0 : A p0 q0 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at norms_le_uniformBound; exact absurd norms_le_uniformBound (not_le.2 (norm_ell_pow_pos a))
  have hAn : 0 < ‖A p0 q0‖ := norm_pos_iff.2 hA0
  refine ⟨fun p => (Matrix.scalar (Fin m) (t i0) - M).adjugate p q0, fun q => A p0 q / A p0 q0,
    ?_, fun q => ?_, ⟨q0, ?_⟩, ⟨p0, ?_⟩⟩
  · have hx : ∀ p, inc E ((Matrix.scalar (Fin m) (t i0) - M).adjugate p q0) = A p q0 := fun p => by
      rw [← hAm]; rfl
    rw [hAm]
    ext p q
    rw [Matrix.vecMulVec_apply, hx]
    have e1 : A p q * A p0 q0 = A p q0 * A p0 q := by
      simp only [hAdef, hxw, Matrix.vecMulVec_apply]; ring
    field_simp
    exact e1
  · show ‖A p0 q / A p0 q0‖ ≤ 1
    rw [norm_div]; exact div_le_one_of_le₀ (hmax (p0, q)) (norm_nonneg _)
  · show ‖(l : Ql l)‖ ^ 0 ≤ ‖A p0 q0 / A p0 q0‖
    rw [div_self hA0, norm_one, pow_zero]
  · have hx : inc E ((Matrix.scalar (Fin m) (t i0) - M).adjugate p0 q0) = A p0 q0 := by
      rw [← hAm]; rfl
    rw [hx]; exact norms_le_uniformBound

end FramedDeformation.DerivativeAtRootBound
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ExactnessAtRoot
open FramedDeformation.PseudoRepStatements FramedDeformation.CharpolyCoeffDiscriminant FramedDeformation.AdjugateTraceAtRoot FramedDeformation.RootDifferenceBound

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem pow_hom {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)} (hR : IsHom H R')
    (hR1 : R' 1 = 1) {h : G} (hh : h ∈ H) (n : ℕ) : R' (h ^ n) = R' h ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hR1]
  | succ n ih => rw [pow_succ, pow_succ, hR _ (H.pow_mem hh n) _ hh, ih]

theorem tr_comp (N P : Matrix (Fin m) (Fin m) (OE E)) :
    inc E ∘ (fun n => (N * P ^ n).trace) = fun n => (N.map (inc E) * (P.map (inc E)) ^ n).trace := by
  funext n
  simp only [Function.comp_apply, tr_map, Matrix.map_mul, matrix_map_pow]

def vecMulRowMatrix (w : Fin m → Ql l) (U : Fin m → Matrix (Fin m) (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l) :=
  Matrix.of fun a q => Matrix.vecMul w (U a) q
def mulVecColumnMatrix (x : Fin m → Ql l) (V : Fin m → Matrix (Fin m) (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l) :=
  Matrix.of fun p b => (V b *ᵥ x) p

theorem gam_at {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)} (hR : IsHom H R')
    (hR1 : R' 1 = 1) {h : G} (hh : h ∈ H) (γ γ' : Fin m → G) (hγ : ∀ a, γ a ∈ H)
    (hγ' : ∀ a, γ' a ∈ H) (t1 : OE E) (x : Fin m → OE E) (w : Fin m → Ql l)
    (hA : (Matrix.scalar (Fin m) t1 - R' h).adjugate.map (inc E) = Matrix.vecMulVec (fun p => inc E (x p)) w)
    (g : G) (hg : g ∈ H) :
    ((gammaWordMatrix m (trR R') h γ γ' g).map (eval t1)).map (inc E) =
      inc E (dsc m (fun n => (R' h ^ n).trace)) •
        (vecMulRowMatrix w (fun a => (R' (γ' a)).map (inc E)) * (R' g).map (inc E) *
          mulVecColumnMatrix (fun p => inc E (x p)) (fun b => (R' (γ b)).map (inc E))) := by
  ext a b
  rw [Matrix.smul_apply, vecMulRowMatrix, mulVecColumnMatrix, vecMul_mul_mulVec_apply, ← trace_vecMulVec₂, ← hA, adj_map, smul_eq_mul]
  have hw : wordValueFamily m (trR R') h γ γ' g a b = fun n => ((R' (γ' a) * R' g * R' (γ b)) * R' h ^ n).trace := by
    funext n
    simp only [wordValueFamily, trR, FramedDeformation.DefiniteSystemTruncation.conditionalWord, if_true]
    rw [hR _ (H.mul_mem (hγ' a) hg) _ (H.mul_mem (hγ b) (H.pow_mem hh n)), hR _ (hγ' a) _ hg,
      hR _ (hγ b) _ (H.pow_mem hh n), pow_hom hR hR1 hh, Matrix.mul_assoc (R' (γ' a) * R' g)]
  have hv : hvT (trR R') h = fun n => (R' h ^ n).trace := by
    funext n; simp only [hvT, trR, pow_hom hR hR1 hh]
  simp only [Matrix.map_apply, gammaWordMatrix, gam, Matrix.of_apply]
  rw [hw, hv, ← ev_map, ← FramedDeformation.HankelDiscriminantFunctoriality.gpol_comp_eq_map, comp_trace_pow, tr_comp, gpol_trace_eval_eq_dsc_mul_trace_adjugate, inc_dsc_trace_pow]
  simp only [Matrix.map_mul]

theorem exact_at {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)} (hm : 0 < m) (hR : IsHom H R')
    (hR1 : R' 1 = 1) {h : G} (hh : h ∈ H) (γ γ' : Fin m → G) (hγ : ∀ a, γ a ∈ H)
    (hγ' : ∀ a, γ' a ∈ H) (t1 : OE E) (x : Fin m → OE E) (w : Fin m → Ql l)
    (hA : (Matrix.scalar (Fin m) t1 - R' h).adjugate.map (inc E) = Matrix.vecMulVec (fun p => inc E (x p)) w)
    (g : G) (hg : g ∈ H) :
    (Matrix.of fun p b => (R' (γ b) *ᵥ x) p) * ((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).adjugate *
        (gammaWordMatrix m (trR R') h γ γ' g).map (eval t1) * (Matrix.of fun p b => (R' (γ b) *ᵥ x) p).adjugate =
      ((((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).det * (Matrix.of fun p b => (R' (γ b) *ᵥ x) p).det) •
        R' g) := by
  have hV : (inc E).mapMatrix (Matrix.of fun p b => (R' (γ b) *ᵥ x) p) =
      mulVecColumnMatrix (fun p => inc E (x p)) (fun b => (R' (γ b)).map (inc E)) := by
    ext p b
    simp [mulVecColumnMatrix, Matrix.mulVec, dotProduct, map_sum]
  have h1 := gam_at hR hR1 hh γ γ' hγ hγ' t1 x w hA 1 (H.one_mem)
  have hg' := gam_at hR hR1 hh γ γ' hγ hγ' t1 x w hA g hg
  rw [hR1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h1
  rw [← RingHom.mapMatrix_apply] at h1 hg'
  have key : (inc E).mapMatrix ((Matrix.of fun p b => (R' (γ b) *ᵥ x) p) *
        ((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).adjugate *
        (gammaWordMatrix m (trR R') h γ γ' g).map (eval t1) * (Matrix.of fun p b => (R' (γ b) *ᵥ x) p).adjugate) =
      (inc E).mapMatrix ((((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).det *
        (Matrix.of fun p b => (R' (γ b) *ᵥ x) p).det) • R' g) := by
    rw [map_mul, map_mul, map_mul, RingHom.map_adjugate, RingHom.map_adjugate, FramedDeformation.HankelDiscriminantFunctoriality.mapMatrix_smul,
      map_mul, RingHom.map_det, RingHom.map_det, hV, h1, hg']
    exact exact_alg hm _ _ _ _
  exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun key i) j)

end FramedDeformation.ExactnessAtRoot
end
end
section

open scoped Matrix

theorem FramedDeformation.PseudoRepStatements.gramBasisChoice_holds : FramedDeformation.PseudoRepStatements.T.GramBasisChoice := by
  intro l _ m ι _ _ B x a b hm hcard hB _ ha hb
  obtain ⟨p0, hb⟩ := hb
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hcard]; exact Nat.mul_pos hm hm)
  obtain ⟨σ, hσ⟩ := FramedDeformation.GramBasisSelection.gen B x hB (by rw [hcard, Fintype.card_fin]) p0
  refine ⟨σ, le_trans ?_ hσ⟩
  have ha' : ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ a ≤ ‖(FramedDeformation.GramSpanDeterminant.gram B).det‖ := ha
  calc ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ (m * (a + b)) = (‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ a * ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ b) ^ m := by
        rw [← pow_add, ← pow_mul, mul_comm]
    _ ≤ (‖(FramedDeformation.GramSpanDeterminant.gram B).det‖ * ‖x p0‖) ^ m :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul ha' hb (by positivity) (norm_nonneg _)) m
    _ = _ := by rw [Fintype.card_fin, norm_mul]

end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.PseudoRepSetup
open FramedDeformation.PseudoRepStatements FramedDeformation.CharpolyCoeffDiscriminant FramedDeformation.AdjugateTraceAtRoot FramedDeformation.RootDifferenceBound FramedDeformation.DerivativeAtRootBound FramedDeformation.ExactnessAtRoot

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem hv_eq {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)} (hR : IsHom H R')
    (hR1 : R' 1 = 1) {h : G} (hh : h ∈ H) : hvT (trR R') h = fun n => (R' h ^ n).trace := by
  funext n; simp only [hvT, trR, pow_hom hR hR1 hh]

theorem gram_eq {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)} (hR : IsHom H R')
    (g : Fin m × Fin m → G) (hg : ∀ i, g i ∈ H) :
    (Matrix.of fun i i' => ((R' (g i)).map (inc E) * (R' (g i')).map (inc E)).trace) =
      Matrix.of fun i i' => ((R' (g i * g i')).trace : Ql l) := by
  ext i i'
  simp only [Matrix.of_apply]
  rw [hR _ (hg i) _ (hg i'), ← Matrix.map_mul, ← tr_map]; rfl

theorem gram_tr (B : Fin m × Fin m → Matrix (Fin m) (Fin m) (Ql l)) :
    (Matrix.of fun i i' => ((B i)ᵀ * (B i')ᵀ).trace) = Matrix.of fun i i' => (B i * B i').trace := by
  ext i i'
  simp only [Matrix.of_apply]
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

theorem of_transpose_mulVec_eq_transpose (w : Fin m → Ql l) (U : Fin m → Matrix (Fin m) (Fin m) (Ql l)) :
    (Matrix.of fun p q => ((U q)ᵀ *ᵥ w) p) = (vecMulRowMatrix w U)ᵀ := by
  ext p q
  simp only [Matrix.of_apply, Matrix.transpose_apply, vecMulRowMatrix, Matrix.mulVec_transpose]

theorem setup_main : T.Setup := by
  intro l _ m E a H R' _ hm hR hR1 ⟨g, hgH, hgram⟩ ⟨h, hh, t, hdisc, hs⟩
  have hd : ‖(l : Ql l)‖ ^ a ≤ ‖inc E (R' h).charpoly.discr‖ := hdisc
  obtain ⟨x, w, hA, hw1, hw0, hxb⟩ := adj_fac hm (R' h) t a hs hd ⟨0, hm⟩
  have hcard : Fintype.card (Fin m × Fin m) = m * m := by simp
  have hg1 : ‖(l : Ql l)‖ ^ a ≤ ‖(Matrix.of fun i i' =>
      ((R' (g i)).map (inc E) * (R' (g i')).map (inc E)).trace).det‖ := by
    rw [gram_eq hR g hgH]; exact hgram
  obtain ⟨σ, hσ⟩ := gramBasisChoice_holds l m (Fin m × Fin m) (fun i => (R' (g i)).map (inc E))
    (fun p => inc E (x p)) a a hm hcard (fun _ _ _ => nle _) (fun _ => nle _) hg1 hxb
  obtain ⟨σ', hσ'⟩ := gramBasisChoice_holds l m (Fin m × Fin m) (fun i => ((R' (g i)).map (inc E))ᵀ)
    w a 0 hm hcard (fun _ _ _ => nle _) hw1 (by rw [gram_tr]; exact hg1) hw0
  have hγ : ∀ b, g (σ b) ∈ H := fun b => hgH _
  have hγ' : ∀ b, g (σ' b) ∈ H := fun b => hgH _
  have hV : (inc E).mapMatrix (Matrix.of fun p b => (R' (g (σ b)) *ᵥ x) p) =
      mulVecColumnMatrix (fun p => inc E (x p)) (fun b => (R' (g (σ b))).map (inc E)) := by
    ext p b
    simp [mulVecColumnMatrix, Matrix.mulVec, dotProduct]
  have hX : ‖(l : Ql l)‖ ^ (m * (a + a)) ≤
      ‖(mulVecColumnMatrix (fun p => inc E (x p)) (fun b => (R' (g (σ b))).map (inc E))).det‖ := hσ
  have hW : ‖(l : Ql l)‖ ^ (m * (a + 0)) ≤
      ‖(vecMulRowMatrix w (fun b => (R' (g (σ' b))).map (inc E))).det‖ := by
    rw [← Matrix.det_transpose, ← of_transpose_mulVec_eq_transpose]; exact hσ'
  have h1 := gam_at hR hR1 hh (fun b => g (σ b)) (fun b => g (σ' b)) hγ hγ' (t ⟨0, hm⟩) x w hA 1 H.one_mem
  rw [hR1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h1
  have hD : ‖(l : Ql l)‖ ^ a ≤ ‖inc E (dsc m (fun n => (R' h ^ n).trace))‖ := by
    rw [norm_dsc_eq_norm_charpoly_discr hm (R' h) t hs]; exact hd
  refine ⟨⟨h, fun b => g (σ b), fun b => g (σ' b), t ⟨0, hm⟩,
    Matrix.of fun p b => (R' (g (σ b)) *ᵥ x) p, 4 * m * a + 2 * a, hh, hγ, hγ', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hv_eq hR hR1 hh]; exact root_eq (R' h) t hs _
  · rw [hv_eq hR hR1 hh]
    exact (norm_ell_pow_le_of_le (by omega)).trans (der_bound hm (R' h) t a hs hd _)
  · rw [hv_eq hR hR1 hh]; exact (norm_ell_pow_le_of_le (by omega)).trans hD
  · show _ ≤ ‖inc E _‖
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, Matrix.det_smul, Matrix.det_mul, norm_mul,
      norm_mul, norm_pow, Fintype.card_fin]
    have e : 4 * m * a + 2 * a = 2 * a + (a * m + m * (a + 0) + m * (a + a)) := by ring
    rw [e, pow_add, pow_add, pow_add, pow_mul]
    refine le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      (pow_le_one₀ (norm_nonneg _) norm_l.le))) ?_
    rw [← mul_assoc]
    refine mul_le_mul (mul_le_mul (by rw [pow_mul]; exact pow_le_pow_left₀ (norm_ell_pow_pos a).le hD m) hW (norm_ell_pow_pos _).le
      (by positivity)) hX (norm_ell_pow_pos _).le (by positivity)
  · show _ ≤ ‖inc E _‖
    rw [RingHom.map_det, hV]
    exact (norm_ell_pow_le_of_le (by nlinarith)).trans hX
  · intro g0 hg0
    exact exact_at hm hR hR1 hh _ _ hγ hγ' _ x w hA g0 hg0

end FramedDeformation.PseudoRepSetup
end
end
section

theorem FramedDeformation.PseudoRepStatements.setup_holds : FramedDeformation.PseudoRepStatements.T.Setup := FramedDeformation.PseudoRepSetup.setup_main

end
section

namespace FramedDeformation.RepresentationFromTracesOfSetup

theorem representationFromTraces_of_setup (hS : FramedDeformation.PseudoRepStatements.T.Setup) : FramedDeformation.DefiniteSystemTruncation.T.RepresentationFromTraces :=
  FramedDeformation.PseudoRepStatements.representationFromTraces_of hS
    (FramedDeformation.TraceIdentityProof.trId_of FramedDeformation.HankelDiscriminantFunctoriality.mapF_holds FramedDeformation.PseudoRepStatements.hankelCayleyHamilton_holds FramedDeformation.PseudoRepStatements.hankelVandermonde_holds
      FramedDeformation.PseudoRepStatements.adjExp_holds FramedDeformation.PseudoRepStatements.adjOne_holds FramedDeformation.PseudoRepStatements.gamId_holds FramedDeformation.PseudoRepStatements.divTr_holds)
    FramedDeformation.HankelDiscriminantFunctoriality.mapF_holds (FramedDeformation.PseudoRepLiftAssembly.core_of FramedDeformation.PseudoRepStatements.newton_holds₂)

end FramedDeformation.RepresentationFromTracesOfSetup

theorem FramedDeformation.DefiniteSystemTruncation.representationFromTraces_holds : FramedDeformation.DefiniteSystemTruncation.T.RepresentationFromTraces := FramedDeformation.RepresentationFromTracesOfSetup.representationFromTraces_of_setup FramedDeformation.PseudoRepStatements.setup_holds

end
