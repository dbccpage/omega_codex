import Gln.ZilberPink.SiegelEffective.EffectiveHeightGeometry.ScaleBounds
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Endomorphisms
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part02
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part01
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Geometry
import Gln.ZilberPink.Siegel.HeightBound.HodgeTensors.PositiveWeightPart
import Gln.ZilberPink.Siegel.HeightBound.HodgeTensors.HolomorphicEquation
import Gln.ZilberPink.Siegel.HeightBound.Generation.Part02
import Gln.ZilberPink.Siegel.HeightBound.HodgeTensors.HodgeAlongShortWords
import Gln.ZilberPink.Siegel.HeightBound.HodgeTensors.AdmissibleAlgebra
import Gln.ZilberPink.Siegel.HeightBound.Endomorphisms.Action
import Gln.ZilberPink.Siegel.HeightBound.Generation.Geometry
set_option autoImplicit false
noncomputable section
section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def EffectiveOperatorIdentity : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    pl3 a = pl3 a * (r₀ • 1 + r₁ • b) * pl3 b
open Polynomial in
theorem ops_n : EffectiveOperatorIdentity := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have e3 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have e4 := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at e3
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at e4
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 e4
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 e3 e4
  rw [hq] at e2 e3
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) e3
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 e4
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : pl3 a * u = 0 := by rw [pl3, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => pl3 a * z) e4
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (pl3 a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
end

section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem equivariantHeightBound_n : L1 → EffectiveEquivarianceBound → AdjointTensorIdentities → EffectiveOperatorIdentity → FHn := by
  intro l1 eq1 _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := eq1 g R₀ hR hg₀
  set m : ℝ := (Fintype.card (SymplecticIndex g × SymplecticIndex g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.exists_const_mul_pow_le_pow ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 1 hg₀)
    have b1 := fun j => SiegelEffective.LeR.atom (j := j) (zero_le_one.trans hC) (SiegelEffective.upR (k := 1) b₀)
    have b2 := fun j => SiegelEffective.LeR.lit (j := j) (R := SiegelEffective.E 1 R₀) (b₁)
    have b3 := fun j => SiegelEffective.LeR.lit (j := j) (R := SiegelEffective.E 1 R₀) (b₂)
    refine SiegelEffective.up (SiegelEffective.step (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun y => ⟨fun w => pl3 (AdTensorDifference (HolomorphicComplexStructure (sym w)) (HolomorphicComplexStructure (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : HasEntireEntries fun _ : SymmetricCoordinateSpace g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.step (4 * I)).step (2 * I)
    exact fun p q => (df_ad.mul h1 p q).sub (h1.mul df_ad p q)
  change (AdTensorDifference (cx (sym w)) (cx (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (cx (sym w)) →
    _ ∧ (_ → Bd _ ((AdTensorDifference (cx (sym w)) (cx (sym w)) ^ 2) y))
  have hτ : sym w ∈ siegel g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (cx τ) * toC (cx τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := Dd_commutator (HolomorphicComplexStructure τ) (toC (cx τ))
  rw [Jh_commutator_complexStructure l1 hτ, Dd_smul_smul, Dd_sub_sub] at hb
  have hr := Dd_map_ofReal (cx τ)
  have o1 : ∀ B, Bd B (cx τ) → EntrywiseOperatorBound (4 * m * B) (AdTensorDifference (toC (cx τ)) (toC (cx τ))) := fun B h => Ob_Dd_of_Bd (bd_ofReal.2 h)
  have q1 := Dd_poly_eq_zero_of_mul_self_eq_neg_one _ hsq
  have q2 := Dd_poly_eq_zero_of_mul_self_eq_neg_one _ (Jh_mul_self τ)
  have o2 : ∀ B, Bd B (HolomorphicComplexStructure τ) → EntrywiseOperatorBound (4 * m * B) (AdTensorDifference (HolomorphicComplexStructure τ) (HolomorphicComplexStructure τ)) := fun B h => Ob_Dd_of_Bd h
  generalize AdTensorDifference (toC (cx τ)) (toC (cx τ)) = D at *
  generalize AdTensorDifference (HolomorphicComplexStructure τ) (HolomorphicComplexStructure τ) = E at *
  generalize AdTensorDifference (cx τ) (cx τ) = D₀ at *
  have k1 := ops _ E D q1 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have k2 := ops _ D E q2 (by rw [← hb]; noncomm_ring)
  have k3 : pl3 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [pl3, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB hJ => ?_⟩
  · have z : (0 : MatrixTensorSquare₂ g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [k1, Module.End.mul_apply, k3, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have hτB := (hE τ hτ).2.1 B (by linarith) hJ
  have hJh : Bd (2 * (C * B ^ 2)) (HolomorphicComplexStructure τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : Pt g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (bd_one i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [hτB i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have oE : EntrywiseOperatorBound K E := o2 _ hJh
  have oD : EntrywiseOperatorBound K D := o1 _ (bd_mono hJ (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have hK3 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((entrywiseOperatorBound_cubic oE).mono (le_trans ?_ hK1)) μ _ (bd_ofReal.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right hK3 (by nlinarith)
  · have o3 := ((entrywiseOperatorBound_cubic oD).mul ((entrywiseOperatorBound_one.smul r₀).add (oE.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hK3) hK1)
    have h1 := o3 μ _ hF p q
    rw [← Module.End.mul_apply, ← k2, k3] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
end

section
set_option linter.deprecated false
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
open SiegelZilberPink.SiegelHeightBound.G
theorem exists_mul_add_le_two_pow₂ (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem effectiveGroupBoundFirst_of : L5 → SpecialDomainsAdmissible → HarnackDiscSiegel → HodgeFormComparison → EffectiveTensorProjectorBound → EffectiveGroupBoundFirst := by
  intro l5 l11 ha2 eq1 tensor_projector_bound_of_parts g c₀ R₀ hR hg₀ hc₀₀
  obtain ⟨C0, -, hE⟩ := eq1 g
  obtain ⟨C, b₀, hC, hT⟩ := tensor_projector_bound_of_parts g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := SiegelEffective.exists_const_mul_pow_le_pow (16 * C) 4
  set n := Fintype.card (SymplecticIndex g × SymplecticIndex g) * Fintype.card (SymplecticIndex g × SymplecticIndex g) with hn
  obtain ⟨m, e₀, hm⟩ := exists_mul_add_le_two_pow₂ (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have hDm : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := SiegelEffective.exists_const_mul_pow_le_pow p 1
  obtain ⟨c3, e₃, h3⟩ := SiegelEffective.exists_const_mul_pow_le_pow ((D + 6) ^ c₀) c₀
  refine ⟨c2 + c3, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 2 hg₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 2 hc₀₀)
    have b2 := fun j => SiegelEffective.LeR.atom (j := j) (zero_le_one.trans hC) (SiegelEffective.upR (k := 2) b₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ hYZ => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨b1, b2, b3, b4, b5⟩ := hG.base
  have hY := hG.two
  have hR := b1.1
  have hZ1 : 1 ≤ Z := by linarith
  set E := Real.exp Z with hE'
  have hZE : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hE1 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 hYZ
  have hY1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hJ
  have q1 : 18 * E ≤ q := Nat.le_ceil _
  have J1 : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have J0 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hQ0 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 J0
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have q2 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have J2 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hE1
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hQ0, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul q2 J2 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul b3 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hQ0, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [b2, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : MatrixTensorSquare₂ g ℤ, j < J → Bd (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, Adm' 𝔥 (τ false) ∧ IsProj 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + c3) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.est j (q * J) (mul_pos q0 J0)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((l11 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, hv⟩ := ((l5 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have a4 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := ha2 g a b1 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, b2, ← b5] at e1
    have e2 := ((hE _ (hG.fam.mem _ b4 false)).2.2.2 _ a1.1.1).2
    have e3 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨bd_mono ((hT 𝔥 _ N v hN hv).2.2.1 _ (by linarith) e3) ?_, τ, hτ1, hτ2, 𝔥, N, a1, hv, ?_⟩⟩
    · have a5 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := a4.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (hDm.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) a5 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at a4
      exact (a4.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ hZ1 (by omega))
  choose v hv using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : MatrixTensorSquare₂ g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    exists_constant_on_large_finset J v (E ^ p) E (one_le_pow₀ hE1) (by linarith) (fun j hj => (hv j hj).1) (by
    refine le_trans ?_ J1
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨j0, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 J0).ne')).1 h
  · refine bd_mono ((p2 j0 hj0).2 ▸ (hv j0 (p2 j0 hj0).1).1) ?_
    rw [hE', ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hZ1 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (hv j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem effectiveGroupBoundSecond_of : L1 → L2 → EffectiveGramBound → AdjointTensorIdentities → EffectiveSpanBound → CommutingComplexStructuresLimit → EffectiveGroupBoundSecond := by
  intro l1 l2 gram _ spn fcl g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := spn g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) (SiegelEffective.E 1 R₀) (hR.E 1) (SiegelEffective.step0 hR (SiegelEffective.Le.card4 (SiegelEffective.Le.atom hg₀)))
  rw [SiegelEffective.E_E] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (SymplecticIndex g × SymplecticIndex g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := SiegelEffective.exists_const_mul_pow_le_pow (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 2 hg₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 2) b₁)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 2) b₂)
    refine SiegelEffective.up (SiegelEffective.step (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB hSh hv τ hτ hJ h0 hη hw
  obtain ⟨hbd, n, w, hn, hwd, hli, hsp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hv fun a ha => by
    have h := hSh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → MatrixTensorSquare₂ g ℤ := fun γ => AdjointTensor (ρ false γ) * v * AdjointTensor (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, adjointTensor_one, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, AdjointTensor (ρ false γ) * z * AdjointTensor (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, adjointTensor_mul, mul_assoc]⟩
  have hW : realSpanTensor (Set.range y) = Submodule.span ℝ (Set.range fun i => tR (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := hsp γ (hA' γ)
      rwa [realSpanTensor, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (AdTensorDifference (cx (τ false)) (cx (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (realSpanTensor (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((fcl g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (AdTensorDifference (cx (τ' false)) (cx (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (realSpanTensor (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [Dd_sub_sub, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have hB2 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have hKt := gram_abs_coeff_le_of_entryBound_sum ((hg _ hB2).1 n) (fun i => y (w i)) (fun i => bd_mono (hbd _ _ (hwd i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at hKt
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => projector_idempotent_and_mul_eq _ (Dd_poly_eq_zero_of_mul_self_eq_neg_one _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, Bd ε (piE (AdTensorDifference (cx (τ' false)) (cx (τ' false))) (tR (y (w i))))) →
      ∀ i, piE (AdTensorDifference (cx (τ' false)) (cx (τ' false))) (tR (y (w i))) = 0 := by
    intro τ' hτ'
    refine idem_zero _ _ (hq τ' hτ').1 (fun i => ?_) K ε hKt ?_
    · rw [← hW, projector_apply_eq_polynomial]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have hτ0 := hz τ hτ fun i p q => by
    obtain ⟨L, hL1, hL2, hL3⟩ := hwd i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact hL1.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← hL3, List.prod_inv_reverse]⟩
    rw [map_inv, (act_mem_siegel_and_complexStructure_act l2 _ (F.mem τ hτ false)).2] at h1
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, b1, b2⟩ := hbd _ _ (hwd i)
    refine le_trans (small_at _ _ v hm hB hJ (bd_mono b1 hBe) (bd_mono b2 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) hη0).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → Pt g => cx (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have hall := conn_zero F.conn (fun τ' i => piE (AdTensorDifference (cx (τ' false)) (cx (τ' false))) (tR (y (w i))))
    (fun i => (continuous_projector_adTensorDifference (tR (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ hτ0
  intro τ' hτ'
  have h2 : piE (AdTensorDifference (cx (τ' false)) (cx (τ' false))) (tR v) = 0 := by
    have h3 : tR v ∈ realSpanTensor (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (hall τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
end

section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exists_exponent_mul_exp_le_exp_pow (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have hW0 : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.exists_const_mul_pow_le_pow (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have hZ : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ hZ (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ hZ (Nat.succ_ne_zero _)
  have h6 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (h6.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem effective_group_bound_of : AxSchanuelOnArc.J2 → L4 → SpecialDomainsAdmissible → EffectiveEquivarianceBound → ChainLengthBound → TensorProjectorBound → VanishingPropagationAlongChain → FHn → EffectiveGroupBoundFirst → EffectiveGroupBoundSecond → GNn := by
  intro j2 l4 l11 eq1 ch t3 prop fh gn1 gn2 g c₀ R₀ hR hg₀ hc₀₀
  obtain ⟨C, b₀, hC, hE⟩ := eq1 g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := t3 g
  obtain ⟨cF, b₃, hF⟩ := fh g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := gn1 g c₀ R₀ hR hg₀ hc₀₀
  obtain ⟨c₂, b₂, h₂⟩ := gn2 g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := exists_exponent_mul_exp_le_exp_pow ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 3) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 3) b₂)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 3) b₃)
    have b3 := fun j => SiegelEffective.LeR.atom (j := j) (zero_le_one.trans hC) (SiegelEffective.upR (k := 3) b₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨hYZ, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, hv, hall⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb hYZ
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, hτe, 𝔥, N, h𝔥, hpr, hN⟩ := hall t₁ ht₁
  have F := D.fam
  obtain ⟨hok, hc0, -, hτ₀, h0⟩ := D.base
  rw [← hc0] at h0
  have hS₀ := F.mem τ₀ hτ₀ false
  have hS := F.mem τ hτ false
  have nor : ∀ (t : Pt g) (𝔩 : Lie g), Adm' 𝔩 t → Nor 𝔩 t := fun t 𝔩 h => ((l11 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h𝔥, ⟨hpr.1, fun X => ⟨app v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have hkY : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h2k : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_le_exp k').trans (Real.exp_le_exp.2 hkY)
  have h1k : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have hZ0 : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have hU1 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have hB2 : 2 ≤ B := hU1.trans (le_exp' U)
  have eY : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have b1 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact le_exp' C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have b2 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact le_exp' 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have b3 : Bd B v := bd_mono hv (Real.exp_le_exp.2 (by nlinarith))
  have hJ : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ siegel g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → Bd B (cx t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine bd_mono ((((hE _ hS₀).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ b2)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h2k (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, hΦ2⟩ := hF (tR v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen hB2 (fun γ hγ => by
      have h := (((hE _ hS₀).2.2.2 _ (F.mem _ (F.stab γ τ₀ hτ₀) false)).2 _ eY (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨bd_mono h.1 b1, bd_mono h.2 b1⟩) b3 τ hτ
    (hJ 0 (Nat.zero_le _) _ hS (by
      rw [hτe]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ hok (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (nor _ _ h𝔥) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a hok).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : act (ρ false γ).1 (τ false) ∈ siegel g := F.mem _ (F.stab γ τ hτ) false
      have hw : sym (actV (ρ false γ) (a.β t₁)) = act (ρ false γ).1 (τ false) := by
        rw [actV, ← hτe, (j2 g).1 _ hS']
      have hw' : actV (ρ false γ) (a.β t₁) ∈ HS g := by
        change sym _ ∈ siegel g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P hok (hΦ p q) hst
        (fun w hw he => ((hΦ2 w hw).2 B B hB2 (hJ k' le_rfl _ hw he)).1 (bd_cast.2 b3) p q)
        (fun z hz => by
          obtain ⟨z1, t, ht, z2, 𝔩, N', z3, z4, -⟩ := hall z hz
          have h1 := (hT 𝔩 _ N' v (nor _ _ z3) z4).1
          have h2 := F.mem t ht false
          rw [z2] at h1 h2
          exact ⟨z1, by rw [(hΦ2 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((hΦ2 _ hw').2 B _ hB2 (hJ k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h𝔥.1.2.1,
    ((l4 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (nor _ _ h𝔥) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
end

section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem fin_n (spn : EffectiveSpanBound) (gp : GPn) (g c₁ c₂ R₀ : ℕ) (hR : SiegelEffective.Big R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ SiegelEffective.E 4 R₀)
    (b₂ : c₂ ≤ SiegelEffective.E 4 R₀) : ∃ c : ℕ, c ≤ SiegelEffective.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* Sp g) (A : Set G)
    (y : MatrixTensorSquare₂ g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, Cong 4 (σ γ).1 1) → (∀ γ, Cong 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → Bd (Real.exp Y ^ c₁) y → GeneratorsBounded σ A (Real.exp Y ^ c₁) → GeneratorsBounded σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ Nb → ∀ v v' : MatrixTensorSquare₂ g ℤ, ((∀ γ, DvdEntries l (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ * v - v' * (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹))) →
        l ∣ m) → Frac K c fun γ => DvdEntries l (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ * v - v' * (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, spn⟩ := spn g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.exists_const_mul_pow_le_pow (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₂)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₃)
    have b3 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₄)
    refine SiegelEffective.up (SiegelEffective.step (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 m2 => ?_⟩
  obtain ⟨b, -⟩ := spn G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨Nb, n1, n2, n3⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (linearModFour_adjointTensor_mul σ σ' f f' y) (hB.trans (le_pow_succ_of_two_le hB _))
    fun k γ hw => bd_mono (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * Nb, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul m2 n2 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (n3 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (frac_mono (fun _ k => k) (by omega))
theorem small_of_admissible_core (en : EffectiveNormaliserIdealBound) (gn : GNn) (g c₀ R₀ : ℕ) (hR : SiegelEffective.Big R₀) (hg₀ : g ≤ R₀) (hc₀₀ : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ SiegelEffective.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ),
    Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, Adm' 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → Small (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, gn⟩ := gn g c₀ R₀ hR hg₀ hc₀₀
  refine ⟨(c₂ + 2) * c₁, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₂)
    refine SiegelEffective.up (SiegelEffective.step (k := 4) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, 𝔥', N, h1, h2, h3, h4⟩ := gn G ρ 𝒯 A a τ₀ Y D hb
  refine small_mono ?_ (en G ρ 𝒯 𝔥 𝔥' N D.fam s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have h6 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem sizes_n (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.exists_const_mul_pow_le_pow C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem effectiveGroupBoundFourth_of : L2 → SpecialDomainsAdmissible → EffectiveEquivarianceBound → AdjointTensorIdentities → EffectiveSpanBound → TensorProjectorBound → GPn → R2n → EffectiveNormaliserIdealBound → GNn → ChangeOfFrame → EffectiveOneBranchSecondType := fun l2 l11 eq1 _ spn t3 gp r2 en gn gmv g c₀ R₀ hR hg₀ hc₀₀ => by
  obtain ⟨C, b₀, hC, eq1⟩ := eq1 g R₀ hR hg₀
  obtain ⟨_, -, t3⟩ := t3 g
  obtain ⟨c₁, e₁, sz⟩ := sizes_n C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := fin_n spn gp g c₁ c₂ R₀ hR hg₀ (by
    have b0 := fun j => SiegelEffective.LeR.atom (j := j) (zero_le_one.trans hC) (SiegelEffective.upR (k := 1) b₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)) b₂
  obtain ⟨c₄, b₄, sml⟩ := small_of_admissible_core en gn g c₀ R₀ hR hg₀ hc₀₀
  refine ⟨2 * (c₃ + c₄), (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 5) b₃)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 5) b₄)
    refine SiegelEffective.up (SiegelEffective.step (k := 5) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 t3' => ?_⟩
  have D' := (gmv g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (gmv g).2 α _ ha.1.1
  obtain ⟨𝔥', hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3 𝔥 _ N v ((l11 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α 𝔥' hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_exp D'.two
  obtain ⟨z1, -, z3, z4⟩ := sz _ hE
  have m0 := D.fam.mem _ D.base.2.2.2.1 false
  have m1 := (act_mem_siegel_and_complexStructure_act l2 α m0).1
  have hb' := bd_mono hb le
  have bd : ∀ γ : Sp g, Eqv (Real.exp (Y + 1)) (act α.1 (τ₀ false)) (act γ.1 (act α.1 (τ₀ false))) → _ := fun γ h =>
    (((eq1 _ m1).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : GeneratorsBounded (conjugateHom₂ α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨bd_mono (bd _ (D'.eq x hx false)).1 z3, bd_mono (bd _ (D'.eq x hx false)).2 z3⟩
  have e : ∀ γ, (conjugateHom₂ α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, symplectic_val_mul_inv]; rfl
  have bT : Bd (Real.exp (Y + 1) ^ c₁) (adT ((conjugateHom₂ α (ρ false) T).1 - 1)) := by
    refine bd_mono (entryBound_adTensor (bd_sub (bd _ ?_).1 bd_one)) z4
    have k := (((eq1 _ m0).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 _ m0).1).2 _ (by linarith [two_exp hY]) hT).2.1 _ le
    have := (((eq1 _ m0).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← act_mul l2 _ _ m0, conjugateHom_apply, inv_mul_cancel_right, act_mul l2 _ _ m0]
  refine (r2 G _ _ A _ T 𝔥' N _ D'.fam D.gen (hE.trans z1) sh bT (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((l11 g _).2.1 𝔥' ha'.1).1 hp' (hN.trans (le.trans z1))).imp
    (fun h => g1 _ (small_mono (up hY (by omega)) (sml G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ 𝔥' ha' h)))
    fun ⟨m, k1, k2, k3⟩ => ?_
  · simpa [conjugateHom_apply] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * symplectic_val_inv_mul α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : Sp g, spR ℤ γ = γ.1 := fun γ => by ext; simp [spR]
    have := isSymplecticLie_AdR α _ t3'
    rwa [AdR, z, z] at this
  · obtain ⟨Nb, n1, n2, n3⟩ := fin G _ _ A _ _ K m D.gen (D'.fam.four false) (D'.fam.four false) D'.two
      (hE.trans z1) bT sh sh k1 k2
    refine ⟨Nb, n1, n2.trans (Real.exp_le_exp.2 ?_), fun l hl hd => frac_mono (fun γ h => ?_) (by omega)
      (n3 l hl hd _ _ fun h => k3 l fun γ => by simpa only [conj_sub] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [conj_sub, e, ← adjointTensor_conj_adTensor]
      convert dvdEntries_mul_right (dvdEntries_mul_left (AdjointTensor α) h) (AdjointTensor α⁻¹) using 1
      generalize adT ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) AdjointTensor α * x * adjointTensor_inv_mul α * v * AdjointTensor α⁻¹ - AdjointTensor α * v * adjointTensor_inv_mul α * x * AdjointTensor α⁻¹
theorem effectiveGroupBoundThird_of : L2 → SpecialDomainsAdmissible → EffectiveEquivarianceBound → AdjointTensorIdentities → EffectiveSpanBound → TensorProjectorBound → GPn → CommutingComplexStructuresLimit → R1n → EffectiveNormaliserIdealBound → GNn → ChangeOfFrame → EffectiveOneBranchFirstType := fun l2 l11 eq1 _ spn t3 gp fc r1 en gn gmv g c₀ R₀ hR hg₀ hc₀₀ => by
  obtain ⟨C, b₀, hC, eq1⟩ := eq1 g R₀ hR hg₀
  obtain ⟨_, -, t3⟩ := t3 g
  obtain ⟨c₁, e₁, sz⟩ := sizes_n C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := fin_n spn gp g c₁ c₂ R₀ hR hg₀ (by
    have b0 := fun j => SiegelEffective.LeR.atom (j := j) (zero_le_one.trans hC) (SiegelEffective.upR (k := 1) b₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)) b₂
  obtain ⟨c₄, b₄, sml⟩ := small_of_admissible_core en gn g c₀ R₀ hR hg₀ hc₀₀
  refine ⟨2 * (c₃ + c₄), (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 5) b₃)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 5) b₄)
    refine SiegelEffective.up (SiegelEffective.step (k := 5) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN mb cl q0 q1 ne => ?_⟩
  let β : Bool → Sp g := fun j => cond j (α * κ⁻¹) α
  have D' := (gmv g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (gmv g).2 α _ ha.1.1
  obtain ⟨𝔥', hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3 𝔥 _ N v ((l11 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α 𝔥' hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_exp D'.two
  have hE' : 1 ≤ Real.exp Y := by linarith [two_exp hY]
  obtain ⟨z1, z2, z3, -⟩ := sz _ hE
  have m0 := D.fam.mem _ D.base.2.2.2.1
  have m1 := D'.fam.mem _ D'.base.2.2.2.1
  have mb' := (act_mem_siegel_and_complexStructure_act l2 α mb).1
  have mk := (act_mem_siegel_and_complexStructure_act l2 κ mb).1
  have eb : act (α * κ⁻¹).1 (act κ.1 b) = act α.1 b := by rw [← act_mul l2 _ _ mb, inv_mul_cancel_right]
  have hb' := bd_mono hb le
  have b1 := (((eq1 _ (m1 false)).2.2.2 _ mb').2 _ hE' ((((eq1 _ (m0 false)).2.2.2 _ mb).2 _ hE' q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have q2 := (((eq1 _ (m0 true)).2.2.2 _ mk).2 _ hE' q1).2.2.2.1 (α * κ⁻¹)
  rw [eb] at q2
  have b2 := bd_mono ((((eq1 _ mb').2.2.2 _ (m1 true)).2 _ hE'
    (((eq1 _ (m1 true)).2.2.2 _ mb').2 _ hE' q2).1).2.2.2.2.1 _ b1)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have bd : ∀ j, ∀ x ∈ A, ∀ B, Bd B (cx (mv β τ₀ j)) → _ := fun j x hx B h =>
    (((eq1 _ (m1 j)).2.2.2 _ (act_mem_siegel_and_complexStructure_act l2 _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, GeneratorsBounded (conjugateHom₂ (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨bd_mono (bd false x hx _ hb').1 z3, bd_mono (bd false x hx _ hb').2 z3⟩
    · exact ⟨bd_mono (bd true x hx _ b2).1 z2, bd_mono (bd true x hx _ b2).2 z2⟩
  have cl' : (fun _ => act α.1 b) ∈ closure (mv β '' 𝒯) := by
    have co : ContinuousOn (mv β) {τ | ∀ j, τ j ∈ siegel g} := continuousOn_pi.2 fun j => by
      simp only [mv, (l2 g).1]
      exact ((l2 g).2.2.2 _ ((l2 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (act κ.1 b) b) (by rintro (_ | _); exacts [mb, mk])).mono
      D.fam.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact eb.symm
  have hs' : mv β s ∈ mv β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ 𝔥' N _ ((fc g).2 G _ _ D'.fam).1 D.gen (hE.trans z1) sh ⟨cl', fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.fam.mem _ hs'⟩ ((l11 g _).2.1 𝔥' ha'.1).1 hp' (hN.trans (le.trans z1)) fun h => ne ?_).imp
    (fun h => g1 _ (small_mono (up hY (by omega)) (sml G _ _ A _ _ _ D' hb' _ hs' 𝔥' ha' h)))
    fun ⟨m, k1, k2, k3⟩ => ?_
  · have : act (κ * α⁻¹).1 (act (α * κ⁻¹).1 (s true)) = act (κ * α⁻¹).1 (act α.1 (s false)) := congrArg _ h
    rwa [← act_mul l2 _ _ (D.fam.mem s hs _), ← act_mul l2 _ _ (D.fam.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, act_one l2] at this
  · obtain ⟨Nb, n1, n2, n3⟩ := fin G _ _ A 1 _ K m D.gen (D'.fam.four true) (D'.fam.four false) D'.two
      (hE.trans z1) (bd_mono bd_one (by linarith)) (sh true) (sh false) k1 k2
    refine ⟨Nb, n1, n2.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => frac_mono (fun γ h => ?_) (by omega)
      (n3 l hl hd _ (AdjointTensor (α * κ⁻¹) * v' * AdjointTensor (α * κ⁻¹)⁻¹) fun h => k3 l _ fun γ => by
        simpa only [mul_one, ← adjointTensor_mul] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : AdjointTensor (conjugateHom₂ (β true) (ρ true) γ) * 1 * AdjointTensor (conjugateHom₂ (β false) (ρ false) γ)⁻¹ =
          AdjointTensor (α * κ⁻¹) * AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) * AdjointTensor α⁻¹ := by
        simp only [mul_one, ← adjointTensor_mul, conjugateHom_apply, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert dvdEntries_mul_right (dvdEntries_mul_left (AdjointTensor (α * κ⁻¹)) h) (AdjointTensor α⁻¹) using 1
      generalize AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) AdjointTensor δ * x * adjointTensor_inv_mul α * v * AdjointTensor α⁻¹ - AdjointTensor δ * v' * adjointTensor_inv_mul δ * x * AdjointTensor α⁻¹
end SiegelZilberPink.SiegelHeightBound.G
end

section
set_option linter.deprecated false
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}
theorem geo_n : AxSchanuelOnArc.J2 → DoublingSiegelSpace → EffectiveTopologicalBound → EffectiveOneBranchFirstType → EffectiveOneBranchSecondType → GEOn := by
  intro j2 _ tpm one1 one2 g c₀ d _ R₀ hR hg₀ hc₀₀ _
  obtain ⟨c1, b₁, h1⟩ := tpm g c₀ R₀ hR hg₀ hc₀₀
  obtain ⟨c2, b₂, h2⟩ := one1 g c₀ R₀ hR hg₀ hc₀₀
  obtain ⟨c3, b₃, h3⟩ := one2 g c₀ R₀ hR hg₀ hc₀₀
  refine ⟨(c1 + 2) * (c2 + c3) + 2, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 6) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 6) b₂)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 6) b₃)
    refine SiegelEffective.up (SiegelEffective.step (k := 6) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
  obtain ⟨r, y, n, β, per, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine ⟨r, y, n, β, per, T, hP, fun s hs 𝔥 N v K κ b1 b2 b3 => ?_⟩
  by_cases hsm : Small (sym (prV false s.2.1)) (X ^ ((c1 + 2) * (c2 + c3) + 2))
  · exact Or.inl hsm
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + c3, ¬ Small (sym (prV false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => hsm (geo_small h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + c3, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ hW1) hc))
  have hN := b3.trans (Real.exp_le_exp.2 hXY)
  have hone : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((geo_prod (B := (X + K) ^ ((c1 + 2) * (c2 + c3))) _ _ (fun i => ?_) fun i => ?_).imp
    fun Nb h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, Lim (fun u => prV false (β i u).1) b ∧ Lim (fun u => prV true (β i u).1) (actV (κ i) b)
    swap
    · exact ⟨1, one_pos, hone, fun _ _ _ h => absurd h hb⟩
    by_cases hne : prV true s.2.1 = actV (κ i) (prV false s.2.1)
    · exact ⟨1, one_pos, hone, fun _ _ _ _ h => absurd hne h⟩
    obtain ⟨b, l1, l2⟩ := hb
    have hk := geo_sym j2 (κ i) l1.1
    obtain ⟨Nb, n1, n2, n3⟩ := (h2 Γ ρ (projectionDatum S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (prV j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (geo_cont.tendsto _).comp l1.2
          · rw [← hk]
            exact (geo_cont.tendsto _).comp l2.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.br i).2 (t * I) (by simpa [UpperHalfPlaneSet₃] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ l2)
      fun h => hne (((j2 g).2.1 _).1.symm.trans (congrArg upperTriangleCoords h))).resolve_left (hno _ (by omega))
    exact ⟨Nb, n1, n2.trans (hB _ (by omega)), fun l hl hd _ _ v' => geo_frac (n3 l hl hd v') (by nlinarith)⟩
  · by_cases hne : ρ false (T i) = 1
    · exact ⟨1, one_pos, hone, fun _ _ _ h => absurd hne h⟩
    obtain ⟨Nb, n1, n2, n3⟩ := (h3 Γ ρ (projectionDatum S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN (hE i false).1
      hne (hP.uni i false).1 (hP.uni i false).2).resolve_left (hno _ (by omega))
    exact ⟨Nb, n1, n2.trans (hB _ (by omega)), fun l hl hd _ => geo_frac (n3 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + c3)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + c3))) := by gcongr <;> linarith
      _ = _ := by ring
end SiegelZilberPink.SiegelHeightBound
end
