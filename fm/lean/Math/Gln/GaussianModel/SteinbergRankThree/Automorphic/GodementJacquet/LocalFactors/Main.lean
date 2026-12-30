import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.TotalPhaseRate
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.RemovingEulerFactors

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField Filter Topology ComplexConjugate Standard.Types Finset
open Complex (I exp)

variable [Datum] {S : Finset (Place E)} {α : Place E → Fin 3 → ℂ}

namespace Rates

variable {F : Factors S α} (R : Rates F)
include R

theorem bound (h : Twists.Small S α) : ∃ A : ℕ, ∀ ψ : Hecke E, ψ.Primitive → ∀ s : ℂ, 1 / 2 ≤ s.re → ‖F.L (lift ψ) s‖ ≤ (cond ψ * (2 + |s.im|)) ^ A := by
  obtain ⟨C, l⟩ := R.left
  obtain ⟨B, b⟩ := F.right h
  let n := 21 * Fintype.card (InfinitePlace E)
  obtain ⟨a, k⟩ := pow_unbounded_of_one_lt (2 * Real.exp (|C| + B) * 13 ^ n) one_lt_two
  refine ⟨a + 21 + n, fun ψ p s x => ?_⟩
  have c : 1 ≤ cond ψ := cond_eq ψ ▸ Real.one_le_exp (add_nonneg (Real.log_natCast_nonneg _) (spread_nonneg ψ 0))
  have r (s : ℂ) (l : 6 ≤ s.re) : ‖F.L (lift ψ) s‖ ≤ Real.exp (|C| + B) * cond ψ ^ 21 * (2 + |s.im|) ^ n := by
    grw [(b _ s l).2, ← show 1 ≤ 2 + |s.im| by grind, ← c]; simp
  calc _ ≤ 2 * (Real.exp (|C| + B) * cond ψ ^ 21) * (13 * (2 + |s.im|)) ^ n := ?_
    _ = 2 * Real.exp (|C| + B) * 13 ^ n * cond ψ ^ 21 * (2 + |s.im|) ^ n := by rw [mul_pow]; ring
    _ ≤ _ := by grw [k, pow_add, pow_add]; gcongr ?_ ^ _ * ?_ ^ _ * ?_ ^ _ <;> nlinarith [abs_nonneg s.im]
  obtain y | y := le_total 6 s.re
  · refine (r s y).trans ?_
    gcongr ?_ * ?_ ^ _ <;> exact le_mul_of_one_le_left (by positivity) (by simp)
  refine F.strip (fun z e => e.elim (fun e => ?_) (r z ·.ge)) (by positivity) (by linarith) y
  have l := l ψ p z.im
  rw [show -5 + z.im * I = z from Complex.ext (by simp [e]) (by simp)] at l
  grw [l, (b _ _ (by simp)).2, cond_eq, ← Real.exp_log (show 0 < 2 + |z.im| by positivity)]
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, n]
  have := le_of_abs_le (spread_sub ψ z.im)
  grw [show 1 + |z.im| ≤ 2 + |z.im| by simp] at this
  push_cast; linarith [le_abs_self C]

theorem near (B) {δ : ℝ} (p : 0 < δ) : ∀ᶠ Q in atTop, ∀ ψ, InFamily S B Q ψ → |R.speed ψ 0 - 3 * Real.log Q| ≤ δ * Real.log Q := by
  obtain ⟨C, -, h⟩ := R.estimate one_pos
  have T := Real.tendsto_log_atTop.const_mul_atTop p
  filter_upwards [T.eventually_ge_atTop (C + 3 * Real.log B), T.eventually_ge_atTop (C + 4 * ∑ _ : InfinitePlace E, Real.log (2 + B))] with Q a b ψ f
  have n : (0 : ℝ) < ψ.𝔪.absNorm := mod_cast ψ.absNorm_pos
  have s : spread ψ 0 ≤ ∑ _ : InfinitePlace E, Real.log (2 + B) := sum_le_sum fun w _ => by gcongr; simpa using f.frequency w
  have l := Real.log_le_log (n.trans_le f.le) f.ge
  rw [Real.log_mul (left_ne_zero_of_mul (n.trans_le (f.le.trans f.ge)).ne') n.ne'] at l
  exact abs_le.2 ⟨by linarith [(h ψ).2.1 fun v m => mt mem_bad.1 (f.coprime v m), spread_nonneg ψ 0], by linarith [(h ψ).1, Real.log_le_log n f.le]⟩

theorem exists_series (h : Twists.Small S α) (u : ∀ v ∉ S, IsUnitary (α v)) :
    ∃ A : Series S, (∀ v ∉ S, A.α v = α v) ∧ ∀ ψ : Hecke E, ψ.Primitive → Differentiable ℂ (A.L ψ) := by
  choose! φ d e using fun ψ => R.exists_phase (ψ := ψ)
  let f (ψ t) := R.speed ψ 0 * t - φ ψ t + φ ψ 0
  have d (ψ p t) : HasDerivAt (f ψ) (R.speed ψ 0 - R.speed ψ t) t := ((hasDerivAt_const_mul _).sub (d ψ p t)).add_const _
  have arc (a b) : ‖(Circle.exp a - Circle.exp b : ℂ)‖ ≤ |a - b| := by
    simpa [circleMap, dist_eq_norm] using (lipschitzWith_circleMap 0 1).dist_le_mul a b
  have mean {g k : ℝ → ℝ} (d : ∀ t, HasDerivAt g (k t) t) {B C t u} (l : ∀ x, |x| ≤ B → |k x| ≤ C) (a : |t| ≤ B) (b : |u| ≤ B) : |g t - g u| ≤ C * |t - u| :=
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d x).hasDerivWithinAt) (fun x m => l x (abs_le.2 m)) (abs_le.1 b) (abs_le.1 a)
  refine ⟨{
    α := Twists.cut S α
    zero v m := by simp [Twists.cut, m]
    unitary v m := by simpa [Twists.cut, m] using u v m
    le := ⟨3, h.cut⟩
    L ψ := F.L (lift ψ)
    holomorphic _ := (F.entire _).differentiableOn
    hasSum := ⟨6, fun ψ p s l => F.hasSum h ((lifts ψ).value p) l.le⟩
    bound := R.bound h
    ε ψ := .exp (-φ ψ 0)
    κ ψ := R.speed ψ 0
    γ ψ t := .exp (f ψ t)
    equation t p := (e _ p t).trans (by simp only [← Circle.exp_add, Circle.coe_exp, f]; congr 2; push_cast; ring)
    κ_le δ p := ?_
    κ_near B _ := R.near B
    lipschitz δ p := ?_
    equicontinuous B η p := ?_ }, fun v m => by simp [Twists.cut, m], fun _ _ => F.entire _⟩
  · obtain ⟨C, -, k⟩ := R.estimate p
    exact ⟨C, fun ψ _ => by rw [cond_eq, Real.log_exp]; linarith [(k ψ).1, mul_nonneg p.le (Real.log_natCast_nonneg ψ.𝔪.absNorm)]⟩
  · obtain ⟨C, z, k⟩ := R.estimate (half_pos p)
    refine ⟨2 * C, fun ψ q t u => (arc ..).trans (mean (d ψ q) (B := |t| + |u|) (fun x l => ?_) (by simp) (by simp))⟩
    grw [abs_sub_comm, (k ψ).2.2 x, archSize_eq, Real.log_exp, l]
    linarith [show 0 ≤ C * (|t| + |u|) by positivity]
  · obtain ⟨ε, q, l⟩ := exists_pos_mul_lt p (2 * B)
    refine (R.equicontinuous B q).imp fun δ => .imp_right fun k Q ψ ψ' x y i j t b => ?_
    obtain ⟨c, k⟩ := k Q ψ ψ' x y i j
    have z : |0| ≤ B := by grind
    have := mean (fun t => (d ψ x.primitive t).fun_sub (d ψ' y.primitive t)) (C := 2 * ε)
      (fun u a => by have := abs_le.1 (k u a); have := abs_le.1 (k 0 z); exact abs_le.2 ⟨by linarith, by linarith⟩) b z
    simp only [show ∀ ψ, f ψ 0 = 0 by simp [f], sub_zero] at this
    grw [arc, this, b]; linarith

end Rates

theorem Factors.exists_series [HasDense] (F : Factors S α) (h : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ (pnorm v : ℝ) ^ 3) (u : ∀ v ∉ S, IsUnitary (α v)) {S'} (l : S ⊆ S') :
    ∃ A : Series S', (∀ v ∉ S', A.α v = α v) ∧ ∀ ψ : Hecke E, ψ.Primitive → Differentiable ℂ (A.L ψ) := by
  obtain ⟨F⟩ := F.enlarge h l
  have h : Twists.Small S' α := fun v n => h v (n <| l ·)
  obtain ⟨C, r⟩ := F.right h
  obtain ⟨R⟩ := Rates.nonempty (F := F) fun χ t => norm_pos_iff.1 ((Real.exp_pos _).trans_le (r χ _ (by simp)).1)
  exact R.exists_series h fun v n => u v (n <| l ·)

end SteinbergRankThree.Analysis.Standard
