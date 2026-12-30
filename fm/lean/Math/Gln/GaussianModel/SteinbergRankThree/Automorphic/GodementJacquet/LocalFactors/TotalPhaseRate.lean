import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.UniformBounds
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.HeckeCharacterComponents
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Rates

open NumberField Filter Topology ComplexConjugate Standard.Types Finset
open Complex (I exp)

variable [Datum] {S : Finset (Place E)} {α : Place E → Fin 3 → ℂ} {F : Factors S α} (R : Rates F) {ψ : Hecke E} {v : Place E}

def part (ψ : Hecke E) (v : Place E) : Char (v.adicCompletion E) := (Local.prime v).comp (lift ψ)

def parity (ψ : Hecke E) (w : InfinitePlace E) : Char ℝ := ((lifts ψ).real w).choose

theorem parity_eq (ψ w) : parity ψ w = 1 ∨ parity ψ w = sign ∧ ψ.n w ≠ 0 := ((lifts ψ).real w).choose_spec.1

theorem twist_real (ψ w t) : twist ((Local.real w).comp (lift ψ)) t = twist (parity ψ w) (t - ψ.t w) := by
  rw [((lifts ψ).real w).choose_spec.2, ← neg_add_eq_sub]; exact twist_twist ..

theorem all_parities {P : InfinitePlace E → Char ℝ → ℝ → Prop} (h : ∀ w θ, ∀ᶠ C in atTop, P w θ C) : ∀ᶠ C in atTop, ∀ w ψ, P w (parity ψ w) C :=
  eventually_all.2 fun w => ((h w 1).and (h w sign)).mono fun C h ψ => (parity_eq ψ w).elim (· ▸ h.1) (·.1 ▸ h.2)

def spread (ψ : Hecke E) (t : ℝ) : ℝ := ∑ w, Real.log (2 + |t - ψ.t w|)

theorem spread_nonneg (ψ t) : 0 ≤ spread ψ t := sum_nonneg fun _ _ => Real.log_nonneg (by grind)

theorem archSize_eq (ψ : Hecke E) (t) : archSize ψ t = Real.exp (spread ψ t) := by
  rw [spread, Real.exp_sum]
  exact prod_congr rfl fun w _ => by rw [Real.exp_log (by positivity)]; simp [IsTotallyReal.isReal w]

theorem cond_eq (ψ : Hecke E) : cond ψ = Real.exp (Real.log ψ.𝔪.absNorm + spread ψ 0) := by
  rw [cond, archSize_eq, Real.exp_add, Real.exp_log (mod_cast ψ.absNorm_pos)]

theorem spread_sub (ψ t) : |spread ψ t - spread ψ 0| ≤ Fintype.card (InfinitePlace E) * Real.log (1 + |t|) := by
  have k {a b : ℝ} (h : |a| ≤ |b| + |t|) : Real.log (2 + |a|) - Real.log (2 + |b|) ≤ Real.log (1 + |t|) := by
    rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]; gcongr; nlinarith [abs_nonneg b, abs_nonneg t]
  rw [spread, spread, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun w _ => abs_sub_le_iff.2 ⟨k (by grind), k (by grind)⟩).trans (by simp))

def speed (ψ : Hecke E) (t : ℝ) : ℝ :=
  3 * Real.log ψ.𝔪.absNorm + 3 * F.d + ∑ v ∈ S, R.excess v (twist (part ψ v) t) + ∑ w, R.real w (parity ψ w) (t - ψ.t w)

theorem exists_phase (p : ψ.Primitive) : ∃ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (R.speed ψ t) t) ∧
    ∀ t : ℝ, F.L (lift ψ) (1 / 2 + t * I) = exp (-(φ t * I)) * conj (F.L (lift ψ) (1 / 2 + t * I)) := by
  refine (R.global (lift ψ)).2.imp fun φ => .imp_left fun d t => (d t).congr_deriv ?_
  have : ∑ p ∈ placesWithInfinite S, R.r p (twist ((loc p).comp (lift ψ)) t) = ∑ v ∈ S, R.r (.inl v) (twist (part ψ v) t) + ∑ w, R.real w (parity ψ w) (t - ψ.t w) :=
    (sum_disjSum ..).trans (congrArg _ (sum_congr rfl fun w _ => congrArg _ (twist_real ψ w t)))
  have e := (lifts ψ).log_modulus p S
  simp only [this, speed, excess, depth_twist, sum_sub_distrib, ← mul_sum, ← e, Twists.outer, depthAt, part]; ring

include R in
theorem left : ∃ C, ∀ ψ : Hecke E, ψ.Primitive → ∀ t : ℝ,
    ‖F.L (lift ψ) (-5 + t * I)‖ ≤ Real.exp (21 * (Real.log ψ.𝔪.absNorm + spread ψ t) + C) * ‖F.L (lift ψ) (6 + t * I)‖ := by
  obtain ⟨C, a, b⟩ := ((S.eventually_all.2 fun _ => R.prime).and (all_parities R.real_height)).exists
  refine ⟨33 / 2 * F.d + ∑ _ ∈ S, C + ∑ _ : InfinitePlace E, C, fun ψ p t => ?_⟩
  have : ∏ p ∈ placesWithInfinite S, R.height p (twist ((loc p).comp (lift ψ)) t) ≤
      (∏ v ∈ S, Real.exp (33 / 2 * (depthAt (lift ψ) v * Real.log (pnorm v)) + C)) * ∏ w, Real.exp (21 * Real.log (2 + |t - ψ.t w|) + C) := by
    rw [placesWithInfinite, prod_disjSum]; gcongr with v m w
    any_goals first | exact fun _ _ => R.height_nonneg _ _ | exact prod_nonneg fun _ _ => R.height_nonneg _ _
    · exact (a v m (twist (part ψ v) t)).2.2.2.trans_eq (by rw [depth_twist]; rfl)
    · exact (congrArg _ (twist_real ψ w t)).trans_le (b w ψ _)
  grw [(R.global _).1, this]
  simp only [← Real.exp_sum, ← Real.exp_add, sum_add_distrib, ← mul_sum, Twists.outer, spread]
  gcongr Real.exp ?_ * _
  linarith [(lifts ψ).log_modulus p S, Real.log_natCast_nonneg ψ.𝔪.absNorm]

theorem estimate {δ : ℝ} (p : 0 < δ) : ∃ C ≥ 0, ∀ ψ : Hecke E, R.speed ψ 0 ≤ 3 * Real.log ψ.𝔪.absNorm + (3 + δ) * spread ψ 0 + C ∧
    ((∀ v ∈ S, v ∉ bad ψ) → 3 * Real.log ψ.𝔪.absNorm + (3 - δ) * spread ψ 0 - C ≤ R.speed ψ 0) ∧
    ∀ t, |R.speed ψ t - R.speed ψ 0| ≤ 2 * δ * spread ψ 0 + C * (2 + |t|) := by
  obtain ⟨C, a, b, z⟩ := ((S.eventually_all.2 fun _ => R.prime).and ((all_parities fun w θ => R.real_near w θ p).and (eventually_ge_atTop 0))).exists
  let n : ℝ := Fintype.card (InfinitePlace E)
  refine ⟨3 * |F.d| + #S * C + n * C + (3 + δ) * n, by positivity, fun ψ => ?_⟩
  have a (v m) := a v m (part ψ v)
  have r (t) := abs_le.1 ((abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun w _ => b w ψ (t - ψ.t w)))
  have u := sum_le_sum fun v m => (a v m).1
  have l (h : ∀ v ∈ S, v ∉ bad ψ) := sum_le_sum fun v m => neg_le_of_abs_le ((a v m).2.1 ((lifts ψ).depth_zero (h v m)))
  have d (t) := abs_le.1 ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun v m => (a v m).2.2.1 t))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← spread.eq_1, sum_const, nsmul_eq_mul, card_univ] at r u l d
  have : 0 ≤ (3 + δ) * n := by positivity
  have := le_abs_self F.d; have := neg_abs_le F.d
  simp only [speed, twist_zero]
  refine ⟨by linarith [r 0], fun h => by linarith [r 0, l h], fun t => ?_⟩
  have s := abs_le.1 (show |spread ψ t - spread ψ 0| ≤ n * |t| by grw [spread_sub, Real.log_le_sub_one_of_pos (by positivity)]; simp [n])
  have := mul_le_mul_of_nonneg_left s.2 p.le
  have : 0 ≤ (3 * |F.d| + #S * C + n * C) * |t| := by positivity
  rw [abs_le]; constructor <;> linarith [r 0, r t, d t]

theorem equicontinuous (B) {η : ℝ} (p : 0 < η) : ∃ δ > (0 : ℝ), ∀ Q ψ φ, InFamily S B Q ψ → InFamily S B Q φ → (∀ w, |ψ.t w - φ.t w| ≤ δ) →
    (∀ v ∈ S, ‖ψ.χ v.asIdeal - φ.χ v.asIdeal‖ ≤ δ) → ∃ c, ∀ t, |t| ≤ B → |R.speed ψ t - R.speed φ t - c| ≤ η := by
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt p (#S + Fintype.card (InfinitePlace E))
  have a (v) (m : v ∈ S) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ θ', depth v θ = 0 → depth v θ' = 0 → ‖(θ (ϖ v) - θ' (ϖ v) : ℂ)‖ ≤ δ →
      ∀ t, |R.excess v (twist θ t) - R.excess v (twist θ' t)| ≤ ε := by
    obtain ⟨c, n, k⟩ := exists_period (v := v) 1
    obtain ⟨c, n, k⟩ : ∃ c > 0, Function.Periodic (twist (1 : Char (v.adicCompletion E))) c := n.lt_or_gt.elim (⟨-c, neg_pos.2 ·, k.neg⟩) (⟨c, ·, k⟩)
    have f := R.continuous_excess m 1
    obtain ⟨ρ, q, h⟩ := Metric.eventually_nhds_iff.1 <| (isCompact_Icc (a := 0) (b := c)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun u t => |R.excess v (twist 1 (t + u)) - R.excess v (twist 1 t)| < ε) fun t _ =>
        ((f.comp (continuous_snd.add continuous_fst)).sub (f.comp continuous_snd)).abs.continuousAt.eventually_lt_const (by simpa)
    filter_upwards [(Continuous.tendsto' (f := fun δ => Real.pi / 2 * δ / Real.log (pnorm v)) (by fun_prop) 0 0 (by simp)).eventually_lt_const q] with δ l θ θ' x y d t
    obtain ⟨u, eq, le⟩ := exists_twist_le x y
    obtain ⟨τ, x⟩ := exists_twist ((depth_twist t).trans y)
    obtain ⟨σ, m, y⟩ := k.exists_mem_Ico₀ n τ
    rw [eq, twist_twist, add_comm, ← twist_twist, x, y, twist_twist]
    exact (h (by grw [Real.dist_0_eq_abs, le, d]; exact l) σ ⟨m.1, m.2.le⟩).le
  have b (w) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x y, |x| ≤ 2 * B → |y| ≤ 2 * B → |x - y| ≤ δ → |R.real w 1 x - R.real w 1 y| ≤ ε := by
    obtain ⟨ρ, q, h⟩ := Metric.uniformContinuousOn_iff_le.1
      ((isCompact_Icc (a := -(2 * B)) (b := 2 * B)).uniformContinuousOn_of_continuous (R.continuous_real w 1).continuousOn) ε e
    exact (eventually_le_nhds q).mono fun δ l x y a b c => h x (abs_le.1 a) y (abs_le.1 b) (c.trans l)
  obtain ⟨δ, q, a, b⟩ := ((S.eventually_all.2 a).and (eventually_all.2 b)).exists_gt
  refine ⟨δ, q, fun Q ψ φ x y i j => ⟨3 * Real.log ψ.𝔪.absNorm - 3 * Real.log φ.𝔪.absNorm, fun t h => ?_⟩⟩
  have z {ψ} (x : InFamily S B Q ψ) {v} (m : v ∈ S) : depth v (part ψ v) = 0 := (lifts ψ).depth_zero (mt mem_bad.1 (x.coprime v m))
  have val {ψ} (x : InFamily S B Q ψ) {v} (m : v ∈ S) : (part ψ v (ϖ v) : ℂ) = ψ.χ v.asIdeal :=
    (congrArg _ (comp_ϖ _)).trans ((ite_eq_left (z x m)).symm.trans ((lifts ψ).value x.primitive v))
  have par {ψ} (x : InFamily S B Q ψ) (w) : parity ψ w = 1 := (parity_eq ψ w).resolve_right (by simp [x.even])
  have a := abs_le.1 ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun v m => a v m _ _ (z x m) (z y m) (by rw [val x m, val y m]; exact j v m) t))
  have b := abs_le.1 ((abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun w _ => b w (t - ψ.t w) (t - φ.t w)
    (by grind [x.frequency w]) (by grind [y.frequency w]) (by grind [i w])))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at a b
  simp only [speed, par x, par y, abs_le]
  constructor <;> linarith

end SteinbergRankThree.Analysis.Standard.Rates
