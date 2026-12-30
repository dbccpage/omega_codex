import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex Metric

namespace Growth

variable {g : ℕ} (Ω : Period g)

theorem lat_add (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  rw [lat, lat, lat, ← map_add]
  congr 1
  funext i
  simp

theorem lat_neg (a : HomologyBasisIndex g → ℤ) : lat Ω (-a) = -lat Ω a := by
  rw [lat, lat, ← map_neg]
  congr 1
  funext i
  simp

def fl (v : E g) : HomologyBasisIndex g → ℤ := fun i => ⌊Ω.symm v i⌋

theorem fl_add_lat (a : HomologyBasisIndex g → ℤ) (v : E g) : fl Ω (v + lat Ω a) = a + fl Ω v := by
  funext i
  simp [fl, lat, add_comm]

theorem exists_fract_bound : ∃ R : ℝ, ∀ v, ‖v - lat Ω (fl Ω v)‖ ≤ R := by
  let A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g := LinearMap.toContinuousLinearMap Ω.toLinearMap
  refine ⟨‖A‖ * 1, fun v => ?_⟩
  have h : v - lat Ω (fl Ω v) = A (Ω.symm v - fun i => (fl Ω v i : ℝ)) := by
    simp [A, lat]
  rw [h]
  refine A.le_opNorm_of_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
  have h1 := Int.floor_le (Ω.symm v i)
  have h2 := Int.lt_floor_add_one (Ω.symm v i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  simp only [fl]
  constructor <;> linarith

theorem exists_finset (R : ℝ) : ∃ S : Finset (HomologyBasisIndex g → ℤ), ∀ v, ‖v‖ ≤ R → fl Ω v ∈ S := by
  classical
  let A : E g →L[ℝ] (HomologyBasisIndex g → ℝ) := LinearMap.toContinuousLinearMap Ω.symm.toLinearMap
  refine ⟨Fintype.piFinset fun _ => Finset.Icc ⌊-(‖A‖ * R)⌋ ⌊‖A‖ * R⌋, fun v hv => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  have h1 : ‖A v i‖ ≤ ‖A‖ * R := (norm_le_pi_norm (A v) i).trans (A.le_opNorm_of_le hv)
  have h2 : A v i = Ω.symm v i := rfl
  rw [h2, Real.norm_eq_abs, abs_le] at h1
  exact Finset.mem_Icc.2 ⟨Int.floor_le_floor h1.1, Int.floor_le_floor h1.2⟩

theorem exists_rho (L : (HomologyBasisIndex g → ℤ) → E g → ℝ) (hc : ∀ a, Continuous (L a))
    (hadd : ∀ a b v, L (a + b) v = L a (v + lat Ω b) + L b v) :
    ∃ ρ : E g → ℝ, (∀ a v, ρ (v + lat Ω a) = ρ v + L a v) ∧ ∀ R : ℝ, ∃ K : ℝ, ∀ v, ‖v‖ ≤ R → |ρ v| ≤ K := by
  refine ⟨fun v => L (fl Ω v) (v - lat Ω (fl Ω v)), fun a v => ?_, fun R => ?_⟩
  · have h : v + lat Ω a - lat Ω (a + fl Ω v) = v - lat Ω (fl Ω v) := by
      rw [lat_add]; abel
    show L (fl Ω (v + lat Ω a)) (v + lat Ω a - lat Ω (fl Ω (v + lat Ω a))) = _
    rw [fl_add_lat, h, hadd, sub_add_cancel, add_comm]
  · obtain ⟨S, hS⟩ := exists_finset Ω R
    have hF : Continuous fun v : E g => ∑ a ∈ S, |L a (v - lat Ω a)| :=
      continuous_finset_sum _ fun a _ => ((hc a).comp (continuous_id.sub continuous_const)).abs
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E g) R).exists_bound_of_continuousOn hF.continuousOn
    refine ⟨K, fun v hv => ?_⟩
    have h1 := hK v (mem_closedBall_zero_iff.2 hv)
    have h2 : |L (fl Ω v) (v - lat Ω (fl Ω v))| ≤ ∑ a ∈ S, |L a (v - lat Ω a)| :=
      Finset.single_le_sum (f := fun a => |L a (v - lat Ω a)|) (fun a _ => abs_nonneg _) (hS v hv)
    exact h2.trans ((le_abs_self _).trans h1)

theorem quad_bound {p : E g → ℂ} (hp : Quad p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (v : E g), ‖v‖ ≤ 2 ^ n → |(p v).re| ≤ A * 5 ^ n := by
  obtain ⟨c, l, B, h⟩ := hp
  refine ⟨‖c‖ + ‖l‖ + ‖B‖, by positivity, fun n v hv => ?_⟩
  have h0 : (1 : ℝ) ≤ 5 ^ n := one_le_pow₀ (by norm_num)
  have h1 : ‖v‖ ≤ 5 ^ n := hv.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  have h2 : ‖v‖ * ‖v‖ ≤ 5 ^ n := by
    calc ‖v‖ * ‖v‖ ≤ 2 ^ n * 2 ^ n := mul_le_mul hv hv (norm_nonneg _) (by positivity)
      _ = (2 * 2) ^ n := (mul_pow _ _ _).symm
      _ ≤ 5 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h3 : ‖l v‖ ≤ ‖l‖ * 5 ^ n := l.le_opNorm_of_le h1
  have h4 : ‖B v v‖ ≤ ‖B‖ * 5 ^ n := by
    refine (B.le_opNorm₂ v v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg B)
  have h5 : ‖c‖ ≤ ‖c‖ * 5 ^ n := le_mul_of_one_le_right (norm_nonneg _) h0
  have h6 : ‖p v‖ ≤ ‖c‖ + ‖l v‖ + ‖B v v‖ := by rw [h]; exact norm_add₃_le
  have h7 := abs_re_le_norm (p v)
  linarith [add_mul (‖c‖ + ‖l‖) ‖B‖ (5 ^ n), add_mul ‖c‖ ‖l‖ ((5 : ℝ) ^ n)]

theorem norm_two_smul (v : E g) : ‖2 • v‖ = 2 * ‖v‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
  simp

theorem real_growth (L : (HomologyBasisIndex g → ℤ) → E g → ℝ) (P : E g → ℝ) (A : ℝ) (hc : ∀ a, Continuous (L a))
    (hadd : ∀ a b v, L (a + b) v = L a (v + lat Ω b) + L b v) (hA : 0 ≤ A)
    (hP : ∀ (n : ℕ) (v : E g), ‖v‖ ≤ 2 ^ n → |P v| ≤ A * 5 ^ n)
    (hd : ∀ a v, L (2 • a) (2 • v) = P (v + lat Ω a) - P v + 3 * L a v + L (-a) (-v)) (a : HomologyBasisIndex g → ℤ) :
    ∃ C : ℝ, ∀ (n : ℕ) (v : E g), ‖v‖ ≤ 2 ^ n → L a v ≤ C * 5 ^ n := by
  obtain ⟨ρ, hρ, hb⟩ := exists_rho Ω L hc hadd
  have hper : ∀ b v, ρ (2 • (v + lat Ω b)) - 3 * ρ (v + lat Ω b) - ρ (-(v + lat Ω b)) - P (v + lat Ω b) =
      ρ (2 • v) - 3 * ρ v - ρ (-v) - P v := by
    intro b v
    have h1 : 2 • (v + lat Ω b) = 2 • v + lat Ω (2 • b) := by
      rw [two_nsmul b, lat_add, smul_add, two_nsmul (lat Ω b)]
    have h2 : -(v + lat Ω b) = -v + lat Ω (-b) := by rw [lat_neg, neg_add]
    rw [h1, h2, hρ, hρ, hρ, hd]
    ring
  obtain ⟨R, hR⟩ := exists_fract_bound Ω
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  obtain ⟨K₁, hK₁⟩ := hb R
  obtain ⟨K₂, hK₂⟩ := hb (2 * R)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ v, |ρ (2 • v) - 3 * ρ v - ρ (-v) - P v| ≤ K := by
    refine ⟨K₂ + 4 * K₁ + A * 5 ^ m, fun v => ?_⟩
    have h := hper (fl Ω v) (v - lat Ω (fl Ω v))
    rw [sub_add_cancel] at h
    rw [h]
    have hw := hR v
    generalize v - lat Ω (fl Ω v) = w at hw
    have h1 := abs_le.1 (hK₁ w hw)
    have h2 := abs_le.1 (hK₁ (-w) (by rwa [norm_neg]))
    have h3 := abs_le.1 (hK₂ (2 • w) (by rw [norm_two_smul]; linarith))
    have h4 := abs_le.1 (hP m w (hw.trans hm.le))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  obtain ⟨K₀, hK₀⟩ := hb 1
  have hK00 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0 (by simp))
  have key : ∀ (n : ℕ) (v : E g), ‖v‖ ≤ 2 ^ n → |ρ v| ≤ (K₀ + K + A) * 5 ^ n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have := hK₀ v (by simpa using hv)
      rw [pow_zero]
      linarith
    | succ n ih =>
      intro v hv
      obtain ⟨w, rfl⟩ : ∃ w : E g, v = 2 • w := ⟨(2⁻¹ : ℝ) • v, by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; simp⟩
      have hw : ‖w‖ ≤ 2 ^ n := by
        rw [norm_two_smul, pow_succ] at hv
        linarith
      have h0 : (1 : ℝ) ≤ 5 ^ n := one_le_pow₀ (by norm_num)
      have h1 := abs_le.1 (ih w hw)
      have h2 := abs_le.1 (ih (-w) (by rwa [norm_neg]))
      have h3 := abs_le.1 (hK w)
      have h4 := abs_le.1 (hP n w hw)
      have h5 : K ≤ K * 5 ^ n := le_mul_of_one_le_right hK0 h0
      have h6 : 0 ≤ K₀ * 5 ^ n := by positivity
      rw [abs_le, pow_succ]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖lat Ω a‖ (one_lt_two (α := ℝ))
  refine ⟨(K₀ + K + A) * (5 ^ (k + 1) + 1), fun n v hv => ?_⟩
  have h1 : ‖v + lat Ω a‖ ≤ 2 ^ (n + k + 1) := by
    have e1 : (2 : ℝ) ^ n ≤ 2 ^ (n + k) := pow_le_pow_right₀ one_le_two (by omega)
    have e2 : (2 : ℝ) ^ k ≤ 2 ^ (n + k) := pow_le_pow_right₀ one_le_two (by omega)
    have := norm_add_le v (lat Ω a)
    rw [pow_succ]
    linarith
  have h2 := (abs_le.1 (key _ _ h1)).2
  have h3 := (abs_le.1 (key _ _ hv)).1
  rw [hρ] at h2
  have h4 : (K₀ + K + A) * (5 ^ (k + 1) + 1) * 5 ^ n = (K₀ + K + A) * 5 ^ (n + k + 1) + (K₀ + K + A) * 5 ^ n := by
    ring
  rw [h4]
  linarith

end Growth

theorem growth : StGrowth := by
  intro g Ω e p he hp hd a
  obtain ⟨A, hA, hP⟩ := Growth.quad_bound hp
  have hn : ∀ a v, ‖e a v‖ ≠ 0 := fun a v => norm_ne_zero_iff.2 (he.ne a v)
  refine Growth.real_growth Ω (fun a v => Real.log ‖e a v‖) (fun v => (p v).re) A
    (fun a => (he.diff a).continuous.norm.log (hn a)) (fun a b v => ?_) hA hP (fun a v => ?_) a
  · show Real.log ‖e (a + b) v‖ = _
    rw [he.add, norm_mul, Real.log_mul (hn _ _) (hn _ _)]
  · show Real.log ‖e (2 • a) (2 • v)‖ = _
    rw [hd, norm_mul, norm_mul, norm_pow, norm_exp,
      Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ (hn _ _))) (hn _ _),
      Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ (hn _ _)), Real.log_exp, Real.log_pow, sub_re]
    norm_num

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
