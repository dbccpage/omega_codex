import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.InitialEstimates
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Shears
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeCore

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module Real

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {p₀ K N : ℕ} {ψ : AddChar (Adele k) Circle} {D : ℝ}

def ladder (K N : ℕ) (D : ℝ) (r : ℕ) : ℝ := bigQ K N D ^ (4 * min r K + 1) * exp (-(D / 2))

theorem eventually_le_exp_mul (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ D : ℝ in atTop, a ≤ exp (b * D) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).eventually_ge_atTop a

theorem eventually_le_scaleParameter (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (a : ℝ) : ∀ᶠ D : ℝ in atTop, a ≤ bigQ K N D := by
  have : 0 < N := lt_of_lt_of_le (by positivity) hN
  simpa only [bigQ, div_mul_eq_mul_div] using eventually_le_exp_mul a (b := 2 * K / N) (by positivity)

theorem scaleParameter_pow_le_exp (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (hD : 0 ≤ D) {a : ℕ} (ha : a ≤ 5 * K) :
    bigQ K N D ^ a ≤ exp (D / (10 * K)) := by
  have K0 : (0 : ℝ) < K := by positivity
  rw [bigQ, ← exp_nat_mul, exp_le_exp]
  grw [show (a : ℝ) ≤ 5 * K by exact_mod_cast ha, ← show (100 * K ^ 3 : ℝ) ≤ N by exact_mod_cast hN]
  field_simp
  linarith

theorem mul_ladder_le (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (hD : 0 ≤ D) (i) :
    bigQ K N D * ladder K N D i ≤ exp (D / (10 * K) - D / 2) := by
  grw [ladder, ← mul_assoc, ← pow_succ', scaleParameter_pow_le_exp hK hN hD (by omega), ← exp_add, sub_eq_add_neg]

theorem ladder_step (hr : 1 ≤ r) (hK : r ≤ K) : ladder K N D r = bigQ K N D ^ 3 * (bigQ K N D * ladder K N D (r - 1)) := by
  rw [ladder, ladder, show min r K = min (r - 1) K + 1 by omega]
  ring

theorem exists_setting [IsImaginaryQuadratic k] (hψ : IsChar p₀ ψ) (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      (∀ (r m : ℕ) (e : r + (m + 1) = N), 1 ≤ r → r ≤ K → ∀ z h, absDet h ≤ exp (-(9 / 10 * r * D)) →
        ‖flickerIntegral₂ (reduced e f z h)‖ ≤ exp (-d * D)) →
      Setting p₀ ψ K f (ladder K N D) (bigQ K N D) (exp (K * D)) (exp (-c * D)) := by
  have tame {d d'} {f : G k N → ℂ} (h : Tame d' 1 f) (le : d ≤ d') : Tame d 1 f := fun L hL => h L ⟨hL.1.trans le, hL.2⟩
  obtain ⟨d₀, inside⟩ := orbitSum_le_of_mem_shortSpan hψ hK hN c
  choose d₁ shear using fun r m (e : r + (m + 1) = N) => orbitSum_shear_sub_le hψ hK hN e c
  obtain ⟨d, h₁, h₀, hc⟩ := ((eventually_splittings fun r m e => eventually_ge_atTop (d₁ r m e)).and
    ((eventually_ge_atTop d₀).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop c))).exists
  obtain ⟨B, B2, supp⟩ := exists_support k N
  obtain ⟨C, -, bound⟩ := norm_orbitSum_le_exp k N
  choose L L1 lo using exists_long_shortSpan k
  have K2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have K0 : (0 : ℝ) < K := by positivity
  have big := eventually_le_scaleParameter hK hN
  refine ⟨d, ?_⟩
  filter_upwards [inside, eventually_splittings shear, eventually_splittings (n := N) fun r m _ => big (L (m + 1)), big 2, big K,
    eventually_le_exp_mul B K0, eventually_le_exp_mul (N.factorial ^ 2) K0, eventually_gt_atTop 0,
    eventually_le_exp_mul (N.factorial * B ^ (N - (K + 1))) (b := 1 / 4) (by norm_num)]
    with D inside shear hL Q2 QK hB fact D0 hF f hf ht period
  have Q1 : 1 ≤ bigQ K N D := by linarith
  have pos (i) : 0 < ladder K N D i := by unfold ladder; positivity
  have nn (i) : 0 < bigQ K N D * ladder K N D i := mul_pos (by positivity) (pos i)
  have top := mul_ladder_le hK hN D0.le
  have frac : D / (10 * K) ≤ D / 20 := by gcongr; linarith
  have sq (i) : bigQ K N D * ladder K N D i * bigQ K N D ^ 2 ≤ 1 := by
    grw [top, scaleParameter_pow_le_exp hK hN D0.le (by omega), ← exp_add, exp_le_one_iff]
    linarith
  have one (i) := (le_mul_of_one_le_right (nn i).le (one_le_pow₀ Q1)).trans (sq i)
  replace supp := supp _ f hf.support
  refine ⟨⟨_, hf⟩, Q2, ?_, fact, (exp_pos _).le, fun i j h => ?_, pos 0, one, fun r hr hrK => ?_,
    ⟨_, bound _ (by positivity) _ f 1 hf.support (ht [] ⟨by simp, by simp⟩)⟩, fun g ne => ?_, fun i g mem => ?_, fun i g ne => ?_,
    fun r m e hr hrK h short g re long x y => ?_, fun r m e hr hrK h short z => ?_⟩
  · exact (pow_one _).ge.trans ((scaleParameter_pow_le_exp hK hN D0.le (by omega)).trans (exp_le_exp.2 (by nlinarith)))
  · unfold ladder
    gcongr
  · exact ladder_step (N := N) (D := D) hr hrK ▸ le_mul_of_one_le_left (nn _).le (one_le_pow₀ Q1)
  · exact ⟨shortVecs_mono (B2.trans hB) g (supp g ne).1, top_mono (supp g ne).2.1 hB, exp_neg _ ▸ (supp g ne).2.2⟩
  · refine inside f hf (tame ht h₀) g (shortSpan_mono ?_ g mem)
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ Q1 two_ne_zero) (nn i).le).trans (sq i)
  · by_contra! many
    have le := (supp g ne).2.2.trans (absDet_le (t := K + 1) (nn i).le ((one i).trans (by linarith)) (supp g ne).2.1 many)
    have := pos i
    rw [mul_left_comm] at le
    grw [hF, top] at le
    rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul, exp_le_exp] at le
    have : K * (D / (10 * K)) = D / 10 := by field_simp
    push_cast at le
    linarith
  · have := pos (r - 1)
    refine shear r m e f hf (tame ht (h₁ r m e)) _ (nn _) (sq _) h x g short
      (lo _ _ (by positivity) g re fun v hv => long v ⟨hv.1, hv.2.trans ?_⟩) y
    grw [hL r m e, ladder_step hr hrK]
    exact le_of_eq (by ring)
  · refine (period r m e hr hrK z h ?_).trans (by gcongr)
    have := pos (r - 1)
    have le : r * (bigQ K N D * ladder K N D (r - 1)) ≤ exp (-(9 / 20 * D)) := by
      grw [show (r : ℝ) ≤ bigQ K N D ^ 3 from ((Nat.cast_le.2 hrK).trans QK).trans (le_self_pow₀ Q1 three_ne_zero)]
      rw [← ladder_step hr hrK]
      exact ((le_mul_of_one_le_left (pos r).le Q1).trans (top r)).trans (exp_le_exp.2 (by linarith))
    grw [absDet_le (nn _).le le_rfl short (Nat.zero_le _), r.factorial_le_pow]
    rw [pow_zero, one_mul, Nat.sub_zero, Nat.cast_pow, ← mul_pow]
    grw [le, ← exp_nat_mul, ← exp_nat_mul]
    exact exp_le_exp.2 (le_of_eq (by push_cast; ring))

end AutomorphicGLn.Family.GeometricSide₂
