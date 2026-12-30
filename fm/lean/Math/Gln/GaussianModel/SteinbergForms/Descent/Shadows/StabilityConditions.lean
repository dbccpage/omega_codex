import Gln.GaussianModel.SteinbergForms.Descent.Shadows.GapsCuts
import Gln.GaussianModel.SteinbergForms.Descent.Angles.Stretch

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Maass SteinbergRankThree.Picard.Slices Real Finset Filter Topology Weight Shadow MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I : Type} [DecidableEq I] [Fintype I] {w : Weight I} {G : Cx Ω (Finset I)} {P : Class Ω} {ε : ℝ}

namespace Shadow

theorem bump_indicator : bump = (Set.Ico 0 π).indicator sin := by ext; simp [bump, Set.indicator]

theorem integrable_bump : Integrable bump :=
  bump_indicator ▸ (continuous_sin.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico

theorem integral_bump : ∫ x, bump x = 2 := by
  rw [bump_indicator, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le]; norm_num

theorem sum_bump_sub_le (a b x y : ℝ) (F : Finset ℤ) : ∑ n ∈ F, |a * bump (x - n * π) - b * bump (y - n * π)| ≤ 2 * (|b - a| + |a| * |y - x|) := by
  have one (t) : |a * bump (x - t) - b * bump (y - t)| ≤ |b - a| + |a| * |y - x| := by
    rw [abs_sub_comm, show b * bump (y - t) - a * bump (x - t) = (b - a) * bump (y - t) + a * (bump (y - t) - bump (x - t)) by ring]
    grw [abs_add_le, abs_mul, abs_mul, bump_eq, bump_eq, abs_sin_le_one, abs_sin_sub_sin_le, mul_one]
    gcongr _ + _ * ?_; grind
  refine (sum_le_hasSum F (fun _ _ => abs_nonneg _) (hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := {⌊x / π⌋, ⌊y / π⌋}) fun n h => ?_)).trans ?_
  · simp only [mem_insert, mem_singleton, not_or] at h; simp [bump_sub_eq_zero h.1, bump_sub_eq_zero h.2]
  · grw [sum_le_card_nsmul _ _ _ fun n _ => one _, nsmul_eq_mul, card_le_two]; simp

open Angle.Stretch in
theorem bump_stretch {ν : ℂ} (p : 0 < ν.im) (ψ θ : ℝ) : ‖ratio ν θ‖ * ‖ratio ν ψ‖ * bump (angle ν ψ - angle ν θ) = ν.im * bump (ψ - θ) := by
  have m : angle ν ψ - angle ν θ ∈ Set.Ico 0 π ↔ ψ - θ ∈ Set.Ico 0 π := by
    simp only [Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add', ← angle_add_pi, (strictMono p).le_iff_le, (strictMono p).lt_iff_lt]
  have e θ : ‖ratio ν θ‖ * Complex.exp (angle ν θ * Complex.I) = (cos θ : ℝ) + ν * (sin θ : ℝ) := by
    rw [angle, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, Complex.norm_mul_exp_arg_mul_I, ratio, mul_left_comm, ← Complex.exp_add]; simp
  simp only [Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
    Complex.add_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.ofReal_re, Complex.ofReal_im] at e
  simp only [bump, m]; split
  · rw [sin_sub, sin_sub]; linear_combination congr($((e ψ).2) * $((e θ).1) - $((e ψ).1) * $((e θ).2))
  · simp

end Shadow

namespace CoinSiteAssignment
variable {C : CoinSiteAssignment Ω I}

omit [Complete Ω] [IsRich Ω] in
theorem integral_split : Integrable (C.split w · G) ∧ (∫ θ, C.split w θ G) / 2 = ∑ S, (w S).1 * (G.size S / C.unit S) := by
  simp only [split, table, sub_sub_eq_add_sub]
  have i S (m : ℤ) := (((integrable_bump.comp_sub_left ((w S).2 + m * π)).const_mul (w S).1).div_const (C.unit S)).const_mul (G.h m S)
  have j S := integrable_finsetSum G.degrees fun m _ => i S m
  refine ⟨integrable_finsetSum _ fun S _ => j S, ?_⟩
  simp only [integral_finsetSum _ fun S _ => j S, integral_finsetSum _ fun m _ => i _ m, integral_const_mul, integral_div, integral_sub_left_eq_self,
    integral_bump, size_eq_sum, sum_div, mul_sum]
  congr! 2; ring

theorem mass_le (s : w.IsStable) (g : G.In C.cls) : C.mass w G ≤ ∑ S, (w S).1 * (G.size S / C.unit S) := by
  grw [← integral_split.2, mass, integral_mono_of_nonneg (.of_forall (rank_nonneg s g)) integral_split.1 (.of_forall (rank_le_split s g))]

theorem rank_single (g : G.In C.cls) (S θ) : C.rank (single S) θ G = ∑ m ∈ G.degrees, G.h m S * (bump (m * π - θ) / C.unit S) := by
  rw [rank_corner (.single S) g (S₀ := S) (by simp [single]), split, Fintype.sum_eq_single S] <;> simp +contextual [table, single]

theorem mass_single (g : G.In C.cls) (S) : C.mass (single S) G = G.size S / C.unit S := by
  simp only [mass, rank_corner (.single S) g (S₀ := S) (by simp [single]), integral_split.2]; simp [single]

theorem χ_single (g : G.In C.cls) (S) (n : ℤ) {t} (m : t ∈ Set.Icc 0 π) :
    C.χ (single S) (n * π + t) G = sin t * (G.below (n + 1) S / C.unit S) := by
  rw [χ_eq (.single S) g fun k => sin t * (G.below (n + 1 + k) S / C.unit S), add_zero]
  · exact ((tendsto_atBot_add_const_left _ (n + 1) tendsto_id).eventually G.eventually_below).mono fun _ h => by simp_all
  intro k
  rw [rank_single g, sum_eq_single (n + 1 + k) _ fun h => by simp [h_eq_zero h], ← add_assoc, G.below_succ (n + 1 + k),
    show (n + 1 + k : ℤ) * π - (n * π + t + k * π) = π - t by push_cast; ring]
  · simp [bump_eq, m.1, m.2]; ring
  intro i _ ne
  rw [bump_eq_zero, zero_div, mul_zero]
  refine (by exact_mod_cast (by omega : i ≤ n + k ∨ n + k + 2 ≤ i) : (i : ℝ) ≤ n + k ∨ (n + k + 2 : ℝ) ≤ i).imp ?_ ?_ <;> intro <;> nlinarith [pi_pos, m.1, m.2]

theorem cuts_single (S) : (C.σ P (single S)).HasCuts := fun X θ ε e => by
  obtain ⟨E, g, rfl⟩ := X.exists_eq
  have a := g.trunc ⌈θ / π⌉
  have q := a.cone g (E.ofTrunc _)
  refine ⟨_, _, (E.ofTrunc _).tri a g, ?_, ?_⟩ <;> refine (setIntegral_eq_zero_of_forall_eq_zero fun t m => ?_).trans_le e.le
  · rw [σ_h (.single S) a, rank_single (isIn_cls a)]
    refine sum_eq_zero fun i _ => ?_
    simp only [Cx.h_trunc, Int.lt_ceil, lt_div_iff₀ pi_pos]; split
    exacts [by rw [bump_eq_zero (by grind)]; simp, zero_mul _]
  · rw [σ_h (.single S) q, rank_single (isIn_cls q)]
    refine sum_eq_zero fun i _ => ?_
    simp only [Cx.h_cone_ofTrunc, Int.lt_ceil, lt_div_iff₀ pi_pos]; split
    exacts [zero_mul _, by rw [bump_eq_zero (by grind)]; simp]

theorem continuous_rank (C : CoinSiteAssignment Ω I) (s : w.IsStable) (e : 0 < ε) : ∃ δ > 0, ∀ w' : Weight I, w'.IsStable →
    (∀ S, |(w' S).1 - (w S).1| ≤ δ ∧ ((w S).1 ≠ 0 → |(w' S).2 - (w S).2| ≤ δ)) → ∀ θ (G : Cx Ω (Finset I)), G.In C.cls →
      ∀ F : Finset ℤ, ∑ n ∈ F, |C.rank w' (θ + n * π) G - C.rank w (θ + n * π) G| ≤ ε * C.size G := by
  by_contra! no
  choose v st near θ G g F bad using fun i : ℕ => no (1 / (i + 1)) (by positivity)
  choose R r o using fun i => exists_sites (G i)
  choose D nice d using fun i => exists_nice (J := univ) (S₀ := ∅) C s (θ i) (by simp) (by simp) (r i) i
  obtain ⟨M, m⟩ := Finite.exists_le fun S => (w S).1
  have a := approx_of_nice nice tendsto_id (fun _ => rfl) (fun _ => s) ⟨M, fun _ => m⟩ (by simp)
  have b : Approx (fun _ => C) v θ D 1 univ 0 ∅ := by
    refine ⟨a.μ_eq, st, ⟨M + 1, fun i S => ?_⟩, a.sound, a.natural, a.window, a.disjoint, fun S => ?_⟩
    · linarith [le_of_abs_le (near i S).1, m S, div_le_self zero_le_one (by simp : (1 : ℝ) ≤ i + 1)]
    have : Null fun i n => (w S).1 * bump ((w S).2 - θ i - n * π) - (v i S).1 * bump ((v i S).2 - θ i - n * π) := fun η p =>
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 + 2 * |(w S).1|)).eventually_le_const (u := η) (by simpa)).mono fun i h F => by
        grw [sum_bump_sub_le, sub_sub_sub_cancel_right, ← h, (near i S).1]
        by_cases z : (w S).1 = 0
        exacts [by simp [z], by grw [(near i S).2 z]; linarith]
    exact ((a.table S).add (this.mul (C.unit S)⁻¹)).congr fun _ _ => by simp only [table, sub_sub]; ring
  obtain ⟨i, x, y⟩ := ((a.uniform (half_pos e)).and (b.uniform (half_pos e))).exists
  have k : (G i).In (C.within (On (D i).Zᶜ)) := fun n S => ⟨g i n S, o i (d i) n S⟩
  have := add_le_add (x _ k (F i)) (y _ k (F i))
  rw [← sum_add_distrib, ← add_mul, add_halves] at this
  exact (bad i).not_ge (this.trans' (sum_le_sum fun _ _ => (dist_triangle_left (α := ℝ) ..).trans_eq (add_comm ..)))

theorem continuous_χ (C : CoinSiteAssignment Ω I) (s : w.IsStable) (e : 0 < ε) : ∃ δ > 0, ∀ w' : Weight I, w'.IsStable →
    (∀ S, |(w' S).1 - (w S).1| ≤ δ ∧ ((w S).1 ≠ 0 → |(w' S).2 - (w S).2| ≤ δ)) → ∀ θ (G : Cx Ω (Finset I)), G.In C.cls →
      |C.χ w' θ G - C.χ w θ G| ≤ ε * C.size G := (C.continuous_rank s e).imp fun _ => .imp_right fun h w' s' near θ G g => by
  have (k : ℕ) : |C.χ w' θ G - C.χ w θ G| ≤ |C.χ w' (θ + (-k : ℤ) * π) G - C.χ w (θ + (-k : ℤ) * π) G| +
      ∑ n ∈ Ico (-k : ℤ) 0, |C.rank w' (θ + n * π) G - C.rank w (θ + n * π) G| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← insert_Ico_add_one_left_eq_Ico (by omega), sum_insert (by simp), ← χ_succ s g, ← χ_succ s' g, show (-(k + 1 : ℕ) + 1 : ℤ) = -k by omega]
      grw [ih, ← add_assoc]; gcongr; grind
  obtain ⟨n, z⟩ := eventually_atBot.1 ((tendsto_down θ).eventually ((χ_atBot s g).and (χ_atBot s' g)))
  obtain ⟨a, b⟩ := z (-n.natAbs) (by omega)
  grw [this n.natAbs, h w' s' near θ G g, a, b]; simp

variable (C) (p : ∀ k, Movable (C.sites k) P)

def conditions : Conditions I (QuasiIsoClass (C.within P)) where
  σ := C.σ P
  gaps E θ s _ := gaps s p E θ
  cuts_single := cuts_single
  cuts_faces k s e a b := eq_faces (k := k) s one_pos (by simp [e]) p ▸ cuts_faces s one_pos (by simp [e]) a b
  real S n X t m := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    simp [σ_χ (.single S) e, χ_single (isIn_cls e) S n m, χ_single (isIn_cls e) S n (t := π / 2) ⟨by positivity, half_le_self pi_pos.le⟩]
  Z_eq X s := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    simp only [σ_Z s e, σ_Z (.single _) e]
    exact sum_congr rfl fun S _ => congrArg _ (by simp [charge, Weight.val, single, apply_ite Complex.ofReal])
  χ_turn ψ θ X s r := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    rw [σ_χ s e, σ_χ (s.turn ψ r) e]
    exact χ_congr s (isIn_cls e) (s.turn ψ r) r fun _ _ => by simp only [table, Weight.turn]; ring_nf
  χ_stretch {w ν} θ X s pos := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    have z := norm_pos_iff.2 (Angle.Stretch.ratio_ne θ pos)
    rw [σ_χ s e, σ_χ (s.stretch pos) e, χ_congr (θ := θ) s (isIn_cls e) (s.stretch pos) (div_pos pos z).le fun S n => ?_]
    · exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_div_cancel₀ _ z.ne'))
    have := bump_stretch pos (w S).2 (θ + n * π)
    rw [Angle.Stretch.angle.eq_1 ν (θ + _), (Angle.Stretch.periodic ν).int_mul n, add_right_comm] at this
    show (w S).1 * ‖Angle.Stretch.ratio ν (w S).2‖ * bump (Angle.Stretch.angle ν (w S).2 - (θ + (Angle.Stretch.ratio ν θ).arg + n * π)) / _ = _
    rw [table, div_mul_eq_mul_div, eq_div_iff z.ne']; linear_combination (w S).1 / C.unit S * this
  le_faces k s := le_faces s k
  eq_faces _ _ s pos e := eq_faces s pos e p
  continuous s ε e := (C.continuous_χ s e).imp fun _ => .imp_right fun h w' s' near θ X => by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    simpa only [σ_χ s e, σ_χ s' e, σ_mass (.single _) e, mass_single (isIn_cls e), size] using h w' s' near θ E (isIn_cls e)

variable (s : w.IsStable) (g : G.In (C.within P))
include s g

theorem conditions_χ (θ) : ((C.conditions p).σ w).χ θ (cl _ G) = C.χ w θ G := σ_χ s g θ

theorem conditions_h (θ) : ((C.conditions p).σ w).h θ (cl _ G) = C.rank w θ G := σ_h s g θ

theorem conditions_mass : ((C.conditions p).σ w).mass (cl _ G) = C.mass w G := σ_mass s g

theorem conditions_Z : ((C.conditions p).σ w).Z (cl _ G) = ∑ S, w.val S * (G.euler S / C.unit S : ℝ) := σ_Z s g

end CoinSiteAssignment
end SteinbergForms.Descent
