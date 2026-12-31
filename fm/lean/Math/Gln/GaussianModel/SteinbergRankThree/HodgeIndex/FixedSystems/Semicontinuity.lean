import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Fixed

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Z H : Sys Ω} {ε : ℝ} {ξ : V.Cl}

theorem exists_sq_le (x : V.Finite X) (h : V.Finite H) (p : 0 < V.cls H ⬝ V.cls H) : ∃ δ > 0, ∀ Y, V.Finite Y → Sys.Covers V.const δ Y X →
    Sys.Covers V.const δ X Y → V.cls X ⬝ V.cls X - 1 ≤ V.cls (Y * H) ⬝ V.cls (Y * H) := by
  by_contra! no
  choose Y y a b l using fun n : ℕ => no (1 / (n + 1) ^ 2) (by positivity)
  have c {X Y : ℕ → Sys Ω} (x : ∀ n, V.Finite (X n)) (y : ∀ n, V.Finite (Y n)) (h : ∀ n : ℕ, Sys.Covers V.const (1 / (n + 1) ^ 2) (X n) (Y n)) :
      V.powers.Covers (fun n => X n ^ (n + 1)) fun n => Y n ^ (n + 1) := fun ε e =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e).filter_mono Nat.hyperfilter_le_atTop).mono fun n l =>
      ((h n).pow (x n).over (y n).over _).mono (l.trans_eq' (by simp [field]))
  have r := (c (fun _ => x) y b).rational (rational_up x) (.of_forall fun n => (y n).over.pow _)
  obtain ⟨n, k⟩ := (Family.vol_le_terms r h (hasVolume h) p one_pos one_pos).exists
  replace k := k ((y n).pow _) (n + 1) (by simp) _ (hasVolume (((y n).pow _).mul (h.pow _)))
  have v := (vol_up x).ge.trans ((c y (fun _ => x) a).vol_le r (rational_up x).over)
  grw [← v, ← mul_pow, cls_pow ((y n).mul h), smul_dot, dot_smul, powers_unit, Nat.cast_succ] at k
  exact (l n).not_ge (le_of_mul_le_mul_left (by linarith) (pow_pos n.cast_add_one_pos 2))

theorem exists_cls_dot_le (x : V.Finite X) (z : V.Finite Z) (e : 0 < ε) (B : ℝ) : ∃ δ > 0, ∀ Y, V.Finite Y → ‖V.cls Y‖ ≤ B →
    Sys.Covers V.const δ Y X → Sys.Covers V.const δ X Y → V.cls Z ⬝ V.cls X ≤ V.cls Z ⬝ V.cls Y + ε := by
  obtain ⟨H, _, h, p, -⟩ := V.exists_timelike
  replace h := Polarised.Finite.of_width h
  have c : Continuous fun s : ℝ => s * ((B + s * ‖V.cls H‖) ^ 2 + 2 * (V.cls Z ⬝ V.cls H) + s ^ 2) := by fun_prop
  obtain ⟨j, j0, l⟩ := ((eventually_gt_atTop 0).and (((c.tendsto' 0 0 (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).eventually_le_const e)).exists
  have f {Y} (y : V.Finite Y) := (z.pow j).mul y
  obtain ⟨δ, d, k⟩ := exists_sq_le ((f x).pow j) h p
  have cov {X Y} (x : V.Finite X) (y : V.Finite Y) (h : Sys.Covers V.const (δ / j) X Y) :=
    ((h.mul_left (z.over.pow j)).pow (f x).over (f y).over j).mono (mul_div_cancel₀ δ (by positivity)).le
  refine ⟨δ / j, by positivity, fun Y y n a b => ?_⟩
  replace k := k _ ((f y).pow j) (cov y x a) (cov x y b)
  have u := (le_abs_self _).trans (abs_dot_le ((j : ℝ) • V.cls Y + V.cls H) ((j : ℝ) • V.cls Y + V.cls H))
  grw [← sq, norm_add_le, norm_smul, n, Real.norm_natCast] at u
  simp only [cls_mul ((f y).pow j) h, cls_pow (f x), cls_pow (f y), cls_mul (z.pow j) x, cls_mul (z.pow j) y, cls_pow z, dot_add, add_dot,
    smul_dot, dot_smul, dot_comm (V.cls X) (V.cls Z), dot_comm (V.cls Y) (V.cls Z), dot_comm (V.cls H) (V.cls Z)] at k u
  rw [Function.comp_apply] at l; field_simp at l
  have q : (0 : ℝ) < j ^ 3 := by positivity
  exact le_of_mul_le_mul_left (by linarith [mul_pos q e, mul_nonneg (sq_nonneg (j : ℝ)) (cls_dot_nonneg (V := V) X X)]) q

theorem exists_dot_le (x : V.Finite X) (n : Nef ξ) (e : 0 < ε) (B : ℝ) : ∃ δ > 0, ∀ Y, V.Finite Y → ‖V.cls Y‖ ≤ B →
    Sys.Covers V.const δ Y X → Sys.Covers V.const δ X Y → ξ ⬝ V.cls X ≤ ξ ⬝ V.cls Y + ε := by
  obtain ⟨r, r0, l⟩ := exists_pos_mul_lt (half_pos e) (‖V.cls X‖ + B)
  obtain ⟨Z, z, t, t0, near⟩ : ∃ Z, V.Finite Z ∧ ∃ t ≥ (0 : ℝ), dist ξ (t • V.cls Z) < r := by
    obtain ⟨_, ⟨Z, t, p, rfl⟩, d⟩ := Metric.mem_closure_iff.1 n r r0
    by_cases z : V.Finite Z
    exacts [⟨Z, z, t, p, d⟩, ⟨1, .one, 0, le_rfl, by simpa [cls_of_not z] using d⟩]
  obtain ⟨s, s0, l'⟩ := exists_pos_mul_lt (half_pos e) t
  refine (exists_cls_dot_le x z s0 B).imp fun δ => And.imp_right fun h Y y n a b => ?_
  have u := (le_abs_self _).trans (abs_dot_le (ξ - t • V.cls Z) (V.cls X - V.cls Y))
  grw [← dist_eq_norm, near.le, norm_sub_le, n] at u
  simp only [dot_sub, sub_dot, smul_dot] at u
  linarith [mul_le_mul_of_nonneg_left (h Y y n a b) t0]

end SteinbergRankThree.Hodge.Variety
