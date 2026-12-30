import Gln.GaussianModel.RankTwo.Descent.Pairing.ExtremalProduct
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles

namespace RankTwoForms.Same.Twist.Volume
open GaussianFoundations Maass Varieties Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z F W W' : ∀ n, Sys (Ω n)}
  {α ρ : 𝓕.Cl} {a d : Fin 2 → ℝ} {u w t C Λ : ℝ}

theorem layer_le (y : 𝓕.Rational Y) (u0 : 0 ≤ u) (sq : 2 * u ≤ 𝓕.dot α α) (nef : Nef α) : 2 * 𝓕.hullOver .univ Y u ≤ 𝓕.dot α (𝓕.cls Y) := by
  have bog := hull_pow_le y u0
  rw [← hullOver_univ y.over u0, volume_eq_vol (.cls Y), vol_eq_dot] at bog
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one] at bog
  refine (abs_le_of_sq_le_sq' (le_trans ?_ (dot_hodge (nef.dot_nonneg nef) _)) (nef.dot_nonneg (.cls Y))).2
  linarith [mul_le_mul_of_nonneg_right sq ((Nef.cls (𝓕 := 𝓕) Y).dot_nonneg (.cls Y))]

theorem hull_le_vol (z : 𝓕.Rational Z) (r : Nef ρ) (one : 𝓕.dot ρ (𝓕.cls Z) = 1) (u0 : 0 ≤ u) (flat : u ≤ 𝓕.hull Z u)
    (nef : Nef (𝓕.cls Z + (u - 𝓕.vol (𝓕.cls Z)) • ρ)) (C0 : 0 ≤ C) (slope : ∀ Y w t, 0 < w → 𝓕.LiesIn Y Z w t → w * 𝓕.dot ρ (𝓕.cls Y - 𝓕.cls Z) ≤ C * t)
    (le : u ≤ Λ) : 𝓕.hull Z Λ ≤ 𝓕.vol (𝓕.cls Z) := by
  have Λ0 := u0.trans le
  let α (v : ℝ) := 𝓕.cls Z + (v - 𝓕.vol (𝓕.cls Z)) • ρ
  have pos {v} (l : u ≤ v) : Nef (α v) := by convert nef.add (r.smul (sub_nonneg.2 l)) using 1; simp only [α]; module
  have layer {v Y} (l : u ≤ v) (y : 𝓕.Rational Y) : 2 * 𝓕.hullOver .univ Y v ≤ v + 𝓕.vol (𝓕.cls Z) + 𝓕.dot (α v) (𝓕.cls Y - 𝓕.cls Z) := by
    have e := vol_eq_dot (𝓕.cls Z)
    refine (layer_le y (u0.trans l) ?_ (pos l)).trans ?_
    · simp [α, OnSurface.dot_comm (𝓕.cls Z) ρ, one]; linarith [mul_nonneg (sq_nonneg (v - 𝓕.vol (𝓕.cls Z))) (r.dot_nonneg r)]
    · simp [α, one]; linarith
  suffices h : ∀ μ ≥ 0, ∀ (j : ℕ) v, u ≤ v → v + j * μ = Λ → ∀ Y w t, 0 < w → 0 ≤ t → 𝓕.Rational Y → 𝓕.LiesIn Y Z w t →
      w * (𝓕.hullOver .univ Y Λ - 𝓕.vol (𝓕.cls Z) - μ - 𝓕.dot (α v) (𝓕.cls Y - 𝓕.cls Z) - 2 * (v - 𝓕.hullOver .univ Y v)) ≤ (Λ - v) * (C * t) by
    rw [← hullOver_univ z.over Λ0]; rw [← hullOver_univ z.over u0] at flat
    refine ge_of_tendsto (x := atTop) (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (Λ - u)).const_add (𝓕.vol (𝓕.cls Z))) ?_
    filter_upwards [eventually_gt_atTop 0] with j j0
    have := h ((Λ - u) / j) (div_nonneg (sub_nonneg.2 le) j.cast_nonneg) j u le_rfl (by field_simp; simp) Z 1 0 one_pos le_rfl z (.refl z.over)
    simp only [sub_self, map_zero] at this; linarith
  intro μ μ0 j
  induction j with intro v l e Y w t w0 t0 y i
  | zero =>
    obtain rfl : v = Λ := by simpa using e
    refine (mul_nonpos_of_nonneg_of_nonpos w0.le ?_).trans (by simp)
    linarith [layer l y, price_hullOver_le_of_nonneg (s := .univ) y.over Λ0]
  | succ j next =>
    have v0 := u0.trans l
    have v1 : 0 ≤ v + μ := by positivity
    refine le_of_forall_pos_le_add fun ε e' => ?_
    obtain ⟨ζ, z0, tiny⟩ := exists_pos_mul_lt e' (2 * C * (Λ - v) + w * (2 + 𝓕.dot (α v) 𝓕.rulings))
    obtain ⟨T, small, near⟩ := ((eventually_cls_le_smul_rulings z0).and ((tendsto_hullOver .univ y.over v1).eventually_lt_const (lt_add_of_pos_right _ z0))).exists
    obtain ⟨K, σ, k⟩ := T.exists_minimises .univ y.over v1
    obtain ⟨Q, ⟨σ0, σ1⟩, rk, rq, -, -, cl, hulls⟩ := (T.rational.mul y).exists_quot k.isSub k.share
    have inside := LiesIn.trans (t' := 2 * ζ) ⟨T.sys, T.rational, ((𝓕.nef_rulings).dot_mono small).trans (by simp [mul_comm]), k.isSub, k.share⟩ i y.over
    have top : w * σ * (𝓕.hullOver .univ K Λ - 𝓕.vol (𝓕.cls Z) - μ - 𝓕.dot (α v) (𝓕.cls K - 𝓕.cls Z) - 2 * (v + μ - 𝓕.hullOver .univ K (v + μ))) ≤
        (Λ - v) * (C * (t + 2 * ζ)) := by
      obtain rfl | o := σ0.eq_or_lt
      · have := sub_nonneg.2 (show v ≤ Λ from e ▸ le_add_of_nonneg_right (by positivity))
        rw [mul_zero, zero_mul]; positivity
      have a := next (v + μ) (by linarith) (by push_cast at e; linarith) K _ _ (mul_pos w0 o) (by positivity) (rk o) inside
      simp only [α, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a ⊢
      linear_combination a + μ * slope K _ _ (mul_pos w0 o) inside
    have bottom : (1 - σ) * (2 * 𝓕.hullOver .univ Q v) ≤ (1 - σ) * (v + 𝓕.vol (𝓕.cls Z) + 𝓕.dot (α v) (𝓕.cls Q - 𝓕.cls Z)) := by
      obtain rfl | o := σ1.eq_or_lt
      exacts [by simp, mul_le_mul_of_nonneg_left (layer l (rq o)) (sub_nonneg.2 σ1)]
    rw [cls_mul T.rational y] at cl
    have sum := (pos l).dot_mono (cl.trans (add_le_add_left small _))
    have b := (k.deficit_le y.over v1).trans (sub_le_iff_le_add'.2 near.le)
    have c := (hulls .univ v v0).1.trans (sub_le_sub_left (mul_comm Y _ ▸ hullOver_le_mul y.over T.over v0) _)
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at sum top bottom ⊢
    linear_combination top + w * (bottom + sum + k.deficit_add_le y.over v1 Λ0 + 2 * b + 2 * c) + tiny.le

theorem dot_le (X Y) : 𝓕.dot (𝓕.cls X) (𝓕.cls Y) ≤ 2 * (𝓕.degree 0 (𝓕.cls X) * 𝓕.degree 1 (𝓕.cls Y) + 𝓕.degree 1 (𝓕.cls X) * 𝓕.degree 0 (𝓕.cls Y)) := by
  have pos (Y) (i) : 0 ≤ 𝓕.degree i (𝓕.cls Y) := by simpa using degree_mono i (Nef.cls Y).nonneg
  have p := add_nonneg (mul_nonneg (pos X 0) (pos Y 1)) (mul_nonneg (pos X 1) (pos Y 0))
  have x := Nef.cls (𝓕 := 𝓕) X; have y := Nef.cls (𝓕 := 𝓕) Y
  generalize 𝓕.cls X = ξ, 𝓕.cls Y = η at *
  have h := discrim_le_zero (a := 𝓕.degree 0 ξ * 𝓕.degree 1 ξ) (c := 𝓕.degree 0 η * 𝓕.degree 1 η)
    (b := 𝓕.dot ξ η - (𝓕.degree 0 ξ * 𝓕.degree 1 η + 𝓕.degree 1 ξ * 𝓕.degree 0 η)) fun t => by
      have := dot_self_le_degrees (t • ξ - η)
      simp [OnSurface.dot_comm η ξ] at this
      linarith [mul_nonneg (sq_nonneg t) (x.dot_nonneg x), y.dot_nonneg y]
  rw [two_mul, ← sub_le_iff_le_add]
  exact le_of_sq_le_sq (by rw [discrim] at h; linarith [sq_nonneg (𝓕.degree 0 ξ * 𝓕.degree 1 η - 𝓕.degree 1 ξ * 𝓕.degree 0 η)]) p

theorem slope_le (e : 𝓕.Even (Z * W) a) (z : 𝓕.Rational Z) (r : 𝓕.Rational W) (w0 : 0 < w) (h : 𝓕.LiesIn Y Z w t) (i) :
    w * 𝓕.degree i (𝓕.cls Y - 𝓕.cls Z) ≤ 2 * t := by
  have ⟨_, rt, _, sub, share⟩ := h
  obtain ⟨-, -, y, -⟩ := (rt.mul z).exists_quot sub share
  obtain ⟨T, rt, d, sub, share⟩ := h.mul_right r.over
  have k := (e.sub_mul (K := Y * W) rt (half_pos w0) (by
    filter_upwards [sub, share.eventually_const_le (half_lt_self w0), (rt.mul e.rational).over] with n a b o
    exact mul_comm T _ ▸ ⟨a, (le_div_iff₀ o.pos).1 b⟩)).2 i
  have l : 𝓕.deg T i ≤ t := by
    rw [dot_rulings_cls rt] at d
    revert i; exact Fin.forall_fin_two.2 ⟨fun _ => by linarith [deg_nonneg (𝓕 := 𝓕) T 1], fun _ => by linarith [deg_nonneg (𝓕 := 𝓕) T 0]⟩
  grw [l, ← e.deg_eq, ← degree_cls e.rational, ← degree_cls ((y w0).mul r), cls_mul z r, cls_mul (y w0) r] at k
  simp only [map_add, map_sub] at k ⊢
  field_simp at k; linarith

theorem hull_mul_le_vol (x : 𝓕.Line X) (f : 𝓕.Box F d) (p : ∀ i, 0 < d i) (w : 𝓕.Rational W) (w' : 𝓕.Rational W') (e : 𝓕.Even (W * W') a) (l : ∀ i, 2 * a i ≤ d i)
    (Λ0 : 0 ≤ Λ) : 𝓕.hull (F * (X * W)) Λ ≤ 𝓕.vol (𝓕.cls (F * (X * W))) := by
  rw [← mul_assoc]
  have t := f.line.mul x; have z := t.rational.mul w
  have eT := cls_mul f.even.rational x.rational; have eZ := cls_mul t.rational w
  have dF (ξ) : 𝓕.dot (𝓕.cls F) ξ = d 0 * 𝓕.degree 1 ξ + d 1 * 𝓕.degree 0 ξ := by simp [f.cls_eq, dot_ruling]
  have pos (Y) (i) : 0 ≤ 𝓕.degree i (𝓕.cls Y) := by simpa using degree_mono i (Nef.cls Y).nonneg
  have nn (Y Z) : 0 ≤ 𝓕.dot (𝓕.cls Y) (𝓕.cls Z) := (Nef.cls Y).dot_nonneg (.cls Z)
  have p0 := p 0; have p1 := p 1
  have D : 0 < 𝓕.dot (𝓕.cls F) (𝓕.cls (F * X * W)) := by
    rw [eZ, eT, map_add, map_add, dF, degree_cls f.even.rational, degree_cls f.even.rational, f.even.deg_eq]
    linarith [nn F X, nn F W, mul_pos p0 p1]
  have v0 : 0 ≤ 𝓕.vol (𝓕.cls (F * X)) := by rw [vol_eq_dot]; linarith [nn (F * X) (F * X)]
  have gap : 𝓕.vol (𝓕.cls (F * X * W)) - 𝓕.vol (𝓕.cls (F * X)) ≤ 𝓕.dot (𝓕.cls F) (𝓕.cls (F * X * W)) := by
    have k (i) : 2 * 𝓕.degree i (𝓕.cls W) ≤ d i := by
      have := degree_cls e.rational i
      rw [cls_mul w w', map_add, e.deg_eq] at this; linarith [l i, pos W' i]
    trans 𝓕.dot (𝓕.cls W) (𝓕.cls (F * X * W))
    · simp [eZ, vol_eq_dot, OnSurface.dot_comm (𝓕.cls W) (𝓕.cls (F * X))]; linarith [nn W W]
    have := pos (F * X * W) 0; have := pos (F * X * W) 1
    grw [dot_le W, dF, ← k 0, ← k 1]; linarith
  refine (hull_mono z.over Λ0 (le_max_left Λ _)).trans (hull_le_vol (C := (𝓕.dot (𝓕.cls F) (𝓕.cls (F * X * W)))⁻¹ * (2 * (d 0 + d 1))) z
    ((Nef.cls F).smul (inv_pos.2 D).le) (by simp [D.ne']) v0 ?_ ?_ (by positivity) (fun Y σ s σ0 i => ?_) (le_max_right ..))
  · simpa [t.hull_eq v0] using (covers_mul t.over w.over).hull_le z.over t.over v0
  · convert ((Nef.cls F).smul (sub_nonneg.2 ((div_le_one D).2 gap))).add ((Nef.cls X).add (.cls W)) using 1
    nth_rw 1 [eZ]; nth_rw 1 [eT]; module
  · have k := slope_le (mul_assoc _ W W' ▸ t.even.mul e) z w' σ0 i
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, dF (_ - _), mul_left_comm, mul_assoc _ _ s]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 D).le; linear_combination d 0 * k 1 + d 1 * k 0

end RankTwoForms.Same.Twist.Volume
