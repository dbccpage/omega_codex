import Gln.GaussianModel.RankTwo.Descent.Classes.Roofs

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Roofs Filter Topology Real
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z W V R C D : ∀ n, Sys (Ω n)}
  {j : I → ℕ} {α β s p τ θ c ω : ℝ} {a b : Fin 2 → ℝ} {ζ : 𝓕.Cl}

theorem two_hulls_le_dot (r : 𝓕.Rational R) (z : Nef ζ) (v : 𝓕.vol ζ = α ^ 2) (a0 : 0 < α) (b0 : 0 < β) :
    2 * (β * 𝓕.hull R (α ^ 2) + α * 𝓕.hull R (β ^ 2)) ≤ (α + β) * 𝓕.dot ζ (𝓕.cls R) := by
  have p : 0 < α * (α + β) := by positivity
  have h := bogomolov (s := .univ) (c := fun i => ![β, α] i / (α * (α + β))) (Λ := ![α ^ 2, β ^ 2]) r
    (fun i _ => by fin_cases i <;> constructor <;> simp <;> positivity) fun r r0 => by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_le_iff₀ p, Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      obtain x | x := le_total r α <;> obtain y | y := le_total r β <;> have u := sub_nonneg.2 x <;> have w := sub_nonneg.2 y
      · grw [min_le_left, min_le_left]; nlinarith [mul_nonneg (mul_nonneg r0 (add_pos a0 b0).le) u]
      · grw [min_le_left, min_le_right]; nlinarith [mul_nonneg (mul_nonneg b0.le u) w, mul_nonneg (mul_nonneg r0 (add_pos a0 b0).le) (add_nonneg u w)]
      · grw [min_le_right, min_le_left]; nlinarith [mul_nonneg (mul_nonneg a0.le u) w]
      · grw [min_le_right, min_le_right]; nlinarith [mul_nonneg p.le w]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Fintype.card_fin, div_pow, div_le_iff₀ (pow_pos p 2)] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, volume_eq_vol (.cls R), vol_eq_dot] at h v
  have hodge := dot_hodge (z.dot_nonneg z) (𝓕.cls R)
  rw [show 𝓕.dot ζ ζ = 2 * α ^ 2 by linarith] at hodge
  exact le_of_sq_le_sq (by linarith [mul_le_mul_of_nonneg_left hodge (sq_nonneg (α + β))]) (mul_nonneg (add_pos a0 b0).le (z.dot_nonneg (.cls R)))

theorem smul_cls_le_of_isSub (r : 𝓕.Rational R) (sub : ∀ᶠ n in 𝓕.𝒰, (D n).IsSub (𝓕.const n) (R n))
    (t : Tendsto (fun n => (D n).rank / (R n).rank) 𝓕.𝒰 (𝓝 s)) (le : s ≤ 1) : s • 𝓕.cls D ≤ 𝓕.cls R := by
  simp only [Sys.IsSub, skolem] at sub
  obtain ⟨C, N, A, h⟩ := sub
  have := cls_pieces (r.congr (h.mono fun _ h => h.2.2.2.symm)) (h.mono fun _ h => ⟨h.1, h.2.1⟩) (t.congr' (h.mono fun _ h => by simp [← h.2.2.1, ← h.2.2.2]))
  rw [cls_congr (h.mono fun _ h => h.2.2.1), cls_congr (h.mono fun _ h => h.2.2.2)] at this
  exact le_of_add_le_of_nonneg_left this ((Nef.cls _).smul (sub_nonneg.2 le)).nonneg

theorem exists_class_of_cuts (cut : 𝓕.IsCut V j s C Y) (d : 𝓕.IsCut V j p D Y) (t : 𝓕.Timed V j τ) (y : 𝓕.Even Y a) (v : 𝓕.Even V b) (s0 : 0 < s) (p0 : 0 < p)
    (big : (1 - θ) * exp (-τ) ≤ p) (i : 𝓕.Incl Z D) (z : 𝓕.Over Z) (vol : 𝓕.vol (𝓕.cls Z) = α ^ 2) (line : α ^ 2 ≤ 𝓕.hull Z (α ^ 2))
    (many : c * exp (-τ) ≤ s * 𝓕.hull C (β ^ 2)) (a0 : 0 < α) (b0 : 0 < β) : ∃ ρ, Nef ρ ∧ (1 - θ) • 𝓕.cls Z ≤ ρ ∧
      𝓕.dot 𝓕.rulings ρ ≤ 𝓕.dot 𝓕.rulings (𝓕.cls Y) - τ * 𝓕.dot 𝓕.rulings (𝓕.cls V) ∧ 2 * (β * ((1 - θ) * α ^ 2) + α * c) ≤ (α + β) * 𝓕.dot (𝓕.cls Z) ρ := by
  obtain ⟨r, R, sum, sr, pr, sub⟩ := cut.sup d
  rw [eventually_and] at sub
  have r0 := s0.trans_le sr
  have q := sum.rational r0 y.rational
  refine ⟨_, .cls R, ?_, ?_, le_trans ?_ (two_hulls_le_dot q (.cls Z) vol a0 b0)⟩
  · refine le_trans ?_ (smul_cls_le_of_isSub q sub.2 ((d.share.div sum.share r0.ne').congr'
      (Eventually.mono d.over fun n x => div_div_div_cancel_right₀ x.pos.ne' ..)) (div_le_one_of_le₀ pr r0.le))
    exact smul_le_smul' (((le_div_iff₀ (exp_pos _)).2 big).trans (div_le_div_of_nonneg_left p0.le r0 (sum.share_le t))) (i.cls_le z (d.rational p0 y.rational))
      (by positivity) (Nef.cls _).nonneg
  · simp only [dot_rulings_cls, q, y.rational, v.rational, y.deg_eq, v.deg_eq]
    linarith [sum.deg_le t r0 y v 0, sum.deg_le t r0 y v 1]
  gcongr
  · linarith [hull_tail_of_cuts d sum t p0 pr sub.2 le_rfl (sq_nonneg α) (line.trans (hull_le_of_incl i z (d.over_left p0) (sq_nonneg _))) big, hull_nonneg q.over le_rfl]
  · refine le_of_mul_le_mul_right ((many.trans (hull_le_of_cuts cut sum s0 sr sub.1 (sq_nonneg _))).trans ?_) (exp_pos _)
    exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (sum.share_le t) (hull_nonneg q.over (sq_nonneg _)))

theorem Divides.le_vol (h : Divides 𝓕 c (β ^ 2) X Y) (le : 𝓕.Precedes (W * X * Z) Y) (w : 𝓕.Box W fun _ => ω) (w0 : 0 < ω) (x : 𝓕.Rational X)
    (y : 𝓕.Box Y fun _ => β) (z : 𝓕.Rational Z) (v : 𝓕.vol (𝓕.cls Z) = α ^ 2) (c0 : 0 < c) (a0 : 0 < α) (b0 : 0 < β) :
    2 * (β * α ^ 2 + α * c) ≤ (α + β) * (β * (2 * β - 𝓕.dot 𝓕.rulings (𝓕.cls X)) - 𝓕.dot (𝓕.cls X) (𝓕.cls Z)) := by
  refine sub_nonneg.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun θ => (α + β) * (β * (2 * β + 4 * θ - 𝓕.dot 𝓕.rulings (𝓕.cls X)) -
    (1 - θ) * 𝓕.dot (𝓕.cls X) (𝓕.cls Z)) - 2 * (β * ((1 - θ) * α ^ 2) + α * c)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ ⟨t0, t1⟩
  obtain ⟨τ, pos, h, cut⟩ := ((eventually_gt_atTop 0).and (h.and (iteratedSlowFilter_cut le w w0 x y.even.rational z t0 t1))).exists
  have e : 0 < τ * θ := by positivity
  obtain ⟨k, ⟨j, t, h⟩, cut, le, lw, lx, lz, box, o, line, d₁, d₂, d₃⟩ := (h.and ((cut _ e).and (iteratedSlowFilter_of_slow (le.slow.and ((lifts w.even.rational).and ((lifts x).and
    ((lifts z).and (y.slow.and ((lift_rulings 𝓕).and ((hull_bundle (z.pow τ) (cls_pow z τ)).and ((dot_lift 𝓕.rulings (𝓕.cls X)).and
    ((dot_lift (𝓕.cls X) (𝓕.cls Z)).and (vol_lift (𝓕.cls Z)))))))))))))).exists
  simp only [o, ← lx.cls, ← lz.cls, bundle_def, map_pow, map_mul, v, ← mul_pow] at d₁ d₂ d₃ le box line
  obtain ⟨U, u, s, C, even, small, h, many⟩ := h _ e
  obtain ⟨R, a, p, D, r, i, roof, -, cut, p0, big, sub⟩ := cut j t
  have s0 := (le_of_cut h t (by positivity) (by positivity) many).1
  obtain ⟨C', h', i⟩ := h.incl t (i.mul_right even.over) (r.mul even).over
  obtain ⟨ρ, n, lo, deg, main⟩ := exists_class_of_cuts (α := τ * α) (β := τ * β) (c := τ ^ 2 * c) h' (cut.mul_right even.over) t (r.mul even) lx.even s0 p0 big
    (sub.comp (incl_mul (cut.over_left p0) even.over)) (lz.even.over.pow τ) (by simp [cls_pow lz.rational, vol_smul, d₃, mul_pow]) (by simp [line _ (sq_nonneg _)])
    (by grw [many, mul_pow, hull_le_of_incl (i s0) (h.over_left s0) (h'.over_left s0) (by positivity)]) (by positivity) (by positivity)
  have hi := le.inter_le ((lw.rational.mul lx.rational).mul lz.rational) box.even.rational (.of n)
  replace roof := (nef_rulings _).dot_mono roof
  replace lo := (Nef.cls (bundle k X)).dot_mono lo
  simp only [← dot_apply, cls_mul (lw.rational.mul lx.rational) lz.rational, cls_mul lw.rational lx.rational, cls_mul r.rational even.rational, cls_pow box.even.rational,
    cls_pow lz.rational, cls_box box, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_rulings_self, dot_rulings_cls even.rational, even.deg_eq, d₁, d₂]
    at hi roof lo deg main
  have deg : (𝓕.scale k).dot (𝓕.scale k).rulings ρ ≤ τ * (2 * β + 4 * θ - 𝓕.dot 𝓕.rulings (𝓕.cls X)) := by linarith [small 0, small 1]
  have : (𝓕.scale k).dot ((𝓕.scale k).cls (bundle k Z)) ρ ≤ τ * (β * (2 * β + 4 * θ - 𝓕.dot 𝓕.rulings (𝓕.cls X)) - (1 - θ) * 𝓕.dot (𝓕.cls X) (𝓕.cls Z)) := by
    linarith [mul_le_mul_of_nonneg_left deg b0.le, (Nef.cls (bundle k W)).dot_nonneg n]
  grw [this] at main
  exact le_of_mul_le_mul_left (a := (τ : ℝ) ^ 3) (by linarith) (by positivity)

end RankTwoForms.Descent
