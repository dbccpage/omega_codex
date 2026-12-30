import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Petridis
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.SubsystemDimensions

namespace SteinbergRankThree.Descent.Relations
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {V : Hodge.Variety Ω} {𝓕 : Family V} {X P Z : ℕ → Sys Ω} {a b c σ ε : ℝ}

theorem narrow_of_share (h : 𝓕.HasShare P Z σ) (p : 0 < σ) (l : 1 - σ < ε) (z : ∀ᶠ n in 𝓕.𝒰, V.Width (Z n) (a * 𝓕.unit n)) :
    ∀ᶠ n in 𝓕.𝒰, V.Narrow (P n) (a * 𝓕.unit n) ε := by
  filter_upwards [z, h.sub, h.over (Rational.of_width z).over p, (h.share.const_sub 1).eventually_le_const l] with n z s o l
  refine ⟨o, _, z, fun M m Λ q => ?_⟩
  have k := (s.mul_right m.source).raw_le_raw q
  have := m.pos; have := (V.width_over z).pos
  rw [(o.top.mul m).raw_eq_rank_mul_hull, ((V.width_over z).top.mul m).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul] at k
  linear_combination (norm := (apply le_of_eq; field)) k / ((Z n).rank * M.rank) + Λ * l +
    mul_le_mul_of_nonneg_left ((o.top.mul m).hull_le q) (sub_nonneg.2 s.rank_le) / (Z n).rank

variable [Complete Ω]

theorem smul_proj_le (h : 𝓕.HasShare P Z σ) (z : 𝓕.Rational Z) (p : 0 < σ) : σ • 𝓕.proj P ≤ 𝓕.proj Z := fun Y => by
  by_cases y : V.Finite Y
  swap; · simp [Variety.cls_of_not y]
  obtain ⟨Q, q, k⟩ := (Hodge.Pads.within h).chain' z
  simp only [smul_dot, dot_comm _ (V.cls Y), dot_smul, cls_dot_proj z y, cls_dot_proj (h.rational z p) y]
  refine (le_add_of_nonneg_right ?_).trans (k _ (𝓕.rational_line y))
  obtain rfl | l := h.le_one.eq_or_lt
  exacts [by simp, mul_nonneg (sub_pos.2 l).le (inter_nonneg (𝓕.rational_line y) (q l).1)]

theorem price_three_term_hull_le_sqrt_vol (x : 𝓕.Rational X) (p : 0 < a) (l : a ≤ b) (l' : b ≤ c) : (a⁻¹ - (a + b)⁻¹) * 𝓕.hull X (a ^ 2) +
    ((a + b)⁻¹ - (b + c)⁻¹) * 𝓕.hull X (b ^ 2) + (b + c)⁻¹ * 𝓕.hull X (c ^ 2) ≤ √(𝓕.vol X) := by
  have b0 := p.trans_le l; have := b0.trans_le l'
  refine le_of_eq_of_le (by simp [Fin.sum_univ_three]) (sum_hull_le (s := .univ) (c := ![a⁻¹ - (a + b)⁻¹, (a + b)⁻¹ - (b + c)⁻¹, (b + c)⁻¹])
    (Λ := fun i => ![a, b, c] i ^ 2) x (fun i _ => ?_) (fun _ _ => sq_nonneg _) fun u q => ?_)
  · fin_cases i
    exacts [sub_nonneg.2 (inv_anti₀ p (by linarith)), sub_nonneg.2 (inv_anti₀ (by positivity) (by linarith)), inv_nonneg.2 (by positivity)]
  obtain ⟨r, z, rfl⟩ : ∃ r ≥ 0, r ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt q⟩
  have step {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) : (min (r ^ 2) (b ^ 2) - min (r ^ 2) (a ^ 2)) / (a + b) ≤ min r b - min r a := by
    refine div_le_of_le_mul₀ (by linarith) (by simp [l]) ?_
    simp only [min_def, sq_le_sq₀ z p, sq_le_sq₀ z (p.trans l)]
    split_ifs <;> nlinarith
  simp only [Fin.sum_univ_three, Matrix.cons_val, Real.sqrt_sq z]
  have first := step le_rfl p.le
  rw [min_eq_right z, zero_pow two_ne_zero, min_eq_right q, zero_add] at first
  linear_combination first + step p.le l + step b0.le l' + min_le_left r c

end

variable {G : HaarGroup} {F : Base G} {𝓕 : Family F.V} {X : ℕ → Sys F.Ω} {d δ K : ℝ}

theorem exists_hull_le (x : 𝓕.Rational X) (l : F.H ⬝ 𝓕.proj X < d) (k : 2 ≤ K) : ∃ δ > 0, ∀ᶠ w : ℝ in atTop, ∀ P, 𝓕.Rational P →
    w ^ 2 - 2 * w * δ ≤ 𝓕.hull P (w ^ 2) → F.H ⬝ 𝓕.proj P ≤ w + δ → 𝓕.hull (P * X) ((K * w) ^ 2) < w ^ 2 + 2 * w * d := by
  set e := F.H ⬝ 𝓕.proj X
  have c : ContinuousAt (fun δ => (1 + δ + K) * (e + δ + 2 * δ * (1 - (2 + δ)⁻¹) - 2 * (e - 5 * δ) / (2 + δ)) / 2 + e - 5 * δ) 0 := by fun_prop (disch := simp)
  obtain ⟨δ, p, small, lt⟩ := ((eventually_le_nhds one_pos).and (c.eventually_lt_const (u := d) (by simpa))).exists_gt
  obtain ⟨R, r, h⟩ := Base.exists_le_hull x (sub_lt_self e p)
  refine ⟨δ, p, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, eventually_ge_atTop (R / δ)] with w h w0 wide P y full degree
  rw [div_le_iff₀ p] at wide
  have u : w ≤ (1 + δ) * w := by nlinarith
  have v : (1 + δ) * w ≤ K * w := by gcongr; linarith
  replace h := (h P y δ ⟨p.le, small⟩ full degree).trans (hull_mono (y.mul x).over (sq_nonneg _) (Λ' := ((1 + δ) * w) ^ 2) (by gcongr; linarith))
  have b := (price_three_term_hull_le_sqrt_vol (y.mul x) w0 u v).trans (Growth.sqrt_le_degree (h := F.H) F.v.tower.nef_H (by simp) (y.mul x))
  rw [proj_mul y x, dot_add] at b
  have c₁ := sub_nonneg.2 (inv_anti₀ w0 (a := w + (1 + δ) * w) (by linarith))
  have c₂ := sub_nonneg.2 (inv_anti₀ (b := w + (1 + δ) * w) (by positivity) (a := (1 + δ) * w + K * w) (by linarith))
  grw [← h, ← hull_le_mul y.over x.over (sq_nonneg w), ← full, degree] at b
  linear_combination (norm := (apply le_of_eq; unfold e; field)) (1 + δ + K) * w * b + 2 * w * lt

theorem degree_le_of_slow (x : 𝓕.Over X) (d0 : 0 ≤ d) (p : 0 < δ) (small : 3 * δ ≤ 1) (h : ∀ᶠ w : ℝ in atTop, ∃ P Z κ σ, 𝓕.HasShare P Z σ ∧
    (∀ᶠ n in 𝓕.𝒰, 0 < κ n) ∧ (∀ᶠ n in 𝓕.𝒰, F.V.Width (Z n) ((w + δ) * 𝓕.unit n)) ∧ (∀ Λ ≥ 0, 𝓕.hullIn P κ Λ = 𝓕.hull P Λ) ∧
    (∀ Λ ≥ 0, 𝓕.hullIn (P * X) κ Λ = 𝓕.hull (P * X) Λ) ∧ w ^ 2 - w * δ ≤ σ * 𝓕.hullIn P κ (w ^ 2) ∧
      σ * 𝓕.hullIn (P * X) κ (2 * w ^ 2) ≤ w ^ 2 + 2 * w * d) : 𝓕.Rational X ∧ F.H ⬝ 𝓕.proj X ≤ d + 14 * δ := by
  replace h : ∀ᶠ w : ℝ in atTop, ∃ P κ, 𝓕.Rational P ∧ w ^ 2 - w * δ ≤ 𝓕.hull P (w ^ 2) ∧ 𝓕.hull (P * X) (2 * w ^ 2) ≤ w ^ 2 + 2 * w * (d + δ) ∧
      F.H ⬝ 𝓕.proj P ≤ w + 3 * δ ∧ (∀ Λ ≥ 0, 𝓕.hullIn P κ Λ = 𝓕.hull P Λ) ∧ (∀ Λ ≥ 0, 𝓕.hullIn (P * X) κ Λ = 𝓕.hull (P * X) Λ) ∧
      (∀ᶠ n in 𝓕.𝒰, 0 < κ n) ∧ ∀ᶠ n in 𝓕.𝒰, F.V.Narrow (P n) ((w + δ) * 𝓕.unit n) (1 / w) := by
    filter_upwards [h, eventually_ge_atTop (2 * d + 3 * δ)] with w ⟨P, Z, κ, σ, s, k, z, e, e', low, high⟩ wide
    have w0 : 0 < w := by linarith
    have i := isHull_hullIn s.sourced k
    have := s.nonneg
    have big : 1 - δ / w ≤ σ := by linear_combination (norm := (apply le_of_eq; field)) (low + σ * i.le (sq_nonneg w)) / w ^ 2
    have s0 : 0 < σ := (sub_pos.2 ((div_lt_one w0).2 (by linarith))).trans_le big
    have degree := (F.v.tower.nef_H.dot_le (smul_proj_le s (.of_width z) s0)).trans (Surface.Var.degree_le_of_width z)
    rw [dot_smul] at degree
    refine ⟨P, κ, s.rational (.of_width z) s0, (low.trans (mul_le_of_le_one_left (i.nonneg (sq_nonneg w)) s.le_one)).trans_eq (e _ (sq_nonneg w)),
      (e' _ (by positivity)).ge.trans (le_of_mul_le_mul_left (high.trans ?_) s0), le_of_mul_le_mul_left (degree.trans ?_) s0, e, e', k,
      narrow_of_share s s0 ((sub_le_comm.1 big).trans_lt (by gcongr; linarith)) z⟩
    · grw [← big]; linear_combination (norm := (apply le_of_eq; field)) δ * (wide + p.le)
    · grw [← big]; linear_combination (norm := (apply le_of_eq; field)) δ / w * (wide + 2 * d0)
  have r : 𝓕.Rational X := by
    refine ⟨x, fun ε e => ?_⟩
    obtain ⟨θ, t, cover⟩ := Growth.exists_covers_pow F.V.polarised_const_rich one_lt_two (half_pos e)
    obtain ⟨C, c0, c⟩ : ∃ C > 0, θ = (2 * d + 3 * δ) / C := ⟨(2 * d + 3 * δ) / θ, by positivity, by field⟩
    use 2 * C
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop c0).eventually (h.and <| (eventually_ge_atTop δ).and <|
      (tendsto_id.const_div_atTop 1).eventually_le_const (half_pos e)), eventually_gt_atTop 0] with j ⟨⟨P, κ, y, low, high, _, a, b, k, z⟩, wide, thin⟩ j0
    rw [← a _ (sq_nonneg _)] at low
    rw [← b _ (by positivity)] at high
    filter_upwards [z, k, x, (tendsto_hullIn y.over k (sq_nonneg _)).eventually_const_le (low.trans_lt' (c := (1 - θ / j) * (C * j) ^ 2)
        (by linear_combination (norm := (apply le_of_eq; rw [c]; field)) 2 * C * j * (d0 + p))),
      (tendsto_hullIn (y.over.mul x) k (by positivity)).eventually_le_const (high.trans_lt (c := (1 + θ / j) * (C * j) ^ 2)
        (by linear_combination (norm := (apply le_of_eq; rw [c]; field)) C * j * p))] with n z k x low high
    have u := mul_pos k (𝓕.sq_unit_pos n)
    have := 𝓕.unit_pos n
    rw [le_div_iff₀ u] at low
    rw [div_le_iff₀ u, mul_left_comm _ 2] at high
    exact (z.covers (cover z.1.top x.top (u := κ n * 𝓕.unit n ^ 2 * (C * j) ^ 2) (by positivity) j0 (by linarith) (high.trans_eq (by ring))) (x.pow j)).mono
      (by linear_combination 𝓕.unit n * wide) (by rw [id] at thin; linarith only [thin])
  refine ⟨r, not_lt.1 fun l => ?_⟩
  obtain ⟨R, r0, k⟩ := Base.exists_le_hull r l
  obtain ⟨w, ⟨P, -, y, low, high, degree, -⟩, k, wide⟩ := (h.and (k.and (eventually_gt_atTop (3 * R)))).exists
  have := mul_pos (show 0 < w by linarith) p
  linarith [k P y (3 * δ) ⟨by positivity, small⟩ (by linarith) degree, hull_mono (y.mul r).over (sq_nonneg (w + R)) (Λ' := 2 * w ^ 2) (by nlinarith)]

end SteinbergRankThree.Descent.Relations
