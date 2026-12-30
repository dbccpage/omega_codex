import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Volumes

namespace SteinbergRankThree.Descent.Base.Terms
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Power

variable {G : HaarGroup} {B F : Base G} {𝓕 : Family F.V} (σ : Terms B F 𝓕) {X : ℕ → Sys F.Ω} {X' : Sys B.Ω} {ε : ℝ}

theorem covers_of_hulls {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω) (e : 0 < ε) : ∃ δ > 0, ∀ (P X : Sys Ω) (v : ℝ), P.Over V.const V.field →
    X.Over V.const V.field → 0 < v → v * (1 - δ) ≤ P.hull V.const v → (P * X).hull V.const (v / δ) ≤ v * (1 + 5 * δ) → Sys.Covers V.const ε P X := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε / 26 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨θ ^ 2, by positivity, fun P X v g x v0 f b M m Λ l => ?_⟩
  have t2 : θ ^ 2 ≤ θ := by nlinarith
  obtain ⟨s, c, -, h, k⟩ := Fixed.exists_share (k' := V.const) (t := 1 + θ) (L := v / θ ^ 2) (.refl V.field) V.le (fun _ => id) V.polarised_const_rich V.polarised_const_rich g x
    (by positivity) (by positivity)
  obtain ⟨h₁, h₂⟩ := h v v0.le
  replace k := k M 0 Λ m le_rfl l
  have d : (P * X).hull V.const (v / θ ^ 2) / (v / θ ^ 2) ≤ 6 * θ ^ 2 := by grw [b]; field_simp; linarith
  grw [d] at k h₂
  have c1 : c ≤ 12 * θ * v := le_of_mul_le_mul_left (by linarith) t0
  have s1 : 1 - 13 * θ ≤ s := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left t2 v0.le]) v0
  replace te := mul_le_mul_of_nonneg_left te l
  obtain s0 | s0 := le_total s 0
  · linarith [mul_le_mul_of_nonneg_left (s1.trans s0) l, (x.top.mul m).hull_le l, Sys.hull_nonneg (X := P * M) (k := V.const) l]
  have e (X : Sys Ω) : X.map (PartialFieldEmb.refl V.field).toPPoint = X := X.sys_source
  simp only [mul_zero, Sys.hull_zero, sub_zero, e] at k
  grw [← Sys.hull_mono l (le_mul_of_one_le_left l (le_add_of_nonneg_right t0.le)), ← mul_le_mul_of_nonneg_right s1 (Sys.hull_nonneg l), t2] at k
  linarith [mul_le_mul_of_nonneg_left ((x.top.mul m).hull_le l) t0.le, mul_le_mul_of_nonneg_left ((g.top.mul m).hull_le l) t0.le,
    mul_le_mul_of_nonneg_left t2 l]

theorem full_pad {Ω : Lin} [Tensor Ω] (V : Variety Ω) {m δ : ℝ} (m0 : 0 < m) (d : 0 < δ) :
    ∀ᶠ p in V.pads (1 * m), 0 < p.2 * m ^ 2 ∧ p.2 * m ^ 2 * (1 - δ) < p.1.hull V.const (p.2 * m ^ 2) := by
  rw [one_mul]
  filter_upwards [V.pad_over m0, V.full (δ := δ / 2 * m ^ 2) m0 (by positivity)] with p ⟨_, k⟩ h
  exact ⟨by positivity, by linarith [show 0 < p.2 * m ^ 2 * δ by positivity]⟩

theorem narrow_terms (e : 0 < ε) : ∃ γ > 0, ∀ X X', ∀ m > 0, σ.Rep X X' → B.V.Narrow X' (γ * m) γ →
    ∀ᶠ n in 𝓕.𝒰, F.V.Narrow (X n) (2 * (𝓕.unit n * m)) ε := by
  obtain ⟨δ, d, cov⟩ := covers_of_hulls F.V e
  obtain ⟨γ, g, lt⟩ := (near_zero (f := fun γ => (1 + γ) ^ 2 + γ * δ⁻¹) (g := fun _ => 1 + 5 * δ) (by simpa)).exists_gt
  refine ⟨γ, g, fun X X' m m0 h x => ?_⟩
  have := B.V.pads_neBot (mul_pos one_pos m0)
  obtain ⟨p, hi, ⟨k, lo⟩, P, r, w, -⟩ := ((level_lt x m0 one_pos (by positivity) lt).and ((full_pad B.V m0 d).and (σ.pads m0 one_pos one_lt_two e))).exists
  filter_upwards [h.terms, r.terms, (r.tendsto k.le).eventually_const_le lo, ((r.mul h).tendsto (div_pos k d).le).eventually_le_const ((div_lt_iff₀' k).1 hi)]
    with n x o lo hi
  exact ⟨x, _, w n, cov _ _ _ o x k lo hi⟩

theorem narrow_of_terms (e : 0 < ε) : ∃ γ > 0, ∃ C, ∀ X X', ∀ m > 0, σ.Rep X X' → (∀ᶠ n in 𝓕.𝒰, F.V.Narrow (X n) (γ * (𝓕.unit n * m)) γ) →
    B.V.Narrow X' (C * m) ε := by
  obtain ⟨δ, d, cov⟩ := covers_of_hulls B.V e
  obtain ⟨C, c⟩ := B.V.pad_width
  obtain ⟨γ, g, lt⟩ := (near_zero (f := fun γ => (γ + (1 + γ + γ)) ^ 2 + (0 + γ) * (1 + δ)) (g := fun γ => 1 - γ + δ ^ 3) (by simp [d])).exists_gt
  refine ⟨γ, g, C, fun X X' m m0 h x => ?_⟩
  have w := mul_pos one_pos m0
  have := B.V.pads_neBot w
  have key := σ.level_le (c := 1 + 5 * δ) (d := δ ^ 3) h.over m0 one_pos g zero_le_one (lt_add_of_pos_right 1 d) (inv_pos.2 d) (by linarith)
    (by field_simp; linarith [pow_pos d 2])
  obtain ⟨p, key, ⟨k, lo⟩, ⟨w, -⟩, P, r, width, full⟩ := (key.and ((full_pad B.V m0 d).and ((c _ w).and (σ.pads m0 g (lt_add_of_pos_right 1 g) g)))).exists
  refine ⟨h.over, _, by rwa [one_mul] at w, cov _ _ _ r.over h.over k lo.le ((div_le_iff₀' k).1 (key _ (r.mul h) ?_))⟩
  filter_upwards [x, r.terms] with n x o
  have s := mul_pos (𝓕.unit_pos n) m0
  have := F.V.pads_neBot (mul_pos g s)
  have y := (Polarised.Narrow.of_width (width n) le_rfl).mul x
  rw [← add_mul] at y
  refine Eventually.frequently ?_
  filter_upwards [level_lt y s g (by positivity) lt, full n, F.V.pad_over (mul_pos g s)] with q hi lo a
  rw [Pi.mul_apply]
  linarith [lo 1 zero_le_one (one_le_pow₀ (by linarith)), level_le_of_covers (Sys.covers_mul F.V.polarised_const_rich o x.1) s zero_le_one a]

variable {σ}

theorem Rep.rational (h : σ.Rep X X') (x : B.V.Finite X') : 𝓕.Rational X := ⟨h.terms, fun ε e => by
  obtain ⟨γ, g, k⟩ := σ.narrow_terms e
  obtain ⟨C, c⟩ := x.covered γ g
  refine ⟨2 * max C 1 / γ, ?_⟩
  filter_upwards [c, eventually_gt_atTop 0] with j c p
  exact (k _ _ (max C 1 / γ * j) (by positivity) (h.pow j) (.mono ⟨x.over.pow j, c⟩ (by field_simp; simp) le_rfl)).mono
    fun n k => k.mono (le_of_eq (by ring)) le_rfl⟩

theorem Rep.finite (h : σ.Rep X X') (x : 𝓕.Rational X) : B.V.Finite X' := ⟨h.over, fun ε e => by
  obtain ⟨γ, g, D, k⟩ := σ.narrow_of_terms e
  obtain ⟨C, c⟩ := x.narrow γ g
  refine ⟨D * (max C 1 / γ), ?_⟩
  filter_upwards [c, eventually_gt_atTop 0] with j c p
  rw [mul_assoc]
  exact (k _ _ _ (by positivity) (h.pow j) (c.mono fun n c => c.mono (by have := 𝓕.unit_pos n; field_simp; simp) le_rfl)).2⟩

end SteinbergRankThree.Descent.Base.Terms
