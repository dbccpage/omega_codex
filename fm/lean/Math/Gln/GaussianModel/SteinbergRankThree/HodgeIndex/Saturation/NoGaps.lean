import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.IntegralFunctions
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Main

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {L X Y Z : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {t c Λ : ℝ}

theorem Saturation.tendsto_hull (h : 𝓕.Late p X) (b : 𝓕.IsBase p) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    Tendsto (fun n => ((p n).1 * X n).hull V.const ((p n).2 * 𝓕.unit n ^ 2 * Λ) / ((p n).2 * 𝓕.unit n ^ 2)) 𝓕.𝒰 (𝓝 (𝓕.hull X Λ)) :=
  h.hull_eq l ▸ tendsto_hullIn (b.over.mul x) b.pos l

theorem Saturation.tendsto_hull_div_vol (h : 𝓕.Late p X) (b : 𝓕.IsBase p) (x : 𝓕.Pure X) (l : 0 ≤ Λ) (big : 𝓕.vol X ≤ Λ) :
    Tendsto (fun n => ((p n).1 * X n).hull V.const ((p n).2 * 𝓕.unit n ^ 2 * Λ) / ((p n).2 * 𝓕.unit n ^ 2)) 𝓕.𝒰 (𝓝 (𝓕.vol X)) :=
  (x.hull_eq l).trans (min_eq_left big) ▸ Saturation.tendsto_hull h b x.rational.over l

variable [Complete Ω]

theorem Pure.lt_corank (l : 𝓕.Pure L) (h : 𝓕.HasShare L X 1) (x : 𝓕.Rational X) (z : 𝓕.Rational Z) (b : 𝓕.IsBase p) (late : 𝓕.Late p X)
    (t0 : 0 < t) (t1 : t < 1) (Λ0 : 0 ≤ Λ) (lt : c < 𝓕.hull X Λ - 𝓕.vol L) : ∃ θ > 0, ∀ᶠ n in 𝓕.𝒰,
      ∀ B, ((p n).1 * L n).IsSub V.const B → B.IsSub V.const ((p n).1 * X n) → Saturation.Integral V.const t θ (Z n) ((p n).1 * L n) B →
        c * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * X n).rank < ((p n).1 * X n).size - B.size := by
  by_contra! no
  obtain ⟨B, i⟩ := exists_diagonal_pos no
    fun _ le ⟨a, b, i, d⟩ => ⟨a, b, fun M j Λ m l => (i M j Λ m l).trans (by gcongr), d⟩
  obtain ⟨σ, lo⟩ := exists_hasShare ((i 1 one_pos).mono fun _ i => i.1)
  obtain ⟨τ, hi⟩ := exists_hasShare ((i 1 one_pos).mono fun _ i => i.2.1)
  have e := tendsto_nhds_unique (lo.trans hi).share (h.mul_left b.over).share
  obtain rfl : σ = 1 := by nlinarith [lo.le_one, hi.le_one, lo.nonneg]
  obtain rfl : τ = 1 := by simpa using e
  have l' := b.rational.mul l.rational
  have x' := b.rational.mul x
  have o := hi.over x'.over one_pos
  have r := (hi.incl.covers o x'.over).rational x' o
  have cov := lo.incl.covers l'.over o
  have v := (vol_le_of_integral (fun θ e => (i θ e).mono fun _ i => i.2.2.1) t0 t1 cov r l' z).trans (mul_comm L _ ▸ b.null.vol_mul l.rational).le
  have v0 := vol_nonneg r
  have pure := pure_of_le r ((cov.hull_le o l'.over v0).trans' (((b.null.mul_hull l.rational.over v0).trans (l.hull_eq v0)).trans (min_eq_right v)).ge)
  have := late.hull_le_sub Λ0 hi ((i 1 one_pos).mono fun _ i => i.2.2.2)
  linarith [pure.hull_eq Λ0, min_le_left (𝓕.vol B) Λ]

theorem Pure.hull_sub_le (l : 𝓕.Pure L) (h : 𝓕.HasShare L X 1) (x : 𝓕.Rational X) (z : 𝓕.Rational Z) (bd : 𝓕.BoundedBy (X * Z) Λ) (Λ0 : 0 < Λ) :
    𝓕.hull X Λ - 𝓕.vol L ≤ 𝓕.hull (X * Z) Λ - 𝓕.hull (L * Z) Λ := by
  have l' := l.rational.over.mul z.over
  have x' := x.over.mul z.over
  have Λ₂ : 0 ≤ 2 * Λ := by positivity
  refine le_trans ?_ (sub_le_sub (bd _ Λ₂) (hull_mono l' Λ0.le (by linarith : Λ ≤ 2 * Λ)))
  obtain ⟨p, b, late⟩ := exists_base (𝓕 := 𝓕) (X := ![L * Z, X * Z, X]) (by simp [Fin.forall_fin_succ, l', x', x.over])
  have t₁ := Saturation.tendsto_hull (X := L * Z) (late 0) b l' Λ₂
  have t₂ := Saturation.tendsto_hull (X := X * Z) (late 1) b x' Λ₂
  have t₃ := Saturation.tendsto_hull (X := X * Z) (late 1) b x' Λ0.le
  have lim (c : ℝ) : Tendsto (fun t : ℝ => t * (c + (t - 1))) (𝓝[<] 1) (𝓝 c) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (lim _) (eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun t ⟨t0, t1⟩ => ?_)
  obtain ⟨θ, θ0, big⟩ := l.lt_corank h x z b (late 2) t0 t1 Λ0.le (c := 𝓕.hull X Λ - 𝓕.vol L + (t - 1)) (by simpa)
  generalize 𝓕.hull X Λ - 𝓕.vol L + (t - 1) = c at big ⊢
  have h' := h.mul_left b.over
  refine ge_of_tendsto (t₂.sub (one_mul (𝓕.hull (L * Z) (2 * Λ)) ▸ h'.share.mul t₁)) ?_
  filter_upwards [big, h'.sub, h'.share.eventually_const_lt one_half_lt_one, b.pos, z.over, b.over.mul l.rational.over,
    b.over.mul x.over, (t₂.sub t₃).eventually_lt_const ((sub_nonpos.2 (bd _ Λ₂)).trans_lt (half_pos (mul_pos Λ0 θ0)))] with n big sub half pos z l x small
  replace pos := mul_pos pos (𝓕.sq_unit_pos n)
  simp only [Pi.mul_apply, ← mul_assoc (p n).1] at sub half l x small ⊢
  generalize (p n).2 * 𝓕.unit n ^ 2 = κ, (p n).1 * L n = L', (p n).1 * X n = X' at *
  have := x.pos; have := z.pos
  rw [lt_div_iff₀ x.pos] at half
  rw [mul_left_comm κ] at small ⊢
  rw [← sub_div, div_lt_iff₀ pos] at small
  obtain ⟨B, lo, hi, int, cor⟩ := Saturation.exists_integral_sub V.polarised_const_rich sub l.top x.top z.top t0.le (mul_pos pos Λ0) (θ := θ) (by
    rw [(x.mul z).raw_eq_rank_mul_hull, (x.mul z).raw_eq_rank_mul_hull, ← mul_sub, Sys.rank_mul]
    grw [small, ← half]; linarith)
  grw [← big B lo hi int, (x.mul z).raw_eq_rank_mul_hull, (l.mul z).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul] at cor
  generalize 2 * (κ * Λ) = Λ' at cor ⊢
  refine le_of_mul_le_mul_right ?_ z.pos
  field_simp at cor ⊢; linarith

theorem Pure.vol_sub_le (l : 𝓕.Pure L) (h : 𝓕.HasShare L X 1) (x : 𝓕.Pure X) (z : 𝓕.Rational Z) (l' : 𝓕.Pure (L * Z)) (x' : 𝓕.Pure (X * Z)) :
    𝓕.vol X - 𝓕.vol L ≤ 𝓕.vol (X * Z) - 𝓕.vol (L * Z) := by
  obtain ⟨Λ, p, a, b, c⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (𝓕.vol X)).and
    ((eventually_ge_atTop (𝓕.vol (L * Z))).and (eventually_ge_atTop (𝓕.vol (X * Z)))))).exists
  simpa only [x.hull_eq p.le, l'.hull_eq p.le, x'.hull_eq p.le, min_eq_left, a, b, c] using
    l.hull_sub_le h x.rational z (fun _ q => by simp [x'.hull_eq q, x'.hull_eq p.le, c]) p

theorem Incl.exists_sub (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : ∃ K, 𝓕.HasShare K Y 1 ∧ 𝓕.Covers K X ∧ 𝓕.Covers X K := by
  have key : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ K : Sys Ω, K.IsSub V.const (Y n) ∧ dist (K.rank / (Y n).rank) 1 < ε ∧
      Sys.Covers V.const ε K (X n) ∧ Sys.Covers V.const ε (X n) K := fun ε e => by
    obtain ⟨δ, δ0, δ₁, δ₂⟩ : ∃ δ > 0, δ ≤ ε / 4 ∧ δ ≤ 1 / 4 := ⟨_, lt_min (by positivity) (by positivity), min_le_left .., min_le_right ..⟩
    filter_upwards [h δ δ0, x, y] with n ⟨Q, N, A, N', A', q, q0, eX, eY, le, move, gen⟩ x y
    have o := eX ▸ x.mul (Sys.over_const q q0)
    have same {M : Sys Ω} {Λ} (m : M.Over V.const ⊤) (l : 0 ≤ Λ) : (X n * M).hull V.const Λ = (sys N A * M).hull V.const Λ := by
      rw [eX, mul_right_comm, Sys.hull_mul_const V.polarised_const_rich (x.top.mul m).source (Sys.over_const q q0) l]
    have r := y.pos
    rw [← eY, Sys.rank_sys] at move gen r ⊢
    rw [sup_comm, exc_sup_eq_sub_of_le le] at gen
    have kN := (Sys.over_sys.1 o).1
    have r₁ : exc N' A' ≤ 2 * exc N A' := by nlinarith
    have r₂ : exc N' A' ≤ 2 * exc N A := by nlinarith [excess_le_add_inf₂ N A' A, dist_inf_eq N A A', exc_nonneg (N ⊓ A') A]
    have o' : (sys N A').Over V.const ⊤ := Sys.over_sys.2 ⟨kN, trivial, by linarith⟩
    refine ⟨_, Sys.isSub_sys kN le A', ?_, fun M m Λ l => same m l ▸ ?_, fun M m Λ l => same m l ▸ ?_⟩
    · rw [Sys.rank_sys, Real.dist_eq, abs_sub_comm, one_sub_div r.ne', abs_of_nonneg (div_nonneg (sub_nonneg.2 (excess_mono₃ le le_rfl)) r.le), div_lt_iff₀ r]
      nlinarith
    · exact ((Sys.incl_sys (ε := 2 * δ) le_rfl (by nlinarith) (by nlinarith)).covers V.polarised_const_rich o o').mono (by linarith) M m Λ l
    · exact ((Sys.incl_sys (ε := 2 * δ) le_rfl (by rw [dist_comm]; nlinarith) (by nlinarith)).covers V.polarised_const_rich o' o).mono (by linarith) M m Λ l
  obtain ⟨K, k⟩ := exists_diagonal_pos key fun _ l ⟨a, b, c, d⟩ => ⟨a, b.trans_le l, c.mono l, d.mono l⟩
  exact ⟨K, ⟨(k 1 one_pos).mono fun _ k => k.1, Metric.tendsto_nhds.2 fun ε e => (k ε e).mono fun _ k => k.2.1⟩,
    fun ε e => (k ε e).mono fun _ k => k.2.2.1, fun ε e => (k ε e).mono fun _ k => k.2.2.2⟩

theorem Incl.vol_sub_le (h : 𝓕.Incl X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) :
    𝓕.vol Y - 𝓕.vol X ≤ 𝓕.vol (Y * Z) - 𝓕.vol (X * Z) := by
  obtain ⟨K, h, c, c'⟩ := h.exists_sub x.over y.over
  have r := c'.rational x (h.over y.over one_pos)
  have a := c'.vol_le x r.over
  have b := (c.mul_right z.over).vol_le (r.mul z) (x.mul z).over
  have share : ∀ᶠ k in 𝓕.slow, 𝓕.HasShare (fun n => K n ^ k n) (fun n => Y n ^ k n) 1 := by
    filter_upwards [slow_tendsto, slow_of_eventually (.of_forall fun j =>
      Metric.tendsto_nhds.1 (h.pow y.over j).share _ (Nat.one_div_pos_of_nat (n := j)))] with k t near
    refine ⟨by filter_upwards [h.sub, y.over] with n h y using h.pow y.source _, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    exact squeeze_zero' (by simp) (near.mono fun n h => by simpa using h.le) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t)
  obtain ⟨k, h, z, ⟨p₁, e₁⟩, ⟨p₂, e₂⟩, ⟨p₃, e₃⟩, p₄, e₄⟩ :=
    (share.and (z.up.and (r.slow_pure.and (y.slow_pure.and ((r.mul z).slow_pure.and (y.mul z).slow_pure))))).exists
  simp only [Pi.mul_apply, mul_pow] at p₃ p₄ e₃ e₄
  have := p₁.vol_sub_le (hasShare_scale.2 h) p₂ z p₃ p₄
  simp only [Pi.mul_def] at this a b ⊢ e₃ e₄
  linarith

theorem vol_mul_sub_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) :
    𝓕.vol (X * Y) - 𝓕.vol X ≤ 𝓕.vol (X * Y * Z) - 𝓕.vol (X * Z) := (incl_mul X y.over).vol_sub_le x (x.mul y) z

end SteinbergRankThree.Hodge.Family
