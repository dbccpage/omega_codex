import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonLaw
import Gln.GaussianModel.MaassForms.Variety.Cut.Degree
import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.Variety.Degree.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y V C C' Q : ∀ n, Sys (Ω n)} {j : I → ℕ} {a b : ι → ℝ} {τ σ σ' : ℝ}

theorem Even.thin (v : 𝓕.Even V a) (n : a ≠ 0) : Tendsto (fun n => (V n).rank) 𝓕.𝒰 (𝓝 0) := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have p : 0 < a i := (v.deg_eq ▸ deg_nonneg V i).lt_of_ne' n
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (V n).rank_nonneg, fun c c0 => ?_⟩
  obtain ⟨δ, d, lt⟩ := Degree.exists_small (fun δ => δ * (2 + a i)) (b := a i * c) (by simpa using mul_pos p c0)
  filter_upwards [v.even i δ d, v.over] with n even o
  generalize (𝓕.term n).height i = h at even
  obtain ⟨B, b, l, near, g, m⟩ := even
  have u := 𝓕.unit_pos n
  have s := h.neutral o.source
  have r : exc (h.emb (V n).source) (h.emb (V n).kernel) = (V n).rank := h.emb.exc_apply_apply (h.le o.source) o.kernel
  have e := h0_sub_h1 B (h.emb (V n).source) (-(a i * 𝓕.unit n))
  have f := slopesGe_zero.1 g ⊥ Bdl.bot le_rfl bot_le
  have q := (abs_le.1 ((abs_rk_sub_le ..).trans near)).2
  rw [r] at q m
  rw [excess_eq_rank_sub_rank_inf₂] at r
  rw [rk_bot, ht_bot] at f
  refine lt_of_mul_lt_mul_left ?_ (mul_pos p u).le
  linear_combination e + f + m + s.2.symm + 2 * h0_nonneg ⟨b, s.1, l⟩ (-(a i * 𝓕.unit n)) + a i * 𝓕.unit n * (q - r) + 𝓕.unit n * lt +
    δ * 𝓕.unit n * (rk_le_one B + (1 + a i) * (V n).rank_le_size.trans (V n).size_le_one)

theorem exists_thin (𝓕 : Varieties Ω ι) : ∃ Z, 𝓕.Even Z 0 ∧ ∀ V : ∀ n, Sys (Ω n), Tendsto (fun n => ((V * Z) n).rank) 𝓕.𝒰 (𝓝 0) := by
  obtain ⟨ε, p, t, -⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  choose Q q _ e using fun n => (𝓕.term n).rich.ample.exists_rk Set.countable_empty (le_min (p n).le zero_le_one) (min_le_right ..)
  have o : 𝓕.Over fun n => sys (Q n) ⊥ := .of_forall fun n => Sys.over_sys.2 ⟨q n, Class.bot _, by simp [e, p]⟩
  have r := o.rational (a := 0) fun i Λ => o.tilt_le Λ.cast_nonneg <| .of_forall fun n => by
    simp [Height.tilt_const _ (q n) (Class.bot _) (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)]
  refine ⟨_, r.1.even_zero fun i => (r.2 i).antisymm (deg_nonneg ..), fun V => squeeze_zero (fun _ => Sys.rank_nonneg _) (fun n => ?_) t⟩
  rw [Pi.mul_apply, Sys.rank_mul]
  exact (mul_le_of_le_one_left (Sys.rank_nonneg _) ((V n).rank_le_size.trans (V n).size_le_one)).trans (by simp [e])

theorem exists_timed (v : 𝓕.Over V) (h : Tendsto (fun n => (V n).rank) 𝓕.𝒰 (𝓝 0)) (l : 0 ≤ τ) : ∃ j, 𝓕.Timed V j τ := by
  refine ⟨fun n => ⌊τ / (V n).rank⌋₊, v, h, .squeeze' (by simpa using h.const_sub τ) tendsto_const_nhds ?_ ?_⟩ <;> filter_upwards [v] with n v
  · linarith [(div_lt_iff₀ v.pos).1 (Nat.lt_floor_add_one (τ / (V n).rank))]
  · exact (le_div_iff₀ v.pos).1 (Nat.floor_le (div_nonneg l v.pos.le))

theorem Timed.nonneg (t : 𝓕.Timed V j τ) : 0 ≤ τ := ge_of_tendsto' t.time fun _ => mul_nonneg (Nat.cast_nonneg _) (Sys.rank_nonneg _)

theorem Timed.mul (t : 𝓕.Timed V j τ) (m : ℕ) : 𝓕.Timed V (fun n => m * j n) (m * τ) :=
  ⟨t.over, t.thin, by simpa [mul_assoc] using t.time.const_mul (m : ℝ)⟩

theorem Timed.tendsto_pow (t : 𝓕.Timed V j τ) : Tendsto (fun n => (1 - (V n).rank) ^ j n) 𝓕.𝒰 (𝓝 (exp (-τ))) :=
  Cut.tendsto_pow_neg t.thin t.time

theorem Over.exists_isCut {η : I → ℝ} {P : ∀ n, Sys (Ω n) → Prop} (x : 𝓕.Over X)
    (h : ∀ᶠ n in 𝓕.𝒰, ∃ C, Sys.IsCut (𝓕.const n) (V n) (j n) (η n) C (X n) ∧ P n C) (e : Tendsto η 𝓕.𝒰 (𝓝 0)) :
    ∃ σ C, 𝓕.IsCut V j σ C X ∧ ∀ᶠ n in 𝓕.𝒰, P n (C n) := by
  obtain ⟨C, h⟩ := skolem.1 h
  refine ⟨_, C, ⟨x, fun δ d => ?_, 𝓕.tendsto_lim (a := 0) (b := 1) ?_⟩, h.mono fun _ h => h.2⟩
  · filter_upwards [h, e.eventually_le_const d] with n h using h.1.mono
  · filter_upwards [h, x] with n h x using ⟨div_nonneg (C n).rank_nonneg x.pos.le, (div_le_one x.pos).2 h.1.isSub.rank_le⟩

theorem IsCut.isSub (h : 𝓕.IsCut V j σ C X) : ∀ᶠ n in 𝓕.𝒰, (C n).IsSub (𝓕.const n) (X n) := (h.cut 1 one_pos).mono fun _ h => h.isSub

theorem IsCut.nonneg (h : 𝓕.IsCut V j σ C X) : 0 ≤ σ := ge_of_tendsto' h.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)

theorem IsCut.half (h : 𝓕.IsCut V j σ C X) (s : 0 < σ) : ∀ᶠ n in 𝓕.𝒰, (C n).IsSub (𝓕.const n) (X n) ∧ σ / 2 * (X n).rank ≤ (C n).rank := by
  filter_upwards [h.isSub, h.over, h.share.eventually_const_le (half_lt_self s)] with n a x l using ⟨a, (le_div_iff₀ x.pos).1 l⟩

theorem IsCut.over_left (h : 𝓕.IsCut V j σ C X) (s : 0 < σ) : 𝓕.Over C := h.over.of_share (half_pos s) (h.half s)
theorem IsCut.rational (h : 𝓕.IsCut V j σ C X) (s : 0 < σ) (x : 𝓕.Rational X) : 𝓕.Rational C := (x.of_share (half_pos s) (h.half s)).1

theorem IsCut.share_le (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) : σ ≤ exp (-τ) := by
  obtain ⟨η, -, e, c⟩ := exists_slow_pos h.cut
  refine (le_of_tendsto_of_tendsto h.share (t.tendsto_pow.add e) ?_).trans (by simp)
  filter_upwards [c, h.over] with n c x using (div_le_iff₀ x.pos).2 c.share_le

theorem IsCut.sub (h : 𝓕.IsCut V j σ C X) (s : ∀ᶠ n in 𝓕.𝒰, (C' n).IsSub (𝓕.const n) (C n) ∧ σ' * (C n).rank ≤ (C' n).rank) :
    ∃ s, σ' * σ ≤ s ∧ 𝓕.IsCut V j s C' X := by
  have t := 𝓕.tendsto_lim (f := fun n => (C' n).rank / (X n).rank) (a := 0) (b := 1) <| by
    filter_upwards [s, h.isSub, h.over] with n s h x using ⟨div_nonneg (C' n).rank_nonneg x.pos.le, (div_le_one x.pos).2 (s.1.trans h).rank_le⟩
  refine ⟨_, le_of_tendsto_of_tendsto (h.share.const_mul σ') t ?_, h.over, fun η e => ?_, t⟩
  · filter_upwards [s] with n s using (mul_div_assoc ..).ge.trans (div_le_div_of_nonneg_right s.2 (X n).rank_nonneg)
  · filter_upwards [s, h.cut η e] with n s ⟨J, K, N, A, b, c, e, f⟩
    obtain ⟨D, d, l, e⟩ := Sys.isSub_sys_iff.1 (e ▸ s.1)
    exact ⟨J, D, N, A, b, c.sub d l, e, f⟩

theorem IsCut.sup (h : 𝓕.IsCut V j σ C X) (h' : 𝓕.IsCut V j σ' C' X) : ∃ s D, 𝓕.IsCut V j s D X ∧ σ ≤ s ∧ σ' ≤ s ∧
    ∀ᶠ n in 𝓕.𝒰, (C n).IsSub (𝓕.const n) (D n) ∧ (C' n).IsSub (𝓕.const n) (D n) := by
  obtain ⟨η, -, e, c⟩ := exists_slow_pos fun η e => (h.cut η e).and (h'.cut η e)
  obtain ⟨s, D, d, p⟩ := h.over.exists_isCut (c.mono fun _ c => c.1.sup c.2) (by simpa using e.add e)
  exact ⟨s, D, d, le_of_tendsto_of_tendsto h.share d.share (p.mono fun n p => div_le_div_of_nonneg_right p.1.rank_le (X n).rank_nonneg),
    le_of_tendsto_of_tendsto h'.share d.share (p.mono fun n p => div_le_div_of_nonneg_right p.2.rank_le (X n).rank_nonneg), p⟩

theorem IsCut.mul_right (h : 𝓕.IsCut V j σ C X) (y : 𝓕.Over Y) : 𝓕.IsCut V j σ (C * Y) (X * Y) := by
  refine ⟨h.over.mul y, fun η e => ?_, h.share.congr' ?_⟩
  · filter_upwards [h.cut η e, h.over, y] with n h x y using h.mul_right x.source y.source
  · filter_upwards [y] with n y using by simp [mul_div_mul_right _ _ y.pos.ne']

theorem IsCut.incl (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (i : 𝓕.Incl X Y) (y : 𝓕.Over Y) :
    ∃ D, 𝓕.IsCut V j σ D Y ∧ (0 < σ → 𝓕.Incl C D) := by
  obtain ⟨η, p, e, c⟩ := exists_slow_pos fun η e => (h.cut η e).and ((i η e).and (h.over.and y))
  obtain ⟨s, D, d, q⟩ := y.exists_isCut (c.mono fun n ⟨c, i, x, y⟩ => c.incl x y.pos i (p n).le)
    (by simpa using (e.mul (e.const_add 1)).add (t.time.mul e))
  have f : s = σ := by simpa [sub_eq_zero] using le_of_tendsto_of_tendsto (d.share.sub h.share).abs (e.const_mul 3) (q.mono fun _ q => q.1)
  rw [f] at d
  refine ⟨D, d, fun s δ o => ?_⟩
  filter_upwards [q, d.half s, e.eventually_le_const (mul_pos o (half_pos s))] with n q d e
  have := (Y n).rank_nonneg
  exact q.2 δ (by grw [e, mul_assoc, d.2])

theorem IsCut.hasCut (h : 𝓕.IsCut V j σ C X) : 𝓕.HasCut V j σ X := ⟨σ, C, le_rfl, h⟩
theorem HasCut.over (h : 𝓕.HasCut V j σ X) : 𝓕.Over X := let ⟨_, _, _, h⟩ := h; h.over
theorem HasCut.mono (h : 𝓕.HasCut V j σ X) (l : σ' ≤ σ) : 𝓕.HasCut V j σ' X := let ⟨s, C, m, h⟩ := h; ⟨s, C, l.trans m, h⟩
theorem HasCut.share_le (h : 𝓕.HasCut V j σ X) (t : 𝓕.Timed V j τ) : σ ≤ exp (-τ) := let ⟨_, _, l, h⟩ := h; l.trans (h.share_le t)
theorem HasCut.mul_right (h : 𝓕.HasCut V j σ X) (y : 𝓕.Over Y) : 𝓕.HasCut V j σ (X * Y) := let ⟨s, _, l, h⟩ := h; ⟨s, _, l, h.mul_right y⟩

theorem HasCut.exact (h : 𝓕.HasCut V j (exp (-τ)) X) (t : 𝓕.Timed V j τ) : ∃ C, 𝓕.IsCut V j (exp (-τ)) C X :=
  let ⟨_, C, l, h⟩ := h; ⟨C, (h.share_le t).antisymm l ▸ h⟩

theorem HasCut.incl (h : 𝓕.HasCut V j σ X) (t : 𝓕.Timed V j τ) (i : 𝓕.Incl X Y) (y : 𝓕.Over Y) : 𝓕.HasCut V j σ Y :=
  let ⟨s, _, l, h⟩ := h; let ⟨D, d, _⟩ := h.incl t i y; ⟨s, D, l, d⟩

theorem HasCut.quot {θ : ℝ} (h : 𝓕.HasCut V j ((1 - θ) * exp (-τ)) X) (t : 𝓕.Timed V j τ) (q : 𝓕.Over Q) (s : 0 < σ)
    (l : ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (X n) ∧ σ * (X n).rank ≤ (Q n).rank) : 𝓕.HasCut V j ((1 - θ / σ) * exp (-τ)) Q := by
  obtain ⟨r, C, le, h⟩ := h
  obtain ⟨η, p, e, c⟩ := exists_slow_pos fun η e => (h.cut η e).and (h.over.and l)
  obtain ⟨r', D, d, g⟩ := q.exists_isCut (η := (η · / σ))
    (c.mono fun n ⟨c, x, q, l⟩ => c.quot x.source q (by have := p n; grw [← l]; field_simp; rfl)) (by simpa using e.div_const σ)
  refine ⟨r', D, le_trans ?_ (le_of_tendsto_of_tendsto (t.tendsto_pow.sub (((t.tendsto_pow.add e).sub h.share).div_const σ)) d.share ?_), d⟩
  · linear_combination le / σ
  · filter_upwards [c, g, q] with n ⟨c, x, _, l⟩ g q
    have a := mul_le_mul_of_nonneg_left ((le_div_iff₀' s).2 l) (sub_nonneg.2 ((div_le_iff₀ x.pos).2 c.share_le))
    rw [le_div_iff₀ q.pos]
    linear_combination g + a + div_mul_cancel₀ (C n).rank x.pos.ne'

theorem Timed.hasCut_zero (t : 𝓕.Timed V j τ) (x : 𝓕.Over X) : 𝓕.HasCut V j 0 X := by
  refine (x.exists_isCut (η := 0) (P := fun _ _ => True) ?_ tendsto_const_nhds).elim fun _ ⟨_, h, _⟩ => h.hasCut.mono h.nonneg
  filter_upwards [t.over] with n v
  obtain ⟨N, A, e⟩ := (X n).exists_rep
  obtain ⟨J, b, i⟩ := exists_knife (Fin (j n)) (𝓕.term n).rich v.source ![N, A]
  exact ⟨_, ⟨J, ⊥, N, A, b, ⟨Class.bot _, bot_le, i 0, i 1, ⊥, by simp [Class.bot, exc]⟩, rfl, e⟩, trivial⟩

theorem Timed.hasCut_of_lt (t : 𝓕.Timed V j τ) (x : 𝓕.Over X) (h : ∀ s, 0 < s → s < σ → 𝓕.HasCut V j s X) : 𝓕.HasCut V j σ X := by
  have (η) (e : 0 < η) : ∀ᶠ n in 𝓕.𝒰, ∃ C, Sys.IsCut (𝓕.const n) (V n) (j n) η C (X n) ∧ σ - η ≤ C.rank / (X n).rank := by
    obtain ⟨s, C, l, h⟩ := (le_or_gt (σ - η / 2) 0).elim (t.hasCut_zero x).mono (h _ · (by linarith))
    filter_upwards [h.cut η e, h.share.eventually_const_le (show σ - η < s by linarith)] with n a b using ⟨_, a, b⟩
  obtain ⟨η, -, e, c⟩ := exists_slow_pos this
  obtain ⟨s, C, h, l⟩ := x.exists_isCut c e
  exact ⟨s, C, by simpa using le_of_tendsto_of_tendsto (e.const_sub σ) h.share l, h⟩

theorem IsCut.deg_le (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (s : 0 < σ) (x : 𝓕.Even X b) (v : 𝓕.Even V a) (i) :
    𝓕.deg C i ≤ b i - τ * a i := by
  refine deg_le_of_tilt fun Λ => le_of_mul_le_mul_left ?_ s
  let w (δ τ : ℝ) := τ * ((1 - δ) * (a i * (1 - δ) - δ ^ 2))
  let f (δ τ σ : ℝ) := (b i - w δ τ) * σ + δ * (|b i - w δ τ| + Λ + |w δ τ + a i| * (2 + τ) + δ + (1 + δ) * (1 + τ * δ))
  have c : Continuous (f · τ σ) := by fun_prop
  refine (ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (c.tendsto 0)) ?_).trans (by simp [f, w, mul_comm])
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ ⟨d, d1⟩
  have c : Continuous fun p : ℝ × ℝ => f δ p.1 p.2 := by fun_prop
  refine le_of_tendsto_of_tendsto (h.share.mul ((h.over_left s).tendsto_tilt i Λ.cast_nonneg)) ((c.tendsto (τ, σ)).comp (t.time.prodMk_nhds h.share)) ?_
  filter_upwards [h.cut δ d, x.over, v.over, x.even i _ (pow_pos d 2), v.even i _ (pow_pos d 2)] with n h ox ov ex ev
  have l : δ ^ 2 ≤ δ := by nlinarith
  have := Cut.tilt_le (w := w δ (j n * (V n).rank)) (𝓕.term n).rich h ox ov (ex.mono le_rfl l) (ev.mono le_rfl l) (𝓕.unit_pos n) d d1.le
    (v.deg_eq ▸ deg_nonneg V i) Λ.cast_nonneg rfl
  simp only [Function.comp, f]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos ox.pos (𝓕.unit_pos n))]
  exact this.trans_eq (by field_simp [ox.pos.ne'])

end
end Maass.Varieties
