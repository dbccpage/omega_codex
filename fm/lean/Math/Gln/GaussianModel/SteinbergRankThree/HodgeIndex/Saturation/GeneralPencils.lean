import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.NoGaps
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.Spanning

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

theorem Spans.mono {k : SubField Ω} {ε δ : ℝ} {B W X : Sys Ω} (h : Spans k ε B W X) (l : ε ≤ δ) : Spans k δ B W X := by
  unfold Spans at *
  gconvert h
  exact mul_nonneg (exc_nonneg ..) (exc_nonneg ..)

variable [Complete Ω] in
theorem Saturation.two_mul_rank_le {k F : SubField Ω} {P X : Sys Ω} {Λ : ℝ} (h : k.Rich) (o : P.Over k F) (x : X.Over k F) (l : 0 ≤ Λ)
    (lt : 2 * P.hull k Λ < (P * X).hull k Λ) : 2 * X.rank ≤ X.size := by
  have a := Sys.unnormalizedHull_mul_mono (k := k) l (le_refl X.source) (bot_le (a := X.kernel)) P
  rw [Sys.sys_source, mul_comm X, mul_comm (sys _ _), (o.mul x).raw_eq_rank_mul_hull, Sys.unnormalizedHull_mul_const h o.source (by simpa using x.source) (by simp) l,
    o.raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys, excess_bot₂, mul_assoc, mul_assoc, mul_le_mul_iff_right₀ o.pos] at a
  exact (lt_of_mul_lt_mul_left (by rw [Sys.size]; linarith [mul_lt_mul_of_pos_left lt x.pos]) (Sys.hull_nonneg (X := P) (k := k) l)).le

variable [Complete Ω] in
theorem Saturation.exists_spans_of_hull {k F : SubField Ω} {P X : Sys Ω} {v δ : ℝ} (h : k.Rich) (sw : k.Swaps F) (o : P.Over k F) (x : X.Over k F)
    (big : 2 * X.rank ≤ X.size) (pos : 0 < v) (d : 0 < δ) (few : (P * X).hull k (72 * v) ≤ 363 / 10 * v) (many : 2492 / 100 * v ≤ P.hull k (36 * v))
    (tail : (P * X).hull k (72 * v) - (P * X).hull k (36 * v) ≤ 36 / 100 * δ * v) :
    ∃ q : Sys Ω × Sys Ω, (q.1.IsSub k P ∧ 1 / 50 ≤ q.1.rank / P.rank ∧ q.2.IsSub k X ∧ q.2.rank = X.rank ∧ q.2.size = 2 * q.2.rank) ∧ Spans k δ q.1 q.2 X := by
  have r₁ := o.pos; have r₂ := x.pos
  obtain ⟨K, sub, eq, -, tangent⟩ := Sys.exists_minimiser (o.mul x).source (Λ := 72 * v) (by positivity)
  replace tangent := tangent (36 * v) (by positivity)
  simp only [(o.mul x).raw_eq_rank_mul_hull, Sys.rank_mul] at eq tangent
  obtain ⟨B, W, sB, sW, rank, size, cor, spans⟩ := exists_spans h sw o x big sub (ε := δ / 100 * (P.rank * X.rank)) (by positivity)
  replace cor : P.size - B.size ≤ 242 / 10 * v * P.rank := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_left few (mul_pos r₁ r₂).le, mul_nonneg pos.le K.rank_nonneg]) r₂
  have cost := o.raw_eq_rank_mul_hull _ ▸ sB.cost_raw_le_size_sub_add_mul_rank (Λ := 36 * v) (by positivity)
  have share : P.rank / 50 ≤ B.rank := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left many r₁.le]) pos
  refine ⟨(B, W), ⟨sB, (le_div_iff₀ r₁).2 (by linarith), sW, rank, size⟩, spans δ ?_⟩
  grw [← share]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left tail (mul_pos r₁ r₂).le]) pos

namespace Family
variable {V : Variety Ω} {𝓕 : Family V} {M N W : ℕ → Sys Ω}

namespace IsPencil
variable (h : 𝓕.IsPencil W N)
include h

theorem hasShare : 𝓕.HasShare W N 1 :=
  ⟨h.sub, tendsto_const_nhds.congr' (by filter_upwards [h.rank, h.right.over] with n e o; rw [e, div_self o.pos.ne'])⟩

theorem incl : 𝓕.Incl W N := h.hasShare.incl
theorem «over» : 𝓕.Over W := h.hasShare.over h.right.over one_pos

theorem terms : ∀ᶠ n in 𝓕.𝒰, Hodge.IsPencil V.const (W n) (N n) := by
  filter_upwards [h.sub, h.rank, h.size] with n a b c
  exact ⟨⊤, Class.top _, fun e => by simpa using congrArg rk e, by rw [← Sys.one_def, mul_one]; exact ⟨a, b, c⟩⟩

variable [Complete Ω]

theorem rational : 𝓕.Rational W := (h.incl.covers h.over h.right.over).rational h.right h.over

theorem covers : ∃ B, 𝓕.Rational B ∧ 𝓕.Covers (B * W) (B * N) := by
  obtain ⟨_, B, _, -, -, -, b, s⟩ := h.spans
  exact ⟨B, b, fun ε e => by filter_upwards [s ε e, b.over, h.over] with n s b w using s.covers b.pos w.pos⟩

theorem vol_mul (m : 𝓕.Rational M) (j : ℕ) : 𝓕.vol (M * W ^ j) = 𝓕.vol (M * N ^ j) := by
  obtain ⟨B, b, c⟩ := h.covers
  have w := h.rational
  have key {M} (m : 𝓕.Rational M) : 𝓕.vol (W * M) = 𝓕.vol (N * M) := by
    refine (((h.incl.covers w.over h.right.over).mul_right m.over).vol_le (h.right.mul m) (w.mul m).over).antisymm
      (vol_le_of_cancel h.right w b m fun M m => ?_)
    simpa only [mul_rotate B] using (c.mul_right m.over).vol_le ((b.mul w).mul m) ((b.mul h.right).mul m).over
  induction j generalizing M with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_left_comm, key (m.mul (w.pow j)), ← mul_assoc, ih (h.right.mul m), pow_succ', mul_assoc, mul_left_comm]

end IsPencil

variable [Complete Ω]

theorem exists_thin_base {α : Type} [Countable α] {X : α → ℕ → Sys Ω} (x : ∀ a, 𝓕.Over (X a)) :
    ∃ p, (𝓕.IsBase p ∧ ∀ a, 𝓕.Late p (X a)) ∧ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, V.Width (p n).1 (ε * 𝓕.unit n) := by
  obtain ⟨k, h, z, t⟩ := ((slow_pads x).and (𝓕.slow_width_pos.and slow_tendsto)).exists
  obtain ⟨C, c⟩ := V.pad_width
  have := 𝓕.neBot_pads z
  refine (h.and (pads_of_eventually (.of_forall fun n => c _ (z n)))).exists.imp fun p => .imp_right fun w ε e => ?_
  filter_upwards [w, ((tendsto_const_div_atTop_nhds_zero_nat C).comp t).eventually_le_const e] with n w l
  exact V.width_mono w.1 (le_of_eq_of_le (by simp; ring) (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le))

theorem exists_isPencil (h : ∀ j, 𝓕.Pure (N ^ j)) (v : 0 < 𝓕.vol N) : ∃ W, 𝓕.IsPencil W N := by
  have r : 𝓕.Rational N := by simpa using (h 1).rational
  obtain ⟨p, ⟨b, late⟩, thin⟩ := exists_thin_base fun j => (h j).rational.over
  have t (j : ℕ) (c : ℝ) (l : (j : ℝ) ^ 2 ≤ c) := Saturation.tendsto_hull_div_vol (late j) b (h j) (Λ := c * 𝓕.vol N)
    (mul_nonneg ((sq_nonneg _).trans l) v.le) ((vol_pow r j).trans_le (mul_le_mul_of_nonneg_right l v.le))
  simp only [vol_pow r] at t
  generalize 𝓕.vol N = u at v t
  have key : ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, ∃ q : Sys Ω × Sys Ω, (q.1.IsSub V.const ((p n).1 * N n ^ 5) ∧ 1 / 50 ≤ q.1.rank / ((p n).1 * N n ^ 5).rank ∧
      q.2.IsSub V.const (N n) ∧ q.2.rank = (N n).rank ∧ q.2.size = 2 * q.2.rank) ∧ Spans V.const δ q.1 q.2 (N n) := fun δ d => by
    have t₆ := t 6 72 (by norm_num)
    filter_upwards [((t 0 1 (by simp)).const_mul 2).eventually_lt (t 1 1 (by simp)) (by simpa), b.pos, b.over, r.over,
      t₆.eventually_le_const (u := 363 / 10 * u) (by push_cast; linarith),
      (t 5 36 (by norm_num)).eventually_const_le (u := 2492 / 100 * u) (by push_cast; linarith),
      (t₆.sub (t 6 36 (by norm_num))).eventually_le_const (u := 36 / 100 * δ * u) (by rw [sub_self]; positivity)] with n big pos o x few many tail
    replace pos := mul_pos pos (𝓕.sq_unit_pos n)
    generalize (p n).2 * 𝓕.unit n ^ 2 = κ at pos big few many tail
    simp only [pow_zero, pow_one, Pi.one_apply, mul_one, one_mul, ← mul_div_assoc, div_lt_div_iff_of_pos_right pos] at big
    simp only [Pi.mul_apply, Pi.pow_apply, pow_succ _ 5, ← mul_assoc (p n).1, ← sub_div, div_le_iff₀ pos, le_div_iff₀ pos, mul_left_comm κ] at few many tail
    exact Saturation.exists_spans_of_hull V.polarised_const_rich V.swaps (o.mul (x.pow 5)) x (Saturation.two_mul_rank_le V.polarised_const_rich o x (mul_pos pos v).le big) (mul_pos pos v) d
      (by linarith only [few]) (by linarith only [many]) (by linarith only [tail])
  obtain ⟨q, k⟩ := exists_diagonal_pos key fun _ l k => ⟨k.1, k.2.mono l⟩
  have k₁ := k 1 one_pos
  simp only [eventually_and] at k₁
  obtain ⟨⟨sB, share, sW, rank, size⟩, -⟩ := k₁
  obtain ⟨σ, s⟩ := exists_hasShare sB
  have pos : 0 < σ := (ge_of_tendsto s.share share).trans_lt' (by simp)
  exact ⟨_, r, sW, rank, size, _, _, σ, thin, pos, s, s.rational (b.rational.mul (r.pow 5)) pos, fun ε e => (k ε e).mono fun _ k => k.2⟩

end Family
end SteinbergRankThree.Hodge
