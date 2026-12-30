import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.SimpleCuts
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.SerreHodge

noncomputable section

namespace SteinbergRankThree.Hodge.Riemann
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {W G X Y K M S S' L L' : ℕ → Sys Ω} {σ σ' θ u c : ℝ}

structure Cuts (W X S L : ℕ → Sys Ω) (σ : ℝ) : Prop where
  cut : ∃ δ : ℕ → ℝ, Tendsto δ 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, Cut V.const (δ n) (W n) (X n) (S n) (L n)
  share : 𝓕.HasShare S (X * fun n => plain (W n)) (σ / 2)

structure Knife (W G : ℕ → Sys Ω) : Prop where
  left : 𝓕.Rational W
  right : 𝓕.Rational G
  size : ∀ᶠ n in 𝓕.𝒰, (W n).size = 2 * (W n).rank
  serre : ∃ S L, Cuts 𝓕 W G S L 1

variable {𝓕}

theorem exists_cuts (h : 𝓕.IsCut 1 W X S σ) (s : ∀ᶠ n in 𝓕.𝒰, (W n).size = 2 * (W n).rank) : ∃ L, Cuts 𝓕 W X S L σ := by
  obtain ⟨k, t, c⟩ := (slow_tendsto.and (slow_of_eventually ((eventually_gt_atTop 0).mono fun (j : ℕ) p => h.cut (j : ℝ)⁻¹ (by positivity)))).exists
  obtain ⟨L, l⟩ := (c.mono fun n h => h.exists_cut).choice
  refine ⟨L, ⟨_, tendsto_inv_atTop_nhds_zero_nat.comp t, l⟩, l.mono fun n h => h.splits.isSub, (h.share.div_const 2).congr' (s.mono fun n s => ?_)⟩
  simp only [Pi.mul_apply, Sys.rank_mul, rank_plain, s]; ring

namespace Cuts
variable (h : Cuts 𝓕 W X S L σ)
include h

theorem splits : ∀ᶠ n in 𝓕.𝒰, Splits V.const (X n * plain (W n)) (S n) (L n) := h.cut.choose_spec.2.mono fun _ h => h.splits

theorem tendsto_quot (x : 𝓕.Over X) (w : 𝓕.Over W) : Tendsto (fun n => (L n).rank / (X n * plain (W n)).rank) 𝓕.𝒰 (𝓝 (1 - σ / 2)) := by
  refine (h.share.share.const_sub 1).congr' ?_
  filter_upwards [h.splits, x, w] with n h x w
  rw [h.rank, sub_div, div_self (x.mul (over_plain w _)).pos.ne']; rfl

theorem mul (x : 𝓕.Over X) (w : 𝓕.Over W) (y : 𝓕.Over Y) : ∃ L', Cuts 𝓕 W (X * Y) (S * Y) L' σ ∧ 𝓕.Covers (L * Y) L' := by
  obtain ⟨δ, d, c⟩ := h.cut
  obtain ⟨L', l⟩ := (((c.and x).and (w.and y)).mono fun n h => h.1.1.mul h.1.2.source h.2.1.source h.2.2.source).choice
  exact ⟨L', ⟨⟨δ, d, l.mono fun _ h => h.1⟩, mul_right_comm X _ Y ▸ h.share.mul_right y⟩, covers_of_zero (l.mono fun _ h => h.2)⟩

theorem sub (s : 𝓕.HasShare K S θ) : ∃ L', Cuts 𝓕 W X K L' (θ * σ) := by
  obtain ⟨δ, d, c⟩ := h.cut
  obtain ⟨L', l⟩ := ((c.and s.sub).mono fun n h => h.1.sub h.2).choice
  exact ⟨L', ⟨δ, d, l⟩, mul_div_assoc θ σ 2 ▸ s.trans h.share⟩

theorem sup (h' : Cuts 𝓕 W X S' L' σ') : ∃ (R E Q : ℕ → Sys Ω) (θ : ℝ), Cuts 𝓕 W X R E θ ∧ σ' ≤ θ ∧
    ∀ᶠ n in 𝓕.𝒰, (S n).IsSub V.const (R n) ∧ (S' n).IsSub V.const (R n) ∧ Splits V.const (L n) (Q n) (E n) ∧ IsQuot (Q n) (S' n) := by
  obtain ⟨δ, d, c⟩ := h.cut
  obtain ⟨δ', d', c'⟩ := h'.cut
  obtain ⟨R, r⟩ := ((c.and c').mono fun n h => h.1.sup h.2).choice
  obtain ⟨E, r⟩ := r.choice
  obtain ⟨Q, r⟩ := r.choice
  obtain ⟨θ, s⟩ := exists_hasShare (𝓕 := 𝓕) (r.mono fun n h => h.1.splits.isSub)
  refine ⟨R, E, Q, 2 * θ, ⟨⟨_, by simpa using d.add d', r.mono fun _ h => h.1⟩, by rwa [mul_div_cancel_left₀ _ two_ne_zero]⟩, ?_, r.mono fun _ h => h.2⟩
  linarith [le_of_tendsto_of_tendsto h'.share.share s.share (r.mono fun n h => div_le_div_of_nonneg_right h.2.2.1.rank_le (Sys.rank_nonneg _))]

variable (k : Knife 𝓕 W G)
include k

theorem le_one (x : 𝓕.Over X) : σ ≤ 1 := by
  obtain ⟨δ, d, c⟩ := h.cut
  suffices (1 - 0) / 2 ≤ 1 - σ / 2 by linarith
  refine le_of_tendsto_of_tendsto ((d.const_sub 1).div_const 2) (h.tendsto_quot x k.left.over) ?_
  filter_upwards [c, x, k.left.over, k.size] with n c x w s
  rw [le_div_iff₀ (x.mul (over_plain w _)).pos, Sys.rank_mul, rank_plain, s]
  linarith [c.le_rank]

theorem covers (x : 𝓕.Over X) (one : 1 ≤ σ) : 𝓕.Covers L (X * W) := fun ε e => by
  obtain ⟨δ, d, c⟩ := h.cut
  filter_upwards [c, x, k.left.over, k.size, d.eventually_le_const (half_pos e),
    (h.tendsto_quot x k.left.over).eventually_le_const (show _ < 1 / 2 + ε / 4 by linarith)] with n c x w s d r M m Λ p
  have o := x.mul (over_plain w _)
  have l : V.const (L n).source := by
    obtain ⟨N, A, C, -, -, a, -, b⟩ := c.splits
    simpa [← a, ← b] using o.source
  rw [div_le_iff₀ o.pos, Sys.rank_mul, rank_plain, s] at r
  have a := c.rawHull_le_of_simple_cut x.source w.source m.source p
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul l m.source) p, ((x.mul w).top.mul m).raw_eq_rank_mul_hull] at a
  simp only [Sys.rank_mul] at a
  have z := mul_pos (mul_pos x.pos w.pos) m.pos
  have b : (X n * W n * M).hull V.const Λ ≤ (1 + ε / 2) * (L n * M).hull V.const Λ + δ n * Λ := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_right r (mul_nonneg m.pos.le (Sys.hull_nonneg (X := L n * M) (k := V.const) p))]) z
  exact b.trans (by nlinarith [Sys.hull_le (Sys.source_mem_mul l m.source) p])

end Cuts

variable [Complete Ω]

theorem splits_inter (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, Splits V.const (X n) (K n) (L n)) (s : Tendsto (fun n => (K n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)) :
    (0 < σ → 𝓕.Rational K) ∧ (σ < 1 → 𝓕.Rational L) ∧ ∀ M, 𝓕.Rational M → σ * 𝓕.inter M K + (1 - σ) * 𝓕.inter M L ≤ 𝓕.inter M X := by
  have share : 𝓕.HasShare K X σ := ⟨h.mono fun _ h => h.isSub, s⟩
  obtain ⟨N, h⟩ := h.choice
  obtain ⟨A, h⟩ := h.choice
  obtain ⟨C, h⟩ := h.choice
  have o := positivePartCovers_pieces (σ := σ) (x.over.congr (h.mono fun _ h => h.2.2.1.symm)) (h.mono fun _ h => ⟨h.1, h.2.1⟩)
    (s.congr' (h.mono fun _ h => by simp [← h.2.2.1, ← h.2.2.2.1]))
  replace o : 𝓕.PositivePartCovers {a | ![1, -σ, σ - 1] a ≠ 0} ![1, -σ, σ - 1] ![X, K, L] := by
    refine ⟨by rw [Finset.sum_filter_ne_zero, o.1], fun ε e => ?_⟩
    filter_upwards [o.2 ε e, h] with n o h M m Λ p
    rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul]
    simpa [Fin.sum_univ_three, h.2.2] using o M m Λ p
  have s0 := share.nonneg
  have s1 := share.le_one
  have quot (p : σ < 1) : 𝓕.Over L := by
    filter_upwards [h, x.over, s.eventually_lt_const p] with n ⟨c, l, a, b, d⟩ x p
    rw [div_lt_one x.pos] at p
    simp only [← a, ← b, ← d, Sys.over_sys, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le l] at x p ⊢
    exact ⟨x.1, Class.sup _ x.2.1 (V.le c), by linarith⟩
  have r := o.rational (by
    simpa [Fin.forall_fin_succ, sub_eq_zero] using ⟨x.over, fun z => share.over x.over (s0.lt_of_ne' z), fun z => quot (s1.lt_of_ne z)⟩)
    (by simp [Fin.forall_fin_succ, x, s0.not_gt, s1.not_gt])
  simp [Fin.forall_fin_succ, sub_eq_zero, x] at r
  refine ⟨fun p => r.1 p.ne' p, fun p => r.2 p.ne p, fun M m => ?_⟩
  have := o.inter_nonneg (by simpa [Fin.forall_fin_succ, sub_eq_zero] using ⟨x, fun z => r.1 z (s0.lt_of_ne' z), fun z => r.2 z (s1.lt_of_ne z)⟩) m
  rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul] at this
  simp [Fin.sum_univ_three] at this
  linarith

theorem null_plain (w : 𝓕.Over W) : 𝓕.Null fun n => plain (W n) :=
  Covers.null (X := 1) (covers_of_zero (w.mono fun n w M m Λ p => by simp [mul_comm _ M, Sys.hull_mul_const V.polarised_const_rich m.source (over_plain w _) p])) .one
    (w.mono fun _ w => over_plain w _)

namespace Cuts
variable (h : Cuts 𝓕 W X S L σ) (k : Knife 𝓕 W G) (x : 𝓕.Rational X)
include h k x

theorem rational (p : 0 < σ) : 𝓕.Rational S := (splits_inter (x.mul (null_plain k.left.over).rational) h.splits h.share.share).1 (half_pos p)

theorem rational_quot : 𝓕.Rational L :=
  (splits_inter (x.mul (null_plain k.left.over).rational) h.splits h.share.share).2.1 (by linarith [h.le_one k x.over])

theorem inter_add_le (m : 𝓕.Rational M) : σ * 𝓕.inter M S + (2 - σ) * 𝓕.inter M L ≤ 2 * 𝓕.inter M X := by
  have w := null_plain k.left.over
  have := (splits_inter (x.mul w.rational) h.splits h.share.share).2.2 M m
  rw [inter_mul m x w.rational, w.inter_eq m] at this
  linarith

theorem le_inter_quot (m : 𝓕.Rational M) (p : 0 ≤ u) (full : u ≤ 𝓕.hull X u) (le : c ^ 2 ≤ 𝓕.vol M * u) :
    𝓕.inter M X + 𝓕.inter M W + (1 - σ) * (c - 𝓕.inter M G) ≤ (2 - σ) * 𝓕.inter M L := by
  have ⟨w, g, _, T, _, t⟩ := k
  have one := h.le_one k x.over
  have y := x.mul g
  have l := h.rational_quot k x
  obtain ⟨L', a, cov⟩ := h.mul x.over w.over g.over
  obtain ⟨_, b, -⟩ := t.mul g.over w.over x.over
  rw [mul_comm G, mul_comm T] at b
  obtain ⟨R, E, Q, θ, r, big, e⟩ := a.sup b
  obtain rfl := big.antisymm (r.le_one k y.over)
  have pos := (y.over.mul (null_plain w.over).over).mono fun _ h => h.pos.ne'
  have q : Tendsto (fun n => (Q n).rank / ((X * G) n * plain (W n)).rank) 𝓕.𝒰 (𝓝 (1 - σ / 2 - (1 - 1 / 2))) :=
    ((a.tendsto_quot y.over w.over).sub (r.tendsto_quot y.over w.over)).congr' (e.mono fun n e => by simp only [e.2.2.1.rank]; ring)
  have two : 0 < 2 - σ := by linarith
  obtain ⟨rat, -, chain⟩ := splits_inter (σ := (1 - σ) / (2 - σ)) (a.rational_quot k y) (e.mono fun _ e => e.2.2.1) (by
    convert (q.div (a.tendsto_quot y.over w.over) (by linarith)).congr' (pos.mono fun n z => div_div_div_cancel_right₀ z _ _) using 2
    field_simp; ring)
  have new : (1 - σ) * c ≤ (1 - σ) * 𝓕.inter M Q := by
    obtain rfl | lt := one.eq_or_lt
    · simp
    replace rat := rat (div_pos (by linarith) two)
    obtain ⟨N, e⟩ := (e.mono fun _ e => e.2.2.2).choice
    obtain ⟨A, e⟩ := e.choice
    obtain ⟨A', e⟩ := e.choice
    have o := (t.rational k g one_pos).over
    have d := hull_quotient ((x.over.mul o).congr (e.mono fun _ e => e.2.1.symm)) (e.mono fun _ e => e.1) ((q.div b.share.share (by simp)).congr'
      ((e.and pos).mono fun n e => by simp only [← Sys.rank_sys, e.1.2]; exact div_div_div_cancel_right₀ e.2 _ _)) p
    rw [hull_congr (e.mono fun _ e => e.2.1), hull_congr (e.mono fun _ e => e.2.2)] at d
    have v : u ≤ 𝓕.vol Q := le_vol rat (by norm_num at d; nlinarith [hull_le_mul x.over o p])
    exact mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' (le.trans ((mul_le_mul_of_nonneg_left v (vol_nonneg m)).trans (vol_mul_vol_le m rat)))
      (inter_nonneg m rat)).2 (by linarith)
  have top := mul_le_mul_of_nonneg_left ((chain M m).trans (cov.inter_le m (l.mul g) (a.rational_quot k y).over)) two.le
  have low := (r.covers k y.over le_rfl).inter_le m (r.rational_quot k y) (y.mul w).over
  rw [inter_mul m y w, inter_mul m x g] at low
  rw [inter_mul m l g, mul_add, ← mul_assoc, ← mul_assoc, mul_one_sub, mul_div_cancel₀ _ two.ne'] at top
  linarith

end Cuts
end SteinbergRankThree.Hodge.Riemann
