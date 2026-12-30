import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.FrameHullBounds
import Gln.GaussianModel.RankTwo.Lift.Basic.ProportionsAndDeficits

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

structure Close (B e x y : ℝ) : Prop where
  left : |x| ≤ B
  right : |y| ≤ B
  near : |x - y| ≤ e

namespace Close
variable {B C e f x y u v H s a a' b b' k k' : ℝ}

theorem of_mem (p : x ∈ Icc 0 B) (q : y ∈ Icc 0 B) (h : |x - y| ≤ e) : Close B e x y :=
  ⟨(abs_of_nonneg p.1).trans_le p.2, (abs_of_nonneg q.1).trans_le q.2, h⟩

theorem const (p : x ∈ Icc 0 B) : Close B 0 x x := of_mem p p (by simp)

theorem nonneg (h : Close B e x y) : 0 ≤ e := (abs_nonneg _).trans h.near

theorem symm (h : Close B e x y) : Close B e y x := ⟨h.right, h.left, abs_sub_comm x y ▸ h.near⟩

theorem le (h : Close B e x y) : y ≤ x + e := by linarith [le_of_abs_le h.symm.near]

theorem mono (h : Close B e x y) (l : B ≤ C) (k : e ≤ f) : Close C f x y := ⟨h.1.trans l, h.2.trans l, h.3.trans k⟩

protected theorem add (h : Close B e x y) (k : Close C f u v) : Close (B + C) (e + f) (x + u) (y + v) :=
  ⟨by grw [abs_add_le, h.1, k.1], by grw [abs_add_le, h.2, k.2], by grw [add_sub_add_comm, abs_add_le, h.3, k.3]⟩

protected theorem sub (h : Close B e x y) (k : Close C f u v) : Close (B + C) (e + f) (x - u) (y - v) :=
  ⟨by grw [abs_sub, h.1, k.1], by grw [abs_sub, h.2, k.2], by grw [sub_sub_sub_comm, abs_sub, h.3, k.3]⟩

protected theorem mul (h : Close B e x y) (k : Close C f u v) : Close (B * C) (e * C + B * f) (x * u) (y * v) := by
  have := (abs_nonneg _).trans h.1; have := h.nonneg
  refine ⟨by grw [abs_mul, h.1, k.1], by grw [abs_mul, h.2, k.2], ?_⟩
  grw [show x * u - y * v = (x - y) * u + y * (u - v) by ring, abs_add_le, abs_mul, abs_mul, h.3, h.2, k.1, k.3]

protected theorem diagonal (p : Close H s a a') (q : Close H s b b') (r : Close H s k k') :
    Close (4 / 3 * H ^ 3) (4 * H ^ 2 * s) (diagonal a b k) (diagonal a' b' k') := by
  convert (((p.add q).mul (const (x := 1 / 2) ⟨by simp, le_rfl⟩)).sub (r.mul (const (x := 1 / 3) ⟨by simp, le_rfl⟩))).mul (r.mul r) using 1 <;>
    (try unfold diagonal) <;> ring

end Close

namespace Amb

section
variable (N V : Amb K P) (w γ : Weight P) (U : Set P) (κ a b A k θ ε : ℝ)

def LowerAt : Prop := ∀ ⦃X⦄, X ≤ N.source → N.source ≲ X →
  diagonal a b k + (a - k) * (b - k) * (θ - N.share w θ X) ≤ N.colen κ X + (a + b) * k * N.share γ k X + ε

def UpperAt : Prop := ∃ I ≤ N.source, N.source ≲ I ∧ N.share (w.restrict U) θ I ≤ ε ∧ N.share γ k I ≤ ε ∧
  N.colen κ I ≤ diagonal a b k + w.prob U * (a * b * θ + diagonal a b (k - θ) - diagonal a b k) + ε

def MaximumAt : Prop := ∀ X ≤ N.source, N.share γ (w.prob U * θ) X ≤ N.share (w.restrict U) θ X + ε

def MatchesAt : Prop := ∀ ⦃X J⦄, X ≤ N.source → N.source ≲ X → Lies V.sitesᶜ X → J ≤ (N * V).source → (N * V).source ≲ J →
  A * (diagonal a b k - N.colen κ X) ≤ (a + b) * (len (X * V.source) J / (κ * (N * V).rank) + (a + b + A) * k * (N * V).share γ k J) + ε

end

variable {N V : Amb K P} {w γ : Weight P} {U : Set P} {𝒰 𝒱 : Set (Set P)} {X : K.Mod Unit} {κ a a' b b' A A' k k' θ θ' H H' s ε ε' : ℝ}

theorem Valid.close_share (n : N.Valid) (m : w.mass ≤ 1) (l : X ≤ N.source) (p : 0 ≤ θ) (q : 0 ≤ θ') (h : Close H s θ θ') :
    Close H s (N.share w θ X) (N.share w θ' X) := by
  wlog o : θ ≤ θ'
  · exact (this n m l q p h.symm (le_of_not_ge o)).symm
  have b {t} (p : 0 ≤ t) (h : |t| ≤ H) : N.share w t X ∈ Icc 0 H :=
    ⟨N.share_nonneg w t X, by grw [N.share_le w t X, m, mul_one, le_of_abs_le h]⟩
  have := N.share_add_le w θ (θ' - θ) X n l (by linarith)
  rw [add_sub_cancel] at this
  refine .of_mem (b p h.1) (b q h.2) (abs_le.2 ⟨by nlinarith [h.le], by linarith [share_mono w o (le_refl X) n l, h.nonneg]⟩)

theorem LowerAt.mono (h : N.LowerAt w γ κ a b k θ ε) (e : ε ≤ ε') : N.LowerAt w γ κ a b k θ ε' := fun _ l v => by grw [h l v, e]

theorem UpperAt.mono (h : N.UpperAt w γ U κ a b k θ ε) (e : ε ≤ ε') : N.UpperAt w γ U κ a b k θ ε' :=
  h.imp fun _ ⟨l, v, p, q, r⟩ => ⟨l, v, p.trans e, q.trans e, by grw [r, e]⟩

theorem MaximumAt.mono (h : N.MaximumAt w γ U θ ε) (e : ε ≤ ε') : N.MaximumAt w γ U θ ε' := fun X l => by grw [h X l, e]

theorem MatchesAt.mono (h : N.MatchesAt V γ κ a b A k ε) (e : ε ≤ ε') : N.MatchesAt V γ κ a b A k ε' :=
  fun _ _ l v o j u => by grw [h l v o j u, e]

theorem Hulls.mono (h : N.Hulls w γ 𝒰 κ a b H ε) (l : H' ≤ H) (e : ε ≤ ε') (u : 𝒱 ⊆ 𝒰 := by rfl) : N.Hulls w γ 𝒱 κ a b H' ε' where
  lower k o t x v := by grw [h.lower ⟨k.1, k.2.trans l⟩ o ⟨t.1, t.2.trans l⟩ x v, e]
  upper i k o m := UpperAt.mono (h.upper (u i) ⟨k.1, k.2.trans l⟩ o m) e

theorem Counts.mono (h : N.Counts w γ 𝒰 κ a b H ε) (n : N.Valid) (p : 0 ≤ κ) (l : H' ≤ H) (e : ε ≤ ε') (u : 𝒱 ⊆ 𝒰 := by rfl) :
    N.Counts w γ 𝒱 κ a b H' ε' :=
  have := n.rank_pos
  ⟨h.toHulls.mono l e u, h.generic.imp fun _ h => ⟨by grw [h.1, e], by grw [h.2, e]⟩⟩

theorem Maximum.mono (h : N.Maximum w γ 𝒰 H ε) (l : H' ≤ H) (e : ε ≤ ε') (u : 𝒱 ⊆ 𝒰 := by rfl) : N.Maximum w γ 𝒱 H' ε' :=
  fun U i t k => MaximumAt.mono (h U (u i) t ⟨k.1, k.2.trans l⟩) e

theorem Matches.mono (h : N.Matches V γ κ a b A H ε) (l : H' ≤ H) (e : ε ≤ ε') : N.Matches V γ κ a b A H' ε' :=
  fun _ _ _ k m x v o j u => by grw [h ⟨k.1, k.2.trans l⟩ m x v o j u, e]

variable [g : γ.IsMean]

theorem MatchesAt.near (h : N.MatchesAt V γ κ a b A k ε) (n : N.Valid) (n' : (N * V).Valid) (u : 0 ≤ κ) (e : 0 ≤ ε) (p : Close H s a a')
    (q : Close H s b b') (c : Close H s A A') (r : Close H s k k') (k₀ : 0 ≤ k) (k₁ : 0 ≤ k') (a₀ : 0 ≤ a' + b') (A₀ : 0 ≤ A') (o : 1 ≤ H) :
    N.MatchesAt V γ κ a' b' A' k' (ε + 40 * H ^ 3 * s) := by
  intro X J l v x j i
  have y := n'.close_share g.1.le j k₀ k₁ r
  have h := h l v x j i
  have := n.rank_pos; have := n'.rank_pos; have := len_nonneg N.source X; have := len_nonneg (X * V.source) J
  have := (N * V).share_nonneg γ k' J; have s₀ := p.nonneg
  have C₀ : 0 ≤ N.colen κ X := by unfold colen; positivity
  have L₀ : 0 ≤ len (X * V.source) J / (κ * (N * V).rank) := by positivity
  generalize N.colen κ X = C, len (X * V.source) J / (κ * (N * V).rank) = L at *
  have d := p.diagonal q r
  have z : 0 ≤ H ^ 3 * s := by positivity
  rcases le_total (diagonal a' b' k') C with C₁ | C₁
  · exact (mul_nonpos_of_nonneg_of_nonpos A₀ (by linarith)).trans (by positivity)
  rcases le_total (A' * k' ^ 2) L with L₁ | L₁
  · have : 0 ≤ A' * C + A' * k' ^ 3 / 3 + (a' + b') * (A' * k' ^ 2 / 2 + (a' + b' + A') * k' * (N * V).share γ k' J) := by positivity
    unfold diagonal; linarith [mul_le_mul_of_nonneg_left L₁ a₀]
  have L₂ : L ≤ H * H ^ 2 := by grw [L₁, le_of_abs_le c.2, le_of_abs_le r.2]
  linarith [((c.mul (d.sub (.const ⟨C₀, C₁.trans (le_of_abs_le d.2)⟩))).sub
    ((p.add q).mul ((Close.const ⟨L₀, L₂⟩).add ((((p.add q).add c).mul r).mul y)))).le]

variable [m : w.IsMean]

theorem LowerAt.near (h : N.LowerAt w γ κ a b k θ ε) (n : N.Valid) (p : Close H s a a') (q : Close H s b b') (r : Close H s k k')
    (t : Close H s θ θ') (k₀ : 0 ≤ k) (k₁ : 0 ≤ k') (t₀ : 0 ≤ θ) (t₁ : 0 ≤ θ') : N.LowerAt w γ κ a' b' k' θ' (ε + 34 * H ^ 2 * s) := fun X l v => by
  linarith [h l v, (((p.diagonal q r).add (((p.sub r).mul (q.sub r)).mul (t.sub (n.close_share m.1.le l t₀ t₁ t)))).sub
    (((p.add q).mul r).mul (n.close_share g.1.le l k₀ k₁ r))).le]

theorem UpperAt.near (h : N.UpperAt w γ U κ a b k θ ε) (n : N.Valid) (p : Close H s a a') (q : Close H s b b') (r : Close H s k k')
    (t : Close H s θ θ') (t₀ : θ ∈ Icc 0 k) (t₁ : θ' ∈ Icc 0 k') (o : 1 ≤ H) : N.UpperAt w γ U κ a' b' k' θ' (ε + 34 * H ^ 2 * s) := by
  obtain ⟨I, l, v, x, y, z⟩ := h
  have s₀ := p.nonneg
  have s₁ : s ≤ H ^ 2 * s := le_mul_of_one_le_left s₀ (one_le_pow₀ o)
  have s₂ : s ≤ s + s := by linarith
  have d := p.diagonal q r
  have f := (p.mono le_rfl s₂).diagonal (q.mono le_rfl s₂) (.of_mem ⟨sub_nonneg.2 t₀.2, by linarith [t₀.1, le_of_abs_le r.1]⟩
    ⟨sub_nonneg.2 t₁.2, by linarith [t₁.1, le_of_abs_le r.2]⟩ (r.sub t).near)
  refine ⟨I, l, v, ?_, ?_, ?_⟩
  · linarith [(n.close_share (w := w.restrict U) (by simp) l t₀.1 t₁.1 t).le]
  · linarith [(n.close_share g.1.le l (t₀.1.trans t₀.2) (t₁.1.trans t₁.2) r).le]
  · linarith [(d.add ((Close.const ⟨w.prob_nonneg U, w.prob_le_one U⟩).mul ((((p.mul q).mul t).add f).sub d))).symm.le]

theorem MaximumAt.near (h : N.MaximumAt w γ U θ ε) (n : N.Valid) (t : Close H s θ θ') (t₀ : 0 ≤ θ) (t₁ : 0 ≤ θ') :
    N.MaximumAt w γ U θ' (ε + 2 * s) := fun X l => by
  have u := w.prob_nonneg U
  linarith [h X l, (n.close_share (w := w.restrict U) (by simp) l t₀ t₁ t).symm.le,
    (n.close_share g.1.le l (mul_nonneg u t₀) (mul_nonneg u t₁) ((Close.const ⟨u, w.prob_le_one U⟩).mul t)).le]

theorem _root_.RankTwoForms.Lift.Close.exists_depth (p : Close H s a a') (q : Close H s b b') (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (k₀ : 0 ≤ k') (o : k' ≤ min a' b') :
    ∃ k ∈ Icc 0 k', k ≤ min a b ∧ Close H s k k' := by
  have := p.le; have := q.le; have := p.nonneg; have := le_of_abs_le p.2
  refine ⟨min k' (min a b), ⟨by positivity, min_le_left ..⟩, min_le_right .., .of_mem ?_ ?_ ?_⟩ <;> grind

variable {M : ℝ}

theorem Hulls.near (h : N.Hulls w γ 𝒰 κ a b M ε) (n : N.Valid) (p : Close H s a a') (q : Close H s b b') (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (o : 1 ≤ H) :
    N.Hulls w γ 𝒰 κ a' b' M (ε + 34 * max H M ^ 2 * s) := by
  have l := le_max_left H M
  constructor
  · intro k' θ X i j t x
    obtain ⟨k, c, d, r⟩ := p.exists_depth q a₀ b₀ i.1 j
    exact LowerAt.near (fun _ => h.lower ⟨c.1, c.2.trans i.2⟩ d t) n (p.mono l le_rfl) (q.mono l le_rfl) (r.mono l le_rfl)
      ((Close.const t).mono (le_max_right ..) p.nonneg) c.1 i.1 t.1 t.1 x
  · intro U θ k' u i j t
    obtain ⟨k, c, d, r⟩ := p.exists_depth q a₀ b₀ i.1 j
    have f : min θ k ∈ Icc 0 k := ⟨le_min t.1 c.1, min_le_right ..⟩
    have := r.le; have := le_of_abs_le r.2; have := p.nonneg
    refine UpperAt.near (h.upper u ⟨c.1, c.2.trans i.2⟩ d f) n (p.mono l le_rfl) (q.mono l le_rfl) (r.mono l le_rfl)
      (.mono (.of_mem ?_ ?_ ?_) l le_rfl) f t (o.trans l) <;> grind

theorem Counts.near (h : N.Counts w γ 𝒰 κ a b M ε) (n : N.Valid) (u : 0 ≤ κ) (p : Close H s a a') (q : Close H s b b') (a₀ : 0 ≤ a) (b₀ : 0 ≤ b)
    (o : 1 ≤ H) : N.Counts w γ 𝒰 κ a' b' M (ε + 34 * max H M ^ 2 * s) := by
  have := n.rank_pos; have := p.nonneg
  have : H * s ≤ max H M ^ 2 * s := by gcongr; nlinarith [le_max_left H M]
  have : 0 ≤ H * s := by positivity
  refine ⟨h.toHulls.near n p q a₀ b₀ o, h.generic.imp fun _ h => ⟨h.1.trans ?_, h.2.trans ?_⟩⟩ <;> gcongr ?_ * _ <;> linarith [(p.mul q).symm.le]

omit m in
theorem Matches.near (h : N.Matches V γ κ a b A M ε) (n : N.Valid) (n' : (N * V).Valid) (u : 0 ≤ κ) (e : 0 ≤ ε) (p : Close H s a a')
    (q : Close H s b b') (c : Close H s A A') (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (A₀ : 0 ≤ A') (o : 1 ≤ H) :
    N.Matches V γ κ a' b' A' M (ε + 40 * H ^ 3 * s) := fun k' X J i j x => by
  obtain ⟨k, f, d, r⟩ := p.exists_depth q a₀ b₀ i.1 j
  exact MatchesAt.near (fun _ _ => h ⟨f.1, f.2.trans i.2⟩ d) n n' u e p q c r f.1 i.1 (by linarith [i.1, (le_min_iff.1 j).1, (le_min_iff.1 j).2]) A₀ o x

end Amb
end RankTwoForms.Lift
