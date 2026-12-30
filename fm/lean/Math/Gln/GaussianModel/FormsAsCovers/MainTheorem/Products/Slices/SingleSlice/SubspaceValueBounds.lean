import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.TransferComposition

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.SingleSlice
open Grand.Limit Filter Topology Finset Stage Flight
open Order.Ideal (principal)
set_option linter.unusedSectionVars false

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'}
  {K : Rounding F.first} {K' : Rounding F.second} {E E' E'' : Stage F} {Δ : Deform F} {g o : Point}
  {t : Transfer 𝒟 𝒟'} {I J A B : W.Part} {I' J' : W'.Part} {w : Weight}

theorem tiny (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ x in 𝓝[>] 0, a * x ≤ b :=
  (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p).filter_mono nhdsWithin_le_nhds

theorem pick {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, p x) : ∃ x, 0 < x ∧ p x := (eventually_mem_nhdsWithin.and h).exists

theorem same_sup (h : Same g I J) (k : Same g A B) : Same g (I ⊔ A) (J ⊔ B) := ⟨h.le.sup k.le, h.ge.sup k.ge⟩

theorem gap_same (h : Same g I J) (k : Same g A B) : gap g I A = gap g J B := by rw [gap, gap, h.exc k, k.exc h]

theorem transfer_map {c : Lat.Copy W W'} {π} (m : c.Maps π 𝒟 𝒟') : m.transfer.map = m.map := by simp only [Copy.Maps.transfer]

theorem both_map (c : Lat.Copy E E') : (c.both K K').map = (c.maps_both K K').map := transfer_map _

def Plain (o : Point) : Prop := o .slow = 0 ∧ o .round = 0 ∧ o .rest = 0

theorem plain_grid (q a b) : Plain (grid q a b 0) := by simp [Plain, grid]

theorem plain_fast (u) : Plain (Dir.fast.by u) := ⟨rfl, rfl, rfl⟩

theorem plain_row (u q a b) : Plain (Dir.fast.by u + grid q a b 0) := by simp [Plain, grid]

variable (𝒟) in
def mass (g : Point) (I : W.Part) : ℝ := exc g I 𝒟.bot + 𝒟.grow .one g I + 𝒟.grow .two g I

structure Twin (t : Transfer 𝒟 𝒟') (g : Point) (I : W.Part) (I' : W'.Part) : Prop where
  left : 𝒟.Def g I
  right : 𝒟'.Def g I'
  same : Same g I' (t.map g I)

namespace Twin

theorem of (t : Transfer 𝒟 𝒟') (a : 𝒟.Def g I) : Twin t g I (t.map g I) := ⟨a, t.isDef a, .refl _⟩

protected theorem bot (t : Transfer 𝒟 𝒟') (p : 𝒟.Has g) : Twin t g 𝒟.bot 𝒟'.bot := ⟨.bot p, .bot (t.isDef (.bot p)).has, (Same.of (t.bot p)).symm⟩

theorem step (c : Lat.Copy E E') (c' : Lat.Copy E' E'') {I} (a : (K.both K' E).Def g I) :
    Twin (c'.both K K') g ((c.both K K').map g I) (((c.trans c').both K K').map g I) := ⟨Transfer.isDef _ a, Transfer.isDef _ a, Second.same_trans c c' a⟩

variable (h : Twin t g I I')
include h

theorem null : gap g I' (t.map g I) = 0 := gap_eq_zero.2 ⟨h.same.le, h.same.ge⟩

protected theorem exc (k : Twin t g J J') : exc g I' J' = exc g I J := (h.same.exc k.same).trans (t.exc h.left k.left)

protected theorem sup (k : Twin t g J J') : Twin t g (I ⊔ J) (I' ⊔ J') :=
  ⟨h.left.sup k.left, h.right.sup k.right, (same_sup h.same k.same).trans (Second.same_sup t h.left k.left).symm⟩

protected theorem inf (k : Twin t g J J') : Twin t g (I ⊓ J) (I' ⊓ J') := by
  have n := of t (h.left.inf k.left)
  have ge : Sits g (t.map g (I ⊓ J)) (I' ⊓ J') := (h.same.ge.inf k.same.ge).mono ((t.mono g).map_inf_le ..) le_rfl
  refine ⟨n.left, h.right.inf k.right, ?_, ge⟩
  have := (Sits.of_le (le_refl I')).excess_le_excess₂ (((ge.mono le_rfl inf_le_right).inf (.of_le (le_refl (t.map g (I ⊓ J))))).mono (le_inf le_rfl le_rfl) le_rfl)
  rw [excess_inf_right₂, h.exc k, h.exc n, excess_inf_right₂, excess_self₂, inf_idem] at this
  unfold Sits; linarith

protected theorem span (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine) (p : Plain o) : Twin t (g + o) (𝒟.span o I) (𝒟'.span o I') :=
  ⟨h.left.span fine p.1, h.right.span fine' p.1, (h.same.span o).trans (Same.of (t.span p.1 p.2.1 p.2.2 h.left)).symm⟩

theorem len : exc g I' 𝒟'.bot = exc g I 𝒟.bot := h.exc (.bot t h.left.has)

protected theorem mass (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine) : mass 𝒟' g I' = mass 𝒟 g I := by
  simp only [mass, Family.grow, h.len, (h.span (o := Dir.one.by 1) fine fine' ⟨rfl, rfl, rfl⟩).len, (h.span (o := Dir.two.by 1) fine fine' ⟨rfl, rfl, rfl⟩).len]

end Twin

variable [fits : Δ.Fits 𝒟]

theorem Twin.value_le [Δ.Fits 𝒟'] {c : Lat.Copy W W'} {π} {m : c.Maps π 𝒟 𝒟'} (h : Twin m.transfer g I I') (prep : c.IsPrepared) (w) :
    value Δ 𝒟' w g I' ≤ value Δ 𝒟 w g I := by
  rw [value_congr h.right (m.transfer.isDef h.left) h.same.le h.same.ge, transfer_map, value, value, m.len_map h.left, m.grow_map h.left]
  linarith [mul_le_mul_of_nonneg_left (m.φ_le prep Δ h.left) w.m_nonneg]

theorem mass_mono (l : I ≤ J) : mass 𝒟 g I ≤ mass 𝒟 g J :=
  add_le_add_three (excess_mono₂ l le_rfl _) (excess_mono₂ (𝒟.span_mono _ l) le_rfl _) (excess_mono₂ (𝒟.span_mono _ l) le_rfl _)

theorem le_mass (I) : exc g I 𝒟.bot ≤ mass 𝒟 g I := le_add_of_le_of_nonneg (le_add_of_nonneg_right (excess_nonneg₃ ..)) (excess_nonneg₃ ..)

theorem abs_value (a : 𝒟.Def g I) {x} (l : mass 𝒟 g I ≤ x) (w : Weight) : |value Δ 𝒟 w g I| ≤ w.norm * (2 * x) := by
  have b : 𝒟.Def g 𝒟.bot := .bot a.has
  have zero : Δ.φ 𝒟 g 𝒟.bot = 0 := by
    simpa [Family.grow, Family.span, sup_of_le_right (span_le _ 𝒟.bot)] using Δ.abs_phi_sub_le_of_firm (γ := 0) b fun J j _ => by
      have := (fits.reg.slopes j).1
      rw [show 𝒟.span (Dir.one.by 1) 𝒟.bot = 𝒟.bot from sup_of_le_right (span_le ..)]
      linarith [excess_nonneg₃ g J 𝒟.bot]
  have one : exc _ (𝒟.span (Dir.one.by 1) I) (𝒟.span (Dir.one.by 1) 𝒟.bot) ≤ 𝒟.grow .one g I := excess_mono₂ le_rfl le_sup_right (g + Dir.one.by 1)
  have two : 0 ≤ 𝒟.grow .two g I := excess_nonneg₃ ..
  have := excess_nonneg₃ (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) I) (𝒟.span (Dir.one.by 1) 𝒟.bot)
  have := excess_nonneg₃ g I 𝒟.bot; have := Δ.φ_sub_le b a; have := Δ.le_φ_sub b a (a.bot_le fits.fine)
  rw [mass] at l
  obtain ⟨p, q, r⟩ : |Δ.φ 𝒟 g I| ≤ 2 * x ∧ |𝒟.grow .two g I| ≤ 2 * x ∧ |exc g I 𝒟.bot| ≤ 2 * x := by simp only [abs_le]; and_intros <;> linarith
  grw [value, abs_sub, abs_add_le, abs_mul, abs_mul, abs_mul, p, q, r, abs_of_nonneg w.m_nonneg, abs_of_nonneg w.s_nonneg, Weight.norm]
  linarith only []

end FormsAsCovers.Summit.Products.Lat.SingleSlice
