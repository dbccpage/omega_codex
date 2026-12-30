import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightIntervals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ClosedSubspaces

namespace FormsAsCovers.Summit.Products.Lat.Second

open Grand.Limit Stage Finset Flight

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g : Point}
  {I J I' J' N Y Z : W.Part} {w : Weight} {q b : ℕ} {Λ l s e e' κ κ' M M' : ℝ}

local notation "𝐟" => Dir.by Dir.two 1

set_option linter.unusedSectionVars false

structure Within (𝒟 : Family W) (g : Point) (I J N : W.Part) : Prop where
  isDef : 𝒟.Def g N
  lower : I ≤ N
  upper : N ≤ J

structure Sized (𝒟 : Family W) (g : Point) (q : ℕ) (I J : W.Part) (s : ℝ) : Prop where
  left : 𝒟.Def g I
  right : 𝒟.Def g J
  le : I ≤ J
  size : ∀ b ≤ 2 * q, letI o := grid q 0 b 0; exc (g + o) (𝒟.span o J) (𝒟.span o I) ≤ s

structure IsFirst (Δ : Deform F) (𝒟 : Family W) (g : Point) (q : ℕ) (Λ l : ℝ) (I J : W.Part) (s e : ℝ) : Prop extends Sized 𝒟 g q I J s where
  rows : ∀ b ≤ 2 * q, letI o := grid q 0 b 0; Taut Δ 𝒟 (θ le_rfl l) (g + o) (𝒟.span o I) (𝒟.span o J) e
  first : ∀ b ≤ 2 * q, 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) J) ⊤ e
  second : ∀ a ≤ q, 𝒟.kernel (g + grid q a 0 0) 𝐟 (𝒟.span (grid q a 0 0) J) ⊤ ≤ e
  slopes ⦃N : W.Part⦄ : Within 𝒟 g I J N →
    Λ⁻¹ * exc g N I ≤ exc (g + 𝐟) (𝒟.span 𝐟 N) (𝒟.span 𝐟 I) + e ∧ exc (g + 𝐟) (𝒟.span 𝐟 J) (𝒟.span 𝐟 N) ≤ Λ * exc g J N + e

structure IsCut (Δ : Deform F) (𝒟 : Family W) (g : Point) (q : ℕ) (w : Weight) (κ : ℝ) (I J Y : W.Part) (e : ℝ) : Prop extends Within 𝒟 g I J Y where
  least ⦃N : W.Part⦄ : Within 𝒟 g I J N → value Δ 𝒟 (w.both κ) g Y ≤ value Δ 𝒟 (w.both κ) g N + e
  rows : ∀ b ≤ 2 * q, letI o := grid q 0 b 0; value Δ 𝒟 w (g + o) (𝒟.span o Y) ≤ value Δ 𝒟 w (g + o) (𝒟.span o I) + e

namespace Sized

variable (h : Sized 𝒟 g q I J s)

include h

theorem len_le (fine : 𝒟.IsFine) : exc g J I ≤ s := by
  simpa only [grid_nil, add_zero, h.left.span_zero fine, h.right.span_zero fine] using h.size 0 (Nat.zero_le _)

theorem wide_le (pos : 0 < q) : exc (g + 𝐟) (𝒟.span 𝐟 J) (𝒟.span 𝐟 I) ≤ s := by simpa only [end_two pos] using h.size _ le_rfl

end Sized

variable [fits : Δ.Fits 𝒟]

theorem value_mod (a : 𝒟.Def g I) (b : 𝒟.Def g J) (w) : value Δ 𝒟 w g (I ⊔ J) + value Δ 𝒟 w g (I ⊓ J) ≤ value Δ 𝒟 w g I + value Δ 𝒟 w g J :=
  Weight.mod (L := Δ.At 𝒟 g) w ⟨_, a⟩ ⟨_, b⟩

theorem value_θ (one : 1 ≤ M) (l g I) : value Δ 𝒟 (θ one l) g I = M * (Δ.φ 𝒟 g I - l * exc g I 𝒟.bot) := by simp only [value, θ]; ring

theorem taut_scale {one : 1 ≤ M} (t : Taut Δ 𝒟 (θ one l) g I J e) (one' : 1 ≤ M') (le : M' * e ≤ M * e') : Taut Δ 𝒟 (θ one' l) g I J e' :=
  have k {Y Z} (h : value Δ 𝒟 (θ one l) g Y ≤ value Δ 𝒟 (θ one l) g Z + e) : value Δ 𝒟 (θ one' l) g Y ≤ value Δ 𝒟 (θ one' l) g Z + e' := by
    simp only [value_θ] at h ⊢
    exact le_of_mul_le_mul_left (a := M) (by linarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans one')]) (by linarith)
  ⟨t.left, t.right, t.le, fun _ n a b => k (t.least n a b), k t.top⟩

theorem IsCut.mono (h : IsCut Δ 𝒟 g q w κ I J Y e) (l : e ≤ e') : IsCut Δ 𝒟 g q w κ I J Y e' :=
  ⟨h.1, fun _ n => by linarith [h.least n], fun b k => by linarith [h.rows b k]⟩

theorem IsCut.congr (h : IsCut Δ 𝒟 g q w κ I J Y e) (z : Within 𝒟 g I J Z) (s : Same g Z Y) : IsCut Δ 𝒟 g q w κ I J Z e :=
  ⟨z, fun _ n => (value_congr z.isDef h.isDef s.le s.ge).trans_le (h.least n), fun b k =>
    (value_congr (z.isDef.span fits.fine (Flight.grid_flat ..)) (h.isDef.span fits.fine (Flight.grid_flat ..)) (s.span _).le (s.span _).ge).trans_le (h.rows b k)⟩

namespace IsFirst

theorem mono (h : IsFirst Δ 𝒟 g q Λ l I J s e) (le : e ≤ e') : IsFirst Δ 𝒟 g q Λ l I J s e' :=
  ⟨h.1, fun b k => (h.rows b k).mono le, fun b k => (h.first b k).mono le, fun a k => (h.second a k).trans le,
    fun _ n => ⟨by linarith [(h.slopes n).1], by linarith [(h.slopes n).2]⟩⟩

theorem congr (h : IsFirst Δ 𝒟 g q Λ l I J s e) (a : 𝒟.Def g I') (b : 𝒟.Def g J') (le : I' ≤ J') (i : Same g I I') (j : Same g J J') :
    IsFirst Δ 𝒟 g q Λ l I' J' s e where
  left := a
  right := b
  le := le
  size k m := ((j.span _).exc (i.span _)).ge.trans (h.size k m)
  rows k m := (h.rows k m).congr (a.span fits.fine (Flight.grid_flat ..)) (b.span fits.fine (Flight.grid_flat ..)) (𝒟.span_mono _ le) (i.span _) (j.span _)
  first k m := (h.first k m).congr (by positivity) (h.rows k m).right (gap_eq_zero.2 ⟨(j.span _).le, (j.span _).ge⟩)
  second k m := (kernel_mono (j.symm.span _) (.of_le le_rfl) _).trans (h.second k m)
  slopes N n := by
    have k : Same g (N ⊓ J ⊔ I) N := ⟨(Sits.of_le inf_le_left).sup_le (i.le.mono le_rfl n.lower),
      ((Sits.of_le le_rfl).inf j.ge).mono (le_inf le_rfl n.upper) le_sup_left⟩
    rw [← k.exc i, ← j.exc k, ← (k.span _).exc (i.span _), ← (j.span _).exc (k.span _)]
    exact h.slopes ⟨(n.isDef.inf h.right).sup h.left, le_sup_right, sup_le inf_le_right h.le⟩

variable {one : 1 ≤ M} (h : IsFirst Δ 𝒟 g q Λ l I J s (e / M))

include h

variable (one) in
theorem taut (le : b ≤ 2 * q) : letI o := grid q 0 b 0; Taut Δ 𝒟 (θ one l) (g + o) (𝒟.span o I) (𝒟.span o J) e :=
  taut_scale (h.rows b le) one (by rw [mul_div_cancel₀ _ (by positivity), one_mul])

variable (one) in
theorem taut_zero : Taut Δ 𝒟 (θ one l) g I J e := by
  simpa only [grid_nil, add_zero, h.left.span_zero fits.fine, h.right.span_zero fits.fine] using h.taut one (Nat.zero_le _)

variable (one) in
theorem cut_left : IsCut Δ 𝒟 g q (θ one l) Λ⁻¹ I J I (2 * e) :=
  have t := h.taut_zero one
  ⟨⟨h.left, le_rfl, h.le⟩, fun _ n => by
    linarith [both_sub (Δ := Δ) (w := θ one l) (κ := Λ⁻¹) h.left n.lower, t.least n.isDef n.lower n.upper, (h.slopes n).1, div_le_self t.nonneg one],
    fun _ _ => by linarith [t.nonneg]⟩

variable (one) in
theorem cut_right : IsCut Δ 𝒟 g q (θ one l) Λ I J J (3 * e) :=
  have t := h.taut_zero one
  ⟨⟨h.right, h.le, le_rfl⟩, fun _ n => by
    linarith [both_sub (Δ := Δ) (w := θ one l) (κ := Λ) n.isDef n.upper, t.least n.isDef n.lower n.upper, t.top, (h.slopes n).2, div_le_self t.nonneg one],
    fun _ k => by linarith [t.nonneg, (h.taut one k).top]⟩

theorem cut_sup (y : IsCut Δ 𝒟 g q (θ one l) κ I J Y e') (z : IsCut Δ 𝒟 g q (θ one l) κ' I J Z (3 * e)) (le : κ ≤ κ') :
    IsCut Δ 𝒟 g q (θ one l) κ' I J (Y ⊔ Z) (e' + 4 * e) := by
  refine ⟨⟨y.isDef.sup z.isDef, le_sup_of_le_left y.lower, sup_le y.upper z.upper⟩, fun N n => ?_, fun b k => ?_⟩
  · have v κ := both_sub (Δ := Δ) (w := θ one l) (κ := κ) (y.isDef.inf z.isDef) inf_le_left
    linarith [value_mod (Δ := Δ) y.isDef z.isDef ((θ one l).both κ'), v κ, v κ', z.least n, (h.taut_zero one).nonneg,
      y.least ⟨y.isDef.inf z.isDef, le_inf y.lower z.lower, inf_le_of_left_le y.upper⟩, mul_le_mul_of_nonneg_right le (excess_nonneg₃ g Y (Y ⊓ Z))]
  · have u := y.isDef.span fits.fine (Flight.grid_flat q 0 b)
    have v := z.isDef.span fits.fine (Flight.grid_flat q 0 b)
    rw [𝒟.span_sup]
    linarith [value_mod (Δ := Δ) u v (θ one l), y.rows b k, z.rows b k,
      (h.taut one k).least (u.inf v) (le_inf (𝒟.span_mono _ y.lower) (𝒟.span_mono _ z.lower)) (inf_le_of_left_le (𝒟.span_mono _ y.upper))]

theorem chain {n : ℕ} {κ : ℕ → ℝ} {Y Z : ℕ → W.Part} (mono : Monotone κ) (start : κ 0 = Λ⁻¹) (z : ∀ i < n, IsCut Δ 𝒟 g q (θ one l) (κ (i + 1)) I J (Z i) (3 * e))
    (y : ∀ i, Within 𝒟 g I J (Y i)) (zero : Y 0 = I) (next : ∀ i, Same g (Y (i + 1)) (Y i ⊔ Z i)) {i} (le : i ≤ n) :
    IsCut Δ 𝒟 g q (θ one l) (κ i) I J (Y i) ((4 * i + 2) * e) := by
  induction i with
  | zero => simpa [start, zero] using h.cut_left one
  | succ i ih => exact ((h.cut_sup (ih (by omega)) (z i le) (mono i.le_succ)).congr (y _) (next i)).mono (by push_cast; linarith)

theorem step (y : IsCut Δ 𝒟 g q (θ one l) κ I J Y (3 * e)) (z : IsCut Δ 𝒟 g q (θ one l) κ' I J Z (3 * e)) (le : Y ≤ Z) (k : b ≤ 2 * q) :
    letI o := grid q 0 b 0; Taut Δ 𝒟 (θ one l) (g + o) (𝒟.span o Y) (𝒟.span o Z) (4 * e) :=
  have u := y.isDef.span fits.fine (Flight.grid_flat q 0 b)
  ⟨u, z.isDef.span fits.fine (Flight.grid_flat ..), 𝒟.span_mono _ le,
    fun _ n a c => by linarith [y.rows b k, (h.taut one k).least n ((𝒟.span_mono _ y.lower).trans a) (c.trans (𝒟.span_mono _ z.upper))],
    by linarith [z.rows b k, (h.taut one k).least u (𝒟.span_mono _ y.lower) (𝒟.span_mono _ y.upper)]⟩

end IsFirst

end FormsAsCovers.Summit.Products.Lat.Second
