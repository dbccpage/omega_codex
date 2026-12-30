import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.LineBundleIntersection
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Pencil

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z R W F U G V M : ∀ n, Sys (Ω n)} {k E : ∀ n, SubField (Ω n)} {i : Fin 2} {m l l₀ l₁ ε Λ Λ' : ℝ}

theorem vol_mul_axis (x : 𝓕.Rational X) (f : 𝓕.Box F (Pi.single i l)) : 𝓕.vol (𝓕.cls (X * F)) = 𝓕.vol (𝓕.cls X) + l * 𝓕.deg X (i + 1) := by
  simp [cls_mul x f.even.rational, f.even.cls_axis, vol_eq_dot, dot_comm (𝓕.cls X) (𝓕.ruling i), dot_ruling, degree_cls x, degree_ruling]
  ring

theorem hull_axis_le (r : 𝓕.Rational R) (i) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ D in atTop, ∀ F, 𝓕.Box F (Pi.single i D) → 𝓕.hull (R * F) (D * Λ) ≤ D * (𝓕.deg R (i + 1) + ε) := by
  filter_upwards [eventually_hullOver_le (Finset.mem_univ i) r.over l e, eventually_ge_atTop 0] with D h d F f
  grw [← hullOver_univ (r.over.mul f.even.over) (mul_nonneg d l), h F f, (by decide : ∀ i : Fin 2, Finset.univ.erase i = {i + 1}), r.hullOver_le_deg _ l]

theorem Gen.hull_le_of_full (g : Gen 𝓕 X W) (w : Full 𝓕 W) (high : 𝓕.vol (𝓕.cls W) ≤ Λ) (le : Λ ≤ Λ') : 𝓕.hull X Λ' ≤ 𝓕.hull X Λ := by
  have l := w.pos.le.trans high
  have l' := l.trans le
  simpa [hullOver_univ g.left, hullOver_univ g.right, w.hull, l, l', high, high.trans le] using hullOver_tail (s := .univ) g.right g.sub g.share l le

theorem IsPencilSum.lower (w : IsPencilSum 𝓕 l₀ l₁ m F U G V M) (x : Full 𝓕 X) (z : BoxLike 𝓕 Z) (sharp : Sharp 𝓕 X (𝓕.deg Z)) (q : Square 𝓕 X Z Z W)
    (long₀ : (m + 1) * 𝓕.deg Z 0 ≤ l₀) (long₁ : m * 𝓕.deg Z 1 < l₁) (high : 𝓕.vol (𝓕.cls (X * (G * F))) ≤ Λ) :
    𝓕.hull (W * (V * U)) Λ + m * (l₀ * 𝓕.deg X 1 + l₁ * 𝓕.deg X 0) ≤
      𝓕.hull (X * M) Λ + 2 * ((m ^ 2 + 2 * m + 2) * 𝓕.vol (𝓕.cls Z) + l₁ * 𝓕.deg Z 0 + l₀ * 𝓕.deg Z 1 + l₀ / 𝓕.deg Z 0) + 5 := by
  have f := w.left.box; have g := w.right.box; have m0 := w.left.pos; have z0 := z.deg_pos 0
  have zg := z.1.mul_box g; have zf := z.1.mul_box f; have r := z.rational; have o := w.gen.left
  have even := sharp_of_even z.even
  have mt : m ≤ l₀ / 𝓕.deg Z 0 - 1 := le_sub_iff_add_le.2 ((le_div_iff₀ z0).2 long₀)
  obtain ⟨L, first, big⟩ := ((w.right.vol_le z.1 even long₁).and (eventually_ge_atTop (𝓕.vol (𝓕.cls (Z * G))))).exists
  have l := zg.pos.le.trans big
  have gen := w.right.gen.mul_left r.over
  obtain ⟨D, lim, -⟩ := exists_dim (D := 2 * 𝓕.vol (𝓕.cls (Z * (G * F)))) (q.bot.right.mul o) fun Λ l => by
    have := (q.mul_left o).hull_le l
    simp only [mul_comm M] at this
    linarith [hull_nonneg (x.rational.over.mul o) l, (w.gen.mul_left r.over).hull_le l, ((z.1.mul_box (g.mul f)).hull l).trans_le (min_le_left ..)]
  refine (eventually_const (f := (atTop : Filter ℝ))).1 ?_
  filter_upwards [w.left.vol_le (x.mul_box g) (sharp.mul g.even) (by simp; linarith), w.right.vol_le (x.mul_box f) (sharp.mul f.even) (by simpa),
    (w.grows.mul_left r.over).eventually_le f zg.rational (r.over.mul o) ⟨gen.share, gen.left.mono fun _ => .inr⟩ (even.mul g.even) m0 mt
      (by simp [sub_mul, z0.ne', z0]) l,
    (lim.sub (lim.comp (tendsto_id.atTop_div_const two_pos))).eventually_le_const (u := 10⁻¹) (by simp), eventually_ge_atTop Λ] with P a b c tail le
  have p := ((x.mul_box (g.mul f)).pos.le.trans high).trans le
  have a' := w.left.le_vol zg p
  have b' := w.right.le_vol zf p
  have := sub_nonneg.2 mt
  grw [hullOver_univ gen.left l, one_mul, ← sub_le_iff_le_add.2 first, zg.hull l, min_eq_left big] at c
  simp only [mul_assoc, mul_comm F V, vol_mul_axis r f, vol_mul_axis r g, vol_mul_axis x.rational f, vol_mul_axis x.rational g, Fin.reduceAdd,
    Function.comp, id] at a b c a' b' tail
  have e : l₀ / 𝓕.deg Z 0 * (m * 𝓕.vol (𝓕.cls Z)) = m * l₀ * 𝓕.deg Z 1 := by rw [z.vol]; field_simp
  linarith [q.ingleton w.square p, (w.gen.mul_left x.rational.over).hull_le_of_full (x.mul_box (g.mul f)) high le, mul_pos m0 x.pos,
    hull_mono (q.bot.right.mul w.square.bot.left) ((x.mul_box (g.mul f)).pos.le.trans high) le]

theorem eventually_le_hull (w : 𝓕.Rational W) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ r₁ in atTop, ∀ᶠ r₀ in atTop, ∀ᶠ L in atTop, ∀ ⦃m F U G V M⦄, 1 ≤ m →
    IsPencilSum 𝓕 (r₀ * m) (r₁ * m) m F U G V M → m * m * (𝓕.hull W Λ - 2 * ε) ≤ 𝓕.hull (W * (V * U)) (L * (m * m)) := by
  filter_upwards [Pencil.uniform 𝓕 (𝓕.deg W 1) l e] with r₁ first
  obtain ⟨L₁, first, l₁⟩ := ((first (𝓕.deg W 0 * (𝓕.deg W 1 + r₁))).and (eventually_ge_atTop 0)).exists
  filter_upwards [Pencil.uniform 𝓕 (𝓕.deg W 0) l₁ e] with r₀ second
  filter_upwards [second ((𝓕.deg W 0 + r₀) * (𝓕.deg W 1 + r₁))] with L second m F U G V M one h
  have f := h.left.box.even; have g := h.right.box.even; have v := h.right.rational; have m0 := h.left.pos
  have d (i) := le_mul_of_one_le_right (𝓕.deg_nonneg W i) one
  have d₀ : 𝓕.deg V 0 ≤ 0 := by simpa using h.right.deg_le 0
  have d₁ : 𝓕.deg V 1 ≤ r₁ * m := by simpa using h.right.deg_le 1
  have a := first h.right one_pos w le_rfl <| (Full.vol_le_of_deg (a := ![𝓕.deg W 0, (𝓕.deg W 1 + r₁) * m]) (w.mul g.rational)
    (by simp [deg_mul w g.rational, g.deg_eq]; linarith [d 1])).trans_eq (by simp; ring)
  have b := second h.left m0 (w.mul v) (by linarith [deg_mul w v 0]) <|
    (Full.vol_le_of_deg (a := ![(𝓕.deg W 0 + r₀) * m, (𝓕.deg W 1 + r₁) * m]) ((w.mul v).mul f.rational)
      (by simp [deg_mul (w.mul v) f.rational, deg_mul w v, f.deg_eq]; constructor <;> linarith [d 0, d 1])).trans_eq (by simp; ring)
  simp only [mul_one, mul_assoc W] at a b
  linarith [mul_le_mul_of_nonneg_left a m0.le]

theorem nonpos_of_square {a : ℝ} (b c : ℝ) (h : ∀ᶠ m in atTop, m * m * a ≤ m * b + c) : a ≤ 0 := by
  by_contra! p
  obtain ⟨m, le, lt⟩ := (h.and ((tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b) (tendsto_id.atTop_mul_const p))).eventually_gt_atTop c)).exists
  simp only [id] at lt
  linarith

namespace Smaller
variable (h : Smaller 𝓕 k E) (x : Full 𝓕 X) (r : 𝓕.Rational R)
  (cover : ∀ M, 𝓕.Over M → (∀ᶠ n in 𝓕.𝒰, (M n).Over (k n) (E n)) → ∀ Λ, 0 ≤ Λ → 𝓕.hull (X * M) Λ ≤ 𝓕.hull (R * M) Λ)
include h x r cover

theorem deg_le (i) : 𝓕.deg X (i + 1) ≤ 𝓕.deg R (i + 1) := le_of_forall_pos_le_add fun ε e => by
  have l := 𝓕.deg_nonneg X (i + 1)
  obtain ⟨D, le, d⟩ := ((hull_axis_le r i l e).and (eventually_gt_atTop 0)).exists
  obtain ⟨F, f, o⟩ := h.box ((Pi.single_nonneg (i := i)).2 d.le)
  have := (cover F f.even.over o _ (by positivity)).trans (le F f)
  rwa [(x.mul_box f).hull (by positivity), vol_mul_axis x.rational f, min_eq_right (by linarith [x.pos]), mul_le_mul_iff_right₀ d] at this

theorem hull_add_le (z : BoxLike 𝓕 Z) (sharp : Sharp 𝓕 X (𝓕.deg Z)) (q : Square 𝓕 X Z Z W) (deg : ∀ i, 𝓕.deg R i ≤ 𝓕.deg X i) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') :
    𝓕.hull R Λ + 𝓕.hull W Λ' ≤ 2 * 𝓕.vol (𝓕.cls Z) := by
  refine Degree.le_of_small (fun ε => 2 * 𝓕.vol (𝓕.cls Z) + 6 * ε) fun ε e => ?_
  obtain ⟨r₁, a, b, long₁⟩ := ((eventually_le_hull r l e).and ((eventually_le_hull (q.rational z.rational z.rational) l' e).and (eventually_gt_atTop (𝓕.deg Z 1)))).exists
  obtain ⟨r₀, a, b, long₀⟩ := (a.and (b.and (eventually_ge_atTop (2 * 𝓕.deg Z 0)))).exists
  obtain ⟨L, a, b, high, L0⟩ := (a.and (b.and ((eventually_ge_atTop ((𝓕.deg X 0 + r₀) * (𝓕.deg X 1 + r₁))).and (eventually_ge_atTop 0)))).exists
  have z0 := z.deg_pos 0
  have p₀ : 0 < r₀ := by linarith
  have p₁ := (z.deg_pos 1).trans long₁
  have upper (i) {s} (p : 0 < s) : ∀ᶠ m in atTop, ∀ ⦃F U⦄, 𝓕.Box F (Pi.single i (s * m)) → ∀ ⦃j l G⦄, Pencil 𝓕 j l m G U →
      𝓕.hull (R * (F * U)) (L * (m * m)) ≤ (m + 1) * (m * (s * 𝓕.deg X (i + 1) + ε)) := by
    filter_upwards [(tendsto_id.const_mul_atTop p).eventually (hull_axis_le r i (div_nonneg L0 p.le) (div_pos e p))] with m le F U f j l G u
    have m0 := u.pos; have o := r.over.mul f.even.over
    simp only [id] at le
    grw [← mul_assoc, u.hull_le o (by positivity), hull_mono (Λ' := s * m * (L / s)) o (by positivity) (by field_simp; linarith), le F f, deg]
    exact le_of_eq (by field_simp)
  refine sub_nonpos.1 (nonpos_of_square (r₁ * 𝓕.deg X 0 + r₀ * 𝓕.deg X 1 + 2 * ε +
    2 * (2 * 𝓕.vol (𝓕.cls Z) + r₁ * 𝓕.deg Z 0 + r₀ * 𝓕.deg Z 1 + r₀ / 𝓕.deg Z 0)) (4 * 𝓕.vol (𝓕.cls Z) + 5) ?_)
  filter_upwards [upper 0 p₀, upper 1 p₁, eventually_ge_atTop 1] with m u₀ u₁ one
  have m0 : 0 < m := by positivity
  obtain ⟨F, U, G, V, M, w, o⟩ := h.exists_isPencilSum (mul_pos p₀ m0).le (mul_pos p₁ m0).le m0
  have p : 0 ≤ L * (m * m) := by positivity
  have f := (w.right.box.mul w.left.box).even
  have d (i) := le_mul_of_one_le_right (𝓕.deg_nonneg X i) one
  have lower := w.lower (Λ := L * (m * m)) x z sharp q (by nlinarith) (by nlinarith) <|
    (Full.vol_le_of_deg (a := ![(𝓕.deg X 0 + r₀) * m, (𝓕.deg X 1 + r₁) * m]) (x.rational.mul f.rational)
      (by simp [deg_mul x.rational f.rational, f.deg_eq]; constructor <;> linarith [d 0, d 1])).trans (by grw [← high]; simp; linarith)
  have u₀ := u₀ w.left.box w.right
  have u₁ := u₁ w.right.box w.left
  simp only [mul_comm F V, Fin.reduceAdd, mul_div_right_comm r₀] at u₀ u₁ lower
  linarith [a one w, b one w, cover M w.gen.left o _ p, (w.square.mul_left r.over).hull_le p]

theorem hull_eq (inv : Inverse 𝓕 X Y Z) (deg : ∑ i, 𝓕.deg R i ≤ ∑ i, 𝓕.deg X i) (l : 0 ≤ Λ) : 𝓕.hull R Λ = 𝓕.hull X Λ := by
  refine le_antisymm (x.hull l ▸ le_min ?_ (price_hull_le_parameter₂ r.over l)) (by simpa using cover 1 .one (by simp) Λ l)
  obtain ⟨G, W, g, q, le⟩ := exists_square inv
  have b : 𝓕.Box (G * G) 0 := by simpa using g.mul g
  have z := inv.box.mul_box g
  have d {X O} (x : 𝓕.Rational X) (o : 𝓕.Box O 0) : 𝓕.deg (X * O) = 𝓕.deg X := by ext; simp [deg_mul x o.even.rational, o.even.deg_eq]
  obtain ⟨D, lim, big⟩ := q.exists_le_dim z.1 (x.mul_box b) le
  rw [cls_mul x.rational b.even.rational, cls_eq_zero (congrFun b.even.deg_eq), add_zero] at big
  suffices 𝓕.hull R Λ + D ≤ 2 * 𝓕.vol (𝓕.cls (Z * G)) by linarith
  refine le_of_tendsto (lim.const_add _) ((eventually_ge_atTop 0).mono fun _ => h.hull_add_le (x.mul_box b) r (fun M o m Λ l => ?_) z ?_ q ?_ l)
  · rw [mul_right_comm, hull_mul_base b (x.rational.over.mul o) l]; exact cover M o m Λ l
  · simpa only [d inv.box.rational g, add_zero] using (inv.gen.sharp inv.left inv.right inv.box.even).mul b.even
  have := h.deg_le x r cover
  simp only [d x.rational b, Fin.forall_fin_two, Fin.reduceAdd, Fin.sum_univ_two] at this deg ⊢
  constructor <;> linarith

end Smaller
end SteinbergRankThree.Descent.Noether
