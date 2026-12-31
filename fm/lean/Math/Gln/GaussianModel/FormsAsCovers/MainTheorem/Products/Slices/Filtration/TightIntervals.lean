import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.Defs

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g g' o t s : Point}
  {I J K I' J' : W.Part} {w : Weight} {e e' M l κ μ : ℝ}
set_option linter.unusedSectionVars false

theorem grid_one (q a) : grid q a 0 0 = Dir.one.by (a / q) := by simp [grid]
theorem grid_two (q b) : grid q 0 b 0 = Dir.two.by (b / (2 * q)) := by simp [grid]
theorem grid_nil (q) : grid q 0 0 0 = 0 := by simp [grid]
theorem grid_add (q a b) : grid q a 0 0 + grid q 0 b 0 = grid q a b 0 := by simp [grid]
theorem grid_flat (q a b) : grid q a b 0 .slow = 0 := by simp [grid]
theorem end_one {q} (p : 0 < q) : grid q q 0 0 = Dir.one.by 1 := by simp [grid, p.ne']
theorem end_two {q} (p : 0 < q) : grid q 0 (2 * q) 0 = Dir.two.by 1 := by simp [grid, p.ne']

structure Same (g : Point) (I J : W.Part) : Prop where
  le : Sits g I J
  ge : Sits g J I

namespace Same
theorem of (h : gap g I J = 0) : Same g I J := ⟨(gap_eq_zero.1 h).1, (gap_eq_zero.1 h).2⟩
theorem refl (I : W.Part) : Same g I I := ⟨.of_le le_rfl, .of_le le_rfl⟩
theorem symm (h : Same g I J) : Same g J I := ⟨h.2, h.1⟩
theorem trans (h : Same g I J) (k : Same g J K) : Same g I K := ⟨h.1.trans k.1, k.2.trans h.2⟩
theorem span (h : Same g I J) (t) : Same (g + t) (𝒟.span t I) (𝒟.span t J) := ⟨(h.1.span t).sup (.of_le le_rfl), (h.2.span t).sup (.of_le le_rfl)⟩
theorem exc (h : Same g I I') (k : Same g J J') : exc g I J = exc g I' J' := le_antisymm (h.1.excess_le_excess₂ k.2) (h.2.excess_le_excess₂ k.1)
theorem size (h : Same g I J) : I.size g = J.size g := le_antisymm h.1.size_le h.2.size_le
theorem cast (h : Same g I J) (e : g = g') : Same g' I J := e ▸ h
end Same

theorem span_span_eq (t o I) : 𝒟.span t (𝒟.span o I) = span t (span o I) ⊔ 𝒟.bot := by
  simp only [Family.span, span_sup, sup_assoc, sup_of_le_right (span_le t 𝒟.bot)]
theorem spans_comm (t o I) : 𝒟.span t (𝒟.span o I) = 𝒟.span o (𝒟.span t I) := by rw [span_span_eq, span_span_eq, span_comm]

theorem same_spans (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (eq : o + t = s) (row : g + s = g') : Same g' (𝒟.span t (𝒟.span o I)) (𝒟.span s I) := by
  subst eq row
  rw [span_span_eq]
  exact ⟨.of_le (sup_le_sup_right (span_span ..) _), Sits.sup (h.span_span fine o t).le (.of_le le_rfl)⟩

theorem map_spans (z : W.Scalar t) (eq : o + t = s) (I) : z.endo.map (𝒟.span o I) ≤ 𝒟.span s I :=
  (map_le_span z _).trans (le_sup_left.trans ((span_span_eq t o I).trans_le (sup_le_sup_right (eq ▸ span_span ..) _)))

theorem excess_eq_sub_of_le (l : I ≤ J) (m : J ≤ K) (g) : exc g K J = exc g K I - exc g J I := by rw [excess_eq_size_sub_size_of_le l, excess_eq_size_sub_size_of_le m, excess_eq_size_sub_size_of_le (l.trans m)]; ring

theorem sum_excess_succ {Y : ℕ → W.Part} (h : Monotone Y) (g N) : ∑ n ∈ range N, exc g (Y (n + 1)) (Y n) = exc g (Y N) (Y 0) := by
  simp only [fun n => excess_eq_size_sub_size_of_le (h (Nat.le_add_right n 1)) g, excess_eq_size_sub_size_of_le (h N.zero_le)]; exact sum_range_sub (fun n => (Y n).size g) N

theorem excess_map_sup_eq_excess_inf_comap (z : W.Scalar t) (g) (I J : W.Part) : exc (g + t) (z.endo.map I ⊔ J) J = exc g I (I ⊓ z.endo.comap J) := by
  rw [excess_sup_self₂, z.scalar_excess_map_eq_comap, excess_eq_size_sub_size_inf, excess_eq_size_sub_size_of_le inf_le_left]

theorem sits_joint (h : Sits (g + t) I I') (s : Finset (W.Scalar t)) : Sits g (s.inf (·.endo.comap I)) (s.inf (·.endo.comap I')) :=
  (excess_finsetInf_le_sum₂ s g _ _).trans (sum_nonpos fun z m => (h.comap z).mono (inf_le (f := (·.endo.comap I)) m) le_rfl)

theorem kernel_mono (h : Same g I I') (k : Sits g J J') (t) : 𝒟.kernel g t I J ≤ 𝒟.kernel g t I' J' := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨s, l⟩ := (𝒟.eventually_kernel g t I' J' p).exists
  linarith [𝒟.kernel_le g I J s, (k.inf (sits_joint (h.span (𝒟 := 𝒟) t).1 s)).excess_le_excess₂ h.2]

theorem kernel_le_excess (g t I J) : 𝒟.kernel g t I J ≤ exc g J I := (𝒟.kernel_le g I J ∅).trans (excess_mono₂ inf_le_left le_rfl g)

theorem kernel_trans (l : I ≤ J) (g t K) : 𝒟.kernel g t I K ≤ 𝒟.kernel g t I J + 𝒟.kernel g t J K := le_ciInf_add_ciInf fun a b => by
  classical
  refine (𝒟.kernel_le g I K (a ∪ b)).trans ((excess_mono₂ le_rfl (inf_le_right (a := J)) g).trans ?_)
  rw [excess_inf_right₂, add_comm, inf_union]
  exact add_le_add (excess_mono₂ (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_left))) le_rfl g)
    (excess_mono₂ (inf_le_inf_left _ (inf_le_right.trans (inf_mono_fun fun z _ => z.endo.gc.monotone_u (𝒟.span_mono t l)))) le_rfl g)

theorem reg_sum {x C D} {t : ℚ≥0} {Y Z : ℕ → W.Part} (R : 𝒟.Reg x 1 C D) (fine : 𝒟.IsFine) (y : ∀ n, 𝒟.Def g (Y n)) (z : ∀ n, 𝒟.Def g (Z n)) (a : ∀ n, Y n ≤ Z n)
    (b : ∀ n, Z n ≤ Y (n + 1)) (l : t ≤ 1) (N) : letI E t := ∑ n ∈ range N, exc (g + x.i.by t) (𝒟.span (x.i.by t) (Y (n + 1))) (𝒟.span (x.i.by t) (Z n))
    E t ≤ |C| * (1 + |C|) * (∑ n ∈ range N, exc g (Y (n + 1)) (Z n) + E 1 + (∑ n ∈ range N, 𝒟.kernel g (x.i.by 1) (Y n) (Y (n + 1)) + 𝒟.kernel g (x.i.by 1) (Y N) ⊤)) := by
  obtain ⟨V, even, odd⟩ : ∃ V : ℕ → W.Part, (∀ n, V (2 * n) = Y n) ∧ ∀ n, V (2 * n + 1) = Z n :=
    ⟨fun j => if j % 2 = 0 then Y (j / 2) else Z (j / 2), by simp, fun n => by simp [show (2 * n + 1) / 2 = n by omega]⟩
  have next n : V (2 * n + 1 + 1) = Y (n + 1) := even (n + 1)
  have all {p : ℕ → Prop} (a : ∀ n, p (2 * n)) (b : ∀ n, p (2 * n + 1)) (j) : p j := by obtain ⟨n, rfl | rfl⟩ := j.even_or_odd'; exacts [a n, b n]
  have pairs (f : ℕ → ℝ) : ∑ j ∈ range (2 * N), f j = ∑ n ∈ range N, f (2 * n) + ∑ n ∈ range N, f (2 * n + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Nat.mul_succ]; simp only [sum_range_succ, ih]; ring
  have chain := R.chain (g := g) (Y := V) (2 * N) l (monotone_nat_of_le_succ (all (by simpa only [even, odd] using a) (by simpa only [next, odd] using b)))
    (all (by simpa only [even] using y) (by simpa only [odd] using z))
  replace chain := chain.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg (sum_nonneg fun _ _ => 𝒟.kernel_nonneg ..) (𝒟.kernel_nonneg ..)))
  simp only [pairs, even, odd, next] at chain
  have top : 𝒟.Def g ⊤ := .top (y 0).has
  have step n : exc (g + x.i.by t) (𝒟.span (x.i.by t) (Y (n + 1))) (𝒟.span (x.i.by t) (Z n)) ≤
      |C| * (exc g (Y (n + 1)) (Z n) + exc (g + x.i.by 1) (𝒟.span (x.i.by 1) (Y (n + 1))) (𝒟.span (x.i.by 1) (Z n)) + R.irr g t (Z n) (Y (n + 1))) := by
    have h := R.compare (I' := ⊤) (J' := ⊤) rfl (fine.scalar (.one W)) (z n) (y (n + 1)) (by rwa [add_zero]) (by rwa [add_zero]) (b n) le_rfl le_top le_top l
    have k : R.irr g t ⊤ ⊤ = 0 := le_antisymm (by simpa [Family.kernel_top] using R.irr_le top top le_rfl l) (R.nonneg ..)
    simp only [Family.defect_one, skew, inf_of_le_left (𝒟.span_mono _ le_top), sup_of_le_right (𝒟.span_mono _ le_top), excess_self₂, add_zero, k] at h
    rw [(y _).span_zero fine, (z _).span_zero fine] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg (add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)) (R.nonneg ..)))
  refine (sum_le_sum fun n _ => step n).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  have one := sum_le_sum (s := range N) fun n _ => kernel_mono (𝒟 := 𝒟) (g := g) (.refl (Y n)) (.of_le (b n)) (x.i.by 1)
  have two := sum_le_sum (s := range N) fun n _ => kernel_le_excess (𝒟 := 𝒟) g (x.i.by 1) (Z n) (Y (n + 1))
  have p := sum_nonneg (s := range N) fun n _ => excess_nonneg₃ (g + x.i.by 1) (𝒟.span (x.i.by 1) (Y (n + 1))) (𝒟.span (x.i.by 1) (Z n))
  linarith [mul_le_mul_of_nonneg_left (add_le_add one two) (abs_nonneg C), mul_nonneg (abs_nonneg C) p, sum_nonneg (s := range N) fun n _ => R.nonneg g t (Y n) (Z n),
    sum_nonneg (s := range N) fun n _ => 𝒟.kernel_nonneg g (x.i.by 1) (Y n) (Y (n + 1)), 𝒟.kernel_nonneg g (x.i.by 1) (Y N) ⊤]

theorem _root_.FormsAsCovers.Summit.Products.Lat.Deform.Ranges.nonneg {q C l} (h : Δ.Ranges 𝒟 q C l κ) : 0 ≤ C ∧ 0 ≤ l ∧ 0 ≤ κ :=
  have p := (abs_nonneg _).trans h.bound
  ⟨p, nonneg_of_mul_nonneg_right ((add_nonneg zero_le_one (mul_nonneg Δ.C₁_pos.le Δ.pos)).trans h.first.1) (by positivity), (pos_of_mul_pos_right (one_pos.trans_le h.second.1) p).le⟩

structure Taut (Δ : Deform F) (𝒟 : Family W) (w : Weight) (g : Point) (I J : W.Part) (e : ℝ) : Prop where
  left : 𝒟.Def g I
  right : 𝒟.Def g J
  le : I ≤ J
  least ⦃N : W.Part⦄ : 𝒟.Def g N → I ≤ N → N ≤ J → value Δ 𝒟 w g I ≤ value Δ 𝒟 w g N + e
  top : value Δ 𝒟 w g J ≤ value Δ 𝒟 w g I + e

variable [fits : Δ.Fits 𝒟] {one : 1 ≤ M}

theorem value_sub (a : 𝒟.Def g I) (k : I ≤ J) : value Δ 𝒟 (θ one l) g J - value Δ 𝒟 (θ one l) g I = M * (Δ.φ 𝒟 g J - Δ.φ 𝒟 g I - l * exc g J I) := by
  simp only [value, θ, excess_eq_sub_of_le (a.bot_le fits.fine) k]; ring

theorem both_sub (a : 𝒟.Def g I) (k : I ≤ J) : value Δ 𝒟 (w.both κ) g J - value Δ 𝒟 (w.both κ) g I =
    value Δ 𝒟 w g J - value Δ 𝒟 w g I + exc (g + Dir.two.by 1) (𝒟.span (Dir.two.by 1) J) (𝒟.span (Dir.two.by 1) I) - κ * exc g J I := by
  simp only [value, Weight.both, excess_eq_sub_of_le (a.bot_le fits.fine) k, ← 𝒟.grow_sub k]; ring

namespace Taut

theorem of {I J : Δ.At 𝒟 g} (t : Tight w I J e) : Taut Δ 𝒟 w g I.1 J.1 e := ⟨I.2, J.2, t.le, fun N n a b => t.least.le (Y := ⟨N, n⟩) a b, t.top⟩

theorem of_isTight (one : 1 ≤ M) (t : Δ.IsTight 𝒟 l g I J (e / M)) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (k : I ≤ J) : Taut Δ 𝒟 (θ one l) g I J e :=
  have p : 0 < M := by linarith
  have eq := mul_div_cancel₀ e p.ne'
  ⟨a, b, k, fun N n x y => by linarith [value_sub (Δ := Δ) (one := one) (l := l) a x, mul_le_mul_of_nonneg_left (t.least n x y) p.le],
    by linarith [value_sub (Δ := Δ) (one := one) (l := l) a k, mul_le_mul_of_nonneg_left t.top p.le]⟩

theorem tight (t : Taut Δ 𝒟 w g I J e) : Tight (L := Δ.At 𝒟 g) w ⟨I, t.left⟩ ⟨J, t.right⟩ e := ⟨⟨le_rfl, t.le, fun N => t.least N.2⟩, t.top⟩
theorem nonneg (t : Taut Δ 𝒟 w g I J e) : 0 ≤ e := t.tight.least.nonneg
theorem mono (t : Taut Δ 𝒟 w g I J e) (l : e ≤ e') : Taut Δ 𝒟 w g I J e' := .of (t.tight.mono l)

theorem congr (t : Taut Δ 𝒟 w g I J e) (a : 𝒟.Def g I') (b : 𝒟.Def g J') (l : I' ≤ J') (i : Same g I I') (j : Same g J J') : Taut Δ 𝒟 w g I' J' e := by
  refine ⟨a, b, l, fun N n x y => ?_, by rw [← value_congr t.left a i.1 i.2, ← value_congr t.right b j.1 j.2]; exact t.top⟩
  have k := (n.inf t.right).sup t.left
  rw [← value_congr t.left a i.1 i.2, ← value_congr k n ((Sits.of_le inf_le_left).sup_le (i.1.mono le_rfl x))
    (((Sits.of_le le_rfl).inf j.2).mono (le_inf le_rfl y) le_sup_left)]
  exact t.least k le_sup_right (sup_le inf_le_right t.le)

theorem isTight (t : Taut Δ 𝒟 (θ one l) g I J e) : Δ.IsTight 𝒟 l g I J e :=
  have p : 0 < M := by linarith
  have k := mul_le_mul_of_nonneg_right one t.nonneg
  ⟨fun N n a b => le_of_mul_le_mul_left (by linarith [t.least n a b, value_sub (Δ := Δ) (one := one) (l := l) t.left a]) p,
    le_of_mul_le_mul_left (by linarith [t.top, value_sub (Δ := Δ) (one := one) (l := l) t.left t.le]) p⟩

theorem lasts (t : Taut Δ 𝒟 (θ one l) g I J e) (big : 1 + Δ.C₁ * Δ.ε ≤ 3 * (d + 1) * l) (small : μ ≤ (3 * (d + 1) : ℝ)⁻¹) : 𝒟.Lasts .one μ g I J e := fun N n a b => by
  have h := t.isTight.least n a b
  have p := mul_nonneg Δ.C₁_pos.le Δ.pos
  have k : (1 + Δ.C₁ * Δ.ε) * μ ≤ l := (mul_le_mul_of_nonneg_left small (by positivity)).trans ((mul_inv_le_iff₀' (by positivity)).2 big)
  rw [← 𝒟.grow_sub a]
  simp only [Deform.φ] at h
  exact le_of_mul_le_mul_left (a := 1 + Δ.C₁ * Δ.ε) (by
    linarith [mul_le_mul_of_nonneg_left (Δ.rank_sub t.left n a).2 Δ.pos, mul_le_mul_of_nonneg_right k (excess_nonneg₃ g N I), mul_nonneg p t.nonneg]) (by positivity)

end Taut

end FormsAsCovers.Summit.Products.Lat.Flight
