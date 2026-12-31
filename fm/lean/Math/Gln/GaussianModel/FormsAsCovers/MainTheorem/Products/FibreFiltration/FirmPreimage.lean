import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.QuotientOfSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

structure Power (Λ r : ℝ) (n : ℕ) (x : ℝ) : Prop where
  big : 20 ≤ Λ
  nonneg : 0 ≤ r
  le : x ≤ Λ ^ n * r

namespace Power

variable {Λ r s x y c : ℝ} {n m : ℕ} (h : Power Λ r n x)
include h

theorem of_le (l : y ≤ x) : Power Λ r n y := { h with le := l.trans h.le }

theorem mono (l : n ≤ m := by decide) : Power Λ r m x := { h with le := by have := h.nonneg; grw [h.le]; gcongr; linarith [h.big] }

theorem mul (l : c ≤ Λ) (p : 0 ≤ c := by positivity) : Power Λ r (n + 1) (c * x) :=
  { h with le := by have := h.nonneg; have := p.trans l; grw [h.le, l, pow_succ', mul_assoc] }

theorem add (k : Power Λ r m y) : Power Λ r (max n m + 1) (x + y) :=
  (mul (c := 2) ⟨h.big, h.nonneg, le_rfl⟩ (by linarith [h.big])).of_le (by linarith [(h.mono (le_max_left n m)).le, (k.mono (le_max_right n m)).le])

theorem trans (k : Power Λ s m r) : Power Λ s (n + m) x := { k with le := by have : 0 ≤ Λ := (by linarith [h.big]); grw [h.le, k.le, pow_add, mul_assoc] }

theorem sum {κ : Type} {t : Finset κ} {f : κ → ℝ} (l : #t ≤ Λ) (k : ∀ i ∈ t, Power Λ r m (f i)) : Power Λ r (m + 1) (∑ i ∈ t, f i) :=
  (mul ⟨h.big, h.nonneg, le_rfl⟩ l).of_le (by simpa using sum_le_card_nsmul t f _ (k · · |>.le))

end Power

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g e o : Point}
  {I J S : W.Part} {A N V : W.Sub} {r Λ : ℝ} {u : W.Endo e} {𝒟 : Family W} {q a b : ℕ} {U : Setup F} {τ : ι → Transport.Test H}

abbrev tick (i : Dir) (q a : ℕ) : Point := i.by (a / q)

theorem tick_le (l : a ≤ q) : (a / q : ℚ≥0) ≤ 1 := div_le_one_of_le₀ (mod_cast l) (by simp)

theorem tick_add (i q a b) (j : ℕ) : tick i q a + j • tick i q b = tick i q (a + j * b) := by
  ext1 k; by_cases h : k = i <;> simp [h]; ring

theorem grid_flat (q a s) : grid q a 0 s = tick .one q a + tick .slow q s := by simp [grid]

theorem mem_box {m c : ℕ} (h : o ∈ Fintype.piFinset fun i => (range (m + 1)).image fun j : ℕ => j * grid q 1 c 1 i) : ∃ a ≤ m, ∃ b ≤ m, ∃ s ≤ m, grid q a (b * c) s = o := by
  choose j l e using fun i => mem_image.1 (Fintype.mem_piFinset.1 h i)
  simp only [mem_range_succ_iff] at l
  refine ⟨_, l .one, _, l .two, _, l .slow, funext fun i => ?_⟩
  rw [← e]; cases i <;> simp [grid] <;> ring

structure Scale (U : Setup F) (q : ℕ) (Λ : ℝ) : Prop where
  window : U.w = grid q 1 0 1
  wide : 2 * F.centre (grid q 1 0 1) + F.span (grid q 1 0 1) < q
  dim : 20 * (d + 1) ≤ Λ
  reg : 4 * |U.C 1| ≤ Λ
  fault : ∀ t ∈ Iic q, |U.D F.r₁ 1 (t / q)| * (F.r₁ + 5) + 2 ^ (F.r₁ + 3) ≤ Λ
  box : #(F.box U.w) ≤ Λ
  wideBox : #(F.wideBox U.w) ≤ Λ
  cost : F.cost U.w ≤ Λ
  norm : F.cost U.w * U.A ≤ Λ
  flaw : U.flawCostConstant ≤ Λ
  shift : U.C₀ ≤ Λ

theorem eventually_scale (window : U.w = grid q 1 0 1) (wide : 2 * F.centre (grid q 1 0 1) + F.span (grid q 1 0 1) < q) : ∀ᶠ Λ in atTop, Scale U q Λ := by
  have h (x : ℝ) := eventually_ge_atTop x
  exact ((h _).and <| (h _).and <| ((eventually_all_finset _).2 fun _ _ => h _).and <| (h _).and <| (h _).and <| (h _).and <| (h _).and <| (h _).and (h _)).mono
    fun _ k => ⟨window, wide, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2⟩

def Regular (q : ℕ) (g : Point) (V : W.Sub) (r : ℝ) : Prop :=
  ∀ a, ∀ t > 0, a + (F.r₁ + 1) * t ≤ q → ∀ s ≤ q, fault (W.vertex F.first (t / q)) (g + grid q a 0 s) V ⊤ ≤ r

structure Shadow (𝒟 : Family W) (q : ℕ) (g : Point) (u : W.Endo e) (N : W.Sub) (I J : W.Part) (r : ℝ) : Prop where
  pos : 0 < r
  one : 1 ≤ g .slow
  left : 𝒟.Def (g + e) I ∧ 𝒟.NoLowSlopeAbove (g + e) I r
  right : 𝒟.Def (g + e) J ∧ 𝒟.NoLowSlopeAbove (g + e) J r
  le : I ≤ J
  rows : ∀ a ≤ q, Matches (g + tick .one q a) u N (𝒟.span (tick .one q a) I) (𝒟.span (tick .one q a) J) r

omit [NeZero d] in
theorem Shadow.first (h : Shadow 𝒟 q g u N I J r) (fine : 𝒟.IsFine) : Matches g u N I J r := by
  simpa [tick, h.left.1.span_zero fine, h.right.1.span_zero fine] using h.rows 0 q.zero_le

omit [NeZero d] in
theorem Shadow.mono {r'} (h : Shadow 𝒟 q g u N I J r) (l : r ≤ r') : Shadow 𝒟 q g u N I J r' :=
  ⟨h.pos.trans_le l, h.one, h.left.imp_right (·.mono l), h.right.imp_right (·.mono l), h.le, (h.rows · · |>.mono l)⟩

theorem Shadow.regular [fits : U.Fits 𝒟] (h : Shadow 𝒟 q g u N I J r) (big : 20 ≤ Λ) (q0 : 0 < q) (reg : 4 * |U.C 1| ≤ Λ)
    (costs : ∀ t ∈ Iic q, |U.D F.r₁ 1 (t / q)| * (F.r₁ + 5) + 2 ^ (F.r₁ + 3) ≤ Λ) : Regular q g N (Λ ^ 2 * r) := fun a t p l s k => by
  obtain ⟨R⟩ := fits.reg.reg one_pos le_rfl
  have slow := (tick_le k).trans h.one
  have r0 := h.pos
  have cast (j : ℕ) : (a / q + j * (t / q) : ℚ≥0) = ↑(a + j * t) / q := by push_cast; ring
  have later {I} (k : 𝒟.Def (g + e) I) := add_right_comm g e _ ▸ fits.fine.slow (s / q) k
  have lack {I} (k : 𝒟.Def (g + e) I ∧ 𝒟.NoLowSlopeAbove (g + e) I r) : 𝒟.kernel (g + tick .slow q s + e) (Dir.one.by 1) I ⊤ ≤ 2 * r := by
    grw [add_right_comm, k.1.kernel_slow (.top k.1.has) fits.fine rfl, ratio_le (g := g + e) (le_add_right slow) (𝒟.kernel_nonneg ..), ← k.2.lack_le fits.fine k.1]
  rw [grid_flat, ← add_assoc, add_right_comm, sq, mul_assoc]
  refine (fault_source (u := u) R fits.fine (later h.left.1) (later h.right.1) h.le (by positivity) (by exact_mod_cast (cast _).trans_le (tick_le l)) (r := Λ * r)
    (by positivity) fun j m => ?_).trans (mul_le_mul_of_nonneg_right (costs t (mem_Iic.2 (by nlinarith))) (by positivity))
  have n : a + j * t ≤ q := by grw [m, l]
  rw [cast]; refine ⟨add_right_comm g _ (tick .slow q s) ▸ ((h.rows _ n).matches_add_slow (le_add_right slow)).mono (by nlinarith), ?_⟩
  grw [R.irr_le (later h.left.1) (later h.right.1) h.le (tick_le n), lack h.left, lack h.right, ← reg]; linarith

namespace Scale

variable (sc : Scale U q Λ)
include sc

theorem big : 20 ≤ Λ := by linarith [sc.dim, d.cast_nonneg (α := ℝ)]

theorem unit (p : 0 ≤ r) : Power Λ r 0 r := ⟨sc.big, p, by simp⟩

theorem power_one_of_le {x} (p : 0 ≤ r) (l : x ≤ 20 * r) : Power Λ r 1 x := ((sc.unit p).mul sc.big).of_le l

theorem last (i : Dir) : tick i q q = i.by 1 := by rw [tick, div_self (mod_cast sc.wide.ne_bot)]

theorem rows {p : Point → Prop} (h : ∀ a < q, ∀ s < q, p (tick .one q a + tick .slow q s)) : ∀ o ∈ F.wideBox U.w, p o := fun o m => by
  obtain ⟨a, l, b, -, s, k, rfl⟩ := mem_box (sc.window ▸ m)
  exact grid_flat q a s ▸ h a (l.trans_lt sc.wide) s (k.trans_lt sc.wide)

theorem irregularity_power_two_of_regular (lin : IsLinear g V) (h : Regular q g V r) (p : 0 ≤ r) : Power Λ r 2 (Stage.quotientIrregularity U.w g V) := by
  rw [lin.irregularity_eq_sum_of_isLinear]
  refine (sc.unit p).sum sc.box fun o m => (sc.unit p).sum (le_trans (mod_cast (card_le_univ _).trans (by simp)) sc.big) fun j k => (sc.unit p).of_le ?_
  obtain ⟨a, l, b, -, s, n, rfl⟩ := mem_box (sc.window ▸ m)
  have w := sc.wide; rw [Frame.span] at w
  replace k := (mem_filter.1 k).2
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [show U.w (F.axis 0).i = (1 : ℕ) / q by simp [sc.window, grid, Frame.axis]]
    exact h a 1 one_pos (by omega) s (by omega)
  exacts [(k (U.plain .two nofun nofun)).elim, (k (U.plain .fast nofun nofun)).elim, ((lin.add _).fault_slow _).trans_le p]

theorem close (b : F.Bounds U.w τ U.A) (lin : IsLinear g V) (h : Regular q g V r)
    (near : ∀ a ≤ q, ∀ s < q, gap (g + grid q a 0 s) ↓V ↓N ≤ r ∧ jump (g + grid q a 0 s) N ≤ r) : Power Λ r 4 (Stage.quotientIrregularity U.w g N) ∧
      Power Λ r 7 |test τ U.w g V - test τ U.w g N| ∧ ∀ a, ∀ t > 0, a + (F.r₁ + 1) * t ≤ q → Power Λ r 2 (Stage.fault (W.vertex F.first (t / q)) (g + grid q a 0 0) N ⊤) := by
  have p := (gap_nonneg ..).trans (near 0 q.zero_le 0 sc.wide.pos).1
  have one := sc.unit p
  simp only [grid_flat] at near
  have x : Power Λ r 1 (apart U.w g V N) := one.sum sc.wideBox (sc.rows fun a l s k => one.of_le (near a l.le s k).1)
  have y := (((sc.irregularity_power_two_of_regular lin h p).add (x.mul sc.cost)).add (one.sum sc.wideBox (sc.rows fun a l s k => one.of_le (near a l.le s k).2))).of_le (quotientIrregularity_le_add_apart_add_jump U.w g V N)
  have := b.nonneg
  refine ⟨y, ((((sc.irregularity_power_two_of_regular lin h p).add y).add x).mul sc.norm).of_le (b.near ..), fun a t k l => ?_⟩
  refine (one.add (one.mul (sc.fault t (mem_Iic.2 (by nlinarith))))).of_le (((isIrregularityMeasure_koszul F.first _).le_add (N := V) (r := r) fun T => ?_).trans
    (add_le_add (h a t k l 0 q.zero_le) ?_))
  · rw [grid_flat, add_assoc, add_right_comm, tick_add]
    exact (near _ (by grw [T.card_le_univ, Fintype.card_fin, l]) 0 sc.wide.pos).1
  · rw [← mul_assoc]; gcongr; refine le_add_of_nonneg_of_le (by positivity) ?_
    simp [pow_succ]

variable [fits : U.Fits 𝒟]

theorem regular (h : Shadow 𝒟 q g u N I J r) : Regular q g N (Λ ^ 2 * r) := h.regular sc.big sc.wide.pos sc.reg sc.fault

theorem exists_module (b : F.Bounds U.w τ U.A) (h : 𝒟.Def g I ∧ 𝒟.NoLowSlopeAbove g I r) (slow : 1 ≤ g .slow) (p : 0 < r) : ∃ A, IsLinear g A ∧
    (∀ a ≤ q, ∀ s ≤ q, gap (g + tick .one q a + tick .slow q s) ↓A (𝒟.span (tick .one q a) I) ≤ 2 * r) ∧
      Power Λ r 4 (Stage.quotientIrregularity U.w g A) ∧ Power Λ r 7 |U.test τ g I - test τ U.w g A| := by
  obtain ⟨A, lin, near⟩ := exists_spans fits.fine h.1 (F.wideBox U.w ∪ (Iic q).image (tick .one q)) p
  simp only [forall_mem_union, forall_mem_image, mem_Iic] at near
  obtain ⟨N, a⟩ := exists_approx (fits.fine.plain h.1)
  obtain ⟨k, x, y⟩ := ((U.under_koszulLength_of_definable h.1 slow a r p).and ((eventually_all_finset (F.wideBox U.w)).2 fun o _ => (a.tends o).eventually_le_const p)).exists
  have one := sc.unit p.le
  have lack := (one.of_le (h.2.lack_le fits.fine h.1)).mul sc.flaw U.flawCostConstant_nonneg
  have z : Power Λ r 2 (apart U.w g (N k) A) := one.sum sc.wideBox fun o m => (one.add one).of_le (by grw [gap_trans _ _ (span o I), y o m, gap_comm, (near.1 o m).2])
  have f : Power Λ r 4 (Stage.quotientIrregularity U.w g A) := (((lack.add one).of_le x).add (z.mul sc.cost)).of_le (by simpa [lin.jump] using quotientIrregularity_le_add_apart_add_jump U.w g (N k) A)
  have := b.nonneg
  refine ⟨A, lin, fun a l s k => ?_, f, ((((lack.add f).add (one.sum sc.wideBox fun o m => one.of_le (by rw [gap_comm]; exact (near.1 o m).2))).mul sc.norm).of_le
    (U.abs_test_sub b h.1 slow A))⟩
  grw [(lin.add _).gap_part (fits.fine.plain (h.1.span fits.fine rfl)) (le_add_right ((tick_le k).trans slow)), (near.2 l).1]

theorem label (b : F.Bounds U.w τ U.A) (h : Shadow 𝒟 q g u N I J r) (k : Shadow 𝒟 q g u V S J r) (l : N ≤ V) (m : I ≤ S) :
    Power Λ r 12 |test τ U.w g V - test τ U.w g N - (U.test τ (g + e) S - U.test τ (g + e) I)| := by
  obtain ⟨A, a, a₁, a₂, a₃⟩ := sc.exists_module b h.left (le_add_right h.one) h.pos
  obtain ⟨B, c, c₁, c₂, c₃⟩ := sc.exists_module b k.left (le_add_right h.one) h.pos
  have n := (h.first fits.fine).linear; have v := (k.first fits.fine).linear; have r0 := h.pos.le; have := b.nonneg
  have f {N I} (h : Shadow 𝒟 q g u N I J r) := (sc.irregularity_power_two_of_regular (h.first fits.fine).linear (sc.regular h) (by positivity)).trans ⟨sc.big, r0, le_rfl⟩
  have key : ∀ o ∈ F.wideBox U.w, Power Λ r 3 (gap (g + o) ↓N ↓(V ⊓ u.pull A) + gap (g + e + o) ↓B ↓(u.push V ⊔ A)) := sc.rows fun i p s t => by
    have slow : (s / q : ℚ≥0) ≤ (g + tick .one q i) .slow := le_add_right ((tick_le t.le).trans h.one)
    have x := (h.rows i p.le).matches_add_slow slow
    have y := x.gap_image ((k.rows i p.le).matches_add_slow slow) (𝒟.span_mono _ m)
    have z := x.gap_pull (a.add (tick .one q i + tick .slow q s)).cast
    simp only [← add_right_comm _ e] at y z
    simp only [← add_assoc]; refine (sc.power_one_of_le r0 ?_).add (sc.power_one_of_le (r := 2 * r) (by positivity) ?_ |>.trans (sc.power_one_of_le r0 (by linarith)))
    · have := excess_inf_right_le₂ (g + tick .one q i + tick .slow q s) ↓N ↓V ↓(u.pull A)
      rw [excess_eq_zero_of_le (down_mono l)] at this; rw [gap] at z
      grw [gap, principal_inf, this, excess_mono₂ (inf_le_right (a := ↓V) (b := ↓(u.pull A))) (le_refl ↓N)]; linarith [a₁ i p.le s t.le]
    · grw [gap_trans _ _ (𝒟.span (tick .one q i) S), c₁ i p.le s t.le, gap_comm, gap_trans _ _ (u.map ↓V ⊔ 𝒟.span (tick .one q i) I), y, principal_sup, gap_sup,
        a₁ i p.le s t.le, u.map_principal, gap_self]
      linarith
  have := b.map (U := N) (Z := V) (U' := A) (Z' := B) u n.pos fun o _ => ⟨n.tame o, v.tame o, a.tame o, c.tame o⟩
  rw [add_assoc _ (apart ..), apart, apart, ← sum_add_distrib] at this
  refine (((((((((f h).add (f k)).add a₂).add c₂).add (a₂.sum sc.wideBox key)).mul sc.norm).of_le this).add (a₃.add c₃)).of_le ?_).mono
  grind

end Scale

end FormsAsCovers.Summit.Products.Steps
