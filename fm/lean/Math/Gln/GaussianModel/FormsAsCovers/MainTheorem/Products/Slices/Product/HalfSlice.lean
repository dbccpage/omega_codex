import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.NearlyIsomorphicPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.RowLattice

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W}
  {g o t : Point} {A B Y I J T : W.Part} {q R : ℕ} {e n : ℝ} {f : ℚ≥0} {τ : ι → Transport.Test H}

namespace Product

theorem compl_of (l : A ≤ B) (a : A ≤ I) (b : A ≤ J) (long : exc g I A + exc g J A ≤ exc g B A + 6 * e) (fills : exc g B (I ⊔ J) ≤ e) :
    gap g A (I ⊓ J) ≤ 8 * e ∧ gap g B (I ⊔ J) ≤ 8 * e := by
  rw [excess_eq_size_sub_size_of_le a, excess_eq_size_sub_size_of_le b, excess_eq_size_sub_size_of_le l] at long
  rw [gap, gap, excess_eq_zero_of_le (le_inf a b), excess_eq_size_sub_size_of_le (le_inf a b)]
  constructor <;> linarith [size_mod g I J, size_sub g B (I ⊔ J), excess_nonneg₃ g B (I ⊔ J), excess_nonneg₃ g (I ⊔ J) B, size_mono g (le_inf a b)]

variable [NeZero d] {b : Bridge 𝒟 R (Dir.fast.by (R * f))}

variable (b) in
structure Lengths (g : Point) (A B Y : W.Part) (e : ℝ) : Prop where
  ports (c : Bool) : exc g ((b.π c).map B ⊔ A) A + exc g ((b.π !c).map B ⊔ A) A ≤ exc g B A + 6 * e
  half (c : Bool) : exc g ((b.π c).map B ⊔ A) A + exc g Y A ≤ exc g B A + 6 * e
  moved : exc (g + Dir.fast.by (R * f)) (b.moved Y) (b.x.endo.map Y ⊔ 𝒟.bot) ≤ 5 * e
  fills : letI t := Dir.fast.by (R * f); exc (g + t + t) (𝒟.span t (b.moved B)) (𝒟.span t (b.moved Y)) ≤ 4 * e

open Slices Row in
theorem lengths_at {Δ : Deform F} [Δ.Fits 𝒟] {A B Y : Δ.At 𝒟 g} (a : Held b g T A.1 e e) (h : Held b g T B.1 e e) (l : A.1 ≤ B.1) (low : A.1 ≤ Y.1)
    (up : Y.1 ≤ b.roof ⊓ B.1 ⊔ A.1) (loss : ∀ c, exc g ((b.π c).map B.1) ((b.π c).map Y.1 ⊔ 𝒟.bot) ≤ e) : Lengths b g A.1 B.1 Y.1 e := by
  have r := roofed a h (le_iff.2 l)
  have z := r.nonneg
  have y : Y ≤ (⟨_, a.respects.isDef⟩ ⊓ B ⊔ A : Δ.At 𝒟 g) := le_iff.2 up
  have lost c : ex ((proj b A.2.has c).map B) ((proj b A.2.has c).map Y) ≤ e := by
    simp only [ex_val, proj, val_map]; exact (excess_sup_left_le ..).trans (add_le_of_le_of_nonpos (loss c) (excess_eq_zero_of_le le_sup_right _).le)
  have port c : exc g ((b.π c).map B.1 ⊔ A.1) A.1 ≤ ex ((proj b A.2.has c).map B) ((proj b A.2.has c).map A) + e := by
    refine le_trans ?_ ((ex_trans ..).trans (add_le_add le_rfl (r.port c).1))
    simp only [ex_val, proj, val_map, excess_sup_self₂]; exact excess_mono₂ le_sup_left le_rfl g
  have whole := (ex_val B A).symm.trans (ex_of_ge (le_iff.2 l))
  refine ⟨fun c => by linarith [port c, port !c, (abs_le.1 (r.ports c)).2], fun c => ?_, ?_, ?_⟩
  · linarith [port c, (abs_le.1 (r.ports c)).2, r.len_le !c, (ex_val Y A).ge.trans ((ex_mono y le_rfl).trans_eq (ex_of_ge le_sup_right))]
  · have := (ex_mono (r.mono y) le_rfl).trans (r.moved_le true (le_iff.2 low) y)
    rw [ex_val] at this; exact this.trans (by linarith [lost true])
  · have := Slices.fills (Y := Y) h rfl lost
    rw [ex_val] at this; exact this.trans (by linarith)

theorem lengths {U : Setup F} (s : 𝒟.Suits U q) (x : 𝒟.Def g A) (y : 𝒟.Def g B) (z : 𝒟.Def g Y) : Slices.Held b g T A e e → Slices.Held b g T B e e → A ≤ B → A ≤ Y →
    Y ≤ b.roof ⊓ B ⊔ A → (∀ c, exc g ((b.π c).map B) ((b.π c).map Y ⊔ 𝒟.bot) ≤ e) → Lengths b g A B Y e :=
  let Δ : Deform F := ⟨{ U with A := 0 }, 0, ⟨⟨U.plain _ nofun nofun, U.plain _ nofun nofun⟩, le_rfl, .of_forall fun _ _ _ ε p => .of_forall fun _ _ _ m _ h => by
    have : 0 ≤ m := by simpa using (Transport.gauge_nonneg (p := zero_le_one) ..).trans (h 1 (by simp))
    simpa [Transport.value] using mul_nonneg p.le this⟩, 0, le_rfl, by simp⟩
  have : Δ.Fits 𝒟 := ⟨s.fine, s.reg _ (.head _)⟩
  lengths_at (Δ := Δ) (A := ⟨A, x⟩) (B := ⟨B, y⟩) (Y := ⟨Y, z⟩)

namespace Lengths

omit [NeZero d]
variable (k : Lengths b g A B Y e) (a : Slices.Held b g T A e e)
include k

theorem compl (l : A ≤ B) (c) : letI P c := (b.π c).map B ⊔ A; gap g A (P c ⊓ P !c) ≤ 8 * e ∧ gap g B (P c ⊔ P !c) ≤ 8 * e :=
  compl_of l le_sup_right le_sup_right (k.ports c) ((excess_eq_zero_of_le ((b.split c B).trans (sup_le_sup le_sup_left le_sup_left)) g).trans_le
    (by linarith [(excess_nonneg₃ ..).trans k.moved]))

theorem graph (l : A ≤ B) (low : A ≤ Y) (base : 𝒟.bot ≤ Y) (up : Y ≤ B) (c) (loss : exc g ((b.π !c).map B) ((b.π !c).map Y ⊔ 𝒟.bot) ≤ e) :
    letI P := (b.π c).map B ⊔ A; gap g A (P ⊓ Y) ≤ 8 * e ∧ gap g B (P ⊔ Y) ≤ 8 * e := by
  refine compl_of l le_sup_right low (k.half c) ((excess_mono₂ (b.split c B) le_rfl g).trans ((excess_sup_left_le ..).trans
    (add_le_of_nonpos_of_le (excess_eq_zero_of_le (le_sup_of_le_left le_sup_left) g).le ((excess_mono₂ le_rfl (sup_le ((b.other _ Y).trans ?_) (le_sup_of_le_right base)) g).trans loss))))
  rw [Bool.not_not]; exact sup_le le_sup_right (le_sup_of_le_left (le_sup_of_le_left ((b.π c).gc.monotone_l up)))

end Lengths

section
omit [NeZero d]
variable (a : Slices.Held b g T A e e)
include a

theorem gap_twist (x : W.Scalar t) {v} (eq : t = Dir.fast.by v) (l : v ≤ 4 * R * f) (unit : x.IsFixed) :
    gap (g + t) (𝒟.span t A) (x.endo.map A ⊔ 𝒟.bot) ≤ e ∧ exc g (T ⊓ x.endo.comap (𝒟.span t A)) A ≤ e := by
  subst eq; exact ⟨add_le_of_le_of_nonpos (a.steady.onto x l unit) (excess_eq_zero_of_le (sup_le_sup_right (map_le_span x A) _) _).le, a.steady.into x l unit⟩

omit a in
theorem gap_join {x y z} (a : exc g I T ≤ x) (b : exc g T I ≤ y) (c : gap g J A ≤ z) (l : A ≤ T) : gap g (I ⊔ J) T ≤ x + z + y :=
  add_le_add ((excess_sup_left_le ..).trans (add_le_add a ((excess_mono₂ le_rfl l g).trans ((excess_le_gap₂ ..).trans c)))) ((excess_mono₂ le_rfl le_sup_left g).trans b)

end

def Like {W' : Stage F} (𝒟 : Family W) (𝒟' : Family W') (q : ℕ) (g g' : Point) (I : W.Part) (J : W'.Part) (y : ℝ) : Prop := J.spanIrregularity q g' ≤ 4 * y ∧
  ∀ ⦃τ n⦄, F.Bounds (grid q 1 1 1) τ n → |J.test τ q g' - 𝒟'.bot.test τ q g' - (I.test τ q g - 𝒟.bot.test τ q g)| ≤ F.cost (grid q 1 1 1) * n * (20 * y)

end Product

open Product

variable [NeZero d]

structure Bridge.Halves (b : Bridge 𝒟 R (Dir.fast.by (R * f))) (g : Point) (q : ℕ) (A B Y : W.Part) (e : ℝ) : Prop where
  left : 𝒟.HasSmallQuotientKernels g q A e e
  right : 𝒟.HasSmallQuotientKernels g q B e e
  le : A ≤ B
  isDef : 𝒟.Def g Y
  lower : A ≤ Y
  upper : Y ≤ b.roof ⊓ B ⊔ A
  held : OnGrid q fun o => ∃ T, ∀ I ∈ [𝒟.bot, A, B], Slices.Held b (g + o) T (𝒟.span o I) e e
  loss : OnGrid q fun o => ∀ c, exc (g + o) ((b.π c).map (𝒟.span o B)) ((b.π c).map (𝒟.span o Y) ⊔ 𝒟.bot) ≤ e

namespace Bridge.Halves

variable {b : Bridge 𝒟 R (Dir.fast.by (R * f))} (h : b.Halves g q A B Y e) {U : Setup F} (s : 𝒟.Suits U q) (one : 1 ≤ g .slow) {y : ℝ} (big : U.gridKernelConstant q * e + F.gridErrorConstant q * (8 * e) ≤ y)
include h

omit [NeZero d] in
theorem nonneg : 0 ≤ e := (𝒟.kernel_nonneg ..).trans (h.left.second 0 q.zero_le)

include s

theorem lengths : OnGrid q fun o => Lengths b (g + o) (𝒟.span o A) (𝒟.span o B) (𝒟.span o Y) e := fun i li j lj => by
  obtain ⟨T, held⟩ := h.held i li j lj
  have z := grid_flat q i j
  refine Product.lengths s (h.left.isDef.span s.fine z) (h.right.isDef.span s.fine z) (h.isDef.span s.fine z) (held A (by simp)) (held B (by simp)) (𝒟.span_mono _ h.le)
    (𝒟.span_mono _ h.lower) ((𝒟.span_mono _ h.upper).trans ?_) (h.loss i li j lj)
  rw [𝒟.span_sup]; exact sup_le_sup_right (le_inf (sup_le ((span_le ..).trans inf_le_left) le_sup_right) (𝒟.span_mono _ inf_le_right)) _

include one big

theorem flaws : A.spanIrregularity q g + B.spanIrregularity q g + 2 * (F.gridErrorConstant q * (8 * e)) ≤ 2 * y ∧ F.gridErrorConstant q * (8 * e) ∈ Set.Icc 0 y := by
  have := h.nonneg; have := F.gridErrorConstant_nonneg q
  exact ⟨by linarith [s.defect_le_of_isShut one h.left, s.defect_le_of_isShut one h.right], by positivity, by linarith [mul_nonneg (U.gridKernelConstant_nonneg q) h.nonneg]⟩

theorem half : Y.spanIrregularity q g ≤ 2 * y ∧ ∀ ⦃τ n⦄, F.Bounds (grid q 1 1 1) τ n → |2 * Y.test τ q g - A.test τ q g - B.test τ q g| ≤ F.cost (grid q 1 1 1) * n * (12 * y) := by
  have port c : 𝒟.Def g ((b.π c).map B ⊔ A) := by simpa only [add_zero] using h.right.isDef.map_sup s.fine rfl (b.op_π c) ((add_zero g).symm ▸ h.left.isDef)
  have first := Pairs.of_compl s.fine s.wide one ⟨h.left.isDef, port true, port !true, h.right.isDef⟩ fun i li j lj => by
    simpa only [s.fine.span_map_sup (b.op_π _)] using (h.lengths s i li j lj).compl (𝒟.span_mono _ h.le) true
  have second c := Pairs.of_compl s.fine s.wide one ⟨h.left.isDef, port c, h.isDef, h.right.isDef⟩ fun i li j lj => by
    simpa only [s.fine.span_map_sup (b.op_π _)] using (h.lengths s i li j lj).graph (𝒟.span_mono _ h.le) (𝒟.span_mono _ h.lower) le_sup_right
      (𝒟.span_mono _ (h.upper.trans (sup_le inf_le_right h.le))) c (h.loss i li j lj _)
  have sum := (h.flaws s one big).1
  refine ⟨by linarith [(second true).spanIrregularity_add_le_of_pairs, Part.spanIrregularity_nonneg (s.fine.plain (port true)) q], fun τ n bounds => ?_⟩
  have key {I J} (p : Pairs 𝒟 q (Scalar.one W).endo g A I J B (8 * e)) := abs_le.1 (p.test_le bounds (y := 4 * y) (by rw [add_zero]; linarith [p.spanIrregularity_add_le_of_pairs]))
  simp only [add_zero] at key
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (key first) (And.intro (key (second true)) (key (second !true)))
  rw [abs_le]; constructor <;> linarith

theorem like (x : W.Scalar t) {v} (eq : t = Dir.fast.by v) (l : v ≤ 4 * R * f) (unit : x.IsFixed) (a : 𝒟.Def g I) (c : 𝒟.Def (g + t) J) (le : I ≤ B)
    (small : I.spanIrregularity q g ≤ 2 * y) (near : OnGrid q fun o => gap (g + o + t) (𝒟.span o J) (x.endo.map (𝒟.span o I) ⊔ 𝒟.bot) ≤ 8 * e) : Like 𝒟 𝒟 q g (g + t) I J y := by
  have p : Pairs 𝒟 q x.endo g 𝒟.bot I 𝒟.bot J (8 * e) := by
    refine ⟨s.fine, s.wide, one, by rw [eq]; rfl, ⟨.bot a.has, a, .bot c.has, c⟩, fun i li j lj => ?_, by simpa only [𝒟.span_bot, add_right_comm g t] using near⟩
    obtain ⟨T, held⟩ := h.held i li j lj
    have := ((((held B (by simp)).sits.mono (𝒟.span_mono _ le) le_rfl).inf (.of_le le_rfl)).excess_le_excess₂ (.of_le le_rfl)).trans (gap_twist (held _ (.head _)) x eq l unit).2
    simp only [𝒟.span_bot] at this ⊢
    exact add_le_of_nonpos_of_le (excess_eq_zero_of_le (le_inf le_sup_right (x.endo.gc.le_u (x.map_le _))) _).le (by linarith [h.nonneg])
  obtain ⟨-, _, _⟩ := h.flaws s one big
  have := s.spanIrregularity_bot one a.has; have := s.spanIrregularity_bot (le_add_right one) c.has; have := p.irregularity_extension_le rfl
  exact ⟨by linarith, fun _ _ bounds => p.test_le bounds (by linarith)⟩

theorem likes : letI t := Dir.fast.by (R * f); letI Z := b.moved Y ⊔ 𝒟.span t A; Like 𝒟 𝒟 q g (g + t) A (𝒟.span t A) y ∧ Like 𝒟 𝒟 q g (g + t) Y Z y ∧
    Like 𝒟 𝒟 q g (g + t + t) A (𝒟.span t (𝒟.span t A)) y ∧ Like 𝒟 𝒟 q g (g + t + t) B (𝒟.span t Z) y := by
  have a := h.left.isDef.span (e := Dir.fast.by (R * f)) s.fine rfl
  have z := (Slices.moved_def b h.isDef).sup a
  have l₁ : (R * f : ℚ≥0) ≤ 4 * R * f := by rw [mul_assoc]; exact le_mul_of_one_le_left' (by norm_num)
  have l₂ : (R * f + R * f : ℚ≥0) ≤ 4 * R * f := by rw [mul_assoc, ← two_mul]; gcongr; norm_num
  have l₃ : (R * f : ℚ≥0) ≤ 3 * R * f := by rw [mul_assoc]; exact le_mul_of_one_le_left' (by norm_num)
  have unit := b.fixed.mul b.fixed
  have twice := Slices.by_add .fast (R * f) (R * f)
  have later {I} (k : 𝒟.Def (g + Dir.fast.by (R * f)) I) := add_assoc g _ _ ▸ k.span (e := Dir.fast.by (R * f)) s.fine rfl
  obtain ⟨_, _, _⟩ := h.flaws s one big
  have := Part.spanIrregularity_nonneg (s.fine.plain h.left.isDef) q; have := Part.spanIrregularity_nonneg (s.fine.plain h.right.isDef) q; have := h.nonneg
  have base {g A T} (k : Slices.Held b g T A e e) (a : 𝒟.Def g A) := (gap_congr (add_assoc g _ _ ▸ gap_spans a s.fine _ _) gap_self).ge.trans (gap_twist k _ twice l₂ unit).1
  rw [add_assoc]
  refine ⟨h.like s one big b.x rfl l₁ b.fixed h.left.isDef a h.le (by linarith) ?_,
    h.like s one big b.x rfl l₁ b.fixed h.isDef z (h.upper.trans (sup_le inf_le_right h.le)) (h.half s one big).1 ?_,
    h.like s one big _ twice l₂ unit h.left.isDef (later a) h.le (by linarith) ?_, h.like s one big _ twice l₂ unit h.right.isDef (later z) le_rfl (by linarith) ?_⟩
  all_goals
    intro i li j lj
    obtain ⟨T, held⟩ := h.held i li j lj
    have k := h.lengths s i li j lj
    have low := held A (.tail _ (.head _))
    simp only [𝒟.span_sup (grid q i j 0), 𝒟.span_swap (grid q i j 0) (Dir.fast.by (R * f)), Slices.span_moved b s.fine (grid q i j 0)] at k ⊢
  · linarith [(gap_twist low b.x rfl l₁ b.fixed).1]
  · exact (gap_join k.moved (excess_eq_zero_of_le (Slices.first_le b _) _).le (gap_twist low b.x rfl l₁ b.fixed).1
      (sup_le_sup_right (b.x.endo.gc.monotone_l (𝒟.span_mono _ h.lower)) _)).trans (by linarith)
  · linarith [base low (h.left.isDef.span s.fine (grid_flat ..))]
  · have fills := k.fills
    rw [add_assoc] at fills; rw [𝒟.span_sup]
    refine (gap_join ((excess_mono₂ (𝒟.span_mono _ ?_) le_rfl _).trans ((held B (by simp)).onto _ twice l₃ unit)) ((excess_mono₂ (sup_le_sup_right ?_ _) le_rfl _).trans fills)
      (base low (h.left.isDef.span s.fine (grid_flat ..))) (sup_le_sup_right ((Endo.gc _).monotone_l (𝒟.span_mono _ h.le)) _)).trans (by linarith)
    · exact sup_le_sup_right (iSup_mono fun _ => (Endo.gc _).monotone_l (𝒟.span_mono _ (h.upper.trans (sup_le inf_le_right h.le)))) _
    · rw [Scalar.map_mul]; exact (map_le_span ..).trans (span_mono _ (le_sup_left.trans (Slices.first_le b _)))

end Bridge.Halves

end FormsAsCovers.Summit.Products.Lat
