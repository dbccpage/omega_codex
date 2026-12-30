import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.ShiftedFunctionals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.NearlyIsomorphicPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Narrow
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage Products.Lat.Product
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {w g o : Point} {τ : ι → Transport.Test H} {A δ η : ℝ}
  {𝒟 : Family W} {I : W.Part} {N : ℕ → W.Sub} {c : Bounds d} {q n : ℕ} {e : ℝ}

variable (F c) in
def subspaceRegularityConstant : ℝ := 3 * 2 ^ (F.r₁ + F.r₂ + 1) * (((F.r₁ + F.r₂ : ℕ) + 2) * (|c.C 1| * (6 * (d + 1))))

theorem of_mem_box {m k : ℕ} (h : o ∈ Fintype.piFinset fun i => (range (m + 1)).image fun j : ℕ => j * grid q k 1 1 i) : ∃ a ≤ m, ∃ b ≤ m, ∃ s ≤ m, grid q (a * k) b s = o := by
  choose f l e using Frame.mem_grid.1 h
  exact ⟨_, l .one, _, l .two, _, l .slow, funext fun i => by rw [← e]; cases i <;> simp [grid, div_eq_mul_inv, mul_assoc]⟩

variable (𝒟 c) in
structure IsNice : Prop where
  fine : 𝒟.IsFine
  good : 𝒟.IsGood F.first c ∧ 𝒟.IsGood F.second c

theorem under_axis {x} (fine : 𝒟.IsFine) (good : 𝒟.IsGood x c) (size : x.r ≤ F.r₁ + F.r₂) (h : 𝒟.Def g I) (a : Approx g I N) {r t θ : ℚ≥0} (flat : o .slow = 0) (n : x.i.by 1 .slow = 0)
    (small : 𝒟.kernel (g + o) (x.i.by 1) (𝒟.span o I) ⊤ ≤ 3 * (d + 1) * e) (le : r ≤ g .slow) (p : 0 < θ) (l : t + (x.r + 1) * θ ≤ 1) {G} (row : g + Dir.slow.by r + o + x.i.by t = G) :
    Under (fun k => fault (W.vertex x θ) G (N k) ⊤) (subspaceRegularityConstant F c * e) := by
  obtain ⟨R⟩ := good.reg one_pos one_le_two
  have k := fine.slow r h
  subst row
  refine (under_fault R (k.span fine flat) (fun t => Tends.congr (by rw [add_assoc _ o]; exact a.tends_span h fine r _) (gap_spans k fine o t)) p l).mono (fun _ => le_rfl) ?_
  have := 𝒟.kernel_nonneg (g + Dir.slow.by r + o) (x.i.by 1) (𝒟.span o I) ⊤
  rw [abs_of_pos (by positivity)]
  simp only [subspaceRegularityConstant, mul_assoc]; gcongr 3 * (2 ^ (?_ + 1) * ((Nat.cast ?_ + 2) * (_ * ?_))); exact one_le_two
  rw [add_right_comm, (h.span fine flat).kernel_slow (.top (h.has.add o)) fine n]
  exact (Steps.ratio_le (le_add_right le) (𝒟.kernel_nonneg ..)).trans (by linarith)

theorem approx_bot (fine : 𝒟.IsFine) (has : 𝒟.Has g) : Approx g 𝒟.bot fun _ => 𝒟.base := by
  have := (Family.Def.bot has).isTame fine
  rw [Family.bot, Union.large_principal, frequently_pure] at this
  exact ⟨fun _ => this, fun _ e => (fine.plain (.bot (has.add e))).fault_slow fun _ => gap_eq_zero.2 ⟨.of_le le_rfl, .of_le le_rfl⟩,
    fun e => tendsto_const_nhds_iff.2 (gap_eq_zero.2 ⟨(fine.gen e has).le, .of_le (span_le ..)⟩)⟩

namespace IsNice

variable (s : IsNice 𝒟 c)
include s

theorem isShut_bot (has : 𝒟.Has g) (q) (z : 0 ≤ e) : 𝒟.HasSmallQuotientKernels g q 𝒟.bot e e := by
  have key {x} (m : 𝒟.IsGood x c) (o) : 𝒟.Lasts x.i (3 * (d + 1))⁻¹ (g + o) (𝒟.span o 𝒟.bot) ⊤ 0 := fun N n _ _ => by
    rw [𝒟.span_bot, 𝒟.span_bot, inv_mul_le_iff₀ (by positivity)]
    linarith [(m.slopes n).1, excess_nonneg₃ (g + o) N 𝒟.bot]
  refine .mono ⟨.bot has, fun _ _ => key s.good.1 _, fun a _ => nonpos_of_mul_nonpos_right (a := (3 * (d + 1) : ℝ)⁻¹) ?_ (by positivity)⟩ z z
  exact (key s.good.2 _).kernel_le s.fine (by simp) ((Family.Def.bot has).span s.fine (grid_flat q a 0)) (.top (has.add _)) le_top (by positivity)

variable (one : 1 ≤ g .slow) (a : Approx g I N)
include one a

theorem under_first (h : 𝒟.HasSmallQuotientKernels g q I e e) {b r} (lb : b ≤ q) (lr : r ≤ q) {Q j} (l : j + (F.r₁ + 1) ≤ Q) :
    Under (fun k => fault (W.vertex F.first (1 / Q)) (g + grid Q j 0 0 + grid q 0 b r) (N k) ⊤) (subspaceRegularityConstant F c * e) :=
  have : 0 < Q := by omega
  under_axis (t := j / Q) s.fine s.good.1 le_self_add h.isDef a (grid_flat q 0 b) (by simp) ((inv_mul_le_iff₀ (by positivity)).1 ((h.first b lb).kernel_le s.fine (by simp)
    (h.isDef.span s.fine (grid_flat ..)) (.top (h.isDef.has.add _)) le_top (by positivity))) ((Steps.tick_le lr).trans one) (by positivity)
    (le_of_eq_of_le (by push_cast; ring) (Steps.tick_le l)) (by simp [grid]; abel)

theorem under_irregularity_grid (h : 𝒟.HasSmallQuotientKernels g (n * q) I e e) (p : 0 < n) {k j} (wide : 2 * F.centre (grid q k 1 1) + F.span (grid q k 1 1) < q) (m : k = 0 ∧ j ≤ n * q ∨ k = 1 ∧ j = 0) :
    Under (fun i => quotientIrregularity (grid q k 1 1) (g + grid (n * q) j 0 0) (N i)) (#(F.box (grid q k 1 1)) * (4 * (subspaceRegularityConstant F c * e))) := by
  have z : 0 ≤ subspaceRegularityConstant F c * e := mul_nonneg (by unfold subspaceRegularityConstant; positivity) ((𝒟.kernel_nonneg ..).trans (h.second 0 (Nat.zero_le _)))
  have qp := wide.pos
  simp only [fun i => defect_eq_sum_fault_of_isTame fun o => add_assoc g (grid (n * q) j 0 0) o ▸ a.tame i _, sum_filter]
  refine (Under.sum fun o mem => Under.sum (c := fun _ => subspaceRegularityConstant F c * e) fun x _ => ?_).mono (fun _ => le_rfl) (by simp)
  obtain ⟨i, li, b, lb, r, lr, rfl⟩ := of_mem_box mem
  split_ifs with ne; swap; exact (Under.const 0).mono (fun _ => le_rfl) z
  have le := F.axis_le ne
  obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  · obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := m; simp [grid, Frame.axis] at ne
    change F.r₁ + 1 ≤ _ at le
    exact (s.under_first one a (h.coarse p) (b := b) (r := r) (by omega) (by omega) (Q := q) (j := i) (by omega)).mono (fun k =>
      (congrArg₂ (fun θ G => fault (W.vertex F.first θ) G (N k) ⊤) (by simp [grid, Frame.axis]) (by simp [grid, add_assoc])).le) le_rfl
  · change F.r₂ + 1 ≤ _ at le
    refine under_axis (r := r / q) (t := b / (2 * q)) s.fine s.good.2 le_add_self h.isDef a (grid_flat (n * q) (j + n * (i * k)) 0) (by simp)
      ((le_mul_of_one_le_left (𝒟.kernel_nonneg ..) (by linarith [d.cast_nonneg (α := ℝ)])).trans (mul_le_mul_of_nonneg_left (h.second _ ?_) (by positivity)))
      ((Steps.tick_le (by omega)).trans one) (pos_of_ne_zero ne) (le_of_eq_of_le ?_ (Steps.tick_le (a := b + (F.r₂ + 1)) (q := 2 * q) (by omega))) ?_
    · obtain ⟨rfl, l⟩ | ⟨rfl, rfl⟩ := m; exacts [l, by simpa using Nat.mul_le_mul_left n (show i ≤ q by omega)]
    · simp [grid, Frame.axis]; ring
    · funext x; cases x <;> simp [grid]; field_simp; ring
  · simp [grid, Frame.axis] at ne
  · rw [add_assoc]; exact (Under.const 0).mono (fun k => ((fault_top ..).trans (a.slow k _ _)).le) z

end IsNice

variable (F c) in
theorem exists_eventually_isEven_of_isShut (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (p : 0 < n) : ∃ C : ℝ, ∀ {W : Stage F} {𝒟 : Family W} {g I N e}, IsNice 𝒟 c → 1 ≤ g .slow → 0 < e →
    𝒟.HasSmallQuotientKernels g (n * q) I e e → Approx g I N → ∀ᶠ k in atTop, IsEven q (n * q) g (N k) (C * e) := by
  refine ⟨(4 * #(F.box (grid q 1 1 1)) + 4 * #(F.box (grid q 0 1 1)) + #(F.wideBox (grid q 0 1 1))) * subspaceRegularityConstant F c + 1, fun {W 𝒟 g I N e} s one pos h a => ?_⟩
  have z (s : Finset Point) : 0 ≤ #s * (subspaceRegularityConstant F c * e) := by unfold subspaceRegularityConstant; positivity
  have := z (F.box (grid q 1 1 1)); have := z (F.box (grid q 0 1 1)); have := z (F.wideBox (grid q 0 1 1))
  have thin : 2 * F.centre (grid q 0 1 1) + F.span (grid q 0 1 1) < q := by rwa [centre_narrow, span_narrow]
  have first j (m : j ∈ range (n * q - F.r₁)) := Under.sum (s := F.wideBox (grid q 0 1 1)) (c := fun _ => subspaceRegularityConstant F c * e)
    (f := fun o k => fault (W.vertex F.first (1 / (n * q : ℕ))) (g + grid (n * q) j 0 0 + o) (N k) ⊤) (fun o k => by
      obtain ⟨_, -, b, _, r, _, rfl⟩ := of_mem_box k
      exact s.under_first one a (h.coarse p) (b := b) (r := r) (by omega) (by omega) (by have := mem_range.1 m; omega)) e pos
  filter_upwards [s.under_irregularity_grid one a h p wide (.inr ⟨rfl, rfl⟩) e pos, (Iic (n * q)).eventually_all.2 fun j m => s.under_irregularity_grid one a h p thin (.inl ⟨rfl, mem_Iic.1 m⟩) e pos,
    (range _).eventually_all.2 first] with k x y u
  rw [grid_nsmul, zero_smul, add_zero] at x; rw [sum_const, nsmul_eq_mul] at u
  exact ⟨h.isDef.has.pos, a.tame k, by linarith, fun j l => (y j (mem_Iic.2 l)).trans (by linarith), fun j l => (u j (mem_range.2 (by omega))).trans (by linarith)⟩

end FormsAsCovers.Summit.Products.Narrow
