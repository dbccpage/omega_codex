import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.EdgeSliding
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.StepWeightPowers
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SimplexLimit

namespace SteinbergForms.Scalar.Equations
open Maass Filter Topology Function
open Lam.Graphs (total total_add total_pos Surrounds)

noncomputable section

variable {G : DimGroup} (τ : Width) (φ : Profile G) {x y z d e f δ : ℝ} {α β : Cell G}

abbrev simplexLevelCell (x d : ℝ) : Cell G := τ • x • (Cell.simplex φ).lower d

def Steady (δ : ℝ) (α β : Cell G) : Prop := ∀ u v a w b, (v, a) ∈ α → (w, b) ∈ β → φ u ≤ φ (w * u * v⁻¹) + δ ∧ total τ a + total τ b ≤ δ

variable {τ φ}

theorem mem_level (p : 0 ≤ d) {u a} : (u, a) ∈ (Cell.simplex φ).lower d ↔ a.Pos ∧ a 0 + a 1 < φ u - 2 * d := by
  simp only [Cell.mem_lower, Cell.mem_simplex, max_eq_left p]
  exact and_congr_right fun q => ⟨fun h => by linarith, fun h => ⟨fun j => by linarith [q j], by linarith⟩⟩

theorem mem_multiple (o : 0 ≤ x) (p : 0 ≤ d) {u a} : (u, a) ∈ x • (Cell.simplex φ).lower d ↔ a.Pos ∧ a 0 + a 1 < x * (φ u - 2 * d) := by
  rw [Cell.mem_smul, mem_level p]
  obtain rfl | o := o.eq_or_lt
  · simpa using fun q : a.Pos => (add_pos (q 0) (q 1)).le
  · simp only [o, true_and, Width.Pos, div_pos_iff_of_pos_right o, ← add_div, div_lt_iff₀' o]

theorem mem_simplexLevelCell (t : τ.Pos) (o : 0 ≤ x) (p : 0 ≤ d) {u a} : (u, a) ∈ simplexLevelCell τ φ x d ↔ a.Pos ∧ total τ a < x * (φ u - 2 * d) := by
  rw [Cell.mem_scale, mem_multiple o p, and_iff_right t]; exact and_congr_left' (forall_congr' fun j => div_pos_iff_of_pos_right (t j))

theorem supp_level : ((Cell.simplex φ).lower d).supp ⊆ tsupport φ := closure_mono fun _ ⟨_, _, p, l⟩ => ((add_pos (p 0) (p 1)).trans l).ne'

theorem supp_slab_subset_tsupport : (simplexLevelCell τ φ x d).supp ⊆ tsupport φ := .trans (b := ((Cell.simplex φ).lower d).supp)
  (closure_mono fun _ ⟨_, m⟩ => ⟨_, (Cell.mem_smul.1 (Cell.mem_scale.1 m).2).2⟩) supp_level

theorem peak_level (one : ∀ u, φ u ≤ 1) : ((Cell.simplex φ).lower d).peak ≤ 1 := Cell.peak_le zero_le_one fun u a m =>
  have ⟨p, l⟩ := Cell.mem_simplex.1 (Cell.lower_le_self _ _ m); Fin.forall_fin_two.2 ⟨by dsimp; linarith [p 1, one u], by dsimp; linarith [p 0, one u]⟩

theorem peak_slab_le_smul (t : τ.Pos) (o : 0 ≤ x) (one : ∀ u, φ u ≤ 1) : (simplexLevelCell τ φ x d).peak ≤ x • τ := fun j => by
  rw [Cell.peak_scale t, Cell.peak_smul, max_eq_left o, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right o (peak_level one j)) (t j).le

theorem Steady.surrounds (h : Steady τ φ δ α β) (t : τ.Pos) (pos : ∀ r ∈ [x, y, z, d, e, f], 0 ≤ r)
    (l : ∀ u, ∀ s > 0, ∀ c > 0, y * (φ u - 2 * e) ≤ s → s + c < z * (φ u - 2 * f) → c + δ < x * (φ u - δ - 2 * d)) :
    Surrounds α β (simplexLevelCell τ φ x d) (simplexLevelCell τ φ y e) (simplexLevelCell τ φ z f) := by
  simp only [List.forall_mem_cons] at pos
  obtain ⟨x, y, z, d, e, f, -⟩ := pos
  intro u c v a w b m p q
  obtain ⟨c₀, s, s₀, n, m⟩ := Cell.mem_sub.1 m
  rw [mem_simplexLevelCell t ‹_› ‹_›] at n m ⊢
  have ⟨i, j⟩ := h u v a w b p q
  have := l u _ (total_pos t s₀) _ (total_pos t c₀) (not_lt.1 fun l => n ⟨s₀, l⟩) (total_add .. ▸ m.2)
  exact ⟨fun j => add_pos (add_pos (c₀ j) (Cell.pos p j)) (Cell.pos q j), by simp only [total_add]; nlinarith⟩

def Carries (α β ψ A C : Cell G) : Prop := ∃ C' : Cell G, ∃ η > 0, C ≤ C'.lower η ∧ Surrounds α β ψ A C'

theorem carries_of_surrounds {ψ A f'} (t : τ.Pos) (o : 0 ≤ z) (p : 0 ≤ f) (l : f < f') (h : Surrounds α β ψ A (simplexLevelCell τ φ z f)) : Carries α β ψ A (simplexLevelCell τ φ z f') := by
  obtain rfl | q := o.eq_or_lt
  · exact ⟨_, 1, one_pos, Cell.le_def.2 fun u a m => have k := (mem_simplexLevelCell t o (p.trans l.le)).1 m; by simpa using (total_pos t k.1).trans k.2, h⟩
  obtain ⟨η, η₀, small⟩ := ((Continuous.tendsto' (f := fun η => η / τ 0 + η / τ 1) (by fun_prop) 0 0 (by simp)).eventually_le_const (mul_pos q (sub_pos.2 l))).exists_gt
  refine ⟨_, η, η₀, Cell.le_def.2 fun u a m => ?_, h⟩
  rw [mem_simplexLevelCell t o (p.trans l.le)] at m; rw [Cell.mem_lower, mem_simplexLevelCell t o p, max_eq_left η₀.le]
  exact ⟨m.1, fun j => add_pos (m.1 j) η₀, by simp only [total, add_div] at *; nlinarith⟩

theorem Steady.carries (h : Steady τ φ (δ / 2) α β) (t : τ.Pos) (o : 0 < δ) (p : 0 ≤ y) (l : 1 ≤ x ∨ x = 0 ∧ y = 0) :
    Carries α β (simplexLevelCell τ φ x (1 / 4)) (simplexLevelCell τ φ y (1 / 4 + δ)) (simplexLevelCell τ φ (y + x) (1 / 4 + δ)) := by
  have q : 0 ≤ x := l.elim zero_le_one.trans (·.1.ge)
  obtain ⟨κ, κ₀, lt⟩ := exists_pos_mul_lt (show 0 < δ / 4 by positivity) (y + x + 1)
  have k : 0 ≤ 1 / 4 + δ - κ := by nlinarith
  refine carries_of_surrounds t (add_nonneg p q) k (sub_lt_self _ κ₀) (h.surrounds t (by simp only [List.forall_mem_cons]; and_intros <;> first | linarith | simp) ?_)
  obtain l | ⟨rfl, rfl⟩ := l <;> intros <;> nlinarith

theorem Steady.carries_back (h : Steady τ φ (δ / 2) α β) (t : τ.Pos) (one : ∀ u, φ u ≤ 1) (o : 0 < δ) (small : δ ≤ 1 / 144) (p : 0 ≤ x) (l : 8 * (21 * x + 2) * δ ≤ y) :
    Carries α β (simplexLevelCell τ φ x (1 / 4 + δ)) (simplexLevelCell τ φ y (1 / 8)) (simplexLevelCell τ φ (x + δ) (1 / 4 - 8 * δ)) := by
  have q : 0 ≤ y := l.trans' (by positivity)
  refine carries_of_surrounds (f := 1 / 4 - 9 * δ) t (by positivity) (by linarith) (by linarith)
    (h.surrounds t (by simp only [List.forall_mem_cons]; and_intros <;> first | linarith | simp) fun u s s₀ c c₀ a b => ?_)
  have := pos_of_mul_pos_right ((add_pos s₀ c₀).trans b) (by positivity)
  nlinarith [mul_nonneg q (show 0 ≤ φ u - 3 / 8 by linarith), mul_nonneg o.le (show 0 ≤ 3 / 2 - φ u - 18 * δ by linarith [one u]), mul_nonneg p o.le]

variable (φ) in
theorem eventually_steady (o : 0 < δ) : ∀ᶠ W in (𝓝 (1 : G)).smallSets, ∀ {τ : Width} {α β : Cell G}, τ.Pos → α.supp ⊆ W → β.supp ⊆ W →
    α.peak ≤ (δ / 4) • τ → β.peak ≤ (δ / 4) • τ → Steady τ φ δ α β ∧ Steady τ φ δ α.star β.star := by
  have := IsCompact.eventually_forall_of_forall_eventually (x₀ := ((1, 1) : G × G)) (P := fun x u => φ u < φ (x.2 * u * x.1⁻¹) + δ) φ.hasCompactSupport fun u _ =>
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  rw [nhds_prod_eq] at this
  obtain ⟨N, n, h⟩ := eventually_prod_self_iff'.1 this
  filter_upwards [eventually_smallSets_subset.2 (inter_mem n (inv_mem_nhds_one _ n))] with W sub τ α β t p q x y
  have le {ψ : Cell G} {u a} (l : ψ.peak ≤ (δ / 4) • τ) (m : (u, a) ∈ ψ) : total τ a ≤ δ / 4 + δ / 4 :=
    have l (j) := (div_le_iff₀ (t j)).2 ((Cell.le_peak m).trans l j); add_le_add (l 0) (l 1)
  replace h {v w} (a : v ∈ N) (b : w ∈ N) (u) : φ u ≤ φ (w * u * v⁻¹) + δ := by_cases (h v a w b u · |>.le) fun n =>
    (image_eq_zero_of_notMem_tsupport n).trans_le (add_nonneg (φ.nonneg _) o.le)
  refine ⟨fun u v a w b i j => ⟨h (sub (p (Cell.mem_supp i))).1 (sub (q (Cell.mem_supp j))).1 u, by linarith [le x i, le y j]⟩, fun u v a w b i j => ?_⟩
  rw [Cell.mem_star] at i j
  exact ⟨h (Set.inv_mem_inv.1 (sub (p (Cell.mem_supp i))).2) (Set.inv_mem_inv.1 (sub (q (Cell.mem_supp j))).2) u, by linarith [le x i, le y j]⟩

def shape (one : ∀ u, φ u ≤ 1) (top : φ 1 = 1) : Shape G where
  lo := (Cell.simplex φ).lower (3 / 8)
  hi := (Cell.simplex φ).lower (1 / 4)
  γ n := (Cell.simplex φ).lower (1 / 4 + ((n + 8 : ℕ) : ℝ)⁻¹)
  α _ := (Cell.simplex φ).lower (1 / 4)
  ne_zero e := Cell.notMem_zero (e ▸ (mem_level (u := 1) (a := fun _ => 1 / 9) (by positivity)).2 ⟨fun _ => by simp, by norm_num [top]⟩)
  peak_le := peak_level one
  lo_le n := Cell.le_def.2 fun u a => by
    rw [mem_level (by positivity), mem_level (by positivity)]
    exact .imp_right fun _ => by linarith [inv_anti₀ (a := ((n + 8 : ℕ) : ℝ)) (b := 8) (by simp) (by simp)]
  inside n := ⟨((n + 8 : ℕ) : ℝ)⁻¹, by positivity, Cell.le_def.2 fun u a m => by
    rw [mem_level (by positivity)] at m; rw [Cell.mem_lower, mem_level (by positivity), max_eq_left (by positivity)]
    exact ⟨m.1, fun j => add_pos (m.1 j) (by positivity), by linarith⟩⟩
  le_hi _ := le_rfl
  sub_le n j r := Cell.le_def.2 fun u a m => by
    obtain ⟨p, s, q, n, m⟩ := Cell.mem_sub.1 m
    rw [mem_multiple (by positivity) (by positivity)] at n m ⊢
    exact ⟨p, by dsimp only [Pi.add_apply] at m; linarith [not_lt.1 fun l => n ⟨q, l⟩]⟩

theorem exists_bump {O : Set G} (o : O ∈ 𝓝 1) : ∃ φ : Profile G, tsupport φ ⊆ O ∧ (∀ u, φ u ≤ 1) ∧ φ 1 = 1 := by
  obtain ⟨f, a, b, c, d⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton isOpen_interior (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 o))
  exact ⟨.ofFun f (d · |>.1) f.continuous b, c.trans interior_subset, (d · |>.2), a rfl⟩

end

end SteinbergForms.Scalar.Equations
