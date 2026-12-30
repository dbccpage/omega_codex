import Gln.GaussianModel.RankTwo.Points.Balance.GaussExponent

noncomputable section
namespace RankTwoForms.Component.Steady
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Equiv Points.Balance
open scoped BigOperators

section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem expect_le_max (f : α → ℝ) {i j : α} (h : i ≠ j) : 𝔼 σ : Perm α, (f (σ i) + 𝔼 r, (f (σ i) - f r)⁺) ≤ 𝔼 σ : Perm α, max (f (σ j)) (f (σ i)) := by
  have e (σ : Perm α) : 𝔼 r, (f (σ i) - f r)⁺ = 𝔼 r, (f (σ i) - f (σ r))⁺ := (Fintype.expect_equiv σ _ _ fun _ => rfl).symm
  have m (x y : ℝ) : max x y = y + (x - y)⁺ := by rw [posPart_def]; grind
  simp only [e, m, expect_add_distrib]; rw [expect_comm]
  refine add_le_add_right (expect_le ⟨i, mem_univ _⟩ fun r _ => ?_) _
  rcases eq_or_ne i r with rfl | n
  · exact expect_le_expect (by simp [posPart_nonneg])
  · exact (Fintype.expect_equiv (.mulRight (swap i j * swap r j)) _ _ (by simp [swap_apply_of_ne_of_ne n h])).ge

theorem exists_choice {T T' : Finset α} (d : Disjoint T T') (c : #T = #T') :
    ∃ ι : T → T', ∀ (p : T → Prop) [DecidablePred p], ∃ τ : Perm α, ∀ i : T, τ i = if p i then i.1 else ι i := by
  refine ⟨equivOfCardEq c, fun p _ => Perm.exists_extending_pair _ _ Subtype.val_injective fun i j e => ?_⟩
  have n (i j : T) := d.forall_ne_finset i.2 (equivOfCardEq c j).2
  split_ifs at e
  exacts [Subtype.ext e, (n _ _ e).elim, (n _ _ e.symm).elim, (equivOfCardEq c).injective (Subtype.ext e)]

end

theorem exists_better {a : Axis} (f : ℕ → a → ℝ) {n : ℕ} {h M : ℝ} (p : 0 ≤ h) (l : 2 * (n * h) ≤ M) (long : M ≤ a.mass univ) :
    ∃ φ : Perm a → Perm a, (∀ σ, seg (φ σ) 0 (n * h) ⊆ seg σ 0 M) ∧ ∀ j < n,
      𝔼 σ, ∑ r ∈ seg σ (j * h) h, (f j r + 𝔼 r', (f j r - f j r')⁺) ≤ 𝔼 σ, ∑ r ∈ seg (φ σ) (j * h) h, f j r := by
  have q (j : ℕ) : 0 ≤ j * h := by positivity
  have := q n
  have sub {j k : ℕ} (l : j < k) : seg (1 : Perm a) (j * h) h ⊆ seg 1 0 (k * h) :=
    seg_subset _ _ _ _ (by rw [← add_one_mul]; gcongr; exact_mod_cast l) (q j)
  have ex (i : a) : ∃ k, ∀ j < n, i ∈ seg 1 (j * h) h → k = j := by
    by_cases e : ∃ k < n, i ∈ seg 1 (k * h) h
    · obtain ⟨k, b, m⟩ := e
      have le {j k : ℕ} (b : k < n) (u : i ∈ seg 1 (j * h) h) (v : i ∈ seg 1 (k * h) h) : k ≤ j := not_lt.1 fun l =>
        (disjoint_seg (1 : Perm a) (by linarith [show (k + 1) * h ≤ n * h by gcongr; exact_mod_cast b]) (q k)).forall_ne_finset (sub l u) v rfl
      exact ⟨k, fun j c u => (le b u m).antisymm (le c m u)⟩
    · exact ⟨0, fun j c u => (e ⟨j, c, u⟩).elim⟩
  choose J index using ex
  have d := disjoint_seg (1 : Perm a) (b := n * h) (h := n * h) (by linarith)
  obtain ⟨ι, ex⟩ := exists_choice d (by simp only [card_seg])
  choose τ e using fun σ : Perm a => ex fun i => f (J i) (σ (ι i)) ≤ f (J i) (σ i)
  have one (σ : Perm a) (b h) : seg σ b h = (seg 1 b h).map σ.toEmbedding := seg_mul σ 1
  refine ⟨fun σ => σ * τ σ, fun σ => ?_, fun j b => ?_⟩
  · rw [seg_mul, one σ, map_subset_map, one (τ σ)]
    refine forall_mem_map.2 fun i m => ?_
    rw [coe_toEmbedding, e σ ⟨i, m⟩]; split
    exacts [seg_subset 1 0 (n * h) M (by linarith) le_rfl this m, seg_subset 1 (n * h) (n * h) M (by linarith) this this (ι _).2]
  · have s (σ : Perm a) (g : a → ℝ) : ∑ r ∈ seg σ (j * h) h, g r = ∑ i ∈ seg 1 (j * h) h, g (σ i) := by rw [one, sum_map]; rfl
    rw [expect_congr rfl fun σ _ => s σ _, expect_congr rfl fun σ _ => s (σ * τ σ) _, expect_sum_comm, expect_sum_comm]
    refine sum_le_sum fun i m => (expect_le_max _ (d.forall_ne_finset (sub b m) (ι ⟨i, sub b m⟩).2)).trans_eq (expect_congr rfl fun σ _ => ?_)
    simp only [Perm.mul_apply, e σ ⟨i, sub b m⟩, index i j b m]; grind

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y Y' Z : K.Mod Unit} {a b b' c k δ u m : ℝ}

def excess (f : Row K P → ℝ) (y : Row K P) : ℝ := 𝔼 r, (f y - f ⟨y.1, r, y.2.2⟩)⁺

@[fun_prop] theorem bdd_excess {f : Row K P → ℝ} (d : Bdd f) : Bdd (excess f) := bdd_expect ((d.comp _).sub (d.comp _)).posPart

def part (A : P → K.Sub Unit) (Y Y' Z : K.Mod Unit) (u : ℝ) (y : Row K P) : ℝ := y.len A Y Z 0 u - y.len A Y' Z 0 u

variable {𝒩 : Nets K w} [HasLim A] (i : Y ≲ ball 0) (le : Y' ≤ Y)
include i le

theorem excess_part_le (v : Y ≲ Z) (p : 0 ≤ u) (q : u ≤ m) :
    𝒩.line (excess fun y => part A Y Y' Z m y - part A Y Y' Z u y) + 𝒩.line (Row.window A Y Y Z u m) ≤ 𝒩.line (excess (Row.window A Y Y' Z u m)) := by
  rw [← Weight.map_add]
  refine 𝒩.line_mono _ _ ?_ ((bdd_excess (by unfold part; fun_prop (disch := within))).add (Row.bdd_window v (by within) i))
    (bdd_excess (Row.bdd_window v le.within i))
  filter_upwards [𝒩.on A, 𝒩.lies Y, 𝒩.lies Z, 𝒩.long m] with x a y z long r π
  have neg (r) : Row.window A Y Y Z u m ⟨x, r, π⟩ ≤ 0 :=
    (x.le_window a (disjoint_seg π (by linarith [long.2])) (seg_subset π 0 u m) (seg_subset π u (m - u) m) (mass_seg_le π 0) y z le_rfl v).trans_eq
      (by rw [len_of_le (le_sup_of_le_left (x.times_le (mass_seg_le π 0) y)), mul_zero])
  rw [← le_sub_iff_add_le, ← expect_const (s := univ) ⟨r, mem_univ _⟩ (Row.window A Y Y Z u m ⟨x, r, π⟩), excess, excess, ← expect_sub_distrib]
  refine expect_le_expect fun r' _ => ?_
  have := neg r; have := neg r'
  simp only [Row.window, part, posPart_def] at *; grind

theorem spread_le_zero (r : 𝒩.HasDeg A Y b) (col : 𝒩.swap.HasDeg A Y a) (r' : 𝒩.HasDeg A Y' b') (p : 0 < k) (ge : twist k Y ≤ Y')
    (h : ∀ u m, 0 ≤ u → u ≤ m → (m - u) * δ - c ≤
      𝒩.line (excess fun y => part A Y Y' (twist (m + k) Y) m y - part A Y Y' (twist (m + k) Y) u y)) : δ ≤ 0 := by
  obtain ⟨U, bdd, lim, up⟩ := Nets.exists_upper i r col p.le
  have e := mean_gap_add (w := w) (A := A) ge le
  rw [mean_gap_self p.le] at e
  have zero : w (gap A Y Y) = 0 := by simpa using mean_gap_self (w := w) (A := A) le_rfl i
  suffices k * w.share A (span Y) + δ ≤ k * w.share A (span Y) by linarith
  refine le_of_triangle fun n => ?_
  have q {j} (h : j ∈ range n) : (j + 2 : ℝ) ≤ n + 1 := by norm_cast; grind
  let f (X X') (j : ℕ) (l : ℝ) := Row.window A X X' (twist ((n + 1) * l + k) Y) ((j + 2) * l) ((n + 1) * l)
  have t (j) (h : j ∈ range n) : Tendsto (fun l => (𝒩.line (f Y Y' j l) + 𝒩.line (f Y' (twist k Y) j l) + 𝒩.line (f Y Y j l) +
      (((n + 1) * l - (j + 2) * l) * δ - c)) / l) atTop (𝓝 ((n + 1 - (j + 2)) * (k * w.share A (span Y) + δ))) := by
    have t {X X' d d'} (a : 𝒩.HasDeg A X d) (a' : 𝒩.HasDeg A X' d') (x : X ≤ Y) (l : X' ≤ X) (g : twist k Y ≤ X') :=
      Nets.tendsto_window (by within) a a' l (Z := fun l => twist ((n + 1) * l + k) Y) (fun _ => by within)
        (fun _ => by rwa [← twist_twist, twist_le_twist_iff]) (by positivity) (q h)
    have := ((((t r r' le_rfl le ge).add (t r' ((𝒩.hasDeg_twist (u := k)).2 r) le ge le_rfl)).add (t r r le_rfl le_rfl (ge.trans le))).add_const
      ((n + 1 - (j + 2)) * δ)).sub (tendsto_id.const_div_atTop c)
    refine .congr' ((eventually_gt_atTop 0).mono fun l _ => ?_) (this.trans_eq (congrArg _ (by rw [zero, e]; ring)))
    simp only [f, id]; field_simp; ring
  have t := tendsto_finsetSum (range n) fun j h => Nets.tendsto_batch (t j h)
  simp only [← sum_div] at t
  refine le_of_tendsto_of_tendsto t (lim n) ((eventually_ge_atTop (10 * k)).mono fun l large => div_le_div_of_nonneg_right ?_ (sq_nonneg l))
  have pos : 0 < l := by linarith
  have : 0 ≤ n * l := by positivity
  have two : 0 ≤ 2 * l := by positivity
  have d (j) : Bdd (f Y Y' j l) := Row.bdd_window (by within) le.within i
  have d (j) := (d j).add (bdd_excess (d j))
  have d' (j) : Bdd (f Y' (twist k Y) j l) := Row.bdd_window (by within) ge.within (by within)
  calc _ ≤ 𝒩.sheet fun y => ∑ j ∈ range n, y.rows (fun y => f Y Y' j l y + excess (f Y Y' j l) y) (j * (2 * l)) (2 * l) +
        ∑ j ∈ range n, y.rows (f Y' (twist k Y) j l) (j * (2 * l)) (2 * l) := by
        simp only [Weight.map_add, Weight.map_sum, 𝒩.sheet_rows (d _) two, 𝒩.sheet_rows (d' _) two, ← sum_add_distrib, ← mul_add]
        refine sum_le_sum fun j m => mul_le_mul_of_nonneg_left ?_ two
        have q := mul_le_mul_of_nonneg_right (q m) pos.le
        linarith [h _ _ (by positivity) q, excess_part_le (𝒩 := 𝒩) (A := A) i le (within_twist ((n + 1) * l + k) Y) (by positivity) q]
    _ ≤ _ := by
      rw [Nets.sheet_apply, Nets.sheet_apply]
      refine 𝒩.E.mono_ae ?_ (bdd_expect (bdd_expect (((Bdd.sum _ fun j => Sheet.bdd_rows (d j)).add (.sum _ fun j => Sheet.bdd_rows (d' j))).comp _)))
        (bdd_expect (bdd_expect ((bdd _).comp _)))
      filter_upwards [up ((n + 1) * l) (by positivity), 𝒩.on A, 𝒩.lies Y, 𝒩.lies Y', 𝒩.fine p, 𝒩.long (4 * ((n + 1) * l))] with x up a y y' e long
      rw [expect_comm, expect_comm (f := fun σ π => U _ ⟨x, σ, π⟩)]
      refine expect_le_expect fun π _ => ?_
      obtain ⟨φ, sub, better⟩ := exists_better (fun j r => f Y Y' j l ⟨x, r, π⟩) (n := n) two (by linarith) long.1
      have k := expect_le_expect (s := univ) fun σ _ => (add_le_add
        (x.sum_window_le (φ σ) π n a y (lies_twist.2 y) le ge (by within) e large long (sub σ) (seg_subset π 0 _ (4 * ((n + 1) * l))))
        (x.sum_window_le σ π n a y' (lies_twist.2 y) ge (twist_le_twist_iff.2 le) (le.trans_within (within_twist ..)) e large long
          (seg_subset σ 0 _ (4 * ((n + 1) * l))) (seg_subset π 0 _ (4 * ((n + 1) * l))))).trans <| le_of_eq_of_le (b := x.area Y (twist k Y ⊔ _))
        (show x.area Y (Y' ⊔ x.van A (twist ((n + 1) * l + k) Y) _ _) + x.area Y' (twist k Y ⊔ x.van A (twist ((n + 1) * l + k) Y) _ _) = _ by
          simp only [Net.area, ← mul_add]; rw [len_eq_of_le_left le (twist k Y ⊔ _), ← sup_assoc, sup_eq_left.2 ge]) (up σ π)
      refine le_trans ?_ k
      rw [expect_add_distrib, expect_add_distrib, add_le_add_iff_right, expect_sum_comm, expect_sum_comm]
      simp only [Sheet.rows, ← mul_expect]
      exact sum_le_sum fun j m => mul_le_mul_of_nonneg_left (better j (mem_range.1 m)) x.ρ.pos.le

end RankTwoForms.Component.Steady
