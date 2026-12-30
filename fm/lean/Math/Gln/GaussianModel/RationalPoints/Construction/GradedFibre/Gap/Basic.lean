import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.DirectSummands

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording.Summands
open Finset GaussianFoundations.Flag
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P T : Type*} [Fintype P] [Fintype T] [DecidableEq T]
  (H : Summands α P) (F G : Flag α) (f g f' g' : P → ℝ)

def size : ℝ := ∑ a, rk (H a) * f a ^ 2

theorem size_eq : H.size f = ‖H.label f‖ ^ 2 := (H.norm_label f).symm
theorem size_nonneg : 0 ≤ H.size f := H.size_eq f ▸ sq_nonneg _
@[simp] theorem size_neg : H.size (-f) = H.size f := by simp [size]
@[simp] theorem size_zero : H.size 0 = 0 := by simp [size]
@[simp] theorem label_zero : H.label 0 = 0 := by simpa using (H.size_eq 0).symm

theorem size_add_le : H.size (f + g) ≤ 2 * (H.size f + H.size g) := by
  simp only [size, ← sum_add_distrib, mul_sum, Pi.add_apply]
  exact sum_le_sum fun a _ => by linarith [mul_nonneg (rk_nonneg (H a)) (sq_nonneg (f a - g a))]

theorem pair_label : pair (H.label f) (H.label g) = ∑ a, rk (H a) * (f a * g a) := by
  classical
  rw [pair_of_ranks (β := fun a => Between ⊥ (H a)) (y' := fun a => const (f a)) (z' := fun a => const (g a)) (w := fun _ => 1) (by simp)]
  · simp [Between.rk_def, mul_comm, mul_left_comm, mul_assoc]
  · intro s t
    rw [label_apply, label_apply, sup_inter, rk_sup, ← filter_and, sum_filter]
    exact sum_congr rfl fun a _ => by by_cases s ≤ f a <;> by_cases t ≤ g a <;> simp [const_apply, Between.rk_def, *]

theorem d2_label : d2 (H.label f) (H.label g) ^ 2 = H.size (f - g) := by
  simp only [d2_sq, norm_label, pair_label, size, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.sub_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem meanOn_label (a) : (H.label f).meanOn (H a) = f a * rk (H a) := by
  classical
  have this (s) : H.label f s ⊓ H a = const (f a) s ⊓ H a := by
    rw [label_apply, ← sup_singleton (f := H) (b := a), sup_inter, const_apply]; split <;> simp [*]
  rw [← meanOn_const]; simp only [meanOn, this]

theorem continuous_of_label {φ : (P → ℝ) → ℝ} (c : ℝ) (h : ∀ f g, |φ f - φ g| ≤ c * √(H.size (f - g))) : Continuous φ :=
  continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (h · g) <|
    Continuous.tendsto' (by unfold size; fun_prop) _ _ (by simp)

@[simp] theorem gap_zero : H.gap F 0 = 0 := by simp [gap]
@[simp] theorem zero_gap : H.gap 0 f = 0 := by simp [gap]

theorem gap_sub_sq : (H.gap F f - H.gap G f) ^ 2 ≤ d2 F G ^ 2 * (4 * H.size f) := by
  have this (f) : (pair F (H.label f) - pair G (H.label f)) ^ 2 ≤ d2 F G ^ 2 * H.size f := by
    rw [size_eq, ← mul_pow, ← sq_abs]; gcongr; exact abs_pair_sub_le ..
  have n := this (-f); rw [size_neg] at n; unfold gap
  linarith [this f, sq_nonneg (pair F (H.label f) - pair G (H.label f) - (pair F (H.label (-f)) - pair G (H.label (-f))))]

@[fun_prop] theorem continuous_gap : Continuous (H.gap F) := by
  have : Continuous fun f => pair F (H.label f) := H.continuous_of_label ‖F‖ fun f g => by
    rw [← d2_label, Real.sqrt_sq (by simp), pair_comm F, pair_comm F, mul_comm]; exact abs_pair_sub_le ..
  exact this.neg.sub (this.comp continuous_neg)

def coarse (q : P → T) : Summands α T where
  part c := Finset.sup {a | q a = c} H
  sup_eq := top_unique (H.sup_eq ▸ Finset.sup_le fun a _ => le_sup_of_le (mem_univ (q a)) (le_sup (by simp)))
  sum_rk := by simp only [H.rk_sup]; exact (sum_fiberwise univ q _).trans H.sum_rk

theorem label_coarse (q : P → T) (v : T → ℝ) : (H.coarse q).label v = H.label (v ∘ q) := by
  classical
  ext t; simp only [label_apply, coarse, ← sup_biUnion]; congr 1; ext; simp

theorem rk_inf_sup {X : α} (h : X ≤ univ.sup fun a => X ⊓ H a) (s : Finset P) : rk (X ⊓ s.sup H) = ∑ a ∈ s, rk (X ⊓ H a) := by
  classical
  have two (s t : Finset P) (d : Disjoint s t) : rk (X ⊓ s.sup H) + rk (X ⊓ t.sup H) ≤ rk (X ⊓ (s ∪ t).sup H) := by
    rw [← rk_sup_add_inf, ← inf_inf_distrib_left, sup_inter, disjoint_iff_inter_eq_empty.1 d, sup_union]
    simpa using rk_mono (le_inf_sup (a := X) (b := s.sup H) (c := t.sup H))
  have many (s : Finset P) : ∑ a ∈ s, rk (X ⊓ H a) ≤ rk (X ⊓ s.sup H) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s n l => have := two {a} s (by simpa); rw [sup_singleton, ← insert_eq] at this; rw [sum_insert n]; linarith
  have := two s sᶜ disjoint_compl_right
  rw [union_compl, H.sup_eq, inf_top_eq] at this
  linarith [many s, many sᶜ, (rk_mono h).trans (rk_sup_le_sum ..), sum_add_sum_compl s fun a => rk (X ⊓ H a)]

theorem pair_of_split (h : ∀ u, F u ≤ univ.sup fun a => F u ⊓ H a) : pair F (H.label f) = ∑ a, f a * F.meanOn (H a) := by
  rw [pair_of_ranks (y' := fun a => F.map (induce ⊥ (H a))) (z' := fun a => const (f a)) (w := fun _ => 1) (by simp)]
  · simp [mean_induce]
  · intro s t
    rw [label_apply, H.rk_inf_sup (h s), sum_filter]
    exact sum_congr rfl fun a _ => by split <;> simp [const_apply, rk_induce, *]

theorem gap_eq_zero {q : P → T} (h : ∀ u, H.Splits q (F u)) (v : T → ℝ) : H.gap F (v ∘ q) = 0 := by
  have this (v) := (H.coarse q).pair_of_split F v fun u => (h u).trans <| Finset.sup_le fun a _ =>
    le_sup (f := fun c => F u ⊓ H.coarse q c) (mem_univ (q a))
  rw [gap, show -(v ∘ q) = (-v) ∘ q from rfl, ← label_coarse, ← label_coarse, this, this]; simp

variable [CompleteSpace α]

theorem label_add : H.label (f + g) = H.label f + H.label g :=
  additive_of_pair (q := H.label) (by simp [pair_label, mul_add, sum_add_distrib]) f g

theorem gap_add_le : H.gap F (f + g) ≤ H.gap F f + H.gap F g := by
  simp only [gap, neg_add, label_add]
  linarith [le_pair_add_right F (H.label f) (H.label g), le_pair_add_right F (H.label (-f)) (H.label (-g))]

def mismatch (W : ℕ → α) (N : ℕ) (f g : P → ℝ) : ℝ :=
  ∑ t ∈ range N, ‖(H.label f).map (induce (W t) (W (t + 1))) + (H.label g).map (induce (W t) (W (t + 1)))‖ ^ 2

theorem mismatch_nonneg (W N) : 0 ≤ H.mismatch W N f g := sum_nonneg fun _ _ => sq_nonneg _

theorem norm_add_sub_le (y z y' z' : Flag α) : |‖y + z‖ - ‖y' + z'‖| ≤ d2 y y' + d2 z z' := by
  have := d2_add_le z z' y'; rw [add_comm z, add_comm z'] at this
  linarith [Flag.abs_norm_sub_le (y + z) (y' + z'), d2_triangle (y + z) (y' + z) (y' + z'), d2_add_le y y' z]

variable {W : ℕ → α} {N : ℕ} {p : α → Prop} (w : Chain p W N)
include w

omit [CompleteSpace α] in
theorem sum_d2_label : ∑ t ∈ range N, d2 ((H.label f).map (induce (W t) (W (t + 1)))) ((H.label g).map (induce (W t) (W (t + 1)))) ^ 2 ≤ H.size (f - g) := by
  simpa [d2_label] using w.grades.d2_sq_le (H.label f) (H.label g)

theorem mismatch_le : H.mismatch W N f g ≤ 3 * (H.mismatch W N f' g' + H.size (f - f') + H.size (g - g')) := by
  have (a b c d : ℝ) (p : 0 ≤ a) (h : |a - b| ≤ c + d) : a ^ 2 ≤ 3 * (b ^ 2 + c ^ 2 + d ^ 2) := by
    linarith [pow_le_pow_left₀ p (show a ≤ b + c + d by linarith [le_of_abs_le h]) 2, sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  grw [← H.sum_d2_label f f' w, ← H.sum_d2_label g g' w]
  simp only [mismatch, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun t _ => this _ _ _ _ (by simp) (norm_add_sub_le ..)

theorem continuous_mismatch : Continuous fun x : (P → ℝ) × (P → ℝ) => H.mismatch W N x.1 x.2 := by
  refine continuous_finsetSum _ fun t m => Continuous.pow (continuous_iff_continuousAt.2 fun y => tendsto_iff_dist_tendsto_zero.2 ?_) 2
  have this (f g) := Real.le_sqrt_of_sq_le (le_trans (single_le_sum (fun _ _ => sq_nonneg _) m) (H.sum_d2_label f g w))
  exact squeeze_zero (g := fun x => √(H.size (x.1 - y.1)) + √(H.size (x.2 - y.2))) (fun _ => dist_nonneg)
    (fun x => (norm_add_sub_le ..).trans (add_le_add (this ..) (this ..))) (Continuous.tendsto' (by unfold size; fun_prop) _ _ (by simp))

theorem gap_le_mismatch (r : Set.range F ⊆ Set.range W) (z : H.gap G f = 0) {x : ℝ} (pos : 0 ≤ x) :
    2 * x * H.gap F f ≤ x ^ 2 * d2 G F ^ 2 + H.mismatch W N f (-f) := by
  have side (u t) : F u ≤ W t ∨ W (t + 1) ≤ F u := by
    obtain ⟨s, e⟩ := r ⟨u, rfl⟩
    exact e ▸ (le_or_gt s t).imp (w.mono ·) (w.mono ·)
  have e (y) := w.grades.pair_eq F y fun a b => by
    simpa only [induce_inf (w.mono (Nat.le_succ _)) (side a _)] using w.grades.rk_eq (F a ⊓ y b)
  have piece (t) (G y z : Flag (Between (W t) (W (t + 1)))) : 2 * x * (pair G y + pair G z - pair (F.map (induce _ _)) y - pair (F.map (induce _ _)) z) ≤
      x ^ 2 * d2 G (F.map (induce _ _)) ^ 2 + ‖y + z‖ ^ 2 := by
    obtain ⟨c, e⟩ := eq_const (y := F.map (induce (W t) (W (t + 1)))) fun u => (side u t).symm.imp
      (fun h => Between.ext (by simp [h])) fun h => Between.ext (sup_eq_right.2 (inf_le_inf_right _ h))
    have a := le_of_abs_le (abs_pair_sub_le G (const c) (y + z))
    simp only [e, pair_const_left, mean_add] at a ⊢
    linarith [mul_le_mul_of_nonneg_left (add_le_add a (le_pair_add_right G y z)) pos, sq_nonneg (x * d2 G (const c) - ‖y + z‖)]
  have s := sum_le_sum fun t (_ : t ∈ range N) => piece t (G.map (induce _ _)) ((H.label f).map (induce _ _)) ((H.label (-f)).map (induce _ _))
  have l := add_le_add (w.grades.pair_le G (H.label f)) (w.grades.pair_le G (H.label (-f)))
  have d := w.grades.d2_sq_le G F
  simp only [one_mul] at e l d
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, e] at s
  unfold gap mismatch at *
  linarith [mul_le_mul_of_nonneg_left l pos, mul_le_mul_of_nonneg_left d (sq_nonneg x), congr(x * $z)]

end GaussianFoundations.Points.Construction.Recording.Summands
