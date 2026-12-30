import Gln.GaussianModel.TensorProducts.Cycles.Lattices
import Gln.GaussianModel.TensorProducts.Cycles.Tube.AdelicLattice
import Gln.GaussianModel.TensorProducts.Cycles.Tube.Matrices
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
open GaussianTensorProducts.Cycle.Tube
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real
open FormsAsCovers.Graph (spanOf)
open FormsAsCovers.Tube (points_mono)
open scoped Nat

namespace Cycle.Tube
variable {n : ℕ} {c : Chain n} {g g' : GL (Fin n) ℝ} {a b t σ K : ℝ}

theorem mul_exp_neg_le (K : ℝ) : K * exp (-K) ≤ 1 := by rw [exp_neg, mul_inv_le_iff₀ (exp_pos K)]; linarith [add_one_le_exp K]

theorem mem_timesAt : t ∈ timesAt c σ ↔ finish c σ - densityTime c σ ≤ t ∧ t < finish c σ := Set.ext_iff.1 (timesAt_eq c σ) t

theorem points_le_of_lt (m : a ∈ timesAt c σ) (l : t < finish c σ) : points c t ≤ points c a :=
  (points_mono c (le_max_left t a)).trans (FormsAsCovers.Graph.GraphBandOrders.points_eq (mem_timesAt.2 (by rw [mem_timesAt] at m; grind)) m).le

structure Lasts (c : Chain n) (g : GL (Fin n) ℝ) (a b : ℝ) : Prop where
  sharp : c.z = 0
  lt : a < b
  time {t : ℝ} : t < b → t ∈ c.times 1
  eq {t : ℝ} : a ≤ t → t < b → (points c t : Set (Euc (Fin n))) = spanOf g.1

namespace Lasts
variable (h : Lasts c g a b)
include h

theorem mem (k : a ≤ t) (l : t < b) : t ∈ timesAt c (site g.1) := ⟨h.sharp, h.time l, g, by rw [site, neg_neg, exp_log (abs_pos.2 g.det_ne_zero)], h.eq k l⟩

theorem le (l : t < b) : points c t ≤ points c a := fun _ m => (h.eq le_rfl h.lt).ge ((h.eq le_sup_right (max_lt l h.lt)).le (points_mono c le_sup_left m))

theorem le_finish : b ≤ finish c (site g.1) := not_lt.1 fun l => (mem_timesAt.1 (h.mem (mem_timesAt.1 (h.mem le_rfl h.lt)).2.le l)).2.false

theorem rebase (sub : spanOf g'.1 ⊆ points c a) (l : site g.1 - site g'.1 ≤ 69 / 100) : Lasts c g' a b :=
  ⟨h.sharp, h.lt, h.time, fun x y => ((h.eq x y).trans (h.eq le_rfl h.lt).symm).trans
    (basis_of_det (h.mem le_rfl h.lt) sub g'.det_ne_zero (by rwa [← sub_neg_eq_add])).1⟩

end Lasts
end Cycle.Tube

namespace Theory
variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q B L K α : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {x y E Υ : ι → P → ℝ}

theorem IsCut.exists_first (h : 𝒯.IsCut c Q y) (s : 𝒯.Slim Υ) (b : Bounded R K) (wide : ∀ i, n * L i + 1 ≤ Q i) (T : ι → Set (GL (Fin n) ℝ))
    (le : ∀ i, ∀ g ∈ T i, Within (L i) g.1) : ∃ D, 𝒯.Slim D ∧ ∀ i, ∀ p ∈ 𝒯.good i, D i p ≤ Υ i p ∧
      (∀ t, ∀ g ∈ T i, spanOf g.1 ⊆ points (c i p) t → min (Υ i p) (y i p - t) ≤ D i p) ∧
      (0 < D i p → ∃ g ∈ T i, ∃ A : Matrix (Fin n) (Fin n) ℝ, Within (exp (-K i)) (A - g.1) ∧ spanOf A ⊆ points (c i p) (y i p - D i p)) := by
  obtain ⟨D, slim, spec⟩ := h.exists_detector (N := fun _ => 1) (fun i => {v | ∃ g ∈ T i, ∀ j, real (v j) = column g.1 j ∧ finite (v j) ∈ lattice (Fin n) 1})
    ⟨.const _, fun i => ⟨one_ne_zero, fun p m => (one_away (h.sharp.pos i p m).choose_spec).2⟩⟩ b s
    fun i v ⟨g, t, e⟩ j => ⟨(e j).2, (e j).1 ▸ column_ne j, by grw [(e j).1, norm_le_of_abs (u := column g.1 j) (le i g t · j), wide]⟩
  refine ⟨D, slim, fun i p m => (spec i p m).imp_right (.imp (fun lo t g a sub => ?_) fun hi z => ?_)⟩
  · choose v mem e using span_le.1 sub
    exact lo t v ⟨g, a, e⟩ mem
  obtain ⟨v, ⟨g, t, e⟩, ex⟩ := hi z
  choose u mem close using ex
  exact ⟨g, t, .of fun k j => real (u j) k, fun k j => (abs_le_norm (real (u j) - column g.1 j) k).trans ((e j).1 ▸ (close j).1),
    span_le.2 fun j => ⟨_, mem j, rfl, by simpa using add_mem (close j).2 (e j).2⟩⟩

theorem IsCut.exists_onset (h : 𝒯.IsCut c Q y) (s : 𝒯.Slim Υ) (b : Bounded R K) (wide : ∀ i, n * L i + 1 ≤ Q i) (α : ι → ℝ) :
    ∃ D, 𝒯.Slim D ∧ ∀ i, ∀ p ∈ 𝒯.good i, D i p ≤ Υ i p ∧
      (∀ t (g : GL (Fin n) ℝ), MatrixInverseBounds (L i) (K i) g → α i ≤ site g.1 → spanOf g.1 ⊆ points (c i p) t → min (Υ i p) (y i p - t) ≤ D i p) ∧
      (0 < D i p → ∃ g : GL (Fin n) ℝ, MatrixInverseBounds (L i + 1) (n * (2 * big (K i))) g ∧ α i - 1 / 400 ≤ site g.1 ∧ spanOf g.1 ⊆ points (c i p) (y i p - D i p)) := by
  obtain ⟨C, -, perturb⟩ := exists_perturb n
  obtain ⟨D, slim, spec⟩ := h.exists_first (K := fun i => C * big (K i)) s (by bounded) wide (fun i => {g | MatrixInverseBounds (L i) (K i) g ∧ α i ≤ site g.1}) fun _ _ m => m.1.1
  refine ⟨D, slim, fun i p m => (spec i p m).imp_right (.imp (fun lo t g a l => lo t g ⟨a, l⟩) fun hi z => ?_)⟩
  obtain ⟨g, ⟨t, l⟩, A, w, sub⟩ := hi z
  obtain ⟨g', rfl, t', near⟩ := perturb (t.mono le_rfl (le_big _)) w (one_le_big _) (exp_nonneg _) (mul_exp_neg_le _)
  exact ⟨g', t', by linarith [abs_le.1 near], sub⟩

variable (𝒯 c) in
structure StaysAtBoundedLattice (B α : ι → ℝ) (x E : ι → P → ℝ) : Prop extends ends : 𝒯.Ends c B α x E where
  lasts : ∃ K : ι → ℝ, Bounded R K ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < E i p →
    ∃ g, MatrixInverseBounds (big (B i) + 1) (big (K i)) g ∧ |site g.1 - α i| ≤ 17 / 50 ∧ Lasts (c i p) g (x i p - E i p) (x i p)

theorem _root_.GaussianTensorProducts.Cycle.Tube.le_width (i) : (n + 2) ^ 4 * big (R i) * big (B i) ^ 2 ≤ Cycle.width n R B i := by
  have a := one_le_big (R i); have b := one_le_big (B i)
  rw [Cycle.width, mul_pow, mul_pow]; gcongr
  exacts [by linarith [n.cast_nonneg (α := ℝ)], by omega, le_self_pow₀ a (by omega), by omega]

theorem _root_.GaussianTensorProducts.Cycle.Tube.lt_width (i) : (n + 1) ^ 2 * (big (B i) + 1) + 1 ≤ Cycle.width n R B i := by
  have b := two_le_big (B i)
  grw [← le_width, ← one_le_big (R i), mul_one, ← show big (B i) + 1 + 1 ≤ big (B i) ^ 2 by nlinarith, ← sub_nonneg]
  ring_nf; positivity

theorem IsCut.exists_staysAtBoundedLattice_le (h : 𝒯.IsCut c (Cycle.width n R B) y) (b : Bounded R B) (s : 𝒯.Slim Υ)
    (late : ∀ i, ∀ p ∈ 𝒯.good i, ∀ σ, |σ - α i| ≤ 1 / 3 → Reaches (B i) (c i p) σ → finish (c i p) σ ≤ y i p ∧ y i p - finish (c i p) σ + densityTime (c i p) σ ≤ Υ i p) :
    ∃ u E, 𝒯.Slim u ∧ 𝒯.StaysAtBoundedLattice c B α (fun i p => y i p - u i p) E ∧ ∀ i, ∀ p ∈ 𝒯.good i, E i p ≤ Υ i p := by
  have n0 := n.cast_nonneg (α := ℝ)
  have b0 (i) := big_pos (B i)
  obtain ⟨D, d, first⟩ := h.exists_onset (L := (big <| B ·)) s b.big (fun i => le_trans (by gcongr <;> nlinarith [b0 i]) (lt_width i)) (α · - 1 / 3)
  obtain ⟨u, slim, next⟩ := h.exists_onset (L := fun i => (n + 1) * (big (B i) + 1)) s
    (K := fun i => max (n * (2 * big (B i))) (n * (4 * n ! * (n * (2 * big (B i)))))) (by bounded)
    (fun i => le_trans (by nlinarith [b0 i]) (lt_width i)) (α · + (1 / 3 + 1 / 200))
  simp only [big_big] at first
  obtain ⟨_, -, -, clean⟩ := h.clean
  have key (i p) (m : p ∈ 𝒯.good i) (lt : u i p < D i p) :
      ∃ g, MatrixInverseBounds (big (B i) + 1) (n * (2 * big (B i))) g ∧ |site g.1 - α i| ≤ 17 / 50 ∧ Lasts (c i p) g (y i p - D i p) (y i p - u i p) := by
    have z := slim.nonneg i p m
    obtain ⟨g, tall, lo, sub⟩ := (first i p m).2.2 (z.trans_lt lt)
    have no {t} {g : GL (Fin n) ℝ} (l : t < y i p - u i p) (a b) : site g.1 < α i + (1 / 3 + 1 / 200) := not_le.1 fun k =>
      ((next i p m).2.1 t g a k b).not_gt (lt_min (lt.trans_le (first i p m).1) (by linarith))
    refine ⟨g, tall, abs_le.2 ⟨by linarith, by linarith [no (by linarith) (tall.mono (by nlinarith [b0 i]) le_sup_left) sub]⟩,
      sharp_of_pos (h.sharp.pos i p m).choose_spec, by linarith, fun l => (clean i p m _ (by linarith)).1, fun k l => ?_⟩
    replace sub := sub.trans (points_mono _ k)
    refine subset_antisymm (fun v mem => by_contra fun o => ?_) sub
    obtain ⟨g', t, x, y⟩ := tall.exists_dilateBases sub mem o
    linarith [no l (t.mono (by nlinarith [b0 i]) le_sup_right) x, log_two_gt_d9]
  refine ⟨u, fun i p => max (D i p - u i p) 0, slim, ⟨⟨b, h.sub slim, by tame, fun i p m σ near reach => ?_⟩, fun i => n * (2 * big (B i)), by bounded, fun i p m z => ?_⟩,
    fun i p m => max_le (by linarith [(first i p m).1, slim.nonneg i p m]) (s.nonneg i p m)⟩
  · obtain ⟨pos, g, small, o : site g.1 = σ, e⟩ := reach.exists_span
    obtain ⟨l₁, l₂⟩ := late i p m σ near reach
    rw [abs_le] at near
    have mem : finish (c i p) σ - densityTime (c i p) σ ∈ timesAt (c i p) σ := mem_timesAt.2 ⟨le_rfl, by linarith⟩
    have lo := (first i p m).2.1 _ g (tall_big_of_isSmall small) (by linarith) (e _ mem).ge
    rw [min_eq_right (by linarith)] at lo
    have hi : u i p ≤ y i p - finish (c i p) σ := not_lt.1 fun lt => by
      obtain ⟨g', -, l, sub⟩ := (next i p m).2.2 (by linarith)
      rw [site] at l
      linarith [(basis_of_det mem (sub.trans (points_le_of_lt mem (by linarith))) g'.det_ne_zero (by linarith)).2]
    obtain ⟨g', -, -, L⟩ := key i p m (by linarith)
    have e := FormsAsCovers.Graph.GraphBandOrders.position_eq (L.mem (by linarith) (by linarith)) mem
    have a := e ▸ L.le_finish
    have b := (mem_timesAt.1 (e ▸ L.mem le_rfl L.lt)).1
    exact ⟨by linarith, (max_eq_left (by linarith)).trans (by linarith)⟩
  have lt : u i p < D i p := by simpa using z
  rw [max_eq_left (by linarith), sub_sub_sub_cancel_right]
  exact (key i p m lt).imp fun _ => .imp_left (·.mono le_rfl (le_big _))

theorem Ends.exists_staysAtBoundedLattice_of_ends (h : 𝒯.Ends c B α x E) : ∃ u U, 𝒯.Slim u ∧ 𝒯.StaysAtBoundedLattice c B α (fun i p => x i p - u i p) U ∧ ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ E i p :=
  h.isCut.exists_staysAtBoundedLattice_le h.bounded h.slim fun i p m σ a b => by simp [h.eq i p m σ a b]

theorem exists_staysAtBoundedLattice_of_ready (n : ℕ) (b : Bounded R B) : ∀ᶠ Q in wide R, ∀ (𝒯 : Theory R P) (c : ι → P → Chain n) y α, 𝒯.Ready c Q y →
    ∃ u E, 𝒯.Slim u ∧ 𝒯.StaysAtBoundedLattice c B α (fun i p => y i p - u i p) E := by
  filter_upwards [wide_ge (Cycle.bounded_width (n := n) b)] with Q le 𝒯 c y α h
  obtain ⟨Υ, s, top⟩ := h.ceiling
  have n0 := n.cast_nonneg (α := ℝ)
  have lt (i) : B i ≤ Q i ∧ n * big (B i) < Q i := by
    have b0 := big_pos (B i)
    constructor <;> nlinarith [le i, lt_width (n := n) (R := R) (B := B) i, mul_nonneg n0 b0.le, le_big (B i)]
  refine ((h.isCut.narrow (Cycle.bounded_width b) le).exists_staysAtBoundedLattice_le b s fun i p m σ _ reach => ⟨not_lt.1 fun l => ?_, top i p m σ (reach.mono (lt i).1)⟩).imp
    fun _ => .imp fun _ => .imp_right (·.1)
  obtain ⟨pos, g, small, -, e⟩ := reach.exists_span
  have mem : max (y i p) (finish (c i p) σ - densityTime (c i p) σ) ∈ timesAt (c i p) σ := mem_timesAt.2 ⟨le_sup_right, max_lt l (by linarith)⟩
  obtain ⟨_, k, ne, short⟩ := h.dirty i p m (Chain.isLowerSet_times _ 1 le_sup_left mem.2.1)
  obtain ⟨v, rfl⟩ := (e _ mem).le (points_mono _ le_sup_left k)
  suffices v = 0 by simp [this] at ne
  have b0 := big_pos (B i)
  replace lt := (lt i).2
  ext j
  have := norm_sum_le_of_le (E := ℝ) .univ fun l _ => norm_mul_le_of_le ((tall_big_of_isSmall small).2 j l) ((abs_le_norm _ l).trans short)
  change |g⁻¹.1.mulVec (g.1.mulVec (FormsAsCovers.Tube.ι v)) j| ≤ _ at this
  rw [Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec, FormsAsCovers.Tube.ι_apply] at this
  exact Int.abs_lt_one_iff.1 (mod_cast this.trans_lt (c := 1) (by simpa [← mul_assoc, mul_inv_lt_iff₀ (lt.trans_le' (by positivity))]))

end Theory
end GaussianTensorProducts
