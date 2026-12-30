import Mathlib.Analysis.Real.Pi.Bounds
import Gln.GaussianModel.SteinbergForms.Descent.Angles.Main
import Gln.GaussianModel.SteinbergForms.Descent.Angles.ProductsStretches

noncomputable section

namespace SteinbergForms.Descent.Sample
open SteinbergRankThree.Picard.Slices Angles Triangles Angle Filter Topology Real MeasureTheory

variable {C C' ν : Type*} [Triangles C] [Triangles C'] (σ : Angles C) {ρ : Angles C} (E : C) {θ η t : ℝ}

def deg (n : ℤ) : ℝ := σ.h (n * π - π / 2) E

theorem deg_nonneg (n) : 0 ≤ deg σ E n := h_nonneg ..

theorem sum_deg_le (m : η ∈ Set.Icc 0 (π / 2)) (s : Finset ℤ) (A : Set ℝ) (l : ∀ n ∈ s, Set.Ioc (n * π - π / 2 - η) (n * π - π / 2 + η) ⊆ A) :
    2 * sin η * ∑ n ∈ s, deg σ E n ≤ ∫ t in A, σ.h t E := by
  refine le_trans ?_ (setIntegral_mono_set (s := ⋃ n ∈ s, Set.Ioc (n * π - π / 2 - η) (n * π - π / 2 + η))
    (σ.integrable_h E).integrableOn (.of_forall fun _ => h_nonneg ..) (Set.iUnion₂_subset l).eventuallyLE)
  rw [integral_biUnion_finset _ (by simp) ?_ fun _ _ => (σ.integrable_h E).integrableOn, Finset.mul_sum]
  · refine Finset.sum_le_sum fun n _ => (σ.h_le_sub E m _).trans_eq ?_
    rw [above_sub_above, intervalIntegral.integral_of_le (by linarith [m.1])]
  refine fun a _ b _ n => Set.disjoint_left.2 fun t p q => n ?_
  have x : (a : ℝ) < b + 1 := by nlinarith [p.1, q.2, m.2, pi_pos]
  have y : (b : ℝ) < a + 1 := by nlinarith [p.2, q.1, m.2, pi_pos]
  norm_cast at x y; omega

theorem sum_deg_le_mass (s : Finset ℤ) : ∑ n ∈ s, deg σ E n ≤ σ.mass E := by
  have := sum_deg_le σ E ⟨pi_div_two_pos.le, le_rfl⟩ s .univ (by simp)
  rw [sin_pi_div_two, setIntegral_univ] at this; rw [mass]; linarith

theorem sum_deg_le_tails (s : Finset ℤ) (z : 0 ∉ s) : ∑ n ∈ s, deg σ E n ≤ 2 * (σ.above 1 E + σ.below (-1) E) := by
  have p := pi_gt_three
  have x := sum_deg_le σ E (η := 1 / 2) ⟨by norm_num, by linarith⟩ s (.Ioi 1 ∪ .Iio (-1 - π)) fun n m t i => by
    obtain l | l : 1 ≤ n ∨ n ≤ -1 := by grind
    · left; rify at l; exact lt_of_le_of_lt (by nlinarith) i.1
    · right; rify at l; exact lt_of_le_of_lt i.2 (by nlinarith)
  rw [setIntegral_union (by grind) measurableSet_Iio (σ.integrable_h E).integrableOn (σ.integrable_h E).integrableOn] at x
  have := mul_le_mul_of_nonneg_right (le_two_mul_sin (η := 1 / 2) (by norm_num)) (Finset.sum_nonneg (s := s) fun n _ => deg_nonneg σ E n)
  rw [above, below]; linarith

theorem h_le_two_above (l : θ + 1 / 2 ≤ t) : σ.h t E ≤ 2 * σ.above θ E := by
  have := mul_le_mul_of_nonneg_right (le_two_mul_sin (η := 1 / 2) (by norm_num)) (σ.h_nonneg t E)
  linarith [σ.h_le_above E ⟨by norm_num, by linarith [pi_gt_three]⟩ l]

theorem h_le_two_below (l : t + π + 1 / 2 ≤ θ) : σ.h t E ≤ 2 * σ.below θ E := by
  have := mul_le_mul_of_nonneg_right (le_two_mul_sin (η := 1 / 2) (by norm_num)) (σ.h_nonneg t E)
  linarith [σ.h_le_below E ⟨by norm_num, by linarith [pi_gt_three]⟩ l]

theorem abs_deg_sub_le : |deg σ E 0 - (σ.Z E).re| ≤ 2 * (σ.above 1 E + σ.below (-1) E) := by
  have p := pi_gt_three
  have m : (1 / 2 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨by norm_num, by linarith⟩
  have a := σ.abs_χ_sub_le_above E (θ := 1) (t := π / 2) m (by linarith)
  have b := σ.abs_χ_le_below E (θ := -1) (t := -(π / 2)) m (by linarith)
  grw [← le_two_mul_sin (by norm_num)] at a b
  rw [show deg σ E 0 - (σ.Z E).re = σ.χ (-(π / 2)) E + (σ.χ (π / 2) E - σ.lin (π / 2) E) by simp [deg, h, lin]; ring_nf]
  grw [abs_add_le]; linarith

theorem dev_le_two_mul_mass_sub_deg : dev σ 0 E ≤ 2 * (σ.mass E - deg σ E 0) := by
  have a := σ.h_le_sub E ⟨pi_div_two_pos.le, le_rfl⟩ (-(π / 2))
  have b := σ.above_add_below (-π) E
  simp only [dev, deg, sin_pi_div_two] at *; ring_nf at *; linarith

theorem deviation_le_add₂ (θ t : ℝ) : dev σ t E ≤ dev σ θ E + |t - θ| * σ.mass E := by
  unfold dev; obtain l | l := le_total θ t
  · rw [abs_of_nonneg (by linarith)]; linarith [σ.above_anti E l, σ.below_le_add E l]
  · rw [abs_of_nonpos (by linarith)]; linarith [σ.below_mono E l, σ.above_le_add E l]

section
variable {σ E} (z : ∀ n : ℤ, σ.h (n * π) E = 0)
include z

theorem h_le_cos (n : ℤ) (l : |t| ≤ π / 2) : σ.h (n * π - π / 2 - t) E ≤ cos t * deg σ E n := by
  have p := pi_pos
  obtain ⟨_, _⟩ := abs_le.1 l
  obtain l | l := le_total t 0
  · have := σ.convex_h E (a := n * π - π / 2) (b := n * π - π / 2 - t) (c := n * π) (by linarith) (by linarith) (by linarith)
    rwa [z, sub_sub_cancel, sub_sub, sub_sub_cancel, add_comm _ t, sin_add_pi_div_two, sin_pi_div_two, one_mul, mul_zero, add_zero, add_comm, ← sub_sub] at this
  · have := σ.convex_h E (a := (n - 1 : ℤ) * π) (b := n * π - π / 2 - t) (c := n * π - π / 2) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
    rw [z, sub_right_comm _ t, show n * π - π / 2 - (n - 1 : ℤ) * π = π / 2 by push_cast; ring] at this
    simpa [sin_pi_div_two_sub, deg] using this

theorem mass_le_of_real {f : ℤ → ℝ} {x : ℝ} (s : HasSum f x) (l : ∀ n, deg σ E n ≤ f n) : σ.mass E ≤ x := by
  have p := pi_pos
  have step (n : ℤ) : σ.above (n * π) E ≤ σ.above ((n + 1 : ℤ) * π) E + 2 * f (n + 1) := by
    have a := σ.above_le_tan E (θ := n * π) (t := (n + 1 : ℤ) * π - π / 2) (by push_cast; linarith) (by push_cast; linarith)
    have b := σ.above_le_tan E (θ := (n + 1 : ℤ) * π - π / 2) (t := (n + 1 : ℤ) * π) (by linarith) (by linarith)
    rw [z, show ((n + 1 : ℤ) * π - π / 2 - n * π) / 2 = π / 4 by push_cast; ring, tan_pi_div_four] at a
    rw [z, sub_sub_cancel, show π / 2 / 2 = π / 4 by ring, tan_pi_div_four] at b
    have := l (n + 1); rw [deg] at this; linarith
  obtain ⟨a, ha⟩ := ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const p |>.atBot_add (tendsto_const_nhds (x := π)) |>.eventually (σ.below_atBot E)).exists
  obtain ⟨b, hb, ab⟩ := (((tendsto_intCast_atTop_atTop.atTop_mul_const p).eventually (σ.above_atTop E)).and (eventually_ge_atTop a)).exists
  have key : σ.above (a * π) E ≤ σ.above (b * π) E + 2 * ∑ n ∈ Finset.Ioc a b, f n := by
    clear hb; induction b, ab using Int.leInduction with
    | base => simp
    | succ b l ih => rw [← Finset.insert_Ioc_right_eq_Ioc_add_one l, Finset.sum_insert (by simp)]; linarith [step b]
  have := sum_le_hasSum (Finset.Ioc a b) (fun n _ => (deg_nonneg ..).trans (l n)) s
  simp only [id] at ha; linarith [σ.above_add_below (a * π) E]
end

theorem exists_cross {w : ℝ} (p : 0 ≤ w) (l : w < π) : ∃ M > 0, ∀ {C : Type 1} [Triangles C] (σ : Angles C) (θ E),
    σ.above θ E ≤ M * (σ.above (θ + w) E + σ.h θ E) ∧ σ.below θ E ≤ M * (σ.below (θ - w) E + σ.h (θ - π) E) := by
  obtain ⟨η, e⟩ : ∃ η, η = (π - w) / 2 := ⟨_, rfl⟩
  have m : η ∈ Set.Icc 0 (π / 2) := ⟨by linarith, by linarith⟩
  have s : 0 < 2 * sin η := mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have t : 0 < tan ((w + η) / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have key {a x y : ℝ} (p : 0 ≤ a) (q : 0 ≤ x) (u : 2 * sin η * y ≤ a) :
      a + tan ((w + η) / 2) * (x + y) ≤ (1 + tan ((w + η) / 2) * (1 + (2 * sin η)⁻¹)) * (a + x) := by
    grw [(le_inv_mul_iff₀ s).2 u]; generalize 2 * sin η = c at s; rw [← sub_nonneg]; generalize tan _ = d at t; ring_nf; positivity
  refine ⟨1 + tan ((w + η) / 2) * (1 + (2 * sin η)⁻¹), by positivity, fun σ θ E => ⟨?_, ?_⟩⟩
  · have := σ.above_le_tan E (θ := θ) (t := θ + w + η) (by linarith) (by linarith)
    rw [show θ + w + η - θ = w + η by ring] at this
    linarith [key (above_nonneg ..) (σ.h_nonneg θ E) (σ.h_le_above E (θ := θ + w) m le_rfl), σ.above_anti E (by linarith : θ + w ≤ θ + w + η)]
  · have := σ.above_le_tan E (θ := θ - w - η - π) (t := θ - π) (by linarith) (by linarith)
    rw [show θ - π - (θ - w - η - π) = w + η by ring] at this
    have a := σ.above_add_below (θ - w - η - π) E
    have b := σ.above_add_below (θ - π) E
    rw [sub_add_cancel] at a b
    linarith [key (below_nonneg ..) (σ.h_nonneg (θ - π) E) (σ.h_le_below E (θ := θ - w) (t := θ - w - η - π) m (by linarith)),
      σ.below_mono E (by linarith : θ - w - η ≤ θ - w)]

theorem exists_mass_le : ∃ M > 0, ∀ {C : Type 1} [Triangles C] (σ : Angles C) (θ E), σ.mass E ≤ M * (σ.above θ E + σ.below (θ + 1 / 4) E) := by
  have p := pi_gt_three
  obtain ⟨M, _, l⟩ := exists_cross (w := π - 1 / 8) (by linarith) (by linarith)
  refine ⟨1 + 4 * M, by positivity, fun σ θ E => ?_⟩
  have a := (l σ (θ + 1 / 8 + π) E).2
  have b := σ.h_le_above E (θ := θ) (η := 1 / 8) ⟨by norm_num, by linarith⟩ le_rfl
  grw [← le_two_mul_sin (by norm_num)] at b; swap; exact h_nonneg ..
  rw [add_sub_cancel_right, show θ + 1 / 8 + π - (π - 1 / 8) = θ + 1 / 4 by ring] at a
  linear_combination (a + 8 * M * b - σ.above_add_below (θ + 1 / 8) E + σ.above_anti E (by linarith : θ ≤ θ + 1 / 8) + σ.above_nonneg θ E +
    (2 + 7 * M) * σ.below_nonneg (θ + 1 / 4) E) / 2

theorem χ_eq_of_le {σ : Angles C} {ρ : Angles C'} (H : σ.HasCuts) (F : C → C') (tri : ∀ {A E Q}, Tri A E Q → Tri (F A) (F E) (F Q))
    (z : ∀ E, ρ.Z (F E) = σ.Z E) (l : ∀ θ E, ρ.χ θ (F E) ≤ σ.χ θ E) (θ E) : ρ.χ θ (F E) = σ.χ θ E := by
  have o (θ) : ρ.χ θ (F zero) = 0 := by
    have := ρ.h_nonneg θ (F zero); rw [h] at this; linarith [l θ zero, l (θ + π) zero, σ.χ_zero θ, σ.χ_zero (θ + π)]
  let τ : Angles C := ⟨fun E => ρ.Z (F E), fun θ E => ρ.χ θ (F E), fun T => ρ.Z_add (tri T), fun T => ρ.χ_le (tri T), o, fun θ E => by
    have T := (tri (rotate.2 (tri_zero (shift E)))).next
    have a := ρ.χ_le T θ
    have b := ρ.χ_le T.next θ
    simp only [χ_shift, o] at a b; linarith, fun _ => ρ.convex _, fun _ => ρ.χ_atBot _, fun _ => ρ.χ_atTop _⟩
  exact (l θ E).antisymm ((H.le (ρ := τ) ((Moves.of_le (ρ := τ) ⟨z, l⟩).mono (by linarith [pi_pos]) pi_pos.le) fun E => (z E).symm).2 θ E)

def Nil (l : Filter ν) (c f : ν → ℝ) : Prop := ∀ ε > 0, ∀ᶠ x in l, f x ≤ ε * |c x|

def Bdd (l : Filter ν) (c f : ν → ℝ) : Prop := ∃ M > 0, ∀ᶠ x in l, f x ≤ M * |c x|

variable {l : Filter ν} {c f g : ν → ℝ} {M : ℝ}

theorem Nil.mono (H : Nil l c g) (u : ∀ x, f x ≤ g x) : Nil l c f := fun ε p => (H ε p).mono fun x => (u x).trans
theorem Bdd.mono (H : Bdd l c g) (u : ∀ x, f x ≤ g x) : Bdd l c f := H.imp fun _ H => ⟨H.1, H.2.mono fun x => (u x).trans⟩
theorem Nil.bdd (H : Nil l c f) : Bdd l c f := ⟨1, one_pos, H 1 one_pos⟩
theorem Bdd.self : Bdd l c c := ⟨1, one_pos, by simp [le_abs_self]⟩
theorem Nil.zero : Nil l c fun _ => 0 := fun _ _ => .of_forall fun _ => by positivity

theorem Nil.add (H : Nil l c f) (K : Nil l c g) : Nil l c fun x => f x + g x := fun ε p => by
  filter_upwards [H _ (half_pos p), K _ (half_pos p)] with x _ _; linarith

theorem Bdd.add : Bdd l c f → Bdd l c g → Bdd l c fun x => f x + g x := fun ⟨M, _, H⟩ ⟨N, _, K⟩ =>
  ⟨M + N, by positivity, by filter_upwards [H, K] with x _ _; linarith⟩

theorem Nil.mul (H : Nil l c f) (p : 0 ≤ M) : Nil l c fun x => M * f x := fun ε e => by
  obtain ⟨δ, q, u⟩ := exists_pos_mul_lt e M
  filter_upwards [H δ q] with x h; grw [h, ← u, mul_assoc]

theorem Bdd.mul (H : Bdd l c f) (p : 0 ≤ M) : Bdd l c fun x => M * f x := let ⟨N, _, H⟩ := H
  ⟨M * N + 1, by positivity, H.mono fun x h => by dsimp only; grw [h]; linarith [abs_nonneg (c x)]⟩

theorem Nil.sum {β : Type*} {s : Finset β} {f : β → ν → ℝ} (H : ∀ b ∈ s, Nil l c (f b)) : Nil l c fun x => ∑ b ∈ s, f b x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f (Nil l c) (fun _ _ => .add) .zero H

theorem Bdd.sum {β : Type*} {s : Finset β} {f : β → ν → ℝ} (H : ∀ b ∈ s, Bdd l c (f b)) : Bdd l c fun x => ∑ b ∈ s, f b x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f (Bdd l c) (fun _ _ => .add) Nil.zero.bdd H

theorem Bdd.nil (H : Bdd l c g) (K : ∀ ε > 0, ∃ u, Nil l c u ∧ ∀ x, f x ≤ ε * g x + u x) : Nil l c f := fun ε e => by
  obtain ⟨M, _, H⟩ := H
  obtain ⟨u, K, k⟩ := K (ε / 2 / M) (by positivity)
  filter_upwards [H, K _ (half_pos e)] with x a b; grw [k, a, b]; exact le_of_eq (by field)

theorem Bdd.small (H : Bdd l c g) (p : ∀ x, 0 ≤ g x) (t : Tendsto f l (𝓝 0)) : Nil l c fun x => f x * g x := fun ε e => by
  obtain ⟨M, _, H⟩ := H
  filter_upwards [H, t.eventually_le_const (by positivity : 0 < ε / M)] with x a b
  have := p x; grw [b, a]; exact le_of_eq (by field)

theorem Nil.trans (H : Nil l g f) (K : Bdd l c fun x => |g x|) : Nil l c f := fun ε e => by
  obtain ⟨M, _, K⟩ := K
  filter_upwards [H (ε / M) (by positivity), K] with x a b; grw [a, b]; exact le_of_eq (by field)

theorem Bdd.trans : Bdd l g f → (Bdd l c fun x => |g x|) → Bdd l c f := fun ⟨M, _, H⟩ ⟨N, _, K⟩ =>
  ⟨M * N, by positivity, by filter_upwards [H, K] with x a b; grw [a, b, mul_assoc]⟩

theorem nil_iff {𝕜 : Type*} [RCLike 𝕜] {f : ν → 𝕜} {z : 𝕜} (p : ∀ x, 0 < c x) : (Nil l c fun x => ‖f x - z * c x‖) ↔ Tendsto (fun x => f x / c x) l (𝓝 z) := by
  refine (forall₂_congr fun ε _ => eventually_congr (.of_forall fun x => ?_)).trans Metric.nhds_basis_closedBall.tendsto_right_iff.symm
  dsimp only; rw [mem_closedBall_iff_norm, div_sub' (by simpa using (p x).ne'), norm_div, RCLike.norm_ofReal, div_le_iff₀ (abs_pos.2 (p x).ne'), mul_comm z]

end SteinbergForms.Descent.Sample
