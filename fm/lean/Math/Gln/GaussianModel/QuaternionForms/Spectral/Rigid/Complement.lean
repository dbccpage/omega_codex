import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Vanishing
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology

theorem ekeland_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → ℝ} (c : Continuous f) {C η : ℝ} (b : ∀ x, C ≤ f x) (p : 0 < η) (a : X) :
    ∃ x, f x + η * dist x a ≤ f a ∧ ∀ y, f x ≤ f y + η * dist y x := by
  let S x := {y | f y + η * dist y x ≤ f x}
  have T {x y z} (h : y ∈ S x) (k : z ∈ S y) : z ∈ S x := by simp only [S, mem_ofPred] at *; nlinarith [dist_triangle z y x]
  have (n : ℕ) x : ∃ y ∈ S x, ∀ z ∈ S x, f y ≤ f z + 1 / (n + 1) := by
    obtain ⟨_, ⟨y, m, rfl⟩, l⟩ := Real.lt_sInf_add_pos (s := f '' S x) ⟨_, x, by simp [S], rfl⟩ (Nat.one_div_pos_of_nat (n := n))
    exact ⟨y, m, fun z k => by grw [l, csInf_le ⟨C, forall_mem_image.2 fun x _ => b x⟩ (mem_image_of_mem f k)]⟩
  choose y m l using this
  let x : ℕ → X := Nat.rec a y
  have s : Summable fun n => dist (x n) (x n.succ) := summable_of_sum_range_le (c := (f a - C) / η) (by simp) fun n => by
    grw [le_div_iff₀' p, b (x n)]
    induction n with
    | zero => simp [x]
    | succ n h => have : f (x (n + 1)) + η * dist (x (n + 1)) (x n) ≤ f (x n) := m n _; rw [Finset.sum_range_succ, dist_comm]; linarith
  obtain ⟨z, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist s)
  have Z n : f z + η * dist z (x n) ≤ f (x n) := IsClosed.mem_of_tendsto (s := S (x n)) (isClosed_le (by fun_prop) (by fun_prop)) t <|
    eventually_atTop.2 ⟨n, Nat.le_induction (by simp [S]) fun i _ h => T h (m ..)⟩
  refine ⟨z, Z 0, fun w => (le_total ..).elim id fun h => le_add_of_le_of_nonneg (le_of_forall_pos_lt_add fun ε e => ?_) (by positivity)⟩
  obtain ⟨n, k⟩ := exists_nat_one_div_lt e
  have : f (x (n + 1)) ≤ _ := l n _ w (T (Z n) h)
  nlinarith [Z (n + 1), dist_nonneg (x := z) (y := x (n + 1))]

variable {k R E : Type} [OpField k] [NRing R] [VField E] {c : k →ᵣ R} {σ : R →+* 𝒪 E} {Φ : Formula R} {ε : ℝ} {u : 𝒪 E} {q : k}

theorem Formula.exists_gen (Φ : Formula R) (σ : R →+* 𝒪 E) : ∃ u, ∀ w, Φ.Mem σ w ↔ u ∣ w := by
  have : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩
  obtain ⟨g, f, D⟩ := Formula.exists_kernel ⟨Φ.κ, fun i j => σ (Φ.g i j), fun i => σ (Φ.src i), fun i => σ (Φ.tgt i)⟩
  replace D w : Φ.Mem σ w ↔ ∃ y : Φ.κ → 𝒪 E, (∀ k, g * y k = 0) ∧ ∑ k, f k * y k = w := D (.id _) w
  obtain ⟨e, -, o, -, z⟩ := exists_coimage g
  obtain ⟨x, m, d⟩ := exists_row_family .univ fun i : Φ.κ => ((f i * (1 - e) : 𝒪 E) : E)
  lift x to Φ.κ → 𝒪 E using fun i => v_const_nonneg (m i)
  refine ⟨∑ i : Φ.κ, f i * ((1 - e) * x i), fun w => ⟨fun h => ?_, fun ⟨y, h⟩ => h ▸ ((D _).2 ⟨_, by simp [← mul_assoc, mul_sub, o], rfl⟩).mul y⟩⟩
  obtain ⟨y, p, rfl⟩ := (D w).1 h
  refine Finset.dvd_sum fun i l => dvd_trans (b := f i * (1 - e)) (𝒪.coe_divides.1 ?_) ⟨y i, by simp [mul_assoc, sub_mul, z _ (p i)]⟩
  rw [← 𝒪.incl_apply, map_sum]; simpa [mul_assoc] using d i l

variable (c σ) in
def bar : k →+* Res E := red.toRingHom.comp (σ.comp c.toRingHom)

@[simp] theorem red_const : red (σ (c q)) = bar c σ q := rfl
@[simp] theorem rank_bar : ‖bar c σ q‖ = ‖q‖ := rank_ringHom ..
theorem rank_bar_mul (x) : ‖bar c σ q * x‖ ≤ ‖q‖ := (rank_mul_le_left ..).trans rank_bar.le
@[fun_prop] theorem continuous_bar : Continuous (bar c σ) := (AddMonoidHomClass.isometry_of_norm _ fun _ => rank_bar).continuous

variable (c σ) in
def defect (x : Res E) (q : k) : ℝ := ‖q‖ + ‖x‖ - 2 * ‖bar c σ q * x‖

theorem defect_nonneg (x q) : 0 ≤ defect c σ x q := by unfold defect; linarith [rank_bar_mul (c := c) (σ := σ) (q := q) x, rank_mul_le_right (bar c σ q) x]
theorem continuous_defect (x) : Continuous (defect c σ x) := by unfold defect; fun_prop

namespace Transverse
variable (T : Transverse c σ)
include T

theorem shrink (G : ∀ w, Φ.Mem σ w ↔ u ∣ w) (l : ‖bar c σ q * red u‖ < ‖q‖) (p : 0 < ε) (o : ε ≤ 1) :
    ∃ q', ∃ t > 0, dist q' q ≤ t ∧ ‖q'‖ = ‖q‖ - t ∧ ‖bar c σ q * red u‖ ≤ ‖bar c σ q' * red u‖ + ε * t := by
  have N w : ((Φ.comp (.one 0 1 (c q))).comp (.one 0 (c q) 1)).Mem σ w ↔ ∃ y, u ∣ y ∧ σ (c q) * y = σ (c q) * w := by simp [Formula.mem_comp_one, G]
  obtain ⟨d, n, h⟩ := T _ (fun m => l.not_ge <| by
    obtain ⟨_, ⟨y, rfl⟩, e⟩ := (N _).1 m
    have := rank_mul_le_left (red (σ (c q) * u)) (red y)
    rw [← map_mul, mul_assoc, e] at this
    simpa using this) _ (half_pos p)
  obtain ⟨r, Q⟩ := OpField.regular q
  replace h z a (e : bar c σ q * (bar c σ d * z - red u * a) = 0) : ‖bar c σ d * z‖ ≤ ε / 2 * ‖d‖ := by
    obtain ⟨w, W⟩ := red_surjective (bar c σ d * z - red u * a)
    obtain ⟨a, rfl⟩ := red_surjective a
    have : red (u * a + σ (c (1 - r * q)) * w) = bar c σ d * z := by simp [W, sub_mul, mul_assoc, e]
    refine this ▸ h _ ((N _).2 ⟨_, ⟨a, rfl⟩, ?_⟩) ⟨z, this⟩
    simp only [mul_add, ← mul_assoc, ← map_mul, mul_one_sub, Q]; simp
  obtain ⟨b, B⟩ := OpField.regular (q * d)
  have big : ‖d‖ ≤ 2 * ‖q * d‖ := by
    have := h (bar c σ (1 - b * (q * d))) 0 (by simp only [mul_zero, sub_zero, ← map_mul]; rw [← mul_assoc, mul_one_sub, ← mul_assoc _ b, B]; simp)
    rw [← map_mul, rank_bar, mul_one_sub, ← mul_assoc] at this
    nlinarith [norm_sub_norm_le d (d * b * (q * d)), rank_mul_le_right (d * b) (q * d), norm_nonneg d]
  refine ⟨(1 - q * d * b) * q, ‖q * d‖, by linarith [norm_pos_iff.2 n], by simpa [sub_mul, mul_assoc] using rank_mul_le_left (q * d) (b * q),
    by rw [rank_one_sub_mul (by rw [← mul_assoc, B]) (mul_assoc ..).symm, rank_mul_quasi B], ?_⟩
  set Y := bar c σ ((1 - q * d * b) * q) * red u
  obtain ⟨y, e⟩ := OpField.regular Y
  have Z : Y * (1 - y * Y) = 0 := by rw [mul_one_sub, ← mul_assoc, e, sub_self]
  generalize hz : 1 - y * Y = z at Z
  replace Z : bar c σ q * (bar c σ d * (bar c σ (b * q) * red u * z) - red u * z) = 0 := by
    simp only [Y, map_mul, map_sub, map_one] at Z ⊢; linear_combination (norm := noncomm_ring) -Z
  have := (rank_mul_le_right (bar c σ q) _).trans (h _ _ Z)
  rw [mul_sub, sub_eq_zero] at Z
  rw [Z, ← hz, ← mul_assoc, mul_one_sub, ← mul_assoc] at this
  nlinarith [(norm_sub_norm_le ..).trans this, rank_mul_le_right (bar c σ q * red u * y) Y]

theorem exists_onto (G : ∀ w, Φ.Mem σ w ↔ u ∣ w) (n : red u ≠ 0) : ∃ q, 0 < ‖q‖ ∧ ‖q‖ ≤ ‖bar c σ q * red u‖ := by
  have p : 0 < ‖red u‖ / 4 := by positivity
  obtain ⟨q, a, b⟩ := ekeland_variational_principle (f := fun q => 3 * (‖red u‖ / 4) * ‖q‖ - ‖bar c σ q * red u‖) (by fun_prop) (C := 0 - 1)
    (fun q => sub_le_sub (by positivity) (rank_le_one _)) p 1
  refine ⟨q, ?_, not_lt.1 fun l => ?_⟩
  · simp only [map_one, one_mul, norm_one] at a
    nlinarith [rank_bar_mul (c := c) (σ := σ) (q := q) (red u), dist_nonneg (x := q) (y := 1), norm_nonneg q]
  · obtain ⟨q', t, h, i, j, k⟩ := T.shrink G l p (by linarith [rank_le_one (red u)])
    nlinarith [b q']

theorem exists_near (G : ∀ w, Φ.Mem σ w ↔ u ∣ w) (a : k) : ∃ q, defect c σ (red u) q ≤ 0 ∧ dist q a ≤ 4 * defect c σ (red u) a := by
  obtain ⟨q, near, b⟩ := ekeland_variational_principle (continuous_defect (c := c) (σ := σ) (red u)) (defect_nonneg _) (η := 1 / 4) (by simp) a
  refine ⟨q, ?_, by linarith [defect_nonneg (c := c) (σ := σ) (red u) q]⟩
  unfold defect at b ⊢
  have onto : ‖q‖ ≤ ‖bar c σ q * red u‖ := not_lt.1 fun l => by
    obtain ⟨q', t, h, i, j, k⟩ := T.shrink G l (ε := 1 / 4) (by simp) (by norm_num)
    linarith [b q']
  suffices ‖red u‖ ≤ ‖q‖ by linarith
  obtain ⟨x, X⟩ := (Φ.comp (.one (c q) 1 1)).exists_gen σ
  have X' w : x ∣ w ↔ σ (c q) * w = 0 ∧ u ∣ w := by simp [← X, Formula.mem_comp_one, G]
  have zero : red x = 0 := by_contra fun n => by
    obtain ⟨p, pos, P⟩ := T.exists_onto X n
    obtain ⟨z, y, rfl⟩ := (X' x).1 dvd_rfl
    obtain ⟨γ, g⟩ := (serves_id k).exists_generic (to_countable {q, p})
    obtain ⟨s, t, S, U⟩ : ∃ s t, q = s * (q + γ * p) ∧ p = t * (q + γ * p) := g.column
    replace z : bar c σ q * red u * red y = 0 := by simpa [mul_assoc] using congrArg red z
    have F := rank_frobenius (bar c σ s) (bar c σ (q + γ * p) * red u) (red y)
    have H := rank_mul_le_right (bar c σ t) (bar c σ (q + γ * p) * red u * red y)
    simp only [← mul_assoc, ← map_mul (bar c σ), ← S, ← U, z, norm_zero, map_mul red] at F H P
    have := b (q + γ * p)
    rw [dist_self_add_left] at this
    linarith [norm_add_le q (γ * p), rank_mul_le_right γ p]
  obtain ⟨r, Q⟩ := OpField.regular q
  have Q' : σ (c q) * σ (c (r * q)) = σ (c q) := by simp only [← map_mul, ← mul_assoc, Q]
  obtain ⟨y, Y⟩ := mul_dvd_mul_left (σ (c q)) <| dvd_of_rks (e := σ (c (r * q))) (y := u) (by simp only [← map_mul]; rw [mul_assoc, ← mul_assoc q, Q]) <| by
    refine ((rank_ringHom ((𝒪.incl E).toRingHom.comp (σ.comp c.toRingHom)) (r * q)).trans_le (rank_mul_le_right ..)).trans (onto.trans ?_)
    rw [← 𝒪.coe_mul, ← rank_red, ← red_const, ← Q', ← map_mul, mul_assoc, map_mul red]; exact rank_mul_le_right ..
  rw [← mul_assoc, Q'] at Y
  have := map_dvd red ((X' (u - u * y * σ (c (r * q)) * u)).2 ⟨by simp only [mul_sub, ← mul_assoc, ← Y, Q', sub_self], by simp [mul_assoc]⟩)
  rw [zero, zero_dvd_iff, map_sub, sub_eq_zero] at this
  grw [this, map_mul, map_mul, rank_mul_le_mid, red_const, rank_bar, rank_mul_le_right]

theorem exists_complement {P : 𝒪 E} (C : ℝ)
    (h : ∀ ε > 0, ∃ Φ : Formula R, (∃ w, Φ.Mem σ w ∧ rks 0 (P - w : E) ≤ C * ε) ∧ ∀ w, Φ.Mem σ w → rks 0 ((1 - P) * w : E) ≤ C * ε) :
    ∃ e, e * e = e ∧ ‖e‖ = ‖red P‖ ∧ ‖bar c σ e * red P‖ = ‖e‖ := by
  obtain ⟨q, -, b⟩ := ekeland_variational_principle (continuous_defect (c := c) (σ := σ) (red P)) (defect_nonneg _) (η := 1 / 8) (by simp) 0
  have D : defect c σ (red P) q ≤ 9 * (C * 0) := by
    refine ge_of_tendsto (x := 𝓝[>] 0) ((((tendsto_id.const_mul C).const_mul 9)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε p => ?_)
    obtain ⟨Φ, ⟨w, W, A⟩, B⟩ := h ε p
    obtain ⟨u, G⟩ := Φ.exists_gen σ
    obtain ⟨y, rfl⟩ := (G w).1 W
    have K {x y z : 𝒪 E} (h : rks 0 (x - y * z : E) ≤ C * ε) a : ‖a * red x‖ ≤ ‖a * red y‖ + C * ε := by
      grw [← h, ← 𝒪.coe_mul, ← 𝒪.coe_sub, ← rank_red, ← rank_mul_le_right a (red (_ - _)), ← rank_mul_le_left (a * red y) (red z), ← norm_add_le]
      simp [mul_sub, mul_assoc]
    replace A := K A
    replace B := K (x := u) (y := P) (z := u) (by simpa [sub_mul] using B u ((G u).2 dvd_rfl))
    obtain ⟨r, z, n⟩ := T.exists_near G q
    have := b r
    have a := A 1
    have b := B 1
    simp only [defect, one_mul, id] at *
    linarith [A (bar c σ q), B (bar c σ r)]
  obtain ⟨r, Q⟩ := OpField.regular q
  have := rank_mul_le_right (bar c σ q) (bar c σ (r * q) * red P)
  rw [← mul_assoc, ← map_mul, ← mul_assoc, Q] at this
  have a := rank_bar_mul (c := c) (σ := σ) (q := q) (red P)
  have b := rank_mul_le_right (bar c σ q) (red P)
  have e := rank_quasi_mul Q
  unfold defect at D
  exact ⟨r * q, by rw [mul_assoc, ← mul_assoc q, Q], by linarith, (rank_bar_mul _).antisymm (by linarith)⟩

end Transverse
end QuaternionForms.Rigid
