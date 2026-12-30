import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.Cutoff.Potential

noncomputable section

namespace SteinbergRankThree.Coordinates.Cutoff
open Real Finset

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {z z' : Fin 3 → F} {B e r : ℝ} {m n k s t : ℕ} {x : Row} {ζ : F}

theorem node_succ (m k : ℕ) : node (m + 1) (k * ℓ ^ 3) = node m k := funext fun j => by
  have o := (Fact.out : ℓ.Prime).one_lt
  have e {k n} (l : k ≤ n) : ∑ t ∈ range k, k / ℓ ^ (3 * t + j) % ℓ * ℓ ^ t = ∑ t ∈ range n, k / ℓ ^ (3 * t + j) % ℓ * ℓ ^ t := by
    refine sum_subset (range_mono l) fun t _ n => ?_
    have := Nat.lt_pow_self (n := 3 * t + j) o
    rw [Nat.div_eq_of_lt (by simp at n; omega)]; simp
  have a : k * ℓ ^ 3 / ℓ ^ (3 * 0 + j.1) % ℓ = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_div_of_mul_dvd ((pow_dvd_pow ℓ (m := 3 * 0 + j.1 + 1) (by omega)).mul_left k))
  have b (t) : k * ℓ ^ 3 / ℓ ^ (3 * (t + 1) + j.1) = k / ℓ ^ (3 * t + j.1) := by
    rw [mul_add_one, add_right_comm, pow_add ℓ (3 * t + j.1) 3, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [node, node, e (Nat.le_succ _), e (Nat.le_mul_of_pos_right k (m := ℓ ^ 3) (by positivity)), sum_range_succ']
  simp only [a, b, zero_mul, add_zero]
  simp only [pow_succ _ m, Nat.pow_succ, ← mul_assoc, ← sum_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (NeZero.ne _)

theorem node_add (m s k : ℕ) : node (m + s) (k * ℓ ^ (3 * s)) = node m k := by
  induction s with
  | zero => simp
  | succ s a => rw [mul_add_one, pow_add, ← mul_assoc, ← add_assoc, node_succ, a]

def outer (s k : ℕ) : Finset ℕ := {t ∈ range (k * ℓ ^ (3 * s)) | ¬ℓ ^ (3 * s) ∣ t}

theorem node_notMem (o : t ∈ outer s k) : node (m + s) t ∉ levelSubgroup₈ m := fun c =>
  (mem_filter.1 o).2 <| Nat.modEq_zero_iff_dvd.1 <| (norm_node_sub_le (m := m + s)).1 <| by
    simpa [show node (m + s) 0 = 0 from funext fun j => by simp [node], pow_add, NeZero.ne] using mem_rowBall_iff_norm_le.1 c

def factor (z : Fin 3 → F) (m s k : ℕ) (ζ : F) : F := ∏ t ∈ outer s k, (ζ - dot z (node (m + s) t)) / dot z (node m k - node (m + s) t)

theorem binomNorm_add (z : Fin 3 → F) (m s n x r) : binomNorm z (m + s) (n * ℓ ^ (3 * (m + s))) x r = binomNorm z m (n * ℓ ^ (3 * m)) x r *
    ∏ t ∈ outer s (n * ℓ ^ (3 * m)), max r ‖dot z (x - node (m + s) t)‖ / ‖dot z (node m (n * ℓ ^ (3 * m)) - node (m + s) t)‖ := by
  have p := Nat.pos_of_neZero (ℓ ^ (3 * s))
  rw [mul_add, pow_add, ← mul_assoc]
  generalize n * ℓ ^ (3 * m) = k
  rw [binomNorm, node_add, ← prod_filter_mul_prod_filter_not _ (ℓ ^ (3 * s) ∣ ·)]
  congr 1
  refine (prod_bij (fun t _ => t * ℓ ^ (3 * s)) (by simp [p]) (by simp [NeZero.ne]) (fun t a => ?_) (by simp [node_add])).symm
  obtain ⟨a, u, rfl⟩ := mem_filter.1 a
  exact ⟨u, by simpa [mul_comm k, p] using a, mul_comm ..⟩

theorem lt_norm_of_notMem (h : HasBoundedDistortion z B) (l : B * r ≤ ℓ ^ m) (c : x ∈ levelSubgroup₈ m) {y} (o : y ∉ levelSubgroup₈ m) : r < ‖dot z (x - y)‖ := by
  have := h.pos
  contrapose! o
  simpa using sub_mem c (mem_rowBall_iff_norm_le.2 (by grw [(h _).2, o, l]) : x - y ∈ levelSubgroup₈ m)

theorem error_mono (l : k ≤ n * ℓ ^ (3 * m)) (E : slack B * log (↑(n * ℓ ^ (3 * (m + s))) + 2) ≤ e) : slack B * log (k + 2) ≤ e := by
  grw [← E, l]; gcongr; exacts [NeZero.one_le, le_self_add]

variable [IsUltrametricDist F] (h : HasBoundedDistortion z B)
include h

theorem norm_factor_eq (l : B ≤ ℓ ^ m) (c : x ∈ levelSubgroup₈ m) (E : ∀ x, ‖dot z' x‖ = ‖dot z x‖) (o : ‖ζ‖ ≤ 1) :
    ‖factor z' m s k (dot z' x + ζ)‖ = ‖factor z m s k (dot z x)‖ := by
  simp only [factor, norm_prod, norm_div, add_sub_right_comm, ← map_sub, E]
  refine prod_congr rfl fun t a => ?_
  have b := o.trans_lt (lt_norm_of_notMem h (by simpa) c (node_notMem a))
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (E _ ▸ b.ne'), E, max_eq_left b.le]

variable (E : slack B * log (↑(n * ℓ ^ (3 * (m + s))) + 2) ≤ e)
include E

theorem le_norm_factor (l : B ≤ ℓ ^ m) (c : x ∈ levelSubgroup₈ m) (p : 1 ≤ n) : exp (-2 * e) ≤ ‖factor z m s (n * ℓ ^ (3 * m)) (dot z x)‖ := by
  have a := le_binomNorm (r := 1) h (rowBall_mono le_self_add c) (by simpa) E
  have b := binomNorm_le h c zero_le_one (error_mono le_rfl E)
  rw [binomNorm_add, prod_congr rfl fun t o => by rw [max_eq_right (lt_norm_of_notMem h (by simpa) c (node_notMem o)).le, map_sub, ← norm_div],
    ← norm_prod, ← factor, depth_eq h zero_le_one (by grw [mul_one, l]; exact pow_le_pow_right₀ RowVol.one_lt.le le_self_add)] at a
  grw [b, depth_le h zero_le_one, ← div_le_iff₀' (exp_pos _), ← exp_sub] at a
  refine a.trans_eq' (congrArg exp ?_)
  simp [NeZero.ne]; ring

theorem norm_factor_le (c : x ∈ levelSubgroup₈ (m + s)) (l : ‖ζ - dot z x‖ ≤ r) (g : 1 ≤ n * r) :
    ‖factor z m s (n * ℓ ^ (3 * m)) ζ‖ ≤ exp (2 * e + n * (potential z r - depth z m (reach z m ζ))) := by
  have p := (norm_nonneg _).trans l
  have a : exp (n * depth z m (reach z m ζ) - e) * ‖factor z m s (n * ℓ ^ (3 * m)) ζ‖ ≤ binomNorm z (m + s) (n * ℓ ^ (3 * (m + s))) x r := by
    simp only [binomNorm_add, factor, norm_prod, norm_div]
    gcongr
    exacts [binomNorm_nonneg, reach_le_binomNorm h l g (error_mono le_rfl E), norm_sub_dot_le l _]
  grw [binomNorm_le h c p E, depth_le h p, ← le_div_iff₀' (exp_pos _), ← exp_sub] at a
  refine a.trans_eq (congrArg exp ?_)
  simp [NeZero.ne]; ring

theorem norm_factor_mul_le (c : x ∈ levelSubgroup₈ (m + s)) (l : ‖ζ - dot z x‖ ≤ r) (g : 1 ≤ n * r) {d : ℝ} (p : 0 ≤ d) (u : k ≤ (n - d) * ℓ ^ (3 * m)) :
    ‖factor z m s (n * ℓ ^ (3 * m)) ζ * (binom z m k).eval ζ‖ ≤ exp (3 * e + n * potential z r - d * depth z m (reach z m ζ)) := by
  obtain ⟨y, a, b⟩ := exists_nearest z m ζ
  have := depth_nonneg (m := m) h (reach_nonneg (z := z) (m := m) (ζ := ζ))
  have v : (k : ℝ) ≤ n * ℓ ^ (3 * m) := by grw [u, ← p, sub_zero]
  grw [norm_mul, norm_factor_le h E c l g, norm_binom_le b.le, binomNorm_le h a reach_nonneg (error_mono (mod_cast v) E), ← exp_add,
    (div_le_iff₀ (pow_pos RowVol.pos _)).2 u]
  exact exp_le_exp.2 (by linarith)

end SteinbergRankThree.Coordinates.Cutoff
