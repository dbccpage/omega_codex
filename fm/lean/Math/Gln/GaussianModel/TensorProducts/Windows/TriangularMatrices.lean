import Gln.GaussianModel.AllRanks.TestFunctions.AdelicVectors
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Archimedean

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Finset Filter Topology
open scoped RealInnerProductSpace

section
variable {ι : Type} [LinearOrder ι] {ε δ B : ℝ} {A : ι → ι → ℝ} {a w : ι → ℝ} {i r : ι}

structure Row (ε : ℝ) (i : ι) (a : ι → ℝ) : Prop where
  le (k : ι) : |a k| ≤ 2
  diag : |a i - 1| ≤ ε
  high {k : ι} : i < k → |a k| ≤ ε

theorem Row.mono (h : Row ε i a) (l : ε ≤ δ) : Row δ i a := ⟨h.le, h.diag.trans l, fun k => (h.high k).trans l⟩

theorem Row.nonneg (h : Row ε i a) : 0 ≤ ε := (abs_nonneg _).trans h.diag

variable [Fintype ι]

variable (ι) in
theorem exists_abs_row_dotProduct_sub_le : ∃ C ≥ (1 : ℝ), ∀ r, ∀ {A : ι → ι → ℝ} {w ε B}, (∀ i ≤ r, Row ε i (A i)) → (∀ k, |w k| ≤ B) → (∀ i < r, A i ⬝ᵥ w = 0) →
    |A r ⬝ᵥ w - w r| ≤ C * (ε * B) := by
  refine ((eventually_ge_atTop 1).and (eventually_all.2 fun r => ?_)).exists
  induction r using WellFoundedLT.induction with | _ r ih
  obtain ⟨C, one, ih⟩ := ((eventually_ge_atTop 1).and ((Set.toFinite (Set.Iio r)).eventually_all.2 ih)).exists
  filter_upwards [eventually_ge_atTop (Fintype.card ι * (2 * C))] with K le A w ε B row b z
  have e := (row r le_rfl).nonneg
  have p : 0 ≤ ε * B := mul_nonneg e ((abs_nonneg _).trans (b r))
  have key (k) : |A r k * w k - if k = r then w k else 0| ≤ 2 * C * (ε * B) := by
    obtain l | rfl | l := lt_trichotomy k r
    · have := ih k l (fun i h => row i (h.trans l.le)) b fun i h => z i (h.trans l)
      simp only [z k l, zero_sub, abs_neg] at this
      simp only [l.ne, ite_false, sub_zero, abs_mul, mul_assoc]
      exact mul_le_mul ((row r le_rfl).le k) this (abs_nonneg _) two_pos.le
    · simp only [ite_true, ← sub_one_mul, abs_mul]
      exact (mul_le_mul (row k le_rfl).diag (b k) (abs_nonneg _) e).trans (by nlinarith)
    simp only [l.ne', ite_false, sub_zero, abs_mul]
    exact (mul_le_mul ((row r le_rfl).high l) (b k) (abs_nonneg _) e).trans (by nlinarith)
  have := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun k _ => key k)
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul] at this
  exact this.trans (by nlinarith)

variable (ι) in
def solver : ℝ := (exists_abs_row_dotProduct_sub_le ι).choose

theorem one_le_auxConstant₂ : 1 ≤ solver ι := (exists_abs_row_dotProduct_sub_le ι).choose_spec.1

theorem solve (row : ∀ i ≤ r, Row ε i (A i)) (b : ∀ k, |w k| ≤ B) (z : ∀ i < r, A i ⬝ᵥ w = 0) : |A r ⬝ᵥ w - w r| ≤ solver ι * (ε * B) :=
  (exists_abs_row_dotProduct_sub_le ι).choose_spec.2 r row b z

theorem solve_int (row : ∀ i ≤ r, Row ε i (A i)) (b : ∀ k, |w k| ≤ B) (small : solver ι * (ε * B) < 1 / 5)
    (h : ∀ i ≤ r, |w i| ≤ 4 / 5 ∧ ∃ m : ℤ, A i ⬝ᵥ w = m) : A r ⬝ᵥ w = 0 ∧ |w r| < 1 / 5 := by
  induction r using WellFoundedLT.induction with | _ r ih
  have := solve row b fun i l => (ih i l (fun k e => row k (e.trans l.le)) fun k e => h k (e.trans l.le)).1
  obtain ⟨l, m, e⟩ := h r le_rfl
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (show |(m : ℝ)| < 1 by grind))
  rw [Int.cast_zero] at e
  grind

variable (ι) in
theorem eventually_det [DecidableEq ι] (p : 0 < δ) : ∀ᶠ ε in 𝓝 0, ∀ A : ι → ι → ℝ, (∀ i, Row ε i (A i)) → |(Matrix.of A).det - 1| < δ := by
  obtain ⟨η, e, h⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0 : ι → ι → ℝ) 2).uniformContinuousOn_of_continuous
    (f := fun A => (Matrix.of A).det) (Continuous.matrix_det continuous_id).continuousOn) δ p
  filter_upwards [eventually_lt_nhds e] with ε l A row
  have mem {A : ι → ι → ℝ} (b : ∀ i k, |A i k| ≤ 2) : A ∈ Metric.closedBall 0 2 := by simpa [pi_norm_le_iff_of_nonneg] using b
  have := h A (mem fun i => (row i).le) (fun i k => if i < k then 0 else if k = i then 1 else A i k) (mem fun i k => by split_ifs <;> simp [(row i).le]) <| by
    simp only [dist_pi_lt_iff e, Real.dist_eq]
    intro i k
    split_ifs with a b
    exacts [by simpa using ((row i).high a).trans_lt l, b ▸ (row i).diag.trans_lt l, by simpa]
  rw [Matrix.det_of_isLowerTriangular (.of fun i k => if i < k then 0 else _) fun i k (a : i < k) => by simp [a]] at this
  simpa [Real.dist_eq] using this

end

variable {n : ℕ} {T S : AddSubgroup (Euc (Fin n))} {ξ f : Euc (Fin n)} {ε : ℝ}

theorem inner_eq_dot (u v : Euc (Fin n)) : ⟪u, v⟫ = ⇑u ⬝ᵥ ⇑v := by simp [PiLp.inner_apply, dotProduct, mul_comm]

abbrev CoRow (ε : ℝ) (k : Fin n) (ξ : Euc (Fin n)) : Prop := Row (ι := (Fin n)ᵒᵈ) ε (OrderDual.toDual k) fun i => ξ i.ofDual

theorem CoRow.near {k i : Fin n} (h : CoRow ε k ξ) (l : i ≤ k) : |ξ i - if i = k then 1 else 0| ≤ ε := by
  split_ifs with e
  exacts [e ▸ h.diag, (sub_zero (ξ i)).symm ▸ h.high (k := OrderDual.toDual i) (l.lt_of_ne e)]

variable (T) in
def dual : AddSubgroup (Euc (Fin n)) where
  carrier := {ξ | ∀ x ∈ T, ∃ m : ℤ, ⟪ξ, x⟫ = m}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' a b x h := let ⟨m, e⟩ := a x h; let ⟨k, f⟩ := b x h; ⟨m + k, by simp [inner_add_left, e, f]⟩
  neg_mem' a x h := let ⟨m, e⟩ := a x h; ⟨-m, by simp [e]⟩

theorem dual_anti (l : S ≤ T) : dual T ≤ dual S := fun _ h x m => h x (l m)

theorem exists_generator (h : ξ ∈ dual T) : ∃ u ∈ T, ∀ x ∈ T, ∃ m : ℤ, ⟪ξ, x⟫ = m * ⟪ξ, u⟫ := by
  obtain ⟨a, e⟩ := Int.subgroup_cyclic ((T.map (innerₗ _ ξ).toAddMonoidHom).comap (Int.castAddHom ℝ))
  obtain ⟨u, m, (v : ⟪ξ, u⟫ = a)⟩ := e.ge (AddSubgroup.mem_closure_singleton_self a)
  refine ⟨u, m, fun x mx => ?_⟩
  obtain ⟨k, w⟩ := h x mx
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (e.le (x := k) ⟨x, mx, w⟩)
  exact ⟨m, by simp [v, w]⟩

def kills (l : Fin n → Euc (Fin n)) (s : Finset (Fin n)) : AddSubgroup (Euc (Fin n)) where
  carrier := {x | ∀ k ∈ s, ⟪l k, x⟫ = 0}
  zero_mem' := by simp
  add_mem' a b k m := by simp [inner_add_right, a k m, b k m]
  neg_mem' a k m := by simp [a k m]

theorem exists_extension {l : Fin n → Euc (Fin n)} {s : Finset (Fin n)} (h : ∀ k ∈ s, l k ∈ dual T) (m : f ∈ dual (T ⊓ kills l s)) :
    ∃ θ : Fin n → ℝ, (∀ k, |θ k| ≤ 1 / 2) ∧ f - ∑ k ∈ s, θ k • l k ∈ dual T := by
  induction s using Finset.induction generalizing f with
  | empty => exact ⟨0, by simp, fun x k => by simpa using m x ⟨k, by simp [kills]⟩⟩
  | insert k s no ih =>
  obtain ⟨u, mu, gen⟩ := exists_generator (T := T ⊓ kills l s) (dual_anti inf_le_left (h k (mem_insert_self ..)))
  set a := ⟪f, u⟫ / ⟪l k, u⟫ with ha
  have : f - a • l k ∈ dual (T ⊓ kills l s) := fun x mx => by
    obtain ⟨b, e⟩ := gen x mx
    by_cases z : ⟪l k, u⟫ = 0
    · simpa [ha, z] using m x ⟨mx.1, (forall_mem_insert ..).2 ⟨by simp [e, z], mx.2⟩⟩
    have my := sub_mem mx (zsmul_mem mu b)
    refine (m _ ⟨my.1, (forall_mem_insert ..).2 ⟨?_, my.2⟩⟩).imp fun _ => Eq.trans ?_ <;>
      simp only [← Int.cast_smul_eq_zsmul ℝ, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e, ha, sub_self]
    field_simp
  obtain ⟨θ, le, e⟩ := ih (fun i m => h i (mem_insert_of_mem m)) (add_mem this (zsmul_mem (dual_anti inf_le_left (h k (mem_insert_self ..))) (round a)))
  refine ⟨Function.update θ k (a - round a), fun i => by rw [Function.update_apply]; split; exacts [abs_sub_round a, le i], ?_⟩
  rw [sum_insert no, sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m no)], Function.update_self]
  convert e using 1
  module

variable (n) in
theorem eventually_reduce (σ : Fin n → Fin n) : ∀ᶠ ε in 𝓝 0, ∀ {l : Fin n → Euc (Fin n)} {s : Fin n → Prop} {X : Set (Euc (Fin n))}, X.Nonempty →
    (∀ k, s k → ∀ i, |l k i| ≤ 2 ∧ (σ i ≤ σ k → |l k i - if i = k then 1 else 0| ≤ ε)) → (∀ k, s k → ∀ ξ ∈ X, ∀ m : ℤ, ξ - m • l k ∈ X) →
      ∃ ξ ∈ X, ∀ k, s k → |ξ k| ≤ 3 / 5 := by
  obtain ⟨δ, p, le⟩ := exists_pos_mul_lt (a := 20⁻¹) (by simp) (n + 1 : ℝ)
  have one : δ ≤ 1 := by nlinarith [n.cast_nonneg (α := ℝ)]
  filter_upwards [eventually_lt_nhds (pow_pos p n)] with ε small l s X ne row mem
  let N (ξ : Euc (Fin n)) := ∑ i : Fin n, δ ^ (σ i).1 * |ξ i|
  obtain ⟨_, ⟨ξ, m, rfl⟩, lt⟩ := Real.lt_sInf_add_pos (ne.image N) (ε := δ ^ n / 10) (by positivity)
  refine ⟨ξ, m, fun k mk => not_lt.1 fun big => ?_⟩
  obtain ⟨b, sign, e⟩ : ∃ b : ℤ, |(b : ℝ)| = 1 ∧ |ξ k - b| ≤ |ξ k| - 1 / 5 := by
    clear * - big
    by_cases z : 0 ≤ ξ k
    exacts [⟨1, by simp, by push_cast; grind⟩, ⟨-1, by simp, by push_cast; grind⟩]
  have pw {a b} (l : a ≤ b) : δ ^ b ≤ δ ^ a := pow_le_pow_of_le_one p.le one l
  have key (i : Fin n) : δ ^ (σ i).1 * |(ξ - b • l k) i| ≤ δ ^ (σ i).1 * |ξ i| + 2 * δ ^ ((σ k).1 + 1) - if i = k then δ ^ (σ i).1 / 5 else 0 := by
    have q := pow_pos p (σ i)
    rw [show (ξ - b • l k) i = ξ i - b * l k i by simp]
    obtain lt | le := lt_or_ge (σ k) (σ i)
    · have a := abs_sub (ξ i) (b * l k i)
      rw [abs_mul, sign] at a
      simp only [show i ≠ k from fun e => lt.ne (e ▸ rfl), ite_false]; nlinarith [pw (show (σ k).1 + 1 ≤ σ i from lt), (row k mk i).1]
    have a := abs_sub (ξ i - b * if i = k then 1 else 0) (b * (l k i - if i = k then 1 else 0))
    rw [abs_mul, sign, mul_sub, sub_sub_sub_cancel_right, one_mul] at a
    have c := (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (n := σ i) p.le one)).trans
      (((row k mk i).2 le).trans (small.le.trans (pw (a := (σ k).1 + 1) (σ k).2)))
    have := pow_pos p ((σ k).1 + 1)
    split_ifs at a c ⊢ with z
    · subst z; rw [mul_one] at a; nlinarith
    rw [mul_zero, sub_zero] at a; nlinarith
  have a : N (ξ - b • l k) ≤ _ := sum_le_sum fun i _ => key i
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ] at a
  have c := csInf_le (s := N '' X) ⟨0, Set.forall_mem_image.2 fun _ _ => by positivity⟩ ⟨_, mem k mk ξ m b, rfl⟩
  have := pow_pos p (σ k)
  change _ ≤ N ξ + _ - _ at a
  nlinarith [pw (σ k).2.le, mul_pos this p, mul_lt_mul_of_pos_left le this]

end GaussianTensorProducts.Window
