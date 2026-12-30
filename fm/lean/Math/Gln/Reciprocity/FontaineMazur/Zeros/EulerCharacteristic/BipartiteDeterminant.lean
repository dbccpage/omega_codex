import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Determinant
import Gln.Reciprocity.FontaineMazur.WeilPairing.NewtonIdentities

noncomputable section

open Finset Filter Topology
open scoped Nat

namespace FontaineMazurTheory.Zeros

def bipartiteCount (γ : ℝ) (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, N => (γ * bipartiteCount γ p k (N + 1) / (N + 1) +
      ∑ i ∈ range (k + 1), (-1) ^ i * p (i + 1) * bipartiteCount γ p (k - i) N) / (k + 1)

theorem tendsto_bipartiteCount (γ : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    Tendsto (bipartiteCount γ p k) atTop (𝓝 (Weil.elementary p k)) := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  rcases k with _ | k
  · exact tendsto_const_nhds.congr fun N => by simp [bipartiteCount]
  have small := (((ih k k.lt_succ_self).comp (tendsto_add_atTop_nat 1)).const_mul γ).div_atTop
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have := (small.add (tendsto_finsetSum (range (k + 1)) fun i _ =>
    (ih (k - i) (by omega)).const_mul ((-1) ^ i * p (i + 1)))).div_const (k + 1)
  rw [zero_add] at this
  rw [Weil.elementary]
  exact this.congr fun N => by rw [bipartiteCount]; rfl

def bipartiteWeight (u v : ℝ) (k N : ℕ) : ℝ := u ^ (N + k) * v ^ k * (k ! * (N + k)! / N !)

theorem bipartiteWeight_succ_left (u v : ℝ) (k N : ℕ) :
    bipartiteWeight u v (k + 1) N = u * v * (k + 1) * (N + k + 1) * bipartiteWeight u v k N := by
  simp only [bipartiteWeight, ← add_assoc, Nat.factorial_succ]; push_cast; ring

theorem bipartiteWeight_succ_right (u v : ℝ) (k N : ℕ) :
    bipartiteWeight u v k (N + 1) = u * (N + k + 1) / (N + 1) * bipartiteWeight u v k N := by
  simp only [bipartiteWeight, add_right_comm N 1 k, Nat.factorial_succ]; push_cast; field_simp; ring

variable {ι A : Type*} [DecidableEq ι]

def bipartite [Zero A] (X : Finset ι) (e e' : A) (i l : ι) : A :=
  if i ∈ X then (if l ∈ X then 0 else e) else (if l ∈ X then e' else 0)

theorem bipartite_self [Zero A] (X : Finset ι) (e e' : A) (j : ι) : bipartite X e e' j j = 0 := by
  by_cases h : j ∈ X <;> simp [bipartite, h]

variable [NonUnitalRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {τ : A →ₗ[ℝ] ℝ} {X : Finset ι}
  {e e' q : A} {u v γ : ℝ} {p : ℕ → ℝ}

theorem traceDet_bipartite (comm : ∀ x y, τ (x * y) = τ (y * x)) (he : e * e' = -(u * v) • q)
    (hp : ∀ m, τ ((q * ·)^[m] q) = p (m + 1)) {k N : ℕ} {s : Finset ι} (hk : #(s ∩ X) = k) (hN : #(s \ X) = N + k) :
    traceDet τ (bipartite X e e') (fun l => if l ∈ X then v * γ else u) s =
      bipartiteWeight u v k N * bipartiteCount γ p k N := by
  have loop := bipartite_self X e e'
  set M := bipartite X e e' with hM
  set Z := traceDet τ M fun l => if l ∈ X then v * γ else u with hZ
  let b := fun l => if l ∈ X then 0 else e'
  let Ω := fun s => border M Z s (fun l => if l ∈ X then 0 else e) b
  let T := fun m : ℕ => τ ∘ₗ (LinearMap.mulLeft ℝ q ^ m)
  have Tq : ∀ m, T m q = p (m + 1) := fun m => (congrArg τ (Module.End.pow_apply ..)).trans (hp m)
  have Tmul : ∀ m x, T m (q * x) = T (m + 1) x := fun m x => by simp [T, pow_succ]
  have row : ∀ i ∈ X, M i = fun l => if l ∈ X then 0 else e := fun i hi => by ext; simp [hM, bipartite, hi]
  have step : ∀ s, Ω s = ∑ j ∈ s \ X, -(u * v) • (Z (s.erase j) • q + ∑ i ∈ s.erase j ∩ X, q * Ω ((s.erase j).erase i)) := by
    intro s
    simp only [Ω]
    rw [border_eq s, sdiff_eq_filter, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ X
    · simp [hj]
    rw [if_neg hj, if_pos hj, border_eq (s.erase j), mul_sub, smul_add, sub_eq_add_neg, mul_sum, ← sum_neg_distrib, smul_sum,
      ← sum_ite_mem]
    congr 1
    · simp only [b, if_neg hj, mul_smul_comm, he]; module
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ X
    · rw [row i hi, show M j i = e' by simp [hM, bipartite, hi, hj], ← mul_assoc, he]; simp [b, hi, smul_mul_assoc]
    · simp [hM, bipartite, hi, hj]
  have out : ∀ {s j}, j ∈ s \ X → #(s.erase j ∩ X) = #(s ∩ X) ∧ #(s.erase j \ X) + 1 = #(s \ X) := fun {s j} h =>
    ⟨by rw [erase_inter, erase_eq_of_notMem (by simp_all)], by rw [erase_sdiff_comm, card_erase_add_one h]⟩
  have ins : ∀ {s j}, j ∈ s ∩ X → #(s.erase j ∩ X) + 1 = #(s ∩ X) ∧ #(s.erase j \ X) = #(s \ X) := fun {s j} h =>
    ⟨by rw [erase_inter, card_erase_add_one h], by rw [erase_sdiff_comm, erase_eq_of_notMem (by simp_all)]⟩
  suffices Z s = bipartiteWeight u v k N * bipartiteCount γ p k N ∧ ∀ m, ∑ i ∈ s ∩ X, T m (Ω (s.erase i)) =
      -bipartiteWeight u v k N * ∑ i ∈ range k, (-1) ^ i * p (m + i + 1) * bipartiteCount γ p (k - (i + 1)) N from this.1
  induction k generalizing N s with
  | zero =>
    refine ⟨?_, by simp [card_eq_zero.1 hk]⟩
    induction N generalizing s with
    | zero =>
      obtain rfl : s = ∅ := card_eq_zero.1 (by have := card_sdiff_add_card_inter s X; omega)
      simp [hZ, bipartiteWeight, bipartiteCount]
    | succ N ih =>
      obtain ⟨j, hj⟩ : (s \ X).Nonempty := card_pos.1 (by omega)
      have := out hj
      rw [Finset.mem_sdiff] at hj
      rw [hZ, traceDet_eq comm loop hj.1, expansion, ← hZ, ih (by omega) (by omega), border_eq, sum_eq_zero fun i hi => ?_]
      · simp [hj.2, bipartiteWeight, bipartiteCount, Nat.factorial_ne_zero, pow_succ']
      have : i ∉ X := fun h => card_ne_zero_of_mem (mem_inter.2 ⟨mem_of_mem_erase hi, h⟩) hk
      simp [hM, bipartite, this, hj.2]
  | succ k ih =>
    have key : ∀ m, ∀ i ∈ s ∩ X, T m (Ω (s.erase i)) = -(u * v * (N + k + 1) * bipartiteWeight u v k N) *
        ∑ i ∈ range (k + 1), (-1) ^ i * p (m + i + 1) * bipartiteCount γ p (k - i) N := fun m i hi => by
      have hi := ins hi
      rw [step, map_sum, sum_eq_card_nsmul (b := -(u * v * bipartiteWeight u v k N) *
        ∑ i ∈ range (k + 1), (-1) ^ i * p (m + i + 1) * bipartiteCount γ p (k - i) N) fun j hj => ?_, hi.2, hN, nsmul_eq_mul]
      · push_cast; ring
      have := out hj
      obtain ⟨h₁, h₂⟩ := ih (N := N) (s := (s.erase i).erase j) (by omega) (by omega)
      simp only [map_smul, map_add, map_sum, Tq, Tmul, h₁, h₂, smul_eq_mul, sum_range_succ', pow_succ, mul_neg, neg_mul, mul_one,
        sum_neg_distrib, add_right_comm m 1, ← add_assoc, add_zero, Nat.sub_zero]
      ring
    refine ⟨?_, fun m => ?_⟩
    · obtain ⟨i, hi⟩ : (s ∩ X).Nonempty := card_pos.1 (by omega)
      have := ins hi
      have h : τ (border M Z _ _ _) = _ := key 0 i hi
      rw [mem_inter] at hi
      rw [hZ, traceDet_eq comm loop hi.1, expansion, ← hZ, (ih (N := N + 1) (by omega) (by omega)).1, row i hi.2,
        show (M · i) = b by ext; simp [hM, bipartite, hi.2, b], h, if_pos hi.2, bipartiteWeight_succ_left,
        bipartiteWeight_succ_right, bipartiteCount]
      simp only [zero_add]
      field_simp
      ring
    · rw [sum_eq_card_nsmul (key m), hk, nsmul_eq_mul, bipartiteWeight_succ_left]
      simp only [Nat.add_sub_add_right]
      push_cast; ring

end FontaineMazurTheory.Zeros
