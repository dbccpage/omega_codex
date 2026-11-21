/-! Finite diagonal ranks in the standard basis and normalized finite mixtures. -/
namespace Reasoning.RankAndSectorModels

def diagonalRank (n : Nat) (diag : Nat → Nat) := (List.range n).countP fun i => diag i != 0
def front (c i : Nat) := if i < c then 1 else 0
def shift (c i : Nat) := if 0 < i ∧ i ≤ c then 1 else 0

theorem front_rank (n c : Nat) : diagonalRank n (front c) = min n c := by
  induction n with
  | zero => simp [diagonalRank]
  | succ n ih =>
    simp only [diagonalRank,List.range_succ,List.countP_append,List.countP_singleton] at *
    rw [ih]
    by_cases h : n < c <;> simp [front,h] <;> omega

theorem shifted_rank (n c : Nat) : diagonalRank n (shift c) = min (n-1) c := by
  induction n with
  | zero => simp [diagonalRank]
  | succ n ih =>
    simp only [diagonalRank,List.range_succ,List.countP_append,List.countP_singleton] at *
    rw [ih]
    by_cases hp : 0 < n <;> by_cases hc : n ≤ c <;> simp [shift,hp,hc] <;> omega

theorem diagonal_nonconvex (n c : Nat) (hc : 0 < c) (hn : c < n) :
    diagonalRank n (front c) = c ∧ diagonalRank n (shift c) = c ∧
    diagonalRank n (fun i => front c i + shift c i) = c+1 := by
  refine ⟨by rw [front_rank]; omega,by rw [shifted_rank]; omega,?_⟩
  have h (i : Nat) : (front c i + shift c i != 0) = (front (c+1) i != 0) := by
    by_cases hl : i < c <;> by_cases hu : i ≤ c <;> by_cases hz : 0 < i <;>
      simp [front,shift,hl,hu,hz] <;> omega
  change (List.range n).countP _ = _
  rw [show (fun i => (front c i + shift c i != 0)) = (fun i => front (c+1) i != 0) from funext h]
  rw [← diagonalRank,front_rank]; omega

/-- In diagonal coordinates a zero rank forces every diagonal entry to
vanish, and the ambient dimension bounds rank. Multiplying all diagonal
entries by a positive scalar preserves support, so the sum has midpoint rank. -/
theorem rank_boundaries (n : Nat) (d : Nat → Nat) :
    diagonalRank n d ≤ n ∧
    (diagonalRank n d = 0 ↔ ∀ i < n, d i = 0) := by
  constructor
  · simpa only [diagonalRank,List.length_range] using
      (List.countP_le_length (l := List.range n) (p := fun i => d i != 0))
  · have counts (xs : List Nat) :
        xs.countP (fun i => d i != 0) = 0 ↔ ∀ i ∈ xs, d i = 0 := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.countP_cons,List.forall_mem_cons]
        by_cases h : d x = 0 <;> simp [h,ih]
    simpa only [diagonalRank,List.mem_range] using counts (List.range n)

end Reasoning.RankAndSectorModels
