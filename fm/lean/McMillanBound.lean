import Computation.SourceCoding
import Computation.CircuitCounting

/-! McMillan's block counting argument with every power of two cleared.
The height H is measured in bits. Each word occupies 2^(H-length) possible completions. -/
namespace WitnessedDifference.McMillanBound

open OmegaCodex.Computation.CircuitCounting
abbrev Word := List Bool

def mass (H : Nat) (W : List Word) := (W.map (fun w => 2^(H-w.length))).sum
def cut (H k : Nat) (W : List Word) :=
  (W.map (fun w => if w.length ≤ k then 2^(H-w.length) else 0)).sum
def layer (k : Nat) (W : List Word) := W.filter (fun w => w.length == k)

theorem layer_bound (W : List Word) (hn : W.Nodup) (k : Nat) :
    (layer k W).length ≤ 2^k := by
  rw [← length_bitLists k]
  apply nodup_length_le_of_subset _ _ (hn.filter _)
  intro w h
  exact (mem_bitLists _ _).2 (beq_iff_eq.mp (List.mem_filter.mp h).2)

theorem cut_zero (H : Nat) (W : List Word) : cut H 0 W = (layer 0 W).length * 2^H := by
  induction W with
  | nil => simp [cut, layer]
  | cons w W ih =>
    change (if w.length ≤ 0 then 2^(H-w.length) else 0) + cut H 0 W = _
    by_cases e : w.length = 0
    · have yes : w.length ≤ 0 := Nat.le_of_eq e
      rw [if_pos yes, e, Nat.sub_zero, ih]
      change _ = ((w::W).filter (fun u => u.length == 0)).length * 2^H
      rw [List.filter_cons_of_pos (p := fun u : Word => u.length == 0) (beq_iff_eq.mpr e), List.length_cons, Nat.succ_mul, Nat.add_comm]
      rfl
    · have no : ¬ w.length ≤ 0 := fun h => e (Nat.eq_zero_of_le_zero h)
      rw [if_neg no, Nat.zero_add, ih]
      change _ = ((w::W).filter (fun u => u.length == 0)).length * 2^H
      rw [List.filter_cons_of_neg (p := fun u : Word => u.length == 0) (fun he => e (beq_iff_eq.mp he))]
      rfl

theorem cut_succ (H k : Nat) (W : List Word) :
    cut H (k+1) W = cut H k W + (layer (k+1) W).length * 2^(H-(k+1)) := by
  induction W with
  | nil => simp [cut, layer]
  | cons w W ih =>
    change (if w.length ≤ k+1 then 2^(H-w.length) else 0) + cut H (k+1) W =
      (if w.length ≤ k then 2^(H-w.length) else 0) + cut H k W +
        (layer (k+1) (w::W)).length * 2^(H-(k+1))
    rw [ih]
    by_cases e : w.length = k+1
    · have low : ¬ w.length ≤ k := by omega
      have yes : w.length ≤ k+1 := Nat.le_of_eq e
      have l : layer (k+1) (w::W) = w :: layer (k+1) W :=
        List.filter_cons_of_pos (p := fun u : Word => u.length == k+1) (beq_iff_eq.mpr e)
      rw [if_pos yes, if_neg low, l, List.length_cons, Nat.succ_mul, e]
      omega
    · have l : layer (k+1) (w::W) = layer (k+1) W :=
        List.filter_cons_of_neg (p := fun u : Word => u.length == k+1) (fun he => e (beq_iff_eq.mp he))
      rw [l]
      by_cases low : w.length ≤ k
      · rw [if_pos low, if_pos (Nat.le_succ_of_le low), Nat.add_assoc]
      · have hi : ¬ w.length ≤ k+1 := by omega
        rw [if_neg low, if_neg hi, Nat.zero_add, Nat.zero_add]

theorem cut_bound (H k : Nat) (W : List Word) (hn : W.Nodup) (hk : k ≤ H) :
    cut H k W ≤ (k+1)*2^H := by
  induction k with
  | zero =>
    rw [cut_zero, Nat.one_mul]
    simpa using Nat.mul_le_mul_right (2^H) (layer_bound W hn 0)
  | succ k ih =>
    rw [cut_succ, Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    have h := Nat.mul_le_mul_right (2^(H-(k+1))) (layer_bound W hn (k+1))
    rwa [← Nat.pow_add, Nat.add_sub_of_le hk] at h

theorem mass_bound (H : Nat) (W : List Word) (hn : W.Nodup) (hw : ∀ w ∈ W, w.length ≤ H) :
    mass H W ≤ (H+1)*2^H := by
  have e : mass H W = cut H H W := by
    unfold mass cut
    apply congrArg List.sum
    exact List.map_congr_left fun w h => (if_pos (hw w h)).symm
  rw [e]
  exact cut_bound H H W hn (Nat.le_refl H)

/-- Enumerate all binary concatenations, retaining multiplicity if any inputs collide. -/
def blocks (C : List Word) : Nat → List Word
  | 0 => [[]]
  | n+1 => C.flatMap fun w => (blocks C n).map (w ++ ·)

theorem blocks_length {C : List Word} {L : Nat} (hc : ∀ w ∈ C, w.length ≤ L) (n : Nat) :
    ∀ w ∈ blocks C n, w.length ≤ n*L := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    intro w hw
    obtain ⟨c, hc', t⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp t
    rw [List.length_append, Nat.succ_mul]
    have := hc _ hc'
    have := ih _ hs
    omega

theorem mass_append (H : Nat) (U V : List Word) :
    mass H (U ++ V) = mass H U + mass H V := by simp [mass]

theorem mass_prefix {L D : Nat} (w : Word) (hw : w.length ≤ L) (V : List Word)
    (hv : ∀ v ∈ V, v.length ≤ D) :
    mass (L+D) (V.map (w ++ ·)) = 2^(L-w.length) * mass D V := by
  induction V with
  | nil => simp [mass]
  | cons v V ih =>
    have h := hv v List.mem_cons_self
    have ee : L+D-(w.length+v.length) = (L-w.length)+(D-v.length) := by omega
    have ht := ih (fun s hs => hv s (List.mem_cons_of_mem v hs))
    change 2^((L+D)-(w++v).length) + mass (L+D) (V.map (w ++ ·)) = _ * (2^(D-v.length) + mass D V)
    rw [List.length_append, ee, Nat.pow_add, ht, Nat.mul_add]

theorem mass_product {L D : Nat} (C V : List Word) (hc : ∀ w ∈ C, w.length ≤ L)
    (hv : ∀ w ∈ V, w.length ≤ D) :
    mass (L+D) (C.flatMap fun w => V.map (w ++ ·)) = mass L C * mass D V := by
  induction C with
  | nil => simp [mass]
  | cons w C ih =>
    rw [List.flatMap_cons, mass_append, mass_prefix w (hc _ List.mem_cons_self) _ hv,
      ih (fun s hs => hc s (List.mem_cons_of_mem _ hs))]
    change _ = (2^(L-w.length) + mass L C) * mass D V
    rw [Nat.add_mul]

theorem block_mass_power {L : Nat} (C : List Word) (hc : ∀ w ∈ C, w.length ≤ L) (n : Nat) :
    mass (n*L) (blocks C n) = (mass L C)^n := by
  induction n with
  | zero => simp [mass, blocks]
  | succ n ih =>
    rw [blocks, Nat.succ_mul, Nat.add_comm (n*L) L, mass_product C _ hc (blocks_length hc n),
      ih, Nat.pow_succ, Nat.mul_comm]

/-- Ordinary unique decodability implies the stated premise at every block size.
The prose derives the unscaled Kraft inequality by taking roots of this bound. -/
theorem mcmillan_power_bound (L : Nat) (C : List Word) (hc : ∀ w ∈ C, w.length ≤ L)
    (uniqueBlocks : ∀ n, (blocks C n).Nodup) (n : Nat) :
    (mass L C)^n ≤ (n*L+1) * 2^(n*L) := by
  rw [← block_mass_power C hc]
  exact mass_bound _ _ (uniqueBlocks n) (blocks_length hc n)

end WitnessedDifference.McMillanBound
