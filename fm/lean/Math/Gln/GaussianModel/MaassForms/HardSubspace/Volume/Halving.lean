import Gln.GaussianModel.MaassForms.HardSubspace.Volume.DisplacementBounds

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Equiv GaussianFoundations.Cost Letters
variable {A B ι : Type} [Ring A] {k N : ℕ}

@[simp] theorem toPerm_apply {f : ι → ι} (h : ∀ x, f (f x) = x) (x) : Function.Involutive.toPerm f h x = f x := rfl

variable (B ι k) in
abbrev Site := (Bits k → B) × ι

def flip (t : ℕ) (w : Bits k) : Bits k := fun u => w u ^^ (u.1 = t)

@[simp] theorem flip_flip (t) (w : Bits k) : flip t (flip t w) = w := by ext; simp [flip]

@[simps] def turn (t : ℕ) : Perm (Site B ι k) where
  toFun x := (fun w => x.1 (flip t w), x.2)
  invFun x := (fun w => x.1 (flip t w), x.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable (B ι k)

def turns (t : ℕ) (I : Finset (Fin N)) : Perm (Fin N → Site B ι k) :=
  Function.Involutive.toPerm (fun x s => if s ∈ I then turn t (x s) else x s) fun x => funext fun s => by by_cases h : s ∈ I <;> simp [h]

def both (t : ℕ) (I : Finset (Fin N)) : Perm ((Fin N → Site B ι k) × (Fin N → Site B ι k)) := (turns B ι k t I).prodCongr (turns B ι k t I)

variable {k} (N) in
def blocks (Z : Bits k → Bool) : Perm ((Fin N → Site B ι k) × (Fin N → Site B ι k)) :=
  let mix (x y : Fin N → Site B ι k) s := (fun w => if Z w then (y s).1 w else (x s).1 w, (x s).2)
  Function.Involutive.toPerm (fun p => (mix p.1 p.2, mix p.2 p.1)) fun _ => by simp +contextual [mix]

variable {B ι k}

def low (i : ℕ) (w : Bits k) : Bool := ∀ u, w u → u.1 < i

theorem low_succ {i} (h : i < k) (w : Bits k) : low (i + 1) w = (low i w ^^ low i (flip i w)) := by
  have (u : Fin k) (e : u.1 = i) : w u = w ⟨i, h⟩ := by subst e; rfl
  cases e : w ⟨i, h⟩
  · rw [show low i (flip i w) = false by simpa [low] using ⟨⟨i, h⟩, by simp [flip, e]⟩]; simp [low]; grind
  · rw [show low i w = false by simpa [low] using ⟨⟨i, h⟩, by simp [e]⟩]; simp [low, flip]; grind

theorem blocks_mul (Z Z' : Bits k → Bool) : blocks B ι N Z * blocks B ι N Z' = blocks B ι N fun w => Z w ^^ Z' w := by
  ext <;> simp [blocks] <;> grind

theorem blocks_conj (Z : Bits k → Bool) (t) : both B ι k t .univ * blocks B ι N Z * both B ι k t .univ = blocks B ι N fun w => Z (flip t w) := by
  ext <;> simp [blocks, both, turns]

theorem both_mul (t) {I J : Finset (Fin N)} (d : Disjoint I J) : both B ι k t I * both B ι k t J = both B ι k t (I ∪ J) := by
  rw [Finset.disjoint_left] at d
  ext x s : 3 <;> simp [both, turns, -turn_apply] <;> grind

variable [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

variable (B ι k) in
def letter (t : ℕ) : Matrix (Site B ι k) (Site B ι k) ℤ := .of fun x y => if x = turn t y then 1 else 0

variable [Nonempty B] [Nonempty ι] {O O' : Subring (Entry A (Fin N → Site B ι k))} {r : MatFun (Entry A (Fin N → Site B ι k))} (h : Rank O O' r)
include h

theorem len_both {t a} (ha : 0 ≤ a) (m : ∀ s : Fin N, term ((onSite s (letter B ι k t)).map Int.cast) 1 a ∈ O') :
    len r (both B ι k t .univ) ≤ √N * (2 * a) := by
  have (I : Finset (Fin N)) : len r (both B ι k t I) ^ 2 ≤ I.card * (2 * a) ^ 2 := by
    induction I using Finset.induction with
    | empty => simp [(h.len_local (g := both B ι k t ∅) fun x => ⟨x, fun _ => rfl⟩).antisymm (len_nonneg _)]
    | insert s I n ih =>
      have d := Finset.disjoint_singleton_left.2 n
      have : len r (both B ι k t {s}) ≤ 2 * a := h.len_letter rfl ha <| by
        convert m s
        ext x y; simp [onSite, letter, turns, -turn_apply, funext_iff (f := x)]; grind
      have := pow_le_pow_left₀ (len_nonneg _) this 2
      grw [Finset.card_insert_of_notMem n, Finset.insert_eq, ← both_mul t d, h.len_sq _ rfl, ih, this]
      · push_cast; linarith
      · rw [Commute, SemiconjBy, both_mul t d, both_mul t d.symm, Finset.union_comm]
  exact le_of_sq_le_sq (by simpa [mul_pow] using this .univ) (by positivity)

theorem len_blocks {q : ℝ} {l : ℕ} (hq : 0 ≤ q) (m : ∀ t (s : Fin N), term ((onSite s (letter B ι k t)).map Int.cast) 1 (q * (t + l : ℕ)) ∈ O') :
    len r (blocks B ι N (low (k := k) k)) ≤ √2 ^ k * (len r (blocks B ι N (low (k := k) 0)) + q * √N * (16 * l + 40)) := by
  have (i) (le : i ≤ k) : len r (blocks B ι N (low (k := k) i)) + q * √N * (16 * (i + l) + 40) ≤
      √2 ^ i * (len r (blocks B ι N (low (k := k) 0)) + q * √N * (16 * l + 40)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : len r (blocks B ι N (low (k := k) (i + 1))) ≤ √2 * (len r (blocks B ι N (low (k := k) i)) + 2 * (√N * (2 * (q * (i + l : ℕ))))) := by
        have p := len_nonneg (r := r) (blocks B ι N (low (k := k) i))
        refine le_of_sq_le_sq ?_ (by positivity)
        grw [funext (low_succ le), ← blocks_mul, h.len_sq _ rfl, mul_pow, Real.sq_sqrt two_pos.le, two_mul (_ ^ 2)]
        · gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · exact len_nonneg _
          · grw [← blocks_conj, h.len_conj, len_both h (by positivity) (m i)]
        · simp only [Commute, SemiconjBy, blocks_mul, Bool.xor_comm]
      grw [pow_succ', mul_assoc √2, ← ih (by omega), step]
      have s : 1.4 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have a : 0 ≤ q * √N := by positivity
      have b : 0 ≤ q * √N * (i + l) := by positivity
      push_cast; nlinarith
  exact (le_add_of_nonneg_right (by positivity)).trans (this k le_rfl)

end Maass.HardSubspace₂.Volume
