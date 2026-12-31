import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace SteinbergForms.Unitary.Flow

structure Shape (n : ℕ) where
  val : Bool → ℤ
  pos (c) : 0 < val c
  sum (c) : val c + val (!c) = n

variable {n : ℕ}

instance : CoeFun (Shape n) fun _ => Bool → ℤ := ⟨Shape.val⟩

structure Stair (P : Shape n) where
  val : ℤ → Bool → ℤ
  sum (k c) : val k c + val k (!c) = k
  le_succ (k c) : val k c ≤ val (k + 1) c
  period (k j c) : val (k + j * n) c = val k c + j * P c

variable {P : Shape n} {c : Bool} {i j k : ℤ}

instance : CoeFun (Stair P) fun _ => ℤ → Bool → ℤ := ⟨Stair.val⟩

theorem Shape.one_lt (P : Shape n) : 1 < n := by have := P.sum true; have := P.pos true; have := P.pos !true; omega

theorem Shape.nontrivial (P : Shape n) : Nontrivial (ZMod n) := ZMod.nontrivial_iff.2 P.one_lt.ne'

theorem exists_turns (h : (i : ZMod n) = j) : ∃ a : ℤ, i = j + a * n :=
  let ⟨a, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h.symm; ⟨a, by linarith⟩

namespace Stair
variable (γ δ : Stair P)

theorem mono (c) (h : i ≤ j) : γ i c ≤ γ j c := monotone_int_of_le_succ (γ.le_succ · c) h

theorem step (k c) : γ k c ≤ γ (k + 1) c ∧ γ (k + 1) c ≤ γ k c + 1 := by
  have := γ.sum k c; have := γ.sum (k + 1) c; have := γ.le_succ k c; have := γ.le_succ k !c; omega

theorem back (k c) : γ (k - 1) c ≤ γ k c ∧ γ k c ≤ γ (k - 1) c + 1 := by simpa using γ.step (k - 1) c

theorem sub_eq (h : (i : ZMod n) = j) (c) : γ i c - δ i c = γ j c - δ j c := by
  obtain ⟨a, rfl⟩ := exists_turns h; simp [period]

theorem step_eq (h : (i : ZMod n) = j) (c) : γ (i + 1) c - γ i c = γ (j + 1) c - γ j c := by
  obtain ⟨a, rfl⟩ := exists_turns h; simp [add_right_comm _ _ (1 : ℤ), period]

variable {γ δ} in
theorem val_eq (h : γ k c = δ k c) : γ k = δ k := funext fun b => by
  have := γ.sum k c; have := δ.sum k c
  obtain rfl | rfl := b.eq_or_eq_not c <;> omega

variable {γ δ} in
theorem ext (c) (h : ∀ k, γ k c = δ k c) : γ = δ := by
  have := funext fun k => val_eq (h k)
  cases γ; cases δ; congr

theorem exists_eq (c) (f : ℤ → ℤ) (step : ∀ k, f k ≤ f (k + 1) ∧ f (k + 1) ≤ f k + 1) (period : ∀ k j, f (k + j * n) = f k + j * P c) :
    ∃ γ : Stair P, ∀ k, γ k c = f k := by
  refine ⟨⟨fun k b => if b = c then f k else k - f k, fun k b => ?_, fun k b => by grind, fun k j b => ?_⟩, by simp⟩
  · cases b <;> cases c <;> simp
  simp only [period]; obtain rfl | rfl := b.eq_or_eq_not c <;> simp
  linear_combination -j * P.sum c

theorem exists_rise (k c) : ∃ j ≥ k, γ j c = γ k c ∧ γ (j + 1) c = γ k c + 1 := by
  by_contra! h
  have this (j) (le : k ≤ j) : γ j c = γ k c := by
    induction j, le using Int.leInduction with
    | base => rfl
    | succ j le e => have := h j le e; have := γ.step j c; omega
  have := this (k + 1 * n) (by omega); have := γ.period k 1 c; have := P.pos c; omega

theorem exists_fall (k c) : ∃ j ≤ k, γ j c = γ k c ∧ γ (j - 1) c + 1 = γ k c := by
  by_contra! h
  have this (j) (le : j ≤ k) : γ j c = γ k c := by
    induction j, le using Int.leInductionDown with
    | base => rfl
    | pred j le e => have := h j le e; have := γ.back j c; omega
  have := this (k + -1 * n) (by omega); have := γ.period k (-1) c; have := P.pos c; omega

def shift (a : ℤ) : Stair P where
  val k c := γ k c + if c then a else -a
  sum k c := by have := γ.sum k c; cases c <;> simp at * <;> omega
  le_succ k c := by simpa using γ.le_succ k c
  period k j c := by rw [period]; ring

def Straight (c : Bool) (k : ℤ) : Prop := γ (k + 1) c = γ (k - 1) c + 2

end Stair

variable {γ δ : Stair P}

def Flip (c : Bool) (k : ZMod n) (γ δ : Stair P) : Prop := ∀ j : ℤ, δ j c = γ j c + if (j : ZMod n) = k then 1 else 0

theorem Flip.val {k} (h : Flip c k γ δ) (j b) : δ j b = γ j b + if (j : ZMod n) = k then if b = c then 1 else -1 else 0 := by
  have := h j; have := γ.sum j c; have := δ.sum j c
  obtain rfl | rfl := b.eq_or_eq_not c <;> grind

theorem Flip.symm {k} (h : Flip c k γ δ) : Flip (!c) k δ γ := fun j => by rw [h.val]; split <;> simp

theorem Flip.same {k} (h : Flip c k γ δ) (ne : (j : ZMod n) ≠ k) : δ j = γ j := Stair.val_eq (by simpa [ne] using h j)

theorem Flip.self (h : Flip c k γ δ) : δ k c = γ k c + 1 := by simpa using h k

theorem Flip.corner (h : Flip c k γ δ) : γ (k - 1) c = γ k c ∧ γ (k + 1) c = γ k c + 1 := by
  have := P.nontrivial
  have a := δ.step k c; have b := δ.back k c; have := γ.step k c; have := γ.back k c
  rw [h.self, h.same (by simp)] at a b; omega

theorem exists_flip (a : γ (k - 1) c = γ k c) (b : γ (k + 1) c = γ k c + 1) : ∃ δ, Flip c k γ δ := by
  refine Stair.exists_eq c _ (fun j => ?_) fun i j => by simp [Stair.period, add_right_comm]
  have := γ.step j c; have := γ.step_eq (i := j) (j := k) (c := c); have d := γ.step_eq (i := j) (j := k - 1) (c := c)
  simp only [Int.cast_sub, Int.cast_add, sub_add_cancel, eq_sub_iff_add_eq (a := (j : ZMod n))] at d ⊢
  grind

theorem exists_toward (h : γ k c < δ k c) : ∃ (j : ℤ) (ε : Stair P), Flip c j γ ε ∧ γ j c < δ j c := by
  obtain ⟨i, a, _, _⟩ := γ.exists_rise k c
  obtain ⟨j, b, _, _⟩ := γ.exists_fall i !c
  have := δ.mono c a; have := δ.mono (!c) b; have := γ.mono (!c) (show j + 1 ≤ i + 1 by omega); have := γ.step j c
  have := δ.sum i c; have := δ.sum j c; have := γ.sum i c; have := γ.sum j c; have := γ.sum (i + 1) c; have := γ.sum (j + 1) c; have := γ.sum (j - 1) c
  obtain ⟨ε, f⟩ := exists_flip (γ := γ) (k := j) (c := c) (by omega) (by omega)
  exact ⟨j, ε, f, by omega⟩

@[elab_as_elim] theorem Stair.toward (δ : Stair P) {Q : Stair P → Prop} (base : Q δ)
    (step : ∀ c (k : ℤ) γ ε, Flip c k γ ε → γ k c < δ k c → Q ε → Q γ) (γ) : Q γ := by
  have : NeZero n := .of_gt P.one_lt
  induction d : ∑ x : ZMod n × Bool, (γ x.1.val x.2 - δ x.1.val x.2).natAbs using Nat.strong_induction_on generalizing γ with | _ _ i => ?_
  subst d; replace i (ε) (h) := i _ h ε rfl
  by_cases! h : ∀ k c, δ k c ≤ γ k c
  · rwa [ext (γ := γ) (δ := δ) true fun k => by have := h k true; have := h k !true; have := γ.sum k true; have := δ.sum k true; omega]
  obtain ⟨_, c, h⟩ := h
  obtain ⟨k, ε, f, h⟩ := exists_toward h
  have this (j : ℤ) (b) (e : (j : ZMod n) = k) : (ε j b - δ j b).natAbs < (γ j b - δ j b).natAbs := by
    rw [sub_eq _ _ e, sub_eq _ _ e]; have := f.self; have := γ.sum k c; have := δ.sum k c; have := ε.sum k c
    obtain rfl | rfl := b.eq_or_eq_not c <;> omega
  refine step c k γ ε f h (i ε (Finset.sum_lt_sum (s := .univ) (fun (x : ZMod n × Bool) _ => ?_) ⟨((k : ZMod n), c), Finset.mem_univ _, this (k : ZMod n).val c (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])⟩))
  by_cases e : ((x.1.val : ℤ) : ZMod n) = k
  · exact (this _ _ e).le
  · rw [f.same e]

@[elab_as_elim] theorem Stair.fixing {S : List ℤ} {Q : Stair P → Prop} (h : ∀ j ∈ S, γ j = δ j) (base : Q δ)
    (step : ∀ c (k : ℤ) γ ε, Flip c k γ ε → (∀ j ∈ S, (j : ZMod n) ≠ k) → Q γ → Q ε) : Q γ := by
  induction γ using δ.toward with
  | base => exact base
  | step c k γ ε f lt i =>
    have ne (j) (m : j ∈ S) (e : (j : ZMod n) = k) : False := by have := γ.sub_eq δ e c; rw [h j m] at this; omega
    exact step _ k ε γ f.symm ne (i fun j m => (f.same (ne j m)).trans (h j m))

theorem Stair.exists_corner (γ : Stair P) (k : ℤ) : ∃ δ ε : Stair P, Flip true k δ ε := by
  obtain ⟨j, _, f, -⟩ := exists_toward (show γ 0 true < γ.shift 1 0 true by simp [shift])
  obtain ⟨δ, e⟩ := exists_eq (P := P) true (fun x => γ (j - k + x) true) (fun x => by simpa only [← add_assoc] using γ.step _ _) fun x a => by simp only [← add_assoc, period]
  refine ⟨δ, exists_flip ?_ ?_⟩ <;> simp only [e, ← add_assoc, ← add_sub_assoc, sub_add_cancel, f.corner]

theorem Stair.exists_straight (γ : Stair P) (r : ℤ) (h : ¬ γ i c ≡ r [ZMOD P c]) :
    ∃ (δ : Stair P) (k : ℤ), δ.Straight c k ∧ δ k c = r ∧ ∀ j, ¬ γ j c ≡ r [ZMOD P c] → δ j = γ j := by
  obtain ⟨δ, e⟩ := exists_eq (P := P) c (fun j => γ j c + if γ j c ≡ r [ZMOD P c] ∧ γ (j - 1) c = γ j c then 1 else 0)
    (fun j => by have := γ.step j c; simp only [add_sub_cancel_right]; grind)
    fun j a => by simp [add_sub_right_comm, period, Int.ModEq, add_right_comm]; congr
  obtain ⟨j, rfl⟩ : ∃ j, γ j c = r := by
    clear h e
    induction r using Int.inductionOn' (b := γ 0 c) with
    | zero => exact ⟨0, rfl⟩
    | succ r _ h => obtain ⟨j, rfl⟩ := h; obtain ⟨_, -, -, h⟩ := γ.exists_rise j c; exact ⟨_, h⟩
    | pred r _ h => obtain ⟨j, rfl⟩ := h; obtain ⟨i, -, -, h⟩ := γ.exists_fall j c; exact ⟨i - 1, by omega⟩
  obtain ⟨k, -, a, b⟩ := γ.exists_fall j c
  have d : ¬ γ (k - 1) c ≡ γ j c [ZMOD P c] := fun m => h (Int.modEq_of_dvd (m.dvd.trans (by simp [← b])))
  have := γ.step k c; have := Int.ModEq.refl (n := P c) (γ j c)
  refine ⟨δ, k, ?_, by rw [e]; grind, fun j m => val_eq (c := c) (by simp [e, m])⟩
  simp only [Straight, e, add_sub_cancel_right]; clear e; grind

theorem Stair.Straight.exists_end (h : γ.Straight c i) (k r : ℤ) : ∃ δ : Stair P, δ.Straight c k ∧ δ k c = r ∧ δ (k + 1 + 1) c = r + 1 := by
  obtain ⟨j, a, _, _⟩ := γ.exists_rise (i + 1) !c
  obtain ⟨δ, e⟩ := exists_eq (P := P) c (fun x => γ (j - 1 - k + x) c + r + 1 - γ j c)
    (fun x => by have := γ.step (j - 1 - k + x) c; simp only [← add_assoc]; omega) fun x a => by simp only [← add_assoc, period]; ring
  have := γ.mono (!c) (show i - 1 ≤ j - 1 - 1 by omega); have := γ.back j c; have := γ.back (j - 1) c
  have := γ.sum (i - 1) c; have := γ.sum (i + 1) c; have := γ.sum j c; have := γ.sum (j + 1) c; have := γ.sum (j - 1 - 1) c
  refine ⟨δ, ?_⟩; simp only [Straight, e, ← add_assoc, ← add_sub_assoc, sub_add_cancel] at h ⊢; omega

end SteinbergForms.Unitary.Flow
