import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.UpperNumbering

noncomputable section
namespace QuaternionForms.Local.Fields
open WeilGroup Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {w : WeilGroup p} {J : Subgroup (WeilGroup p)} {L : ℕ → Subgroup (WeilGroup p)} {q n : ℕ} {s : ℝ}

structure Tower (J : Subgroup 𝕎) (q : ℕ) (L : ℕ → Subgroup 𝕎) : Prop where
  zero : L 0 = J
  pos : 0 < q
  inertial (n : ℕ) : Inertial (L n)
  index (n : ℕ) : (L (n + 1)).relIndex J = q ^ n * (q - 1)
  step (n : ℕ) : OneBreak (up (ramificationGroup p) (L n)) (L (n + 1)) (q ^ n)

namespace Tower
variable (t : Tower J q L)
include t

theorem anti : Antitone L := antitone_nat_of_succ_le fun n => (t.step n).le.trans up_le
theorem le (n) : L n ≤ J := t.zero ▸ t.anti n.zero_le

theorem numbering (l : n < s) : up (ramificationGroup p) (L n) (q ^ n + (L n).relIndex J * (s - (n + 1))) = up (ramificationGroup p) J s := by
  induction n with
  | zero => simp [t.zero]
  | succ n ih =>
    push_cast at l
    have j := t.inertial n
    have pos := Nat.pos_of_ne_zero (relIndex_ne_zero_of_isOpen j.isOpen (t.zero ▸ t.inertial 0).compact)
    rw [← ih (by linarith), ← (t.step n).up_high j.filtration (lt_add_of_pos_right _ (mul_pos (mod_cast pos) (sub_pos.2 l))),
      (isFiltration_ram p).up_up j.isOpen j.le_ram (t.inertial _).isOpen (t.anti n.le_succ), add_sub_cancel_left, ← mul_assoc, ← Nat.cast_mul,
      j.up_zero, relIndex_mul_relIndex _ _ _ (t.anti n.le_succ) (t.le n), t.index]
    congr 1; push_cast [Nat.cast_pred t.pos]; ring

theorem up_eq (n : ℕ) : up (ramificationGroup p) (L n) (q ^ n) = up (ramificationGroup p) J (n + 1) := by simpa using t.numbering (lt_add_one (n : ℝ))
theorem below (n : ℕ) : Below (up (ramificationGroup p) J) (L n) n := fun _ l => t.numbering l ▸ up_le

theorem last_index (n : ℕ) : (L (n + 1)).relIndex (up (ramificationGroup p) J (n + 1)) = if n = 0 then q - 1 else q := by
  rw [← t.up_eq, (t.step n).relIndex (t.inertial n).filtration, (t.inertial n).up_zero]
  cases n with
  | zero => simp [t.zero, t.index]
  | succ n =>
    refine mul_right_cancel₀ (relIndex_ne_zero_of_isOpen (t.inertial (n + 1)).isOpen (t.zero ▸ t.inertial 0).compact) ?_
    rw [relIndex_mul_relIndex _ _ _ (t.anti (Nat.le_succ _)) (t.le _), t.index, t.index]; simp [pow_succ', mul_assoc]

theorem exists_mul (m : w ∈ L n) (k : ℕ) : ∃ g ∈ up (ramificationGroup p) J (n + 1), ∃ v ∈ L (n + k), g * v = w := by
  induction k with
  | zero => exact ⟨1, one_mem _, w, m, one_mul _⟩
  | succ k ih =>
    obtain ⟨g, a, v, b, e⟩ := ih
    rw [← (t.inertial _).up_zero, ← (t.step _).sup, (t.inertial _).filtration.mem_sup (t.step _).le, t.up_eq] at b
    obtain ⟨h, b, u, c, rfl⟩ := b
    exact ⟨g * h, mul_mem a ((t.zero ▸ t.inertial 0).filtration.anti (by simp) b), u, c, by rwa [mul_assoc]⟩

end Tower
end QuaternionForms.Local.Fields
