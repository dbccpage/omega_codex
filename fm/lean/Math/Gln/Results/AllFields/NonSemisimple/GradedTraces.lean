import Gln.Results.AllFields.NonSemisimple.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces

set_option autoImplicit false

open Matrix Module Finset WeilDeligneTheory WeilDeligneTheory.P

noncomputable section
namespace SectionsAndComplements.Close.Gs.Cut

theorem tO_range {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V] {A N : End E V} {ν : E}
    (h : A * N = ν • (N * A)) (hν : ν ≠ 0) {n : ℕ} (hn : N ^ n = 0) (j : ℕ) :
    tO A (LinearMap.range (N ^ j)) = ∑ m ∈ range n, pr A N m * ∑ i ∈ range (m + 1 - j), ν⁻¹ ^ i := by
  have : ∀ m, tO A (LinearMap.range (N ^ j)) = ∑ i ∈ range m, ν⁻¹ ^ i * tO A (KerInfRangePow₂ N (j + i)) +
      ν⁻¹ ^ m * tO A (LinearMap.range (N ^ (j + m))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, sum_range_succ, traceOn_eq_ker_add_inv_mul_map h hν (st_range h (j + m)), ← LinearMap.range_comp, ← End.mul_eq_comp,
        ← pow_succ', KerInfRangePow₂, add_assoc j]; ring
  rw [this n, pow_eq_zero_of_le (Nat.le_add_left n j) hn]
  simp only [LinearMap.range_zero, traceOn_bot, mul_zero, add_zero, traceOn_kerInfRangePow hn, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [mul_comm] <;> omega

variable {E : Type} [Field E] {n s : ℕ} {d : Fin s → ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n)

def flag (k : ℕ) : Submodule E (Fin n → E) where
  carrier := {v | ∀ a, k ≤ ((e.symm a).1 : ℕ) → v a = 0}
  add_mem' h h' a m := by rw [Pi.add_apply, h a m, h' a m, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c v h a m := by rw [Pi.smul_apply, h a m, smul_zero]

def part (i : Fin s) : (Fin n → E) →ₗ[E] (Fin (d i) → E) := LinearMap.funLeft E E fun b => e ⟨i, b⟩

def piece (R : Submodule E (Fin n → E)) (i : Fin s) : Submodule E (Fin (d i) → E) := (flag e (i + 1) ⊓ R).map (part e i)

theorem ker_part (i : Fin s) : LinearMap.ker (part (E := E) e i) ⊓ flag e (i + 1) = flag e i := by
  ext v
  refine ⟨fun h a m => ?_, fun h => ⟨funext fun b => h _ (by simp), fun a m => h a (by omega)⟩⟩
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective a
  rw [e.symm_apply_apply] at m
  rcases m.eq_or_lt with q | q
  · obtain rfl := Fin.ext q
    exact congrFun (LinearMap.mem_ker.1 h.1) b
  · exact h.2 _ (by rw [e.symm_apply_apply]; exact q)

theorem part_onto (i : Fin s) (u : Fin (d i) → E) : ∃ v ∈ flag e (i + 1), part e i v = u := by
  have inj : Function.Injective fun b : Fin (d i) => e ⟨i, b⟩ := e.injective.comp sigma_mk_injective
  refine ⟨Function.extend (fun b => e ⟨i, b⟩) u 0, fun a m => Function.extend_apply' _ _ _ ?_, funext fun b => inj.extend_apply _ _ _⟩
  rintro ⟨b, rfl⟩
  simp at m

variable {e} {A : Mat n E} {B : ∀ i, Mat (d i) E} (h : Blocks e A B)
include h

theorem st_flag (k : ℕ) : IsStableUnderEnd (L A) (flag e k) := fun v m a q =>
  show ∑ c, A a c * v c = 0 from sum_eq_zero fun c _ => by
    rcases lt_or_ge (e.symm c).1 (e.symm a).1 with r | r
    · rw [h.1 r, zero_mul]
    · rw [m c (q.trans r), mul_zero]

theorem part_apply (i : Fin s) (v) (m : v ∈ flag e (i + 1)) : part e i (L A v) = L (B i) (part e i v) := by
  funext b
  show ∑ c, A (e ⟨i, b⟩) c * v c = ∑ c, B i b c * v (e ⟨i, c⟩)
  rw [← e.sum_comp, Fintype.sum_sigma, sum_eq_single i]
  · exact sum_congr rfl fun c _ => by rw [h.2]
  · refine fun i' _ q => sum_eq_zero fun c _ => ?_
    rcases q.lt_or_gt with r | r
    · rw [h.1 (by simpa using r), zero_mul]
    · rw [m _ (by rw [e.symm_apply_apply]; exact r), mul_zero]
  · simp

theorem range_le (j : ℕ) (i : Fin s) : LinearMap.range (L (B i) ^ j) ≤ piece e (LinearMap.range (L A ^ j)) i := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, m, rfl⟩ := part_onto e i u
  have : (L A ^ j) v ∈ flag e (i + 1) ∧ part e i ((L A ^ j) v) = (L (B i) ^ j) (part e i v) := by
    induction j with
    | zero => exact ⟨m, rfl⟩
    | succ j ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih.2]
      exact ⟨st_flag h _ _ ih.1, part_apply h i _ ih.1⟩
  exact ⟨_, ⟨this.1, v, rfl⟩, this.2⟩

variable {R : Submodule E (Fin n → E)} (hR : IsStableUnderEnd (L A) R)
include hR

theorem st_piece (i : Fin s) : IsStableUnderEnd (L (B i)) (piece e R i) := by
  rintro _ ⟨v, m, rfl⟩
  exact ⟨_, (st_flag h _).inf hR v m, part_apply h i v m.1⟩

theorem tO_pieces : tO (L A) R = ∑ i, tO (L (B i)) (piece e R i) := by
  have step (i : Fin s) : tO (L (B i)) (piece e R i) = tO (L A) (flag e (i + 1) ⊓ R) - tO (L A) (flag e i ⊓ R) := by
    rw [traceOn_eq_ker_inf_add_map (A' := L (B i)) (part e i) ((st_flag h _).inf hR) fun v m => part_apply h i v m.1, ← inf_assoc, ker_part, add_sub_cancel_left]
    rfl
  have bot : flag (E := E) e 0 = ⊥ := eq_bot_iff.2 fun v m => funext fun a => m a (Nat.zero_le _)
  have top : flag (E := E) e s = ⊤ := eq_top_iff.2 fun v _ a m => absurd (e.symm a).1.2 m.not_gt
  simp only [step]
  rw [Fin.sum_univ_eq_sum_range fun i => tO (L A) (flag e (i + 1) ⊓ R) - tO (L A) (flag e i ⊓ R),
    sum_range_sub fun i => tO (L A) (flag e i ⊓ R), bot, top, bot_inf_eq, top_inf_eq, traceOn_bot, sub_zero]

end SectionsAndComplements.Close.Gs.Cut
