import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Independence
import Gln.Reciprocity.FontaineMazur.Character.Trace.Defs

noncomputable section

open Matrix

namespace FontaineMazurTheory.Automorphy.CMFields.Above

variable {G k n : Type} [Group G] [Field k] [Fintype n] [DecidableEq n] {H : Subgroup G} {M : G → Matrix n n k} {g x : G}

variable (H M) in
structure IsExtended : Prop where
  zero : ∀ g ∉ H, M g = 0
  one : M 1 = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, M (g * h) = M g * M h

variable (H M) in
def into (x : G) : Matrix ((G ⧸ H) × n) n k := .of fun y => M (y.1.out⁻¹ * x) y.2

variable (H M) in
def onto (x : G) : Matrix n ((G ⧸ H) × n) k := .of fun i y => M (x⁻¹ * y.1.out) i y.2

variable (k n) in
def projector [DecidableEq (G ⧸ H)] (y : G ⧸ H) : Matrix ((G ⧸ H) × n) ((G ⧸ H) × n) k := diagonal fun z => if z.1 = y then 1 else 0

theorem out_mem_iff {y : G ⧸ H} : y.out⁻¹ * x ∈ H ↔ y = x := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']

namespace IsExtended

variable (h : IsExtended H M)
include h

theorem mul_left (mem : g ∈ H) (a : G) : M (g * a) = M g * M a := by
  by_cases m : a ∈ H
  · exact h.mul g mem a m
  · rw [h.zero a m, h.zero _ (by rwa [H.mul_mem_cancel_left mem]), mul_zero]

theorem mul_right (a : G) (mem : g ∈ H) : M (a * g) = M a * M g := by
  by_cases m : a ∈ H
  · exact h.mul a m g mem
  · rw [h.zero a m, h.zero _ (by rwa [H.mul_mem_cancel_right mem]), zero_mul]

theorem twist [TopologicalSpace G] {χ : G → k} (hχ : IsFiniteCharacter H χ) : IsExtended H fun g => χ g • M g :=
  ⟨fun g no => by rw [h.zero g no, smul_zero], by rw [hχ.one.self_of_nhds, one_smul, h.one],
    fun a ha b hb => by rw [hχ.mul a ha b hb, h.mul a ha b hb, smul_mul_smul_comm]⟩

theorem apply_of_ne {y : G ⧸ H} (ne : y ≠ x) : M (y.out⁻¹ * x) = 0 := h.zero _ (mt out_mem_iff.1 ne)

theorem apply_of_smul_ne {y z : G ⧸ H} (ne : y ≠ g • z) : M (y.out⁻¹ * g * z.out) = 0 := by
  rw [mul_assoc]
  exact h.apply_of_ne (by rwa [← smul_eq_mul, MulAction.Quotient.mk_smul_out])

variable [Fintype (G ⧸ H)]

theorem sum_mul (a b : G) (i j : n) : ∑ y : (G ⧸ H) × n, M (a * y.1.out) i y.2 * M (y.1.out⁻¹ * b) y.2 j = M (a * b) i j := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (b : G ⧸ H) fun y ne => by simp [h.apply_of_ne ne]]
  dsimp only
  rw [← mul_apply, ← h.mul_right _ (out_mem_iff.2 rfl), mul_assoc, mul_inv_cancel_left]

theorem onto_mul_into (x : G) : onto H M x * into H M x = 1 := Matrix.ext fun i j => (h.sum_mul x⁻¹ x i j).trans (by rw [inv_mul_cancel, h.one])

variable [DecidableEq (G ⧸ H)]

def induced : G →* Matrix ((G ⧸ H) × n) ((G ⧸ H) × n) k where
  toFun g := .of fun y z => M (y.1.out⁻¹ * g * z.1.out) y.2 z.2
  map_one' := by
    ext ⟨y, i⟩ ⟨z, j⟩
    rcases eq_or_ne y z with rfl | ne
    · simp [h.one, one_apply]
    · rw [of_apply, h.apply_of_smul_ne (by simpa)]; simp [ne]
  map_mul' a b := Matrix.ext fun y z => by simpa only [mul_apply, of_apply, mul_assoc] using (h.sum_mul (y.1.out⁻¹ * a) (b * z.1.out) y.2 z.2).symm

theorem induced_apply (g : G) (y z) : h.induced g y z = M (y.1.out⁻¹ * g * z.1.out) y.2 z.2 := rfl

theorem trace_induced : (fun g => (h.induced g).trace) = Character.ind H fun g => (M g).trace :=
  funext fun g => by rw [Character.ind, finsum_eq_sum_of_fintype]; exact Fintype.sum_prod_type _

theorem induced_mul_into (mem : x⁻¹ * g * x ∈ H) : h.induced g * into H M x = into H M x * M (x⁻¹ * g * x) :=
  Matrix.ext fun y j => (h.sum_mul _ x y.2 j).trans (.trans (by group) (congrFun₂ (h.mul_right (y.1.out⁻¹ * x) mem) y.2 j))

theorem onto_mul_induced (mem : g ∈ H) : onto H M 1 * h.induced g = M g * onto H M 1 := Matrix.ext fun i z => by
  simpa only [mul_apply, onto, induced_apply, of_apply, mul_assoc, inv_one, one_mul, h.mul_left mem] using h.sum_mul 1 (g * z.1.out) i z.2

theorem projector_mul_into (x : G) : projector k n (x : G ⧸ H) * into H M x = into H M x := by
  ext y j
  by_cases e : y.1 = x <;> simp [projector, into, e, h.apply_of_ne]

theorem projector_comm (fixes : ∀ z : G ⧸ H, g • z = z) (y : G ⧸ H) : projector k n y * h.induced g = h.induced g * projector k n y := by
  ext a b
  rcases eq_or_ne a.1 b.1 with e | ne
  · simp [projector, e]
  · simp [projector, induced_apply, h.apply_of_smul_ne (ne.trans_eq (fixes _).symm)]

theorem induced_twist [TopologicalSpace G] {χ : G → k} (hχ : IsFiniteCharacter H χ) (fixes : ∀ z : G ⧸ H, g • z = z)
    (one : ∀ z : G ⧸ H, χ (z.out⁻¹ * g * z.out) = 1) : (h.twist hχ).induced g = h.induced g := by
  ext a b
  rcases eq_or_ne a.1 b.1 with e | ne
  · simp [induced_apply, e, one]
  · simp [induced_apply, h.apply_of_smul_ne (ne.trans_eq (fixes _).symm)]

end IsExtended

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

theorem projector_mul_self (y : G ⧸ H) : projector k n y * projector k n y = projector k n y := by simp +contextual [projector]

theorem trace_projector (y : G ⧸ H) : (projector k n y).trace = Fintype.card n := by
  rw [projector, trace_diagonal, Fintype.sum_prod_type_right]; simp

end FontaineMazurTheory.Automorphy.CMFields.Above
