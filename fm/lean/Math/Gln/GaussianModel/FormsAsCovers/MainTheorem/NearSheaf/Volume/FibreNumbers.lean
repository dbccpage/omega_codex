import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.ReesLemma
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.PatchTest

noncomputable section
namespace FormsAsCovers.Summit.Near.Volume
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space Fibres
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor deg)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)

variable {P : Type} [Divisors P] {Ω : Set P} {d : ℕ} {z u v : P → ℝ}

theorem mem_whole : u ∈ (whole P).Div ↔ IsDivisor u :=
  ⟨fun h => (exists_dominates h).imp fun _ k => ⟨k.1, k.2⟩, fun ⟨H, k⟩ => Dominates.div (Y := whole P) (H := H) ⟨k.1, k.2⟩⟩

variable (Ω) in
theorem exists_extend : ∃ s : (Ω → ℝ) →ₗ[ℝ] P → ℝ, ∀ u, IsDivisor (s u) ∧ (u ∈ (space Ω).Div → on Ω (s u) = u) := by
  obtain ⟨r, e⟩ := (on Ω ∘ₗ (whole P).Div.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨s, rfl⟩ := r.exists_extend
  exact ⟨(whole P).Div.subtype ∘ₗ s, fun u => ⟨mem_whole.1 (s u).2, fun m => congrArg Subtype.val (LinearMap.congr_fun e ⟨u, ⟨_, up_div u⟩, on_up m⟩)⟩⟩

variable (Ω) in
def extend : (Ω → ℝ) →ₗ[ℝ] P → ℝ := (exists_extend Ω).choose

theorem extend_div (u) : IsDivisor (extend Ω u) := ((exists_extend Ω).choose_spec u).1

theorem on_extend {u} : u ∈ (space Ω).Div → on Ω (extend Ω u) = u := ((exists_extend Ω).choose_spec u).2

variable (Ω z) in
structure IsLeg : Prop where
  convex : IsConvex z
  nonneg : 0 ≤ z
  mem {p} : 0 < z p → p ∈ Ω

namespace IsLeg
variable (h : IsLeg Ω z) (C : Closure P d)
include h

theorem apart (a : IsDivisor u) (b : IsDivisor v) (k : ∀ p, 0 < z p → u p = 0 ∨ v p = 0) : C.cl z * (C.cl u * C.cl v) = 0 := by
  have key {u v} (a : IsDivisor u) (b : IsDivisor v) (k : ∀ p, 0 < z p → u p = 0 ∨ v p = 0) : C.cl z * C.cl u⁺ * C.cl v⁺ = 0 :=
    (Fin.prod_univ_three _).symm.trans <| C.apart (u := ![z, u⁺, v⁺]) (Fin.cases h.1.isDivisor (Fin.forall_fin_two.2 ⟨a.max .zero, b.max .zero⟩))
      (Fin.cases h.2 (Fin.forall_fin_two.2 ⟨posPart_nonneg _, posPart_nonneg _⟩)) fun p => (h.2 p).eq_or_lt'.elim (⟨0, ·⟩) fun q =>
        (k p q).elim (fun e => ⟨1, max_eq_right e.le⟩) fun e => ⟨2, max_eq_right e.le⟩
  rw [← posPart_sub_negPart u, ← posPart_sub_negPart v, map_sub, map_sub, ← posPart_neg, ← posPart_neg]
  linear_combination key a b k - key (v := -v) a b.neg (by simpa) - key (u := -u) a.neg b (by simpa) + key (u := -u) (v := -v) a.neg b.neg (by simpa)

theorem cl_extend (a : IsDivisor u) : C.cl z * C.cl (extend Ω (on Ω u)) = C.cl z * C.cl u := by
  have key {u v} (a : IsDivisor u) (b : IsDivisor v) (k : on Ω u = on Ω v) : C.cl z * C.cl (u - v)⁺ = 0 :=
    (Fin.prod_univ_two _).symm.trans <| C.apart (u := ![z, (u - v)⁺]) (Fin.forall_fin_two.2 ⟨h.1.isDivisor, (a.sub b).max .zero⟩)
      (Fin.forall_fin_two.2 ⟨h.2, posPart_nonneg _⟩) fun p => (h.2 p).eq_or_lt'.elim (⟨0, ·⟩) fun q => ⟨1, max_eq_right (sub_eq_zero.2 (congrFun k ⟨p, h.mem q⟩)).le⟩
  have e := on_extend (on_div (Ω := Ω) (mem_whole.2 a))
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← posPart_sub_negPart (_ - u), map_sub, mul_sub, ← posPart_neg, neg_sub, key (extend_div _) a e, key a (extend_div _) e.symm, sub_self]

def numbers : Numbers (Graph.Cycle C.Q) (space Ω) {p | 0 < z p} where
  cl := C.cl ∘ₗ extend Ω
  deg := deg ∘ₗ .mulLeft ℝ (C.cl z)
  apart {u v} a b k x := by
    have := h.apart C (extend_div u) (extend_div v) fun p q => (k ⟨p, h.mem q⟩ q).imp (congrFun (on_extend a) _).trans (congrFun (on_extend b) _).trans
    simp [← mul_assoc, (mul_assoc ..).trans this]
  nonneg {u x} a k n := by
    obtain ⟨v, b, pos, e⟩ : ∃ v, IsDivisor v ∧ 0 ≤ v ∧ C.cl z * C.cl (extend Ω u) = C.cl z * C.cl v := by
      refine ⟨(extend Ω u)⁺, (extend_div u).max .zero, posPart_nonneg _, ?_⟩
      have : C.cl z * C.cl (extend Ω u)⁻ = 0 := (Fin.prod_univ_two _).symm.trans <| C.apart (u := ![z, (extend Ω u)⁻])
        (Fin.forall_fin_two.2 ⟨h.1.isDivisor, (extend_div u).neg.max .zero⟩) (Fin.forall_fin_two.2 ⟨h.2, negPart_nonneg _⟩) fun p => (h.2 p).eq_or_lt'.elim (⟨0, ·⟩)
          fun q => ⟨1, max_eq_right (neg_nonpos.2 ((k ⟨p, h.mem q⟩ q).trans_eq (congrFun (on_extend a) _).symm))⟩
      conv_lhs => rw [← posPart_sub_negPart (extend Ω u), map_sub, mul_sub, this, sub_zero]
    change 0 ≤ deg (C.cl z * (C.cl (extend Ω u) * x))
    rw [← mul_assoc, e, mul_comm (C.cl z), mul_assoc]
    replace n := Subsemiring.mem_closure_iff.1 n
    induction n using AddSubmonoid.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => simpa [mul_add] using add_nonneg a b
    | mem x n =>
      refine Graph.Made.nonneg ?_ (C.divisor b) (C.nonneg b pos)
      induction n using Submonoid.closure_induction_left with
      | one => exact .cons (C.convex h.1) .one
      | mul_left _ m y _ ih =>
        obtain ⟨_, ⟨H, c, rfl⟩, rfl⟩ := m
        convert ih.cons (C.convex c) using 1
        exact (mul_assoc ..).symm.trans ((congrArg (· * y) (h.cl_extend C c.isDivisor)).trans ((mul_assoc ..).trans (mul_left_comm ..)))

theorem deg_on (a : IsDivisor u) (x) : (h.numbers C).deg ((h.numbers C).cl (on Ω u) * x) = (h.numbers C).deg (C.cl u * x) :=
  congrArg deg ((mul_assoc ..).symm.trans ((congrArg (· * x) (h.cl_extend C a)).trans (mul_assoc ..)))

theorem deg_pow (a : IsDivisor u) (k : ℕ) (x) : (h.numbers C).deg (x * (h.numbers C).cl (on Ω u) ^ k) = (h.numbers C).deg (x * C.cl u ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_left_comm, deg_on h C a, ← mul_assoc, ih]; congr 1; ring

end IsLeg
end FormsAsCovers.Summit.Near.Volume
