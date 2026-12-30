import Gln.GaussianModel.Ramanujan.Variety.Grading
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases

noncomputable section
namespace RamanujanBound.Variety
open Finset
variable {k : Type} [CommRing k] (X : Variety k) (Q : ℕ) {ι : Type*} [Fintype ι]

open Classical in
def rootProj (l : X.G) : X.A →ₗ[k] X.A := if h : ∃ g, Q • g = l then X.O.proj h.choose else 0

variable {X Q} {g l : X.G}

theorem ratioMonomial_mem {u s : ι → X.Form} {γ : ι → X.G} (h : ∀ i, (u i).deg = γ i + (s i).deg) (α : ι → Fin Q) :
    ratioMonomial (fun i => (u i).val) (fun i => (s i).val) α ∈ X.deg (Q • ∑ i, (s i).deg + ∑ i, (α i : ℕ) • γ i) := by
  rw [smul_sum, ← sum_add_distrib]
  exact SetLike.prod_mem_graded X.deg _ _ fun i _ => X.mul_mem (X.pow_mem (u i).mem _) (X.pow_mem (s i).mem _)
    (by rw [h, smul_add, add_assoc, ← add_smul, Nat.add_sub_cancel' (α i).2.le, add_comm])

theorem smallMonomial_mem (v : ι → X.Form) (α : ι → Fin Q) : smallMonomial (fun i => (v i).val) α ∈ X.deg (∑ i, (α i : ℕ) • (v i).deg) :=
  SetLike.prod_mem_graded X.deg _ _ fun i _ => X.pow_mem (v i).mem _

theorem rootProj_of_ne (h : ∀ g, Q • g ≠ l) (a : X.A) : X.rootProj Q l a = 0 := by simp [rootProj, h]

variable [H : AddPow X.A Q]

theorem rootProj_of_eq (e : Q • g = l) : X.rootProj Q l = X.O.proj g := by
  have h : ∃ g, Q • g = l := ⟨g, e⟩
  rw [rootProj, dite_eq_left h, nsmul_right_injective H.ne_zero (h.choose_spec.trans e.symm)]

theorem proj_pow (l : X.G) (a : X.A) : X.O.proj l (a ^ Q) = X.rootProj Q l a ^ Q := by
  by_cases! h : ∃ g, Q • g = l
  · obtain ⟨g, rfl⟩ := h
    rw [rootProj_of_eq rfl]
    exact X.O.proj_comm X.O (AddPow.hom X.A Q) (nsmul_right_injective H.ne_zero) (fun _ _ h => X.pow_mem h Q) g a
  · rw [rootProj_of_ne h, zero_pow H.ne_zero]
    refine X.O.induction (fun g a m => X.O.proj_of_ne (X.pow_mem m Q) (h g)) (fun a b ha hb => ?_) a
    rw [H.add, map_add, ha, hb, add_zero]

variable {e : ι → X.A} {δ : ι → X.G} (he : ∀ i, e i ∈ X.deg (δ i))
include he

theorem proj_frobComb (l : X.G) (c : ι → X.A) : X.O.proj l (∑ i, c i ^ Q * e i) = ∑ i, X.rootProj Q (l - δ i) (c i) ^ Q * e i := by
  simp only [map_sum, ← proj_pow]
  exact sum_congr rfl fun i _ => X.O.proj_smul_right (he i) l _

theorem exists_frobDual_form {z : X.A} (D : FrobDual Q e z) {x : X.Point} (n : z ∉ x.ideal) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ Nonempty (FrobDual Q e s.val) := by
  obtain ⟨σ, h⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) n)
  let s : X.Form := ⟨σ, X.O.proj σ z, X.O.proj_mem σ z⟩
  refine ⟨s * s, x.isPrime.mul_notMem h h, FrobDual.of_killed (fun c zero i => ?_) fun a => ?_⟩
  · rw [← X.O.sum_proj (c i), mul_sum]
    refine sum_eq_zero fun g _ => ?_
    have := congrArg (D.θ i) (proj_frobComb (Q := Q) he (Q • g + δ i) c)
    rw [zero, D.θ_sum, rootProj_of_eq (add_sub_cancel_right ..).symm, map_zero, map_zero, mul_comm] at this
    simpa [← this] using (X.O.proj_smul_right (X.O.proj_mem g (c i)) (σ + g) z).symm
  · refine X.O.induction (P := fun a => ∃ c, frobComb Q e c = s.val ^ Q * a) (fun l a m => ?_) ?_ a
    · refine ⟨_, (proj_frobComb he (Q • σ + l) (D.θ · a)).symm.trans ?_⟩
      rw [D.sum_θ, ← smul_eq_mul, X.O.proj_smul_right m, proj_pow, rootProj_of_eq (add_sub_cancel_right ..).symm, smul_eq_mul]
    · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c + d, by rw [map_add, hc, hd, mul_add]⟩

theorem exists_frobDual_graded {s : X.Form} (D : FrobDual Q e s.val) : ∃ E : FrobDual Q e (s * s).val,
    (∀ i g, ∀ f ∈ X.deg (Q • g + δ i), E.θ i f ∈ X.deg (g + (s * s).deg)) ∧ ∀ i l, ∀ f ∈ X.deg l, (∀ g, Q • g + δ i ≠ l) → E.θ i f = 0 := by
  have key (i) {l f} (h : f ∈ X.deg l) : s.val * D.θ i f = X.rootProj Q (Q • s.deg + l - δ i) (D.θ i f) * s.val := by
    have := congrArg (D.θ i) (proj_frobComb (Q := Q) he (Q • s.deg + l) (D.θ · f))
    rwa [D.sum_θ, D.θ_sum, X.O.proj_of_mem (X.mul_mem (X.pow_mem s.mem Q) h), D.θ_mul] at this
  refine ⟨D.mul s.val rfl, fun i g f h => ?_, fun i l f h n => ?_⟩ <;> erw [FrobDual.mul_θ, key i h]
  · rw [rootProj_of_eq (g := g + s.deg) (by module)]
    exact X.mul_mem (X.O.proj_mem ..) s.mem (add_assoc ..)
  · rw [rootProj_of_ne fun g e => n (g - s.deg) (by rw [smul_sub, e]; abel), zero_mul]

end RamanujanBound.Variety
