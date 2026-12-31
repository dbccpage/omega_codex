import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory MvPolynomial Axes

def box (r : ℕ) (c : ℤ) : Finset (Fin r → ℤ) := Fintype.piFinset fun _ => {c, c + 1}

variable {r : ℕ} {R : Type} [Ring R] [BigLength R]

theorem mem_box {c : ℤ} {a : Fin r → ℤ} : a ∈ box r c ↔ ∀ i, a i = c ∨ a i = c + 1 := by simp [box]

def weight (z : Fin r → ℂ) (a : Fin r → ℤ) : ℂ := ∏ i, if a i = 0 then 1 - z i else z i

def hilb (E : (lines r).Large R) (z : Fin r → ℂ) : ℂ := ∑ a ∈ box r 0, weight z a * E.chi a

@[simps] def perm (s : Equiv.Perm (Fin r)) : Hom (lines r) (lines r) where
  deg := .mk' (fun a => a ∘ s.symm) fun _ _ => rfl
  ring := (rename (Prod.map s id)).toRingHom
  mem g x h := by
    induction h using IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | monomial d c e =>
      subst e
      show IsWeightedHomogeneous _ (rename _ _) _
      rw [rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add d e h k => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, h, k]
      | single i n => ext k; simp [Finsupp.weight_single, Pi.single_apply, Equiv.symm_apply_eq]
  deg_h := rfl
  ring_x j := by
    simp only [lines_x, elementary]
    rw [← Polynomial.coeff_map, Polynomial.map_prod]
    refine congrArg (Polynomial.coeff · j) ?_
    exact Fintype.prod_equiv s _ _ fun i => by simp

end RamanujanBound.Lines
