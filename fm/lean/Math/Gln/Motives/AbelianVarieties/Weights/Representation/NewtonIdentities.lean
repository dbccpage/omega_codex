import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues

noncomputable section
namespace Weights.Rep
open Finset MvPolynomial

variable {k G V : Type} [Field k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem exists_newton (ρ : Representation k G V) (g : G) : ∃ (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] k),
    (∀ i, f (esymm _ k i) = (extPow ρ i).character g) ∧ ∀ j, f (psum _ k j) = ρ.character (g ^ j) := by
  obtain ⟨n, x, h⟩ : ∃ (n : ℕ) (x : Fin n → k), eigs (ρ g) = univ.val.map x :=
    ⟨_, (eigs (ρ g)).toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  refine ⟨n, aeval x, fun i => by rw [aeval_esymm_eq_multiset_esymm, character_extPow, h], fun j => ?_⟩
  rw [character_pow, h, Multiset.map_map, psum, map_sum]
  exact sum_congr rfl fun i _ => by simp

theorem newton_pow (ρ : Representation k G V) (g : G) {j : ℕ} (h : 0 < j) :
    ρ.character (g ^ j) = (-1) ^ (j + 1) * j * (extPow ρ j).character g -
      ∑ a ∈ antidiagonal j with a.1 ∈ Set.Ioo 0 j, (-1) ^ a.1 * (extPow ρ a.1).character g * ρ.character (g ^ a.2) := by
  obtain ⟨n, f, h1, h2⟩ := exists_newton ρ g
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, h1, h2] using
    congrArg f (psum_eq_mul_esymm_sub_sum (Fin n) k j h)

theorem newton_ext (ρ : Representation k G V) (g : G) (j : ℕ) :
    j * (extPow ρ j).character g = (-1) ^ (j + 1) *
      ∑ a ∈ antidiagonal j with a.1 < j, (-1) ^ a.1 * (extPow ρ a.1).character g * ρ.character (g ^ a.2) := by
  obtain ⟨n, f, h1, h2⟩ := exists_newton ρ g
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, h1, h2] using
    congrArg f (mul_esymm_eq_sum (Fin n) k j)

end Weights.Rep
