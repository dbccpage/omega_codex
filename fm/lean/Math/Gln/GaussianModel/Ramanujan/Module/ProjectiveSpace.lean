import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory MvPolynomial

variable (r : ℕ)

abbrev spaceDeg := weightedHomogeneousSubmodule ℤ fun _ : Fin (r + 1) => (1 : ℤ)

abbrev linesDeg := weightedHomogeneousSubmodule ℤ fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)

instance : GradedAlgebra (spaceDeg r) := weightedGradedAlgebra ..

instance : GradedAlgebra (linesDeg r) := weightedGradedAlgebra ..

@[simps] def space : Axes (spaceDeg r) r where
  h := 1
  x := X
  mem i := isWeightedHomogeneous_X ℤ _ i
  central _ _ := .all ..
  strong g i := ⟨0, Ideal.subset_span (Set.mem_iUnion.2 ⟨-g, by simpa using isWeightedHomogeneous_one ℤ _⟩)⟩

def elementary (j : ℕ) : MvPolynomial (Fin r × Fin 2) ℤ :=
  (∏ i : Fin r, (.C (X (i, 0)) + .C (X (i, 1)) * .X) : Polynomial (MvPolynomial (Fin r × Fin 2) ℤ)).coeff j

theorem elementary_mem (j : ℕ) : elementary r j ∈ linesDeg r 1 := by
  rw [← Finset.univ_sum_single (1 : Fin r → ℤ), elementary]
  induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one, isWeightedHomogeneous_one, isWeightedHomogeneous_zero]
  | cons i s _ h =>
    have m (e : Fin 2) : X (i, e) ∈ linesDeg r (Pi.single i 1) := isWeightedHomogeneous_X ℤ _ (i, e)
    rw [Finset.prod_cons, Finset.sum_cons, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    refine add_mem (SetLike.mul_mem_graded (m 0) (h j)) (SetLike.mul_mem_graded (m 1) ?_)
    cases j
    · rw [Polynomial.coeff_X_mul_zero]; exact zero_mem _
    · rw [Polynomial.coeff_X_mul]; exact h _

theorem elementary_mem_span (j : ℕ) (i : Fin r) : elementary r j ∈ Ideal.span {X (i, 0), X (i, 1)} := by
  have z (e : Fin 2) : Ideal.Quotient.mk (Ideal.span {X (i, 0), X (i, 1)}) (X (i, e) : MvPolynomial (Fin r × Fin 2) ℤ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by fin_cases e <;> simp))
  rw [← Ideal.Quotient.eq_zero_iff_mem, elementary, ← Polynomial.coeff_map, Polynomial.map_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z]), Polynomial.coeff_zero]

theorem elementary_strong (g : Fin r → ℤ) (j : ℕ) :
    elementary r j ∈ (Ideal.span (⋃ m : ℤ, (linesDeg r (g + m • 1) : Set (MvPolynomial (Fin r × Fin 2) ℤ)))).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨l, _⟩
  obtain ⟨m, h⟩ := Finite.exists_le (-g)
  have : ∃ i, ∀ e, X (i, e) ∈ p := by
    by_contra! k
    choose e k using k
    have w := IsWeightedHomogeneous.prod .univ _ _ fun i _ =>
      (isWeightedHomogeneous_X ℤ (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (i, e i)).pow (g i + m).toNat
    rw [show ∑ i, (g i + m).toNat • (Pi.single i 1 : Fin r → ℤ) = g + m • 1 by
      ext i; have : -g i ≤ m := h i; simp [Pi.single_apply]; omega] at w
    obtain ⟨i, -, q⟩ := Ideal.IsPrime.prod_mem_iff.1 (l (Ideal.subset_span (Set.mem_iUnion.2 ⟨m, w⟩)))
    exact k i (Ideal.IsPrime.mem_of_pow_mem ‹_› _ q)
  obtain ⟨i, k⟩ := this
  exact Ideal.span_le.2 (Set.pair_subset (k 0) (k 1)) (elementary_mem_span r j i)

@[simps] def lines : Axes (linesDeg r) r where
  h := 1
  x j := elementary r j
  mem _ := elementary_mem ..
  central _ _ := .all ..
  strong g j := elementary_strong r g j

variable {r} {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]

@[simps] def toSpace (𝔸 : Axes 𝒜 r) : Hom (space r) 𝔸 where
  deg := zmultiplesHom G 𝔸.h
  ring := (Subring.center B).subtype.comp
    (eval₂Hom (Int.castRingHom _) fun i => ⟨𝔸.x i, Subring.mem_center_iff.2 fun y => (𝔸.central i y).symm⟩)
  mem g x h := by
    induction h using IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | monomial d c e =>
      subst e
      induction d using Finsupp.induction with
      | zero => simpa using SetLike.intCast_mem_graded 𝒜 c
      | single_add i n d _ _ h =>
        rw [monomial_single_add, map_mul, map_add, map_add]
        exact SetLike.mul_mem_graded (by simpa [Finsupp.weight_single] using SetLike.pow_mem_graded n (𝔸.mem i)) h
  deg_h := by simp
  ring_x := by simp

end RamanujanBound.Axes
