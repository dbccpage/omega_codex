import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Product

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable {B : Torus W κ} {M : Matrix ι ι ℂ} {d : ι → ℂ}

theorem exists_real_linear (A : Torus V ι) (φ : V →ₗ[ℚ] ℂ) : ∃ ψ : (ι → ℂ) →ₗ[ℝ] ℂ, ∀ a, ψ (A.emb a) = φ a := by
  have := A.finite
  let b := finBasis ℚ V
  refine ⟨(A.realBasis b).constr ℝ (φ ∘ b), fun a => ?_⟩
  conv_rhs => rw [← b.sum_repr a]
  simp [-Basis.sum_repr, Rat.smul_def]

theorem exists_map {P : Matrix κ ι ℂ} (h : ∀ a, P *ᵥ A.emb a ∈ B.emb.range) : ∃ u : V →ₗ[ℚ] W, ∀ a, B.emb (u a) = P *ᵥ A.emb a := by
  choose u e using h
  exact ⟨⟨⟨u, fun _ _ => B.emb_injective (by simp [e, mulVec_add])⟩, fun _ _ => B.emb_injective (by simp [e, mulVec_smul])⟩, e⟩

theorem exists_nsmul_map (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (L : Submodule ℤ W) [L.IsLattice ℚ] (u : V →ₗ[ℚ] W) : ∃ k : ℕ, 0 < k ∧ ∀ a ∈ Λ, k • u a ∈ L :=
  have := isLattice_inf_comap Λ L u
  let ⟨n, p, m⟩ := exists_nsmul_le (Λ ⊓ L.comap (u.restrictScalars ℤ)) Λ
  ⟨n, p, fun a l => by simpa using (m a l).2⟩

variable [DecidableEq ι]

variable (A) in
def ends : Subalgebra ℚ (Matrix ι ι ℂ) where
  carrier := {M | ∀ a, M *ᵥ A.emb a ∈ A.emb.range}
  mul_mem' m n a := by obtain ⟨b, e⟩ := n a; rw [← mulVec_mulVec, ← e]; exact m b
  add_mem' m n a := by rw [add_mulVec]; exact add_mem (m a) (n a)
  algebraMap_mem' q a := ⟨q • a, by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩

theorem mem_ends (p : H.PosDef) (r : A.Rational H) (h : ∀ a b, ∃ q : ℚ, (herm H (M *ᵥ A.emb a) (A.emb b)).im = q) : M ∈ ends A := fun a => by
  have := A.finite
  obtain ⟨c, e⟩ := exists_dual p r (finBasis ℚ V)
  rw [← (A.realBasis (finBasis ℚ V)).sum_repr (M *ᵥ _)]
  exact sum_mem fun i _ => let ⟨q, h⟩ := h a (c i); ⟨-q • finBasis ℚ V i, by rw [← e, im_herm_comm p.1, h, emb_rat]; simp⟩

theorem exists_cm (A : Torus V ι) [h : A.HasCM] : ∃ χ, diagonal χ ∈ ends A ∧ Function.Injective (Sum.elim χ (star χ)) :=
  let ⟨u, χ, e, i⟩ := h.1; ⟨χ, fun a => ⟨u a, by ext; simp [e, mulVec_diagonal]⟩, i⟩

theorem star_mem_ends [h : A.HasCM] (m : diagonal d ∈ ends A) : diagonal (star d) ∈ ends A := by
  obtain ⟨H, k, p, r⟩ := h.2
  refine mem_ends p r fun a b => ?_
  obtain ⟨c, e⟩ := m b
  convert r.2 a c using 3
  rw [form, e, ← k.diagonal_diag]; congr 1
  simp only [herm, dotProduct, mulVec_diagonal, Pi.star_apply, star_mul]; congr! 1; ring

theorem exists_eigen (σ : ℂ ≃+* ℂ) (m : diagonal d ∈ ends A) (i) : ∃ j, σ (d i) = d j ∨ σ (d i) = conj (d j) := by
  obtain ⟨ψ, e⟩ := exists_real_linear A (σ.toAddMonoidHom.toRatLinearMap ∘ₗ .proj i ∘ₗ A.emb)
  replace e (a) : ψ (A.emb a) = σ (A.emb a i) := e a
  have c := ψ.continuous_of_finiteDimensional
  have k (z) : ψ (diagonal d *ᵥ z) = σ (d i) * ψ z := A.denseRange_emb.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
    obtain ⟨b, h⟩ := m a; rw [← h, e, e, h, mulVec_diagonal, map_mul]
  by_contra! n
  obtain rfl : ψ = 0 := LinearMap.pi_ext fun j x => by
    have k (x) : ψ (Pi.single j (d j * x)) = σ (d i) * ψ (Pi.single j x) := by rw [← k, diagonal_mulVec_single]
    have : d j * (d j * x) + Complex.normSq (d j) • x = (2 * (d j).re) • (d j * x) := by
      simp only [Complex.real_smul, ← Complex.add_conj, ← Complex.mul_conj]; ring
    replace := congr(ψ (Pi.single j $this))
    rw [Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul] at this
    simp only [k, Complex.real_smul, ← Complex.add_conj, ← Complex.mul_conj] at this
    exact (mul_eq_zero_iff_left (mul_ne_zero (sub_ne_zero.2 (n j).1) (sub_ne_zero.2 (n j).2))).1 (by linear_combination this)
  exact one_ne_zero (α := ℂ) (A.denseRange_emb.induction_on (p := (· i = 0)) 1 (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by simpa using (e a).symm)

theorem conj_comm [A.HasCM] (σ : ℂ ≃+* ℂ) (m : diagonal d ∈ ends A) (i) : σ (conj (d i)) = conj (σ (d i)) := by
  obtain ⟨j, a⟩ := exists_eigen σ (diagonal_add d _ ▸ add_mem m (star_mem_ends m)) i
  obtain ⟨k, b⟩ := exists_eigen σ (diagonal_sub d _ ▸ sub_mem m (star_mem_ends m)) i
  simp [Complex.ext_iff] at a b ⊢
  grind

theorem mem_span_pow {χ : ι → ℂ} (i : Function.Injective (Sum.elim χ (star χ))) (d : ι → ℂ) : d ∈ Submodule.span ℝ (Set.range fun k : ℕ => χ ^ k) := by
  obtain ⟨p, h⟩ : ∃ p : Polynomial ℂ, ∀ j, p.eval (Sum.elim χ (star χ) j) = Sum.elim d (star d) j :=
    ⟨_, fun j => Lagrange.eval_interpolate_at_node _ i.injOn (Finset.mem_univ j)⟩
  have : d = ∑ k ∈ .range (p.natDegree + 1), (p.coeff k).re • χ ^ k := by
    ext l
    have a := h (.inl l); have b := congr(conj $(h (.inr l)))
    simp [Polynomial.eval_eq_sum_range] at a b
    simp [Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib, a, b]
  rw [this]; exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem injective_conj [A.HasCM] (σ : ℂ ≃+* ℂ) (m : diagonal d ∈ ends A) (i : Function.Injective (Sum.elim d (star d))) :
    Function.Injective (Sum.elim (σ ∘ d) (star (σ ∘ d))) := by
  convert σ.injective.comp i; ext (_ | _) <;> simp [conj_comm σ m]

end Galois
end SteinbergForms.Abelian
