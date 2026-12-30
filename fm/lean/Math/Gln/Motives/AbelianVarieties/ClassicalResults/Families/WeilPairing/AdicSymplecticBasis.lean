import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex)

namespace AlternatingFormSymplecticBasis

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem exists_primitive (x : n → R) (hx : x ≠ 0) : ∃ (d : R) (x' u : n → R), d ≠ 0 ∧ x = d • x' ∧ x' ⬝ᵥ u = 1 := by
  obtain ⟨d, hI⟩ : ∃ d : R, Ideal.span (Set.range x) = Ideal.span {d} := (IsPrincipalIdealRing.principal _).principal
  have hdvd : ∀ i, d ∣ x i := fun i => Ideal.mem_span_singleton.1 (hI ▸ Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hI ▸ Ideal.mem_span_singleton_self d : d ∈ Ideal.span (Set.range x))
  choose x' hx' using hdvd
  have hd : d ≠ 0 := fun h => hx (funext fun i => by rw [hx' i, h, zero_mul, Pi.zero_apply])
  refine ⟨d, x', u, hd, funext fun i => hx' i, mul_left_cancel₀ hd ?_⟩
  rw [mul_one, dotProduct, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← hx' i, mul_comm]).trans hu

variable [CharZero R]

theorem exists_pairs (B : (n → R) →ₗ[R] (n → R) →ₗ[R] R) (hB : ∀ x y, B x y = -B y x)
    (hu : ∀ u : n → R, ∃ y, ∀ x, B x y = x ⬝ᵥ u) (k : ℕ) (hk : 2 * k ≤ Fintype.card n) :
    ∃ e f : Fin k → n → R, (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (f i) (f j) = 0) ∧
      ∀ i j, B (e i) (f j) = if i = j then 1 else 0 := by
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨e, f, hee, hff, hef⟩ := ih (by omega)
    have h0 : ∀ x, B x x = 0 := fun x => CharZero.eq_neg_self_iff.1 (hB x x)
    let L : (n → R) →ₗ[R] (Fin k ⊕ Fin k → R) := LinearMap.pi fun i => B (Sum.elim e f i)
    have hL : ¬ Function.Injective L := fun h => by
      have := LinearMap.finrank_le_finrank_of_injective h
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
      omega
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨x₀, hx₀, hne⟩ := hL
    obtain ⟨d, x, u, hd, rfl, hxu⟩ := exists_primitive x₀ hne
    rw [map_smul, smul_eq_zero_iff_right hd] at hx₀
    have hex : ∀ i, B (e i) x = 0 := fun i => congrFun hx₀ (Sum.inl i)
    have hfx : ∀ i, B (f i) x = 0 := fun i => congrFun hx₀ (Sum.inr i)
    obtain ⟨v, hv⟩ := hu u
    have hfe : ∀ i j, B (f i) (e j) = -if j = i then 1 else 0 := fun i j => by rw [hB, hef]
    obtain ⟨y, hy⟩ : ∃ y, y = v - ∑ i, B v (f i) • e i + ∑ i, B v (e i) • f i := ⟨_, rfl⟩
    have hyw : ∀ w, B y w = B v w - ∑ i, B v (f i) * B (e i) w + ∑ i, B v (e i) * B (f i) w := fun w => by
      simp only [hy, map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hye : ∀ j, B y (e j) = 0 := fun j => by simp [hyw, hee, hfe]
    have hyf : ∀ j, B y (f j) = 0 := fun j => by simp [hyw, hff, hef]
    have hxy : B x y = 1 := by
      rw [hB, hyw, hB v x, hv, hxu]; simp [hex, hfx]
    have hey : ∀ j, B (e j) y = 0 := fun j => by rw [hB, hye, neg_zero]
    have hfy : ∀ j, B (f j) y = 0 := fun j => by rw [hB, hyf, neg_zero]
    have hxe : ∀ j, B x (e j) = 0 := fun j => by rw [hB, hex, neg_zero]
    have hxf : ∀ j, B x (f j) = 0 := fun j => by rw [hB, hfx, neg_zero]
    refine ⟨Fin.cons x e, Fin.cons y f, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, h0, hxe, hex, hee]
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, h0, hyf, hfy, hff]
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, hxy, hxf, hey, hef, Fin.succ_inj, Fin.succ_ne_zero,
          (Fin.succ_ne_zero _).symm, ite_true, ite_false]


theorem exists_basis (g : ℕ) (ψ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (hψ : ψᵀ = -ψ) (hdet : IsUnit ψ.det) :
    ∃ F : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R, IsUnit F.det ∧ Fᵀ * ψ * F = J (Fin g) R := by
  have hB : ∀ x y, toBilin' ψ x y = -toBilin' ψ y x := fun x y => by
    rw [toBilin'_apply', toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose, hψ, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  obtain ⟨e, f, hee, hff, hef⟩ := exists_pairs (toBilin' ψ) hB
    (fun u => ⟨ψ⁻¹ *ᵥ u, fun x => by
      rw [toBilin'_apply', mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩) g
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hfe : ∀ i j, toBilin' ψ (f i) (e j) = -if i = j then 1 else 0 := fun i j => by
    rw [hB, hef]; simp only [eq_comm]
  let c : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.of (Sum.elim f e)
  have hc : ∀ i j, (c * ψ * cᵀ) i j = toBilin' ψ (Sum.elim f e i) (Sum.elim f e j) := fun i j => by
    rw [toBilin'_apply', Matrix.mul_assoc]; rfl
  have h : cᵀᵀ * ψ * cᵀ = J (Fin g) R := by
    ext i j
    rw [transpose_transpose, hc]
    rcases i with i | i <;> rcases j with j | j <;> simp [J, hee, hff, hef, hfe, one_apply]
  refine ⟨cᵀ, ?_, h⟩
  have := isUnit_det_J (Fin g) R
  rw [← h, det_mul] at this
  exact isUnit_of_mul_isUnit_right this

end AlternatingFormSymplecticBasis

theorem symplectic (ℓ : ℕ) [Fact ℓ.Prime] : LSymplectic ℓ := by
  intro g Ψ hΨ hu
  obtain ⟨F, hF, h⟩ := AlternatingFormSymplecticBasis.exists_basis g Ψ hΨ ((isUnit_iff_isUnit_det _).1 hu)
  exact ⟨F, (isUnit_iff_isUnit_det _).2 hF, h⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
