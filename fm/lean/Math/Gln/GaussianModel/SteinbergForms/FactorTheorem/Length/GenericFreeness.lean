import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic

namespace SteinbergForms.Length
open Finset Matrix
open scoped TensorProduct

variable {L R B d α : Type} [Field L] [Fintype d] [DecidableEq d]

theorem exists_det_ne (v : α → d → L) (h : ∀ c, (∀ a, v a ⬝ᵥ c = 0) → c = 0) : ∃ a : d → α, (of (v ∘ a)).det ≠ 0 := by
  obtain ⟨κ, a, -, e, li⟩ := exists_linearIndependent' L v
  have top : Submodule.span L (Set.range v) = ⊤ := by_contra fun n => by
    obtain ⟨f, n, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨c, rfl⟩ := (dotProductEquiv L d).surjective f
    exact n (by rw [h c fun a => (dotProduct_comm ..).trans (l (Submodule.subset_span ⟨a, rfl⟩)), map_zero])
  let j := (Pi.basisFun L d).indexEquiv (.mk li (e.trans top).ge)
  exact ⟨a ∘ j, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (li.comp j j.injective))).ne_zero⟩

open Polynomial in
theorem isNilpotent_of_trace [CharZero L] {M : Matrix d d L} (h : ∀ k, (M ^ (k + 1)).trace = 0) : IsNilpotent M := by
  obtain ⟨q, e, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ M.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 M.charpoly = n at e
  rw [C_0, sub_zero] at e nd
  obtain ⟨a, b, c⟩ := (irreducible_X.coprime_iff_not_dvd.2 nd).pow_left (m := n + 1)
  have eq {p p'} (r) (h : p = p' + r * (X ^ n * q)) : aeval M p = aeval M p' := by rw [h, ← e]; simp [aeval_self_charpoly]
  have t (p : L[X]) : (aeval M (p * X ^ (n + 1))).trace = 0 := by
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [add_mul, map_add, trace_add, a, b, add_zero]
    | monomial k c => simp [← Algebra.smul_def, ← pow_add, ← add_assoc, h]
  have i : IsIdempotentElem (aeval M (a * X ^ (n + 1))) := (map_mul ..).symm.trans (eq (-a * b * X) (by linear_combination a * X ^ (n + 1) * c))
  have z : aeval M (a * X ^ (n + 1)) = 0 := (map_eq_zero_iff _ toLinAlgEquiv'.injective).1 (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (i.map toLinAlgEquiv') ((trace_toLin'_eq _).trans (t a)))
  exact ⟨n, by rw [← aeval_X_pow (R := L), eq (p' := a * X ^ (n + 1) * X ^ n) b (by linear_combination -X ^ n * c), map_mul, z, zero_mul]⟩

variable [CommRing R] [CommRing B] [Algebra R B]

structure Coordinates (e : d → B) (Δ : R) where
  co : B →ₗ[R] d → R
  sum (f) : ∑ p, co f p • e p = Δ • f
  self (p) : co (e p) = Δ • Pi.single p 1

namespace Coordinates
variable {e : d → B} {Δ : R} (c : Coordinates e Δ)

def mat : B →ₗ[R] Matrix d d R := LinearMap.pi fun p => c.co ∘ₗ .mulRight R (e p)

theorem mat_apply (f p q) : c.mat f p q = c.co (f * e p) q := rfl

def gram : Matrix d d R := of fun p q => (c.mat (e p * e q)).trace

theorem gram_mulVec (x p) : (c.gram *ᵥ x) p = (c.mat (e p * ∑ q, x q • e q)).trace := by simp [gram, mulVec, dotProduct, Finset.mul_sum, mul_comm]

theorem exists_rep [Algebra R L] (n : algebraMap R L Δ ≠ 0) : ∃ ρ : B →ₐ[R] Matrix d d L, ∀ f, (c.mat f).map (algebraMap R L) = algebraMap R L Δ • ρ f := by
  refine ⟨.ofLinearMap ((algebraMap R L Δ)⁻¹ • (Algebra.linearMap R L).mapMatrix ∘ₗ c.mat) ?_ fun f g => ?_, fun f => (smul_inv_smul₀ n _).symm⟩ <;> ext p q
  · change _ * algebraMap R L (c.mat 1 p q) = if p = q then 1 else 0; by_cases h : p = q <;> simp [mat_apply, c.self, h, n]
  have := congr(algebraMap R L (c.co (g * $(c.sum (f * e p))) q))
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, mul_comm g f] at this
  simp [mat_apply, mul_apply, mul_mul_mul_comm (algebraMap R L Δ)⁻¹ (algebraMap R L _), ← Finset.mul_sum, this]; field_simp

theorem det_ne [IsDomain R] [CharZero R] [IsReduced B] (n : Δ ≠ 0) : c.gram.det ≠ 0 := fun z => by
  obtain ⟨x, nx, z⟩ := exists_mulVec_eq_zero_iff.2 z
  obtain ⟨N, eN⟩ : ∃ N, ∑ q, x q • e q = N := ⟨_, rfl⟩
  have t (f) : (c.mat (f * N)).trace = 0 := by
    simp only [funext_iff, gram_mulVec, eN] at z
    simpa [Finset.sum_mul, z, n] using congr((c.mat ($(c.sum f) * N)).trace).symm
  have n' := (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 n
  obtain ⟨ρ, eρ⟩ := c.exists_rep n'
  obtain ⟨k, z⟩ := isNilpotent_of_trace (M := ρ N) fun k => by
    have := congr(trace $(eρ (N ^ k * N)))
    rw [← AddMonoidHom.map_trace, t] at this; simpa [n, pow_succ] using this.symm
  have z (p) : Δ • (N ^ k * e p) = 0 := (c.sum _).symm.trans <| sum_eq_zero fun q _ => by
    rw [show c.co (N ^ k * e p) q = 0 by simpa [z, mat_apply] using congr($(eρ (N ^ k)) p q), zero_smul]
  have z : Δ • (N ^ k * N) = 0 := by nth_rw 2 [← eN]; simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_comm Δ (x _), z]; simp
  have z : Δ • N = 0 := IsNilpotent.eq_zero ⟨k + 1, by rw [_root_.smul_pow, pow_succ, pow_succ, mul_smul, z, smul_zero]⟩
  exact nx (funext fun p => by simpa [← eN, c.self, n, Pi.single_apply] using congr(c.co $z p))

theorem exists_points [Module.Finite R B] [IsAlgClosed L] [Algebra R L] (n : algebraMap R L Δ ≠ 0) (n' : algebraMap R L c.gram.det ≠ 0) :
    ∃ χ : d → B →ₐ[R] L, algebraMap R L c.gram.det = algebraMap R L Δ ^ Fintype.card d * (of fun p a => χ a (e p)).det ^ 2 := by
  obtain ⟨ρ, eρ⟩ := c.exists_rep n
  have eg : (algebraMap R L).mapMatrix c.gram = algebraMap R L Δ • of fun p q => (ρ (e p * e q)).trace := by
    ext p q; exact (AddMonoidHom.map_trace (algebraMap R L) (c.mat (e p * e q))).trans (by rw [eρ, trace_smul]; rfl)
  rw [RingHom.map_det, eg, det_smul] at n' ⊢
  obtain ⟨χ, u⟩ := exists_det_ne (fun (χ : B →ₐ[R] L) p => χ (e p)) fun x z => eq_zero_of_mulVec_eq_zero (right_ne_zero_of_mul n') <| funext fun p => by
    have : IsNilpotent (∑ q, x q • (1 : L) ⊗ₜ[R] e q) := nilpotent_iff_mem_prime.2 fun J _ => by
      let j := (AlgEquiv.ofBijective (Algebra.ofId L (_ ⧸ J)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
      refine Ideal.Quotient.eq_zero_iff_mem.1 (j.map_eq_zero_iff.1 (?_ : (j.toAlgHom.comp (Ideal.Quotient.mkₐ L J)) _ = 0))
      generalize j.toAlgHom.comp (Ideal.Quotient.mkₐ L J) = χ
      simpa [dotProduct, mul_comm] using z ((χ.restrictScalars R).comp Algebra.TensorProduct.includeRight)
    obtain ⟨φ, eφ⟩ : ∃ φ : L ⊗[R] B →ₐ[L] Matrix d d L, ∀ f, φ (1 ⊗ₜ f) = ρ f :=
      ⟨Algebra.TensorProduct.lift (Algebra.ofId L _) ρ fun _ _ => Algebra.commute_algebraMap_left .., fun f => (Algebra.TensorProduct.lift_tmul ..).trans (by simp)⟩
    have := (isNilpotent_trace_of_isNilpotent (((Commute.all ((1 : L) ⊗ₜ[R] e p) _).isNilpotent_mul_left this).map φ)).eq_zero
    simpa [mulVec, dotProduct, Finset.mul_sum, mul_comm (x _), eφ] using this
  refine ⟨χ, congrArg _ ?_⟩
  set E := of fun p a => χ a (e p)
  have u : IsUnit E.det := (det_transpose E ▸ u).isUnit
  have t (f) : ρ f * E = E * diagonal (χ · f) := smul_right_injective _ n <| by
    ext p a; dsimp only; rw [← smul_mul_assoc, ← eρ, Matrix.smul_apply, mul_diagonal]
    simpa [mul_apply, mat_apply, E, Algebra.smul_def, mul_comm (χ a f)] using congr(χ a $(c.sum (f * e p)))
  have t (f) : (ρ f).trace = ∑ a, χ a f := by rw [← mul_nonsing_inv_cancel_right E (ρ f) u, t, trace_mul_comm, nonsing_inv_mul_cancel_left E _ u, trace_diagonal]
  rw [sq]; nth_rw 2 [← det_transpose E]; rw [← det_mul]; congr 1; ext; simp only [of_apply, t]; simp [mul_apply, E]

end Coordinates

theorem exists_coordinates [IsDomain R] [Fintype α] [DecidableEq α] {e : α → B} (h : Submodule.span R (Set.range e) = ⊤) :
    ∃ d : Finset α, ∃ Δ ≠ (0 : R), Nonempty (Coordinates (fun p : d => e p) Δ) := by
  obtain ⟨d, li, mx⟩ := exists_maximal_linearIndepOn R e
  lift d to Finset α using d.toFinite
  have k (i) : ∃ a ≠ (0 : R), a • e i ∈ Submodule.span R (e '' d) := (em (i ∈ d)).elim (fun m => ⟨1, one_ne_zero, Submodule.subset_span ⟨i, m, by simp⟩⟩) (mx i)
  choose a n m using k
  have le : ⊤ ≤ (Submodule.span R (Set.range fun p : d => e p)).comap ((∏ i, a i) • .id) := h ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
    change (∏ i, a i) • e i ∈ Submodule.span R _
    rw [← prod_erase_mul _ _ (mem_univ i), mul_smul]; exact Submodule.smul_mem _ _ (Set.image_eq_range .. ▸ m i))
  let b := Module.Basis.span (v := fun p : d => e p) li
  have eb (p : d) : (b p).1 = e p := Module.Basis.coe_span_apply ..
  refine ⟨d, ∏ i, a i, prod_ne_zero_iff.2 fun i _ => n i, b.equivFun.toLinearMap ∘ₗ .codRestrict _ ((∏ i, a i) • .id) fun _ => le trivial, fun f => ?_, fun p => ?_⟩
  · have := congr(($(b.sum_equivFun ⟨(∏ i, a i) • f, le trivial⟩)).1)
    simp only [Submodule.coe_sum, Submodule.coe_smul, eb] at this; exact this
  · exact b.equivFun.eq_symm_apply.1 (Subtype.ext (by simp [eb, Pi.single_apply]))

end SteinbergForms.Length
