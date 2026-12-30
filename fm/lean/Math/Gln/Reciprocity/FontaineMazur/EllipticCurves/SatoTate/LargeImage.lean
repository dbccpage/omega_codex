import Gln.Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.UnipotentPowers
import Gln.AbcConjecture.SerreUniformity.Statement.SerreUniformityQuestion

open Matrix PadicInt SerreUniformityQuestion.GaloisImages
open scoped Classical

namespace FontaineMazurTheory.Elliptic

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem exists_change {M : Type} [AddCommGroup M] {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M} (hb : Inputs.IsTateBasis b) {e : (Fin 2 → ZMod ℓ) →+ M}
    (onto : ∀ T, ℓ • T = 0 → T ∈ e.range) : ∃ P : GL (Fin 2) (ZMod ℓ), ∀ v, b 1 v = e (P.val *ᵥ (toZMod ∘ v)) := by
  have zero (v) : b 1 v = 0 ↔ toZMod ∘ v = 0 := by
    rw [hb.eq_zero, funext_iff]
    refine forall_congr' fun i => .trans ?_ toZMod_eq_zero.symm
    rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  choose lift hlift using ZMod.natCast_zmod_surjective (n := ℓ)
  choose P hP using fun i => onto (b 1 (Pi.single i 1)) (by simpa using hb.torsion 1 _)
  have eq (v) : b 1 v = e ((of P)ᵀ *ᵥ (toZMod ∘ v)) :=
    calc b 1 v = b 1 (∑ i, lift (v i).toZMod • Pi.single i 1) := by
          rw [← sub_eq_zero, ← map_sub, zero]
          ext i
          fin_cases i <;> simp [hlift]
      _ = e (∑ i, lift (v i).toZMod • P i) := by simp only [map_sum, map_nsmul, hP]
      _ = _ := congrArg e (by ext i; simp [hlift, mulVec, dotProduct, mul_comm])
  refine ⟨.mkOfDetNeZero (of P)ᵀ fun singular => ?_, eq⟩
  obtain ⟨v, ne, kernel⟩ := exists_mulVec_eq_zero_iff.2 singular
  obtain ⟨v, rfl⟩ := (ZMod.ringHom_surjective (toZMod (p := ℓ))).comp_left v
  exact ne ((zero v).1 (by rw [eq, kernel, _root_.map_zero]))

variable {K : Type} [Field K] {W : WeierstrassCurve K} {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

theorem IsTateRep.exists_map_eq (h : IsTateRep W ρ) (image : ContainsSpecialLinear W ℓ) (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) (det : g.det = 1) :
    ∃ σ, (ρ σ).map toZMod = g := by
  obtain ⟨b, hb, acts⟩ := h
  obtain ⟨e, injective, onto, all⟩ := image
  obtain ⟨P, hP⟩ := exists_change hb onto
  obtain ⟨σ, hσ⟩ := all ⟨P.val * g * (P⁻¹).val, (det_units_conj P g).trans det⟩
  refine ⟨σ, P.mul_right_inj.1 (ext_iff_mulVec.2 fun v => injective ?_)⟩
  obtain ⟨v, rfl⟩ := (ZMod.ringHom_surjective (toZMod (p := ℓ))).comp_left v
  have eq := (acts σ 1 v).symm
  rw [hP, hP, show toZMod ∘ (ρ σ *ᵥ v) = (ρ σ).map toZMod *ᵥ (toZMod ∘ v) from funext (RingHom.map_mulVec _ _ _)] at eq
  simpa only [mulVec_mulVec, Units.inv_mul_cancel_right] using eq.trans (hσ _)

theorem IsTateRep.eq_zero_of_pow (h : IsTateRep W ρ) (image : ContainsSpecialLinear W ℓ) (large : 3 < ℓ) {n : ℕ} (ne : n ≠ 0)
    {v : Fin 2 → PadicAlgCl ℓ} (eigen : ∀ σ, ∃ c : PadicAlgCl ℓ, (cohomology ρ (σ ^ n)).val *ᵥ v = c • v) : v = 0 := by
  obtain ⟨σ, hσ⟩ := h.exists_map_eq image !![1, 1; 0, 1] (by simp)
  obtain ⟨τ, hτ⟩ := h.exists_map_eq image !![1, 0; 1, 1] (by simp)
  let f := algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
  have injective : Function.Injective f := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp Subtype.val_injective
  replace eigen (σ) : ∃ c : PadicAlgCl ℓ, v ᵥ* f.mapMatrix (ρ σ ^ n) = c • v :=
    (eigen σ⁻¹).imp fun _ eq => by rwa [cohomology_apply, mulVec_transpose, inv_pow, inv_inv, _root_.map_pow] at eq
  choose c hc using eigen
  have regular := (map_ne_zero_iff f injective).2 (det_commutator_ne_zero large hσ hτ ne)
  rw [f.map_det] at regular
  refine eq_zero_of_vecMul_eq_zero regular ?_
  simp only [_root_.map_sub, _root_.map_mul, vecMul_sub, ← vecMul_vecMul, hc, smul_vecMul]
  module

theorem IsTateRep.eq_zero_of_finiteIndex (h : IsTateRep W ρ) (image : ContainsSpecialLinear W ℓ) (large : 3 < ℓ)
    (H : Subgroup Gal(AlgebraicClosure K/K)) [H.FiniteIndex] {v : Fin 2 → PadicAlgCl ℓ}
    (eigen : ∀ σ ∈ H, ∃ c : PadicAlgCl ℓ, (cohomology ρ σ).val *ᵥ v = c • v) : v = 0 :=
  h.eq_zero_of_pow image large Subgroup.FiniteIndex.index_ne_zero fun σ => eigen _ (H.normalCore_le (H.normalCore.pow_index_mem σ))

end FontaineMazurTheory.Elliptic
