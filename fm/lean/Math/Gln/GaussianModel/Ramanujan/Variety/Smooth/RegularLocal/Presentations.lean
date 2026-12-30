import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.ProjectiveDimension

namespace RamanujanBound.RegularLocal
open IsLocalRing Function Algebra

theorem exists_presentation (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [EssFiniteType k R] :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra k P) (f : P →ₐ[k] R), Surjective f ∧ IsRegularLocalRing P ∧ FormallySmooth k P ∧ EssFiniteType k P := by
  obtain ⟨σ, h⟩ := (essFiniteType_iff k R).1 ‹_›
  let g : MvPolynomial σ k →ₐ[k] R := MvPolynomial.aeval Subtype.val
  let q := (maximalIdeal R).comap g
  refine ⟨Localization.AtPrime q, inferInstance, inferInstance,
    IsLocalization.liftAlgHom (M := q.primeCompl) (f := g) fun y => not_not.1 y.2, fun r => ?_, inferInstance, inferInstance, inferInstance⟩
  rw [adjoin_eq_range] at h
  obtain ⟨_, ⟨t, rfl⟩, u, s, e⟩ := h r
  exact ⟨IsLocalization.mk' _ s (⟨t, not_not.2 u⟩ : q.primeCompl), (IsLocalization.lift_mk'_spec ..).2 (e.trans (mul_comm ..))⟩

variable {k P R : Type} [CommRing k] [CommRing P] [Algebra k P] [CommRing R] [Algebra k R] [IsLocalRing P] [IsLocalRing R]

theorem formallySmooth_iff [IsNoetherianRing P] [FormallySmooth k P] [EssFiniteType k P] (f : P →ₐ[k] R) (s : Surjective f) :
    FormallySmooth k R ↔ ∀ a, f a = 0 → KaehlerDifferential.D k P a ∈ maximalIdeal P • (⊤ : Submodule P Ω[P⁄k]) →
      a ∈ maximalIdeal P * RingHom.ker f := by
  algebraize [f.toRingHom]
  have : Module.Free P Ω[P⁄k] := Module.free_of_flat_of_isLocalRing
  have t : Surjective (algebraMap P (ResidueField R)) := residue_surjective.comp s
  have e := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ t)
  rw [FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P s (IsNoetherian.noetherian _), injective_iff_map_eq_zero,
    (TensorProduct.mk_surjective P _ _ t).forall, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  simp only [TensorProduct.mk_apply, KaehlerDifferential.cotangentComplexBaseChange_tmul, one_smul, KaehlerDifferential.kerToTensor_apply,
    one_tmul_eq_zero t, e, Submodule.mem_smul_top_iff]
  rfl

end RamanujanBound.RegularLocal
