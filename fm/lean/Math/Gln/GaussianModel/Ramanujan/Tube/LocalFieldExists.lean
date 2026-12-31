import Gln.GaussianModel.Ramanujan.Tube.WittVectors.LocalField

noncomputable section
namespace RamanujanBound.Local
open IsLocalRing Polynomial

theorem precomplete_of_finite {R : Type} [CommRing R] (I : Ideal R) [IsPrecomplete I R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsPrecomplete I M := AdicCompletion.of_surjective_iff.1 fun x => by
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M x
  induction t with
  | add _ _ h h' => obtain ⟨⟨a, h⟩, b, h'⟩ := And.intro h h'; exact ⟨a + b, by simp [h, h']⟩
  | tmul a x =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I _ a
    exact ⟨a • x, by rw [AdicCompletion.ofTensorProduct_tmul, map_smul]; exact (algebraMap_smul (AdicCompletion I R) a _).symm⟩

theorem nonempty_algebra (F : Local) (k : Type) [Field k] [IsAlgClosed k] [CharP k F.p] : Nonempty (Algebra F.𝔽 k) :=
  let _ := ZMod.algebra F.𝔽 F.p
  let _ := ZMod.algebra k F.p
  ⟨(IsAlgClosed.lift : F.𝔽 →ₐ[ZMod F.p] k).toRingHom.toAlgebra⟩

theorem exists_two_le (p : ℕ) [Fact p.Prime] : ∃ F : Local, F.p = p ∧ 2 ≤ F.f := by
  let κ := GaloisField p 2
  let O := WittVector p κ
  let g : ℤ_[p] →+* O := (WittVector.map (algebraMap (ZMod p) κ)).comp (WittVector.equiv p).symm.toRingHom
  let _ := g.toAlgebra
  have : CharZero O := (RingHom.charZero_iff (ϕ := g) ((WittVector.map_injective _ (RingHom.injective _)).comp (RingEquiv.injective _))).1 inferInstance
  have m : maximalIdeal O = .span {(p : O)} := (WittVector.irreducible p).maximalIdeal_eq
  have e : ResidueField O ≃+* κ := (Ideal.quotEquivOfEq m).trans WittVector.quotientPEquiv
  have : Finite (ResidueField O) := .of_equiv _ e.symm.toEquiv
  have map : (maximalIdeal ℤ_[p]).map (algebraMap _ O) = .span {(p : O)} := by simp [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]
  have : IsHausdorff (maximalIdeal ℤ_[p]) O := IsHausdorff.map_algebraMap_iff (S := O) |>.1 (by rw [map]; infer_instance)
  have : Module.Finite ℤ_[p] O := by
    classical
    have := precomplete_of_finite (maximalIdeal ℤ_[p]) (κ →₀ ℤ_[p])
    refine .of_surjective (Finsupp.linearCombination ℤ_[p] (WittVector.teichmuller p : κ → O))
      (surjective_of_mkQ_comp_surjective (I := maximalIdeal ℤ_[p]) ?_)
    rintro ⟨x⟩
    refine ⟨.single (x.coeff 0) 1, (Submodule.Quotient.eq _).2 ?_⟩
    rw [Ideal.smul_top_eq_map, map, ← WittVector.ker_constantCoeff, Submodule.restrictScalars_mem, RingHom.sub_mem_ker_iff]; simp; rfl
  refine ⟨{ p, O, K := FractionRing O }, rfl, ?_⟩
  change 2 ≤ Nat.log p (Nat.card (ResidueField O))
  rw [Nat.card_congr e.toEquiv, GaloisField.card p 2 two_ne_zero, Nat.log_pow (Fact.out : p.Prime).one_lt]

end RamanujanBound.Local
