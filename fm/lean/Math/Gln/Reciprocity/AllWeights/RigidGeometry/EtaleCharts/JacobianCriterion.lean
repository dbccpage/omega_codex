import Mathlib

open MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {d : ℕ} {x : Fin d → S}

namespace Jacobian

open KaehlerDifferential TensorProduct

variable {T : Type} [CommRing T] [Algebra k T] {y : Fin d → T}

theorem exists_basis (h : (aeval (R := k) y).toRingHom.Etale) :
    ∃ b : Module.Basis (Fin d) T Ω[T⁄k], ∀ i, b i = D k T (y i) := by
  letI := (aeval (R := k) y).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin d) k) T :=
    .of_algebraMap_eq fun r => ((aeval (R := k) y).commutes r).symm
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) T := h
  refine ⟨((mvPolynomialBasis k (Fin d)).baseChange T).map
    (tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin d) k) T), fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, tensorKaehlerEquivOfFormallyEtale_apply,
    mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
  congr 1
  exact aeval_X y i

theorem smooth (h : (aeval (R := k) y).toRingHom.Etale) : Algebra.Smooth k T := by
  letI := (aeval (R := k) y).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin d) k) T :=
    .of_algebraMap_eq fun r => ((aeval (R := k) y).commutes r).symm
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) T := h
  haveI : Algebra.Smooth k (MvPolynomial (Fin d) k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k (MvPolynomial (Fin d) k) T

theorem etale_of_basis [Algebra.Smooth k T] (b : Module.Basis (Fin d) T Ω[T⁄k])
    (hb : ∀ i, b i = D k T (y i)) : (aeval (R := k) y).toRingHom.Etale := by
  letI := (aeval (R := k) y).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin d) k) T :=
    .of_algebraMap_eq fun r => ((aeval (R := k) y).commutes r).symm
  have he : mapBaseChange k (MvPolynomial (Fin d) k) T =
      (((mvPolynomialBasis k (Fin d)).baseChange T).equiv b (Equiv.refl _)).toLinearMap := by
    refine ((mvPolynomialBasis k (Fin d)).baseChange T).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb,
      Module.Basis.baseChange_apply, mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
    congr 1
    exact aeval_X y i
  have hbij : Function.Bijective (mapBaseChange k (MvPolynomial (Fin d) k) T) := by
    rw [he]; exact LinearEquiv.bijective _
  have h0 : Subsingleton Ω[T⁄MvPolynomial (Fin d) k] := by
    refine subsingleton_of_forall_eq 0 fun w => ?_
    obtain ⟨w, rfl⟩ := map_surjective k (MvPolynomial (Fin d) k) T w
    exact (exact_mapBaseChange_map k (MvPolynomial (Fin d) k) T w).mpr (hbij.2 w)
  have h1 : Subsingleton (Algebra.H1Cotangent (MvPolynomial (Fin d) k) T) := by
    refine subsingleton_of_forall_eq 0 fun w => ?_
    have hδ : Algebra.H1Cotangent.δ k (MvPolynomial (Fin d) k) T w = 0 := by
      apply hbij.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial (Fin d) k) T _).mpr ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k (MvPolynomial (Fin d) k) T w).mp hδ
    rw [Subsingleton.elim w 0, map_zero]
  exact ⟨⟨h0, h1⟩, .of_restrict_scalars_finitePresentation k (MvPolynomial (Fin d) k) T⟩

theorem D_eq_sum (h : (aeval (R := k) y).toRingHom.Etale) (E : Fin d → Derivation k T T)
    (hE : ∀ l m, E l (y m) = if l = m then 1 else 0) (s : T) :
    D k T s = ∑ l, E l s • D k T (y l) := by
  obtain ⟨b, hb⟩ := exists_basis h
  have hc : ∀ l, (E l).liftKaehlerDifferential = b.coord l := fun l => b.ext fun m => by
    rw [Module.Basis.coord_apply, b.repr_self, hb, Derivation.liftKaehlerDifferential_comp_D, hE,
      Finsupp.single_apply]
    simp only [eq_comm]
  conv_lhs => rw [← b.sum_repr (D k T s)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hb, ← Module.Basis.coord_apply, ← hc, Derivation.liftKaehlerDifferential_comp_D]

end Jacobian

theorem exists_derivations (h : (aeval (R := k) x).toRingHom.Etale) :
    ∃ D : Fin d → Derivation k S S, ∀ l m, D l (x m) = if l = m then 1 else 0 := by
  obtain ⟨b, hb⟩ := Jacobian.exists_basis h
  refine ⟨fun l => (b.coord l).compDer (KaehlerDifferential.D k S), fun l m => ?_⟩
  change b.coord l (KaehlerDifferential.D k S (x m)) = _
  rw [← hb, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem etale_of_jacobian (h : (aeval (R := k) x).toRingHom.Etale) (D : Fin d → Derivation k S S)
    (hD : ∀ l m, D l (x m) = if l = m then 1 else 0) (z : Fin d → S) (v : S) (S' : Type) [CommRing S'] [Algebra S S']
    [IsLocalization.Away v S'] (unit : IsUnit (algebraMap S S' (Matrix.of fun l j => D l (z j)).det)) :
    ((algebraMap S S').comp (aeval (R := k) z).toRingHom).Etale := by
  letI : Algebra k S' := ((algebraMap S S').comp (algebraMap k S)).toAlgebra
  haveI : IsScalarTower k S S' := .of_algebraMap_eq fun _ => rfl
  have hc : ∀ w : Fin d → S, (algebraMap S S').comp (aeval (R := k) w).toRingHom =
      (aeval (R := k) fun i => algebraMap S S' (w i)).toRingHom := fun w =>
    congrArg AlgHom.toRingHom (comp_aeval w (IsScalarTower.toAlgHom k S S'))
  have h' : (aeval (R := k) fun i => algebraMap S S' (x i)).toRingHom.Etale := by
    rw [← hc]
    exact RingHom.Etale.stableUnderComposition _ _ h
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway v))
  haveI := Jacobian.smooth h'
  obtain ⟨b, hb⟩ := Jacobian.exists_basis h'
  let w : Fin d → Ω[S'⁄k] := fun j => KaehlerDifferential.D k S' (algebraMap S S' (z j))
  have hw : ∀ j, w j = ∑ l, algebraMap S S' (D l (z j)) • b l := fun j => by
    have := congrArg (KaehlerDifferential.map k k S S') (Jacobian.D_eq_sum h D hD (z j))
    rw [KaehlerDifferential.map_D, map_sum] at this
    refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul, KaehlerDifferential.map_D, hb, algebraMap_smul]
  have hdet : IsUnit (b.det w) := by
    rw [RingHom.map_det] at unit
    convert unit using 1
    rw [Module.Basis.det_apply]
    congr 1
    ext l j
    rw [Module.Basis.toMatrix_apply, hw, b.repr_sum_self]
    rfl
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr hdet
  rw [hc]
  exact Jacobian.etale_of_basis (Module.Basis.mk hli hsp.ge) fun i => Module.Basis.mk_apply _ _ i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
