import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.ModularCurves.GeneralField.DescentMain
import Gln.ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.GeneralField.Descent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.FieldEmbeddingLifts

open ZilberPinkModularCurves (ModRel IsCMValue Qb)

noncomputable section

theorem lift_indep {F E M ι : Type} [Field F] [Field E] [Field M] [IsAlgClosed M]
    [Algebra F E] (f : F →+* M) {b : ι → E} (hb : AlgebraicIndependent F b)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E) (t : ι → M)
    (ht : Function.Injective (MvPolynomial.eval₂Hom f t)) :
    ∃ φ : E →+* M, (∀ c : F, φ (algebraMap F E c) = f c) ∧ ∀ i, φ (b i) = t i := by
  let _ : Algebra F M := f.toAlgebra
  let ψ : Algebra.adjoin F (Set.range b) →ₐ[F] M :=
    (MvPolynomial.aeval t).comp hb.aevalEquiv.symm.toAlgHom
  have hψ : Function.Injective ψ := by
    intro u v huv
    exact hb.aevalEquiv.symm.injective (ht huv)
  let _ : Algebra (Algebra.adjoin F (Set.range b)) M := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower F (Algebra.adjoin F (Set.range b)) M :=
    IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  have _ : FaithfulSMul (Algebra.adjoin F (Set.range b)) M :=
    (faithfulSMul_iff_algebraMap_injective _ M).2 hψ
  have _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E := halg
  let φ' : E →ₐ[Algebra.adjoin F (Set.range b)] M := IsAlgClosed.lift
  refine ⟨φ'.toRingHom, fun c => ?_, fun i => ?_⟩
  · have h1 : algebraMap F E c =
        algebraMap (Algebra.adjoin F (Set.range b)) E (algebraMap F _ c) := rfl
    show φ' (algebraMap F E c) = f c
    rw [h1, φ'.commutes]
    exact ψ.commutes c
  · have hmem : b i ∈ Algebra.adjoin F (Set.range b) := Algebra.subset_adjoin ⟨i, rfl⟩
    have h1 : b i = algebraMap (Algebra.adjoin F (Set.range b)) E ⟨b i, hmem⟩ := rfl
    show φ' (b i) = t i
    rw [h1, φ'.commutes]
    show ψ ⟨b i, hmem⟩ = t i
    have h2 : hb.aevalEquiv.symm ⟨b i, hmem⟩ = MvPolynomial.X i := by
      rw [AlgEquiv.symm_apply_eq, Subtype.ext_iff]
      exact ((hb.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)).symm
    show MvPolynomial.aeval t (hb.aevalEquiv.symm ⟨b i, hmem⟩) = t i
    rw [h2, MvPolynomial.aeval_X]

theorem card_basis {F : Type} [Field F] [Algebra F ℂ] [Countable F] {s : Set ℂ}
    (hs : IsTranscendenceBasis F ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem exists_ext {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (algebraMap F ℂ y) = f y := by
  have _ : FaithfulSMul F ℂ :=
    (faithfulSMul_iff_algebraMap_injective F ℂ).2 (algebraMap F ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  have _ : FaithfulSMul f.fieldRange ℂ :=
    (faithfulSMul_iff_algebraMap_injective f.fieldRange ℂ).2 (algebraMap f.fieldRange ℂ).injective
  obtain ⟨s2, hs2⟩ := exists_isTranscendenceBasis f.fieldRange ℂ
  have hc : Cardinal.mk s = Cardinal.mk s2 := (card_basis hs).trans (card_basis hs2).symm
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have ht2 : AlgebraicIndependent f.fieldRange (fun i : s => ((e i : s2) : ℂ)) :=
    hs2.1.comp e e.injective
  have hcomp : (algebraMap f.fieldRange ℂ).comp (f.rangeRestrictFieldEquiv : F →+* f.fieldRange) = f :=
    RingHom.ext fun _ => rfl
  have ht : Function.Injective
      (MvPolynomial.eval₂Hom f (fun i : s => ((e i : s2) : ℂ))) := by
    intro p q hpq
    have hmap : Function.Injective
        (MvPolynomial.map (σ := s) (f.rangeRestrictFieldEquiv : F →+* f.fieldRange)) :=
      MvPolynomial.map_injective _ f.rangeRestrictFieldEquiv.injective
    apply hmap
    apply (algebraicIndependent_iff_injective_aeval.1 ht2)
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact hpq
  obtain ⟨σ, hσ, -⟩ := lift_indep f hs.1 hs.isAlgebraic _ ht
  exact ⟨σ, hσ⟩

theorem exists_inv {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (f y) = algebraMap F ℂ y := by
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  obtain ⟨σ, hσ⟩ := exists_ext (F := f.fieldRange)
    ((algebraMap F ℂ).comp (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* F))
  refine ⟨σ, fun y => ?_⟩
  have h1 : f y = algebraMap f.fieldRange ℂ (f.rangeRestrictFieldEquiv y) := rfl
  rw [h1, hσ]
  simp

theorem T3a_holds : ZilberPinkModular.Z.T3a := by
  intro K hK r
  have _ : FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).2 (algebraMap K ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hc := card_basis hs
  have _ : Infinite s := by
    rw [Cardinal.infinite_iff, hc, Cardinal.mk_complex]
    exact Cardinal.aleph0_le_continuum
  let e : Fin r ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  exact ⟨fun i => (e i : ℂ), hs.1.comp e e.injective⟩

theorem T3b_holds : ZilberPinkModular.Z.T3b := by
  intro K L _ _ r b hb halg t ht
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨φ, hφ, hb'⟩ := lift_indep (algebraMap K ℂ) hb halg' t
    (fun p q h => algebraicIndependent_iff_injective_aeval.1 ht h)
  exact ⟨⟨φ, hφ⟩, hb'⟩

theorem T3c_holds : ZilberPinkModular.Z.T3c := by
  intro K L hL ι
  obtain ⟨σ, hσ⟩ := exists_ext (F := L) ι.toRingHom
  obtain ⟨σ', hσ'⟩ := exists_inv (F := L) ι.toRingHom
  exact ⟨σ, σ', fun y => hσ y, fun y => hσ' y⟩

theorem modRel_reflect (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ) (h : ModRel N (σ x) (σ y)) :
    ModRel N x y := by
  have _ : Countable (Subfield.closure ({x, y} : Set ℂ)) := by
    have h1 := Subfield.cardinalMk_closure_le_max ({x, y} : Set ℂ)
    have h2 : Cardinal.mk ({x, y} : Set ℂ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  obtain ⟨τ, hτ⟩ := exists_inv (F := Subfield.closure ({x, y} : Set ℂ))
    (σ.comp (Subfield.closure ({x, y} : Set ℂ)).subtype)
  have hx : x ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have hy : y ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have h3 := ZilberPinkModularCurves.G.modularRelTransport_holds τ N (σ x) (σ y) h
  have hx' : τ (σ x) = x := hτ ⟨x, hx⟩
  have hy' : τ (σ y) = y := hτ ⟨y, hy⟩
  rwa [hx', hy'] at h3

theorem T3d_holds : ZilberPinkModular.Z.T3d := by
  intro σ
  have hM : ∀ (N : ℕ) (x y : ℂ), ModRel N (σ x) (σ y) ↔ ModRel N x y :=
    fun N x y => ⟨modRel_reflect σ N x y, ZilberPinkModularCurves.G.modularRelTransport_holds σ N x y⟩
  refine ⟨hM, fun x => ?_⟩
  rw [ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds (σ x), ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds x]
  simp only [hM]

theorem rk_le_map (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    ZilberPinkModular.rk K0 s ≤ ZilberPinkModular.rk K0 (σ '' s) := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  unfold ZilberPinkModular.rk
  obtain ⟨I, hIs, hI, hIc⟩ :=
    Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K0 ℂ).eRk s))
  refine Matroid.le_eRk_iff.2 ⟨σ '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
  rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
  have h1 : AlgebraicIndependent K0 (fun x : I => σ (x : ℂ)) := hI.map' hinj
  exact (algebraicIndependent_image hinj.injOn).1 h1

theorem pointSpecialDimLe_map {n : ℕ} (σ : ℂ →+* ℂ) (v : Fin n → ℂ) (r : ℕ) (h : PointSpecialDimLe v r) :
    PointSpecialDimLe (fun i => σ (v i)) r := by
  unfold PointSpecialDimLe ZilberPinkModular.LiesInSpecialDimLe at h ⊢
  obtain ⟨T, hT, hi⟩ := h
  refine ⟨T, hT, fun i => ?_⟩
  rcases hi i with ⟨c, hc, hcv⟩ | ⟨a, ha, N, hN⟩
  · left
    refine ⟨σ c, ((T3d_holds σ).2 c).2 hc, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact congrArg σ (hcv v (Set.mem_singleton v))
  · right
    refine ⟨a, ha, N, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact ((T3d_holds σ).1 N _ _).2 (hN v (Set.mem_singleton v))

theorem T3e_holds : ZilberPinkModular.Z.T3e := by
  intro n K0 x r w σ
  have hinj : ∀ m, Function.Injective (σ m) := fun m => (σ m).toRingHom.injective
  refine ⟨fun h => ?_, ?_⟩
  · unfold CoreHyp at h ⊢
    refine ⟨?_, ?_⟩
    · filter_upwards [h.1] with m hm
      refine ⟨pointSpecialDimLe_map (σ m).toRingHom (x m) r hm.1, hm.2.trans ?_⟩
      have hr : Set.range (fun i => σ m (x m i)) = σ m '' Set.range (x m) := Set.range_comp _ _
      rw [hr]
      exact rk_le_map K0 (σ m) _
    · intro N i k hik
      filter_upwards [h.2 N i k hik] with m hm
      intro h'
      exact hm (((T3d_holds (σ m).toRingHom).1 N _ _).1 h')
  · ext F
    simp only [idealStar, Set.mem_setOf_eq]
    apply Filter.eventually_congr
    refine Filter.Eventually.of_forall fun m => ?_
    rw [show MvPolynomial.aeval (fun i => σ m (x m i)) F = σ m (MvPolynomial.aeval (x m) F) from
      (MvPolynomial.comp_aeval_apply (x m) (σ m) F).symm]
    exact map_eq_zero_iff (σ m) (hinj m)

theorem T6_holds : ZilberPinkModular.Z.T6 := by
  intro N x y hxy
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (ZilberPinkModularCurves.not_modRel_zero _ _)
  obtain ⟨q, Ψ, hΨ⟩ := ZilberPinkModularCurves.C.C3_holds N hN
  have hfin := ZilberPinkModularCurves.C.TorsionBoundAndJInvariantImage.fibre_finite ZilberPinkModularCurves.J.J3c_holds ZilberPinkModularCurves.J.modularPolynomialExists_holds N hN x
  have hex : ∃ j, (ZilberPinkModularCurves.C.mapBivariatePolynomial Qb (Ψ j)).map (Polynomial.evalRingHom x) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply Set.infinite_univ (α := ℂ)
    apply hfin.subset
    intro z _
    show ModRel N x z
    rw [hΨ]
    intro j
    rw [← Polynomial.map_evalRingHom_eval, hcon j, Polynomial.eval_zero]
  obtain ⟨j, hj⟩ := hex
  have hxK : x ∈ IntermediateField.adjoin Qb ({x} : Set ℂ) :=
    IntermediateField.subset_adjoin Qb {x} (Set.mem_singleton x)
  let φ : Polynomial Qb →+* IntermediateField.adjoin Qb ({x} : Set ℂ) :=
    Polynomial.eval₂RingHom (algebraMap Qb _) ⟨x, hxK⟩
  have hcomp : (algebraMap (IntermediateField.adjoin Qb ({x} : Set ℂ)) ℂ).comp φ =
      (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap Qb ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ]
    · simp [φ]
  have hPmap : ((Ψ j).map φ).map (algebraMap (IntermediateField.adjoin Qb ({x} : Set ℂ)) ℂ) =
      (ZilberPinkModularCurves.C.mapBivariatePolynomial Qb (Ψ j)).map (Polynomial.evalRingHom x) := by
    rw [Polynomial.map_map, ZilberPinkModularCurves.C.mapBivariatePolynomial, Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp]
  refine ⟨(Ψ j).map φ, fun hP => hj ?_, ?_⟩
  · rw [← hPmap, hP, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPmap, Polynomial.map_evalRingHom_eval]
    exact (hΨ x y).1 hxy j

end

end ZilberPinkModular.Z.FieldEmbeddingLifts
