import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.GenericClassicalPolynomial
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.LocalFieldIsomorphisms

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace CoefficientBaseChangeAssembly
open LimitCohomologyAdditive FiniteUpToPowersNakayama MatrixPresentationFibre SeriesActionBaseChange FinitenessCoefficientExtension StandardModuleMatrixAction OperatorRenamingFiniteness CoefficientExtensionTower
theorem dualClassicalMatrix_eq_map {F F' : Type} [Field F] [Field F'] {O : Subring F} {O' : Subring F'} [IsLocalRing O] [IsLocalRing O'] {L : LocalDataAtP O} {L' : LocalDataAtP O'}
    {s : ℕ} {ϖ ϖ'} (hL : LocalHypotheses₂ L s ϖ) (hL' : LocalHypotheses₂ L' s ϖ') {lam} (hlam : ∀ e, Antitone (lam e)) {lam'} (hlam' : ∀ e, Antitone (lam' e)) {r : ℕ}
    (b : Module.Basis (Fin r) O (LoCm.classicalSpace lam s Finset.univ)) (b' : Module.Basis (Fin r) O' (LoCm.classicalSpace lam' s Finset.univ)) (ι : O →+* O')
    {A A' : Type} [CommRing A] [CommRing A'] [Algebra O A] [Algebra O' A'] (f : A →+* A') (hf : ∀ x, f (algebraMap O A x) = algebraMap O' A' (ι x))
    (γ : L.IwahoriTorusMonoid) (γ' : L'.IwahoriTorusMonoid) (H : LinearMap.toMatrix b' b' (hL'.act lam' hlam' Finset.univ γ') =
      (LinearMap.toMatrix b b (hL.act lam hlam Finset.univ γ)).map ι) : dualClassicalMatrix hL' lam' hlam' b' A' γ' = (dualClassicalMatrix hL lam hlam b A γ).map f :=
  Matrix.ext fun i j => (congrArg (algebraMap O' A') (congrFun (congrFun H j) i)).trans (hf _).symm
section
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}
theorem isFractionRing_of_ringEquiv [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (ok : CoefficientRingConditions l (OE E) E ϖ) {O₁ : Subring E} (oe : OE E ≃+* O₁)
    (h : ∀ x, ((oe x : O₁) : E) = algebraMap (OE E) E x) : IsFractionRing O₁ E := by
  have := ok.frac
  have : FaithfulSMul O₁ E := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field O₁ E fun z => ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := OE E) z
  exact ⟨oe x, oe y, by rw [← h, ← h]; rfl⟩
theorem coe_ringEquiv_integers {O₁ : Subring E} (oe : OE E ≃+* O₁) (h : ∀ x, ((oe x : O₁) : E) = algebraMap (OE E) E x) (x : OE E) :
    (((oe x : O₁) : E) : Ql l) = x := by rw [h]; rfl
theorem loc (hCl : ClassicalSpaceCommutesBaseChange) [IsDiscreteValuationRing (OE E)] (hE : E ≤ E') {O₁ : Subring E} {O₂ : Subring E'} [IsLocalRing O₁] [IsLocalRing O₂]
    {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂} {s : ℕ} {ϖ₁ ϖ₂} (hL : LocalHypotheses₂ LB s ϖ₁) (hL' : LocalHypotheses₂ LB' s ϖ₂) {ϖ : OE E} (ok : CoefficientRingConditions l (OE E) E ϖ)
    (oe : OE E ≃+* O₁) (h : ∀ x, ((oe x : O₁) : E) = algebraMap (OE E) E x) (oe' : OE E' ≃+* O₂)
    (h' : ∀ x, ((oe' x : O₂) : E') = algebraMap (OE E') E' x) (hm : LB'.m = LB.m) (eE : LB.Emb ≃ LB'.Emb) (o : LB.Op ≃+* LB'.Op)
    (θ : LB.IwahoriTorusMonoid →* LB'.IwahoriTorusMonoid) {lam} (hlam : ∀ e, Antitone (lam e)) {lam'} (hlam' : ∀ e, Antitone (lam' e)) (h1 : o LB.ϖp = LB'.ϖp)
    (h2 : ∀ e x, (((LB'.τ (eE e) (o x) : O₂) : E') : Ql l) = (((LB.τ e x : O₁) : E) : Ql l))
    (h3 : ∀ γ i j, (θ γ : LB'.IntegralMatrix₂) i j = o ((γ : LB.IntegralMatrix₂) (Fin.cast hm i) (Fin.cast hm j)))
    (h4 : ∀ e (i : Fin LB'.m), lam' (eE e) i = lam e (Fin.cast hm i)) {A A' : Type} [CommRing A] [CommRing A'] [Algebra O₁ A] [Algebra O₂ A']
    (f : A →+* A') (hf : ∀ x, f (algebraMap O₁ A (oe x)) = algebraMap O₂ A' (oe' (ScalarExtensionStatements.coeffIntegersInclusion hE x))) :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) O₁ (LoCm.classicalSpace lam s Finset.univ)) (b' : Module.Basis (Fin r) O₂ (LoCm.classicalSpace lam' s Finset.univ)),
      ∀ γ, dualClassicalMatrix hL' lam' hlam' b' A' (θ γ) = (dualClassicalMatrix hL lam hlam b A γ).map f := by
  let ι₀ : O₁ →+* O₂ := (oe' : OE E' →+* O₂).comp ((ScalarExtensionStatements.coeffIntegersInclusion hE).comp (oe.symm : O₁ →+* OE E))
  have hv : ∀ x, (((ι₀ x : O₂) : E') : Ql l) = ((x : E) : Ql l) := fun x => by
    obtain ⟨x, rfl⟩ := oe.surjective x
    rw [coe_ringEquiv_integers oe h]
    refine (coe_ringEquiv_integers oe' h' _).trans ?_
    show ((oe.symm (oe x) : OE E) : Ql l) = x
    rw [oe.symm_apply_apply]
  obtain ⟨r, b, b', H⟩ := hCl E E' O₁ O₂ LB LB' s _ _ hL hL' (IntermediateField.inclusion hE).toRingHom ι₀ hm eE o θ lam hlam lam' hlam'
    (isFractionRing_of_ringEquiv ok oe h) (fun x => Subtype.ext (hv x)) h1 (fun e x => Subtype.ext (Subtype.ext ((h2 e x).trans (hv _).symm))) h3 h4
  refine ⟨r, b, b', fun γ => dualClassicalMatrix_eq_map hL hL' hlam hlam' b b' ι₀ f (fun x => ?_) _ _ (H γ)⟩
  obtain ⟨x, rfl⟩ := oe.surjective x
  exact (hf x).trans (congrArg (fun t => algebraMap O₂ A' (oe' (ScalarExtensionStatements.coeffIntegersInclusion hE t))) (oe.symm_apply_apply x).symm)
end
theorem back (hK : LimitIsTowerLimit) (hT : TransportAlongGroupIso) {A A' Γ 𝒢 𝒢' Δ Δ' Tp Tp' Y K : Type} [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] [Group 𝒢'] [Monoid Δ]
    [Monoid Δ'] [One Tp] [One Tp'] [MulAction Γ Y] [Field K] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
    {𝒳' : PrimeToPFunctor A' Γ U R'} {P : HeckeMonoidDatum Γ 𝒢 Tp} {P' : HeckeMonoidDatum Γ 𝒢' Tp'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {e' : P'.Δ ≃* Δ'} {𝔇 : PatchedFunctor A Δ Tp U}
    {𝔇' : PatchedFunctor A' Δ' Tp' U} (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) {φ' ε'} (hP : IsPatchedFunctor 𝒳' P' 𝒜 ℬ e' 𝔇' φ' ε') (g : 𝒢 ≃* 𝒢') (c : Tp ≃ Tp')
    (θ : P.Δ →* P'.Δ) (g4 : ∀ x, g x ∈ P'.K ↔ x ∈ P.K) (g5 : ∀ γ, P'.ι γ = g (P.ι γ)) (g6 : ∀ δ, (θ δ : 𝒢') = g δ)
    (g7 : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (ρ : ∀ n, R n →+* R' n) (p : ℕ) (hp : (p : K) ≠ 0) (ρT : 𝔇.Tr p →+* 𝔇'.Tr p)
    (hall : ∀ b, ρT (toTr 𝔇 φ p b) = toTr 𝔇' φ' p fun n => MvPolynomial.rename c (MvPolynomial.map (ρ n) (b n))) (z : 𝔇.Tr p →+* K)
    (κ : A' →+* K) (V : ProfiniteCoefficientModule A' Δ') (𝒦 : DeltaFunctor (𝔇'.Tr p) (ProfiniteCoefficientModule A' Δ')) (an : IsAnchoredToPlainComplexes 𝔇' p 𝒦)
    (h : ∃ ζ : (∀ n, MvPolynomial Tp (R' n)) →+* K, ζ.comp (piMvPolynomialMap Tp ρ) = z.comp (toTr 𝔇 φ p) ∧ ζ.comp (𝒳'.al Tp) = κ ∧
      ∃ j, ¬ ZeroAt (RingHom.ker ζ) (LimitCohomology 𝒳' 𝒜 ℬ (resP θ (resP e'.toMonoidHom V)) j)) :
    ∃ z' : 𝔇'.Tr p →+* K, z'.comp ρT = z ∧ (∀ a, z' (𝔇'.alg p a) = κ a) ∧ ¬ 𝒦.Van (RingHom.ker z') V := by
  obtain ⟨ζ₂, y1, y2, j, y3⟩ := h
  obtain ⟨E₁, hE₁⟩ := hT _ _ _ _ _ _ Y U _ 𝒳' P P' 𝒜 ℬ g c θ (resP e'.toMonoidHom V) j g4 g5 g6 g7
  obtain ⟨ζ', x1, x2⟩ := ptSurj_holds _ _ _ _ K (renameOperators c) E₁ ζ₂ (renameOperators_surj c) hE₁ y3
  obtain ⟨z', hz'⟩ := liftTr (𝔇 := 𝔇') (φ := φ') p hp ζ'
  refine ⟨z', extTr (φ := φ) p _ _ fun b => (congrArg z' (hall b)).trans ((RingHom.congr_fun hz' _).trans
    ((RingHom.congr_fun x1 (piMvPolynomialMap Tp ρ b)).trans (RingHom.congr_fun y1 b))), fun a => ?_, fun h => x2 ?_⟩
  · rw [← toTr_scalar hP, ← y2, ← x1, ← hz']
    exact congrArg (fun t => z' (toTr 𝔇' φ' p t)) (funext fun n => (MvPolynomial.rename_C _ _).symm)
  · rw [← hz']
    exact (van_iff hK hP p 𝒦 an V z').1 h j
theorem matRes {A A' Δ Δ' D D' : Type} [CommRing A] [CommRing A'] [Monoid Δ] [Monoid Δ'] [Monoid D] [Monoid D'] {r : ℕ} (J : Ideal A')
    (a : D →* Matrix (Fin r) (Fin r) A) (a' : D' →* Matrix (Fin r) (Fin r) A') (e : Δ ≃* D) (e' : Δ' ≃* D') (θ : D →* D') (f : A →+* A')
    (hm : ∀ γ, a' (θ γ) = (a γ).map f) {V : ProfiniteCoefficientModule A' D'} {ε} (h : IsAdicMatrixModule J a' (RingHom.id _) V ε) :
    IsAdicMatrixModule J (fun δ => ((a.comp e.toMonoidHom) δ).map f) (RingHom.id _)
      (resP (e'.symm.toMonoidHom.comp (θ.comp e.toMonoidHom)) (resP e'.toMonoidHom V)) ε := by
  have := isAdicMatrixModule_restrict (isAdicMatrixModule_restrict h e'.toMonoidHom) (e'.symm.toMonoidHom.comp (θ.comp e.toMonoidHom))
  refine ⟨this.smul, fun δ v k => (this.act δ v k).trans ?_, this.fil⟩
  rw [show e'.toMonoidHom ((e'.symm.toMonoidHom.comp (θ.comp e.toMonoidHom)) δ) = θ (e δ) from e'.apply_symm_apply _, hm]
  rfl
set_option profiler true in
set_option profiler.threshold 1500 in
set_option maxHeartbeats 1600000 in
theorem asm (hLaw : T.TwLaw) (hBc : LevelwiseBaseChange.BaseChangeLevelwiseMaps) (hO : T.TwOf) (hLes : T.TowerLongExactSequence) (hBr : T.BrF) (hG : T.GeneralLinearCohomologyBounds) (hK : LimitIsTowerLimit) (hT : TransportAlongGroupIso)
    (hGr : ComparedGroupsIsomorphic) (hCl : ClassicalSpaceCommutesBaseChange) (hR : PowerSeriesFreeExtension) : ReciprocityAssembly.A.ConcretePointBaseChange := by
  intro _ l _ E E' L _ _ q U _ _ Λ 𝒬 J ix S hA hB _ _ O₁ _ O₂ _ LB LB' 𝔇 𝔇' W W' f c hc s ϖ ϖ' _ _ hL hL' lam hlam lam' hlam' I V 𝒦 𝒦' z
    fd hE hI hη ok ok' hr hJ hgl hIw hpk a1 a2 hzC hiso hfin hll hstd an an' hz hu hnz
  obtain ⟨g, o, θ, g1, g2, g3, g4, g5, g6, g7⟩ := hGr l E E' L q U Λ 𝒬 J hA O₁ O₂ LB LB' 𝔇 𝔇' W W' f c hc
  have hfC : ∀ o, f (MvPowerSeries.C o) = MvPowerSeries.C (ScalarExtensionStatements.coeffIntegersInclusion hE o) := fun o => by
    obtain ⟨o', h1, h2⟩ := hz (MvPowerSeries.C o)
    rw [h2]
    exact congrArg _ (Subtype.ext (h1.symm.trans (hzC o)))
  obtain ⟨r, b, b', hm⟩ := loc hCl hE hL hL' ok W.D.oe W.D.coe_integerMap_eq_algebraMap W'.D.oe W'.D.coe_integerMap_eq_algebraMap c.hm c.eE o θ hlam hlam' g1 g2 g3 hll f
    fun x => by rw [a1, a2, hfC]
  obtain ⟨e⟩ := hiso
  let π : PS E hA →+* PS E hB := e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk I)
  obtain ⟨ε, hV⟩ := (std_iff hL lam hlam b I e.toRingEquiv π (fun _ => rfl) V).1 hstd
  have fin' := (hR l E' E' le_rfl 0 ϖ' ϖ' (RingHom.id _) fd ok' ok' fun _ => rfl).2.1
  obtain ⟨V', ε', hV'⟩ := matEx (maximalIdeal (PS E' 0)) (dualClassicalMatrix hL' lam' hlam' b' (PS E' 0)) (RingHom.id _) fin'
  have hp : ((l : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have t1 : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  have t2 : ∀ o, π (MvPowerSeries.C o) = MvPowerSeries.C o := fun o => e.commutes o
  have t3 : RingHom.ker π ≤ RingHom.ker f := fun x hx =>
    hI (Ideal.Quotient.eq_zero_iff_mem.1 (e.injective (hx.trans (map_zero e).symm)))
  have t4 : ∀ x, z.comp (toTr 𝔇 W.φ l) (W.Pk.𝒟.al LB.IwahoriDoubleCoset₃ x) = kap E' (f x) := fun x => by
    obtain ⟨o', h1, h2⟩ := hz x
    rw [RingHom.comp_apply, toTr_scalar W.pat, h1, h2, kap_C]
  have t5 := tower hLaw hBc hO hLes hBr hG hR W.Pk W'.Pk W.P W.j f π ϖ ϖ' fd hE t1 t2 t3 hfC hc.η hη ok ok' hr hJ hgl W.generalLinearAtP₂ hpk hc.bc
    ((dualClassicalMatrix hL lam hlam b (PS E hA)).comp W.e.toMonoidHom) (isAdicMatrixModule_restrict hV W.e.toMonoidHom) (matRes _ _ _ W.e W'.e θ f hm hV') _ t4
    ⟨fun j => fin_of hK W.pat l 𝒦 an V j (hfin j), not_forall.1 fun h => hnz ((van_iff hK W.pat l 𝒦 an V z).2 h)⟩
  obtain ⟨z', x1, x2, x3⟩ := back hK hT W.φ W'.pat g c.cD _ g4 g5 g6 g7 c.ρ l hp c.ρT hc.all z _ V' 𝒦' an' t5
  refine ⟨z', V', x1, fun t => ?_, fun o => (x2 _).trans (kap_C o), ?_, x3⟩
  · rw [← hc.ut]; exact RingHom.congr_fun x1 _
  · exact (std_iff hL' lam' hlam' b' ⊥ (RingEquiv.quotientBot _) (RingHom.id _) (fun _ => rfl) V').2 ⟨ε', by rwa [Ideal.map_id]⟩
end CoefficientBaseChangeAssembly
end NonPolarizableAndCovers
