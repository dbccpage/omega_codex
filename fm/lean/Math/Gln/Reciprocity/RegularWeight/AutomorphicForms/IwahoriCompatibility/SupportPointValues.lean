import Gln.Reciprocity.RegularWeight.Algebra.Patching.UltrafilterPoints
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.AnnihilatorVanishing
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.ProductGroupAlgebras
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open scoped Classical

set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers
namespace SupportPointFiniteValues
variable {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} {h : ℕ}

theorem fin_vals (fd : FiniteDimensional ℚ_[l] E) [IsLocalRing (_root_.PolarisedDeformation.PS E h)] {R : Type} [CommRing R] (σ : _root_.PolarisedDeformation.PS E h →+* R)
    (ψ : R →+* _root_.AutomorphyLiftingStatement.Ql l) (hx : ∀ o, ψ (σ (_root_.MvPowerSeries.C o)) = o) (s : Finset R)
    (hs : ∀ g, ∃ c : R → _root_.PolarisedDeformation.PS E h, ψ (g - ∑ y ∈ s, σ (c y) * y) = 0) :
    ∃ E' : _root_.LocalLiftingRing.Cf l, E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ ∀ g, ψ g ∈ _root_.LocalLiftingRing.OE E' := by
  let A' : _root_.LocalLiftingRing.Cf l := IntermediateField.adjoin ℚ_[l]
    (Set.range (fun i : Fin h => ψ (σ (_root_.MvPowerSeries.X i))) ∪ Set.range fun y : s => ψ y)
  haveI : Finite (Set.range (fun i : Fin h => ψ (σ (_root_.MvPowerSeries.X i))) ∪ Set.range fun y : s => ψ y : Set (_root_.AutomorphyLiftingStatement.Ql l)) :=
    ((_root_.Set.finite_range _).union (_root_.Set.finite_range _)).to_subtype
  haveI : FiniteDimensional ℚ_[l] A' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hA : ∀ a, ψ (σ a) ∈ E ⊔ A' := _root_.NormFunctor.PointNormBounds.ps_mem fd (ψ.comp σ) hx (E ⊔ A') le_sup_left inferInstance fun i =>
    le_sup_right (a := E) (b := A') (IntermediateField.subset_adjoin _ _ (_root_.Or.inl ⟨i, _root_.rfl⟩))
  refine ⟨E ⊔ A', le_sup_left, inferInstance, fun g => _root_.LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hs g
    rw [map_sub, sub_eq_zero, _root_.map_sum] at hc
    rw [hc]
    refine _root_.sum_mem fun y hy => ?_
    rw [map_mul]
    exact _root_.MulMemClass.mul_mem (hA _) (le_sup_right (a := E) (b := A') (IntermediateField.subset_adjoin _ _ (_root_.Or.inr ⟨⟨y, hy⟩, _root_.rfl⟩)))
  · let φ : _root_.PolarisedDeformation.PS E h →+* R ⧸ _root_.RingHom.ker ψ := (_root_.Ideal.Quotient.mk _).comp σ
    have hfin : φ.Finite := by
      letI : Algebra (_root_.PolarisedDeformation.PS E h) (R ⧸ _root_.RingHom.ker ψ) := φ.toAlgebra
      refine ⟨⟨s.image (_root_.Ideal.Quotient.mk _), ?_⟩⟩
      rw [eq_top_iff]
      rintro b -
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨c, hc⟩ := hs g
      have e : _root_.Ideal.Quotient.mk (_root_.RingHom.ker ψ) g = _root_.Ideal.Quotient.mk _ (∑ y ∈ s, σ (c y) * y) :=
        _root_.Ideal.Quotient.eq.2 hc
      rw [e, _root_.map_sum]
      refine _root_.sum_mem fun y hy => ?_
      rw [map_mul]
      exact _root_.Submodule.smul_mem _ (c y) (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
    exact _root_.NormFunctor.PointNormBounds.int_le φ (hfin.to_isIntegral (_root_.Ideal.Quotient.mk _ g)) (_root_.RingHom.kerLift ψ) fun a =>
      (_root_.NormFunctor.PointNormBounds.ps_bd fd (ψ.comp σ) hx).1 a

theorem ptFin (fd : FiniteDimensional ℚ_[l] E) [IsLocalRing (_root_.PolarisedDeformation.PS E h)] {Δ Tp : Type} [Monoid Δ] [_root_.One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor (_root_.PolarisedDeformation.PS E h) Δ Tp U) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E h) Δ)) (V : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E h) Δ) (z : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l)
    [(_root_.RingHom.ker z).IsPrime] (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hV : Module.Finite (_root_.PolarisedDeformation.PS E h) V.X)
    (hz : ∀ o : _root_.LocalLiftingRing.OE E, z (𝔇.alg l (_root_.MvPowerSeries.C o)) = (o : _root_.AutomorphyLiftingStatement.Ql l)) (hS : 𝒦.Sup (_root_.RingHom.ker z) V) :
    ∃ E' : _root_.LocalLiftingRing.Cf l, E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ (∀ a, z (𝔇.alg l a) ∈ _root_.LocalLiftingRing.OE E') ∧ ∀ t, z (𝔇.utT l t) ∈ _root_.LocalLiftingRing.OE E' := by
  haveI : IsNoetherianRing (_root_.PolarisedDeformation.PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  have hres : Finite (_root_.PolarisedDeformation.PS E h ⧸ maximalIdeal (_root_.PolarisedDeformation.PS E h)) := by
    have := _root_.PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)) 1
    rw [_root_.pow_one] at this
    exact this
  have hcpl : IsAdicComplete (maximalIdeal (_root_.PolarisedDeformation.PS E h)) (_root_.PolarisedDeformation.PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).complete
  obtain ⟨s, hs⟩ := (ChangeOfWeight.fin0Holds ChangeOfWeight.plainLimit_finite_holds ChangeOfWeight.anchored_killing_holds (_root_.PolarisedDeformation.PS E h) Δ Tp U 𝔇 l _root_.Fact.out hres hcpl (_root_.PolarisedDeformation.PS E h)
    (_root_.RingHom.id _) 𝒦 V hK hV (fun a => ⟨a, fun v => by simp⟩)).2 Tp (𝔇.utT l) fun t => ⟨_, _root_.rfl⟩
  obtain ⟨E', h1, h2, h3⟩ := fin_vals fd (R := MvPolynomial Tp (_root_.PolarisedDeformation.PS E h)) _root_.MvPolynomial.C
    (z.comp (MvPolynomial.eval₂Hom ((𝔇.alg l).comp (_root_.RingHom.id _)) (𝔇.utT l))) (fun o => by simpa using hz o) s fun g => by
      obtain ⟨c, hc⟩ := hs g
      exact ⟨c, _root_.EichlerShimuraIwahori.NonvanishingValueProduct.mem_of_sup 𝒦 V _ hS _ hc⟩
  exact ⟨E', h1, h2, fun a => by simpa using h3 (_root_.MvPolynomial.C a), fun t => by simpa using h3 (_root_.MvPolynomial.X t)⟩

end SupportPointFiniteValues
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace StandardToFullModule
open ResidueCharacteristicUnits
theorem gen_core (hC : Classicality.T.ConeNz) (hP : ChangeOfWeight.T.AnchoredFiniteSlopeDeltaFunctor) (hF : ChangeOfWeight.T.StdFull) (hG : ChangeOfWeight.T.GenVan) {F : Type} [Field F] [CharZero F]
    {O : Subring F} [IsLocalRing O] {L : _root_.ChangeOfWeight.LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ) {A : Type} [CommRing A] [IsLocalRing A]
    [Algebra O A] {I : Ideal A} {p h e : ℕ} [Fact p.Prime] {u : A} {lam : L.Emb → Fin L.m → ℤ} {hlam : ∀ e, Antitone (lam e)}
    {V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} {Tp : Type} [_root_.One Tp] {U : Ultrafilter ℕ} {𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U} {t : Tp}
    {𝒦₀ : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A L.IwahoriTorusMonoid)} (z : 𝔇.Tr p →+* _root_.AutomorphyLiftingStatement.Ql p) [(_root_.RingHom.ker z).IsPrime] (hco : IsCoefficientRingSlope ϖ A u p h e)
    (hI : I.IsPrime) (hinj : Function.Injective (algebraMap O (A ⧸ I))) (hun : ∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O))
    (hdc : PhiModuleTheory.D.DcH 𝔇 t ⟨L.t0, L.t0_mem⟩) (hiw : ∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) (hV : hL.IsStd lam hlam I V)
    (hex : ∀ w, IsDominatedWeight lam w → ∃ M, PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w M)
    (hK : IsAnchoredToPlainComplexes 𝔇 p 𝒦₀) (ho : z (𝔇.utT p t) = z (𝔇.alg p u)) (hN : ¬ 𝒦₀.Van (_root_.RingHom.ker z) V) :
    ∃ (w : L.Emb → Fin L.m → ℤ) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A L.IwahoriTorusMonoid)), IsDominatedWeight lam w ∧
      PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w M ∧ IsAnchoredToCones 𝔇 t u p 𝒦 ∧ ¬ 𝒦.Van (_root_.RingHom.ker z) M := by
  obtain ⟨𝒦, -, hSes, -, hSm, hAn⟩ := hP A L.IwahoriTorusMonoid Tp U 𝔇 t u p _root_.Fact.out
  haveI := hco.noe
  have hfa : ∀ j, _root_.ChangeOfWeight.IsFiniteAfterInvertingP ((𝔇.alg p).comp (_root_.RingHom.id _)) p (𝒦₀.K j V) :=
    (ChangeOfWeight.fin0Holds ChangeOfWeight.plainLimit_finite_holds ChangeOfWeight.anchored_killing_holds A L.IwahoriTorusMonoid Tp U 𝔇 p _root_.Fact.out hco.fin hco.cpl A
      (_root_.RingHom.id _) 𝒦₀ V hK (ChangeOfWeight.TorsionFreeModuleFiniteness.std_fin hL lam hlam I hinj V hV).1 (fun a => ⟨a, fun v => by simp⟩)).1
  rw [_root_.RingHom.comp_id] at hfa
  have hN' : ¬ 𝒦.Van (_root_.RingHom.ker z) V := hC A L.IwahoriTorusMonoid Tp U p 𝔇 t u 𝒦₀ 𝒦 V z hco.noe hfa hK hAn ho hN
  have hex' : ∀ w : L.Emb → Fin L.m → ℤ, ∃ M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, IsDominatedWeight lam w →
      PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w M := by
    intro w
    by_cases hw : IsDominatedWeight lam w
    · exact (hex w hw).imp fun M hM _ => hM
    · exact ⟨V, fun h => (hw h).elim⟩
  choose Fu hFu using hex'
  have hgen := hF F O L s ϖ hL A I p h e u lam hlam V Tp U 𝔇 t Fu _root_.Fact.out hco hI hinj hun hdc hiw hV hFu
  by_contra hcon
  refine hN' (hG _ _ _ 𝒦 (_root_.RingHom.ker z) _ hSes ?_ V hgen)
  rintro M (hM | ⟨w, hw, rfl⟩)
  · intro j
    haveI := hSm M hM j
    exact EichlerShimuraIwahori.PatchedUnitActsTrivially.lgP_eq_zero_of_smul_eq_zero₂ _ _ 1 ((Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance))
      fun v => _root_.Subsingleton.elim _ _
  · by_contra hv
    exact hcon ⟨w, Fu w, 𝒦, hw, hFu w hw, hAn, hv⟩

section
variable {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} [IsDiscreteValuationRing (_root_.LocalLiftingRing.OE E)] [IsLocalRing (_root_.PolarisedDeformation.PS E 0)] {O' : Subring E}
  [IsLocalRing O'] {LB : _root_.ChangeOfWeight.LocalDataAtP O'} [Algebra O' (_root_.PolarisedDeformation.PS E 0)]

omit [IsLocalRing O'] in
theorem exists_isCoefficientRingSlope_C {LA : _root_.Classicality.LocalDataAtPrime l (_root_.LocalLiftingRing.OE E) E} (D : _root_.PhiModuleTheory.D.LocalDataDictionary O' LB LA) (fd : FiniteDimensional ℚ_[l] E) {ϖ : _root_.LocalLiftingRing.OE E} (hϖ : Irreducible ϖ)
    (halg : ∀ x, algebraMap O' (_root_.PolarisedDeformation.PS E 0) (D.oe x) = _root_.MvPowerSeries.C x) (o : _root_.LocalLiftingRing.OE E) (ho0 : o ≠ 0) :
    ∃ h e, IsCoefficientRingSlope (D.oe ϖ) (_root_.PolarisedDeformation.PS E 0) (_root_.MvPowerSeries.C o) l h e := by
  obtain ⟨h, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ho0 hϖ
  have hu : ∃ v : (_root_.PolarisedDeformation.PS E 0)ˣ, (_root_.MvPowerSeries.C o : _root_.PolarisedDeformation.PS E 0) = _root_.MvPowerSeries.C ϖ ^ h * (v : _root_.PolarisedDeformation.PS E 0) :=
    ⟨_root_.Units.map (_root_.MvPowerSeries.C : _root_.LocalLiftingRing.OE E →+* _root_.PolarisedDeformation.PS E 0).toMonoidHom v, by rw [hv, map_mul, map_pow, _root_.mul_comm]; rfl⟩
  obtain ⟨e, w₀, hw₀, he⟩ := _root_.NonPolarizableAndCovers.ResidueCharacteristicUnits.char_eq hϖ
  have hmem : (_root_.MvPowerSeries.C ϖ : _root_.PolarisedDeformation.PS E 0) ∈ maximalIdeal (_root_.PolarisedDeformation.PS E 0) := C_max.2 hϖ.not_isUnit
  exact ⟨h, e,
    { noe := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).noeth
      cpl := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).complete
      fin := by
        have := _root_.PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)) 1
        rw [_root_.pow_one] at this
        exact this
      mem := by rw [halg]; exact hmem
      slope := by rw [halg]; exact hu
      pos := he
      ram := ⟨_root_.Units.map D.oe.toMonoidHom w₀, by
        rw [← map_natCast D.oe, hw₀, map_mul, map_pow]; rfl⟩ }⟩

omit [IsLocalRing O'] [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] in
theorem inj_bot {LA : _root_.Classicality.LocalDataAtPrime l (_root_.LocalLiftingRing.OE E) E} (D : _root_.PhiModuleTheory.D.LocalDataDictionary O' LB LA) (halg : ∀ x, algebraMap O' (_root_.PolarisedDeformation.PS E 0) (D.oe x) = _root_.MvPowerSeries.C x) :
    Function.Injective (algebraMap O' (_root_.PolarisedDeformation.PS E 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0)))) := by
  have hmk : Function.Injective (_root_.Ideal.Quotient.mk (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0))) := (RingEquiv.quotientBot (_root_.PolarisedDeformation.PS E 0)).symm.injective
  intro x y hxy
  obtain ⟨x, rfl⟩ := D.oe.surjective x
  obtain ⟨y, rfl⟩ := D.oe.surjective y
  have h1 : algebraMap O' (_root_.PolarisedDeformation.PS E 0) (D.oe x) = algebraMap O' (_root_.PolarisedDeformation.PS E 0) (D.oe y) := hmk hxy
  rw [halg, halg] at h1
  rw [MvPowerSeries.C_injective h1]

theorem bad_ex (hB : PhiModuleTheory.O.BadEx) {LA : _root_.Classicality.LocalDataAtPrime l (_root_.LocalLiftingRing.OE E) E} (D : _root_.PhiModuleTheory.D.LocalDataDictionary O' LB LA) (fd : FiniteDimensional ℚ_[l] E) {ϖ : _root_.LocalLiftingRing.OE E} (hϖ : Irreducible ϖ) {s : ℕ}
    (hL : LocalHypotheses₂ LB s (D.oe ϖ)) (halg : ∀ x, algebraMap O' (_root_.PolarisedDeformation.PS E 0) (D.oe x) = _root_.MvPowerSeries.C x)
    (lam w : LB.Emb → Fin LB.m → ℤ) (hw : IsDominatedWeight lam w) : ∃ M : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) LB.IwahoriTorusMonoid,
      PhiModuleTheory.O.IsBad LB s (_root_.PolarisedDeformation.PS E 0) (algebraMap O' _ (D.oe ϖ)) (maximalIdeal _) (_root_.PolarisedDeformation.PS E 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0))) lam w M := by
  have hmem : (_root_.MvPowerSeries.C ϖ : _root_.PolarisedDeformation.PS E 0) ∈ maximalIdeal (_root_.PolarisedDeformation.PS E 0) := C_max.2 hϖ.not_isUnit
  haveI : (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0)).IsPrime := Ideal.isPrime_bot
  have h1 : algebraMap O' (_root_.PolarisedDeformation.PS E 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0))) (D.oe ϖ) =
      algebraMap (_root_.PolarisedDeformation.PS E 0) (_root_.PolarisedDeformation.PS E 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0))) (_root_.MvPowerSeries.C ϖ) := congrArg (_root_.Ideal.Quotient.mk ⊥) (halg ϖ)
  rw [halg]
  exact hB E O' LB s (_root_.PolarisedDeformation.PS E 0) (_root_.MvPowerSeries.C ϖ) (maximalIdeal _) (_root_.PolarisedDeformation.PS E 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0))) lam w
    (D.oe ϖ) hL.hyp ChangeOfWeight.claimMatHolds h1 (fun e => Ideal.mem_span_singleton.1 (hL.loc.inSpan e)) hmem (isAdicComplete_quotient_bot fd hϖ) (_root_.NonPolarizableAndCovers.ResidueCharacteristicUnits.fin_bot fd)
    (fun h0 => hL.ne (inj_bot D halg ((h1.trans h0).trans (map_zero _).symm)))
    (inj_bot D halg) (hL.low _) fun e => (hw e).1
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : _root_.Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ _root_.IwahoriModel.Rank.r (GLa L _root_.IwahoriModel.Rank.r)} {J : LvJ L _root_.IwahoriModel.Rank.r}
  [IsDiscreteValuationRing (_root_.LocalLiftingRing.OE E)] [IsLocalRing (_root_.PolarisedDeformation.PS E 0)] {O' : Subring E} [IsLocalRing O'] {LB : _root_.ChangeOfWeight.LocalDataAtP O'}
  {𝔇 : PatchedFunctor (_root_.PolarisedDeformation.PS E 0) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} [Algebra O' (_root_.PolarisedDeformation.PS E 0)]

theorem core (hC : Classicality.T.ConeNz) (hP : ChangeOfWeight.T.AnchoredFiniteSlopeDeltaFunctor) (hF : ChangeOfWeight.T.StdFull) (hG : ChangeOfWeight.T.GenVan) (hB : PhiModuleTheory.O.BadEx)
    (W : _root_.Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J 0 LB 𝔇) (fd : FiniteDimensional ℚ_[l] E) {ϖ : _root_.LocalLiftingRing.OE E} (hϖ : Irreducible ϖ) {s : ℕ}
    (hL : LocalHypotheses₂ LB s (W.D.oe ϖ)) (halg : ∀ x, algebraMap O' (_root_.PolarisedDeformation.PS E 0) (W.D.oe x) = _root_.MvPowerSeries.C x)
    (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) LB.IwahoriTorusMonoid)
    (𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) LB.IwahoriTorusMonoid)) (z : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l) [(_root_.RingHom.ker z).IsPrime]
    (hV : hL.IsStd lam hlam ⊥ V) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦₀) (hz : ∀ o : _root_.LocalLiftingRing.OE E, z (𝔇.alg l (_root_.MvPowerSeries.C o)) = (o : _root_.AutomorphyLiftingStatement.Ql l))
    (o : _root_.LocalLiftingRing.OE E) (ho : z (𝔇.utT l LB.t0c) = (o : _root_.AutomorphyLiftingStatement.Ql l)) (ho0 : o ≠ 0) (hN : ¬ 𝒦₀.Van (_root_.RingHom.ker z) V) :
    ∃ (w : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) LB.IwahoriTorusMonoid) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) LB.IwahoriTorusMonoid)), IsDominatedWeight lam w ∧
      PhiModuleTheory.O.IsBad LB s (_root_.PolarisedDeformation.PS E 0) (_root_.MvPowerSeries.C ϖ) (maximalIdeal _) (_root_.PolarisedDeformation.PS E 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E 0))) lam w M ∧
      IsAnchoredToCones 𝔇 LB.t0c (_root_.MvPowerSeries.C o) l 𝒦 ∧
      (∃ (h : ℕ) (v : (_root_.PolarisedDeformation.PS E 0)ˣ), (_root_.MvPowerSeries.C o : _root_.PolarisedDeformation.PS E 0) = _root_.MvPowerSeries.C ϖ ^ h * (v : _root_.PolarisedDeformation.PS E 0)) ∧
      ¬ 𝒦.Van (_root_.RingHom.ker z) M := by
  refine (exists_isCoefficientRingSlope_C W.D fd hϖ halg o ho0).elim fun h h1 => h1.elim fun e hco => ?_
  have hun : ∀ n : ℕ, ¬ l ∣ n → IsUnit ((n : ℕ) : O') := fun n hn => by
    rw [← map_natCast W.D.oe]; exact (_root_.NonPolarizableAndCovers.ResidueCharacteristicUnits.nat_unit (E := E) n hn).map W.D.oe
  have h2 := gen_core hC hP hF hG hL z hco Ideal.isPrime_bot (inj_bot W.D halg) hun (dcH_t0 W) (_root_.NonPolarizableAndCovers.ResidueCharacteristicUnits.cls_eq_one_iff_mem_IwS W) hV
    (_root_.NonPolarizableAndCovers.StandardToFullModule.bad_ex hB W.D fd hϖ hL halg lam) hK (ho.trans (hz o).symm) hN
  have hu := hco.slope
  rw [halg] at hu h2
  exact h2.imp fun w h3 => h3.imp fun M h4 => h4.imp fun 𝒦 h5 => ⟨h5.1, h5.2.1, h5.2.2.1, ⟨h, hu⟩, h5.2.2.2⟩
end
end StandardToFullModule
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace StandardModuleAnnihilation
open SupportPointFiniteValues ResidueCharacteristicUnits StandardToFullModule

theorem std_kill {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : _root_.ChangeOfWeight.LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
    {lam : L.Emb → Fin L.m → ℤ} {hlam : ∀ e, Antitone (lam e)} {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A]
    {I : Ideal A} {V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (hV : hL.IsStd lam hlam I V) {x : A} (hx : x ∈ I) (v : V.X) : x • v = 0 := by
  obtain ⟨ε, hsm, -, -⟩ := hV
  apply ε.injective
  ext f
  rw [hsm, Ideal.Quotient.eq_zero_iff_mem.2 hx, zero_mul, map_zero, LinearMap.zero_apply]

theorem norm_natCast_le_one₂ {l : ℕ} [Fact l.Prime] (n : ℕ) : ‖((n : ℕ) : _root_.AutomorphyLiftingStatement.Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n

end StandardModuleAnnihilation

open SupportPointFiniteValues ResidueCharacteristicUnits StandardToFullModule StandardModuleAnnihilation in
theorem plain_support_point_values_holds : Classicality.T.GaloisLimitPointImplication := by
  intro hCmp hBc hC hP hF hG hBad hA2 hZT hET hLT hCE hPk hHas l q hl
  have hx1 := @hA2 l q hl
  obtain ⟨n₁, hA2⟩ := hx1
  have hx2 := @hHas hCE hPk l hl q
  obtain ⟨n₂, hHas⟩ := hx2
  refine ⟨fun k => _root_.Max.max (n₁ k) (n₂ k), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s hSl hAG _ hL I lam hlam V 𝒦 z _ Φ ρ Θ N₀ Mf hB halg heI hV hK hFin hz
    hS hr hRes hΘ hZ
  have hSl1 : Classicality.T.Slow Λ n₁ := fun n => (hSl n).imp _root_.id fun h => (le_max_left _ _).trans h
  have hSl2 : Classicality.T.Slow Λ n₂ := fun n => (hSl n).imp _root_.id fun h => (le_max_right _ _).trans h
  have fd := hAG.fd
  haveI : IsNoetherianRing (_root_.PolarisedDeformation.PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA)).noeth
  have hVf : Module.Finite (_root_.PolarisedDeformation.PS E hA) V.X := by
    obtain ⟨eI⟩ := heI
    haveI : IsDomain (_root_.PolarisedDeformation.PS E hB) := NoZeroDivisors.to_isDomain _
    haveI : IsDomain (_root_.PolarisedDeformation.PS E hA ⧸ I) := eI.toRingEquiv.toMulEquiv.isDomain _
    haveI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 inferInstance
    refine (ChangeOfWeight.TorsionFreeModuleFiniteness.std_fin hL lam hlam I (fun x y hxy => ?_) V hV).1
    obtain ⟨x, rfl⟩ := W.D.oe.surjective x
    obtain ⟨y, rfl⟩ := W.D.oe.surjective y
    have h0 : ∀ x, algebraMap O' (_root_.PolarisedDeformation.PS E hA ⧸ I) (W.D.oe x) = algebraMap (_root_.LocalLiftingRing.OE E) (_root_.PolarisedDeformation.PS E hA ⧸ I) x := fun x =>
      congrArg (_root_.Ideal.Quotient.mk I) (halg x)
    have h1 := congrArg eI hxy
    rw [h0, h0, eI.commutes, eI.commutes] at h1
    rw [MvPowerSeries.C_injective (σ := Fin hB) h1]
  have hx3 := ptFin fd 𝔇 𝒦 V z hK hVf hz hS
  obtain ⟨E', hE, fd', hva, hvt⟩ := hx3
  haveI : IsDiscreteValuationRing (_root_.LocalLiftingRing.OE E') := PhiModuleTheory.CoefficientIntegersDVR.isDiscreteValuationRing_coeffIntegers₂ E' fd'
  haveI : IsLocalRing (_root_.PolarisedDeformation.PS E' 0) := inferInstance
  have hx4 := IsDiscreteValuationRing.exists_irreducible (_root_.LocalLiftingRing.OE E')
  obtain ⟨ϖ', hϖ'⟩ := hx4
  have oko' : CoefficientRingConditions l (_root_.LocalLiftingRing.OE E') E' ϖ' := PhiModuleTheory.CoefficientIntegersDVR.coeffIntegers_admissible_of_irreducible E' (fun _ => _root_.rfl) (fun _ => _root_.rfl) fd' ϖ' hϖ'
  let g : _root_.PolarisedDeformation.PS E hA →+* _root_.LocalLiftingRing.OE E' := (z.comp (𝔇.alg l)).codRestrict (_root_.LocalLiftingRing.OE E') hva
  let f : _root_.PolarisedDeformation.PS E hA →+* _root_.PolarisedDeformation.PS E' 0 := (_root_.MvPowerSeries.C : _root_.LocalLiftingRing.OE E' →+* _root_.PolarisedDeformation.PS E' 0).comp g
  have hpk : ∀ (A : Type) [CommRing A] [Algebra (_root_.LocalLiftingRing.OE E') A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) →
      algebraMap _ A ϖ' ∈ I → HasPackages Λ (_root_.LocalLiftingRing.OE E') I η := fun A _ _ I η hη hϖ =>
    hHas E' fd' A I η L q U Λ hη (Classicality.NormDivisibility.mem_of_norm oko' I hϖ) hSl2
  have hr0 : 0 < Rank.r := lt_of_lt_of_le two_pos hAG.two
  have hfη : ∀ a, f (W.η a) ∈ maximalIdeal (_root_.PolarisedDeformation.PS E' 0) := fun a =>
    C_max.2 (_root_.LocalLiftingRing.mem_lam.2 ((hZ.eta a).trans_le (norm_natCast_le_one₂ _)))
  have hx5 := hCmp l E E' L q U Λ 𝒬 ix J S hA O' LB 𝔇 W ϖ ϖ' f fd' hE hAG.coefficientConditions oko' hAG.emb hr0
    hAG.gj hAG.gl hAG.iw hpk (fun x => ⟨g (_root_.MvPowerSeries.C x), hz x, _root_.rfl⟩) hfη
  obtain ⟨O₂, _, LB', 𝔇', W', ⟨c, hc⟩, hloc⟩ := hx5
  have hη' : ∀ a, W'.η a ∈ maximalIdeal (_root_.PolarisedDeformation.PS E' 0) := fun a => by rw [hc.η]; exact hfη a
  have hL' := hloc s hL.hyp.one
  letI : Algebra O₂ (_root_.PolarisedDeformation.PS E' 0) := ((_root_.MvPowerSeries.C : _root_.LocalLiftingRing.OE E' →+* _root_.PolarisedDeformation.PS E' 0).comp W'.D.oe.symm.toRingHom).toAlgebra
  have halg' : ∀ x, algebraMap O₂ (_root_.PolarisedDeformation.PS E' 0) (W'.D.oe x) = _root_.MvPowerSeries.C x := fun x =>
    congrArg (_root_.MvPowerSeries.C : _root_.LocalLiftingRing.OE E' →+* _root_.PolarisedDeformation.PS E' 0) (W'.D.oe.symm_apply_apply x)
  let lam' : LB'.Emb → Fin LB'.m → ℤ := fun e i => lam (c.eE.symm e) (Fin.cast c.hm i)
  have hlam' : ∀ e, Antitone (lam' e) := fun e i j hij => hlam _ hij
  have hll : ∀ e (i : Fin LB'.m), lam' (c.eE e) i = lam e (Fin.cast c.hm i) := fun e i => by
    simp only [lam', Equiv.symm_apply_apply]
  have hx6 := ChangeOfWeight.anchoredPlainDeltaFunctor_of_snake ChangeOfWeight.snake_lemma_holds ChangeOfWeight.limit_exact_holds ChangeOfWeight.limit_cofinal_holds (_root_.PolarisedDeformation.PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U 𝔇' l
    _root_.Fact.out
  obtain ⟨𝒦', -, -, -, hK'⟩ := hx6
  have hIf : I ≤ _root_.RingHom.ker f := fun x hx => by
    have h1 := (ChangeOfWeight.anchored_killing_holds (_root_.PolarisedDeformation.PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U 𝔇 l _root_.Fact.out 1 0 𝒦 (_root_.Or.inr hK)).2.1 x V (std_kill hL hV hx)
    have h2 : g x = 0 := _root_.Subtype.ext (_root_.EichlerShimuraIwahori.NonvanishingValueProduct.mem_of_sup 𝒦 V _ hS _ h1)
    show _root_.MvPowerSeries.C (g x) = 0
    rw [h2, map_zero]
  have hx7 := hBc l E E' L q U Λ 𝒬 J ix S hA hB O' O₂ LB LB' 𝔇 𝔇' W W' f c hc s ϖ ϖ' hL hL' lam
    hlam lam' hlam' I V 𝒦 𝒦' z fd' hE hIf hη' hAG.coefficientConditions oko' hr0 hAG.gj hAG.gl hAG.iw hpk halg halg' hz heI hFin hll hV hK hK'
    (fun a => ⟨g a, _root_.rfl, _root_.rfl⟩) (fun t => ⟨⟨_, hvt t⟩, _root_.rfl⟩) (fun hv => hS.elim fun j hj => hj (hv j))
  obtain ⟨z', V', hzz, hzt, hz', hV', hN'⟩ := hx7
  have hZ' := hZT l E E' L q U Λ 𝒬 J ix S hA O' O₂ LB LB' 𝔇 𝔇' W W' f c hc z z' Φ ρ Θ N₀ hzz hzt hZ
  have ho : z' (𝔇'.utT l LB'.t0c) = ((⟨_, hvt LB.t0c⟩ : _root_.LocalLiftingRing.OE E') : _root_.AutomorphyLiftingStatement.Ql l) := by rw [hc.t0]; exact hzt _
  have ho0 : (⟨_, hvt LB.t0c⟩ : _root_.LocalLiftingRing.OE E') ≠ 0 := fun h => hZ.uu LB.t0c (congrArg _root_.Subtype.val h)
  have hx8 := _root_.NonPolarizableAndCovers.StandardToFullModule.core hC hP hF hG hBad W' fd' hϖ' hL' halg' lam' hlam' V' 𝒦' z' hV' hK' hz' _ ho
    ho0 hN'
  obtain ⟨w', M, 𝒦₁, hw', hM, hAn, hu, hN₁⟩ := hx8
  have hd : ∀ v, W'.LA.d v = W.LA.d (c.eV.symm v) := fun v => by rw [← hc.d, Equiv.apply_symm_apply]
  have hsum : ∑ v, W'.LA.d v = ∑ v, W.LA.d v := (_root_.Fintype.sum_equiv c.eV _ _ fun v => (hc.d v).symm).symm
  have hEnd : _root_.ChangeOfWeight.EndC W' z' Φ ρ lam' w' := hA2 E' L U Λ 𝒬 ix J S 0 0 O₂ LB' 𝔇' W' ϖ' s (_root_.PolarisedDeformation.PS E' 0 ⧸ (⊥ : Ideal (_root_.PolarisedDeformation.PS E' 0)))
    (RingEquiv.quotientBot _) lam' w' M _ 𝒦₁ z' (MvPowerSeries.isEmptyEquiv (Fin 0) (_root_.LocalLiftingRing.OE E')).toAlgHom Φ ρ Θ N₀ Mf hSl1
    fd' oko' (fun σ x => hE (hAG.emb σ x)) hAG.two hAG.gj hAG.gl hAG.hS hAG.hQ hAG.hix hAG.free hAG.unr
    (fun v => by rw [hd]; exact hAG.deg _) (fun v => by rw [hd, hsum]; exact hAG.many _) hAG.iw hAG.away hr hL'.hyp
    (fun e => Ideal.mem_span_singleton.1 (hL'.loc.inSpan e)) hη'
    Ideal.Quotient.mk_surjective (fun x => ⟨halg' x, _root_.rfl⟩) (fun e => ⟨hlam' e, (hw' e).1⟩) hM (fun j => hAn M j) hu
    (fun a => by
      obtain ⟨o, rfl⟩ := MvPowerSeries.C_surjective (σ := Fin 0) a
      rw [hz']
      exact congrArg _root_.Subtype.val ((MvPowerSeries.isEmptyEquiv (Fin 0) (_root_.LocalLiftingRing.OE E')).commutes o).symm)
    (fun h => ho0 (((MvPowerSeries.isEmptyEquiv (Fin 0) (_root_.LocalLiftingRing.OE E')).commutes _).symm.trans h)) hN₁ hRes hΘ hZ'
  let w : LB.Emb → Fin LB.m → ℤ := fun e k => w' (c.eE e) (Fin.cast c.hm.symm k)
  have hww : ∀ e (i : Fin LB'.m), w' (c.eE e) i = w e (Fin.cast c.hm i) := fun e i => _root_.rfl
  exact ⟨w, hLT LB.m LB'.m c.hm c.eE lam w lam' w' hll hww hw',
    hET l E E' L q U Λ 𝒬 J hA O' O₂ LB LB' 𝔇 𝔇' W W' f c hc z z' Φ ρ lam w lam' w' hzz hzt hll hww hEnd⟩

end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace NonPolarizableAndCovers
namespace FinitenessViaEquivalence

theorem fin_of_eqv {l : ℕ} [Fact l.Prime] {E : Cf l} {Δ : Type} [Monoid Δ] (V : ProfiniteCoefficientModule (PS E 0) Δ) (d : ℕ)
    (eV : V.X ≃+ (Fin d → OE E)) (hV : ∀ (a : PS E 0) v, eV (a • v) = (MvPowerSeries.constantCoeff a : OE E) • eV v) :
    Module.Finite (PS E 0) V.X := by
  classical
  refine ⟨⟨Finset.univ.image fun i => eV.symm (Pi.single i 1), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i, (MvPowerSeries.C (eV x i) : PS E 0) • eV.symm (Pi.single i 1) := by
    apply eV.injective
    rw [map_sum]
    simp only [hV, AddEquiv.apply_symm_apply, MvPowerSeries.constantCoeff_C]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp

theorem finV : NonPolarizableAndCovers.X.T.PlainFunctorFiniteness := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hOk V d eV hV j
  have fd : FiniteDimensional ℚ_[l] E := hOk.gl.fd
  have : IsNoetherianRing (PS E 0) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).noeth
  have hres : Finite (PS E 0 ⧸ maximalIdeal (PS E 0)) := by
    have := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)) 1
    rw [pow_one] at this
    exact this
  have hcpl : IsAdicComplete (maximalIdeal (PS E 0)) (PS E 0) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).complete
  have h := (ChangeOfWeight.fin0Holds ChangeOfWeight.plainLimit_finite_holds ChangeOfWeight.anchored_killing_holds (PS E 0) _ _ _ b.𝔇 l Fact.out hres hcpl (PS E 0)
    (RingHom.id _) b.𝒦 V hOk.anchoredToPlainComplexes (fin_of_eqv V d eV hV) (fun a => ⟨a, fun v => by simp⟩)).1 j
  rwa [RingHom.comp_id] at h

end FinitenessViaEquivalence
end NonPolarizableAndCovers
end
end
