import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.TaylorTraceConstruction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PowerSumLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionPoints.GramDeterminant
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelSatakeProduct
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionPoints.CharacterTwist
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def DivisorLiftValuation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (K a₂ : ℕ) (a b : Trc E' K), a₂ < K → a ∣ b →
  (∃ o : OE E', mkT E' K o = b ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖) → ∃ o : OE E', mkT E' K o = a ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖
def PointFactorsLocalisation : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E')
  (K : ℕ) (x : V.Y.T₁ →+* Trc E' K) t δ (g : MvPolynomial V.Y.I (OE D.E)) (tg : MvPolynomial (TaylorWilesVariableIndexGL m q V.S2) (OE D.E))
  (Dn : centralHeckeMonoid V.Y) (u : (OE D.E)ˣ), PP V r hE x t δ →
  algebraMap V.Y.T₁ (Localization (centralHeckeMonoid V.Y)) (rename Sum.inl g) =
    algebraMap V.Y.T₁ (Localization (centralHeckeMonoid V.Y)) ((Dn : V.Y.T₁) * C (u : OE D.E)) * extendHeckePoint V.Y V.S2 (algebraMap V.Y.T₁ (Localization (centralHeckeMonoid V.Y))) tg →
  extendHeckePoint V.Y V.S2 x tg ∣ x (rename Sum.inl g)
section defs
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {E' : Cf l} {K : ℕ}
def GenericityFactorsDivide (E₀ : Fld) {S₁ : Finset (Pl L)} {E : Cf l} (y : MvPolynomial (IxG m S₁) (OE E) →+* Trc E' K) (ℓ : ℕ) (j : ℤ) (b : Trc E' K) : Prop :=
  (∃ g' : MvPolynomial (IxG m S₁) (OE E), g'.map (integersInclusion E) = twistedSatakeGeneric l m S₁ j ℓ ∧ (∀ v ∈ g'.vars, SpV E₀ v) ∧ y g' ∣ b) ∧
  (∃ g' : MvPolynomial (IxG m S₁) (OE E), g'.map (integersInclusion E) = siegelSatake l m S₁ j (gen l (2 * m) S₁ ℓ) ∧ y g' ∣ b) ∧
  ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ∀ u : (Trc E' K)ˣ, (u : Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
    Polynomial.resultant (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y w true))
      ((UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y (cP w) false)).comp
        (Polynomial.C ((u ^ ((m : ℤ) + 2 * j) : (Trc E' K)ˣ) : Trc E' K) * Polynomial.X)) m m ∣ b
end defs
def LiftFactorsDivide : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (A₀ B' ℓ : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E')
  (K : ℕ) (x : V.Y.T₁ →+* Trc E' K) t δ (tg : MvPolynomial (TaylorWilesVariableIndexGL m q V.S2) (OE D.E)), V.IsAuxiliaryPrime ℓ → PP V r hE x t δ →
  tg.map (integersInclusion D.E) = genAll l m q A₀ B' V.S2 V.Y.w D.cv ℓ → HasOnlySplitSphericalVars D.E₀ tg →
  ∀ j, OkJ m A₀ (B' + A₀ + 3 * m + 1) j → GenericityFactorsDivide D.E₀ (yP V V.S1 x) ℓ j (extendHeckePoint V.Y V.S2 x tg) ∧
    GenericityFactorsDivide D.E₀ (yP V V.S2 x) ℓ j (extendHeckePoint V.Y V.S2 x tg) ∧ GenericityFactorsDivide D.E₀ (twistedSphericalHeckePoint A V x) ℓ j (extendHeckePoint V.Y V.S2 x tg)
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open NormFunctor (mkT)
noncomputable section
namespace WeightedShifting
namespace LiftValuationDivisor
theorem norm_le_one_of_mem_integers₂ {l : ℕ} [Fact l.Prime] (x : Ql l) (hx : x ∈ (Ol l)) : ‖x‖ ≤ 1 := by
  have h1 := (Valuation.mem_valuationSubring_iff _ _).1 hx
  have h2 : ((Valued.v x : NNReal) : ℝ) ≤ 1 := by exact_mod_cast h1
  exact h2
theorem norm_coefficientInteger_le_one₃ {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := norm_le_one_of_mem_integers₂ _ o.2.2
theorem l_norm (l : ℕ) [Fact l.Prime] : 0 < ‖(l : Ql l)‖ ∧ ‖(l : Ql l)‖ < 1 := by
  have h := PadicAlgCl.valuation_p l
  have h2 : ‖(l : Ql l)‖ = 1 / (l : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, h]; simp
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rw [h2]; constructor
  · positivity
  · rw [div_lt_one (by linarith)]; exact hl
end LiftValuationDivisor
theorem divisorLiftValuation_holds : DivisorLiftValuation := by
  intro l _ E' K a₂ a b hK ⟨c, hc⟩ ⟨o, ho, hno⟩
  obtain ⟨oa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨oc, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨oa, rfl, ?_⟩
  have hmem : o - oa * oc ∈ Ideal.span {(l : OE E') ^ K} := by
    rw [← Ideal.Quotient.eq]; rw [map_mul]; exact ho.trans hc
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
  have hz' : (o : Ql l) = (z : Ql l) * (l : Ql l) ^ K + (oa : Ql l) * (oc : Ql l) := by
    have := congrArg (fun y : OE E' => (y : Ql l)) hz
    push_cast at this
    linear_combination -this
  obtain ⟨n0, n1⟩ := LiftValuationDivisor.l_norm l
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hza : ‖(z : Ql l) * (l : Ql l) ^ K‖ < ‖(l : Ql l)‖ ^ a₂ := by
    rw [norm_mul, norm_pow]
    calc ‖(z : Ql l)‖ * ‖(l : Ql l)‖ ^ K ≤ 1 * ‖(l : Ql l)‖ ^ K :=
          mul_le_mul_of_nonneg_right (LiftValuationDivisor.norm_coefficientInteger_le_one₃ z) (by positivity)
      _ < ‖(l : Ql l)‖ ^ a₂ := by rw [one_mul]; exact pow_lt_pow_right_of_lt_one₀ n0 n1 hK
  have hpa : ‖(oa : Ql l) * (oc : Ql l)‖ < ‖(l : Ql l)‖ ^ a₂ := by
    rw [norm_mul]
    calc ‖(oa : Ql l)‖ * ‖(oc : Ql l)‖ ≤ ‖(oa : Ql l)‖ * 1 :=
          mul_le_mul_of_nonneg_left (LiftValuationDivisor.norm_coefficientInteger_le_one₃ oc) (norm_nonneg _)
      _ < ‖(l : Ql l)‖ ^ a₂ := by rw [mul_one]; exact hlt
  have := IsUltrametricDist.norm_add_le_max ((z : Ql l) * (l : Ql l) ^ K) ((oa : Ql l) * (oc : Ql l))
  rw [← hz'] at this
  have : ‖(o : Ql l)‖ < ‖(l : Ql l)‖ ^ a₂ := lt_of_le_of_lt this (max_lt hza hpa)
  linarith
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PointLocalisation
theorem map_inverse {R P : Type} [CommSemiring R] [CommSemiring P] (f : R →+* P) {a : R} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  have : f (u : R) = ((Units.map (f : R →* P) u : Pˣ) : P) := rfl
  rw [this, Ring.inverse_unit]; rfl
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
theorem heckeOperator_eq_zero_or_mem_central (Y : TaylorWilesLevelData₂ E J S q n) (hm : m ≠ 0) (v : Pl L) : tY Y v m = 0 ∨ tY Y v m ∈ centralHeckeMonoid Y := by
  by_cases h : ∃ a : Y.I, (Y.inj a).1.1 = v
  · obtain ⟨a, rfl⟩ := h
    exact Or.inr (Submonoid.subset_closure ⟨a, rfl⟩)
  · left
    unfold tY
    rw [if_neg hm, dif_neg]
    rintro ⟨a, ha, -⟩
    exact h ⟨a, ha⟩
theorem ext_comp (Y : TaylorWilesLevelData₂ E J S q n) (hm : m ≠ 0) (S₁ : Finset (Pl L)) {A : Type} [CommRing A] (x : Y.T₁ →+* A)
    (hu : ∀ y : centralHeckeMonoid Y, IsUnit (x y)) (t : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) (OE E)) :
    IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) hu
      (extendHeckePoint Y S₁ (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t) = extendHeckePoint Y S₁ x t := by
  induction t using MvPolynomial.induction_on with
  | C o => simp [extendHeckePoint, IsLocalization.lift_eq]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rcases v with z | z | z | z
    · simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inl]
      split_ifs with hz
      · exact IsLocalization.lift_eq hu _
      · rw [map_mul, IsLocalization.lift_eq]
        congr 1
        rcases heckeOperator_eq_zero_or_mem_central Y hm z.1.1 with h0 | h0
        · simp [h0]
        · rw [map_inverse _ (IsLocalization.map_units (Localization (centralHeckeMonoid Y)) (⟨_, h0⟩ : centralHeckeMonoid Y)), IsLocalization.lift_eq]
    all_goals simp [extendHeckePoint, IsLocalization.lift_eq]
end PointLocalisation
theorem pointFactorsLocalisation_holds : PointFactorsLocalisation := by
  intro L _ _ l m _ a δ₀ D q V r E' hE K x t δ g tg Dn u hP heq
  have hu : ∀ y : centralHeckeMonoid V.Y, IsUnit (x y) := fun y => hP.cen y y.2
  have hm : m ≠ 0 := by have := D.one; omega
  have h2 := congrArg (IsLocalization.lift (M := centralHeckeMonoid V.Y) (S := Localization (centralHeckeMonoid V.Y)) hu) heq
  rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, PointLocalisation.ext_comp V.Y hm _ x hu] at h2
  exact ⟨x ((Dn : V.Y.T₁) * C (u : OE D.E)), by rw [h2, mul_comm]⟩
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericOfDivisibility
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {E' : Cf l} {K : ℕ}
theorem genericity_of_genericityFactorsDivide (hD : DivisorLiftValuation) {E₀ : Fld} {S₁ : Finset (Pl L)} {E : Cf l} (y : MvPolynomial (IxG m S₁) (OE E) →+* Trc E' K)
    (ℓ : ℕ) (j : ℤ) (a₂ : ℕ) (b : Trc E' K) (ha : a₂ < K) (hb : ∃ o : OE E', mkT E' K o = b ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖)
    (h : GenericityFactorsDivide E₀ y ℓ j b) : GenericityValuationBound E₀ y ℓ j a₂ := by
  obtain ⟨⟨g1, h1, h1v, h1d⟩, ⟨g2, h2, h2d⟩, h3⟩ := h
  refine ⟨⟨g1, h1, h1v, hD l E' K a₂ _ _ ha h1d hb⟩, ⟨g2, h2, hD l E' K a₂ _ _ ha h2d hb⟩, ?_⟩
  intro w hw u hu
  exact hD l E' K a₂ _ _ ha (h3 w hw u hu) hb
end GenericOfDivisibility
theorem pVal_of (hD : DivisorLiftValuation) (hL : PointFactorsLocalisation) (hF : LiftFactorsDivide) : PointFactorValuationBound := by
  intro L _ _ l m _ a δ₀ D A q V A₀ B' ℓ a₂ r E' hE K x t δ g hℓ hG hP ha ho j hj
  obtain ⟨tg, Dn, u, hmap, hspl, heq⟩ := hG
  have hd := hL L l m a δ₀ D q V r E' hE K x t δ g tg Dn u hP heq
  have hb := hD l E' K a₂ _ _ ha hd ho
  obtain ⟨f1, f2, f3⟩ := hF L l m a δ₀ D A q V A₀ B' ℓ r E' hE K x t δ tg hℓ hP hmap hspl j hj
  exact ⟨GenericOfDivisibility.genericity_of_genericityFactorsDivide hD _ ℓ j a₂ _ ha hb f1, GenericOfDivisibility.genericity_of_genericityFactorsDivide hD _ ℓ j a₂ _ ha hb f2,
    GenericOfDivisibility.genericity_of_genericityFactorsDivide hD _ ℓ j a₂ _ ha hb f3⟩
theorem pVal_holds (hF : LiftFactorsDivide) : PointFactorValuationBound := pVal_of divisorLiftValuation_holds pointFactorsLocalisation_holds hF
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PairBezout

theorem nr_mono {F : Fld} {p : ℕ} [Fact p.Prime] {m K : ℕ} {E' : Cf p} {M M' : ℕ}
    {ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)} {R : Rep m (Ol p)} (h : RepCongruentModPrimePow F M ρ R) (hM : M' ≤ M) :
    RepCongruentModPrimePow F M' ρ R := fun g hg i i' =>
  let ⟨o, h1, h2⟩ := h g hg i i'
  ⟨o, h1, le_trans h2 (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hM)⟩

theorem kap {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] {m K : ℕ} {E' : Cf p} {χ : G →* ℤ_[p]ˣ}
    {ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)} {κ : G → (FramedDeformation.Trc E' K)ˣ} (ht : Trip F χ ρ ρ₂ κ) (hc : IsCyc F χ)
    (w : Pl F) (P : Ideal Zb) (φ : G) (hl : (p : 𝓞 F) ∉ w.asIdeal) (hov : TameTaylorWilesSystems.Ov w P) (hfr : IsFrob F P φ) :
    (κ φ⁻¹ : FramedDeformation.Trc E' K) = ((Ideal.absNorm w.asIdeal : ℕ) : FramedDeformation.Trc E' K) := by
  obtain ⟨o, h1, h2⟩ := ht.hk φ⁻¹
  have h3 := hc.frob w P φ hl hov hfr
  have h4 : o = ((Ideal.absNorm w.asIdeal : ℕ) : OE E') := by
    apply Subtype.ext
    rw [h2, sQ, h3]
    simp
  rw [h1, h4, map_natCast]

theorem exists_bezout_charpoly_pair (hRB : ResultantBezoutPrimePower) {p : ℕ} [Fact p.Prime] {E' : Cf p} {K K' m a₂ : ℕ} (h : K' ≤ K)
    (A₁ A₂ : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K')) (P₀ Q₀ : Polynomial (FramedDeformation.Trc E' K)) (uK : (FramedDeformation.Trc E' K)ˣ)
    (c : (FramedDeformation.Trc E' K')ˣ) (j : ℤ) (o : OE E') (hc : c = Units.map (truncationReduction₂ E' h).toMonoidHom uK)
    (hP : A₁.charpoly = P₀.map (truncationReduction₂ E' h)) (hQ : A₂.charpoly = Q₀.map (truncationReduction₂ E' h))
    (ho : NormFunctor.mkT E' K o = resultant P₀ (Q₀.comp (C ((uK ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * X)) m m)
    (hn : ‖(p : Ql p)‖ ^ a₂ ≤ ‖(o : Ql p)‖) :
    ∃ A B : Polynomial (FramedDeformation.Trc E' K'), A * (((c ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') • A₁).charpoly +
      B * (((c ^ (-j) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') • A₂).charpoly = C ((p : FramedDeformation.Trc E' K') ^ a₂) := by
  rcases subsingleton_or_nontrivial (FramedDeformation.Trc E' K') with hs | hs
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  have hdeg1 : A₁.charpoly.natDegree = m := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg2 : A₂.charpoly.natDegree = m := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hv : ((c ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') =
      truncationReduction₂ E' h ((uK ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) := by
    rw [hc, ← map_zpow]; rfl
  have ho' : NormFunctor.mkT E' K' o = resultant A₁.charpoly
      (A₂.charpoly.comp (C ((c ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') * X)) m m := by
    have e : NormFunctor.mkT E' K' o = truncationReduction₂ E' h (NormFunctor.mkT E' K o) := rfl
    rw [e, ho, ← resultant_map_map, Polynomial.map_comp, hP, hQ, hv, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rw [ScaleRootsBezout.res_comp _ hdeg1 hdeg2] at ho'
  obtain ⟨A, B, hAB⟩ := hRB p E' K' m a₂ (A₁.charpoly.scaleRoots _) A₂.charpoly o
    ((monic_scaleRoots_iff _).2 (Matrix.charpoly_monic _)) (Matrix.charpoly_monic _)
    (by rw [natDegree_scaleRoots, hdeg1]) hdeg2 ho' hn
  obtain ⟨A', B', hh⟩ := ScaleRootsBezout.bezout_scaleRoots _ (c ^ (-j)) hdeg1 hdeg2 hAB
  rw [← zpow_add, show (m : ℤ) + 2 * j + -j = m + j by ring] at hh
  rw [ScaleRootsBezout.charpoly_units_smul_eq_scaleRoots, ScaleRootsBezout.charpoly_units_smul_eq_scaleRoots]
  exact ⟨A', B', hh⟩

end PairBezout

theorem galPOf_holds : GalPOf := by
  intro hLG hLT hPR hRB l _ m a₀ hm
  obtain ⟨e, he⟩ := hLG l m a₀ hm
  refine ⟨e, ?_⟩
  intro L _ _ ι E₀ E R₁ R₂ g₁ g₂ χ c j₀ hmu hB hBig hfin hcyc hR1 hR2 hint hG1 hG2 M K' hM
  obtain ⟨K₀, hK₀⟩ := he L ι E₀ E R₁ R₂ g₁ g₂ χ c j₀ hB hBig hfin hcyc hR1 hR2 hint hG1 hG2 (M + e) K'
    (Nat.le_add_left e M)
  refine ⟨K₀, ?_⟩
  intro K h hK S₁ E' hE y J _ Xf hS hlin hunr hkill hn1 hn2
  obtain ⟨ρ, ρ₂, κ, htrip, htid, hunr', hnr1, hnr2, hchp⟩ := hK₀ K h hK S₁ E' hE y (fun _ => J) (fun _ => inferInstance)
    (fun _ => Xf) hS hlin (fun _ i => hunr i) hkill hn1 hn2
  rw [Nat.add_sub_cancel] at hnr1 hnr2
  have hoff : ∀ w ∈ ComparisonPlaces₃ l c E₀ S₁, (l : 𝓞 L) ∉ w.asIdeal := fun w hw hmem => hw.1 (hS.2 hmem)
  have hcp : ∀ w ∈ ComparisonPlaces₃ l c E₀ S₁, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      ((ρ φ⁻¹).trace = truncationReduction₂ E' h (xv y w true 1) ∧ (ρ₂ φ⁻¹).trace = truncationReduction₂ E' h (xv y (cP w) false 1)) ∧
      (ρ φ⁻¹).charpoly = (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y w true)).map (truncationReduction₂ E' h) ∧
      (ρ₂ φ⁻¹).charpoly = (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y (cP w) false)).map (truncationReduction₂ E' h) := by
    intro w hw P φ hov hfr
    obtain ⟨h1, h2⟩ := hchp w hw P φ hov hfr
    exact ⟨h1, h2 fun k hk1 hk2 => hLT L l c m k w (Fact.out) hmu (hoff w hw) hw.2.2.2 hk1 hk2⟩
  have hxv : ∀ w b, xv ((truncationReduction₂ E' h).comp y) w b = (truncationReduction₂ E' h) ∘ xv y w b := fun w b => by
    funext i; exact HeckeVariableEvaluation.heckeValue_comp₂ _ _ _ _ _
  refine ⟨ρ, ρ₂, κ, ⟨htrip, ?_, hunr', ⟨hnr1, hnr2⟩, ?_⟩, ?_⟩
  · intro j
    simp only [HeckeVariableEvaluation.heckeValue_comp₂]
    exact htid j
  · intro w hw P φ hov hfr
    obtain ⟨⟨t1, t2⟩, c1, c2⟩ := hcp w hw P φ hov hfr
    refine ⟨⟨by rw [HeckeVariableEvaluation.heckeValue_comp₂]; exact t1, by rw [HeckeVariableEvaluation.heckeValue_comp₂]; exact t2⟩, ?_, ?_⟩
    · rw [c1, HeckeVariableEvaluation.hp_map, hxv]
    · rw [c2, HeckeVariableEvaluation.hp_map, hxv]
  · intro w hw j a₂ hR
    obtain ⟨P, hov⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    have := hov.1
    obtain ⟨φ, hfr⟩ := CharactersWithLocalConditions.exists_frob L P
    have hφ : φ⁻¹ ∈ Gal L := inv_mem hfr.1
    have hl' : w ∉ UnitaryTraceFormula.ovP L l := fun hmem => hw.1 (hS.2 hmem)
    obtain ⟨-, c1, c2⟩ := hcp w hw P φ hov hfr
    have hcop := HeckeVariableEvaluation.cop_norm l w hl'
    set uK := (HeckeVariableEvaluation.isUnit_natCast_truncation_of_coprime E' K _ hcop).unit with huK
    obtain ⟨o, ho, hno⟩ := hR uK (HeckeVariableEvaluation.isUnit_natCast_truncation_of_coprime E' K _ hcop).unit_spec
    refine hPR m L l χ a₀ a₂ K' E' R₁ R₂ g₁ g₂ ρ ρ₂ κ j φ⁻¹ htrip hG1 hG2 (PairBezout.nr_mono hnr1 hM)
      (PairBezout.nr_mono hnr2 hM) hφ ?_
    refine PairBezout.exists_bezout_charpoly_pair hRB h (ρ φ⁻¹) (ρ₂ φ⁻¹) _ _ uK (κ φ⁻¹) j o ?_ c1 c2 ho hno
    apply Units.ext
    rw [PairBezout.kap htrip hcyc w P φ (hoff w hw) hov hfr]
    show _ = truncationReduction₂ E' h (uK : FramedDeformation.Trc E' K)
    rw [(HeckeVariableEvaluation.isUnit_natCast_truncation_of_coprime E' K _ hcop).unit_spec, map_natCast]

end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem twistTransferBoundedLoss_holds : TwistTransferBoundedLoss := by
  intro m F p _ a₀ K K' E' R' g₁ ρ ρθ θ h hm hv hρ hρθ hθ hG hn htr g hg
  have ha : a₀ ≤ K - K' := by omega
  have red := TraceReductionStep.red_tr E' F ρ ρθ θ h ha htr
  refine ⟨CharpolyEquality.charpoly_eq2 E' newtonPowerSumsCharpolyWithLoss_holds F ρ ρθ θ h hv hρ hρθ hθ htr g hg, fun y hy => red _ (mul_mem hg hy),
    fun hsc => ?_⟩
  have hstep := TraceReductionStep.trace_step E' F ρ ρθ θ h hρθ hθ red g hg hsc
  have hu := unrTr_holds m F p a₀ K' E' R' g₁ (fun z => (ρ z).map (truncationReduction₂ E' h)) g (TraceReductionStep.hom_red E' F ρ h hρ) hG
    (TraceReductionStep.near_red E' F (a₀ + 1) ρ R' h hn) hg hstep
  rw [← hu, Matrix.map_map]
  congr 1
  funext x
  exact (TruncationTraceMap.truncationReduction_truncationReduction₄ E' (Nat.sub_le K' a₀) h x).symm

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralCharacterContinuity
variable {l : ℕ} [Fact l.Prime]
def padicIntToIntegers₃ (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ol l :=
  ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict (Ol l).toSubring fun x => by
    show ‖algebraMap ℚ_[l] (Ql l) x‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_algebraMap']; exact x.2
def integralCharacter (χ : G →* ℤ_[l]ˣ) : G →* (Ol l)ˣ := (Units.map (padicIntToIntegers₃ l).toMonoidHom).comp χ
theorem integralCharacter_val₂ (χ : G →* ℤ_[l]ˣ) (g : G) : (((integralCharacter χ g : (Ol l)ˣ) : Ol l) : Ql l) = sQ χ g := rfl
theorem eps_cont' : Continuous (AutomorphyLiftingStatement.eps l) := by
  have h := Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb)
  exact (continuous_algebraMap _ _).comp (continuous_subtype_val.comp h)
theorem sQ_eq (χ : G →* ℤ_[l]ˣ) (hinv : ∀ g, sQ χ g * eps l g = 1) (g : G) : sQ χ g = (eps l g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (hinv g)
theorem cont_sQ (χ : G →* ℤ_[l]ˣ) (hinv : ∀ g, sQ χ g * eps l g = 1) : Continuous (fun g => sQ χ g) := by
  have hne : ∀ g, eps l g ≠ 0 := fun g h0 => by
    have := hinv g
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have e : (fun g => sQ χ g) = fun g => (eps l g)⁻¹ := funext (sQ_eq χ hinv)
  rw [e]
  exact eps_cont'.inv₀ hne
theorem isRep_mono {n : ℕ} {H H' : Subgroup G} (h : H' ≤ H) {r : Rep n (Ol l)} (hr : IsRep H r) : IsRep H' r :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun x hx => h hx⟩
end IntegralCharacterContinuity
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TorsionBoxTruncationReduction
variable {l : ℕ} [Fact l.Prime]
theorem zsm (c : ℤ_[l]) {a b : Type} (M : Matrix a b (Ql l)) : c • M = (c : Ql l) • M := by
  rw [← algebraMap_smul (Ql l) c M]
  rfl
theorem truncationReduction_mk₆ (E' : Cf l) {K K₁ : ℕ} (h : K₁ ≤ K) (o : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K o) = NormFunctor.mkT E' K₁ o := rfl
theorem torsionBoxOf_lower {m : ℕ} (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop) (k : Fld) (P : Ideal Zb) (E' : Cf l)
    {K K₁ K' : ℕ} (h1 : K₁ ≤ K) (h : K' ≤ K) (hK : K' ≤ K₁) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K))
    (H : torsionBoxOf m Bx k P E' K₁ fun g => (ρ g).map (truncationReduction₂ E' h1)) : torsionBoxOf m Bx k P E' K' fun g => (ρ g).map (truncationReduction₂ E' h) := by
  obtain ⟨κ, hκ, n, σ, D, hD1, hD2, hBx, hs⟩ := H
  refine ⟨κ, hκ, n, σ, D, hD1, hD2, hBx, fun c hc hrel ρ'' hρ'' => ?_⟩
  have hsurj : Function.Surjective (NormFunctor.mkT E' K) := Ideal.Quotient.mk_surjective
  let lift : Trc E' K → OE E' := Function.surjInv hsurj
  have hl : ∀ z, NormFunctor.mkT E' K (lift z) = z := Function.surjInv_eq hsurj
  let ρ' : G → Matrix (Fin m) (Fin m) (OE E') := fun g => (ρ g).map lift
  have H1 := hs c hc hrel ρ' (fun g _ => by
    ext i j
    simp only [Matrix.map_apply, ρ']
    rw [← truncationReduction_mk₆ E' h1, hl])
  have hpl : ‖(l : Ql l)‖ ^ K₁ ≤ ‖(l : Ql l)‖ ^ K' := by
    apply pow_le_pow_of_le_one (norm_nonneg _) _ hK
    simpa using TruncationNormTransfer.norm_padicInt_cast_le_one (l : ℤ_[l])
  have key : ∀ g ∈ D, ∀ i j, ‖((ρ'' g).map ((↑) : OE E' → Ql l)) i j - ((ρ' g).map ((↑) : OE E' → Ql l)) i j‖ ≤
      ‖(l : Ql l)‖ ^ K' := by
    intro g hg i j
    simp only [Matrix.map_apply]
    apply TruncationNormTransfer.mk_norm
    have := congrFun (congrFun (hρ'' g hg) i) j
    simp only [Matrix.map_apply] at this
    rw [this, ← truncationReduction_mk₆ E' h]
    exact (congrArg (truncationReduction₂ E' h) (hl (ρ g i j))).symm
  simp only [zsm] at H1 ⊢
  exact fun i j => TruncationNormTransfer.transfer D c hc (fun g => (ρ'' g).map ((↑) : OE E' → Ql l))
    (fun g => (ρ' g).map ((↑) : OE E' → Ql l)) key (fun i j => (H1 i j).trans hpl) i j
end TorsionBoxTruncationReduction
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem pBoxOf_holds : PBoxOf := by
  intro hLG hBT L _ _ l m _ a δ₀ D A q V iw B' Bx M K K' a₃ h E' hE y v J _ Xa j ρ ρ₂ κ hAut hK hS hlin hv hj hblk hT
    hpair hkill P hP
  have h1 := hLG m L l D.ι D.E₀ (fun F P' r => F = L ∧ P' = P ∧ ∃ i, r = (Xa i).r) A.χ (fun g => IntegralCharacterContinuity.integralCharacter A.χ g) a₃ V.S1
    K D.E E' hE y J Xa j ρ ρ₂ κ P (lt_trans zero_lt_one D.one) A.base.1 D.fin A.cyc (fun g => IntegralCharacterContinuity.integralCharacter_val₂ A.χ g) hS hlin
    (fun i => ⟨rfl, rfl, i, rfl⟩) hkill hT.smoothHomTriple₂ (hT.tid j) hpair
  have hloc : AutomorphyLiftingStatement.loc L P ≤ Gal L := by unfold AutomorphyLiftingStatement.loc; exact inf_le_right
  have h2 := hBT m l (fun F P' r => F = L ∧ P' = P ∧ ∃ i, r = (Xa i).r) Bx (fun g => IntegralCharacterContinuity.integralCharacter A.χ g) (-((m : ℤ) + j)) L P E'
    (K - a₃) (fun g => (ρ g).map (truncationReduction₂ E' (Nat.sub_le K a₃))) (fun g _ g' _ => map_mul (IntegralCharacterContinuity.integralCharacter A.χ) g g')
    (IntegralCharacterContinuity.cont_sQ A.χ A.inv)
    (fun r hr => by
      obtain ⟨-, -, i, rfl⟩ := hr
      exact IntegralCharacterContinuity.isRep_mono hloc (Xa i).at'.1)
    (fun r hr σ hσ htw => by
      obtain ⟨-, -, i, rfl⟩ := hr
      refine hAut v hv V.S1 (Xa i) P ((m : ℤ) + j) σ (hblk i) hP ?_ hσ fun g hg => ?_
      · rw [abs_le] at hj ⊢
        constructor <;> omega
      · rw [htw g hg, TwistedRepresentationBox.coe_unit_zpow_Ql, IntegralCharacterContinuity.integralCharacter_val₂, IntegralCharacterContinuity.sQ_eq A.χ A.inv, inv_zpow', neg_neg])
    h1
  exact TorsionBoxTruncationReduction.torsionBoxOf_lower Bx L P E' (Nat.sub_le K a₃) h (by omega) ρ h2
end WeightedShifting
end
end
