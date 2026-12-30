import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
section

open ChangeOfWeight Filter NumberField IsLocalRing
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace TowerBoundStatements
def PowerSeriesEvalAtPrimePow : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) [IsDiscreteValuationRing (OE E)], FiniteDimensional ℚ_[l] E →
  Irreducible ϖ → ∀ k : ℕ, 0 < k →
  ∃ (g : PS E 2 →+* PowerSeries (OE E)) (ev : PowerSeries (OE E) →ₐ[OE E] OE E),
    Function.Surjective g ∧ RingHom.ker g = Ideal.span {MvPowerSeries.X 0 - (l : PS E 2) ^ k} ∧ ev PowerSeries.X = (l : OE E) ^ k ∧
    Classicality.CompleteLocalCoefficient (PowerSeries (OE E)) (PowerSeries.C ϖ) ∧ (∀ o, g (MvPowerSeries.C o) = PowerSeries.C o) ∧
    ∀ f : PowerSeries (OE E) →+* PS E 2, Classicality.IsFirstVariableInclusion f →
      g.comp f = (algebraMap (OE E) (PowerSeries (OE E))).comp (ev : PowerSeries (OE E) →+* OE E)
def FamilyTowerBounds : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : Classicality.PowerSeriesCellFamily Z o), Φ.Ok →
  ∃ D, Φ.𝒳t.HasBoundedCohomology (Y := Classicality.UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧ Φ.𝒳t.HasBoundedCohomology F.Pt IntegralDuality.InvariantDownwardFamily.all (Classicality.bdU L) D
end TowerBoundStatements
end FramedDeformation
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace WeightSpreadGap
open Classicality

theorem nilpotent_tensor₂ {A Δ : Type} [CommRing A] [Monoid Δ] {d : ℕ} (W : Δ →* Matrix (Fin d) (Fin d) A) (M : ProfiniteCoefficientModule A Δ) (I : Ideal A)
    (h : IsTopologicallyNilpotentOn I M) : IsTopologicallyNilpotentOn I (tensorWithMatrixAction W M) := by
  intro i
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, Submodule.smul_le.2 fun r hr v _ j _ => hk (Submodule.smul_mem_smul hr trivial)⟩

theorem natCast_le_pow_of_two_le (l : ℕ) (hl : 2 ≤ l) (k : ℕ) : (k : ℤ) ≤ (l : ℤ) ^ k := by
  have := Nat.lt_pow_self (n := k) (a := l) (by omega)
  exact_mod_cast this.le

theorem gap {Em : Type} [Fintype Em] {N : ℕ} (β η : Em → Fin N → ℤ) (P : Em → Prop) (hη : ∀ e, P e → StrictMono (η e))
    (l : ℕ) (hl : 2 ≤ l) (c : ℤ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ e, P e → ∀ i j : Fin N, i < j →
      β e i + (l : ℤ) ^ k * η e i + c ≤ β e j + (l : ℤ) ^ k * η e j := by
  let Bd : ℤ := ∑ e, ∑ i, |β e i|
  have hb : ∀ e i, |β e i| ≤ Bd := fun e i =>
    (Finset.single_le_sum (f := fun i => |β e i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun e => ∑ i, |β e i|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  refine ⟨(2 * Bd + c).toNat, fun k hk e he i j hij => ?_⟩
  have h1 : η e i + 1 ≤ η e j := hη e he hij
  have h2 : 2 * Bd + c ≤ (l : ℤ) ^ k := by
    have := natCast_le_pow_of_two_le l hl k
    have : ((2 * Bd + c).toNat : ℤ) ≤ k := by exact_mod_cast hk
    linarith [Int.self_le_toNat (2 * Bd + c)]
  have h3 := abs_le.1 (hb e i)
  have h4 := abs_le.1 (hb e j)
  have h5 : (l : ℤ) ^ k * (η e i + 1) ≤ (l : ℤ) ^ k * η e j := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith
end WeightSpreadGap
end FramedDeformation
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace FamilyTowerTensorMap
open Classicality
section
variable {A B O Δ : Type} [CommRing A] [CommRing B] [CommRing O] [Algebra O A] [Algebra O B] [Monoid Δ]
  (g : A →+* B) (M : ProfiniteCoefficientModule A Δ) (N : ProfiniteCoefficientModule B Δ) (e : M.X ≃+ N.X) (he : ∀ a v, e (a • v) = g a • e v) {d : ℕ}
  (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (M' : ProfiniteCoefficientModule B Δ)
  (g' : N.X →ₗ[B] (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X)

def fMap : M.X →ₗ[A] (tensorWithMatrixAction ((algebraMap O A).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M')).X where
  toFun v := g' (e v)
  map_add' a b := (congrArg g' (map_add e a b)).trans (map_add g' _ _)
  map_smul' a v := by rw [he, LinearMap.map_smul]; rfl

theorem fMap_apply (v : M.X) : fMap g M N e he W₀ M' g' v = g' (e v) := rfl

theorem fMap_act (hgA : ∀ o, g (algebraMap O A o) = algebraMap O B o) (hea : ∀ δ v, e (M.act δ v) = N.act δ (e v))
    (hg' : ∀ δ x, g' (N.act δ x) = ProfiniteCoefficientModule.act _ δ (g' x)) (δ : Δ) (x : M.X) :
    fMap g M N e he W₀ M' g' (M.act δ x) = ProfiniteCoefficientModule.act _ δ (fMap g M N e he W₀ M' g' x) := by
  rw [fMap_apply, fMap_apply, hea, hg']
  exact (ModuleScalarRestriction.tenP_resS_act g hgA W₀ M' δ _).symm

theorem fMap_F1 (heF : ∀ i v, v ∈ M.F i ↔ e v ∈ N.F i) (h : ∀ i, ∃ j, N.F j ≤ (ProfiniteCoefficientModule.F _ i).comap g') (i : ℕ) :
    ∃ i', M.F i' ≤ (ProfiniteCoefficientModule.F (tensorWithMatrixAction ((algebraMap O A).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M')) i).comap
      (fMap g M N e he W₀ M' g') := by
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, fun v hv => hj ((heF j v).1 hv)⟩

theorem fMap_F2 (heF : ∀ i v, v ∈ M.F i ↔ e v ∈ N.F i) (h : ∀ i, ∃ j, (ProfiniteCoefficientModule.F _ j).comap g' ≤ N.F i ⊔ LinearMap.ker g')
    (i : ℕ) : ∃ i', (ProfiniteCoefficientModule.F (tensorWithMatrixAction ((algebraMap O A).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M')) i').comap
      (fMap g M N e he W₀ M' g') ≤ M.F i ⊔ LinearMap.ker (fMap g M N e he W₀ M' g') := by
  obtain ⟨j, hj⟩ := h i
  refine ⟨j, fun v hv => ?_⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hj (show g' (e v) ∈ ProfiniteCoefficientModule.F _ j from hv))
  refine Submodule.mem_sup.2 ⟨e.symm y, (heF i _).2 (by rw [e.apply_symm_apply]; exact hy), e.symm z, ?_, ?_⟩
  · show g' (e (e.symm z)) = 0
    rw [e.apply_symm_apply]; exact hz
  · apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hyz]

theorem pow_smul_mem_range₂ (p c : ℕ) (h : ∀ y, ∃ x, g' x = (p : B) ^ c • y)
    (x : (tensorWithMatrixAction ((algebraMap O A).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M')).X) :
    (p : A) ^ c • x ∈ LinearMap.range (fMap g M N e he W₀ M' g') := by
  obtain ⟨x', hx'⟩ := h x
  refine ⟨e.symm x', ?_⟩
  rw [fMap_apply, e.apply_symm_apply, hx']
  funext i
  show _ = @HSMul.hSMul B M'.X M'.X _ (g ((p : A) ^ c)) (x i)
  rw [map_pow, map_natCast]
  rfl

theorem nilpotent_tensor_restrictScalars (I : Ideal A) (J : Ideal B) (hIJ : ∀ a ∈ I, g a ∈ J) (h : IsTopologicallyNilpotentOn J M') :
    IsTopologicallyNilpotentOn I (tensorWithMatrixAction ((algebraMap O A).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M')) :=
  ModuleScalarRestriction.nilpotent_of_semilinear g _ (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M') (AddMonoidHom.id _) (fun a v => rfl)
    (fun i v hv => hv) I J hIJ (WeightSpreadGap.nilpotent_tensor₂ _ M' J h)
end
end FamilyTowerTensorMap
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open AutomorphyLiftingStatement (Ql)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace TowerCohomologyEstimate
open Classicality

set_option maxHeartbeats 3000000 in
theorem key_of [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
    {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) (hTL : T.TowerLongExactSequence) (hTw : T.TwLaw) (hTO : T.TwOf) (hCo : T.Coef)
    (hIC : T.IntCl) (D k : ℕ) (hD1 : Φ.𝒳t.HasBoundedCohomology (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D)
    (hD2 : Φ.𝒳t.HasBoundedCohomology F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) D) (y : F.UnitaryPolynomialRing →+* Ql l) (hpy : (l : F.UnitaryPolynomialRing) ∉ RingHom.ker y)
    (hϖy : Φ.𝒳t.al (IxU Rank.r) (MvPowerSeries.C F.ϖ) ∉ RingHom.ker y)
    (hpe : ∃ (e' : ℕ) (x : PS E 2), (l : PS E 2) ^ e' = MvPowerSeries.C F.ϖ * x)
    (hϖm : (MvPowerSeries.C F.ϖ : PS E 2) ∈ maximalIdeal (PS E 2)) (v : (PS E 2)ˣ)
    (θ : F.UnitaryPolynomialRing) (hθ : θ = Φ.𝒳t.th (Sum.inl () : IxU Rank.r) (MvPowerSeries.C F.ϖ ^ Z.h * (v : PS E 2))) (g : PS E 2 →+* PowerSeries (OE E))
    (hmax : ∀ a ∈ maximalIdeal (PS E 2), g a ∈ maximalIdeal (PowerSeries (OE E)))
    (hgA : ∀ o, g (algebraMap (OE E) (PS E 2) o) = algebraMap (OE E) (PowerSeries (OE E)) o)
    (hgϖ : g (MvPowerSeries.C F.ϖ) = algebraMap (OE E) (PowerSeries (OE E)) F.ϖ) (M₁ : ProfiniteCoefficientModule (PowerSeries (OE E)) F.Pt.Δ)
    (e : (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k)).X ≃+ M₁.X) (he : ∀ b v, e (b • v) = g b • e v)
    (hea : ∀ δ v, e ((filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k)).act δ v) = M₁.act δ (e v))
    (heF : ∀ i v, v ∈ (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k)).F i ↔ e v ∈ M₁.F i)
    (hNM' : IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k)))
    {d : ℕ} (W₀ : F.Pt.Δ →* Matrix (Fin d) (Fin d) (OE E)) (M' : ProfiniteCoefficientModule (PowerSeries (OE E)) F.Pt.Δ)
    (g' : M₁.X →ₗ[PowerSeries (OE E)] (tensorWithMatrixAction ((algebraMap (OE E) (PowerSeries (OE E))).mapMatrix.toMonoidHom.comp W₀) M').X)
    (hg' : ∀ δ x, g' (M₁.act δ x) = ProfiniteCoefficientModule.act _ δ (g' x)) (hnil : IsTopologicallyNilpotentOn (maximalIdeal (PowerSeries (OE E))) M') (c : ℕ)
    (hc : ∀ x, ∃ x', g' x' = (l : PowerSeries (OE E)) ^ c • x) (hF1 : ∀ i, ∃ j, M₁.F j ≤ (ProfiniteCoefficientModule.F _ i).comap g')
    (hF2 : ∀ i, ∃ j, (ProfiniteCoefficientModule.F _ j).comap g' ≤ M₁.F i ⊔ LinearMap.ker g')
    (hT : ∀ δ, ∀ v ∈ LinearMap.ker g', M₁.act δ v ∈ LinearMap.ker g')
    (hSm : SmP F.Pt (Sum.inl ()) (algebraMap (OE E) (PowerSeries (OE E)) F.ϖ) (Z.h + 1) (filteredSubmodule₂ M₁ (LinearMap.ker g') hT)) :
    (IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
      (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone θ).L U (AutomorphicCohomology.middleDegree L + 1)) →
      IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
      (tensorWithMatrixAction ((algebraMap (OE E) (PS E 2)).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M'))).cone θ).L U
        (AutomorphicCohomology.middleDegree L + 1))) ∧
    (¬ ZeroAt (RingHom.ker y) (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L)
      (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone θ).lm U (AutomorphicCohomology.middleDegree L + 1))) →
      ¬ ZeroAt (RingHom.ker y) (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L)
        (tensorWithMatrixAction ((algebraMap (OE E) (PS E 2)).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M'))).cone θ).lm U
          (AutomorphicCohomology.middleDegree L + 1)))) := by
  have hI : Φ.𝒳t.I = maximalIdeal (PS E 2) := hΦ.ext.2.2
  have h := hIC hTL hTw hTO hCo (PS E 2) _ _ (IxU Rank.r) (UnitaryLines L) U _ Φ.𝒳t F.Pt (bdU L) D (Z.h + 1) Z.h
      c l (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))
      (tensorWithMatrixAction ((algebraMap (OE E) (PS E 2)).mapMatrix.toMonoidHom.comp W₀) (ModuleScalarRestriction.restrictScalarsAlong g M')) (Sum.inl ())
      (MvPowerSeries.C F.ϖ) v (FamilyTowerTensorMap.fMap g _ M₁ e he W₀ M' g')
      (FamilyTowerTensorMap.fMap_act g _ M₁ e he W₀ M' g' hgA hea hg') (RingHom.ker y) (AutomorphicCohomology.middleDegree L + 1)
      hD1 hD2 (Nat.lt_succ_self _) (hI ▸ hNM') (hI ▸ FamilyTowerTensorMap.nilpotent_tensor_restrictScalars g W₀ M' _ _ hmax hnil)
      (ModuleScalarRestriction.elementNilpotent_of_idealNilpotent _ _ _ hϖm hNM')
      (FamilyTowerTensorMap.fMap_F1 g _ M₁ e he W₀ M' g' heF hF1)
      (FamilyTowerTensorMap.fMap_F2 g _ M₁ e he W₀ M' g' heF hF2)
      (FamilyTowerTensorMap.pow_smul_mem_range₂ g _ M₁ e he W₀ M' g' l c hc)
      (ModuleScalarRestriction.simpleModule_tr F.Pt g _ M₁ e he hea heF _ _ (fun v => Iff.rfl) _ hT (Sum.inl ()) (MvPowerSeries.C F.ϖ) (Z.h + 1)
        (hgϖ ▸ hSm))
      (RingHom.ker_isPrime y) hpy hϖy hpe
  subst hθ
  with_reducible_and_instances exact h
end TowerCohomologyEstimate
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open AutomorphyLiftingStatement (Ql)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace InteriorCohomologyFromTowerBounds
open Classicality

set_option maxHeartbeats 3000000 in
theorem cls_of (hR : TowerBoundStatements.PowerSeriesEvalAtPrimePow) (hBd : TowerBoundStatements.FamilyTowerBounds) (hU : TwoVariableRingFacts.UFacts) : InteriorCohomologyKernel.Cls := by
  intro hTL hTw hTO hCo hClS hMA hMF hIC
  intro iR l iP E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hD
  have hx : ∃ D, Φ.𝒳t.HasBoundedCohomology (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧ Φ.𝒳t.HasBoundedCohomology F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) D :=
    @hBd iR l iP E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨D, hD1, hD2⟩ := hx
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨hM0, hηs, hsm, -⟩ := hD
  have hη : ∀ e, F.Lc.pl e = F.v₀ → StrictMono (wtU F.Lc.pl o Z.η 0 e) := fun e he => by
    rw [hηs e he]
    exact fun i j hij => mul_lt_mul_of_pos_left (hsm hij) (by exact_mod_cast hM0)
  have hgap := WeightSpreadGap.gap (Em := F.Lc.Emb) (N := 2 * Rank.r) (wtU F.Lc.pl o Z.β (Rank.r : ℤ)) (wtU F.Lc.pl o Z.η 0)
    (fun e => F.Lc.pl e = F.v₀) hη l hl2
    ((Z.h + 1 : ℕ) : ℤ)
  obtain ⟨k₁, hk₁⟩ := hgap
  refine ⟨max 1 k₁, fun k hk y hy hfin hz => ?_⟩
  have hk0 : 0 < k := lt_of_lt_of_le one_pos (le_of_max_le_left hk)
  obtain ⟨g, ev, hgs, hgk, hev, hgood, hgC, hgf⟩ := hR l E F.ϖ hF.fd hF.coefficientConditions.irr k hk0
  obtain ⟨-, -, _, _, -, ⟨el, wl, hel, hel0⟩, halg, hϖm, -, -, -, hu1, -, hgoodA, -, -, -, -, -, -, -, -, hfx⟩ :=
    hU l E F.ϖ hF.fd hF.coefficientConditions.irr
  have hevC : ∀ o, ev (PowerSeries.C o) = o := fun o => by simpa using ev.commutes o
  have hAC : ∀ o, algebraMap (OE E) (PowerSeries (OE E)) o = PowerSeries.C o := fun o => by simp
  have hGB : CompleteLocalCoefficient (PowerSeries (OE E))
      (((algebraMap (OE E) (PowerSeries (OE E))).comp (ev : PowerSeries (OE E) →+* OE E)) (PowerSeries.C F.ϖ)) := by
    rw [RingHom.comp_apply]
    erw [hevC]
    rw [hAC]
    exact hgood
  obtain ⟨⟨M₁, hM₁⟩, -, hMn, -, -, -⟩ := hMA (PowerSeries (OE E)) (PowerSeries (OE E)) F.Pt.Δ (F.Lc.MonomialExponent (2 * Rank.r))
    (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C Φ.𝔞 ((algebraMap (OE E) (PowerSeries (OE E))).comp (ev : PowerSeries (OE E) →+* OE E)) hGB
  have hGA : CompleteLocalCoefficient (PS E 2) ((Φ.f : PowerSeries (OE E) →+* PS E 2) (PowerSeries.C F.ϖ)) := by
    rw [(hfx _ hΦ.x0).1]; exact hgoodA
  obtain ⟨-, -, -, -, -, hlast⟩ := hMA (PowerSeries (OE E)) (PS E 2) F.Pt.Δ (F.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg
    Z.C Φ.𝔞 (Φ.f : PowerSeries (OE E) →+* PS E 2) hGA
  obtain ⟨e, he, hea, heF⟩ := hlast (MvPowerSeries.X 0 - (l : PS E 2) ^ k) (PowerSeries (OE E)) g Φ.Mt M₁ hgs hgk hΦ.mt
    (by rw [hgf _ hΦ.x0]; exact hM₁)
  have hlk : ((l : ℤ) * ((l ^ (k - 1) : ℕ) : ℤ)) = (l : ℤ) ^ k := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hevX : ev PowerSeries.X = (l : OE E) * ((l ^ (k - 1) : ℕ) : OE E) := by
    rw [hev]; push_cast; rw [← pow_succ']; congr 1; omega
  have hGB'' : CompleteLocalCoefficient (PowerSeries (OE E)) (algebraMap (OE E) (PowerSeries (OE E)) F.ϖ) := by rw [hAC]; exact hgood
  have hanti : ∀ w, StrictAnti (exU F.v₀ (Sum.inl () : IxU Rank.r) w) := fun w a b hab => by
    have : a.val < b.val := hab
    show (2 * (Rank.r : ℤ) - 1 - (b.val : ℤ)) < 2 * Rank.r - 1 - a.val
    omega
  have hgap' : ∀ e, F.Lc.pl e = F.v₀ → ∀ i j : Fin (2 * Rank.r), i < j →
      (wtU F.Lc.pl o Z.β Rank.r e i + (l : ℤ) * ((l ^ (k - 1) : ℕ) : ℤ) * wtU F.Lc.pl o Z.η 0 e i) + ((Z.h + 1 : ℕ) : ℤ) ≤
        wtU F.Lc.pl o Z.β Rank.r e j + (l : ℤ) * ((l ^ (k - 1) : ℕ) : ℤ) * wtU F.Lc.pl o Z.η 0 e j := fun e he i j hij => by
    rw [hlk]; exact hk₁ k (le_of_max_le_right hk) e he i j hij
  have hcl := fun ιc : E →+* ℂ => hClS l (OE E) E F.ϖ F.Lc hF.coefficientConditions (2 * Rank.r) Z.C _ (IxU Rank.r) F.Pt
    (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0) Φ.𝔞 (PowerSeries (OE E)) ev (l ^ (k - 1)) (Z.h + 1) F.v₀ ιc (Sum.inl ())
    (exU F.v₀ (Sum.inl ())) M₁ hF.kt.1 hF.kt.2 hΦ.pts hevX hGB'' hM₁ (hF.tt _) hanti hgap'
  choose d W W₀ M' g' hg' hcl using hcl
  haveI := IsLocalHom.of_surjective g hgs
  have hmax : ∀ a ∈ maximalIdeal (PS E 2), g a ∈ maximalIdeal (PowerSeries (OE E)) := fun a ha =>
    (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 ha (isUnit_of_map_unit g a hu)
  have hgA : ∀ o, g (algebraMap (OE E) (PS E 2) o) = algebraMap (OE E) (PowerSeries (OE E)) o := fun o => by
    rw [halg, hgC, hAC]
  have hNM' : IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k)) :=
    ModuleScalarRestriction.nilpotent_of_semilinear g _ M₁ e.toAddMonoidHom he (fun i v h => (heF i v).2 h) _ _ hmax (hMn Set.univ M₁ hM₁).1
  have hu : IsUnit (MvPowerSeries.C (algebraMap ℤ_[l] (OE E) (Φ.ε (.inl ())) * ((Z.u₀ * Φ.c₀ : (OE E)ˣ) : OE E)) *
      (1 + MvPowerSeries.X 1) : PS E 2) :=
    (((Φ.ε _).isUnit.map (algebraMap ℤ_[l] (OE E))).mul (Units.isUnit _)).map _ |>.mul hu1
  have huB : Φ.uB = MvPowerSeries.C F.ϖ ^ Z.h * (hu.unit : PS E 2) := by
    rw [IsUnit.unit_spec]
    simp only [PowerSeriesCellFamily.uB, PowerSeriesCellFamily.ut, map_mul, map_pow]
    ring
  have hϖ0 : ((F.ϖ : OE E) : Ql l) ≠ 0 := fun h => hF.coefficientConditions.irr.ne_zero (by exact_mod_cast h)
  have hpe : ∃ (e' : ℕ) (x : PS E 2), (l : PS E 2) ^ e' = MvPowerSeries.C F.ϖ * x :=
    ⟨1, MvPowerSeries.C (F.ϖ ^ (el - 1) * (wl : OE E)), by
      rw [pow_one, ← map_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hel0, ← hel]; exact (map_natCast _ l).symm⟩
  have hpy : (l : F.UnitaryPolynomialRing) ∉ RingHom.ker y := fun h => by
    rw [RingHom.mem_ker, map_natCast] at h; exact (Nat.cast_ne_zero.2 (by omega : l ≠ 0)) h
  have hϖy : Φ.𝒳t.al (IxU Rank.r) (MvPowerSeries.C F.ϖ) ∉ RingHom.ker y := fun h => hϖ0 (by
    have := hy.con F.ϖ; rw [RingHom.comp_apply] at this; rw [← this]; exact RingHom.mem_ker.1 h)
  have hgϖ : g (MvPowerSeries.C F.ϖ) = algebraMap (OE E) (PowerSeries (OE E)) F.ϖ := by rw [hgC, hAC]
  have key := fun ιc => TowerCohomologyEstimate.key_of Φ hΦ hTL hTw hTO hCo hIC D k hD1 hD2 y hpy hϖy hpe hϖm hu.unit Φ.θU (congrArg (Φ.𝒳t.th (Sum.inl () : IxU Rank.r)) huB) g hmax hgA hgϖ M₁ e he
    hea heF hNM' (W₀ ιc) (M' ιc) (g' ιc) (hg' ιc) (hcl ιc).2.2.2.1 _ (hcl ιc).2.2.2.2.2.2.1.choose_spec
    (hcl ιc).2.2.2.2.2.2.2.1 (hcl ιc).2.2.2.2.2.2.2.2.1
    (fun δ v hv => by rw [LinearMap.mem_ker, hg' ιc, LinearMap.mem_ker.1 hv, map_zero]) (hcl ιc).2.2.2.2.2.2.2.2.2
  have hμ : ∀ e i, wtU F.Lc.pl o Z.β Rank.r e i + (l : ℤ) * ((l ^ (k - 1) : ℕ) : ℤ) * wtU F.Lc.pl o Z.η 0 e i =
      InteriorCohomologyKernel.muK Z o k e i := fun e i => by
    unfold InteriorCohomologyKernel.muK; rw [hlk]
  have hμf : (fun e i => wtU F.Lc.pl o Z.β Rank.r e i + (l : ℤ) * ((l ^ (k - 1) : ℕ) : ℤ) * wtU F.Lc.pl o Z.η 0 e i) =
      InteriorCohomologyKernel.muK Z o k := funext fun e => funext fun i => hμ e i
  have hAlg : ∀ ιc, IsAlgW ιc F.v₀ (InteriorCohomologyKernel.muK Z o k) (W ιc) := fun ιc => hμf ▸ (hcl ιc).1
  have hK : ∀ ιc (v : (ModuleScalarRestriction.restrictScalarsAlong g (M' ιc)).X), InteriorCohomologyKernel.sK E k • v = 0 := fun ιc v => by
    have h0 : InteriorCohomologyKernel.sK E k ∈ RingHom.ker g := by rw [hgk]; exact Ideal.subset_span (Set.mem_singleton _)
    show @HSMul.hSMul _ (M' ιc).X (M' ιc).X _ (g (InteriorCohomologyKernel.sK E k)) v = 0
    rw [RingHom.mem_ker.1 h0]
    exact zero_smul _ _
  unfold InteriorCohomologyKernel.IsClassicalModuleAt
  intro ιc
  have hW := (hcl ιc).2.1
  simp only [hμ] at hW
  refine ⟨d ιc, W ιc, W₀ ιc, ModuleScalarRestriction.restrictScalarsAlong g (M' ιc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_reducible_and_instances exact hAlg ιc
  · with_reducible_and_instances exact hW
  · exact fun δ hδ => LinearMap.ext fun v => LinearMap.congr_fun ((hcl ιc).2.2.1 δ hδ) v
  · exact ModuleScalarRestriction.nilpotent_of_semilinear g (ModuleScalarRestriction.restrictScalarsAlong g (M' ιc)) (M' ιc) (AddMonoidHom.id _) (fun a v => rfl) (fun i v h => h) _ _ hmax
      (hcl ιc).2.2.2.1
  · exact (hcl ιc).2.2.2.2.1
  · exact (hcl ιc).2.2.2.2.2.1
  · exact hK ιc
  · intro V
    with_reducible_and_instances exact ⟨(key ιc).1 hfin, (key ιc).2 hz⟩
end InteriorCohomologyFromTowerBounds
end FramedDeformation
end
end
section

open IsLocalRing

noncomputable section
namespace FramedDeformation
namespace PowerSeriesHausdorffQuotient

variable {A : Type} [CommRing A]

theorem map_powerSeries_C_eq_C {h : ℕ} {f : PowerSeries A →+* MvPowerSeries (Fin (h + 1)) A} (hf : Classicality.IsFirstVariableInclusion f) (a : A) :
    f (PowerSeries.C a) = MvPowerSeries.C a := by
  ext d
  rw [hf, MvPowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases h1 : d = Finsupp.single 0 (d 0)
  · rw [if_pos h1]
    by_cases h2 : d 0 = 0
    · have : d = 0 := by rw [h1, h2, Finsupp.single_zero]
      simp [h2, this]
    · have : d ≠ 0 := fun e => h2 (by simp [e])
      simp [h2, this]
  · have : d ≠ 0 := fun e => h1 (by simp [e])
    rw [if_neg h1]
    simp [this]

theorem map_powerSeries_X_eq_X_zero {h : ℕ} {f : PowerSeries A →+* MvPowerSeries (Fin (h + 1)) A} (hf : Classicality.IsFirstVariableInclusion f) :
    f PowerSeries.X = MvPowerSeries.X 0 := by
  ext d
  rw [hf, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
  by_cases h1 : d = Finsupp.single 0 (d 0)
  · rw [if_pos h1]
    by_cases h2 : d 0 = 1
    · have : d = Finsupp.single 0 1 := by rw [h1, h2]
      simp [h2, this]
    · have : d ≠ Finsupp.single 0 1 := fun e => h2 (by simp [e])
      simp [h2, this]
  · have : d ≠ Finsupp.single 0 1 := fun e => h1 (by rw [e]; simp)
    rw [if_neg h1]
    simp [this]

theorem haus_quot {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (J : Ideal R) :
    IsHausdorff ((maximalIdeal R).map (Ideal.Quotient.mk J)) (R ⧸ J) := by
  have hQ : IsHausdorff (maximalIdeal R) (R ⧸ J) := inferInstance
  refine ⟨fun x hx => hQ.haus x fun n => ?_⟩
  have h := hx n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow] at h
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
  rw [SModEq.zero]
  have e : Ideal.Quotient.mk J a = a • (1 : R ⧸ J) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [e]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

end PowerSeriesHausdorffQuotient
end FramedDeformation
end
end
section

open IsLocalRing LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace PowerSeriesQuotientRing

theorem powerSeriesEvalAtPrimePow₂ : TowerBoundStatements.PowerSeriesEvalAtPrimePow := by
  intro l _ E ϖ _ fd hϖ k hk
  have := fd
  have : IsNoetherianRing (OE E) := noethO fd
  have : IsAdicComplete (maximalIdeal (OE E)) (OE E) := complO' fd
  have : Finite (ResidueField (OE E)) := TameTaylorWilesSystems.Fr.fin_res E
  have hcP : IsAdicComplete (maximalIdeal (PowerSeries (OE E))) (PowerSeries (OE E)) := Ultrapatching.complete_ps
  have hc2 : IsAdicComplete (maximalIdeal (PS E 2)) (PS E 2) := Ultrapatching.complete_ps
  have hl : (l : OE E) ∈ maximalIdeal (OE E) := mem_lam.2 norm_natCast_coefficientRing_lt_one
  have hlk : (l : OE E) ^ k ∈ maximalIdeal (OE E) := Ideal.pow_mem_of_mem _ hl k hk
  have hmP : ∀ F : PowerSeries (OE E), F ∈ maximalIdeal (PowerSeries (OE E)) ↔
      PowerSeries.constantCoeff F ∈ maximalIdeal (OE E) := fun F => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  have hm2 : ∀ F : PS E 2, F ∈ maximalIdeal (PS E 2) ↔ MvPowerSeries.constantCoeff F ∈ maximalIdeal (OE E) := fun F => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  obtain ⟨e0, he0C, he0X⟩ := Ultrapatching.exists_lift (σ := Unit) (A := OE E) (maximalIdeal (OE E)) (RingHom.id _)
    (fun _ => (l : OE E) ^ k) (fun _ => hlk)
  let ev : PowerSeries (OE E) →ₐ[OE E] OE E := { e0 with commutes' := fun o => he0C o }
  have hx : ∀ i, (![PowerSeries.C ((l : OE E) ^ k), PowerSeries.X] : Fin 2 → PowerSeries (OE E)) i ∈
      maximalIdeal (PowerSeries (OE E)) := by
    intro i
    fin_cases i
    · simpa [hmP] using hlk
    · simp [hmP]
  obtain ⟨g0, hg0C, hg0X⟩ := Ultrapatching.exists_lift (σ := Fin 2) (A := OE E) (B := PowerSeries (OE E)) (maximalIdeal _)
    PowerSeries.C _ hx
  obtain ⟨s0, hs0C, hs0X⟩ := Ultrapatching.exists_lift (σ := Unit) (A := OE E) (B := PS E 2) (maximalIdeal _) MvPowerSeries.C
    (fun _ => MvPowerSeries.X 1) (fun _ => by simp [hm2])
  have hgs : g0.comp s0 = RingHom.id _ := Ultrapatching.ringHom_ext_of_hausdorff (σ := Unit) (maximalIdeal (PowerSeries (OE E)))
    (fun a => by rw [RingHom.comp_apply, hs0C, hg0C]; rfl) (fun _ => by rw [RingHom.comp_apply, hs0X, hg0X]; rfl)
    (fun _ => by rw [RingHom.comp_apply, hs0X, hg0X]; exact hx 1)
  set J : Ideal (PS E 2) := Ideal.span {MvPowerSeries.X 0 - (l : PS E 2) ^ k} with hJ
  have := PowerSeriesHausdorffQuotient.haus_quot J
  have hlk2 : (MvPowerSeries.C ((l : OE E) ^ k) : PS E 2) = (l : PS E 2) ^ k := by simp
  have hπ : Ideal.Quotient.mk J = (Ideal.Quotient.mk J).comp (s0.comp g0) :=
    Ultrapatching.ringHom_ext_of_hausdorff (σ := Fin 2) ((maximalIdeal (PS E 2)).map (Ideal.Quotient.mk J))
      (fun a => by simp only [RingHom.comp_apply, hg0C]; exact congrArg _ (hs0C a).symm)
      (fun i => by
        fin_cases i
        · simp only [RingHom.comp_apply, hg0X]
          change _ = Ideal.Quotient.mk J (s0 (MvPowerSeries.C ((l : OE E) ^ k)))
          rw [hs0C, hlk2]
          exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
        · simp only [RingHom.comp_apply, hg0X]
          exact congrArg _ (hs0X ()).symm)
      (fun i => Ideal.mem_map_of_mem _ ((hm2 _).2 (by simp)))
  refine ⟨g0, ev, fun y => ⟨s0 y, RingHom.congr_fun hgs y⟩, ?_, he0X (), ?_, hg0C, ?_⟩
  · apply le_antisymm
    · intro F hF
      have h1 := RingHom.congr_fun hπ F
      rw [RingHom.comp_apply, RingHom.comp_apply, (RingHom.mem_ker).1 hF, map_zero, map_zero] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.1 h1
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, map_natCast,
        hg0X]
      change PowerSeries.C ((l : OE E) ^ k) - _ = 0
      simp
  · exact ⟨inferInstance, hcP, Ultrapatching.finite_residue_ps, (hmP _).2 (by simpa using hϖ.not_isUnit),
      mem_nonZeroDivisors_of_ne_zero (fun e => hϖ.ne_zero (by simpa using congrArg PowerSeries.constantCoeff e))⟩
  · intro f hf
    refine Ultrapatching.ringHom_ext_of_hausdorff (σ := Unit) (maximalIdeal (PowerSeries (OE E))) (fun a => ?_) (fun _ => ?_)
      (fun _ => ?_)
    · change g0 (f (PowerSeries.C a)) = algebraMap _ _ (e0 (MvPowerSeries.C a))
      rw [PowerSeriesHausdorffQuotient.map_powerSeries_C_eq_C hf, hg0C, he0C]
      rfl
    · change g0 (f PowerSeries.X) = algebraMap _ _ (e0 (MvPowerSeries.X ()))
      rw [PowerSeriesHausdorffQuotient.map_powerSeries_X_eq_X_zero hf, hg0X, he0X]
      rfl
    · change g0 (f PowerSeries.X) ∈ _
      rw [PowerSeriesHausdorffQuotient.map_powerSeries_X_eq_X_zero hf, hg0X]
      exact hx 0

end PowerSeriesQuotientRing
end FramedDeformation
end
end
section

theorem FramedDeformation.TowerBoundStatements.powerSeriesEvalAtPrimePow_holds : FramedDeformation.TowerBoundStatements.PowerSeriesEvalAtPrimePow := FramedDeformation.PowerSeriesQuotientRing.powerSeriesEvalAtPrimePow₂

end
