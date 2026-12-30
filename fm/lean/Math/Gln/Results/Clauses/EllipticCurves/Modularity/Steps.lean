import Gln.Results.Clauses.EllipticCurves.Modularity.Statement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeil
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

def IsDualTate {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] (W : WeierstrassCurve k) (H : PureGeometricRepresentations.Rep k ℓ 2) : Prop :=
  ∃ e, ∃ ρ : CharactersWithLocalConditions.G → GL (Fin 2) ℤ_[ℓ], EllipticTateModule.Tate k (W.map (algebraMap k CharactersWithLocalConditions.Qb)) e ρ ∧
    ∀ g, (H g).val = ((ρ (g.restrictScalars ℚ))⁻¹.val.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).transpose

def St_bridge : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ρ,
  IsTateRep (ℓ := ℓ) W ρ → IsDualTate W ((cohomology ρ).comp c.autCongr.toMonoidHom)
def St_away : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic],
  (∀ (e : k →+* ℂ) α, HasComplexMultiplier (W.map e) α → ∀ v, TotallyRealModularity.IsJIntegralAt₂ W v) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (H : PureGeometricRepresentations.Rep k ℓ 2) (v : HeightOneSpectrum (𝓞 k)), Continuous H → (ℓ : 𝓞 k) ∉ v.asIdeal →
    (∃ V, WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (matrixOf H) V) ∧ ∀ R : PureGeometricRepresentations.Rep k ℓ 2, IsDualTate W H → TotallyRealModularity.IsJIntegralAt₂ W v → PureGeometricRepresentations.IsImage R H → (∀ g, (R g).val.charpoly = (H g).val.charpoly) →
      ∀ V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) 2, WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (matrixOf H) V → WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (matrixOf R) V' →
        (V.map σ.toRingHom).par = (V'.map σ.toRingHom).par
def St_bad : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (H : PureGeometricRepresentations.Rep k ℓ 2)
  (v : HeightOneSpectrum (𝓞 k)) (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) 2), IsDualTate W H → (ℓ : 𝓞 k) ∉ v.asIdeal → ¬TotallyRealModularity.Good W v →
    WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (matrixOf H) V → ¬ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V ∧ (∀ s, (V.map σ.toRingHom).InverseLFactor₂ s = 1 - TotallyRealModularity.badReductionCoefficient W v * (TotallyRealModularity.q v : ℂ) ^ (-s)) ∧
    ((TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) → V.N ≠ 0 ∧ ∀ g : (WeilDeligneTheory.ptV k v).W, g.val ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P → V.ρ g = 1) ∧
    ((TotallyRealModularity.minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) → (V.map σ.toRingHom).inv = ⊥)
def St_conductor : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
  (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) 2) (a : ℕ), IsArtinExponent (V.map σ.toRingHom) a →
    ((∀ g : (WeilDeligneTheory.ptV k v).W, g.val ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P → V.ρ g = 1) → (V.N = 0 → a = 0) ∧ (V.N ≠ 0 → a = 1)) ∧
    ∀ (W : WeierstrassCurve k) [W.IsElliptic] (H : PureGeometricRepresentations.Rep k ℓ 2), IsDualTate W H → ℓ ≠ 2 → (ℓ : 𝓞 k) ∉ v.asIdeal → WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (matrixOf H) V →
      (V.map σ.toRingHom).inv = ⊥ → ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsGalois k L] (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver v.asIdeal →
        Nat.card (TotallyRealModularity.torFix W L ℓ ∅) = ℓ ^ 2 → (a : ℚ) = 2 + TotallyRealModularity.swanConductorOfTorsionPoints W L P ℓ
def St_hodge : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : PureGeometricRepresentations.Rep k ℓ 2)
  (A : AutomorphicTensorProduct.Isob k), IsExact σ R A (fun _ => 1) →
    (∀ᶠ v in cofinite, (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicTensorProduct.satI A v = (X ^ 2 - C (TotallyRealModularity.a W v) * X + C (TotallyRealModularity.q v : ℤ)).aroots ℂ) →
    (∀ τ, Factor.hodge A 1 τ = {0, 1}) ∧ (¬GeneralLinearForms.MainStatements₂.Elliptic.HasField W → A.card = 1)
def St_series : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
  (∀ v, (TotallyRealModularity.Good W v → IsGood W v ∧ factor W v = 1 - C (TotallyRealModularity.a W v) * X + C (TotallyRealModularity.q v : ℤ) * X ^ 2) ∧ (¬TotallyRealModularity.Good W v → factor W v = 1 - C (TotallyRealModularity.badReductionCoefficient W v) * X)) ∧
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v => (aeval ((TotallyRealModularity.q v : ℂ) ^ (-s)) (factor W v))⁻¹) (W.LSeries s)
def St_rational : Prop := Modularity → OverRationals

end MainClauses.ArithmeticGeometry.Elliptic
