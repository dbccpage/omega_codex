import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Matrix Filter Complex
open scoped Classical

noncomputable section

namespace MainClauses.ArithmeticGeometry

structure LocalFactors (F : CharactersWithLocalConditions.Fld) [NumberField F] where
  linv : HeightOneSpectrum (𝓞 F) → ℂ → ℂ
  eps : HeightOneSpectrum (𝓞 F) → ℂ → ℂ
  hodge : (F →+* ℂ) → Multiset ℤ
  plus : AutomorphicRepresentationsGL.RP F → ℕ
  minus : AutomorphicRepresentationsGL.RP F → ℕ

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
  (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (D : LocalFactors F) (w : ℤ)

def LocalFactors.lower (v : AutomorphicRepresentationsGL.RP F) : Multiset ℤ := (D.hodge v.1.embedding).filter (2 * · < w)

def LocalFactors.gamma (s : ℂ) : ℂ :=
  (∏ v : AutomorphicRepresentationsGL.RP F, Gammaℝ (s - w / 2) ^ D.plus v * Gammaℝ (s - w / 2 + 1) ^ D.minus v * ((D.lower w v).map fun a : ℤ => Gammaℂ (s - a)).prod) *
    ∏ v : AutomorphicRepresentationsGL.CP F, ((D.hodge v.1.embedding).map fun a : ℤ => Gammaℂ (s - (min a (w - a) : ℤ))).prod

def LocalFactors.epsInf : ℂ :=
  (∏ v : AutomorphicRepresentationsGL.RP F, I ^ D.minus v * ((D.lower w v).map fun a : ℤ => I ^ (w - 2 * a + 1)).prod) *
    ∏ v : AutomorphicRepresentationsGL.CP F, ((D.hodge v.1.embedding).map fun a : ℤ => I ^ |w - 2 * a|).prod

structure IsSerreFactors : Prop where
  finite : ∀ v : HeightOneSpectrum (𝓞 F), (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V →
    D.linv v = (V.map σ.toRingHom).InverseLFactor₂ ∧ D.eps v = WeilDeligneTheory.WeilDeligneRep₂.eps (WeilDeligneTheory.ptV F v) (V.map σ.toRingHom) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV F v))
  away : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ Q : (PadicAlgCl ℓ)[X],
    (∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
      FontaineMazurTheory.HasCharpolyOn (R g⁻¹).val (FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F))) Q) ∧
    ∀ s, D.linv v s = ((Q.map σ.toRingHom).roots.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod
  weights : ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e (D.hodge (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))))
  symm : ∀ τ : F →+* ℂ, D.hodge (ComplexEmbedding.conjugate τ) = (D.hodge τ).map (w - ·)
  middle : ∀ v : AutomorphicRepresentationsGL.RP F, D.plus v + D.minus v = (D.hodge v.1.embedding).countP (2 * · = w)
  sign : ∀ (v : AutomorphicRepresentationsGL.RP F) (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v.1 →
    ComplexEmbedding.IsConj e c →
    Module.finrank (PadicAlgCl ℓ) (Module.End.eigenspace (R c).val.mulVecLin ((-1) ^ (w / 2))) = D.plus v + (D.lower w v).card ∧
    Module.finrank (PadicAlgCl ℓ) (Module.End.eigenspace (R c).val.mulVecLin (-(-1) ^ (w / 2))) = D.minus v + (D.lower w v).card

structure IsCompleted (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop where
  completes : ∃ μ : Multiset ℂ, (∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = D.gamma w (z + w / 2)) ∧
    LocalLanglandsTheory.Completes (fun v z => D.linv v (z + w / 2)) μ T C η fun z => Λ (z + w / 2)
  zeros : ∀ s, Λ s = 0 → s.re = (w + 1) / 2
  rootNumber : (∀ᶠ v in cofinite, D.eps v = 1) ∧ ∀ s, η * (C : ℂ) ^ ((w + 1 : ℂ) / 2 - s) = D.epsInf w * ∏ᶠ v, D.eps v s

def HasSerreLFunction : Prop :=
  (∃! D, IsSerreFactors σ R D w) ∧ ∀ D, IsSerreFactors σ R D w → ∃ T C η Λ, IsCompleted D w T C η Λ

def LocalConstantsAreDeligne : Prop :=
  WeilDeligneTheory.IsEps WeilDeligneTheory.deligneEpsilon ∧ ∀ x : WeilDeligneTheory.Pt, WeilDeligneTheory.IsPhiL x (WeilDeligneTheory.localArtinMap₂ x) ∧
    (∀ (u : x.W) (g : x.D), (g : CharactersWithLocalConditions.G) = u → WeilDeligneTheory.localArtinMap₂ x (WeilDeligneTheory.weilReciprocityMap x u) = (WeilDeligneTheory.toAb g)⁻¹) ∧ WeilDeligneTheory.IsStd x (WeilDeligneTheory.psi x) ∧ WeilDeligneTheory.GoodPsi x (WeilDeligneTheory.psi x) ∧
    (WeilDeligneTheory.sd x (WeilDeligneTheory.psi x)).IsAddHaarMeasure ∧ (WeilDeligneTheory.sd x (WeilDeligneTheory.psi x)).real x.O = (x.q : ℝ) ^ (-(WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) : ℝ) / 2) ∧
    CharactersWithLocalConditions.IsFrob x.k x.P (WeilDeligneTheory.Phi x.k x.P)⁻¹ ∧ ∀ u : x.W, WeilDeligneTheory.IsDeg x.k x.P u (WeilDeligneTheory.deg x.k x.P u)

def SerreFactorsOfExact : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (A : AutomorphicTensorProduct.Isob F) (w : ℤ), IsExact σ R A (fun _ => w) → HasSerreLFunction σ R w

def SerreFactorsAreAutomorphic : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (A : AutomorphicTensorProduct.Isob F) (w : ℤ), IsExact σ R A (fun _ => w) → ∀ D, IsSerreFactors σ R D w → D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A ∧
    ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (R₁ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ₁)),
      IsExact σ₁ R₁ A (fun _ => w) → IsSerreFactors σ₁ R₁ D w

def SerreFactors : Prop :=
  LocalConstantsAreDeligne ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), 0 < r → ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric ρ →
    (∃! w : ℤ, HasSerreLFunction σ (ρ.comp i.autCongr.toMonoidHom) w) ∧
    ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ), ∃ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁),
      ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric ρ₁ ∧ ∀ D w, IsSerreFactors σ (ρ.comp i.autCongr.toMonoidHom) D w →
        IsSerreFactors σ₁ (ρ₁.comp i.autCongr.toMonoidHom) D w

end MainClauses.ArithmeticGeometry
