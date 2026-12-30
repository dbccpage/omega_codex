import Gln.Results.Clauses.LFunctions.Growth.SelbergStatement
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicDefs
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Polynomial Matrix Filter Topology Complex ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (RP CP plE)
open LocalLanglandsTheory (Completes)

def IsChart {k : Fld} {F : Type} [Field F] (σ : k ≃+* F) (θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)) : Prop :=
  ∃ J : Qb ≃+* AlgebraicClosure F, (∀ a, J (algebraMap k _ a) = algebraMap F _ (σ a)) ∧ ∀ g z, θ g (J z) = J (g z)

structure Factors (F : Type) [Field F] [NumberField F] where
  linv : HeightOneSpectrum (𝓞 F) → ℂ → ℂ
  eps : HeightOneSpectrum (𝓞 F) → ℂ → ℂ
  hodge : (F →+* ℂ) → Multiset ℤ
  plus : RP F → ℕ
  minus : RP F → ℕ

variable {F : Type} [Field F] [NumberField F]

section
variable {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (D : Factors F) (w : ℤ)

def Factors.along {k : Fld} [NumberField k] (σ : k ≃+* F) : LocalFactors k where
  linv v := D.linv ((plE σ).symm v)
  eps v := D.eps ((plE σ).symm v)
  hodge τ := D.hodge (τ.comp σ.symm.toRingHom)
  plus v := D.plus ⟨v.1.comap σ.symm.toRingHom, v.2.comap _⟩
  minus v := D.minus ⟨v.1.comap σ.symm.toRingHom, v.2.comap _⟩

def Factors.lower (v : RP F) : Multiset ℤ := (D.hodge v.1.embedding).filter (2 * · < w)

def Factors.gamma (s : ℂ) : ℂ :=
  (∏ v : RP F, Gammaℝ (s - w / 2) ^ D.plus v * Gammaℝ (s - w / 2 + 1) ^ D.minus v * ((D.lower w v).map fun a : ℤ => Gammaℂ (s - a)).prod) *
    ∏ v : CP F, ((D.hodge v.1.embedding).map fun a : ℤ => Gammaℂ (s - (min a (w - a) : ℤ))).prod

def Factors.epsInf : ℂ :=
  (∏ v : RP F, I ^ D.minus v * ((D.lower w v).map fun a : ℤ => I ^ (w - 2 * a + 1)).prod) *
    ∏ v : CP F, ((D.hodge v.1.embedding).map fun a : ℤ => I ^ |w - 2 * a|).prod

def Factors.Symmetric : Prop := ∀ τ : F →+* ℂ, D.hodge (ComplexEmbedding.conjugate τ) = (D.hodge τ).map (w - ·)

def HasWeights (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (h : Multiset ℤ) : Prop :=
  ∃ (x : Module.Basis (Fin r) ℂ_[ℓ] (Fin r → ℂ_[ℓ])) (a : Fin r → ℤ), Finset.univ.val.map a = h ∧
    ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ s : Gal(AlgebraicClosure F/F), (∀ y, e (s y) = g (e y)) ∧ ∀ j,
      (ρ s).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ (fun i => UniformSpace.Completion.map g (x j i)) =
        (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val)⁻¹ ^ a j • x j

structure IsIntrinsic : Prop where
  away : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ Q : (PadicAlgCl ℓ)[X],
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
      FontaineMazurTheory.HasCharpolyOn (ρ g⁻¹).val (FontaineMazurTheory.fixedVectors ρ (𝔓.inertia Gal(AlgebraicClosure F/F))) Q) ∧
    ∀ s, D.linv v s = ((Q.map ι.toRingHom).roots.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod
  weights : ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, HasWeights ρ e (D.hodge (ι.toRingHom.comp (e.comp (algebraMap F _))))
  symm : D.Symmetric w
  middle : ∀ v : RP F, D.plus v + D.minus v = (D.hodge v.1.embedding).countP (2 * · = w)
  sign : ∀ (v : RP F) (e : AlgebraicClosure F →+* ℂ) (c : Gal(AlgebraicClosure F/F)), InfinitePlace.mk (e.comp (algebraMap F _)) = v.1 →
    ComplexEmbedding.IsConj e c →
    Module.finrank (PadicAlgCl ℓ) (Module.End.eigenspace (ρ c).val.mulVecLin ((-1) ^ (w / 2))) = D.plus v + (D.lower w v).card ∧
    Module.finrank (PadicAlgCl ℓ) (Module.End.eigenspace (ρ c).val.mulVecLin (-(-1) ^ (w / 2))) = D.minus v + (D.lower w v).card

def IsFiniteAlong {k : Fld} [NumberField k] (σ : k ≃+* F) (R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R (plE σ v) V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R (plE σ v) V →
    D.linv v = (V.map ι.toRingHom).InverseLFactor₂ ∧ D.eps v = WeilDeligneTheory.WeilDeligneRep₂.eps (WeilDeligneTheory.ptV k (plE σ v)) (V.map ι.toRingHom) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k (plE σ v)))

def IsSerreFactors : Prop :=
  IsIntrinsic ι ρ D w ∧ ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ, IsChart σ θ → IsFiniteAlong ι D σ (ρ.comp θ.toMonoidHom)

structure IsCompleted (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop where
  completes : ∃ μ : Multiset ℂ, (∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = D.gamma w (z + w / 2)) ∧
    Completes (fun v z => D.linv v (z + w / 2)) μ T C η fun z => Λ (z + w / 2)
  zeros : ∀ s, Λ s = 0 → s.re = (w + 1) / 2
  rootNumber : (∀ᶠ v in cofinite, D.eps v = 1) ∧ ∀ s, η * (C : ℂ) ^ ((w + 1 : ℂ) / 2 - s) = D.epsInf w * ∏ᶠ v, D.eps v s

def IsPure : Prop :=
  ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      ∀ α, (ρ g⁻¹).val.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ w

def IsTateMultiplicity (m : ℕ) : Prop := (Odd w → m = 0) ∧ ∀ j : ℤ, w = 2 * j → Occurs ρ (tateCharacter F ℓ j) m

def IsTwist (m : ℤ) (ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop := ∀ g, (ρ' g).val = tateCharacter F ℓ m g • (ρ g).val
end

structure IsAnalytic (L : HeightOneSpectrum (𝓞 F) → ℂ → ℂ) (m n : ℕ) : Prop where
  complete : ∀ μ C η Λ, Completes L μ (Multiset.replicate m 0) C η Λ →
    μ.card = n * Module.finrank ℚ F ∧ OrderLeOne Λ ∧ (0 < n → ∀ N : ℕ, BoundedInStrips fun s => s ^ N * Λ s)
  finite : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ OrderLeOne f ∧ RankinSelbergTheory.Poly f ∧ (∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v => (L v s)⁻¹) (f s / (s - 1) ^ m)) ∧ Lindelof fun s => f s / (s - 1) ^ m
  selberg : ∃ S : Selberg, (∀ s : ℂ, 1 < s.re → HasProd (fun v => (L v s)⁻¹) (LSeries S.a s)) ∧ S.m = m ∧ S.degree = n * Module.finrank ℚ F ∧ S.RiemannHypothesis ∧
    ∀ μ C η Λ, Completes L μ (Multiset.replicate m 0) C η Λ → C = S.conductor ∧ S.gamma = μ.map fun x => (1 / 2, x / 2)

variable {X : Scheme.{0}} (d : ℕ) (f : X ⟶ Spec (.of F))

def toModel {k : Fld} (σ : k ≃+* F) : X ⟶ Spec (.of k) := f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) {Y : Scheme.{0}} (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) : Prop :=
  IsVariety d f₀ ∧ ∃ (φ : Localization.AtPrime v.asIdeal →ₐ[𝓞 F] F) (p : X ⟶ Y), IsPullback p f f₀ (Spec.map (CommRingCat.ofHom φ.toRingHom))

def HasGoodReduction (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))), IsModelAt d f v f₀

def IsIntegralModel {Y : Scheme.{0}} {n : ℕ} (e : Y ⟶ Space (𝓞 F) n) : Prop :=
  IsClosedImmersion e ∧ ∃ p : X ⟶ Y, IsPullback p f (e ≫ Space.π (𝓞 F) n) (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F)))

structure IsWeilSystem (b : ℕ → ℕ) (P : ℕ → HeightOneSpectrum (𝓞 F) → ℤ[X]) : Prop where
  good : ∀ᶠ v in cofinite, HasGoodReduction d f v
  cohomology (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin (b i)) (PadicAlgCl ℓ), IsCohomology f i ρ
  independent (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : IsCohomology f i ρ →
    r = b i ∧ Continuous ρ ∧ ∀ v, HasGoodReduction d f v → (ℓ : 𝓞 F) ∉ v.asIdeal → Etale.HasPolynomial ρ v (P i v)
  above (i : ℕ) : 2 * d < i → b i = 0
  monic (i v) : HasGoodReduction d f v → (P i v).Monic ∧ (P i v).natDegree = b i
  pure (i v) : HasGoodReduction d f v → ∀ α ∈ (P i v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((i : ℝ) / 2)
  dual (i j v) : HasGoodReduction d f v → i + j = 2 * d → (P j v).aroots ℂ = ((P i v).aroots ℂ).map ((Ideal.absNorm v.asIdeal : ℂ) ^ d / ·)
  count (v) (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) : IsModelAt d f v f₀ →
    ∀ m, Counts d f₀ (IsLocalRing.residue _) (fun i => (P i v).aroots ℂ) m
  model : ∃ (Y : Scheme.{0}) (n : ℕ) (e : Y ⟶ Space (𝓞 F) n), IsIntegralModel f e
  trace (Y : Scheme.{0}) (n : ℕ) (e : Y ⟶ Space (𝓞 F) n) : IsIntegralModel f e → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
    ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card K = Ideal.absNorm v.asIdeal ^ m →
      (Nat.card (Points (e ≫ Space.π (𝓞 F) n) φ) : ℂ) = alternating d (fun i => (P i v).aroots ℂ) m ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (H : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (b i)) (PadicAlgCl ℓ)), (ℓ : 𝓞 F) ∉ v.asIdeal → (∀ i, IsCohomology f i (H i)) →
        ∀ (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
          (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
          (Nat.card (Points (e ≫ Space.π (𝓞 F) n) φ) : PadicAlgCl ℓ) = ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * (H i (g⁻¹ ^ m)).val.trace

end MainClauses.ArithmeticGeometry.Field
