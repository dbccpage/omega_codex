import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.Invariants
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriSelfPatching
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def HasIwahoriEigenvector₂ {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin m)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ)
    (u : ℕ → Ql l) : Prop := ∃ y ∈ TameTaylorWilesSystems.Iso (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1, y ≠ 0 ∧ ∀ j ≤ m, u j ≠ 0 ∧
  TameTaylorWilesSystems.hkR (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y = ι (u j) • y
def aU {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) (u : ℕ → Ql l) (i : Fin m) : Ql l :=
  (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i
def IsUnipotentOnInertia (K : Fld) (P : Ideal Zb) (r : Rep m (Ql l)) : Prop := ∀ s ∈ Ine P ⊓ Gal K, ((r s).val - 1) ^ m = 0
def EichlerShimuraRelationAt (r : Rep m (Ql l)) (φ : G) (a : Fin m → Ql l) : Prop :=
  ∀ x, (r φ⁻¹).val.charpoly.IsRoot x → ∃ i, x = a i
def EichlerShimuraAllForms (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) : Prop :=
  ∀ (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l),
    IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf m) r → Irr (Gal K) (gen r) → TameTaylorWilesSystems.Ov w P → Spl K P → (l : Zb) ∉ P → TameTaylorWilesSystems.Unif ϖ →
    HasIwahoriEigenvector₂ ι π w ϖ u → IsUnipotentOnInertia K P (gen r) ∧ ∀ φ ∈ loc K P, TameTaylorWilesSystems.rc w P φ⁻¹ = ϖ → EichlerShimuraRelationAt (gen r) φ (aU w u)
structure Ready (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ) (π : Cusp K (Fin m))
    (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)) : Prop where
  seed : Seed False K ι wt π r
  pairingCondition : ∃ (c : G) (X : GL (Fin m) (Ol l)), GreenbergWilesCohomology.Conj c ∧ IsSymmetricPerfectPairing K c r X
  big : Submodule.span (Ql l) ((fun h => (gen r h).val) '' RegularSemisimpleElements K r) = ⊤
  ell : l ∈ B
  off : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π P ∧ Unram K P r
  spl : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K P
  inv : ∀ P ∈ U, ∀ g ∈ Gal (kp K), g • P ∈ U
  iwahoriPlaces : ∀ P ∈ U, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P ∧ HasIwahoriFixedVector π P
  triv : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → P ∉ U → ∀ g ∈ loc K P, red r g = 1
  deep : ∃ P : Ideal Zb, P.IsMaximal ∧ ¬ Off B P ∧ P ∉ U ∧ (l : Zb) ∉ P

namespace T
def MultiplicitiesOfEichlerShimura : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G), EichlerShimuraAllForms l m K ι → Ready K ι wt π r B U → P ∈ U → TameTaylorWilesSystems.Ov w P →
  TameTaylorWilesSystems.Unif ϖ → HasIwahoriEigenvector₂ ι π w ϖ u → φ ∈ loc K P → TameTaylorWilesSystems.rc w P φ⁻¹ = ϖ →
  (gen r φ⁻¹).val.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (aU w u i))
def UnipotentLiftDimensionBound : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R) (𝔭 : Ideal R.R), FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P →
  FiniteDimensional ℚ_[l] E → 0 < n → IsUniv E (loc k P) ρb R ρ → 𝔭.IsPrime → (l : R.R) ∉ 𝔭 →
  (∀ s ∈ Ine P ⊓ Gal k, ∀ i j, (((ρ s).val - 1) ^ n) i j ∈ 𝔭) →
  quotientKrullDim R (𝔭 ⊔ lam R) ≤ (n ^ 2 : ℕ) ∧ ∀ φ, (IsFrob k P φ ∨ IsFrob k P φ⁻¹) →
    (ρ φ).val.charpoly.discr ∈ 𝔭 → quotientKrullDim R (𝔭 ⊔ lam R) ≤ (n ^ 2 - 1 : ℕ)
def BoxDim : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R) (𝔭 : Ideal R.R) (lo hi : ℤ), PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ → 𝔭.IsPrime → (l : R.R) ∉ 𝔭 →
  (∀ x ∈ V R 𝔭, ∀ σ, IsPt (loc k P) ρ (x : R.R →+* Ql l) σ → AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ) →
  quotientKrullDim R (𝔭 ⊔ lam R) ≤ (n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) : ℕ)
def RelativeDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ₀ : OPt R) (a₀ : OPt A) (𝔮 : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₀ r - a₀ a ∈ spanAlgebraMapPow ϖ N (OE E)) →
  𝔮.IsPrime → 𝔮 ≤ RingHom.ker ξ₀ → (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮 → (d + 1 : ℕ) ≤ quotientKrullDim R₀ (𝔮.comap f)
def FullInjective : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : GlobalPatchedRing.PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R), D.Ok → Z.A U → Z.C U ex Q → AutIn D U ex Q Dn B η X z₀ D₀ →
  (∀ γ, GlobalPatchedRing.IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, GlobalPatchedRing.IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξ₀ (Z.r γ i j))) →
  (∀ v, (Z.α v).map ξ₀ = 1) → (∀ i b, ξ₀ (Z.η i b) = 0) →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (ψ : Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R), IsDomain Ω.R ∧ Function.Injective ι ∧
    D.J.map Z.f ≤ RingHom.ker ψ ∧ RingHom.ker ψ ≤ RingHom.ker ξ₀ ∧
    (∀ D₁ : ℕ, D₁ + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) →
      (D₁ + 1 : ℕ) ≤ quotientKrullDim Z.R (RingHom.ker ψ)) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = ι (X γ)
def FastConvergence : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : GlobalPatchedRing.Raw D U ex Q), (U : Filter ℕ) ≤ atTop →
  ∃ N : ℕ → Fld, (∀ n, FiniteDimensional ℚ (N n)) ∧ ∀ γ γ', GlobalPatchedRing.IsSequenceInSubgroup (Gal D.F) γ → GlobalPatchedRing.IsSequenceInSubgroup (Gal D.F) γ' →
    (∀ n, (γ n)⁻¹ * γ' n ∈ Gal (N n)) → W.pat.r γ = W.pat.r γ'
end T

def TaylorWilesConstantPath {E : Cf l} (D : GlobalLiftingData l E m) {q : ℕ} (Q : ℕ → TaylorWilesPrimes q) : Prop :=
  ∃ (ϖ : OE E) (b N N₀ : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (u : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ : OPt A)
    (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R) (β : Λ.R), Unif ϖ ∧ IsDisc A u ∧ 6 * b + 6 ≤ N ∧
    FiniteRingPathData D ϖ N D.R' A Λ j a₀ a₀ rt ∧ (l : Λ.R) ^ N₀ = 0 ∧
    (∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) ∧
    (∀ n, (Q n).Ok l (N₀ + n) D.F D.L D.T ∧ DualKill D.F (adW D.pol rt) ε D.T (Q n)
      (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) β) ∧ (2 * β) ^ 6 ∣ algebraMap _ Λ.R ϖ ^ b

namespace T
def LargePrimeWithTraces : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q D₀ : ℕ) (D : GlobalLiftingData l E m) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B),
  D.Ok → TaylorWilesConstantPath D Q → AutIn D U (fun _ => 1) Q Dn B η X z₀ D₀ →
  ∃ (N : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] Ω.R) (φ : D.R₀.R →ₐ[OE E] Ω.R),
    (∀ n, FiniteDimensional ℚ (N n)) ∧ IsDomain Ω.R ∧ Function.Injective ι ∧ D.J ≤ RingHom.ker φ ∧
    (∀ d : ℕ, d + q + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * Nat.card (FramedPlace D.F D.T) →
      (d + 1 : ℕ) ≤ quotientKrullDim D.R₀ (RingHom.ker φ)) ∧
    ∀ (P : D.T), ∀ g ∈ loc D.F P.1, ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * g ∈ Gal (N n)) →
      φ (D.ρ (Sum.inl P) g).toBlocks₁₁.trace = ι (X γ)
def TaylorWilesDataExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → Fd D.L → D.F = kp D.L →
  Submodule.span (Ql l) ((fun h => (D.R' h).toBlocks₁₁.map ((↑) : OE E → Ql l)) ''
    RegSet D.L fun g => (D.R' g).map ((↑) : OE E → Ql l)) = ⊤ →
  ∃ (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) (δ : ℝ), 0 < δ ∧ TaylorWilesConstantPath D Q ∧ ∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i,
    Dec ((Q n).P i) ≤ Gal D.L ∧
    δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖
def DimSum : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (𝔮 : Ideal D.R₀.R) (e : D.T → ℕ),
  D.Ok → D.pol → 𝔮.IsPrime →
  (∀ (P : D.T) (ρb : Rep m (kl l)) (Rv : CompleteNoetherianLocalAlgebra E) (ρ : Rep m Rv.R) (f : Rv.R →ₐ[OE E] D.R₀.R),
    (∀ g ∈ loc D.L P.1, ∀ i j, (ρb g).val i j = rs E ((D.R' g).toBlocks₁₁ i j)) → IsUniv E (loc D.L P.1) ρb Rv ρ →
    (∀ g ∈ loc D.L P.1, (ρ g).val.map f = (D.ρ (Sum.inl P) g).toBlocks₁₁) →
    quotientKrullDim Rv (𝔮.comap f ⊔ lam Rv) ≤ e P) →
  quotientKrullDim D.R₀ 𝔮 ≤ (∑ P, e P + (m * (m + 1) / 2) * Module.finrank ℚ D.F + 1 : ℕ)
def GlobalDataWithPrescribedPlace : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)) (P₀ : Ideal Zb) (lo hi : ℤ) (E₁ : Cf l),
  Ready K ι wt π r B U → P₀ ∈ U → lo ≤ hi → FiniteDimensional ℚ_[l] E₁ →
  ∃ (E : Cf l) (D : GlobalLiftingData l E m), E₁ ≤ E ∧ D.pol ∧ D.F = kp K ∧ D.L = K ∧ D.Ok ∧ P₀ ∈ D.T ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E K P) ∧
    (∀ g ∈ Gal K, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) ∧
    (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
    ∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → (crystallineBoxCondition l m lo hi).up K P.1 fun g => (D.ρ (Sum.inl P) g).map y
end T
end FramedDeformation.IwahoriSelfPatching
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriSelfPatching
def iwahoriLinearFactorProduct {A : Type} [CommRing A] (m q : ℕ) (u : ℕ → A) : Polynomial A :=
  ∏ i : Fin m, (Polynomial.C (u i) * Polynomial.X - Polynomial.C ((q : A) ^ i.val * u (i + 1)))
namespace T
def AutEndU : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (C : LocalRepCondition l m), EichlerShimuraAllForms l m K ι → Ready K ι wt π r B₀ U₀ → P₀ ∈ U₀ →
  TameTaylorWilesSystems.Ov w P₀ → TameTaylorWilesSystems.Unif ϖ → HasIwahoriEigenvector₂ ι π w ϖ u → φ ∈ loc K P₀ → TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ →
  C.Aut False K ι wt → C.Inv → C.Lim →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (D : GlobalLiftingData l E m), E₀ ≤ E → D.F = kp K → D.L = K →
  ∀ (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) (δ : ℝ), D.Ok → D.pol → (∀ g ∈ Gal K, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B₀ P)) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C.up K P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) → 0 < δ →
  (∀ n i, δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖) →
  ∃ (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
    (ub : ℕ → B.R) (N : ℕ → Fld), AutIn D U (fun _ => 1) Q Dn B η X z₀ q ∧ (∀ j ≤ m, (z₀ (ub j) : Ql l) = u j) ∧
    (∀ n, FiniteDimensional ℚ (N n)) ∧
    (∀ P ∈ U₀, ∀ s ∈ Ine P ⊓ Gal K, ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * s ∈ Gal (N n)) → X γ = m) ∧
    ∀ γ : ℕ → ℕ → G, (∀ k n, γ k n ∈ Dn n ∧ (γ k n)⁻¹ * φ⁻¹ ^ k ∈ Gal (N n)) → ∀ j, 0 < j →
      ((iwahoriLinearFactorProduct m (Ideal.absNorm w.asIdeal) ub ^ j).sum fun k c => c * X (γ k)) = 0
def Alg : Prop := ∀ (m : ℕ) (F : Type) [Field F] [CharZero F] (M : Matrix (Fin m) (Fin m) F) (a : Fin m → F),
  ((∀ k, 0 < k → (M ^ k).trace = ∑ i, a i ^ k) → M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (a i))) ∧
  (M.charpoly.discr ≠ 0 →
    (∀ j, 0 < j → (((∏ i, (Polynomial.X - Polynomial.C (a i))) ^ j).sum fun k c => c * (M ^ k).trace) = 0) →
    ∀ k, (M ^ k).trace = ∑ i, a i ^ k)
def FrobRc : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (φ : G),
  TameTaylorWilesSystems.Ov w P → TameTaylorWilesSystems.Unif ϖ → φ ∈ loc K P → TameTaylorWilesSystems.rc w P φ⁻¹ = ϖ → IsFrob K P φ ∨ IsFrob K P φ⁻¹
end T
end FramedDeformation.IwahoriSelfPatching
end
end
section

open scoped Matrix Classical Pointwise TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriSelfPatching
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
def uV {E : Cf l} {I : Type} {q m : ℕ} (j : ℕ) : NormFunctor.TTa E q m (I ⊕ Fin (m + 1)) :=
  if h : j < m + 1 then X (Sum.inl (Sum.inr ⟨j, h⟩)) else 1
structure IwahoriExtendedAction {E : Cf l} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {ψ : I → G}
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I ψ) (U₀ : Set (Ideal Zb)) (q₀ e : ℕ) (φ : G)
    (act : NormFunctor.TTa E q m (I ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) : Prop where
  ext : ∀ p, act (rename (Sum.map Sum.inl id) p) = H.act p
  comm : ∀ g p, H.t g * act p = act p * H.t g
  stab : ∀ p x, ∀ v ∈ H.W x, (act p).baseChange (Ql l) v ∈ H.W x
  uni : ∀ x, Irr (Gal D.L) (gen (H.r x)) → ∀ P ∈ U₀, ∀ s ∈ Ine P ⊓ Gal D.L, ∀ v ∈ H.W x,
    ((act (∏ k : Fin (m + 1), uV k) * (H.t s - (m : Module.End (OE E) H.M))) ^ e).baseChange (Ql l) v = 0
  es : ∀ x, Irr (Gal D.L) (gen (H.r x)) → ∀ j, 0 < j → ∀ v ∈ H.W x,
    ((act (∏ k : Fin (m + 1), uV k) * (iwahoriLinearFactorProduct m q₀ uV ^ j).sum fun k c => act c * H.t (φ⁻¹ ^ k)) ^ e).baseChange
      (Ql l) v = 0
namespace T
def IwahoriInvariantsDimBound : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)), ρ.Good →
  Module.finrank ℂ (TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) ≤ m.factorial
def DefSysU : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (C : LocalRepCondition l m), EichlerShimuraAllForms l m K ι → Ready K ι wt π r B₀ U₀ → P₀ ∈ U₀ →
  TameTaylorWilesSystems.Ov w P₀ → TameTaylorWilesSystems.Unif ϖ → HasIwahoriEigenvector₂ ι π w ϖ u → φ ∈ loc K P₀ → TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ → C.Aut False K ι wt → C.Inv →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (D : GlobalLiftingData l E m), E₀ ≤ E → D.F = kp K → D.L = K →
  ∀ (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))], D.Ok → D.pol →
  (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B₀ P)) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) →
  ∃ (I : ℕ → Type) (I₀ : Type) (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (H₀ : ℕ → Type)
    (K₀ : ∀ n, ℕ → ℕ → NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)) → Prop) (G' e : ℕ)
    (H : ∀ n, DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n))
    (act : ∀ n, NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (H n).M),
    (∀ n, IwahoriExtendedAction (H n) U₀ (Ideal.absNorm w.asIdeal) e φ (act n)) ∧
    (∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (0 < j → Subsingleton (H₀ j))) ∧
    (∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀, NormFunctor.LevOut E m q 0 G' k (I n ⊕ Fin (m + 1)) H₀ (K₀ n)
      fun f => ∀ v : (H n).M, ∃ v', act n f v = (l : OE E) ^ b • v') ∧
    (∀ i, φ₀ i ∈ Gal D.L) ∧ (∀ n, Function.Injective (φ₀ ∘ inj n)) ∧
    (∀ n, ∀ g ∈ Gal D.L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ i, (φ₀ (inj n i))⁻¹ * g⁻¹ ∈ Gal N) ∧
    ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ y : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l,
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => I n ⊕ Fin (m + 1)) y ∧ NormFunctor.OccursAlongUltrafilter U K₀ y 0 ∧
      (∀ j : Fin (m + 1), y (fun _ => X (Sum.inl (Sum.inr j))) = u j ∧ u j ∈ OE E) ∧
      (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (Sum.inl (i n)))))) ∧
      ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
        (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s)))
end T
end FramedDeformation.IwahoriSelfPatching
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.BorelFunctionalRankZero

theorem borel_functional_rank_zero {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ρ : Rp (GLv (Fin 0) v)} (g : ρ.Good) :
    AutomorphicRepresentationsGL.Lc.HasBorelExponent ρ (fun _ => 0) := by
  have := g.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨L, fun k => by simpa [hL] using LinearMap.congr_fun k y, fun b _ y' => ?_⟩
  have : b = 1 := Units.ext (Subsingleton.elim _ _)
  subst this; simp

end FramedDeformation.BorelFunctionalRankZero

theorem FramedDeformation.IwahoriSelfPatching.iwDim_holds : FramedDeformation.IwahoriSelfPatching.T.IwahoriInvariantsDimBound := by
  intro K _ w m ρ g
  rw [FramedDeformation.IwahoriBorelFunctional.iwahori_eq_parahoric_m0]
  by_cases f : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 m))
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact FramedDeformation.PermutationEvaluationInjective.fin_le g.2 (FramedDeformation.BorelFunctionalRankZero.borel_functional_rank_zero g)
    · obtain ⟨z, hB⟩ := FramedDeformation.IwahoriBorelFunctional.exists_borel_functional_of_iwahori_fixed (x := WeilDeligneTheory.ptV K w) hm g f
      exact FramedDeformation.PermutationEvaluationInjective.fin_le g.2 hB
  · have e : TameTaylorWilesSystems.Iso ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 m)) 1 = ⊥ :=
      eq_bot_iff.2 fun y hy => by_contra fun y0 => f ⟨y, y0, FramedDeformation.PermutationEvaluationInjective.mem_iso.1 hy⟩
    rw [e, finrank_bot]; exact Nat.zero_le _

end
end
