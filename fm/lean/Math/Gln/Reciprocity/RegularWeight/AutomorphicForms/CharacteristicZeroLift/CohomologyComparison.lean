import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CharZeroLiftStatements
structure Cmp {Λ T I : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] (f : Λ →+* ℂ) {H : Type} [AddCommGroup H] [Module T H]
    {H' : I → Type} [∀ i, AddCommGroup (H' i)] [∀ i, Module (MvPolynomial T ℂ) (H' i)] (β : ∀ i, H →+ H' i) : Prop where
  act : ∀ i (t : T) y, β i (t • y) = (MvPolynomial.X t : MvPolynomial T ℂ) • β i y
  sca : ∀ i (c : Λ) y, β i (algebraMap Λ T c • y) = (MvPolynomial.C (f c) : MvPolynomial T ℂ) • β i y
  span : ∀ i, Submodule.span (MvPolynomial T ℂ) (Set.range (β i)) = ⊤
  ker : ∀ y, (∀ i, β i y = 0) → ∃ c : Λ, c ≠ 0 ∧ algebraMap Λ T c • y = 0
def Bridge : Prop := ∀ (Λ T Γ 𝒢 N Y I : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Algebra Λ ℂ] [Group Γ] [Group 𝒢]
  [AddCommGroup N] [Module Λ N] [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module Λ (V i)]
  [∀ i, IsScalarTower Λ ℂ (V i)] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) [MulAction Γ' Y] (e : 𝒢 →* 𝒢)
  (𝒮 : IntegralDuality.InvariantDownwardFamily Γ' Y) (n : ℕ) (a : (Level.triv Λ Kp).Act T) (ρ : Representation Λ Γ' N) (L : I → Level ℂ 𝒢)
  (σ : ∀ i, Representation ℂ Γ (V i)) (u : N →ₗ[Λ] ∀ i, V i), IntegralDuality.SPartProjection ι K Kp Γ' e → (∀ g, ∃ γ, e (ι γ * g) ∈ K) →
  IntegralDuality.HasGeo (ι.comp Γ'.subtype) Kp 𝒮 n → Module.Flat Λ ℂ → IsBaseChange ℂ u → Module.Free Λ N → Module.Finite Λ N →
  (∀ i, (L i).K = K) → (∀ i (k : (L i).K), e k.1 = 1 → (L i).χ k = 1) →
  (∀ i (γ : Γ') (h : e (ι γ) ∈ (L i).K) v, u (ρ γ v) i = (((L i).χ ⟨e (ι γ), h⟩)⁻¹ : ℂˣ) • σ i γ.1 (u v i)) →
  ∃ a' : ∀ i, (L i).Act (MvPolynomial T ℂ),
    (∀ i t x, a.op t - x ∈ (Level.triv Λ Kp).ideal → (∀ g ∈ x.coeff.support, e g = 1) →
      (a' i).op (MvPolynomial.X t) - MonoidAlgebra.mapRingHom 𝒢 (algebraMap Λ ℂ) x ∈ (L i).ideal) ∧
    ∀ k, ∃ β : ∀ i, coefficientCohomology a ρ (ι.comp Γ'.subtype) k →+ coefficientCohomology (a' i) (σ i) ι k, Cmp (T := T) (algebraMap Λ ℂ) β
def BridgeOf : Prop := IntegralDuality.BaseCh → IntegralDuality.ShP → CohIso → Bridge
variable [Rank]
structure WeightTypeDecomposition {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {N : Type} [AddCommGroup N] [Module (Ol p) N]
    (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (I : Type) [Fintype I] (l : I → UnitaryWeight E) (L : I → Level ℂ (UUa E))
    (u : ∀ i, N →ₛₗ[toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)) : Prop where
  K : ∀ i, (L i).K = unitaryProductLevel₂ J
  off : ∀ i (k : (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = 1) → (L i).χ k = 1
  eqv : ∀ i (γ : unitaryCongruenceSubgroup₂ S₀ J) (k : (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ)) → ∀ v,
    u i (ρ γ v) = (((L i).χ k)⁻¹ : ℂˣ) • ((l i).ρ γ.1 *ᵥ u i v)
  bc : ∀ (m : ℕ) (b : Module.Basis (Fin m) (Ol p) N), LinearIndependent ℂ (fun j i => u i (b j)) ∧
    Submodule.span ℂ (Set.range fun j i => u i (b j)) = ⊤
def BrU : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E)
  (ι : Ql p ≃+* ℂ) (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
  [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (I : Type) [Fintype I]
  (l : I → UnitaryWeight E) L u, UnitaryLift.Unr E → LevelShape p S₀ S J → Module.Free (Ol p) N → Module.Finite (Ol p) N → WeightTypeDecomposition ι ρ I l L u →
  ∃ a' : ∀ i, (L i).Act (MvPolynomial T ℂ),
    (∀ i w z t, w ∉ S₀ → LocOp a w z t → LocOp (a' i) w (zC ι z) (MvPolynomial.X t)) ∧
    ∀ k, ∃ β : ∀ i, coefficientCohomology a ρ (ιU S₀ J) k →+ coefficientCohomology (a' i) (matRep (l i).ρ) (rationalToAdelicUnitary₂ E) k, Cmp (T := T) (toC ι) β
def UnitaryBridgeImplication : Prop := Bridge → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → BrU
def ShrunkLevelAction : Prop := IntegralDuality.UnitarySPartExists → ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (v : Pl E)
  (Λ T : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] (a : (unitaryLevelAwayFrom Λ S₀ J).Act T), LevelShape p S₀ S J → v ∉ S → cP v ≠ v →
  LevelShape p S₀ (insert v (insert (cP v) S)) (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) ∧
  (∀ w, Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1) w ≤ J w) ∧
  ∃ a' : (unitaryLevelAwayFrom Λ S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1))).Act T,
    ∀ w z t, w ∉ insert v (insert (cP v) S) → LocOp a w z t → LocOp a' w z t
def SphSc : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (w : Pl E) (n : ℕ),
  (∀ (L : Level ℂ (UUa E)) (S : Finset (Pl E)) j (σ : Rp (GLv (Fin (2 * Rank.r)) w)), UnitaryProductLevel L S → w ∉ S → IsLocalUnitaryEmbedding w j → σ.Good → σ.Sph →
    n ≤ 2 * Rank.r → ∃ c : ℂ, ∀ y, IsoAt L j σ y → σ.π.asAlgebraHom
      (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n)) y = c • y) ∧
  (∀ j : GLv (Fin (2 * Rank.r)) w →* UUa E, ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n) =
    MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n))) ∧
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ),
    zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n)) =
      ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n)
def Small : Prop := (∀ (E : Fld) [NumberField E] [IsCMField E] (S : Finset (Pl E)), (∃ v v', Aux S v v') ∧
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ w ∈ S, (ℓ : 𝓞 E) ∉ w.asIdeal) ∧
  (∀ (T : Type) [CommRing T] (R : Subring T) (N ℓ : ℕ) (t : ℕ → T), (∀ i ≤ N, t i ∈ R) → WeightedShifting.heckeResultantGenericElement N ℓ t ∈ R) ∧
  ∀ (p : ℕ) [Fact p.Prime] (c : Ol p), c ≠ 0 → ∃ k : ℕ, c ∣ (p : Ol p) ^ k
def Final : Prop := BrU → ShrunkLevelAction → SphSc → Small → LiftGOf
theorem asm (h1 : BridgeOf) (h2 : UnitaryBridgeImplication) (h3 : ShrunkLevelAction) (h4 : SphSc) (h5 : Small) (h : Final) : LiftGOf :=
  fun a b c d e f g i j => h (h2 (h1 c d j) e f g) h3 h4 h5 a b c d e f g i j
end CharZeroLiftStatements
end AutomorphicCohomology
