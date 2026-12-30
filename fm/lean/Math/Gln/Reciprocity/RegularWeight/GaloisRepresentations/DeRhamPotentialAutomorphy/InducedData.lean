import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.FieldExtensionStep
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Substatements
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamExtensionStep

theorem xStepF_holds : XStepF := FieldExtensionStep₂.xStepF

end DeRhamExtensionStep
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamInducedPairSetup
set_option linter.dupNamespace false

variable {p n : ℕ} [Fact p.Prime]

abbrev dX (D : DeRhamFrameParameters p n) : ℕ := ∏ t, (D.k t + 1)
abbrev nN (D : DeRhamFrameParameters p n) : ℕ := D.c * (2 * (D.c * D.rk)) * D.rk

structure DeRhamInductionData (p n : ℕ) [Fact p.Prime] (D : DeRhamFrameParameters p n) where
  L₁ : Fld
  σ₁₁ : Fin D.c → G
  σ₂₁ : Fin (2 * (D.c * D.rk)) → G
  L₂ : Fld
  σ₁₂ : Fin D.c → G
  σ₂₂ : Fin (2 * (D.c * D.rk)) → G
  X₀ : Rep (dX D) (Ol p)
  u₀ : ℤ
  ν₀ : Multiset ℤ
  κ₁ : ℤ
  m : ℕ
  A : Rep m (Ol p)
  νA : HodgeTateWeightFamily p
  Yp : Fld
  Mr : Fld
  eZ : Fin D.rk ≃ ∀ t, Fin (curveFirstExponents n D.k t + 1)
  eN : Fin (nN D) ≃ DeRhamInducedPairPreparation.InductionIndex D × Fin D.rk
  Z₀ : Rep D.rk (Ol p)
  ρ₀ : Rep (nN D) (Ol p)
  B₀ : Rep (nN D) (Ol p)

def thetaCharacterWeight (D : DeRhamFrameParameters p n) (a b e : ℕ) (j : Qb →+* Ql p) : ℤ :=
  ((D.t * a : ℕ) : ℤ) * D.bu j + (D.t * b : ℕ) * D.bg j + (D.t * e : ℕ) * D.bd j
variable {D : DeRhamFrameParameters p n}
def xTw (Q : DeRhamInductionData p n D) (a b e : ℕ) : Rep (dX D) (Ol p) := TensorProductLifting.tw Q.X₀ (D.θ a b e)
def nuTw (Q : DeRhamInductionData p n D) (a b e : ℕ) : HodgeTateWeightFamily p := fun j => Q.ν₀.map (· + thetaCharacterWeight D a b e j)
def zTw (Q : DeRhamInductionData p n D) (a b e : ℕ) : Rep D.rk (Ol p) := TensorProductLifting.tw Q.Z₀ (D.θ a b e)
def muRho (μ : HodgeTateWeightFamily p) (Q : DeRhamInductionData p n D) (a b e : ℕ) : HodgeTateWeightFamily p :=
  inducedWeights (prG Q.σ₁₂ Q.σ₂₂) fun j => multisetSumset (μ j) (nuTw Q a b e j)
def muZ (D : DeRhamFrameParameters p n) (a b e : ℕ) : HodgeTateWeightFamily p := symPowerProductWeights₂ (thetaCharacterWeight D a b e) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k)
def deRhamBlockWeights (Q : DeRhamInductionData p n D) (a b e : ℕ) : HodgeTateWeightFamily p := inducedWeights (prG Q.σ₁₂ Q.σ₂₂) (muZ D a b e)
def deRhamExponentSum (D : DeRhamFrameParameters p n) : ℤ := ∑ t, (curveFirstExponents n D.k t : ℤ)
def Big (D : DeRhamFrameParameters p n) (b e : ℕ) : Prop := 0 < b ∧ D.t * b * (2 * (D.c * D.rk)) * (D.c * (2 * (D.c * D.rk))) < D.t * e

structure DeRhamInductionFacts (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (L M₁ M : Fld) [NumberField M₁] [NumberField M]
    (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p))
    (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)] [NumberField (M ⊔ Q.L₁ : Fld)]
    [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)] : Prop where
  inn : In
  fu : FrUp
  hr : DeRhamRepHypotheses K Y μ r
  fr : Frame ι K Y r D L M₁ M σ₁ σ₂
  av : IsAvoidField L Y'
  ht : ∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)
  e₁ : Ext L Q.L₁ Y'
  mv₁ : RepresentativesMovedUp M₁ M σ₁ Q.σ₁₁ σ₂ Q.σ₂₁
  fr₁ : Frame ι K Y r D Q.L₁ (M₁ ⊔ Q.L₁) (M ⊔ Q.L₁) Q.σ₁₁ Q.σ₂₁
  xp : DeRhamPolarisedFactor ι (M₁ ⊔ Q.L₁) (M ⊔ Q.L₁) Q.X₀ Q.u₀ Q.ν₀ (wz D.Uw D.k) Q.κ₁ τ
  repX : IsRep (Gal (M₁ ⊔ Q.L₁)) Q.X₀
  rX : DworkFamily.IsRegularHodgeTate (dX D) (fun _ => Q.ν₀ : HodgeTateWeightFamily p)
  freeR : TensorPreservesIrreducible (M ⊔ Q.L₁) Q.X₀ r
  κ₁ : κ ≤ Q.κ₁
  Z₀ : IsPrd (Gal (M₁ ⊔ Q.L₁)) (fun _ => 1) D.Yb (curveFirstExponents n D.k) Q.eZ Q.Z₀ ∧ IsRep (Gal (M₁ ⊔ Q.L₁)) Q.Z₀
  ρ₀ : IsInducedInBasis Q.L₁ (M ⊔ Q.L₁) (prG Q.σ₁₁ Q.σ₂₁) Q.eN (tn r Q.X₀) Q.ρ₀ ∧ IsRep (Gal Q.L₁) Q.ρ₀
  B₀ : IsInducedInBasis Q.L₁ (M ⊔ Q.L₁) (prG Q.σ₁₁ Q.σ₂₁) Q.eN Q.Z₀ Q.B₀ ∧ IsRep (Gal Q.L₁) Q.B₀
  mr : IsAvoidField Q.L₁ Q.Mr ∧ ∀ g ∈ Gal Q.Mr, red Q.ρ₀ g = 1 ∧ red Q.B₀ g = 1
  e₂ : Ext L Q.L₂ Y'
  le₂ : Q.L₁ ≤ Q.L₂
  fd₂ : FiniteDimensional ℚ Q.L₂
  mv : RepresentativesMovedUp M₁ M σ₁ Q.σ₁₂ σ₂ Q.σ₂₂
  mv₂ : RepresentativesMovedUp M₁ M Q.σ₁₁ Q.σ₁₂ Q.σ₂₁ Q.σ₂₂
  fr₂ : Frame ι K Y r D Q.L₂ (M₁ ⊔ Q.L₂) (M ⊔ Q.L₂) Q.σ₁₂ Q.σ₂₂
  mb : 2 * nN D + 1 < Q.m ∧ n * dX D + 1 < Q.m ∧ ∀ l, e l * dX D + 1 < Q.m
  sd : ∃ α : Cusp Q.L₂ (Fin Q.m), IsInitialAutomorphicRep True Q.L₂ ι (AutomorphyLifting.E.hf (nN D * Q.m) - deRhamExponentSum D) Q.νA Q.A α
  gA : Gap κ fun j => multisetSumset Q.ν₀ (Q.νA j)
  nA : ∀ j, (multisetSumset Q.ν₀ (Q.νA j)).Nodup
  nS : ∀ j j', (multisetSumset (multisetSumset (μ j) Q.ν₀) (Q.νA j')).Nodup ∧ (multisetSumset (muZ D 0 0 0 j) (Q.νA j')).Nodup
  ab : AbsorbsResidualReps Q.L₁ Q.Mr Q.L₂ Q.A
  cA : ∀ j, (Q.νA j).card = Q.m
  yp : IsAvoidField Q.L₂ Q.Yp ∧ Y' ≤ Q.Yp

def DeRhamInducedPair (r : Rep n (Ol p)) (M : Fld) (Q : DeRhamInductionData p n D) (a b e : ℕ) (ρ B : Rep (nN D) (Ol p)) : Prop :=
  IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (tn r (xTw Q a b e)) ρ ∧ IsRep (Gal Q.L₂) ρ ∧ IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (zTw Q a b e) B ∧ IsRep (Gal Q.L₂) B ∧
  IsRep (Gal (M ⊔ Q.L₂)) (xTw Q a b e) ∧ IsRep (Gal (M ⊔ Q.L₂)) (zTw Q a b e)

def InducedPairFieldsExist : Prop := In → FrUp → DeRhamAuxiliaryInduction → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G)
  (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  DeRhamRepHypotheses K Y μ r → Frame ι K Y r D L M₁ M σ₁ σ₂ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)) →
  ∃ (Q : DeRhamInductionData p n D) (_ : NumberField Q.L₁) (_ : NumberField (M₁ ⊔ Q.L₁ : Fld)) (_ : NumberField (M ⊔ Q.L₁ : Fld))
    (_ : NumberField Q.L₂) (_ : NumberField (M₁ ⊔ Q.L₂ : Fld)) (_ : NumberField (M ⊔ Q.L₂ : Fld)),
    DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q ∧ DeRhamInducedPairPreparation.UpTo ι K Y r D M₁ M Q.L₂ Q.Yp σ₁ σ₂
def InducedPairNodupBase : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)]
  [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)],
  DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q → ∃ a b e : ℕ, Big D b e ∧
    (∀ j, (multisetSumset (muRho μ Q a b e j) (Q.νA j)).Nodup ∧ (multisetSumset (deRhamBlockWeights Q a b e j) (Q.νA j)).Nodup) ∧
    ∀ ρ B : Rep (nN D) (Ol p), IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (tn r (xTw Q a b e)) ρ →
    IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (zTw Q a b e) B → IsRep (Gal Q.L₂) ρ → IsRep (Gal Q.L₂) B →
    ∀ h : nN D * Q.m = 2 * Q.m * (D.c * D.rk) * (D.c * D.rk), StBase (h ▸ tn B Q.A) (h ▸ tn ρ Q.A)
def DeRhamInducedRep : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)]
  [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)] (a b e : ℕ),
  DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q → Big D b e → (∀ j, (muRho μ Q a b e j).Nodup) → ∃ ρ : Rep (nN D) (Ol p), IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (tn r (xTw Q a b e)) ρ ∧ IsRep (Gal Q.L₂) ρ ∧
    AutomorphyLifting.UnrAe Q.L₂ ρ ∧ DrW Q.L₂ (muRho μ Q a b e) ρ ∧ IsIrreducibleOnCyclotomicTower Q.L₂ ρ ∧ IsRep (Gal (M ⊔ Q.L₂)) (xTw Q a b e) ∧
    (∃ α : Cusp (M ⊔ Q.L₂ : Fld) (Fin (dX D)), Aut (M ⊔ Q.L₂) ι Q.u₀ (nuTw Q a b e) (xTw Q a b e) α) ∧
    DrW (M ⊔ Q.L₂) (nuTw Q a b e) (xTw Q a b e) ∧ IsStronglyCyclotomicIrreducible (M ⊔ Q.L₂) (xTw Q a b e) ∧ TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q a b e) r ∧
    ∀ l, TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q a b e) (τ l)
def DeRhamInducedBlock : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)]
  [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)] (a b e : ℕ),
  DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q → Big D b e → (∀ j, (deRhamBlockWeights Q a b e j).Nodup) → ∃ B : Rep (nN D) (Ol p), IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) (prG Q.σ₁₂ Q.σ₂₂) Q.eN (zTw Q a b e) B ∧ IsRep (Gal Q.L₂) B ∧
    IsRep (Gal (M ⊔ Q.L₂)) (zTw Q a b e) ∧ (∃ π : Cusp Q.L₂ (Fin (nN D)), IsAttachedToUnitaryCuspForm False Q.L₂ ι (deRhamExponentSum D) (deRhamBlockWeights Q a b e) B π) ∧
    DrW Q.L₂ (deRhamBlockWeights Q a b e) B ∧ IsPureOverP ι Q.L₂ (deRhamExponentSum D) B ∧ RegularElementsDense Q.L₂ B ∧ IsIrreducibleOnCyclotomicTower Q.L₂ B ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsGenericAfterTensoring ι Q.L₂ P B
def DeRhamInducedMonodromy : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)]
  [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)] (a b e : ℕ) (ρ B : Rep (nN D) (Ol p)),
  DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q → Big D b e → DeRhamInducedPair r M Q a b e ρ B → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq Q.L₂ P ρ B
def DeRhamInducedCongruence : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)]
  [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)] (a b e : ℕ) (ρ B : Rep (nN D) (Ol p)),
  DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q → Big D b e → DeRhamInducedPair r M Q a b e ρ B → Cong Q.L₂ (tn ρ Q.A) (tn B Q.A)
def DeRhamInducedWeights : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (Q : DeRhamInductionData p n D) [NumberField Q.L₁] [NumberField (M₁ ⊔ Q.L₁ : Fld)]
  [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M₁ ⊔ Q.L₂ : Fld)] [NumberField (M ⊔ Q.L₂ : Fld)] (a b e : ℕ),
  DeRhamInductionFacts ι K Y Y' μ r L M₁ M σ₁ σ₂ κ τ Q → Big D b e → 1 < nN D ∧ (∀ j, (muRho μ Q a b e j).card = nN D) ∧
    (∀ j, (multisetSumset (nuTw Q a b e j) (Q.νA j)).Nodup) ∧ Gap κ fun j => multisetSumset (nuTw Q a b e j) (Q.νA j)

end DeRhamInducedPairSetup
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
