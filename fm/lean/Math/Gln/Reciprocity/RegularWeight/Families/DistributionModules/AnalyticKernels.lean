import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
abbrev PositiveRootVariables : Type := S × UnipotentCoordinates.PositiveRoot L.m
def wv (v : PositiveRootVariables L S) : ℕ := v.2.ht
abbrev CosetMonomialIndex : Type := Cos L s × (PositiveRootVariables L S →₀ ℕ)
def monomialWeightedDegree₂ (j : CosetMonomialIndex L s S) : ℕ := weightedDegree (wv L S) j.2
open Classical in
def cosetMonomialValue (B : Type) [CommRing B] [Algebra O B] (j : CosetMonomialIndex L s S) (p : Pt L s S) : B :=
  if p.1 = j.1 then j.2.prod fun v k => algebraMap O B (p.2 v.1 v.2) ^ k else 0
end

structure Hyp {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) : Prop where
  hJ : ∀ y, IsUnit (L.ϖp * y + 1)
  hϖ : L.ϖp ∈ nonZeroDivisors L.Op
  hτ : ∀ e, L.τ e L.ϖp ≠ 0
  hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)
  cpl : ∀ e, IsAdicComplete (Ideal.span {L.τ e L.ϖp}) O
  one : 1 ≤ s
  fin : Finite (Cos L s)

def IwahoriCosetAnalyticAction : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb), Hyp L s → T.ClaimMat → ∀ γ ∈ L.IwahoriSet₂, ∀ (c : Cos L s) (e : S),
  ∃ (c' : Cos L s) (y : UnipotentCoordinates.PositiveRoot L.m → MvPowerSeries (UnipotentCoordinates.PositiveRoot L.m) O) (u : Fin L.m → Oˣ)
    (v : Fin L.m → MvPowerSeries (UnipotentCoordinates.PositiveRoot L.m) O),
    (∀ α, HasWeightedBound (L.τ e L.ϖp) UnipotentCoordinates.PositiveRoot.ht α.ht (y α)) ∧
    (∀ i, MvPowerSeries.constantCoeff (v i) = 0 ∧ ∀ j, MvPowerSeries.coeff j (v i) ∈
      Ideal.span {L.τ e L.ϖp ^ (s * weightedDegree UnipotentCoordinates.PositiveRoot.ht j)}) ∧
    ∀ p : Pt L s S, p.1 = c → (ptAct γ p).1 = c' ∧
      (∀ α, xNew γ p e α = evF (Ideal.span {L.τ e L.ϖp}) (y α) (p.2 e)) ∧
      ∀ i, lowB γ p e i i = ((u i * (1 + evF (Ideal.span {L.τ e L.ϖp}) (v i) (p.2 e)) : O) : F)
def TorusCosetAffineAction : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (d : Fin L.m → L.Op) (n : ℕ), Hyp L s → (∀ i j : Fin L.m, i ≤ j → d j ∣ d i) →
  (∀ i, d i ∣ L.ϖp ^ n) → ∀ (c : Cos L s) (e : S),
  ∃ (c' : Cos L s) (k : UnipotentCoordinates.PositiveRoot L.m → O) (M : UnipotentCoordinates.PositiveRoot L.m → UnipotentCoordinates.PositiveRoot L.m → O),
    (∀ α β (q : L.Op), d β.1.2 * q = d β.1.1 → M α β ∈ Ideal.span {L.τ e q}) ∧
    (∀ α β, α.ht < β.ht → M α β = 0) ∧
    ∀ p : Pt L s S, p.1 = c → (ptAct (Matrix.diagonal d) p).1 = c' ∧
      (∀ α, xNew (Matrix.diagonal d) p e α = k α + ∑ᶠ β, M α β * p.2 e β) ∧
      lowB (Matrix.diagonal d) p e = Matrix.diagonal fun i => ((L.τ e (d i) : O) : F)

def MatrixCocycleKernels : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra O B] (ϖO : O) (β : Type) [Fintype β] [DecidableEq β] (d : β → ℕ)
  (W : L.IntegralMatrix₂ → Pt L s S → Matrix β β B),
  Hyp L s → T.ClaimMat → algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) → ϖ ∈ 𝔪 →
  IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B → (∀ i, Finite (B ⧸ (𝔪 ^ i).map (algebraMap A B))) →
  algebraMap A B ϖ ≠ 0 →
  (∀ p, W 1 p = 1) → (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ p, W (γ * γ') p = W γ' p * W γ (ptAct γ' p)) →
  (∀ γ ∈ L.IwahoriSet₂, ∀ c : Cos L s, ∃ G : β → β → MvPowerSeries (PositiveRootVariables L S) B,
    (∀ b' b l, MvPowerSeries.coeff l (G b' b) ∈ Ideal.span {algebraMap A B ϖ ^ (weightedDegree (wv L S) l + d b' - d b)}) ∧
    ∀ p : Pt L s S, p.1 = c → ∀ b' b, W γ p b' b =
      evF (Ideal.span {algebraMap A B ϖ}) (G b' b) fun v => algebraMap O B (p.2 v.1 v.2)) →
  (∀ g ∈ L.TpS, ∀ c : Cos L s, ∃ W₀ : Matrix β β B,
    (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap A B ϖ ^ (d b' - d b)}) ∧ ∀ p : Pt L s S, p.1 = c → W g p = W₀) →
  (∀ c : Cos L s, ∃ W₀ : Matrix β β B,
    (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap A B ϖ ^ d b'} ∧ (d b < d b' → W₀ b' b = 0)) ∧
    ∀ p : Pt L s S, p.1 = c → W L.t0 p = W₀) →
  ∃ K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B,
    Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1 + d jb.2) K ∧
    (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (W γ.1) (K γ)) ∧
    (∀ γ : L.IwahoriTorusMonoid, ∀ K₀, (∀ j, IsNull (Ideal.span {algebraMap A B ϖ}) (K₀ j)) →
      Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (W γ.1) K₀ → K γ = K₀) ∧
    ∀ j l, K ⟨L.t0, L.t0_mem⟩ j l ∈ Ideal.span {algebraMap A B ϖ ^ (monomialWeightedDegree₂ L s S l.1 + d l.2)} ∧
      (monomialWeightedDegree₂ L s S j.1 + d j.2 < monomialWeightedDegree₂ L s S l.1 + d l.2 → K ⟨L.t0, L.t0_mem⟩ j l = 0)

end PhiModuleTheory.D
