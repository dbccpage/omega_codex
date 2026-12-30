import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Derivatives

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

def DoubleCosetReachable : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (t₀ : Δ) (p c : ℕ) (M : ProfiniteCoefficientModule A Δ) (S R : Submodule A M.X),
  (∀ δ, 𝔇.cls δ = t ↔ ∃ k k', 𝔇.cls k = 1 ∧ 𝔇.cls k' = 1 ∧ δ = k * t₀ * k') →
  (∀ δ, ∀ x ∈ S, M.act δ x ∈ S) → (∀ δ, ∀ x ∈ R, M.act δ x ∈ R) →
  (∀ x ∈ S, ((p : ℕ) : A) ^ c • M.act t₀ x ∈ R) → TorsOn 𝔇 t p c M S R

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] [Algebra O B] (ϖ : A)

def IsChart (γ : L.IntegralMatrix₂) (c c' : Cos L s)
    (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : Prop :=
  ∀ p : Pt L s S, p.1 = c → (ptAct γ p).1 = c' ∧ ∀ v : PositiveRootVariables L S,
    algebraMap O B ((ptAct γ p).2 v.1 v.2) =
      evF (Ideal.span {algebraMap A B ϖ}) (y v : MvPowerSeries (PositiveRootVariables L S) B)
        fun w => algebraMap O B (p.2 w.1 w.2)

abbrev FIx (β : Type) (k : ℕ) : Type := CosetMonomialIndex L s S × (β × {K : Finset (PositiveRootVariables L S) // K.card = k})

def formMonomialDegree {β : Type} (k : ℕ) (j : FIx L s S β k) : ℕ :=
  monomialWeightedDegree₂ L s S j.1 + ∑ v ∈ j.2.2.1, wv L S v

open Classical in
def bForm (l : PositiveRootVariables L S →₀ ℕ) (K : Finset (PositiveRootVariables L S)) :
    Finset (PositiveRootVariables L S) → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) :=
  fun K' => if K' = K then
    ⟨((MvPolynomial.monomial l (1 : B) : MvPolynomial (PositiveRootVariables L S) B) : MvPowerSeries (PositiveRootVariables L S) B),
      isRes_coe _⟩ else 0

open Classical in
def fKer [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β : Type}
    (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (k : ℕ) (γ : L.IntegralMatrix₂) (j l : FIx L s S β k) : B :=
  if (ch γ l.1.1).1 = j.1.1 then
    R γ l.2.1 j.2.1 * MvPowerSeries.coeff l.1.2
      ((pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2 (bForm L S ϖ j.1.2 j.2.2.1) l.2.2.1 :
        MvPowerSeries (PositiveRootVariables L S) B))
  else 0

open Classical in
def dMat [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type} (k : ℕ) (j : FIx L s S β k) (l : FIx L s S β (k + 1)) : B :=
  if l.1.1 = j.1.1 ∧ l.2.1 = j.2.1 then
    MvPowerSeries.coeff l.1.2 ((dRes (bForm (B := B) L S ϖ j.1.2 j.2.2.1) l.2.2.1 :
      MvPowerSeries (PositiveRootVariables L S) B))
  else 0
end

structure FHyp {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
    (S : Finset L.Emb) {A : Type} [CommRing A] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B]
    [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) :
    Prop where
  hyp : Hyp L s
  cpl : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B
  mem : ϖ ∈ 𝔪
  fin : ∀ i, Finite (B ⧸ (𝔪 ^ i).map (algebraMap A B))
  ne : algebraMap A B ϖ ≠ 0
  one : R 1 = 1
  mul : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, R (γ * γ') = R γ' * R γ
  chart : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ c, IsChart L s S ϖ γ c (ch γ c).1 (ch γ c).2
  wt : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ c v,
    HasWeightedBound (algebraMap A B ϖ) (wv L S) (wv L S v) ((ch γ c).2 v : MvPowerSeries (PositiveRootVariables L S) B)
  ev : ∀ c : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
    (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * cosetMonomialValue L s S B l p) 0) → c = 0

def FormKer : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B)
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
  FHyp L s S ϖ 𝔪 R ch →
  ∀ k, Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (FIx L s S β k) (formMonomialDegree L s S k) (fun γ => fKer L s S ϖ R ch k γ.1)

def DeRhamDifferentialEquivariant : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B)
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
  FHyp L s S ϖ 𝔪 R ch → ∀ k,
  (∀ j' : FIx L s S β k, IsNull (Ideal.span {algebraMap A B ϖ}) (dMat (B := B) L s S ϖ k j')) ∧
  (∀ (j' : FIx L s S β k) (j : FIx L s S β (k + 1)), formMonomialDegree L s S k j' ≠ formMonomialDegree L s S (k + 1) j → dMat (B := B) L s S ϖ k j' j = 0) ∧
  ∀ (δ : L.IwahoriTorusMonoid) (j' : FIx L s S β k) (l : FIx L s S β (k + 1)),
    pair ϖ (fKer L s S ϖ R ch k δ.1 j') (fun i => dMat L s S ϖ k i l) =
      pair ϖ (dMat L s S ϖ k j') (fun i => fKer L s S ϖ R ch (k + 1) δ.1 i l)

def TorsT0 : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B)
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
  (p c : ℕ) (M : ℕ → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : ∀ k, (M k).X ≃ₗ[A] (FIx L s S β k → B))
  (bd : ∀ k, ProfiniteCoefficientModule.Hom (M (k + 1)) (M k)),
  FHyp L s S ϖ 𝔪 R ch →
  (∀ k, IsDistributionModule ϖ 𝔪 (formMonomialDegree L s S k) (fun γ => fKer L s S ϖ R ch k γ.1) (M k) (ε k)) →
  (∀ k x j', ε k ((bd k).1 x) j' = pair ϖ (dMat L s S ϖ k j') (ε (k + 1) x)) →
  (∀ c', ∃ (k₀ : PositiveRootVariables L S → B) (M' : PositiveRootVariables L S → PositiveRootVariables L S → B), ∀ v,
    ((ch L.t0 c').2 v : MvPowerSeries (PositiveRootVariables L S) B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (algebraMap A B ϖ * M' v w) * MvPowerSeries.X w) →
  (∀ m : ℕ, ∃ a : B, ((m : B) + 1) * a = algebraMap A B ϖ ^ (m + 1) * (p : B) ^ c) →
  (∀ x, (∀ j : FIx L s S β 0, j.1.2 = 0 → ε 0 x j = 0) →
    ((p : ℕ) : A) ^ c • (M 0).act ⟨L.t0, L.t0_mem⟩ x ∈ LinearMap.range (bd 0).1) ∧
  ∀ k, ∀ x ∈ LinearMap.ker (bd k).1,
    ((p : ℕ) : A) ^ c • (M (k + 1)).act ⟨L.t0, L.t0_mem⟩ x ∈ LinearMap.range (bd (k + 1)).1

end PhiModuleTheory.O
