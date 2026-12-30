import Gln.Reciprocity.RegularWeight.Families.Classicality.PoincareStatements
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

def kron {Γ β₁ β B : Type} [Mul B] (R₁ : Γ → Matrix β₁ β₁ B) (R₂ : Γ → Matrix β β B) :
    Γ → Matrix (β₁ × β) (β₁ × β) B :=
  fun γ x y => R₁ γ x.1 y.1 * R₂ γ x.2 y.2

def ChainOf {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (P : ProfiniteCoefficientModule A Δ → Prop) : Prop :=
  ∃ (n : ℕ) (Mc G : ℕ → ProfiniteCoefficientModule A Δ), Mc 0 = M ∧ Subsingleton (Mc n).X ∧ (∀ j < n, P (G j)) ∧
    ∀ j < n, ProfiniteCoefficientModule.ShortExactExists (Mc (j + 1)) (Mc j) (G j) ∨ ProfiniteCoefficientModule.ShortExactExists (G j) (Mc j) (Mc (j + 1))

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def PieceW (lam i : L.Emb → Fin L.m → ℤ) : Prop := (∀ e, DomLe (i e) (lam e) ∧ InBox (i e) (lam e)) ∧ ∀ e, e ∉ S → i e = lam e

def clMat [IsLocalRing O] (hh : Hyp L s) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e))
    (S' : Finset L.Emb) (hU : ChangeOfWeight.LoFn.LowUp L s S') {β : Type} (bs : Module.Basis β O (ChangeOfWeight.LoCm.classicalSpace lam s S'))
    (B : Type) [CommRing B] [Algebra O B] : L.IntegralMatrix₂ → Matrix β β B := by
  classical
  exact fun γ b' b => if h : γ ∈ L.IwahoriTorusMonoid then algebraMap O B
    (bs.repr (ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s S' hU ⟨γ, h⟩ (bs b)) b') else 0

def IsPart (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
    (β : Type) [Fintype β] [DecidableEq β] (lam i : L.Emb → Fin L.m → ℤ) (R : L.IntegralMatrix₂ → Matrix β β B)
    (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) : Prop :=
  ∃ (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)),
    Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K ∧
    IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε ∧
    ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (fun p => twW L s S B lam i γ.1 p • R γ.1) (K γ)
end

open Classical in
def PassOne : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β β₁ : Type) [Fintype β] [DecidableEq β]
  [Fintype β₁] [DecidableEq β₁] (lam : L.Emb → Fin L.m → ℤ) (RA : L.IntegralMatrix₂ → Matrix β β B)
  (hh : Hyp L s) (hlam : ∀ e, Antitone (lam e)) (hU : ChangeOfWeight.LoFn.LowUp L s S)
  (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
  (M : ℕ → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : ∀ k, (M k).X ≃ₗ[A] (FIx L s S (β₁ × β) k → B)) (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)),
  T.ClaimMat → Function.Injective (algebraMap O B) → IsNoetherianRing B → IsPrincipalIdealRing O →
  (∃ ϖO : O, algebraMap O B ϖO = algebraMap A B ϖ ∧ ∀ e, ϖO ∣ L.τ e L.ϖp) →
  FHyp L s S ϖ 𝔪 (kron (clMat L s hh lam hlam S hU bs B) RA) ch →
  (RA 1 = 1) → (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, RA (γ * γ') = RA γ' * RA γ) →
  (∀ k, IsDistributionModule ϖ 𝔪 (formMonomialDegree L s S k) (fun γ => fKer L s S ϖ (kron (clMat L s hh lam hlam S hU bs B) RA) ch k γ.1)
    (M k) (ε k)) →
  Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP →
  IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) KP P εP →
  (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (clW B β (fun e : S => lam e) RA γ.1) (KP γ)) →
  (∀ k, 1 ≤ k → ChainOf (M k) fun G => ∃ i, PieceW L S lam i ∧ (∃ e ∈ S, i e ≠ lam e) ∧
    IsPart L s S A ϖ 𝔪 B β lam i RA G) ∧
  ∃ (Q : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ι : ProfiniteCoefficientModule.Hom P (M 0)) (q : ProfiniteCoefficientModule.Hom (M 0) Q), ProfiniteCoefficientModule.Ses ι q ∧
    (∀ x (j : FIx L s S (β₁ × β) 0) T, Rows ϖ (cosetMonomialValue L s S B)
      (fun p b => if p.1 = j.1.1 ∧ b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
        algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) else 0) T →
      ε 0 (ι.1 x) j = pair ϖ T (εP x)) ∧
    ChainOf Q fun G => ∃ i, PieceW L S lam i ∧ (∃ e ∈ S, i e ≠ lam e) ∧ IsPart L s S A ϖ 𝔪 B β lam i RA G

def PartGen : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra O B] (β : Type) [Fintype β] [DecidableEq β] (lam lamA i : L.Emb → Fin L.m → ℤ)
  (hh : Hyp L s) (hlamA : ∀ e, Antitone (lamA e)) (hU : ChangeOfWeight.LoFn.LowUp L s Sᶜ)
  (bs : Module.Basis β O (ChangeOfWeight.LoCm.classicalSpace lamA s Sᶜ)) (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp) (u : A) (p : ℕ) (ϖO : O) (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
  T.ClaimMat → Function.Injective (algebraMap O B) → IsNoetherianRing A → IsNoetherianRing B →
  algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) → ϖ ∈ 𝔪 →
  IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B → (∀ k, Finite (B ⧸ (𝔪 ^ k).map (algebraMap A B))) →
  ChangeOfWeight.LoFn.LowUp L s Finset.univ →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → (∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) → IsUniformizerNormalization u p →
  (∃ c : ℕ, ∀ n : ℕ, ∃ a : B, ((n : B) + 1) * a = algebraMap A B ϖ ^ (n + 1) * (p : B) ^ c) →
  IsPrincipalIdealRing O → (∀ e, e ∉ S → lam e = lamA e) → PieceW L S lam i →
  IsPart L s S A ϖ 𝔪 B β lam i (clMat L s hh lamA hlamA Sᶜ hU bs B) P →
  Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ w, (∀ e ∈ S, w e = i e) ∧ (∀ e, e ∉ S → DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) ∧
    IsBad L s A ϖ 𝔪 B lam w M') P

def FHypEx : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (ϖO : O),
  Hyp L s → T.ClaimMat → Function.Injective (algebraMap O B) → algebraMap O B ϖO = algebraMap A B ϖ →
  (∀ e, ϖO ∣ L.τ e L.ϖp) → ϖ ∈ 𝔪 → (∀ k, Finite (B ⧸ (𝔪 ^ k).map (algebraMap A B))) →
  algebraMap A B ϖ ≠ 0 → R 1 = 1 → (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, R (γ * γ') = R γ' * R γ) →
  ∃ ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)),
    FHyp L s S ϖ 𝔪 R ch ∧ ∀ c', ∃ (k₀ : PositiveRootVariables L S → B) (M' : PositiveRootVariables L S → PositiveRootVariables L S → B), ∀ v,
      ((ch L.t0 c').2 v : MvPowerSeries (PositiveRootVariables L S) B) =
        MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (algebraMap A B ϖ * M' v w) * MvPowerSeries.X w

open Classical in
def cosetBasisFunction {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (B : Type) [CommRing B]
    [Algebra O B] {β β₁ : Type} (lam : L.Emb → Fin L.m → ℤ) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S))
    (cb : Cos L s × β₁ × β) : Pt L s S → β → B :=
  fun p b => if p.1 = cb.1 ∧ b = cb.2.2 then algebraMap O B ((bs cb.2.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) else 0

def SatLev : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra O B] (β β₁ : Type) [Fintype β] [DecidableEq β] [Fintype β₁] [DecidableEq β₁]
  (lam : L.Emb → Fin L.m → ℤ) (RA : L.IntegralMatrix₂ → Matrix β β B) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S))
  (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B))
  (p : ℕ) (ϖO : O),
  Hyp L s → Function.Injective (algebraMap O B) → (∀ d : O, d ≠ 0 → ∃ n : ℕ, d ∣ (p : O) ^ n) →
  algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) → (∀ e, Antitone (lam e)) →
  Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP →
  IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) KP P εP →
  (∃ c : ℕ, ∀ w : Cos L s × β₁ × β → B, ∃ x : P.X, ∀ cb T, Rows ϖ (cosetMonomialValue L s S B) (cosetBasisFunction L s S B lam bs cb) T →
    pair ϖ T (εP x) = (p : B) ^ c * w cb) ∧
  AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (Set.range (cosetBasisFunction L s S B lam bs)) =
    AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (clV (s := s) (S := S) B β (fun e : S => lam e) s)

def ClassicalAnnihilatorChain₂ : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra O B] (β : Type) [Fintype β] [DecidableEq β] (lam : L.Emb → Fin L.m → ℤ)
  (RA : L.IntegralMatrix₂ → Matrix β β B) (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
  (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)) (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U)
  (t : Tp) (ϖO : O),
  Hyp L s → T.ClaimMat → Function.Injective (algebraMap O B) → algebraMap O B ϖO = algebraMap A B ϖ →
  (∀ e, ϖO ∣ L.τ e L.ϖp) → (∀ e, Antitone (lam e)) →
  Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP →
  IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) KP P εP →
  (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (clW B β (fun e : S => lam e) RA γ.1) (KP γ)) →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → (∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) →
  ∃ (N : ℕ → Submodule A P.X) (hN : ∀ r, IsStableSubmodule₅ P (N r)),
    (∀ r, (N r : Set P.X) = AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (clV (s := s) (S := S) B β (fun e : S => lam e) r)) ∧
    (∀ r < s, N (r + 1) ≤ N r) ∧ ∀ r < s, ∀ δ, 𝔇.cls δ = t → ∀ x ∈ N r, P.act δ x ∈ N (r + 1)

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S D : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] [Algebra O B] (ϖ : A)
abbrev VariableSubsetsOfCard (k : ℕ) : Type := {K : Finset (PositiveRootVariables L S) // K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D}
abbrev FxD (β : Type) (k : ℕ) : Type := CosetMonomialIndex L s S × (β × VariableSubsetsOfCard L S D k)
def partialFormDegree {β : Type} (k : ℕ) (j : FxD L s S D β k) : ℕ := monomialWeightedDegree₂ L s S j.1 + ∑ v ∈ j.2.2.1, wv L S v
def OnlyIn (P : PositiveRootVariables L S → Prop) (f : MvPowerSeries (PositiveRootVariables L S) B) : Prop :=
  ∀ l, MvPowerSeries.coeff l f ≠ 0 → ∀ v, l v ≠ 0 → P v
open Classical in
def partialFormKernel [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β : Type}
    (R : L.IntegralMatrix₂ → Matrix β β B) (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (k : ℕ) (γ : L.IntegralMatrix₂) (j l : FxD L s S D β k) : B :=
  if (ch γ l.1.1).1 = j.1.1 then
    R γ l.2.1 j.2.1 * MvPowerSeries.coeff l.1.2
      ((g γ l.1.1 * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2 (bForm L S ϖ j.1.2 j.2.2.1) l.2.2.1 :
        RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B)
  else 0
open Classical in
def partialDeRhamMatrix₂ [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type} (k : ℕ) (j : FxD L s S D β k)
    (l : FxD L s S D β (k + 1)) : B :=
  if l.1.1 = j.1.1 ∧ l.2.1 = j.2.1 then
    MvPowerSeries.coeff l.1.2 ((dRes (bForm (B := B) L S ϖ j.1.2 j.2.2.1) l.2.2.1 : MvPowerSeries (PositiveRootVariables L S) B))
  else 0
def evP (f : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (p : Pt L s S) : B :=
  evF (Ideal.span {algebraMap A B ϖ}) (f : MvPowerSeries (PositiveRootVariables L S) B) fun w => algebraMap O B (p.2 w.1 w.2)
end

structure PartialFormHypotheses {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
    (S D : Finset L.Emb) {A : Type} [CommRing A] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B]
    [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] (R : L.IntegralMatrix₂ → Matrix β β B)
    (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) : Prop where
  base : FHyp L s S ϖ 𝔪 R ch
  spl : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ c v, OnlyIn L S (fun w => w.1 = v.1) ((ch γ c).2 v : MvPowerSeries (PositiveRootVariables L S) B)
  par : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ c, OnlyIn L S (fun w => w.1.1 ∉ D) (g γ c : MvPowerSeries (PositiveRootVariables L S) B)
  weight_bound_zero : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ c, HasWeightedBound (algebraMap A B ϖ) (wv L S) 0 (g γ c : MvPowerSeries (PositiveRootVariables L S) B)
  gone : ∀ c, g 1 c = 1
  evalMul₂ : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, evP L s S ϖ (g (γ * γ') p.1) p =
    evP L s S ϖ (g γ' p.1) p * evP L s S ϖ (g γ (ptAct γ' p).1) (ptAct γ' p)

def FormKerD : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
  PartialFormHypotheses L s S D ϖ 𝔪 R g ch →
  ∀ k, Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (FxD L s S D β k) (partialFormDegree L s S D k) (fun γ => partialFormKernel L s S D ϖ R g ch k γ.1)

def PartialDeRhamDifferentialEquivariant : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
  PartialFormHypotheses L s S D ϖ 𝔪 R g ch → ∀ k,
  (∀ j' : FxD L s S D β k, IsNull (Ideal.span {algebraMap A B ϖ}) (partialDeRhamMatrix₂ (B := B) L s S D ϖ k j')) ∧
  (∀ (j' : FxD L s S D β k) (j : FxD L s S D β (k + 1)), partialFormDegree L s S D k j' ≠ partialFormDegree L s S D (k + 1) j →
    partialDeRhamMatrix₂ (B := B) L s S D ϖ k j' j = 0) ∧
  (∀ (j : FxD L s S D β k) (x : FxD L s S D β (k + 1 + 1) → B),
    pair ϖ (partialDeRhamMatrix₂ L s S D ϖ k j) (fun i => pair ϖ (partialDeRhamMatrix₂ L s S D ϖ (k + 1) i) x) = 0) ∧
  ∀ (δ : L.IwahoriTorusMonoid) (j' : FxD L s S D β k) (l : FxD L s S D β (k + 1)),
    pair ϖ (partialFormKernel L s S D ϖ R g ch k δ.1 j') (fun i => partialDeRhamMatrix₂ L s S D ϖ k i l) =
      pair ϖ (partialDeRhamMatrix₂ L s S D ϖ k j') (fun i => partialFormKernel L s S D ϖ R g ch (k + 1) δ.1 i l)

def PartialDeRhamHomotopy : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
  (p c : ℕ) (M : ℕ → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : ∀ k, (M k).X ≃ₗ[A] (FxD L s S D β k → B))
  (bd : ∀ k, ProfiniteCoefficientModule.Hom (M (k + 1)) (M k)),
  PartialFormHypotheses L s S D ϖ 𝔪 R g ch →
  (∀ k, IsDistributionModule ϖ 𝔪 (partialFormDegree L s S D k) (fun γ => partialFormKernel L s S D ϖ R g ch k γ.1) (M k) (ε k)) →
  (∀ k x j', ε k ((bd k).1 x) j' = pair ϖ (partialDeRhamMatrix₂ L s S D ϖ k j') (ε (k + 1) x)) →
  (∀ c', ∃ (k₀ : PositiveRootVariables L S → B) (M' : PositiveRootVariables L S → PositiveRootVariables L S → B), ∀ v,
    ((ch L.t0 c').2 v : MvPowerSeries (PositiveRootVariables L S) B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (algebraMap A B ϖ * M' v w) * MvPowerSeries.X w) →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) →
  (∀ m : ℕ, ∃ a : B, ((m : B) + 1) * a = algebraMap A B ϖ ^ (m + 1) * (p : B) ^ c) →
  (∀ x, (∀ j : FxD L s S D β 0, (∀ v : PositiveRootVariables L S, v.1.1 ∈ D → j.1.2 v = 0) → ε 0 x j = 0) →
    ((p : ℕ) : A) ^ c • (M 0).act ⟨L.t0, L.t0_mem⟩ x ∈ LinearMap.range (bd 0).1) ∧
  ∀ k, ∀ x ∈ LinearMap.ker (bd k).1,
    ((p : ℕ) : A) ^ c • (M (k + 1)).act ⟨L.t0, L.t0_mem⟩ x ∈ LinearMap.range (bd (k + 1)).1

def PartialFormKernelRepresents : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
  PartialFormHypotheses L s S D ϖ 𝔪 R g ch → ∀ k (γ : L.IwahoriTorusMonoid),
  Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1)
    (fun p (y x : β × VariableSubsetsOfCard L S D k) => evP L s S ϖ (g γ.1 p.1) p * R γ.1 y.1 x.1 *
      finsetMinor (fun v w => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ.1 p.1).2 v w) p) x.2.1 y.2.1)
    (partialFormKernel L s S D ϖ R g ch k γ.1)

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
def IsPolynomialOnCosets {B : Type} [CommRing B] [Algebra O B] (f : Pt L s S → B) : Prop :=
  ∀ c, ∃ q : MvPolynomial (PositiveRootVariables L S) B, ∀ p : Pt L s S, p.1 = c →
    f p = MvPolynomial.eval (fun w => algebraMap O B (p.2 w.1 w.2)) q
def resP {D : Finset L.Emb} (h : D ⊆ S) (p : Pt L s S) : Pt L s D := (p.1, fun e => p.2 ⟨e.1, h e.2⟩)
def rtW (v : PositiveRootVariables L S) : L.Emb → Fin L.m → ℤ := fun e k =>
  if e = v.1.1 then (if k = v.2.1.1.rev then 1 else 0) - (if k = v.2.1.2.rev then 1 else 0) else 0
def offD (D : Finset L.Emb) (i : L.Emb → Fin L.m → ℤ) : L.Emb → Fin L.m → ℤ := fun e => if e ∈ D then 0 else i e
end

def GaugeFlag : Prop := ∀ (F : Type) [Field F] (O : Subring F) (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  (β β' : Type) [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β'] (n : ℕ) (d : β → ℕ)
  (deg : CosetMonomialIndex L s S × β → ℕ) (W : L.IwahoriTorusMonoid → Pt L s S → Matrix β β B) (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
  (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B))
  (G : Pt L s S → Matrix (Fin n × β') β B) (G' : Pt L s S → Matrix β (Fin n × β') B)
  (Wd : Fin n → L.IwahoriTorusMonoid → Pt L s S → Matrix β' β' B) (Kd : Fin n → L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β' → CosetMonomialIndex L s S × β' → B)
  (P : Fin n → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (εP : ∀ a, (P a).X ≃ₗ[A] (CosetMonomialIndex L s S × β' → B)),
  (∀ c : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
    (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * cosetMonomialValue L s S B l p) 0) → c = 0) →
  (∀ jb, deg jb = monomialWeightedDegree₂ L s S jb.1 + d jb.2) → Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) deg K → IsDistributionModule ϖ 𝔪 deg K M ε →
  (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (W γ) (K γ)) →
  (∀ a, Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β') (fun jb => monomialWeightedDegree₂ L s S jb.1) (Kd a) ∧
    IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) (Kd a) (P a) (εP a) ∧
    ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (Wd a γ) (Kd a γ)) →
  (∀ x y, IsPolynomialOnCosets L s S (fun p => G p x y) ∧ IsPolynomialOnCosets L s S fun p => G' p y x) →
  (∀ p, G p * G' p = 1 ∧ G' p * G p = 1) →
  (∀ (γ : L.IwahoriTorusMonoid) p a' a b' b, (a' < a → (G p * W γ p * G' (ptAct γ.1 p)) (a', b') (a, b) = 0) ∧
    (G p * W γ p * G' (ptAct γ.1 p)) (a, b') (a, b) = Wd a γ p b' b) →
  ChainOf M (fun X => ∃ a, X = P a) ∧ ∀ a₀ : Fin n, (∀ a, a₀ ≤ a) →
    ∃ (Q : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ι : ProfiniteCoefficientModule.Hom (P a₀) M) (q : ProfiniteCoefficientModule.Hom M Q), ProfiniteCoefficientModule.Ses ι q ∧
      (∀ x (j : CosetMonomialIndex L s S × β) T, Rows ϖ (cosetMonomialValue L s S B) (fun p b' => G p (a₀, b') j.2 * cosetMonomialValue L s S B j.1 p) T →
        ε (ι.1 x) j = pair ϖ T (εP a₀ x)) ∧ ChainOf Q fun X => ∃ a, a ≠ a₀ ∧ X = P a

def VGauge : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (D : Finset L.Emb) (β₁ : Type) [Fintype β₁] [DecidableEq β₁] (lam : L.Emb → Fin L.m → ℤ) (hh : Hyp L s)
  (hlam : ∀ e, Antitone (lam e)) (hU : ChangeOfWeight.LoFn.LowUp L s D) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s D)),
  IsPrincipalIdealRing O →
  ∃ (n : ℕ) (μ : Fin n → L.Emb → Fin L.m → ℤ) (G : Pt L s D → Matrix (Fin n) β₁ O)
    (G' : Pt L s D → Matrix β₁ (Fin n) O) (a₀ : Fin n),
    (∀ x y, IsPolynomialOnCosets L s D (fun p => G p x y) ∧ IsPolynomialOnCosets L s D fun p => G' p y x) ∧
    (∀ p, G p * G' p = 1 ∧ G' p * G p = 1) ∧
    (∀ γ ∈ L.IwahoriTorusMonoid, ∀ p a' a, (a' < a → (G p * clMat L s hh lam hlam D hU bs O γ * G' (ptAct γ p)) a' a = 0) ∧
      (G p * clMat L s hh lam hlam D hU bs O γ * G' (ptAct γ p)) a a = twW L s D O lam (μ a) γ p) ∧
    (∀ a, PieceW L D lam (μ a) ∧ ∀ e k, ∃ x y, lam e x ≤ μ a e k ∧ μ a e k ≤ lam e y) ∧ (∀ a, a₀ ≤ a) ∧ μ a₀ = lam ∧ (∀ a, a ≠ a₀ → ∃ e ∈ D, μ a e ≠ lam e) ∧
    ∀ p b, G p a₀ b = (bs b : ChangeOfWeight.LoFn.PointFunctionSpace L s D O) p

def JGauge : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
  PartialFormHypotheses L s S D ϖ 𝔪 R g ch → IsDomain B → Function.Injective (algebraMap O B) → ChangeOfWeight.LoFn.LowUp L s S →
  ∃ H H' : Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B,
    (∀ v w, IsPolynomialOnCosets L s S (fun p => H p v w) ∧ IsPolynomialOnCosets L s S fun p => H' p v w) ∧
    (∀ p, H p * H' p = 1 ∧ H' p * H p = 1) ∧ (∀ p v w, v.1 ≠ w.1 → H p v w = 0 ∧ H' p v w = 0) ∧
    ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p v w,
      (v ≠ w → ¬ wv L S v < wv L S w → (H (ptAct γ p) * (Matrix.of fun x y =>
        evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 x y) p) * H' p) v w = 0) ∧
      (H (ptAct γ p) * (Matrix.of fun x y =>
        evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 x y) p) * H' p) v v =
        twW L s S B 0 (rtW L S v) γ p

def PartEx : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra O B] (β : Type) [Fintype β] [DecidableEq β] (lam i : L.Emb → Fin L.m → ℤ)
  (R : L.IntegralMatrix₂ → Matrix β β B) (ϖO : O),
  Hyp L s → T.ClaimMat → algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) → ϖ ∈ 𝔪 →
  IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B → (∀ k, Finite (B ⧸ (𝔪 ^ k).map (algebraMap A B))) →
  algebraMap A B ϖ ≠ 0 → Function.Injective (algebraMap O B) → ChangeOfWeight.LoFn.LowUp L s S →
  R 1 = 1 → (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, R (γ * γ') = R γ' * R γ) → (∀ e ∈ S, DomLe (i e) (lam e)) →
  ∃ M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, IsPart L s S A ϖ 𝔪 B β lam i R M

def ChartD : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β : Type) [Fintype β] [DecidableEq β]
  (R : L.IntegralMatrix₂ → Matrix β β B) (lam i : L.Emb → Fin L.m → ℤ) (ϖO : O),
  Hyp L s → T.ClaimMat → Function.Injective (algebraMap O B) → algebraMap O B ϖO = algebraMap A B ϖ →
  (∀ e, ϖO ∣ L.τ e L.ϖp) → ϖ ∈ 𝔪 → (∀ k, Finite (B ⧸ (𝔪 ^ k).map (algebraMap A B))) →
  algebraMap A B ϖ ≠ 0 → R 1 = 1 → (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, R (γ * γ') = R γ' * R γ) →
  ChangeOfWeight.LoFn.LowUp L s S → (∀ e, e ∉ D → DomLe (i e) (lam e)) →
  ∃ (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))),
    PartialFormHypotheses L s S D ϖ 𝔪 R g ch ∧
    (∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, evP L s S ϖ (g γ p.1) p = twW L s S B (offD L D lam) (offD L D i) γ p) ∧
    ∀ c', ∃ (k₀ : PositiveRootVariables L S → B) (M' : PositiveRootVariables L S → PositiveRootVariables L S → B), ∀ v,
      ((ch L.t0 c').2 v : MvPowerSeries (PositiveRootVariables L S) B) =
        MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (algebraMap A B ϖ * M' v w) * MvPowerSeries.X w

def PartialFormsFlag : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S D : Finset L.Emb) (hD : D ⊆ S) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (β β₁ : Type) [Fintype β] [DecidableEq β]
  [Fintype β₁] [DecidableEq β₁] (lam lamA i : L.Emb → Fin L.m → ℤ) (RA : L.IntegralMatrix₂ → Matrix β β B)
  (hh : Hyp L s) (hlamA : ∀ e, Antitone (lamA e)) (hU : ChangeOfWeight.LoFn.LowUp L s D)
  (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lamA s D))
  (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
  (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) (ϖO : O),
  T.ClaimMat → Function.Injective (algebraMap O B) → IsPrincipalIdealRing O → ChangeOfWeight.LoFn.LowUp L s S →
  algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) →
  PartialFormHypotheses L s S D ϖ 𝔪 (kron (clMat L s hh lamA hlamA D hU bs B) RA) g ch →
  RA 1 = 1 → (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, RA (γ * γ') = RA γ' * RA γ) →
  (∀ e ∈ D, lam e = lamA e) → (∀ e ∈ D, i e = lam e) → (∀ e, e ∉ D → DomLe (i e) (lam e)) →
  (∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, evP L s S ϖ (g γ p.1) p = twW L s S B (offD L D lam) (offD L D i) γ p) →
  ∀ (k : ℕ) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (FxD L s S D (β₁ × β) k → B)),
  IsDistributionModule ϖ 𝔪 (partialFormDegree L s S D k)
    (fun γ => partialFormKernel L s S D ϖ (kron (clMat L s hh lamA hlamA D hU bs B) RA) g ch k γ.1) M ε →
  (ChainOf M fun X => ∃ w, (∀ e, e ∉ D → w e = i e) ∧ (∀ e ∈ D, DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) ∧
    (1 ≤ k → ∃ e ∈ D, w e ≠ lam e) ∧ IsPart L s S A ϖ 𝔪 B β lam w RA X) ∧
  (k = 0 → ∀ (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
    (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)),
    Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP →
    IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) KP P εP →
    (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1)
      (fun p => twW L s S B lam i γ.1 p • RA γ.1) (KP γ)) →
    ∃ (Q : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ι : ProfiniteCoefficientModule.Hom P M) (q : ProfiniteCoefficientModule.Hom M Q), ProfiniteCoefficientModule.Ses ι q ∧
      (∀ x (j : FxD L s S D (β₁ × β) k) T, Rows ϖ (cosetMonomialValue L s S B)
        (fun p b => if b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
          algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s D O) (resP L s S hD p)) else 0) T →
        ε (ι.1 x) j = pair ϖ T (εP x)) ∧
      ChainOf Q fun X => ∃ w, (∀ e, e ∉ D → w e = i e) ∧
        (∀ e ∈ D, DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) ∧ (∃ e ∈ D, w e ≠ lam e) ∧
        IsPart L s S A ϖ 𝔪 B β lam w RA X)

end PhiModuleTheory.O
end
end
