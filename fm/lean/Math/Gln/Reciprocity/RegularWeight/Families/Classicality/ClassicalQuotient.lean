import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.AnalyticWeight
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.CoefficientModule
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice

def kapPow {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Type} [Fintype J] (μ : J → ℤ) :
    (J → Oˣ) →* Aˣ where
  toFun u := ∏ j, Units.map (algebraMap O A).toMonoidHom (u j) ^ μ j
  map_one' := by simp
  map_mul' u v := by simp [mul_zpow, Finset.prod_mul_distrib]
def KapAlg : Prop := ∀ (O A : Type) [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A] (ϖ : O) (c : ℕ)
  (J : Type) [Fintype J] (μ : J → ℤ), IsAdicComplete (Ideal.span {ϖ}) O →
  IsAdicComplete (IsLocalRing.maximalIdeal A) A → algebraMap O A ϖ ∈ IsLocalRing.maximalIdeal A →
  LoFn.IsAnalyticJointWeight O A ϖ c (⊤ : Subgroup (J → Oˣ)) ((kapPow μ).comp (⊤ : Subgroup (J → Oˣ)).subtype)

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
def levelCoset (r : ℕ) (p : Pt L s S) : Cos L r := Quotient.mk (cosSetoid L r) ⟨p.1.rep, p.1.rep_uni⟩
def pointMatrixIntegral₂ (p : Pt L s S) (e : S) : Matrix (Fin L.m) (Fin L.m) O :=
  (L.τ e).mapMatrix p.1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)
def clV (B : Type) [CommRing B] [Algebra O B] (β : Type) [DecidableEq β] (μ : S → Fin L.m → ℤ) (r : ℕ) :
    Set (Pt L s S → β → B) :=
  {f | ∃ (φ : Cos L r → B) (c : ∀ e : S, Mono (wMult (μ e))) (b₀ : β), f = fun p b =>
    if b = b₀ then φ (levelCoset r p) * ∏ e : S, algebraMap O B (minorMonomial (wMult (μ e)) (c e) (pointMatrixIntegral₂ p e)) else 0}
def upt (γ : L.IntegralMatrix₂) (p : Pt L s S) : S × Fin L.m → Oˣ := LoFn.lowerDiagonalUnits γ p
def clW (B : Type) [CommRing B] [Algebra O B] (β : Type) (μ : S → Fin L.m → ℤ) (R : L.IntegralMatrix₂ → Matrix β β B)
    (γ : L.IntegralMatrix₂) (p : Pt L s S) : Matrix β β B :=
  ((kapPow (A := B) fun q : S × Fin L.m => μ q.1 q.2.rev) (upt γ p) : B) • R γ
end

def ClSt : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  (B : Type) [CommRing B] [IsDomain B] [Algebra O B] (β : Type) [Fintype β] [DecidableEq β] (μ : S → Fin L.m → ℤ)
  (R : L.IntegralMatrix₂ → Matrix β β B), Hyp L s → (∀ e, Antitone (μ e)) → Function.Injective (algebraMap O B) →
  (∀ γ ∈ L.IwahoriSet₂, ∀ r ≤ s, ∀ f ∈ clV B β μ r, ∃ z : B, z ≠ 0 ∧
    (z • fun p b' => ∑ b, clW B β μ R γ p b' b * f (ptAct γ p) b) ∈ Submodule.span B (clV (s := s) (S := S) B β μ r)) ∧
  (∀ g ∈ L.TpS, ∀ r ≤ s, ∀ f ∈ clV B β μ r, ∃ z : B, z ≠ 0 ∧
    (z • fun p b' => ∑ b, clW B β μ R g p b' b * f (ptAct g p) b) ∈
      Submodule.span B (clV (s := s) (S := S) B β μ r)) ∧
  ∀ r < s, ∀ f ∈ clV B β μ (r + 1), ∃ z : B, z ≠ 0 ∧
    (z • fun p b' => ∑ b, clW B β μ R L.t0 p b' b * f (ptAct L.t0 p) b) ∈
      Submodule.span B (clV (s := s) (S := S) B β μ r)
def ClLow : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  (B : Type) [CommRing B] [IsDomain B] [Algebra O B] (β : Type) [DecidableEq β] (μ : S → Fin L.m → ℤ) (a : ℕ),
  Hyp L s → (∀ e, Antitone (μ e)) → Function.Injective (algebraMap O B) →
  (∀ e (k : Fin L.m), (k : ℕ) + 1 < L.m → a ≤ wMult (μ e) k) →
  ∀ (j : CosetMonomialIndex L s S) (b₀ : β), monomialWeightedDegree₂ L s S j < a → ∃ z : B, z ≠ 0 ∧
    (z • fun p b => if b = b₀ then cosetMonomialValue L s S B j p else 0) ∈ Submodule.span B (clV (s := s) (S := S) B β μ s)

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice

def ClassicalQuotientSmallSlope : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  (β : Type) [Fintype β] [DecidableEq β] (μ : S → Fin L.m → ℤ) (R : L.IntegralMatrix₂ → Matrix β β B)
  (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B))
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp) (u : A) (p a h e : ℕ),
  Hyp L s → (∀ e, Antitone (μ e)) → Function.Injective (algebraMap O B) →
  ∀ ϖO : O, algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) →
  Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K → IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε →
  (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (clW B β μ R γ.1) (K γ)) →
  (∀ j l, K ⟨L.t0, L.t0_mem⟩ j l ∈ Ideal.span {algebraMap A B ϖ ^ monomialWeightedDegree₂ L s S l.1} ∧
    (monomialWeightedDegree₂ L s S j.1 < monomialWeightedDegree₂ L s S l.1 → K ⟨L.t0, L.t0_mem⟩ j l = 0)) →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → (∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) →
  (∀ e (k : Fin L.m), (k : ℕ) + 1 < L.m → a ≤ wMult (μ e) k) →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) → h < a → (∃ v : Aˣ, u = ϖ ^ h * v) → 0 < e →
  (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) →
  ∃ (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N),
    (N : Set M.X) = AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) M ε (clV (s := s) (S := S) B β μ 0) ∧
    Gen (SmallSl 𝔇 t u p) (stableSubmoduleFiltered M N hN) ∧ ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M N hN) M (stableQuotientFiltered M N hN)

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

open Classical in
def uniformizerExponent (ϖ : O) (x : F) : ℕ := if h : ChangeOfWeight.LoFn.UpForm ϖ x then h.choose_spec.choose else 0

def twW (B : Type) [CommRing B] [Algebra O B] (lam i : L.Emb → Fin L.m → ℤ) (γ : L.IntegralMatrix₂) (p : Pt L s S) : B :=
  ((kapPow (A := B) fun q : S × Fin L.m => i q.1 q.2.rev) (upt γ p) : B) *
    ∏ e : S, algebraMap O B (L.τ e L.ϖp) ^
      (∑ k : Fin L.m, (i e k.rev - lam e k.rev) * (uniformizerExponent (L.τ e L.ϖp) (lowB γ p e k k) : ℤ)).toNat
end

def DomLe {m : ℕ} (b a : Fin m → ℤ) : Prop :=
  (∑ k, b k = ∑ k, a k) ∧ ∀ r : Fin m, ∑ k ∈ Finset.univ.filter (· ≤ r), b k ≤ ∑ k ∈ Finset.univ.filter (· ≤ r), a k

def InBox {m : ℕ} (b a : Fin m → ℤ) : Prop := ∀ k, ∃ x y, a x - m ≤ b k ∧ b k ≤ a y + m

def BadWeights {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S : Finset L.Emb) (lam i : L.Emb → Fin L.m → ℤ) : Prop :=
  (∃ e ∈ S, i e ≠ lam e) ∧ ∀ e, DomLe (i e) (lam e) ∧ InBox (i e) (lam e)

def IsBad {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (A : Type) [CommRing A] (ϖ : A)
    (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B] (lam i : L.Emb → Fin L.m → ℤ)
    (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) : Prop :=
  ∃ (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s Finset.univ × Unit → CosetMonomialIndex L s Finset.univ × Unit → B)
    (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s Finset.univ × Unit → B)),
    Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ L s Finset.univ jb.1) K ∧
    IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s Finset.univ jb.1) K M ε ∧
    ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s Finset.univ B) (ptAct γ.1)
      (fun p _ _ => twW L s Finset.univ B lam i γ.1 p) (K γ)

def BadEx : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  (lam i : L.Emb → Fin L.m → ℤ) (ϖO : O),
  Hyp L s → T.ClaimMat → algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) → ϖ ∈ 𝔪 →
  IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B → (∀ k, Finite (B ⧸ (𝔪 ^ k).map (algebraMap A B))) →
  algebraMap A B ϖ ≠ 0 → Function.Injective (algebraMap O B) →
  ChangeOfWeight.LoFn.LowUp L s Finset.univ → (∀ e, DomLe (i e) (lam e)) → ∃ M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, IsBad L s A ϖ 𝔪 B lam i M

def ClEnd : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (S : Finset L.Emb) (A : Type) [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra O B] (β : Type) [Fintype β] [DecidableEq β] (lam : L.Emb → Fin L.m → ℤ)
  (R : L.IntegralMatrix₂ → Matrix β β B) (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)) (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U)
  (t : Tp) (u : A) (p : ℕ) (Bad : (L.Emb → Fin L.m → ℤ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (hh : Hyp L s)
  (hlam : ∀ e, Antitone (lam e)) (hU : ChangeOfWeight.LoFn.LowUp L s Sᶜ) (bs : Module.Basis β O (ChangeOfWeight.LoCm.classicalSpace lam s Sᶜ))
  (ϖO : O),
  T.ClaimMat → Function.Injective (algebraMap O B) → IsNoetherianRing A → IsNoetherianRing B →
  Module.Finite A B → IsPrincipalIdealRing O → ChangeOfWeight.LoFn.LowUp L s Finset.univ →
  (∀ d : O, d ≠ 0 → ∃ n : ℕ, d ∣ (p : O) ^ n) →
  algebraMap O B ϖO = algebraMap A B ϖ → (∀ e, ϖO ∣ L.τ e L.ϖp) →
  (∀ γ : L.IwahoriTorusMonoid, ∀ b' b, R γ.1 b' b = algebraMap O B
    (bs.repr (ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s Sᶜ hU γ (bs b)) b')) →
  Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K →
  IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε →
  (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (clW B β (fun e : S => lam e) R γ.1) (K γ)) →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → (∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) → IsUniformizerNormalization u p →
  (∃ c : ℕ, ∀ n : ℕ, ∃ a : B, ((n : B) + 1) * a = algebraMap A B ϖ ^ (n + 1) * (p : B) ^ c) →
  (∀ i, BadWeights L S lam i → IsBad L s A ϖ 𝔪 B lam i (Bad i)) →
  ∃ (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N),
    (N : Set M.X) = AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) M ε (clV (s := s) (S := S) B β (fun e : S => lam e) 0) ∧
    Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ i, BadWeights L S lam i ∧ M' = Bad i) (stableSubmoduleFiltered M N hN) ∧
    ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M N hN) M (stableQuotientFiltered M N hN)

end PhiModuleTheory.O
end
end
