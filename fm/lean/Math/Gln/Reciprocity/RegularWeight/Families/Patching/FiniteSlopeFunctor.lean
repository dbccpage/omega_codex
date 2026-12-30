import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib
section

noncomputable section
namespace ChangeOfWeight

namespace T
def AnchoredFiniteSlopeDeltaFunctor : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ), p.Prime →
  ∃ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ), 𝒦.D = 𝔇.TopDegree + 1 ∧
    (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) ∧
    (∀ (x : A) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → 𝒦.SesX (𝔇.alg p x) a c ∧ ∀ j (v : 𝒦.K j c), 𝔇.alg p x • v = 0) ∧
    (∀ N, SmallSl 𝔇 t u p N → ∀ j, Subsingleton (𝒦.K j N)) ∧
    ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j))
def AnchoredPlainDeltaFunctor : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ), p.Prime →
  ∃ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ), 𝒦.D = 𝔇.TopDegree ∧
    (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) ∧
    (∀ (x : A) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → 𝒦.SesX (𝔇.alg p x) a c ∧ ∀ j (v : 𝒦.K j c), 𝔇.alg p x • v = 0) ∧
    ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
def IsAnchoredToCones (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) : Prop :=
  ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
    LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j))
def IsAnchoredToPlainComplexes (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) : Prop :=
  ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
    LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))
def PatchedFunctor.dc (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) : Set 𝔇.Gp := {g | ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g}
end
namespace T
def ForAllPatchedFunctors (Φ : ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ),
    PatchedFunctor A Δ Tp U → ℕ → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ),
    p.Prime → Φ A Δ Tp U 𝔇 p
def AnchoredAnnihilation : Prop := ForAllPatchedFunctors fun A _ Δ _ Tp _ U 𝔇 p => ∀ (t : Tp) (u : A) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)),
  (IsAnchoredToCones 𝔇 t u p 𝒦 ∨ IsAnchoredToPlainComplexes 𝔇 p 𝒦) →
  (∀ (M : ProfiniteCoefficientModule A Δ) (f : ∀ n, 𝔇.H n), (∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (𝔇.D n (Pk.finiteQuotientModule M W)).X j),
      f n • v = 0) → ∀ j (v : 𝒦.K j M), algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) ∧
  (∀ (x : A) (M : ProfiniteCoefficientModule A Δ), (∀ v : M.X, x • v = 0) → ∀ j (v : 𝒦.K j M), 𝔇.alg p x • v = 0) ∧
  (IsAnchoredToCones 𝔇 t u p 𝒦 → ∀ (M : ProfiniteCoefficientModule A Δ) j (v : 𝒦.K j M), (𝔇.utT p t - 𝔇.alg p u) ^ 2 • v = 0)
def HeckeOperatorMul : Prop := ForAllPatchedFunctors fun A _ Δ _ Tp _ U 𝔇 p => ∀ (t t' t'' : Tp), Function.Injective 𝔇.emb →
  (∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ) →
  (∀ s ∈ ({t, t', t''} : Set Tp), {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ g ∈ 𝔇.dc s, (g : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) →
  (∀ g ∈ 𝔇.dc t, ∀ g' ∈ 𝔇.dc t', g * g' ∈ 𝔇.dc t'') →
  (∀ g ∈ 𝔇.dc t'', ∃! x : 𝔇.Gp ⧸ 𝔇.IwG, x.out ∈ 𝔇.dc t ∧ x.out⁻¹ * g ∈ 𝔇.dc t') →
  ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t'' • v = (𝔇.ut n t * 𝔇.ut n t') • v
def ConeSup : Prop := ForAllPatchedFunctors fun A _ Δ _ Tp _ U 𝔇 p => ∀ (t : Tp) (u : A) (𝒦 𝒦₀ : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)),
  IsAnchoredToCones 𝔇 t u p 𝒦 → IsAnchoredToPlainComplexes 𝔇 p 𝒦₀ → ∀ (M : ProfiniteCoefficientModule A Δ) (f : 𝔇.Tr p), (∀ j (v : 𝒦₀.K j M), f • v = 0) →
  ∀ j (v : 𝒦.K j M), f ^ 2 • v = 0
def AnchoredIntegralFiniteness : Prop := ForAllPatchedFunctors fun A _ Δ _ Tp _ U 𝔇 p => IsNoetherianRing A → ∀ (t : Tp) (u : A)
  (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M : ProfiniteCoefficientModule A Δ), IsAnchoredToCones 𝔇 t u p 𝒦 →
  (∀ j, ∃ (s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j)) (c : ℕ), ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j → A,
    (((p : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ y ∈ s, (Pi.ringHom fun n => 𝔇.s n) (coef y) • y) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j M)) ∧
  ∀ (I : Type) (e : I → 𝔇.Tr p), (∀ i, ∃ f : ∀ n, 𝔇.H n, e i = algebraMap _ (𝔇.Tr p) f) →
    ∃ s : Finset (MvPolynomial I A), ∀ g : MvPolynomial I A, ∃ c : MvPolynomial I A → A, ∀ j (v : 𝒦.K j M),
      MvPolynomial.eval₂Hom (𝔇.alg p) e (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0
def PlainLimitFinite : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ]
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U),
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A →
  ∀ Q : ProfiniteCoefficientModule A Δ, Module.Finite A Q.X → ∀ j,
  ∃ s : Finset (Pk.PlainCohomologyLimit 𝔇 Q j), ∀ x : Pk.PlainCohomologyLimit 𝔇 Q j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 Q j → A,
    x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y
def Fin0 : Prop := PlainLimitFinite → AnchoredAnnihilation → ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ]
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ), p.Prime →
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A →
  ∀ (S : Type) [CommRing S] [IsNoetherianRing S] (sA : S →+* A) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ),
  IsAnchoredToPlainComplexes 𝔇 p 𝒦 → Module.Finite A V.X → (∀ a : A, ∃ s : S, ∀ v : V.X, (a - sA s) • v = 0) →
  (∀ j, IsFiniteAfterInvertingP ((𝔇.alg p).comp sA) p (𝒦.K j V)) ∧
  ∀ (I : Type) (e : I → 𝔇.Tr p), (∀ i, ∃ f : ∀ n, 𝔇.H n, e i = algebraMap _ (𝔇.Tr p) f) →
    ∃ s : Finset (MvPolynomial I S), ∀ g : MvPolynomial I S, ∃ c : MvPolynomial I S → S, ∀ j (v : 𝒦.K j V),
      MvPolynomial.eval₂Hom ((𝔇.alg p).comp sA) e (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace T
def DeltaFunctorRestrictScalars₂ : Prop := ∀ (T T' : Type) [CommRing T] [CommRing T'] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (f : T' →+* T),
  ∃ 𝒦' : DeltaFunctor T' Ob, 𝒦'.D = 𝒦.D ∧ (∀ a b c, 𝒦'.Ses a b c ↔ 𝒦.Ses a b c) ∧
    (∀ x a c, 𝒦.SesX (f x) a c → 𝒦'.SesX x a c) ∧
    ∀ j a, ∃ e : 𝒦'.K j a ≃+ 𝒦.K j a, ∀ (t : T') v, e (t • v) = f t • e v
def DimCat : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (p : ℕ) (R' : Subring R) [IsNoetherianRing R']
  [IsLocalRing R'], p.Prime →
  IsAdicComplete (IsLocalRing.maximalIdeal R') R' → ((p : ℕ) : R') ∈ IsLocalRing.maximalIdeal R' →
  ((p : ℕ) : R) ≠ 0 → IsLocalization.Away ((p : ℕ) : R') R →
  ∀ (x : R) (Q : Ideal R), x ≠ 0 → Q.IsPrime → Ideal.span {x} ≤ Q →
    (∀ Q' : Ideal R, Q'.IsPrime → Ideal.span {x} ≤ Q' → Q' ≤ Q → Q' = Q) →
    ringKrullDim (R ⧸ Q) + 1 = ringKrullDim R
end T

namespace T
def AbstractGaloisWeightStep : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D V₁ : Ob) (x₀ x₁ : T)
  (𝓔 K : Type) [CommRing 𝓔] [Field K] (β : T →+* 𝓔) (J₁ Jc : Ideal 𝓔) (Diag₀ Diag₁ : Set (𝓔 →+* K))
  (δ fr e : ℕ) (ζ₀ : 𝓔 →+* K), δ + fr = e → ζ₀ ∈ Diag₀ → ζ₀ (β x₁) ≠ 0 → (∀ ζ ∈ Diag₁, ζ (β x₁) = 0) →
  (∀ (P : Ideal T) (_ : P.IsPrime) (ζ : 𝓔 →+* K), ζ ∈ Diag₀ ∪ Diag₁ → I ≤ P → P ≤ RingHom.ker (ζ.comp β) →
    (x₀ ∉ P ∨ x₁ ∉ P) → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 → ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) →
    ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J₁ ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ ∧
      ringKrullDim (T ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (P : Ideal T) (_ : P.IsPrime) (ζ : 𝓔 →+* K), ζ ∈ Diag₁ → I ≤ P → P ≤ RingHom.ker (ζ.comp β) → x₁ ∈ P →
    𝒦.Sup P V₁ → ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jc ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ ∧
      ringKrullDim (T ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J₁ ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₀ → ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ∃ ζ₁ ∈ Diag₁, 𝔮 ≤ RingHom.ker ζ₁) →
  (∀ ζ₁ ∈ Diag₁, ∀ (𝔮 𝔮' : Ideal 𝓔) (_ : 𝔮.IsPrime) (_ : 𝔮'.IsPrime), J₁ ≤ 𝔮 → J₁ ≤ 𝔮' → 𝔮 ≤ RingHom.ker ζ₁ →
    𝔮' ≤ RingHom.ker ζ₁ → ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮') → 𝔮 = 𝔮') →
  (∀ ζ₁ ∈ Diag₁, ∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jc ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₁ →
    ringKrullDim (𝓔 ⧸ 𝔮) ≤ (e : WithBot ℕ∞)) →
  ∀ (Z : Ideal T) (_ : Z.IsPrime), I ≤ Z → Z ≤ RingHom.ker (ζ₀.comp β) → x₀ ∉ Z → 𝒦.Fin Z D → 𝒦.chi Z D ≠ 0 →
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) →
    ∃ ζ₁ ∈ Diag₁, Z ≤ RingHom.ker (ζ₁.comp β) ∧ x₁ ∉ Z ∧
      (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ RingHom.ker (ζ₁.comp β) → x₁ ∉ P → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 →
        ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) → P = Z) ∧
      ∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ RingHom.ker (ζ₁.comp β) → x₁ ∈ P → 𝒦.Sup P V₁ →
        ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)
end T

namespace T
def DResLen : Prop := ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T' →+* T) (I : Ideal T)
  (M : Type) [AddCommGroup M] [Module T M], Function.Surjective ((Ideal.Quotient.mk I).comp f) →
  (∀ a ∈ I, ∀ v : M, a • v = 0) → ∀ (P : Ideal T) [P.IsPrime], I ≤ P →
  @lgP T' _ (P.comap f) (Ideal.comap_isPrime f P) M _ (Module.compHom M f) = lgP P M
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
def DimensionFormulaAlongPrimes {T : Type} [CommRing T] (I : Ideal T) (x : T) : Prop :=
  ∀ (Z Q : Ideal T) (_ : Z.IsPrime) (_ : Q.IsPrime), I ≤ Z → x ∉ Z → Z ⊔ Ideal.span {x} ≤ Q →
    (∀ Q' : Ideal T, Q'.IsPrime → Z ⊔ Ideal.span {x} ≤ Q' → Q' ≤ Q → Q' = Q) →
    ringKrullDim (T ⧸ Q) + 1 = ringKrullDim (T ⧸ Z)
namespace T
def AbstractWeightChangeStep : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D D₀ D₁ V₀ V₁ : Ob)
  (x₀ x₁ : T) (𝓔 K : Type) [CommRing 𝓔] [Field K] (β : T →+* 𝓔) (J₁ Jc : Ideal 𝓔) (Diag₀ Diag₁ : Set (𝓔 →+* K))
  (δ fr e : ℕ) (ζ₀ : 𝓔 →+* K), δ + fr = e → ζ₀ ∈ Diag₀ → ζ₀ (β x₁) ≠ 0 → (∀ ζ ∈ Diag₁, ζ (β x₁) = 0) →
  IsFiniteKilledBy 𝒦 I D → IsFiniteKilledBy 𝒦 I D₁ → 𝒦.SesX x₀ D D₀ → 𝒦.SesX x₁ D D₁ → Kills 𝒦 x₀ D₀ → Kills 𝒦 x₁ D₁ →
  ClAt 𝒦 D₀ V₀ (RingHom.ker (ζ₀.comp β)) → (∀ ζ ∈ Diag₁, ClAt 𝒦 D₁ V₁ (RingHom.ker (ζ.comp β))) → DimensionFormulaAlongPrimes I x₁ →
  (∀ (P : Ideal T) (_ : P.IsPrime) (ζ : 𝓔 →+* K), ζ ∈ Diag₀ ∪ Diag₁ → I ≤ P → P ≤ RingHom.ker (ζ.comp β) →
    (x₀ ∉ P ∨ x₁ ∉ P) → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 → ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) →
    ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J₁ ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ ∧
      ringKrullDim (T ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (P : Ideal T) (_ : P.IsPrime) (ζ : 𝓔 →+* K), ζ ∈ Diag₁ → I ≤ P → P ≤ RingHom.ker (ζ.comp β) → x₁ ∈ P →
    𝒦.Sup P V₁ → ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jc ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ ∧
      ringKrullDim (T ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J₁ ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₀ → ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ∃ ζ₁ ∈ Diag₁, 𝔮 ≤ RingHom.ker ζ₁) →
  (∀ ζ₁ ∈ Diag₁, ∀ (𝔮 𝔮' : Ideal 𝓔) (_ : 𝔮.IsPrime) (_ : 𝔮'.IsPrime), J₁ ≤ 𝔮 → J₁ ≤ 𝔮' → 𝔮 ≤ RingHom.ker ζ₁ →
    𝔮' ≤ RingHom.ker ζ₁ → ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮') → 𝔮 = 𝔮') →
  (∀ ζ₁ ∈ Diag₁, ∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jc ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₁ →
    ringKrullDim (𝓔 ⧸ 𝔮) ≤ (e : WithBot ℕ∞)) →
  Good 𝒦 V₀ (RingHom.ker (ζ₀.comp β)) δ → ∃ ζ₁ ∈ Diag₁, Good 𝒦 V₁ (RingHom.ker (ζ₁.comp β)) δ
end T

namespace T
def HerbrandParameterLift : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D Dx : Ob) (x : T)
  (ξ : Ideal T) [ξ.IsPrime] (δ : ℕ), IsFiniteKilledBy 𝒦 I D → 𝒦.SesX x D Dx → x ∈ ξ → 𝒦.Fin ξ Dx → 𝒦.chi ξ Dx ≠ 0 →
  (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ) →
  ∃ (Z : Ideal T) (_ : Z.IsPrime), I ≤ Z ∧ Z ≤ ξ ∧ x ∉ Z ∧ 𝒦.Fin Z D ∧ 𝒦.chi Z D ≠ 0 ∧
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z)
def ParameterDescent : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D Dx : Ob) (x : T)
  (m₁ : Ideal T) [m₁.IsPrime] (δ : ℕ) (Z : Ideal T) [Z.IsPrime], IsFiniteKilledBy 𝒦 I D → IsFiniteKilledBy 𝒦 I Dx → 𝒦.SesX x D Dx →
  Kills 𝒦 x Dx → Z ≤ m₁ → x ∈ m₁ → x ∉ Z → 𝒦.Fin Z D → 𝒦.chi Z D ≠ 0 →
  ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) → DimensionFormulaAlongPrimes I x →
  (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ m₁ → x ∉ P → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 →
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) → P = Z) →
  (∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → x ∈ P → 𝒦.Sup P Dx → ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)) →
  ∃ (ξ₁ : Ideal T) (_ : ξ₁.IsPrime), ξ₁ ≤ m₁ ∧ x ∈ ξ₁ ∧ (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ₁) ∧
    𝒦.Fin ξ₁ Dx ∧ 𝒦.chi ξ₁ Dx ≠ 0
end T

namespace T
def GalTop : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D : Ob)
  (𝓔 K : Type) [CommRing 𝓔] [Field K] (β : T →+* 𝓔) (J₁ : Ideal 𝓔) (Diag₁ : Set (𝓔 →+* K)) (δ fr e : ℕ)
  (ζ₀ : 𝓔 →+* K) (Z : Ideal T) [Z.IsPrime], δ + fr = e → I ≤ Z → Z ≤ RingHom.ker (ζ₀.comp β) → 𝒦.Fin Z D →
  𝒦.chi Z D ≠ 0 → ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) →
  (∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J₁ ≤ 𝔮 ∧ 𝔮.comap β = Z ∧ 𝔮 ≤ RingHom.ker ζ₀ ∧
      ringKrullDim (T ⧸ Z) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J₁ ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₀ → ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ∃ ζ₁ ∈ Diag₁, 𝔮 ≤ RingHom.ker ζ₁) →
  ∃ ζ₁ ∈ Diag₁, Z ≤ RingHom.ker (ζ₁.comp β)
def GalStage : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D Dx : Ob) (x : T)
  (𝓔 K : Type) [CommRing 𝓔] [Field K] (β : T →+* 𝓔) (J Jc : Ideal 𝓔) (δ fr e : ℕ) (ζ₁ : 𝓔 →+* K)
  (Z : Ideal T) [Z.IsPrime], δ + fr = e → ζ₁ (β x) = 0 → IsFiniteKilledBy 𝒦 I Dx →
  (∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J ≤ 𝔮 ∧ 𝔮.comap β = Z ∧ 𝔮 ≤ RingHom.ker ζ₁ ∧
      ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ RingHom.ker (ζ₁.comp β) → x ∉ P → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 →
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) →
    ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), J ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ₁ ∧
      ringKrullDim (T ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ RingHom.ker (ζ₁.comp β) → x ∈ P → 𝒦.Sup P Dx →
    ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jc ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ₁ ∧
      ringKrullDim (T ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (𝔮 𝔮' : Ideal 𝓔) (_ : 𝔮.IsPrime) (_ : 𝔮'.IsPrime), J ≤ 𝔮 → J ≤ 𝔮' → 𝔮 ≤ RingHom.ker ζ₁ →
    𝔮' ≤ RingHom.ker ζ₁ → ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮') → 𝔮 = 𝔮') →
  (∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jc ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₁ → ringKrullDim (𝓔 ⧸ 𝔮) ≤ (e : WithBot ℕ∞)) →
  (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ RingHom.ker (ζ₁.comp β) → x ∉ P → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 →
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) → P = Z) ∧
  ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ RingHom.ker (ζ₁.comp β) → x ∈ P → 𝒦.Sup P Dx →
    ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)
end T

namespace T
def PlainTop : Prop := ∀ (T T₀ : Type) [CommRing T] [CommRing T₀] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T)
  (ι : T₀ →+* T) (V : Ob) (𝓔 K : Type) [CommRing 𝓔] [Field K] (β₀ : T₀ →+* 𝓔) (Jb : Ideal 𝓔)
  (End : Set (𝓔 →+* K)) (δ fr e : ℕ) (z₀ : T →+* K) (ζ₀ : 𝓔 →+* K), δ + fr = e → z₀.comp ι = ζ₀.comp β₀ →
  IsFiniteKilledBy 𝒦 I V → ((Ideal.Quotient.mk I).comp ι).IsIntegral →
  (∀ (P : Ideal T₀) (_ : P.IsPrime), P ≤ RingHom.ker (ζ₀.comp β₀) → ((δ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T₀ ⧸ P) →
    (∃ (Q : Ideal T) (_ : Q.IsPrime), I ≤ Q ∧ Q.comap ι = P ∧ 𝒦.Sup Q V) →
    ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jb ≤ 𝔮 ∧ 𝔮.comap β₀ = P ∧ 𝔮 ≤ RingHom.ker ζ₀ ∧
      ringKrullDim (T₀ ⧸ P) + fr ≤ ringKrullDim (𝓔 ⧸ 𝔮)) →
  (∀ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jb ≤ 𝔮 → 𝔮 ≤ RingHom.ker ζ₀ → ((e : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
    ∃ ζ₁ ∈ End, 𝔮 ≤ RingHom.ker ζ₁) →
  (∀ ζ₁ ∈ End, ∀ (Q : Ideal T) (_ : Q.IsPrime), I ≤ Q → Q.comap ι ≤ RingHom.ker (ζ₁.comp β₀) →
    ∃ z₁ : T →+* K, Q ≤ RingHom.ker z₁ ∧ z₁.comp ι = ζ₁.comp β₀) →
  Good 𝒦 V (RingHom.ker z₀) δ →
  ∃ (ζ₁ : 𝓔 →+* K) (z₁ : T →+* K), ζ₁ ∈ End ∧ z₁.comp ι = ζ₁.comp β₀ ∧ Good 𝒦 V (RingHom.ker z₁) δ
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

namespace T
def OneDeg : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (S : Type) [CommRing S]
  [IsNoetherianRing S] (ι : S →+* T) (Φ : ModuleCat.{0} S → Ob) (𝔫 : Ideal S) (m : Ideal T) [m.IsPrime]
  (a l₀ : ℕ),
  (∀ (N' N N'' : ModuleCat.{0} S) (f : N' ⟶ N) (g : N ⟶ N''), Function.Injective f →
    Function.Surjective g → LinearMap.range f.hom = LinearMap.ker g.hom → 𝒦.Ses (Φ N') (Φ N) (Φ N'')) →
  (∀ (N : ModuleCat.{0} S) (s : S), (∀ n : N, s • n = 0) → Kills 𝒦 (ι s) (Φ N)) →
  (∀ (N : ModuleCat.{0} S) (s : S), (∀ n : N, s • n = 0 → n = 0) →
    𝒦.SesX (ι s) (Φ N) (Φ (ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N))))) →
  (∀ N : ModuleCat.{0} S, Module.Finite S N → IsFiniteKilledBy 𝒦 I (Φ N)) →
  (∀ 𝔭 : Ideal S, 𝔭.IsPrime → ∃ l : List S, (∀ x ∈ l, x ∈ 𝔭) ∧ (l.length : ℕ∞) = 𝔭.height ∧
    RingTheory.Sequence.IsWeaklyRegular S l) →
  (∃ l : List S, Ideal.ofList l = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular S l) →
  m.comap ι = 𝔫 →
  (∀ j, (j < a ∨ a + l₀ < j) → lgP m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))) = 0) →
  𝒦.Sup m (Φ (ModuleCat.of S (S ⧸ 𝔫))) →
  ∃ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ m ∧ 𝒦.Fin ξ (Φ (ModuleCat.of S S)) ∧ 𝒦.Sup ξ (Φ (ModuleCat.of S S)) ∧
    (∀ (ξ' : Ideal T) (_ : ξ'.IsPrime), ξ' < ξ → ¬ 𝒦.Sup ξ' (Φ (ModuleCat.of S S))) ∧
    (ξ.comap ι).height ≤ l₀ ∧
    ∀ j, lgP ξ (𝒦.K j (Φ (ModuleCat.of S S))) ≠ 0 → (a : ℕ∞) + (ξ.comap ι).height ≤ j ∧ j ≤ a + l₀
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace T
def OneDegF : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (S : Type) [CommRing S]
  [IsNoetherianRing S] (ι : S →+* T) (Φ : ModuleCat.{0} S → Ob) (𝔫 : Ideal S) (m : Ideal T) [m.IsPrime]
  (a l₀ : ℕ),
  (∀ (N' N N'' : ModuleCat.{0} S) (f : N' ⟶ N) (g : N ⟶ N''), Module.Finite S N → Function.Injective f →
    Function.Surjective g → LinearMap.range f.hom = LinearMap.ker g.hom → 𝒦.Ses (Φ N') (Φ N) (Φ N'')) →
  (∀ (N : ModuleCat.{0} S) (s : S), Module.Finite S N → (∀ n : N, s • n = 0) → Kills 𝒦 (ι s) (Φ N)) →
  (∀ (N : ModuleCat.{0} S) (s : S), Module.Finite S N → (∀ n : N, s • n = 0 → n = 0) →
    𝒦.SesX (ι s) (Φ N) (Φ (ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N))))) →
  (∀ N : ModuleCat.{0} S, Module.Finite S N → ∃ I : Ideal T, IsFiniteKilledBy 𝒦 I (Φ N)) →
  (∀ 𝔭 : Ideal S, 𝔭.IsPrime → ∃ l : List S, (∀ x ∈ l, x ∈ 𝔭) ∧ (l.length : ℕ∞) = 𝔭.height ∧
    RingTheory.Sequence.IsWeaklyRegular S l) →
  (∃ l : List S, Ideal.ofList l = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular S l) →
  m.comap ι = 𝔫 →
  (∀ j, (j < a ∨ a + l₀ < j) → lgP m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))) = 0) →
  𝒦.Sup m (Φ (ModuleCat.of S (S ⧸ 𝔫))) →
  ∃ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ m ∧ 𝒦.Fin ξ (Φ (ModuleCat.of S S)) ∧ 𝒦.Sup ξ (Φ (ModuleCat.of S S)) ∧
    (∀ (ξ' : Ideal T) (_ : ξ'.IsPrime), ξ' < ξ → ¬ 𝒦.Sup ξ' (Φ (ModuleCat.of S S))) ∧
    (ξ.comap ι).height ≤ l₀ ∧
    ∀ j, lgP ξ (𝒦.K j (Φ (ModuleCat.of S S))) ≠ 0 → (a : ℕ∞) + (ξ.comap ι).height ≤ j ∧ j ≤ a + l₀
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
def PatchedFunctor.PatchedCohomologyLimit (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : Submodule (∀ n, 𝔇.H n)
    (∀ k, UPr U 𝔇.H fun n => (𝔇.D n (M.q k)).H j) where
  carrier := {x | ∀ k, upMap U (fun n => (𝔇.map n (M.tr k)).hmap j) (x (k + 1)) = x k}
  add_mem' := fun ha hb k => by rw [Pi.add_apply, Pi.add_apply, _root_.map_add, ha k, hb k]
  zero_mem' := fun k => by simp
  smul_mem' := fun c x hx k => by rw [Pi.smul_apply, Pi.smul_apply, LinearMap.map_smul, hx k]
def PatchedFunctor.PatchedCohomologyAnnihilator₂ (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) : Ideal (∀ n, 𝔇.H n) :=
  ⨅ j, Submodule.annihilator (𝔇.PatchedCohomologyLimit M j)
end

namespace T
def AnnihilatorFiniteInternal : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (Δ Tp : Type) [Monoid Δ] [One Tp]
  (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ), Module.Finite A M.X →
  (∀ k, M.F k = (𝔇.I ^ k • ⊤ : Submodule A M.X)) → 𝔇.I = IsLocalRing.maximalIdeal A →
  ((Ideal.Quotient.mk (𝔇.PatchedCohomologyAnnihilator₂ M)).comp (Pi.ringHom 𝔇.s)).Finite ∧
  ∀ k, ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (𝔇.H n)), (∀ n, Finite (𝔇.H n ⧸ 𝔨 n) ∧ Nat.card (𝔇.H n ⧸ 𝔨 n) ≤ c) ∧
    ∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔨 n) →
      f ∈ 𝔇.PatchedCohomologyAnnihilator₂ M ⊔ (IsLocalRing.maximalIdeal A ^ k).map (Pi.ringHom 𝔇.s)
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CochainCone

structure Tri (R : Type) [CommRing R] : Type 1 where
  A : ℕ → Type
  B : ℕ → Type
  E : ℕ → Type
  [agA : ∀ j, AddCommGroup (A j)]
  [agB : ∀ j, AddCommGroup (B j)]
  [agE : ∀ j, AddCommGroup (E j)]
  [mdA : ∀ j, Module R (A j)]
  [mdB : ∀ j, Module R (B j)]
  [mdE : ∀ j, Module R (E j)]
  al : ∀ j, A j →ₗ[R] B j
  be : ∀ j, B j →ₗ[R] E j
  ga : ∀ j, E j →ₗ[R] A (j + 1)
attribute [instance] Tri.agA Tri.agB Tri.agE Tri.mdA Tri.mdB Tri.mdE

section
variable {R : Type} [CommRing R]

def Tri.sh (T : Tri R) : Tri R where
  A j := T.A (j + 1)
  B j := T.B (j + 1)
  E j := T.E (j + 1)
  al j := T.al (j + 1)
  be j := T.be (j + 1)
  ga j := T.ga (j + 1)

def Tri.X : Tri R → ℕ → Type
  | T, 0 => T.A 0
  | T, 1 => T.B 0
  | T, 2 => T.E 0
  | T, k + 3 => T.sh.X k

instance Tri.agX : ∀ (T : Tri R) (k : ℕ), AddCommGroup (T.X k)
  | T, 0 => inferInstanceAs (AddCommGroup (T.A 0))
  | T, 1 => inferInstanceAs (AddCommGroup (T.B 0))
  | T, 2 => inferInstanceAs (AddCommGroup (T.E 0))
  | T, k + 3 => Tri.agX T.sh k

instance Tri.mdX : ∀ (T : Tri R) (k : ℕ), Module R (T.X k)
  | T, 0 => inferInstanceAs (Module R (T.A 0))
  | T, 1 => inferInstanceAs (Module R (T.B 0))
  | T, 2 => inferInstanceAs (Module R (T.E 0))
  | T, k + 3 => Tri.mdX T.sh k

def Tri.f : ∀ (T : Tri R) (k : ℕ), T.X k →ₗ[R] T.X (k + 1)
  | T, 0 => T.al 0
  | T, 1 => T.be 0
  | T, 2 => T.ga 0
  | T, k + 3 => Tri.f T.sh k


def Tri.eA : ∀ (T : Tri R) (j : ℕ), T.X (3 * j) ≃ₗ[R] T.A j
  | T, 0 => LinearEquiv.refl R (T.A 0)
  | T, j + 1 => Tri.eA T.sh j
def Tri.eB : ∀ (T : Tri R) (j : ℕ), T.X (3 * j + 1) ≃ₗ[R] T.B j
  | T, 0 => LinearEquiv.refl R (T.B 0)
  | T, j + 1 => Tri.eB T.sh j
def Tri.eE : ∀ (T : Tri R) (j : ℕ), T.X (3 * j + 2) ≃ₗ[R] T.E j
  | T, 0 => LinearEquiv.refl R (T.E 0)
  | T, j + 1 => Tri.eE T.sh j

theorem Tri.f_three_mul : ∀ (T : Tri R) (j : ℕ) (v : T.X (3 * j)),
    T.eB j (T.f (3 * j) v) = T.al j (T.eA j v)
  | _, 0, _ => rfl
  | T, j + 1, v => Tri.f_three_mul T.sh j v

theorem Tri.f_three_mul_add_one : ∀ (T : Tri R) (j : ℕ) (v : T.X (3 * j + 1)),
    T.eE j (T.f (3 * j + 1) v) = T.be j (T.eB j v)
  | _, 0, _ => rfl
  | T, j + 1, v => Tri.f_three_mul_add_one T.sh j v

theorem Tri.ex : ∀ (T : Tri R), (∀ j, LinearMap.range (T.al j) = LinearMap.ker (T.be j)) →
    (∀ j, LinearMap.range (T.be j) = LinearMap.ker (T.ga j)) →
    (∀ j, LinearMap.range (T.ga j) = LinearMap.ker (T.al (j + 1))) →
    ∀ k, LinearMap.range (T.f k) = LinearMap.ker (T.f (k + 1))
  | _, h1, _, _, 0 => h1 0
  | _, _, h2, _, 1 => h2 0
  | _, _, _, h3, 2 => h3 0
  | T, h1, h2, h3, k + 3 => Tri.ex T.sh (fun j => h1 (j + 1)) (fun j => h2 (j + 1)) (fun j => h3 (j + 1)) k

theorem Tri.sub : ∀ (T : Tri R) (D k : ℕ),
    (∀ j, D ≤ j → Subsingleton (T.A j) ∧ Subsingleton (T.B j) ∧ Subsingleton (T.E j)) →
    3 * D ≤ k → Subsingleton (T.X k)
  | T, D, 0, h, hk => (h 0 (by omega)).1
  | T, D, 1, h, hk => (h 0 (by omega)).2.1
  | T, D, 2, h, hk => (h 0 (by omega)).2.2
  | T, D, k + 3, h, hk => Tri.sub T.sh (D - 1) k (fun j hj => h (j + 1) (by omega)) (by omega)

def Tri.toLongExactSequence (T : Tri R) (D : ℕ) (h0 : Function.Injective (T.al 0))
    (h1 : ∀ j, LinearMap.range (T.al j) = LinearMap.ker (T.be j))
    (h2 : ∀ j, LinearMap.range (T.be j) = LinearMap.ker (T.ga j))
    (h3 : ∀ j, LinearMap.range (T.ga j) = LinearMap.ker (T.al (j + 1)))
    (hD : ∀ j, D ≤ j → Subsingleton (T.A j) ∧ Subsingleton (T.B j) ∧ Subsingleton (T.E j)) : LongExactSequence₂ R where
  X := T.X
  f := T.f
  N := 3 * D
  inj := h0
  ex := Tri.ex T h1 h2 h3
  zero k hk := Tri.sub T D k hD hk

end
end CochainCone
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CochainCone

section
variable {R : Type} [CommRing R]

def cocycleClass (C : NonnegCochainComplex R) (j : ℕ) (v : C.X j) (hv : C.d j v = 0) : C.H j :=
  Submodule.Quotient.mk ⟨v, hv⟩

theorem exists_eq_hcls (C : NonnegCochainComplex R) (j : ℕ) (x : C.H j) : ∃ v hv, x = cocycleClass C j v hv := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨v, hv, rfl⟩

theorem hcls_eq_zero_iff (C : NonnegCochainComplex R) (j : ℕ) (v : C.X j) (hv : C.d j v = 0) :
    cocycleClass C j v hv = 0 ↔ v ∈ C.B j := by
  unfold cocycleClass
  rw [Submodule.Quotient.mk_eq_zero]
  simp [Submodule.submoduleOf]

theorem hcls_eq_hcls_iff (C : NonnegCochainComplex R) (j : ℕ) (v w : C.X j) (hv : C.d j v = 0) (hw : C.d j w = 0) :
    cocycleClass C j v hv = cocycleClass C j w hw ↔ v - w ∈ C.B j := by
  unfold cocycleClass
  rw [Submodule.Quotient.eq]
  simp [Submodule.submoduleOf]

def hmq {C C' : NonnegCochainComplex R} {j j' : ℕ} (g : C.X j →ₗ[R] C'.X j')
    (hk : ∀ v, C.d j v = 0 → C'.d j' (g v) = 0) (hb : ∀ v, v ∈ C.B j → g v ∈ C'.B j') :
    C.H j →ₗ[R] C'.H j' :=
  Submodule.mapQ _ _ (g.restrict (fun v hv => LinearMap.mem_ker.mpr (hk v (LinearMap.mem_ker.mp hv))))
    (by
      intro x hx
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
        LinearMap.coe_restrict_apply] at hx ⊢
      exact hb _ hx)

theorem quotientMap_cocycleClass {C C' : NonnegCochainComplex R} {j j' : ℕ} (g : C.X j →ₗ[R] C'.X j')
    (hk : ∀ v, C.d j v = 0 → C'.d j' (g v) = 0) (hb : ∀ v, v ∈ C.B j → g v ∈ C'.B j')
    (v : C.X j) (hv : C.d j v = 0) : hmq g hk hb (cocycleClass C j v hv) = cocycleClass C' j' (g v) (hk v hv) := rfl

theorem hmap_cocycleClass {C C' : NonnegCochainComplex R} (f : NonnegCochainMap C C') (j : ℕ) (v : C.X j) (hv : C.d j v = 0) :
    f.hmap j (cocycleClass C j v hv) = cocycleClass C' j (f.f j v) (by rw [← f.comm, hv, map_zero]) := rfl

def proj (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) : NonnegCochainMap (C.cone φ) C where
  f j := LinearMap.fst R (C.X j) (C.shX j)
  comm _ _ := rfl

def coneInclusion (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (j : ℕ) : C.X j →ₗ[R] (C.cone φ).X (j + 1) :=
  LinearMap.inr R (C.X (j + 1)) (C.shX (j + 1))


theorem cone_d_gmap_eq_zero (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (j : ℕ) (v : C.X j) (hv : C.d j v = 0) :
    (C.cone φ).d (j + 1) (coneInclusion C φ j v) = 0 := by
  show ((C.d (j + 1)) 0, C.shPhi φ (j + 1) 0 + C.shD (j + 1) v) = 0
  simp only [map_zero, zero_add, NonnegCochainComplex.shD]
  show ((0 : C.X (j + 2)), -(C.d j v)) = ((0 : C.X (j + 2)), (0 : C.X (j + 1)))
  rw [hv, neg_zero]

theorem gmap_mem_cone_boundaries (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (j : ℕ) (v : C.X j) (hv : v ∈ C.B j) :
    coneInclusion C φ j v ∈ (C.cone φ).B (j + 1) := by
  cases j with
  | zero =>
    simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hv
    subst hv
    rw [map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨w, rfl⟩ := hv
    refine ⟨(0, -w), ?_⟩
    show ((C.d (k + 1)) 0, C.shPhi φ (k + 1) 0 + C.shD (k + 1) (-w)) = ((0 : C.X (k + 2)), C.d k w)
    simp only [map_zero, zero_add, NonnegCochainComplex.shD]
    show ((0 : C.X (k + 2)), -(C.d k (-w))) = ((0 : C.X (k + 2)), C.d k w)
    rw [map_neg, neg_neg]

def gam (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (j : ℕ) : C.H j →ₗ[R] (C.cone φ).H (j + 1) :=
  hmq (coneInclusion C φ j) (cone_d_gmap_eq_zero C φ j) (gmap_mem_cone_boundaries C φ j)

theorem gam_cls (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (j : ℕ) (v : C.X j) (hv : C.d j v = 0) :
    gam C φ j (cocycleClass C j v hv) = cocycleClass (C.cone φ) (j + 1) (coneInclusion C φ j v) (cone_d_gmap_eq_zero C φ j v hv) := rfl

def coneTri (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) : Tri R where
  A j := (C.cone φ).H j
  B j := C.H j
  E j := C.H j
  al j := (proj C φ).hmap j
  be j := φ.hmap j
  ga j := gam C φ j

end
end CochainCone
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CochainCone

section
variable {R : Type} [CommRing R] (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C)

def shiftedDifferential (j : ℕ) : C.shX j →ₗ[R] C.X j := C.shD j
def toX (k : ℕ) (b : C.shX (k + 1)) : C.X k := b
def ofX (k : ℕ) (b : C.X k) : C.shX (k + 1) := b

theorem shiftedDifferential_succ₂ (k : ℕ) (b : C.shX (k + 1)) : shiftedDifferential C (k + 1) b = -(C.d k (toX C k b)) := rfl

theorem cone_snd (j : ℕ) (a : C.X j) (b : C.shX j) :
    ((C.cone φ).d j (a, b)).2 = ofX C j (φ.f j a + shiftedDifferential C j b) := rfl

theorem cone_a0 (j : ℕ) (a : C.X j) :
    (C.cone φ).d j (a, 0) = (C.d j a, ofX C j (φ.f j a)) := by
  refine Prod.ext rfl ?_
  show φ.f j a + shiftedDifferential C j 0 = φ.f j a
  have h0 : shiftedDifferential C j 0 = 0 := map_zero _
  rw [h0, add_zero]

theorem shiftedDifferential_mem_boundary (j : ℕ) (b : C.shX j) : shiftedDifferential C j b ∈ C.B j := by
  cases j with
  | zero => exact Submodule.zero_mem _
  | succ k => exact ⟨-(toX C k b), by rw [shiftedDifferential_succ₂, map_neg]⟩

theorem exists_shiftedDifferential_eq_neg (j : ℕ) (x : C.X j) (hx : x ∈ C.B j) : ∃ b : C.shX j, shiftedDifferential C j b = -x := by
  cases j with
  | zero =>
    simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx
    subst hx
    exact ⟨0, by rw [neg_zero]; rfl⟩
  | succ k =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨ofX C k w, rfl⟩

theorem hom_b {C' : NonnegCochainComplex R} (f : NonnegCochainMap C C') (j : ℕ) (v : C.X j) (hv : v ∈ C.B j) : f.f j v ∈ C'.B j := by
  cases j with
  | zero =>
    simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  | succ k =>
    obtain ⟨w, rfl⟩ := hv
    exact ⟨f.f k w, (f.comm k w).symm⟩

theorem cyc_phi (j : ℕ) (a : C.X j) (b : C.shX j) (h : (C.cone φ).d j (a, b) = 0) :
    φ.f j a ∈ C.B j := by
  have h2 : φ.f j a + shiftedDifferential C j b = 0 := congrArg Prod.snd h
  have h3 : φ.f j a = -shiftedDifferential C j b := eq_neg_of_add_eq_zero_left h2
  rw [h3]
  exact Submodule.neg_mem _ (shiftedDifferential_mem_boundary C j b)

theorem cyc_mk (j : ℕ) (a : C.X j) (ha : C.d j a = 0) (hφ : φ.f j a ∈ C.B j) :
    ∃ b, (C.cone φ).d j (a, b) = 0 := by
  obtain ⟨b, hb⟩ := exists_shiftedDifferential_eq_neg C j _ hφ
  refine ⟨b, Prod.ext ha ?_⟩
  show φ.f j a + shiftedDifferential C j b = 0
  rw [hb, add_neg_cancel]


theorem ex1 (j : ℕ) : LinearMap.range ((proj C φ).hmap j) = LinearMap.ker (φ.hmap j) := by
  ext x
  obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j x
  rw [LinearMap.mem_ker, hmap_cocycleClass, hcls_eq_zero_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_eq_hcls _ j y
    have hy' := (hcls_eq_hcls_iff C j a v (congrArg Prod.fst hab) hv).mp hy
    have h1 : φ.f j a ∈ C.B j := cyc_phi C φ j a b hab
    have h2 : φ.f j (a - v) ∈ C.B j := hom_b C φ j _ hy'
    have h3 : φ.f j v = φ.f j a - φ.f j (a - v) := by rw [map_sub, sub_sub_cancel]
    rw [h3]
    exact Submodule.sub_mem _ h1 h2
  · intro h
    obtain ⟨b, hb⟩ := cyc_mk C φ j v hv h
    exact ⟨cocycleClass _ j (v, b) hb, rfl⟩

theorem ex2 (j : ℕ) : LinearMap.range (φ.hmap j) = LinearMap.ker (gam C φ j) := by
  ext x
  obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j x
  rw [LinearMap.mem_ker, gam_cls, hcls_eq_zero_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha, rfl⟩ := exists_eq_hcls C j y
    have hy' := (hcls_eq_hcls_iff C j (φ.f j a) v (by rw [← φ.comm, ha, map_zero]) hv).mp hy
    have h1 : coneInclusion C φ j (φ.f j a) ∈ (C.cone φ).B (j + 1) := ⟨(a, 0), by rw [cone_a0, ha]; rfl⟩
    have h2 := gmap_mem_cone_boundaries C φ j _ hy'
    have h3 : coneInclusion C φ j v = coneInclusion C φ j (φ.f j a) - coneInclusion C φ j (φ.f j a - v) := by
      rw [map_sub, sub_sub_cancel]
    rw [h3]
    exact Submodule.sub_mem _ h1 h2
  · rintro ⟨⟨a, b⟩, hab⟩
    have h1 : C.d j a = 0 := congrArg Prod.fst hab
    have h2 : φ.f j a + shiftedDifferential C j b = v := congrArg Prod.snd hab
    refine ⟨cocycleClass C j a h1, ?_⟩
    rw [hmap_cocycleClass, hcls_eq_hcls_iff]
    have h3 : φ.f j a - v = -(shiftedDifferential C j b) := by rw [← h2]; abel
    rw [h3]
    exact Submodule.neg_mem _ (shiftedDifferential_mem_boundary C j b)

end
end CochainCone
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CochainCone

section
variable {R : Type} [CommRing R] (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C)

theorem ex3 (j : ℕ) : LinearMap.range (gam C φ j) = LinearMap.ker ((proj C φ).hmap (j + 1)) := by
  ext x
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_eq_hcls _ (j + 1) x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  have ha : C.d (j + 1) a = 0 := congrArg Prod.fst hab
  have e1 : (proj C φ).hmap (j + 1) (cocycleClass _ (j + 1) (a, b) hab) = cocycleClass C (j + 1) a ha := rfl
  rw [e1, hcls_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j y
    have e2 := (hcls_eq_hcls_iff (C.cone φ) (j + 1) (coneInclusion C φ j v) (a, b) (cone_d_gmap_eq_zero C φ j v hv) hab).mp hy
    obtain ⟨w, hw⟩ := e2
    have h1 : C.d j w.1 = 0 - a := congrArg Prod.fst hw
    exact ⟨-w.1, by rw [map_neg, h1, zero_sub, neg_neg]⟩
  · rintro ⟨a', ha'⟩
    have h2 : φ.f (j + 1) a + shiftedDifferential C (j + 1) b = 0 := congrArg Prod.snd hab
    rw [shiftedDifferential_succ₂] at h2
    have hc : C.d j (toX C j b - φ.f j a') = 0 := by
      rw [map_sub, ← φ.comm, ha']
      calc C.d j (toX C j b) - φ.f (j + 1) a = -(φ.f (j + 1) a + -(C.d j (toX C j b))) := by abel
        _ = 0 := by rw [h2, neg_zero]
    refine ⟨cocycleClass C j _ hc, ?_⟩
    rw [gam_cls]
    refine (hcls_eq_hcls_iff (C.cone φ) (j + 1) _ (a, b) _ hab).mpr ⟨(-a', 0), ?_⟩
    rw [cone_a0]
    refine Prod.ext ?_ ?_
    · show C.d j (-a') = 0 - a
      rw [map_neg, ha', zero_sub]
    · show φ.f j (-a') = (toX C j b - φ.f j a') - toX C j b
      rw [map_neg]
      abel

theorem inj0 : Function.Injective ((proj C φ).hmap 0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_eq_hcls _ 0 x
  have ha : C.d 0 a = 0 := congrArg Prod.fst hab
  have e1 : (proj C φ).hmap 0 (cocycleClass _ 0 (a, b) hab) = cocycleClass C 0 a ha := rfl
  rw [e1, hcls_eq_zero_iff] at hx
  simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx
  subst hx
  refine (hcls_eq_zero_iff (C.cone φ) 0 (0, b) hab).mpr ?_
  exact (Submodule.mem_bot R).mpr rfl

theorem hsub (j : ℕ) (h : Subsingleton (C.X j)) : Subsingleton (C.H j) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j x
  obtain ⟨w, hw, rfl⟩ := exists_eq_hcls C j y
  rw [hcls_eq_hcls_iff, Subsingleton.elim (v - w) 0]
  exact Submodule.zero_mem _

theorem tri_sub (D : ℕ) (hD : ∀ j, D ≤ j → Subsingleton (C.X j)) (j : ℕ) (hj : D + 1 ≤ j) :
    Subsingleton ((coneTri C φ).A j) ∧ Subsingleton ((coneTri C φ).B j) ∧
      Subsingleton ((coneTri C φ).E j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h1 := hD (k + 1) (by omega)
  have h2 := hD k (by omega)
  have h3 : Subsingleton ((C.cone φ).X (k + 1)) := by
    show Subsingleton (C.X (k + 1) × C.X k)
    infer_instance
  exact ⟨hsub _ _ h3, hsub C _ h1, hsub C _ h1⟩

end
end CochainCone
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y Z : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)]
  [∀ n, AddCommGroup (Z n)] [∀ n, Module (H n) (Z n)]

theorem up_mk_eq_zero (x : ∀ n, X n) :
    (Submodule.Quotient.mk x : UPr U H X) = 0 ↔ ∀ᶠ n in (U : Filter ℕ), x n = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem up_mk_eq (x y : ∀ n, X n) :
    (Submodule.Quotient.mk x : UPr U H X) = Submodule.Quotient.mk y ↔ ∀ᶠ n in (U : Filter ℕ), x n = y n := by
  rw [Submodule.Quotient.eq]
  show (∀ᶠ n in (U : Filter ℕ), x n - y n = 0) ↔ _
  simp only [sub_eq_zero]

theorem upMap_mk (g : ∀ n, X n →ₗ[H n] Y n) (x : ∀ n, X n) :
    upMap U g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (fun n => g n (x n)) := rfl

theorem upMap_congr (g g' : ∀ n, X n →ₗ[H n] Y n) (h : ∀ᶠ n in (U : Filter ℕ), ∀ v, g n v = g' n v)
    (z : UPr U H X) : upMap U g z = upMap U g' z := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rw [upMap_mk, upMap_mk, up_mk_eq]
    filter_upwards [h] with n hn
    exact hn _

theorem upMap_comp (g : ∀ n, X n →ₗ[H n] Y n) (g' : ∀ n, Y n →ₗ[H n] Z n) (z : UPr U H X) :
    upMap U g' (upMap U g z) = upMap U (fun n => (g' n).comp (g n)) z := by
  induction z using Submodule.Quotient.induction_on with
  | H x => rfl

theorem upMap_id (g : ∀ n, X n →ₗ[H n] X n) (h : ∀ᶠ n in (U : Filter ℕ), ∀ v, g n v = v)
    (z : UPr U H X) : upMap U g z = z := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rw [upMap_mk, up_mk_eq]
    filter_upwards [h] with n hn
    exact hn _

theorem up_exact (g : ∀ n, X n →ₗ[H n] Y n) (g' : ∀ n, Y n →ₗ[H n] Z n)
    (h : ∀ᶠ n in (U : Filter ℕ), LinearMap.range (g n) = LinearMap.ker (g' n)) :
    LinearMap.range (upMap U g) = LinearMap.ker (upMap U g') := by
  ext z
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [LinearMap.mem_ker, upMap_mk, upMap_mk, up_mk_eq_zero]
        filter_upwards [h] with n hn
        have : g n (y n) ∈ LinearMap.ker (g' n) := hn ▸ ⟨y n, rfl⟩
        exact this
    · intro hz
      rw [LinearMap.mem_ker, upMap_mk, up_mk_eq_zero] at hz
      have hr : ∀ᶠ n in (U : Filter ℕ), x n ∈ LinearMap.range (g n) := by
        filter_upwards [h, hz] with n hn hzn
        rw [hn]
        exact hzn
      classical
      refine ⟨Submodule.Quotient.mk fun n =>
        if hx : x n ∈ LinearMap.range (g n) then (LinearMap.mem_range.mp hx).choose else 0, ?_⟩
      rw [upMap_mk, up_mk_eq]
      filter_upwards [hr] with n hn
      simp only [dif_pos hn]
      exact (LinearMap.mem_range.mp hn).choose_spec

theorem up_inj (g : ∀ n, X n →ₗ[H n] Y n) (h : ∀ᶠ n in (U : Filter ℕ), Function.Injective (g n)) :
    Function.Injective (upMap U g) := by
  intro z z'
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    induction z' using Submodule.Quotient.induction_on with
    | H y =>
      rw [upMap_mk, upMap_mk, up_mk_eq, up_mk_eq]
      intro he
      filter_upwards [h, he] with n hn hen
      exact hn hen

theorem up_sub (h : ∀ᶠ n in (U : Filter ℕ), Subsingleton (X n)) : Subsingleton (UPr U H X) := by
  refine ⟨fun z z' => ?_⟩
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    induction z' using Submodule.Quotient.induction_on with
    | H y =>
      rw [up_mk_eq]
      filter_upwards [h] with n hn
      exact Subsingleton.elim _ _

theorem up_fin (c : ℕ) (h : ∀ᶠ n in (U : Filter ℕ), Finite (X n) ∧ Nat.card (X n) ≤ c) :
    Finite (UPr U H X) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let e := Infinite.natEmbedding (UPr U H X)
  let r : Fin (c + 1) → ∀ n, X n := fun k => (Submodule.Quotient.mk_surjective _ (e k)).choose
  have hr : ∀ k, (Submodule.Quotient.mk (r k) : UPr U H X) = e k := fun k =>
    (Submodule.Quotient.mk_surjective _ (e k)).choose_spec
  have hne : ∀ k l : Fin (c + 1), ∀ᶠ n in (U : Filter ℕ), k ≠ l → r k n ≠ r l n := by
    intro k l
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun n h => absurd hkl h
    · have h1 : ¬ ∀ᶠ n in (U : Filter ℕ), r k n = r l n := by
        rw [← up_mk_eq (U := U) (H := H), hr, hr]
        intro h2
        exact hkl (Fin.ext (by simpa using e.injective h2))
      have h3 := (Ultrafilter.eventually_not (f := U)).mpr h1
      filter_upwards [h3] with n hn _
      exact hn
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ k l : Fin (c + 1), k ≠ l → r k n ≠ r l n := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    exact hne k
  obtain ⟨n, hn1, hn2⟩ := (h.and hall).exists
  have := hn1.1
  have hinj : Function.Injective fun k : Fin (c + 1) => r k n := by
    intro k l hkl
    by_contra hne'
    exact hn2 k l hne' hkl
  have := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have := hn1.2
  omega

theorem up_kill (r : ∀ n, H n) (h : ∀ᶠ n in (U : Filter ℕ), ∀ v : X n, r n • v = 0) (z : UPr U H X) :
    r • z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, up_mk_eq_zero]
    filter_upwards [h] with n hn
    exact hn (x n)
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] [IsLocalRing A]

theorem kill_pow {T : Type} [AddCommGroup T] [Module A T] [Finite T] :
    ∃ N, ∀ a ∈ maximalIdeal A ^ N, ∀ v : T, a • v = 0 := by
  haveI : IsArtinian A T := isArtinian_of_finite
  haveI : IsNoetherian A T := inferInstance
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := A) (M := T)
    ⟨fun k => OrderDual.toDual ((maximalIdeal A ^ k) • (⊤ : Submodule A T)), fun a b h =>
      OrderDual.toDual_le_toDual.mpr (Submodule.smul_mono_left (Ideal.pow_le_pow_right h))⟩
  have h1 : ((maximalIdeal A ^ n) • (⊤ : Submodule A T)) = (maximalIdeal A ^ (n + 1)) • ⊤ :=
    congrArg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
  have hle : (maximalIdeal A ^ n) • (⊤ : Submodule A T) ≤ maximalIdeal A • ((maximalIdeal A ^ n) • ⊤) := by
    rw [← Submodule.mul_smul, ← pow_succ', ← h1]
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _
    (IsNoetherian.noetherian _) hle (maximalIdeal_le_jacobson ⊥)
  refine ⟨n, fun a ha v => ?_⟩
  have : a • v ∈ (maximalIdeal A ^ n) • (⊤ : Submodule A T) := Submodule.smul_mem_smul ha Submodule.mem_top
  rw [hbot] at this
  exact (Submodule.mem_bot A).mp this

theorem fin_quot [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)] {Q : Type} [AddCommGroup Q] [Module A Q]
    [Module.Finite A Q] (k : ℕ) : Finite (Q ⧸ ((maximalIdeal A ^ k) • ⊤ : Submodule A Q)) := by
  haveI : Finite (A ⧸ maximalIdeal A ^ k) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) k
  exact Module.finite_of_finite (A ⧸ maximalIdeal A ^ k)

end

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] {Q : Type} [AddCommGroup Q] [Module A Q] [Module.Finite A Q]

omit [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Module.Finite A Q] in
theorem mem_pow_ideal (e : ℕ) (a : A) :
    a ∈ (maximalIdeal A ^ e • ⊤ : Submodule A A) ↔ a ∈ maximalIdeal A ^ e := by
  rw [smul_eq_mul, Ideal.mul_top]

omit [IsNoetherianRing A] in
theorem complete_lim (q : ℕ → Q) (hq : ∀ e, q (e + 1) - q e ∈ (maximalIdeal A ^ e • ⊤ : Submodule A Q)) :
    ∃ L, ∀ e, q e - L ∈ (maximalIdeal A ^ e • ⊤ : Submodule A Q) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := Q)
  have hspan : Submodule.span A (Set.range (fun i : S => (i : Q))) = ⊤ := by
    rw [Subtype.range_coe_subtype]; exact hS
  have hd : ∀ e, ∃ a : S → A, (∀ i, a i ∈ maximalIdeal A ^ e) ∧ ∑ i, a i • (i : Q) = q (e + 1) - q e := by
    intro e
    have h := hq e
    rw [← hspan, Submodule.mem_ideal_smul_span_iff_exists_sum] at h
    obtain ⟨a, ha, hs⟩ := h
    exact ⟨a, ha, by rw [← hs, Finsupp.sum_fintype]; intro i; simp⟩
  choose a ha hsum using hd
  let P : ℕ → S → A := fun E i => ∑ e ∈ Finset.range E, a e i
  have hP : ∀ i m n, m ≤ n → P n i - P m i ∈ maximalIdeal A ^ m := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : P (n + 1) i - P m i = (P n i - P m i) + a n i := by
        simp only [P, Finset.sum_range_succ]; ring
      rw [this]
      exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn (ha n i))
  have hc : ∀ i : S, ∃ c : A, ∀ n, P n i - c ∈ maximalIdeal A ^ n := by
    intro i
    obtain ⟨c, hc⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal A) (M := A))
      (f := fun n => P n i) (fun {m n} hmn => by
        rw [SModEq.sub_mem, mem_pow_ideal]
        have := hP i m n hmn
        rw [← neg_sub]; exact neg_mem this)
    exact ⟨c, fun n => by have := hc n; rw [SModEq.sub_mem, mem_pow_ideal] at this; exact this⟩
  choose c hc using hc
  refine ⟨q 0 + ∑ i, c i • (i : Q), fun E => ?_⟩
  have htel : q E = q 0 + ∑ i, P E i • (i : Q) := by
    have h1 : q E - q 0 = ∑ e ∈ Finset.range E, (q (e + 1) - q e) := (Finset.sum_range_sub q E).symm
    have h2 : ∑ i, P E i • (i : Q) = ∑ e ∈ Finset.range E, ∑ i, a e i • (i : Q) := by
      simp only [P, Finset.sum_smul]; exact Finset.sum_comm
    rw [h2]; simp only [hsum]; rw [← h1]; abel
  rw [htel]
  have : q 0 + ∑ i, P E i • (i : Q) - (q 0 + ∑ i, c i • (i : Q)) = ∑ i, (P E i - c i) • (i : Q) := by
    simp only [sub_smul, Finset.sum_sub_distrib]; abel
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hc i E) Submodule.mem_top

end

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] {Q : Type} [AddCommGroup Q] [Module A Q] [Module.Finite A Q]

omit [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Module.Finite A Q] in
theorem maximalIdeal_pow_smul_top_antitone {a b : ℕ} (h : a ≤ b) :
    (maximalIdeal A ^ b • ⊤ : Submodule A Q) ≤ maximalIdeal A ^ a • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

theorem chevalley_filtration_lemma [Finite (A ⧸ maximalIdeal A)] (F : ℕ → Submodule A Q) (hF : Antitone F)
    (hfin : ∀ i, ∃ e, (maximalIdeal A ^ e • ⊤ : Submodule A Q) ≤ F i) :
    ∀ i, ∃ k, F k ≤ (maximalIdeal A ^ i • ⊤ : Submodule A Q) ⊔ ⨅ k, F k := by
  classical
  have hst : ∀ e, ∃ n, ∀ k, n ≤ k → F k ⊔ (maximalIdeal A ^ e • ⊤ : Submodule A Q) =
      F n ⊔ (maximalIdeal A ^ e • ⊤ : Submodule A Q) := by
    intro e
    haveI := fin_quot (A := A) (Q := Q) e
    haveI : IsArtinian A (Q ⧸ (maximalIdeal A ^ e • ⊤ : Submodule A Q)) := isArtinian_of_finite
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := A)
      (M := Q ⧸ (maximalIdeal A ^ e • ⊤ : Submodule A Q))
      ⟨fun k => OrderDual.toDual (Submodule.map (maximalIdeal A ^ e • ⊤ : Submodule A Q).mkQ (F k)),
        fun a b h => OrderDual.toDual_le_toDual.mpr (Submodule.map_mono (hF h))⟩
    refine ⟨n, fun k hk => ?_⟩
    have := congrArg OrderDual.ofDual (hn k hk)
    rw [sup_comm, sup_comm (F n), ← Submodule.comap_map_mkQ, ← Submodule.comap_map_mkQ]
    exact congrArg _ this.symm
  choose n hn using hst
  let S : ℕ → Submodule A Q := fun e => F (n e) ⊔ maximalIdeal A ^ e • ⊤
  have hS1 : ∀ e k, S e ≤ F k ⊔ maximalIdeal A ^ e • ⊤ := by
    intro e k
    rcases le_total k (n e) with h | h
    · exact sup_le_sup_right (hF h) _
    · exact (hn e k h).ge
  have hS2 : ∀ e, ∀ y ∈ S e, ∃ z ∈ S (e + 1), y - z ∈ (maximalIdeal A ^ e • ⊤ : Submodule A Q) := by
    intro e y hy
    have hy' : y ∈ F (max (n e) (n (e + 1))) ⊔ maximalIdeal A ^ e • ⊤ := by
      rw [hn e _ (le_max_left _ _)]; exact hy
    obtain ⟨f, hf, w, hw, rfl⟩ := Submodule.mem_sup.mp hy'
    refine ⟨f, ?_, by simpa using hw⟩
    have : f ∈ F (max (n e) (n (e + 1))) ⊔ maximalIdeal A ^ (e + 1) • ⊤ := Submodule.mem_sup_left hf
    rw [hn (e + 1) _ (le_max_right _ _)] at this
    exact this
  intro i
  refine ⟨n i, fun q hq => ?_⟩
  let st : ℕ → Q → Q := fun e y => if h : y ∈ S (i + e) then Classical.choose (hS2 (i + e) y h) else y
  let r : ℕ → Q := fun e => Nat.rec (motive := fun _ => Q) q (fun e y => st e y) e
  have hr : ∀ e, r e ∈ S (i + e) := by
    intro e
    induction e with
    | zero => exact Submodule.mem_sup_left hq
    | succ e ih =>
      show st e (r e) ∈ S (i + e + 1)
      simp only [st, dif_pos ih]
      exact (Classical.choose_spec (hS2 (i + e) (r e) ih)).1
  have hdiff : ∀ e, r e - r (e + 1) ∈ (maximalIdeal A ^ (i + e) • ⊤ : Submodule A Q) := by
    intro e
    show r e - st e (r e) ∈ _
    simp only [st, dif_pos (hr e)]
    exact (Classical.choose_spec (hS2 (i + e) (r e) (hr e))).2
  obtain ⟨L, hL⟩ := complete_lim r (fun e => by
    have := maximalIdeal_pow_smul_top_antitone (A := A) (Q := Q) (show e ≤ i + e by omega) (hdiff e)
    rw [← neg_sub]; exact neg_mem this)
  have tel : ∀ e, r 0 - r e ∈ (maximalIdeal A ^ i • ⊤ : Submodule A Q) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      have : r 0 - r (e + 1) = (r 0 - r e) + (r e - r (e + 1)) := by abel
      rw [this]
      exact add_mem ih (maximalIdeal_pow_smul_top_antitone (A := A) (Q := Q) (show i ≤ i + e by omega) (hdiff e))
  have hLG : L ∈ ⨅ k, F k := by
    rw [Submodule.mem_iInf]
    intro K
    obtain ⟨e, he⟩ := hfin K
    have h1 : r e ∈ F K := by
      have := hS1 (i + e) K (hr e)
      exact (sup_le le_rfl (le_trans (maximalIdeal_pow_smul_top_antitone (A := A) (Q := Q) (show e ≤ i + e by omega)) he)) this
    have h2 : r e - L ∈ F K := he (hL e)
    have : L = r e - (r e - L) := by abel
    rw [this]; exact sub_mem h1 h2
  refine Submodule.mem_sup.mpr ⟨q - L, ?_, L, hLG, by abel⟩
  have : q - L = (r 0 - r i) + (r i - L) := by simp [r]
  rw [this]
  exact add_mem (tel i) (hL i)

omit [IsAdicComplete (maximalIdeal A) A] in
theorem artin_rees_maximalIdeal (S : Submodule A Q) : ∀ i, ∃ k, ∀ v : S,
    (v : Q) ∈ (maximalIdeal A ^ k • ⊤ : Submodule A Q) → v ∈ (maximalIdeal A ^ i • ⊤ : Submodule A S) := by
  intro i
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A) S
  refine ⟨i + c, fun v hv => ?_⟩
  have h1 : (v : Q) ∈ (maximalIdeal A ^ (i + c) • ⊤ : Submodule A Q) ⊓ S := ⟨hv, v.2⟩
  rw [hc (i + c) (by omega), Nat.add_sub_cancel] at h1
  have h2 : (v : Q) ∈ maximalIdeal A ^ i • S := Submodule.smul_mono le_rfl inf_le_right h1
  have h3 : Submodule.map S.subtype (maximalIdeal A ^ i • ⊤) = maximalIdeal A ^ i • S := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [← h3] at h2
  obtain ⟨w, hw, hwv⟩ := h2
  rwa [Subtype.ext hwv] at hw

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

theorem map_mem_smul {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (f : X →ₗ[A] Y) (I : Ideal A) {v : X} (hv : v ∈ (I • ⊤ : Submodule A X)) : f v ∈ (I • ⊤ : Submodule A Y) := by
  have : f v ∈ Submodule.map f (I • ⊤) := Submodule.mem_map_of_mem hv
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

def subAct {X : Type} [AddCommGroup X] [Module A X] (act : Δ →* Module.End A X) (S : Submodule A X)
    (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S) : Δ →* Module.End A S where
  toFun δ := (act δ).restrict (fun v hv => hS δ v hv)
  map_one' := by ext v; simp
  map_mul' δ δ' := by ext v; simp [Module.End.mul_apply]

def quoAct {X : Type} [AddCommGroup X] [Module A X] (act : Δ →* Module.End A X) (S : Submodule A X)
    (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S) : Δ →* Module.End A (X ⧸ S) where
  toFun δ := S.mapQ S (act δ) (fun v hv => hS δ v hv)
  map_one' := by ext v; simp
  map_mul' δ δ' := by ext v; simp

variable [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]

def adicProfiniteModule₂ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X] (act : Δ →* Module.End A X) :
    ProfiniteCoefficientModule A Δ where
  X := X
  act := act
  F k := (maximalIdeal A ^ k • ⊤ : Submodule A X)
  anti a b h := maximalIdeal_pow_smul_top_antitone h
  stab i δ v hv := map_mem_smul (act δ) _ hv
  fin i := fin_quot i

def mHom {X Y : Type} [AddCommGroup X] [Module A X] [Module.Finite A X] [AddCommGroup Y] [Module A Y]
    [Module.Finite A Y] (actX : Δ →* Module.End A X) (actY : Δ →* Module.End A Y) (φ : X →ₗ[A] Y)
    (hφ : ∀ δ v, φ (actX δ v) = actY δ (φ v)) : ProfiniteCoefficientModule.Hom (adicProfiniteModule₂ X actX) (adicProfiniteModule₂ Y actY) :=
  ⟨φ, hφ, fun i => ⟨i, fun v hv => map_mem_smul φ _ hv⟩⟩

omit [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)] in
theorem ker_stab {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (actX : Δ →* Module.End A X) (actY : Δ →* Module.End A Y) (φ : X →ₗ[A] Y)
    (hφ : ∀ δ v, φ (actX δ v) = actY δ (φ v)) : ∀ δ, ∀ v ∈ LinearMap.ker φ, actX δ v ∈ LinearMap.ker φ := by
  intro δ v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [hφ, hv, map_zero]

abbrev kernelProfiniteModule {X Y : Type} [AddCommGroup X] [Module A X] [Module.Finite A X] [AddCommGroup Y] [Module A Y]
    (actX : Δ →* Module.End A X) (actY : Δ →* Module.End A Y) (φ : X →ₗ[A] Y)
    (hφ : ∀ δ v, φ (actX δ v) = actY δ (φ v)) : ProfiniteCoefficientModule A Δ :=
  adicProfiniteModule₂ (LinearMap.ker φ) (subAct actX _ (ker_stab actX actY φ hφ))

def kernelInclusionHom {X Y : Type} [AddCommGroup X] [Module A X] [Module.Finite A X] [AddCommGroup Y] [Module A Y]
    (actX : Δ →* Module.End A X) (actY : Δ →* Module.End A Y) (φ : X →ₗ[A] Y)
    (hφ : ∀ δ v, φ (actX δ v) = actY δ (φ v)) : ProfiniteCoefficientModule.Hom (kernelProfiniteModule actX actY φ hφ) (adicProfiniteModule₂ X actX) :=
  mHom _ actX (LinearMap.ker φ).subtype (fun δ v => rfl)

theorem shortExact_kernel_of_surjective {X Y : Type} [AddCommGroup X] [Module A X] [Module.Finite A X] [AddCommGroup Y] [Module A Y]
    [Module.Finite A Y] (actX : Δ →* Module.End A X) (actY : Δ →* Module.End A Y) (φ : X →ₗ[A] Y)
    (hφ : ∀ δ v, φ (actX δ v) = actY δ (φ v)) (hs : Function.Surjective φ) :
    ProfiniteCoefficientModule.Ses (kernelInclusionHom actX actY φ hφ) (mHom actX actY φ hφ) := by
  refine ⟨Subtype.val_injective, hs, Submodule.range_subtype _, fun i => ?_, fun i => ⟨i, fun w hw => ?_⟩⟩
  · obtain ⟨k, hk⟩ := artin_rees_maximalIdeal (LinearMap.ker φ) i
    exact ⟨k, fun v hv => hk v hv⟩
  · have h1 : (maximalIdeal A ^ i • ⊤ : Submodule A Y) = Submodule.map φ (maximalIdeal A ^ i • ⊤) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hs]
    have hw' : w ∈ (maximalIdeal A ^ i • ⊤ : Submodule A Y) := hw
    rw [h1] at hw'
    obtain ⟨v, hv, rfl⟩ := hw'
    exact ⟨v, hv, rfl⟩

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {R : Type} [CommRing R]

theorem hmap_eq_comp_of_f_eq {C C' C'' : NonnegCochainComplex R} (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C'') (h : NonnegCochainMap C C'') (j : ℕ)
    (H : ∀ v, h.f j v = g.f j (f.f j v)) (x : C.H j) : h.hmap j x = g.hmap j (f.hmap j x) := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls C j x
  simp only [CochainCone.hmap_cocycleClass]
  rw [CochainCone.hcls_eq_hcls_iff, H, sub_self]
  exact zero_mem _

theorem hmap_eq_self_of_f_eq {C : NonnegCochainComplex R} (h : NonnegCochainMap C C) (j : ℕ) (H : ∀ v, h.f j v = v) (x : C.H j) :
    h.hmap j x = x := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls C j x
  simp only [CochainCone.hmap_cocycleClass]
  rw [CochainCone.hcls_eq_hcls_iff, H, sub_self]
  exact zero_mem _

theorem shiftedMap_comp {C C' C'' : NonnegCochainComplex R} (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C'') (h : NonnegCochainMap C C'')
    (H : ∀ j v, h.f j v = g.f j (f.f j v)) : ∀ j b, h.shF j b = g.shF j (f.shF j b)
  | 0, _ => rfl
  | j + 1, b => H j b

theorem cohomologyClass_congr₃ {C : NonnegCochainComplex R} (j : ℕ) {v w : C.X j} (hv : C.d j v = 0) (hw : C.d j w = 0) (h : v = w) :
    CochainCone.cocycleClass C j v hv = CochainCone.cocycleClass C j w hw := by
  subst h; rfl

theorem shiftedMap_id {C : NonnegCochainComplex R} (h : NonnegCochainMap C C) (H : ∀ j v, h.f j v = v) : ∀ j b, h.shF j b = b
  | 0, _ => by
    haveI : Subsingleton (C.shX 0) := inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _
  | j + 1, b => H j b
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

def killedAtLevel (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) (n : ℕ) : Prop := (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥

theorem eventually_kil (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) : ∀ᶠ n in (U : Filter ℕ), killedAtLevel 𝔇 a n := by
  obtain ⟨k, hk⟩ := 𝔇.nil a
  filter_upwards [𝔇.lim.eventually (Filter.eventually_ge_atTop k)] with n hn
  refine eq_bot_iff.mpr (le_trans (Submodule.smul_mono_left (Ideal.pow_le_pow_right hn)) ?_)
  rw [hk]

theorem finiteSlopeLevelMap_comp (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b)
    (g : FiniteCoefficientModule.Hom b c) (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (j : ℕ) (x : 𝔇.FiniteSlopeCohomology n t u a j) :
    finiteSlopeLevelMap 𝔇 n t u (g.comp f) j x = finiteSlopeLevelMap 𝔇 n t u g j (finiteSlopeLevelMap 𝔇 n t u f j x) := by
  have H : ∀ j v, (𝔇.map n (g.comp f)).f j v = (𝔇.map n g).f j ((𝔇.map n f).f j v) :=
    fun j v => 𝔇.map_comp n f g j v ha hb hc
  refine hmap_eq_comp_of_f_eq _ _ _ j (fun v => ?_) x
  obtain ⟨v1, v2⟩ := v
  exact Prod.ext (H j v1) (shiftedMap_comp _ _ _ H j v2)

theorem finiteSlopeLevelMap_id (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) {a : FiniteCoefficientModule A Δ} (e : FiniteCoefficientModule.Hom a a)
    (he : ∀ v, e.1 v = v) (ha : killedAtLevel 𝔇 a n) (j : ℕ) (x : 𝔇.FiniteSlopeCohomology n t u a j) : finiteSlopeLevelMap 𝔇 n t u e j x = x := by
  have h1 : e = FiniteCoefficientModule.smulHom₂ a 1 := Subtype.ext (LinearMap.ext fun v => by
    rw [he]; simp [FiniteCoefficientModule.smulHom₂])
  have H : ∀ j v, (𝔇.map n e).f j v = v := fun j v => by
    rw [h1, 𝔇.map_smul n a 1 j v ha, map_one, one_smul]
  refine hmap_eq_self_of_f_eq _ j (fun v => ?_) x
  obtain ⟨v1, v2⟩ := v
  exact Prod.ext (H j v1) (shiftedMap_id _ H j v2)

theorem finiteSlopeLevelMap_smul (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (y : A) (ha : killedAtLevel 𝔇 a n)
    (j : ℕ) (x : 𝔇.FiniteSlopeCohomology n t u a j) : finiteSlopeLevelMap 𝔇 n t u (FiniteCoefficientModule.smulHom₂ a y) j x = 𝔇.s n y • x := by
  have H : ∀ j v, (𝔇.map n (FiniteCoefficientModule.smulHom₂ a y)).f j v = 𝔇.s n y • v := fun j v => 𝔇.map_smul n a y j v ha
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  unfold finiteSlopeLevelMap
  rw [CochainCone.hmap_cocycleClass]
  have : 𝔇.s n y • CochainCone.cocycleClass _ j v hv = CochainCone.cocycleClass _ j (𝔇.s n y • v) (by rw [map_smul, hv, smul_zero]) := rfl
  rw [this]
  obtain ⟨v1, v2⟩ := v
  have e2 : ∀ j (b : (𝔇.D n a).shX j), (𝔇.map n (FiniteCoefficientModule.smulHom₂ a y)).shF j b = 𝔇.s n y • b
    | 0, _ => by
      haveI : Subsingleton ((𝔇.D n a).shX 0) := inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
    | j + 1, b => H j b
  have : (NonnegCochainMap.coneMap (φ := 𝔇.phi n t u a) (φ' := 𝔇.phi n t u a) (𝔇.map n (FiniteCoefficientModule.smulHom₂ a y)) (fun j v => by
      simp only [PatchedFunctor.phi, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul])).f j (v1, v2) =
      𝔇.s n y • (v1, v2) := Prod.ext (H j v1) (e2 j v2)
  exact cohomologyClass_congr₃ j _ _ this

theorem finiteSlopeUltraproductMap_comp (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b)
    (g : FiniteCoefficientModule.Hom b c) (j : ℕ) (x : 𝔇.FiniteSlopeUltraproduct t u a j) :
    finiteSlopeUltraproductMap 𝔇 t u (g.comp f) j x = finiteSlopeUltraproductMap 𝔇 t u g j (finiteSlopeUltraproductMap 𝔇 t u f j x) := by
  unfold finiteSlopeUltraproductMap
  rw [upMap_comp]
  refine upMap_congr _ _ ?_ x
  filter_upwards [eventually_kil 𝔇 a, eventually_kil 𝔇 b, eventually_kil 𝔇 c] with n ha hb hc
  exact fun v => finiteSlopeLevelMap_comp 𝔇 n t u f g ha hb hc j v

theorem finiteSlopeUltraproductMap_id (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {a : FiniteCoefficientModule A Δ} (e : FiniteCoefficientModule.Hom a a)
    (he : ∀ v, e.1 v = v) (j : ℕ) (x : 𝔇.FiniteSlopeUltraproduct t u a j) : finiteSlopeUltraproductMap 𝔇 t u e j x = x := by
  refine upMap_id _ ?_ x
  filter_upwards [eventually_kil 𝔇 a] with n ha
  exact fun v => finiteSlopeLevelMap_id 𝔇 n t u e he ha j v

theorem finiteSlopeUltraproductMap_smul (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (y : A) (j : ℕ)
    (x : 𝔇.FiniteSlopeUltraproduct t u a j) : finiteSlopeUltraproductMap 𝔇 t u (FiniteCoefficientModule.smulHom₂ a y) j x = (fun n => 𝔇.s n y) • x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    unfold finiteSlopeUltraproductMap
    rw [upMap_mk, ← Submodule.Quotient.mk_smul, up_mk_eq]
    filter_upwards [eventually_kil 𝔇 a] with n ha
    exact finiteSlopeLevelMap_smul 𝔇 n t u a y ha j (x n)

def finiteSlopeSystem (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule M) where
  X W := 𝔇.FiniteSlopeUltraproduct t u (finiteQuotientModule M W) j
  m W W' h := finiteSlopeUltraproductMap 𝔇 t u (qHom M h) j
  m_id W v := finiteSlopeUltraproductMap_id 𝔇 t u _ (fun v => by
    induction v using Submodule.Quotient.induction_on; rfl) j v
  m_comp W W' W'' h1 h2 v := by
    have : (qHom M h2).comp (qHom M h1) = qHom M (h1.trans h2) := Subtype.ext (LinearMap.ext fun v => by
      induction v using Submodule.Quotient.induction_on; rfl)
    rw [← finiteSlopeUltraproductMap_comp, this]

end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

theorem card_mid {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : LinearMap.range f = LinearMap.ker g) [Finite X] [Finite Z] :
    Finite Y ∧ Nat.card Y ≤ Nat.card X * Nat.card Z := by
  classical
  let σ : Z → Y := fun z => if hz : ∃ y, g y = z then hz.choose else 0
  have hσ : ∀ y, g (σ (g y)) = g y := fun y => by
    have hz : ∃ y', g y' = g y := ⟨y, rfl⟩
    simp only [σ, dif_pos hz]
    exact hz.choose_spec
  have hk : ∀ y, y - σ (g y) ∈ LinearMap.range f := fun y => by
    rw [h, LinearMap.mem_ker, map_sub, hσ, sub_self]
  let φ : Y → X × Z := fun y => ((LinearMap.mem_range.mp (hk y)).choose, g y)
  have hφ : Function.Injective φ := by
    intro y y' hyy
    simp only [φ, Prod.mk.injEq] at hyy
    have e1 := (LinearMap.mem_range.mp (hk y)).choose_spec
    have e2 := (LinearMap.mem_range.mp (hk y')).choose_spec
    rw [hyy.1, e2, hyy.2] at e1
    exact (sub_left_inj.mp e1).symm
  have hY : Finite Y := Finite.of_injective φ hφ
  refine ⟨hY, ?_⟩
  calc Nat.card Y ≤ Nat.card (X × Z) := Nat.card_le_card_of_injective φ hφ
    _ = Nat.card X * Nat.card Z := Nat.card_prod X Z

theorem sub_mid {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : LinearMap.range f = LinearMap.ker g) [Subsingleton X] [Subsingleton Z] : Subsingleton Y := by
  refine ⟨fun y y' => ?_⟩
  have hy : ∀ y : Y, y = 0 := fun y => by
    have : y ∈ LinearMap.ker g := by rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    rw [← h] at this
    obtain ⟨x, rfl⟩ := this
    rw [Subsingleton.elim x 0, map_zero]
  rw [hy y, hy y']

section
variable {R : Type} [CommRing R] (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C)

theorem cone_fin0 [Finite (C.H 0)] : Finite ((C.cone φ).H 0) ∧ Nat.card ((C.cone φ).H 0) ≤ Nat.card (C.H 0) :=
  ⟨Finite.of_injective _ (CochainCone.inj0 C φ), Nat.card_le_card_of_injective _ (CochainCone.inj0 C φ)⟩

theorem cone_fin (j : ℕ) [Finite (C.H j)] [Finite (C.H (j + 1))] : Finite ((C.cone φ).H (j + 1)) ∧
    Nat.card ((C.cone φ).H (j + 1)) ≤ Nat.card (C.H j) * Nat.card (C.H (j + 1)) :=
  card_mid _ _ (CochainCone.ex3 C φ j)

theorem cone_sub (j : ℕ) [Subsingleton (C.H j)] [Subsingleton (C.H (j + 1))] :
    Subsingleton ((C.cone φ).H (j + 1)) :=
  sub_mid _ _ (CochainCone.ex3 C φ j)
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem eventually_finite_card_finiteSlopeLevel_le (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) : ∃ c : ℕ → ℕ,
    ∀ᶠ n in (U : Filter ℕ), ∀ j, Finite (𝔇.FiniteSlopeCohomology n t u a j) ∧ Nat.card (𝔇.FiniteSlopeCohomology n t u a j) ≤ c j := by
  obtain ⟨c, hc⟩ := 𝔇.bnd a
  refine ⟨fun j => Nat.rec (c 0) (fun j _ => c j * c (j + 1)) j, ?_⟩
  filter_upwards [hc] with n hn
  intro j
  cases j with
  | zero =>
    haveI := (hn 0).1
    obtain ⟨h1, h2⟩ := cone_fin0 (𝔇.D n a) (𝔇.phi n t u a)
    exact ⟨h1, h2.trans (hn 0).2⟩
  | succ j =>
    haveI := (hn j).1
    haveI := (hn (j + 1)).1
    obtain ⟨h1, h2⟩ := cone_fin (𝔇.D n a) (𝔇.phi n t u a) j
    exact ⟨h1, h2.trans (Nat.mul_le_mul (hn j).2 (hn (j + 1)).2)⟩

theorem finite_finiteSlopeUltraproduct (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (j : ℕ) : Finite (𝔇.FiniteSlopeUltraproduct t u a j) := by
  obtain ⟨c, hc⟩ := eventually_finite_card_finiteSlopeLevel_le 𝔇 t u a
  exact up_fin (c j) (by filter_upwards [hc] with n hn; exact hn j)

theorem subsingleton_finiteSlopeUltraproduct_of_topDegree (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) (j : ℕ) (hj : 𝔇.TopDegree + 2 ≤ j) :
    Subsingleton (𝔇.FiniteSlopeUltraproduct t u a j) := by
  apply up_sub
  filter_upwards [eventually_kil 𝔇 a] with n ha
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  haveI := 𝔇.top n a i ha (by omega)
  haveI := 𝔇.top n a (i + 1) ha (by omega)
  exact cone_sub (𝔇.D n a) (𝔇.phi n t u a) i
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

theorem prod_ex {R : Type} [CommRing R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type} [AddCommGroup X₁] [Module R X₁]
    [AddCommGroup Y₁] [Module R Y₁] [AddCommGroup Z₁] [Module R Z₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup Z₂] [Module R Z₂]
    (f₁ : X₁ →ₗ[R] Y₁) (g₁ : Y₁ →ₗ[R] Z₁) (f₂ : X₂ →ₗ[R] Y₂) (g₂ : Y₂ →ₗ[R] Z₂)
    (h₁ : Function.Injective f₁ ∧ Function.Surjective g₁ ∧ LinearMap.range f₁ = LinearMap.ker g₁)
    (h₂ : Function.Injective f₂ ∧ Function.Surjective g₂ ∧ LinearMap.range f₂ = LinearMap.ker g₂) :
    Function.Injective (LinearMap.prodMap f₁ f₂) ∧ Function.Surjective (LinearMap.prodMap g₁ g₂) ∧
      LinearMap.range (LinearMap.prodMap f₁ f₂) = LinearMap.ker (LinearMap.prodMap g₁ g₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.coe_prodMap]; exact h₁.1.prodMap h₂.1
  · rw [LinearMap.coe_prodMap]; exact h₁.2.1.prodMap h₂.2.1
  · rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, h₁.2.2, h₂.2.2]

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)

def coneMapAtLevel (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) :
    NonnegCochainMap ((𝔇.D n a).cone (𝔇.phi n t u a)) ((𝔇.D n b).cone (𝔇.phi n t u b)) :=
  NonnegCochainMap.coneMap (𝔇.map n f) (fun j v => by
    simp only [PatchedFunctor.phi, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul])

theorem finiteSlopeLevelMap_eq (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) :
    finiteSlopeLevelMap 𝔇 n t u f j = (coneMapAtLevel 𝔇 t u n f).hmap j := rfl

theorem cmap_shortExact (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (ha : killedAtLevel 𝔇 a n)
    (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) (j : ℕ) :
    Function.Injective ((coneMapAtLevel 𝔇 t u n f).f j) ∧ Function.Surjective ((coneMapAtLevel 𝔇 t u n g).f j) ∧
      LinearMap.range ((coneMapAtLevel 𝔇 t u n f).f j) = LinearMap.ker ((coneMapAtLevel 𝔇 t u n g).f j) := by
  have E := 𝔇.exact n f g ha hb hc hfg
  refine prod_ex _ _ _ _ (E j) ?_
  cases j with
  | zero =>
    haveI : Subsingleton ((𝔇.D n a).shX 0) := inferInstanceAs (Subsingleton PUnit)
    haveI : Subsingleton ((𝔇.D n b).shX 0) := inferInstanceAs (Subsingleton PUnit)
    haveI : Subsingleton ((𝔇.D n c).shX 0) := inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun x y _ => Subsingleton.elim x y, fun z => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ j => exact E j

theorem coneMapAtLevel_comm (n : ℕ) {a b a' b' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b')
    (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (H : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v))
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (ha' : killedAtLevel 𝔇 a' n) (hb' : killedAtLevel 𝔇 b' n) :
    ∀ j v, (coneMapAtLevel 𝔇 t u n h₂).f j ((coneMapAtLevel 𝔇 t u n f).f j v) = (coneMapAtLevel 𝔇 t u n f').f j ((coneMapAtLevel 𝔇 t u n h₁).f j v) := by
  have HH : h₂.comp f = f'.comp h₁ := Subtype.ext (LinearMap.ext H)
  have e1 : ∀ j x, (𝔇.map n h₂).f j ((𝔇.map n f).f j x) = (𝔇.map n f').f j ((𝔇.map n h₁).f j x) := by
    intro j x
    rw [← 𝔇.map_comp n f h₂ j x ha hb hb', HH, 𝔇.map_comp n h₁ f' j x ha ha' hb']
  intro j v
  obtain ⟨x, y⟩ := v
  refine Prod.ext (e1 j x) ?_
  cases j with
  | zero =>
    haveI : Subsingleton ((𝔇.D n b').shX 0) := inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _
  | succ j => exact e1 j y

def kδ (hS : T.Snake) (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) :
    𝔇.FiniteSlopeCohomology n t u c j →ₗ[𝔇.H n] 𝔇.FiniteSlopeCohomology n t u a (j + 1) :=
  (Classical.choose (hS (𝔇.H n))) (coneMapAtLevel 𝔇 t u n f) (coneMapAtLevel 𝔇 t u n g) j

theorem finiteSlopeLevelMap_longExact (hS : T.Snake) (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) :
    Function.Injective (finiteSlopeLevelMap 𝔇 n t u f 0) ∧ ∀ j,
      LinearMap.range (finiteSlopeLevelMap 𝔇 n t u f j) = LinearMap.ker (finiteSlopeLevelMap 𝔇 n t u g j) ∧
      LinearMap.range (finiteSlopeLevelMap 𝔇 n t u g j) = LinearMap.ker (kδ 𝔇 t u hS n f g j) ∧
      LinearMap.range (kδ 𝔇 t u hS n f g j) = LinearMap.ker (finiteSlopeLevelMap 𝔇 n t u f (j + 1)) :=
  (Classical.choose_spec (hS (𝔇.H n))).1 _ _ _ (coneMapAtLevel 𝔇 t u n f) (coneMapAtLevel 𝔇 t u n g)
    (cmap_shortExact 𝔇 t u n f g ha hb hc hfg)

theorem finiteSlopeLevelMap_connecting_naturality (hS : T.Snake) (n : ℕ) {a b c a' b' c' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (f' : FiniteCoefficientModule.Hom a' b') (g' : FiniteCoefficientModule.Hom b' c') (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (h₃ : FiniteCoefficientModule.Hom c c')
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (ha' : killedAtLevel 𝔇 a' n) (hb' : killedAtLevel 𝔇 b' n)
    (hc' : killedAtLevel 𝔇 c' n) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) (hfg' : FiniteCoefficientModule.IsShortExact₂ f' g')
    (H₁ : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (H₂ : ∀ v, h₃.1 (g.1 v) = g'.1 (h₂.1 v)) (j : ℕ)
    (v : 𝔇.FiniteSlopeCohomology n t u c j) :
    kδ 𝔇 t u hS n f' g' j (finiteSlopeLevelMap 𝔇 n t u h₃ j v) = finiteSlopeLevelMap 𝔇 n t u h₁ (j + 1) (kδ 𝔇 t u hS n f g j v) :=
  (Classical.choose_spec (hS (𝔇.H n))).2 _ _ _ _ _ _ (coneMapAtLevel 𝔇 t u n f) (coneMapAtLevel 𝔇 t u n g) (coneMapAtLevel 𝔇 t u n f')
    (coneMapAtLevel 𝔇 t u n g') (coneMapAtLevel 𝔇 t u n h₁) (coneMapAtLevel 𝔇 t u n h₂) (coneMapAtLevel 𝔇 t u n h₃)
    (cmap_shortExact 𝔇 t u n f g ha hb hc hfg) (cmap_shortExact 𝔇 t u n f' g' ha' hb' hc' hfg')
    (coneMapAtLevel_comm 𝔇 t u n f f' h₁ h₂ H₁ ha hb ha' hb') (coneMapAtLevel_comm 𝔇 t u n g g' h₂ h₃ H₂ hb hc hb' hc') j v

def kuδ (hS : T.Snake) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) :
    𝔇.FiniteSlopeUltraproduct t u c j →ₗ[∀ n, 𝔇.H n] 𝔇.FiniteSlopeUltraproduct t u a (j + 1) :=
  upMap U fun n => kδ 𝔇 t u hS n f g j

theorem finiteSlopeUltraproductMap_longExact (hS : T.Snake) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) :
    Function.Injective (finiteSlopeUltraproductMap 𝔇 t u f 0) ∧ ∀ j,
      LinearMap.range (finiteSlopeUltraproductMap 𝔇 t u f j) = LinearMap.ker (finiteSlopeUltraproductMap 𝔇 t u g j) ∧
      LinearMap.range (finiteSlopeUltraproductMap 𝔇 t u g j) = LinearMap.ker (kuδ 𝔇 t u hS f g j) ∧
      LinearMap.range (kuδ 𝔇 t u hS f g j) = LinearMap.ker (finiteSlopeUltraproductMap 𝔇 t u f (j + 1)) := by
  have E : ∀ᶠ n in (U : Filter ℕ), _ := (eventually_kil 𝔇 a).and ((eventually_kil 𝔇 b).and (eventually_kil 𝔇 c))
  have L : ∀ᶠ n in (U : Filter ℕ), _ := E.mono fun n h => finiteSlopeLevelMap_longExact 𝔇 t u hS n f g h.1 h.2.1 h.2.2 hfg
  refine ⟨up_inj _ (L.mono fun n h => h.1), fun j => ⟨?_, ?_, ?_⟩⟩
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).1)
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).2.1)
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).2.2)

theorem finiteSlopeUltraproduct_connecting_natural (hS : T.Snake) {a b c a' b' c' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (f' : FiniteCoefficientModule.Hom a' b') (g' : FiniteCoefficientModule.Hom b' c') (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (h₃ : FiniteCoefficientModule.Hom c c')
    (hfg : FiniteCoefficientModule.IsShortExact₂ f g) (hfg' : FiniteCoefficientModule.IsShortExact₂ f' g')
    (H₁ : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (H₂ : ∀ v, h₃.1 (g.1 v) = g'.1 (h₂.1 v)) (j : ℕ)
    (v : 𝔇.FiniteSlopeUltraproduct t u c j) :
    kuδ 𝔇 t u hS f' g' j (finiteSlopeUltraproductMap 𝔇 t u h₃ j v) = finiteSlopeUltraproductMap 𝔇 t u h₁ (j + 1) (kuδ 𝔇 t u hS f g j v) := by
  unfold kuδ finiteSlopeUltraproductMap
  rw [upMap_comp, upMap_comp]
  refine upMap_congr _ _ ?_ v
  filter_upwards [eventually_kil 𝔇 a, eventually_kil 𝔇 b, eventually_kil 𝔇 c, eventually_kil 𝔇 a', eventually_kil 𝔇 b', eventually_kil 𝔇 c']
    with n ha hb hc ha' hb' hc'
  exact fun w => finiteSlopeLevelMap_connecting_naturality 𝔇 t u hS n f g f' g' h₁ h₂ h₃ ha hb hc ha' hb' hc' hfg hfg' H₁ H₂ j w

theorem finiteSlopeUltraproductMap_comm {a b a' b' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b') (h₁ : FiniteCoefficientModule.Hom a a')
    (h₂ : FiniteCoefficientModule.Hom b b') (H : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (j : ℕ) (v : 𝔇.FiniteSlopeUltraproduct t u a j) :
    finiteSlopeUltraproductMap 𝔇 t u h₂ j (finiteSlopeUltraproductMap 𝔇 t u f j v) = finiteSlopeUltraproductMap 𝔇 t u f' j (finiteSlopeUltraproductMap 𝔇 t u h₁ j v) := by
  rw [← finiteSlopeUltraproductMap_comp, ← finiteSlopeUltraproductMap_comp]
  have HH : h₂.comp f = f'.comp h₁ := Subtype.ext (LinearMap.ext H)
  rw [HH]
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {M N P : ProfiniteCoefficientModule A Δ}

def pull (f : ProfiniteCoefficientModule.Hom M N) (W : OpenStableSubmodule N) : OpenStableSubmodule M :=
  ⟨W.1.comap f.1, by
    obtain ⟨k, hk⟩ := W.2.1
    obtain ⟨i, hi⟩ := f.2.2 k
    exact ⟨i, fun v hv => hk (hi v hv)⟩,
   fun δ v hv => by
    show f.1 (M.act δ v) ∈ W.1
    rw [f.2.1]
    exact W.2.2 δ _ hv⟩

def push (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) (W : OpenStableSubmodule N) : OpenStableSubmodule P :=
  ⟨W.1.map g.1, by
    obtain ⟨k, hk⟩ := W.2.1
    obtain ⟨i, hi⟩ := hg k
    exact ⟨i, fun w hw => by
      obtain ⟨v, hv, rfl⟩ := hi w hw
      exact Submodule.mem_map_of_mem (hk hv)⟩,
   fun δ w hw => by
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hw
    rw [← g.2.1]
    exact Submodule.mem_map_of_mem (W.2.2 δ v hv)⟩

theorem pull_mono (f : ProfiniteCoefficientModule.Hom M N) : Monotone (pull f) := fun _ _ h _ hv => h hv

theorem push_mono (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) :
    Monotone (push g hg) := fun _ _ h => Submodule.map_mono h

def fW (f : ProfiniteCoefficientModule.Hom M N) (W : OpenStableSubmodule N) : FiniteCoefficientModule.Hom (finiteQuotientModule M (pull f W)) (finiteQuotientModule N W) :=
  ⟨Submodule.mapQ _ _ f.1 le_rfl, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (f.1 (M.act δ v)) = Submodule.Quotient.mk (N.act δ (f.1 v))
      rw [f.2.1]⟩

def gW (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) (W : OpenStableSubmodule N) :
    FiniteCoefficientModule.Hom (finiteQuotientModule N W) (finiteQuotientModule P (push g hg W)) :=
  ⟨Submodule.mapQ _ _ g.1 (fun v hv => Submodule.mem_map_of_mem hv), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (g.1 (N.act δ v)) = Submodule.Quotient.mk (P.act δ (g.1 v))
      rw [g.2.1]⟩

theorem shortExact_openQuotient (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (W : OpenStableSubmodule N) :
    FiniteCoefficientModule.IsShortExact₂ (fW f W) (gW g hfg.2.2.2.2 W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      induction y using Submodule.Quotient.induction_on with
      | H b =>
        have e : Submodule.Quotient.mk (f.1 a) = (Submodule.Quotient.mk (f.1 b) : N.X ⧸ W.1) := hxy
        rw [Submodule.Quotient.eq] at e
        show (Submodule.Quotient.mk a : M.X ⧸ (pull f W).1) = Submodule.Quotient.mk b
        rw [Submodule.Quotient.eq]
        show f.1 (a - b) ∈ W.1
        rw [map_sub]
        exact e
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H w =>
      obtain ⟨v, rfl⟩ := hfg.2.1 w
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  · ext y
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      constructor
      · rintro ⟨x, hx⟩
        induction x using Submodule.Quotient.induction_on with
        | H m =>
          rw [← hx, LinearMap.mem_ker]
          show Submodule.Quotient.mk (g.1 (f.1 m)) = (0 : P.X ⧸ (push g hfg.2.2.2.2 W).1)
          have : f.1 m ∈ LinearMap.ker g.1 := hfg.2.2.1 ▸ LinearMap.mem_range_self f.1 m
          rw [LinearMap.mem_ker.mp this]
          rfl
      · intro hy
        have e : Submodule.Quotient.mk (g.1 v) = (0 : P.X ⧸ (push g hfg.2.2.2.2 W).1) := hy
        rw [Submodule.Quotient.mk_eq_zero] at e
        obtain ⟨v', hv', he⟩ := (Submodule.mem_map).mp e
        have hk : v - v' ∈ LinearMap.ker g.1 := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
        rw [← hfg.2.2.1] at hk
        obtain ⟨m, hm⟩ := hk
        refine ⟨Submodule.Quotient.mk m, ?_⟩
        show Submodule.Quotient.mk (f.1 m) = (Submodule.Quotient.mk v : N.X ⧸ W.1)
        rw [hm, Submodule.Quotient.eq, sub_sub_cancel_left]
        exact W.1.neg_mem hv'

theorem qHom_fW_natural (f : ProfiniteCoefficientModule.Hom M N) {W W' : OpenStableSubmodule N} (h : W ≤ W') (v : (finiteQuotientModule M (pull f W)).X) :
    (qHom N h).1 ((fW f W).1 v) = (fW f W').1 ((qHom M (pull_mono f h)).1 v) := by
  induction v using Submodule.Quotient.induction_on; rfl

theorem qHom_gW_natural (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) {W W' : OpenStableSubmodule N}
    (h : W ≤ W') (v : (finiteQuotientModule N W).X) :
    (qHom P (push_mono g hg h)).1 ((gW g hg W).1 v) = (gW g hg W').1 ((qHom N h).1 v) := by
  induction v using Submodule.Quotient.induction_on; rfl
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {M N P : ProfiniteCoefficientModule A Δ}

def finiteSlopePullbackSystem (f : ProfiniteCoefficientModule.Hom M N) (j : ℕ) : ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule N) := (finiteSlopeSystem 𝔇 t u M j).comp (pull f) (pull_mono f)

def finiteSlopePushforwardSystem (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) (j : ℕ) :
    ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule N) := (finiteSlopeSystem 𝔇 t u P j).comp (push g hg) (push_mono g hg)

def homA (f : ProfiniteCoefficientModule.Hom M N) (j : ℕ) : (finiteSlopePullbackSystem 𝔇 t u f j).Hom (finiteSlopeSystem 𝔇 t u N j) where
  f W := finiteSlopeUltraproductMap 𝔇 t u (fW f W) j
  comm W W' h v := (finiteSlopeUltraproductMap_comm 𝔇 t u (fW f W) (fW f W') _ _ (qHom_fW_natural f h) j v).symm

def finiteSlopePushforwardHom (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) (j : ℕ) :
    (finiteSlopeSystem 𝔇 t u N j).Hom (finiteSlopePushforwardSystem 𝔇 t u g hg j) where
  f W := finiteSlopeUltraproductMap 𝔇 t u (gW g hg W) j
  comm W W' h v := (finiteSlopeUltraproductMap_comm 𝔇 t u (gW g hg W) (gW g hg W') _ _ (qHom_gW_natural g hg h) j v).symm

def finiteSlopeConnectingHom (hS : T.Snake) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (finiteSlopePushforwardSystem 𝔇 t u g hfg.2.2.2.2 j).Hom (finiteSlopePullbackSystem 𝔇 t u f (j + 1)) where
  f W := kuδ 𝔇 t u hS (fW f W) (gW g hfg.2.2.2.2 W) j
  comm W W' h v := finiteSlopeUltraproduct_connecting_natural 𝔇 t u hS _ _ _ _ _ _ _ (shortExact_openQuotient f g hfg W) (shortExact_openQuotient f g hfg W')
    (qHom_fW_natural f h) (qHom_gW_natural g hfg.2.2.2.2 h) j v
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

theorem ex_conj {R : Type} [CommRing R] {X Y Z X' Y' Z' : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] [AddCommGroup X'] [Module R X']
    [AddCommGroup Y'] [Module R Y'] [AddCommGroup Z'] [Module R Z']
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (f' : X' →ₗ[R] Y') (g' : Y' →ₗ[R] Z') (eX : X' ≃ₗ[R] X)
    (eY : Y ≃ₗ[R] Y') (eZ : Z ≃ₗ[R] Z') (hf : ∀ x, f' x = eY (f (eX x))) (hg : ∀ y, g' y = eZ (g (eY.symm y)))
    (h : LinearMap.range f = LinearMap.ker g) : LinearMap.range f' = LinearMap.ker g' := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, hf, hg]
  constructor
  · rintro ⟨x, rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    have : f (eX x) ∈ LinearMap.ker g := h ▸ LinearMap.mem_range_self f _
    rw [LinearMap.mem_ker.mp this, map_zero]
  · intro hy
    have : eY.symm y ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker]
      exact (LinearEquiv.map_eq_zero_iff eZ).mp hy
    rw [← h] at this
    obtain ⟨x, hx⟩ := this
    exact ⟨eX.symm x, by rw [LinearEquiv.apply_symm_apply, hx, LinearEquiv.apply_symm_apply]⟩

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

def filtrationOpen (N : ProfiniteCoefficientModule A Δ) (i : ℕ) : OpenStableSubmodule N := ⟨N.F i, ⟨i, le_rfl⟩, N.stab i⟩

theorem openStableSubmodule_exists_le_le (N : ProfiniteCoefficientModule A Δ) : ∀ a b : OpenStableSubmodule N, ∃ c, c ≤ a ∧ c ≤ b := by
  intro a b
  obtain ⟨i, hi⟩ := a.2.1
  obtain ⟨k, hk⟩ := b.2.1
  refine ⟨⟨a.1 ⊓ b.1, ⟨max i k, le_inf (le_trans (N.anti (le_max_left i k)) hi)
    (le_trans (N.anti (le_max_right i k)) hk)⟩, fun δ v hv => ⟨a.2.2 δ v hv.1, b.2.2 δ v hv.2⟩⟩,
    fun v hv => hv.1, fun v hv => hv.2⟩

theorem nonempty_openStableSubmodule (N : ProfiniteCoefficientModule A Δ) : Nonempty (OpenStableSubmodule N) := ⟨filtrationOpen N 0⟩

variable {M N P : ProfiniteCoefficientModule A Δ}

theorem pull_cof (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) :
    ∀ V : OpenStableSubmodule M, ∃ W : OpenStableSubmodule N, pull f W ≤ V := by
  intro V
  obtain ⟨i, hi⟩ := V.2.1
  obtain ⟨k, hk⟩ := hfg.2.2.2.1 i
  exact ⟨filtrationOpen N k, fun v hv => hi (hk v hv)⟩

theorem push_cof (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) :
    ∀ V : OpenStableSubmodule P, ∃ W : OpenStableSubmodule N, push g hfg.2.2.2.2 W ≤ V := by
  intro V
  obtain ⟨i, hi⟩ := V.2.1
  obtain ⟨k, hk⟩ := g.2.2 i
  refine ⟨filtrationOpen N k, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hw
  exact hi (hk v hv)
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {M N P : ProfiniteCoefficientModule A Δ}

def eM (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (finiteSlopeSystem 𝔇 t u M j).lim ≃ₗ[∀ n, 𝔇.H n] (finiteSlopePullbackSystem 𝔇 t u f j).lim :=
  LinearEquiv.ofBijective ((finiteSlopeSystem 𝔇 t u M j).restr (pull f) (pull_mono f))
    (hC _ _ _ (finiteSlopeSystem 𝔇 t u M j) (pull f) (pull_mono f) (openStableSubmodule_exists_le_le N) (pull_cof f g hfg))

def eP (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (finiteSlopeSystem 𝔇 t u P j).lim ≃ₗ[∀ n, 𝔇.H n] (finiteSlopePushforwardSystem 𝔇 t u g hfg.2.2.2.2 j).lim :=
  LinearEquiv.ofBijective ((finiteSlopeSystem 𝔇 t u P j).restr (push g hfg.2.2.2.2) (push_mono g hfg.2.2.2.2))
    (hC _ _ _ (finiteSlopeSystem 𝔇 t u P j) (push g hfg.2.2.2.2) (push_mono g hfg.2.2.2.2) (openStableSubmodule_exists_le_le N) (push_cof f g hfg))

def a1 (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (finiteSlopeSystem 𝔇 t u M j).lim →ₗ[∀ n, 𝔇.H n] (finiteSlopeSystem 𝔇 t u N j).lim :=
  (homA 𝔇 t u f j).lmap ∘ₗ (eM 𝔇 t u hC f g hfg j).toLinearMap

def b1 (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (finiteSlopeSystem 𝔇 t u N j).lim →ₗ[∀ n, 𝔇.H n] (finiteSlopeSystem 𝔇 t u P j).lim :=
  (eP 𝔇 t u hC f g hfg j).symm.toLinearMap ∘ₗ (finiteSlopePushforwardHom 𝔇 t u g hfg.2.2.2.2 j).lmap

def c1 (hS : T.Snake) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (finiteSlopeSystem 𝔇 t u P j).lim →ₗ[∀ n, 𝔇.H n] (finiteSlopeSystem 𝔇 t u M (j + 1)).lim :=
  (eM 𝔇 t u hC f g hfg (j + 1)).symm.toLinearMap ∘ₗ (finiteSlopeConnectingHom 𝔇 t u hS f g hfg j).lmap ∘ₗ
    (eP 𝔇 t u hC f g hfg j).toLinearMap

theorem lim_inj {R : Type} [CommRing R] {J : Type} [Preorder J] {X Y : ModuleInverseSystem R J} (α : X.Hom Y)
    (h : ∀ i, Function.Injective (α.f i)) : Function.Injective α.lmap := by
  intro x y hxy
  refine Subtype.ext (funext fun i => h i ?_)
  have := congrArg (fun z => z.1 i) hxy
  exact this

theorem finiteSlope_limit_exact (hS : T.Snake) (hE : T.LimEx) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P)
    (hfg : ProfiniteCoefficientModule.Ses f g) : Function.Injective (a1 𝔇 t u hC f g hfg 0) ∧ ∀ j,
      LinearMap.range (a1 𝔇 t u hC f g hfg j) = LinearMap.ker (b1 𝔇 t u hC f g hfg j) ∧
      LinearMap.range (b1 𝔇 t u hC f g hfg j) = LinearMap.ker (c1 𝔇 t u hS hC f g hfg j) ∧
      LinearMap.range (c1 𝔇 t u hS hC f g hfg j) = LinearMap.ker (a1 𝔇 t u hC f g hfg (j + 1)) := by
  have L := fun W => finiteSlopeUltraproductMap_longExact 𝔇 t u hS (fW f W) (gW g hfg.2.2.2.2 W) (shortExact_openQuotient f g hfg W)
  have F : ∀ (Q : ProfiniteCoefficientModule A Δ) (j : ℕ) (W : OpenStableSubmodule Q), Finite ((finiteSlopeSystem 𝔇 t u Q j).X W) := fun Q j W => finite_finiteSlopeUltraproduct 𝔇 t u _ j
  refine ⟨?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · exact (lim_inj _ fun W => (L W).1).comp (eM 𝔇 t u hC f g hfg 0).injective
  · refine ex_conj (homA 𝔇 t u f j).lmap (finiteSlopePushforwardHom 𝔇 t u g hfg.2.2.2.2 j).lmap (a1 𝔇 t u hC f g hfg j)
      (b1 𝔇 t u hC f g hfg j) (eM 𝔇 t u hC f g hfg j)
      (LinearEquiv.refl _ _) (eP 𝔇 t u hC f g hfg j).symm (fun x => rfl) (fun y => rfl) ?_
    exact hE _ _ (nonempty_openStableSubmodule N) (openStableSubmodule_exists_le_le N) _ _ _ _ _ (fun W => F M j _) fun W => ((L W).2 j).1
  · refine ex_conj (finiteSlopePushforwardHom 𝔇 t u g hfg.2.2.2.2 j).lmap (finiteSlopeConnectingHom 𝔇 t u hS f g hfg j).lmap (b1 𝔇 t u hC f g hfg j)
      (c1 𝔇 t u hS hC f g hfg j) (LinearEquiv.refl _ _)
      (eP 𝔇 t u hC f g hfg j).symm (eM 𝔇 t u hC f g hfg (j + 1)).symm (fun x => rfl) (fun y => by
        simp only [c1, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]) ?_
    exact hE _ _ (nonempty_openStableSubmodule N) (openStableSubmodule_exists_le_le N) _ _ _ _ _ (fun W => F N j _) fun W => ((L W).2 j).2.1
  · refine ex_conj (finiteSlopeConnectingHom 𝔇 t u hS f g hfg j).lmap (homA 𝔇 t u f (j + 1)).lmap (c1 𝔇 t u hS hC f g hfg j)
      (a1 𝔇 t u hC f g hfg (j + 1)) (eP 𝔇 t u hC f g hfg j)
      (eM 𝔇 t u hC f g hfg (j + 1)).symm (LinearEquiv.refl _ _) (fun x => rfl) (fun y => by
        simp only [a1, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]; rfl) ?_
    exact hE _ _ (nonempty_openStableSubmodule N) (openStableSubmodule_exists_le_le N) _ _ _ _ _ (fun W => F P j _) fun W => ((L W).2 j).2.2
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {R : Type} [CommRing R] (S : Submonoid R) {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

def locMap (g : X →ₗ[R] Y) : LocalizedModule S X →ₗ[Localization S] LocalizedModule S Y :=
  LinearMap.extendScalarsOfIsLocalization S (Localization S)
    (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S X) (LocalizedModule.mkLinearMap S Y) g)

theorem locMap_mk (g : X →ₗ[R] Y) (m : X) (s : S) :
    locMap S g (LocalizedModule.mk m s) = LocalizedModule.mk (g m) s := by
  simp only [locMap, LinearMap.extendScalarsOfIsLocalization_apply']
  exact IsLocalizedModule.map_LocalizedModules S g m s

theorem locMap_ex (g : X →ₗ[R] Y) (h : Y →ₗ[R] Z) (e : LinearMap.range g = LinearMap.ker h) :
    LinearMap.range (locMap S g) = LinearMap.ker (locMap S h) := by
  have ex := LocalizedModule.map_exact S g h (LinearMap.exact_iff.mpr e.symm)
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, locMap, LinearMap.extendScalarsOfIsLocalization_apply']
  exact (ex y).symm

theorem locMap_inj (g : X →ₗ[R] Y) (hg : Function.Injective g) : Function.Injective (locMap S g) := by
  have := IsLocalizedModule.map_injective S (LocalizedModule.mkLinearMap S X) (LocalizedModule.mkLinearMap S Y) g hg
  exact this
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) {M N P : ProfiniteCoefficientModule A Δ}

abbrev Sp : Submonoid (∀ n, 𝔇.H n) := Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)

theorem lim_top (Q : ProfiniteCoefficientModule A Δ) (j : ℕ) (hj : 𝔇.TopDegree + 2 ≤ j) : Subsingleton (finiteSlopeSystem 𝔇 t u Q j).lim := by
  refine ⟨fun x y => Subtype.ext (funext fun W => ?_)⟩
  haveI : Subsingleton ((finiteSlopeSystem 𝔇 t u Q j).X W) := subsingleton_finiteSlopeUltraproduct_of_topDegree 𝔇 t u (finiteQuotientModule Q W) j hj
  exact Subsingleton.elim _ _

def finiteSlopeLongExactTriple (hS : T.Snake) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) :
    CochainCone.Tri (𝔇.Tr p) where
  A j := LocalizedModule (Sp 𝔇 p) (finiteSlopeSystem 𝔇 t u M j).lim
  B j := LocalizedModule (Sp 𝔇 p) (finiteSlopeSystem 𝔇 t u N j).lim
  E j := LocalizedModule (Sp 𝔇 p) (finiteSlopeSystem 𝔇 t u P j).lim
  al j := locMap (Sp 𝔇 p) (a1 𝔇 t u hC f g hfg j)
  be j := locMap (Sp 𝔇 p) (b1 𝔇 t u hC f g hfg j)
  ga j := locMap (Sp 𝔇 p) (c1 𝔇 t u hS hC f g hfg j)

def finiteSlopeLongExactSequence (hS : T.Snake) (hE : T.LimEx) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P)
    (hfg : ProfiniteCoefficientModule.Ses f g) : LongExactSequence₂ (𝔇.Tr p) :=
  have L := finiteSlope_limit_exact 𝔇 t u hS hE hC f g hfg
  (finiteSlopeLongExactTriple 𝔇 t u p hS hC f g hfg).toLongExactSequence (𝔇.TopDegree + 2) (locMap_inj _ _ L.1)
    (fun j => locMap_ex _ _ _ (L.2 j).1) (fun j => locMap_ex _ _ _ (L.2 j).2.1)
    (fun j => locMap_ex _ _ _ (L.2 j).2.2) (fun j hj => by
      haveI := lim_top 𝔇 t u M j hj
      haveI := lim_top 𝔇 t u N j hj
      haveI := lim_top 𝔇 t u P j hj
      exact ⟨inferInstanceAs (Subsingleton (LocalizedModule _ _)),
        inferInstanceAs (Subsingleton (LocalizedModule _ _)), inferInstanceAs (Subsingleton (LocalizedModule _ _))⟩)

def xHom (x : A) (M : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule.Hom M M :=
  ⟨x • LinearMap.id, fun δ v => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.map_smul], fun i => ⟨i, fun v hv => Submodule.smul_mem _ x hv⟩⟩

theorem a1_x (hC : T.LimCof) (x : A) (g : ProfiniteCoefficientModule.Hom M P) (hfg : ProfiniteCoefficientModule.Ses (xHom x M) g) (j : ℕ)
    (w : (finiteSlopeSystem 𝔇 t u M j).lim) : a1 𝔇 t u hC (xHom x M) g hfg j w = (fun n => 𝔇.s n x) • w := by
  refine Subtype.ext (funext fun W => ?_)
  have hW : W ≤ pull (xHom x M) W := fun v hv => W.1.smul_mem x hv
  show finiteSlopeUltraproductMap 𝔇 t u (fW (xHom x M) W) j (w.1 (pull (xHom x M) W)) = (fun n => 𝔇.s n x) • w.1 W
  rw [← w.2 W _ hW]
  show finiteSlopeUltraproductMap 𝔇 t u (fW (xHom x M) W) j (finiteSlopeUltraproductMap 𝔇 t u (qHom M hW) j (w.1 W)) = _
  refine (finiteSlopeUltraproductMap_comp 𝔇 t u (qHom M hW) (fW (xHom x M) W) j (w.1 W)).symm.trans ?_
  have : (fW (xHom x M) W).comp (qHom M hW) = FiniteCoefficientModule.smulHom₂ (finiteQuotientModule M W) x := Subtype.ext (LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; rfl)
  rw [this]
  exact finiteSlopeUltraproductMap_smul 𝔇 t u (finiteQuotientModule M W) x j (w.1 W)

theorem triK_xHom_al_eq_smul (hS : T.Snake) (hC : T.LimCof) (x : A) (g : ProfiniteCoefficientModule.Hom M P) (hfg : ProfiniteCoefficientModule.Ses (xHom x M) g) (j : ℕ)
    (z : LocalizedModule (Sp 𝔇 p) (finiteSlopeSystem 𝔇 t u M j).lim) :
    (finiteSlopeLongExactTriple 𝔇 t u p hS hC (xHom x M) g hfg).al j z = 𝔇.alg p x • z := by
  induction z using LocalizedModule.induction_on with
  | h w s =>
    show locMap _ _ _ = _
    rw [locMap_mk, a1_x]
    show _ = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) • _
    rw [algebraMap_smul, LocalizedModule.smul'_mk]

theorem coker_kill (x : A) (g : ProfiniteCoefficientModule.Hom M P) (hfg : ProfiniteCoefficientModule.Ses (xHom x M) g) (j : ℕ)
    (z : LocalizedModule (Sp 𝔇 p) (FiniteSlopeCohomologyLimit 𝔇 t u P j)) : 𝔇.alg p x • z = 0 := by
  have hx : ∀ w : P.X, x • w = 0 := fun w => by
    obtain ⟨v, rfl⟩ := hfg.2.1 w
    have : (xHom x M).1 v ∈ LinearMap.ker g.1 := hfg.2.2.1 ▸ LinearMap.mem_range_self _ v
    rw [← LinearMap.map_smul]
    exact this
  have hk : ∀ (W : OpenStableSubmodule P) (y : 𝔇.FiniteSlopeUltraproduct t u (finiteQuotientModule P W) j), (fun n => 𝔇.s n x) • y = 0 := fun W y => by
    rw [← finiteSlopeUltraproductMap_smul]
    have : FiniteCoefficientModule.smulHom₂ (finiteQuotientModule P W) x = FiniteCoefficientModule.smulHom₂ (finiteQuotientModule P W) 0 := Subtype.ext (LinearMap.ext fun v => by
      induction v using Submodule.Quotient.induction_on with
      | H v =>
        show Submodule.Quotient.mk (x • v) = Submodule.Quotient.mk ((0 : A) • v)
        rw [hx, zero_smul])
    rw [this, finiteSlopeUltraproductMap_smul]
    show (fun n => 𝔇.s n 0) • y = 0
    simp only [map_zero]
    exact zero_smul _ y
  induction z using LocalizedModule.induction_on with
  | h w s =>
    show algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) • _ = _
    rw [algebraMap_smul, LocalizedModule.smul'_mk]
    have : (fun n => 𝔇.s n x) • w = 0 := Subtype.ext (funext fun W => hk W (w.1 W))
    rw [this, LocalizedModule.zero_mk]
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem subsingleton_finiteSlopeUltraproduct (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (a : FiniteCoefficientModule A Δ) [Subsingleton a.X] (j : ℕ) :
    Subsingleton (𝔇.FiniteSlopeUltraproduct t u a j) := by
  refine ⟨fun z z' => ?_⟩
  have h0 : ∀ z : 𝔇.FiniteSlopeUltraproduct t u a j, z = 0 := by
    intro z
    have e1 := Pk.finiteSlopeUltraproductMap_id 𝔇 t u (FiniteCoefficientModule.smulHom₂ a 0) (fun v => Subsingleton.elim _ _) j z
    rw [Pk.finiteSlopeUltraproductMap_smul] at e1
    rw [← e1]
    have : (fun n => 𝔇.s n 0) = (0 : ∀ n, 𝔇.H n) := funext fun n => map_zero _
    rw [this, zero_smul]
  rw [h0 z, h0 z']

theorem kl_sub (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (N : ProfiniteCoefficientModule A Δ) (hN : ∀ i, N.F i = ⊤) (j : ℕ) :
    Subsingleton (Pk.finiteSlopeSystem 𝔇 t u N j).lim := by
  refine ⟨fun x y => Subtype.ext (funext fun W => ?_)⟩
  obtain ⟨i, hi⟩ := W.2.1
  have hW : W.1 = ⊤ := eq_top_iff.mpr (by rw [← hN i]; exact hi)
  haveI : Subsingleton (Pk.finiteQuotientModule N W).X := by
    show Subsingleton (N.X ⧸ W.1)
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    exact (Submodule.Quotient.eq _).mpr (by rw [hW]; exact Submodule.mem_top)
  haveI : Subsingleton ((Pk.finiteSlopeSystem 𝔇 t u N j).X W) := subsingleton_finiteSlopeUltraproduct 𝔇 t u (Pk.finiteQuotientModule N W) j
  exact Subsingleton.elim _ _

def filtrationInfModule (Q : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ where
  X := ↥(⨅ i, Q.F i)
  act := subAct Q.act _ (fun δ v hv => (Submodule.mem_iInf _).mpr fun i =>
    Q.stab i δ v ((Submodule.mem_iInf _).mp hv i))
  F _ := ⊤
  anti _ _ _ := le_rfl
  stab _ _ _ _ := Submodule.mem_top
  fin _ := by
    haveI : Subsingleton (↥(⨅ i, Q.F i) ⧸ (⊤ : Submodule A ↥(⨅ i, Q.F i))) := by
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on
      induction b using Submodule.Quotient.induction_on
      exact (Submodule.Quotient.eq _).mpr Submodule.mem_top
    exact Finite.of_subsingleton

def gIncl (Q : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule.Hom (filtrationInfModule Q) Q :=
  ⟨Submodule.subtype _, fun δ v => rfl, fun i => ⟨0, fun v _ => (Submodule.mem_iInf _).mp v.2 i⟩⟩

theorem adic_le [IsLocalRing A] (Q : ProfiniteCoefficientModule A Δ) :
    ∀ i, ∃ e, (maximalIdeal A ^ e • ⊤ : Submodule A Q.X) ≤ Q.F i := by
  intro i
  haveI := Q.fin i
  obtain ⟨N, hN⟩ := kill_pow (A := A) (T := Q.X ⧸ Q.F i)
  refine ⟨N, Submodule.smul_le.mpr fun a ha v _ => ?_⟩
  have := hN a ha (Submodule.Quotient.mk v)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

variable [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)] [IsAdicComplete (maximalIdeal A) A]

def gProj (Q : ProfiniteCoefficientModule A Δ) [Module.Finite A Q.X] :
    ProfiniteCoefficientModule.Hom Q (adicProfiniteModule₂ (Q.X ⧸ ⨅ i, Q.F i) (quoAct Q.act _ (fun δ v hv => (Submodule.mem_iInf _).mpr fun i =>
      Q.stab i δ v ((Submodule.mem_iInf _).mp hv i)))) :=
  ⟨Submodule.mkQ _, fun δ v => rfl, fun i => by
    obtain ⟨k, hk⟩ := chevalley_filtration_lemma Q.F Q.anti (adic_le Q) i
    refine ⟨k, fun v hv => ?_⟩
    obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.mp (hk hv)
    have h0 : Submodule.mkQ (⨅ i, Q.F i) g = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hg
    have : Submodule.mkQ (⨅ i, Q.F i) (a + g) = Submodule.mkQ (⨅ i, Q.F i) a := by
      rw [map_add, h0, add_zero]
    show Submodule.mkQ (⨅ i, Q.F i) (a + g) ∈ (maximalIdeal A ^ i • ⊤ : Submodule A (Q.X ⧸ ⨅ i, Q.F i))
    rw [this]
    exact map_mem_smul _ _ ha⟩

theorem shortExact_filtrationInf (Q : ProfiniteCoefficientModule A Δ) [Module.Finite A Q.X] : ProfiniteCoefficientModule.Ses (gIncl Q) (gProj Q) := by
  refine ⟨Subtype.val_injective, Submodule.mkQ_surjective _, ?_, fun i => ⟨0, fun _ _ => trivial⟩,
    fun i => ?_⟩
  · show LinearMap.range (Submodule.subtype _) = LinearMap.ker (Submodule.mkQ _)
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · obtain ⟨e, he⟩ := adic_le Q i
    refine ⟨e, fun w hw => ?_⟩
    have hw' : w ∈ (maximalIdeal A ^ e • ⊤ : Submodule A (Q.X ⧸ ⨅ i, Q.F i)) := hw
    have h1 : (maximalIdeal A ^ e • ⊤ : Submodule A (Q.X ⧸ ⨅ i, Q.F i)) =
        Submodule.map (Submodule.mkQ (⨅ i, Q.F i)) (maximalIdeal A ^ e • ⊤) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [h1] at hw'
    obtain ⟨v, hv, rfl⟩ := hw'
    exact ⟨v, he hv, rfl⟩


theorem kl_bij (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof)
    (Q : ProfiniteCoefficientModule A Δ) [Module.Finite A Q.X] (j : ℕ) :
    Function.Bijective (Pk.b1 𝔇 t u hC (gIncl Q) (gProj Q) (shortExact_filtrationInf Q) j) := by
  have L := Pk.finiteSlope_limit_exact 𝔇 t u hS hE hC (gIncl Q) (gProj Q) (shortExact_filtrationInf Q)
  have hsub : ∀ j, Subsingleton (Pk.finiteSlopeSystem 𝔇 t u (filtrationInfModule Q) j).lim := kl_sub 𝔇 t u (filtrationInfModule Q) (fun i => rfl)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← (L.2 j).1, eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact Submodule.zero_mem _
  · haveI := hsub (j + 1)
    refine LinearMap.range_eq_top.mp ((L.2 j).2.1.trans ?_)
    exact eq_top_iff.mpr fun y _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]
variable {M : Type} [AddCommGroup M] [Module A M] (act : Δ →* Module.End A M) (x : A)

def xRng : Submodule A M := LinearMap.range (x • LinearMap.id : M →ₗ[A] M)

theorem smulRange_stable : ∀ δ, ∀ v ∈ xRng (M := M) x, act δ v ∈ xRng x := by
  rintro δ _ ⟨v, rfl⟩
  exact ⟨act δ v, by simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul]⟩

def qAct : Δ →* Module.End A (M ⧸ xRng (M := M) x) := quoAct act (xRng x) (smulRange_stable act x)

theorem smulRange_mkQ_equivariant : ∀ δ v, (xRng (M := M) x).mkQ (act δ v) = qAct act x δ ((xRng x).mkQ v) := fun _ _ => rfl

abbrev kAct : Δ →* Module.End A (LinearMap.ker (xRng (M := M) x).mkQ) :=
  subAct act _ (ker_stab act (qAct act x) _ (smulRange_mkQ_equivariant act x))

def smulOntoRange : M →ₗ[A] LinearMap.ker (xRng (M := M) x).mkQ :=
  LinearMap.codRestrict _ (x • LinearMap.id) (fun v => by
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨v, rfl⟩)

theorem hPhi1 : ∀ δ v, smulOntoRange x (act δ v) = kAct act x δ (smulOntoRange x v) := by
  intro δ v
  apply Subtype.ext
  show x • act δ v = act δ (x • v)
  rw [LinearMap.map_smul]

theorem smulOntoRange_surjective : Function.Surjective (smulOntoRange (M := M) x) := by
  intro w
  have hw := w.2
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
  obtain ⟨v, hv⟩ := hw
  exact ⟨v, Subtype.ext hv⟩

end

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]
  {Δ : Type} [Monoid Δ] {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
  (act : Δ →* Module.End A M) (x : A)

def phi1Hom : ProfiniteCoefficientModule.Hom (adicProfiniteModule₂ M act) (kernelProfiniteModule act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x)) :=
  mHom act (kAct act x) (smulOntoRange x) (hPhi1 act x)

theorem shortExact_ker_phi : ProfiniteCoefficientModule.Ses (kernelInclusionHom act (kAct act x) (smulOntoRange x) (hPhi1 act x)) (phi1Hom act x) :=
  shortExact_kernel_of_surjective act (kAct act x) (smulOntoRange x) (hPhi1 act x) (smulOntoRange_surjective x)

theorem shortExact_ker_mkQ : ProfiniteCoefficientModule.Ses (kernelInclusionHom act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x))
    (mHom act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x)) :=
  shortExact_kernel_of_surjective act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x) (Submodule.mkQ_surjective _)

theorem nat_x {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)
    (hC : Pk.T.LimCof) (j : ℕ) (k : (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim) :
    Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_phi act x) j k) = (Pi.ringHom fun n => 𝔇.s n) x • k := by
  have hzW : ∀ W, (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_phi act x) j k).1 (Pk.push _ (shortExact_ker_phi act x).2.2.2.2 W) =
      Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.gW _ (shortExact_ker_phi act x).2.2.2.2 W) j (k.1 W) := by
    intro W
    have e := LinearEquiv.apply_symm_apply (Pk.eP 𝔇 t u hC _ _ (shortExact_ker_phi act x) j)
      ((Pk.finiteSlopePushforwardHom 𝔇 t u _ (shortExact_ker_phi act x).2.2.2.2 j).lmap k)
    exact congrArg (fun y => y.1 W) e
  refine Subtype.ext (funext fun W => ?_)
  have hle : Pk.push _ (shortExact_ker_phi act x).2.2.2.2 W ≤ Pk.pull (kernelInclusionHom act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x)) W := by
    rintro _ ⟨v, hv, rfl⟩
    exact W.1.smul_mem x hv
  show Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.fW _ W) j ((Pk.b1 𝔇 t u hC _ _ (shortExact_ker_phi act x) j k).1 (Pk.pull _ W)) =
    (fun n => 𝔇.s n x) • k.1 W
  have e1 := (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_phi act x) j k).2 _ _ hle
  refine (congrArg (Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.fW _ W) j) e1.symm).trans ?_
  refine (congrArg (fun y => Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.fW _ W) j (Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom _ hle) j y)) (hzW W)).trans ?_
  refine (congrArg (Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.fW _ W) j) (Pk.finiteSlopeUltraproductMap_comp 𝔇 t u _ _ j (k.1 W)).symm).trans ?_
  refine (Pk.finiteSlopeUltraproductMap_comp 𝔇 t u _ _ j (k.1 W)).symm.trans ?_
  have hc : ((Pk.fW _ W).comp ((Pk.qHom _ hle).comp (Pk.gW _ (shortExact_ker_phi act x).2.2.2.2 W))) =
      FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule (adicProfiniteModule₂ M act) W) x :=
    Subtype.ext (LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; rfl)
  refine (congrArg (fun e => Pk.finiteSlopeUltraproductMap 𝔇 t u e j (k.1 W)) hc).trans ?_
  exact Pk.finiteSlopeUltraproductMap_smul 𝔇 t u _ x j (k.1 W)

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] {R : Type} [CommRing R] (ρ : A →+* R)

def FinGenA (K : Type) [AddCommGroup K] [Module R K] : Prop :=
  ∃ s : Finset K, ∀ y : K, ∃ c : K → A, y = ∑ z ∈ s, ρ (c z) • z

variable {K : Type} [AddCommGroup K] [Module R K]

theorem fg_finite [Finite K] : FinGenA ρ K := by
  classical
  haveI := Fintype.ofFinite K
  refine ⟨Finset.univ, fun y => ⟨fun z => if z = y then 1 else 0, ?_⟩⟩
  simp only [apply_ite, map_one, map_zero, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ y (fun z => z)]
  simp

theorem fg_equiv {K' : Type} [AddCommGroup K'] [Module R K'] (e : K ≃ₗ[R] K') (h : FinGenA ρ K) : FinGenA ρ K' := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image e, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hs (e.symm y)
  refine ⟨fun z => c (e.symm z), ?_⟩
  rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
  have : y = e (e.symm y) := (e.apply_symm_apply y).symm
  rw [this, hc, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul]
  simp only [e.symm_apply_apply]

theorem fg_sub [IsNoetherianRing A] (h : FinGenA ρ K) (P : Submodule R K) :
    ∃ T : Finset K, (∀ z ∈ T, z ∈ P) ∧ ∀ y ∈ P, ∃ c : K → A, y = ∑ z ∈ T, ρ (c z) • z := by
  classical
  letI : Module A K := Module.compHom K ρ
  obtain ⟨s, hs⟩ := h
  haveI : Module.Finite A K := ⟨⟨s, eq_top_iff.mpr fun y _ => by
    obtain ⟨c, hc⟩ := hs y
    rw [hc]
    exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ (c z) (Submodule.subset_span hz)⟩⟩
  let P' : Submodule A K :=
    { carrier := P
      add_mem' := fun ha hb => P.add_mem ha hb
      zero_mem' := P.zero_mem
      smul_mem' := fun a y hy => P.smul_mem (ρ a) hy }
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian P'
  refine ⟨T, fun z hz => ?_, fun y hy => ?_⟩
  · have : z ∈ P' := hT ▸ Submodule.subset_span hz
    exact this
  · have : y ∈ Submodule.span A (T : Set K) := by rw [hT]; exact hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp this
    exact ⟨f, hf.symm⟩

theorem nakayama_exists_eq_sum_smul [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {L : Type} [AddCommGroup L] [Module R L]
    {ι : Type} (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] (ev : ∀ i, L →ₗ[R] X i)
    (hinj : ∀ y, (∀ i, ev i y = 0) → y = 0)
    (hkill : ∀ i, ∃ N, ∀ a ∈ maximalIdeal A ^ N, ∀ v : X i, ρ a • v = 0) (x : A) (hx : x ∈ maximalIdeal A)
    (S : Finset L) (h : ∀ y : L, ∃ c : L → A, ∃ y' : L, y = ∑ z ∈ S, ρ (c z) • z + ρ x • y') :
    ∀ y, ∃ c : L → A, y = ∑ z ∈ S, ρ (c z) • z := by
  choose C Y hCY using h
  intro y
  let ys : ℕ → L := fun k => Nat.rec (motive := fun _ => L) y (fun _ w => Y w) k
  let P : ℕ → L → A := fun k z => ∑ i ∈ Finset.range k, x ^ i * C (ys i) z
  have hrep : ∀ k, y = ∑ z ∈ S, ρ (P k z) • z + ρ (x ^ k) • ys k := by
    intro k
    induction k with
    | zero => simp [P, ys]
    | succ k ih =>
      have hP : ∀ z, P (k + 1) z = P k z + x ^ k * C (ys k) z := fun z => Finset.sum_range_succ _ _
      have hys : ys (k + 1) = Y (ys k) := rfl
      calc y = ∑ z ∈ S, ρ (P k z) • z + ρ (x ^ k) • ys k := ih
        _ = ∑ z ∈ S, ρ (P k z) • z + ρ (x ^ k) • (∑ z ∈ S, ρ (C (ys k) z) • z + ρ x • Y (ys k)) := by
          rw [← hCY (ys k)]
        _ = ∑ z ∈ S, ρ (P (k + 1) z) • z + ρ (x ^ (k + 1)) • ys (k + 1) := by
          simp only [hP, hys, map_add, map_mul, add_smul, mul_smul, smul_add, Finset.sum_add_distrib,
            Finset.smul_sum, pow_succ]
          abel
  have hPc : ∀ z m n, m ≤ n → P n z - P m z ∈ maximalIdeal A ^ m := by
    intro z m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : P (n + 1) z - P m z = (P n z - P m z) + x ^ n * C (ys n) z := by
        simp only [P, Finset.sum_range_succ]; ring
      rw [this]
      exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n)))
  have hc : ∀ z, ∃ c : A, ∀ n, P n z - c ∈ maximalIdeal A ^ n := by
    intro z
    obtain ⟨c, hc⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal A) (M := A))
      (f := fun n => P n z) (fun {m n} hmn => by
        rw [SModEq.sub_mem, mem_pow_ideal]
        rw [← neg_sub]; exact neg_mem (hPc z m n hmn))
    exact ⟨c, fun n => by have := hc n; rw [SModEq.sub_mem, mem_pow_ideal] at this; exact this⟩
  choose c hc using hc
  refine ⟨c, sub_eq_zero.mp (hinj _ fun i => ?_)⟩
  obtain ⟨N, hN⟩ := hkill i
  have e2 : y - ∑ z ∈ S, ρ (c z) • z = ∑ z ∈ S, ρ (P N z - c z) • z + ρ (x ^ N) • ys N := by
    simp only [map_sub, sub_smul, Finset.sum_sub_distrib]
    rw [sub_add_eq_add_sub, ← hrep N]
  rw [e2, map_add, map_sum, LinearMap.map_smul, hN _ (Ideal.pow_mem_pow hx N), add_zero]
  exact Finset.sum_eq_zero fun z _ => by rw [LinearMap.map_smul, hN _ (hc z N)]

theorem ex_lift {K1 K2 K3 : Type} [AddCommGroup K1] [Module R K1] [AddCommGroup K2] [Module R K2]
    [AddCommGroup K3] [Module R K3] (a : K1 →ₗ[R] K2) (b : K2 →ₗ[R] K3)
    (hab : LinearMap.range a = LinearMap.ker b) (y s : K2) (h : b s = b y) : ∃ w, a w = y - s :=
  (SetLike.ext_iff.mp hab _).mpr (by rw [LinearMap.mem_ker, map_sub, h, sub_self])

theorem sum_map {ι K1 K2 : Type} [AddCommGroup K1] [Module R K1] [AddCommGroup K2] [Module R K2]
    (b : K1 →ₗ[R] K2) (T : Finset ι) (c : ι → R) (l : ι → K1) (g : ι → K2) (hl : ∀ i ∈ T, b (l i) = g i) :
    b (∑ i ∈ T, c i • l i) = ∑ i ∈ T, c i • g i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [LinearMap.map_smul, hl i hi]

theorem combine {ι K1 K2 : Type} [AddCommGroup K1] [Module R K1] [AddCommGroup K2] [Module R K2]
    (a : K1 →ₗ[R] K2) (y s1 v : K2) (w bv : K1) (T : Finset ι) (β : ι → R) (l : ι → K1) (c : R)
    (hw : a w = y - s1) (hv : bv = w - ∑ i ∈ T, β i • l i) (h1 : a bv = c • v) :
    y - c • v = s1 + ∑ i ∈ T, β i • a (l i) := by
  have e1 : w = ∑ i ∈ T, β i • l i + bv := by rw [hv]; abel
  have e2 : a w = ∑ i ∈ T, β i • a (l i) + c • v := by
    rw [e1, map_add, h1, sum_map a T β l (fun i => a (l i)) (fun i _ => rfl)]
  have e3 : y = s1 + a w := by rw [hw]; abel
  rw [e3, e2]; abel

theorem fg_range [IsNoetherianRing A] {K' : Type} [AddCommGroup K'] [Module R K'] (f : K' →ₗ[R] K)
    (h : FinGenA ρ K) : ∃ T : Finset K', ∀ y : K', ∃ c : K' → A, f y = ∑ z ∈ T, ρ (c z) • f z := by
  classical
  obtain ⟨T0, hT0P, hT0⟩ := fg_sub ρ h (LinearMap.range f)
  choose! g hg using hT0P
  refine ⟨T0.image g, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hT0 (f y) ⟨y, rfl⟩
  refine ⟨fun w => ∑ z ∈ T0.filter (fun z => g z = w), c z, ?_⟩
  rw [hc]
  symm
  calc ∑ w ∈ T0.image g, ρ (∑ z ∈ T0.filter (fun z => g z = w), c z) • f w
      = ∑ w ∈ T0.image g, ∑ z ∈ T0.filter (fun z => g z = w), ρ (c z) • z := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [Finset.mem_filter] at hz
        rw [← hz.2, hg z hz.1]
    _ = ∑ z ∈ T0, ρ (c z) • z :=
        Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem g hz) _

theorem span_repr {ι : Type} (S T : Finset K) (T' : Finset ι) (g : ι → K) (α : K → A) (β : ι → A)
    (hT : ∀ z ∈ T, z ∈ S) (hT' : ∀ z ∈ T', g z ∈ S) :
    ∃ f : K → A, ∑ z ∈ S, ρ (f z) • z = ∑ z ∈ T, ρ (α z) • z + ∑ z ∈ T', ρ (β z) • g z := by
  letI : Module A K := Module.compHom K ρ
  have hmem : ∑ z ∈ T, ρ (α z) • z + ∑ z ∈ T', ρ (β z) • g z ∈ Submodule.span A (S : Set K) := by
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun z hz => ?_) (Submodule.sum_mem _ fun z hz => ?_)
    · exact Submodule.smul_mem _ (α z) (Submodule.subset_span (hT z hz))
    · exact Submodule.smul_mem _ (β z) (Submodule.subset_span (hT' z hz))
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hmem
  exact ⟨f, hf⟩

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U)

abbrev PlainCohomologyUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : Type := UPr U 𝔇.H (fun n => (𝔇.D n a).H j)

theorem hmap_map_comp_of_killedAtLevel (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (ha : killedAtLevel 𝔇 a n)
    (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (j : ℕ) (x : (𝔇.D n a).H j) :
    (𝔇.map n (g.comp f)).hmap j x = (𝔇.map n g).hmap j ((𝔇.map n f).hmap j x) :=
  hmap_eq_comp_of_f_eq _ _ _ j (fun v => 𝔇.map_comp n f g j v ha hb hc) x

theorem hmap_map_smulHom_of_killedAtLevel (n : ℕ) (a : FiniteCoefficientModule A Δ) (y : A) (ha : killedAtLevel 𝔇 a n) (j : ℕ) (x : (𝔇.D n a).H j) :
    (𝔇.map n (FiniteCoefficientModule.smulHom₂ a y)).hmap j x = 𝔇.s n y • x := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  rw [CochainCone.hmap_cocycleClass]
  have : 𝔇.s n y • CochainCone.cocycleClass _ j v hv = CochainCone.cocycleClass _ j (𝔇.s n y • v) (by rw [map_smul, hv, smul_zero]) := rfl
  rw [this]
  exact cohomologyClass_congr₃ j _ _ (𝔇.map_smul n a y j v ha)

theorem hmap_map_id_of_killedAtLevel (n : ℕ) {a : FiniteCoefficientModule A Δ} (e : FiniteCoefficientModule.Hom a a) (he : ∀ v, e.1 v = v) (ha : killedAtLevel 𝔇 a n) (j : ℕ)
    (x : (𝔇.D n a).H j) : (𝔇.map n e).hmap j x = x := by
  have h1 : e = FiniteCoefficientModule.smulHom₂ a 1 := Subtype.ext (LinearMap.ext fun v => by
    rw [he]; simp [FiniteCoefficientModule.smulHom₂])
  rw [h1, hmap_map_smulHom_of_killedAtLevel 𝔇 n a 1 ha j x, map_one, one_smul]

theorem plainUltraproductMap_comp {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) (x : PlainCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 (g.comp f) j x = plainUltraproductMap 𝔇 g j (plainUltraproductMap 𝔇 f j x) := by
  unfold plainUltraproductMap
  rw [upMap_comp]
  refine upMap_congr _ _ ?_ x
  filter_upwards [eventually_kil 𝔇 a, eventually_kil 𝔇 b, eventually_kil 𝔇 c] with n ha hb hc
  exact fun v => hmap_map_comp_of_killedAtLevel 𝔇 n f g ha hb hc j v

theorem plainUltraproductMap_id {a : FiniteCoefficientModule A Δ} (e : FiniteCoefficientModule.Hom a a) (he : ∀ v, e.1 v = v) (j : ℕ) (x : PlainCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 e j x = x := by
  refine upMap_id _ ?_ x
  filter_upwards [eventually_kil 𝔇 a] with n ha
  exact fun v => hmap_map_id_of_killedAtLevel 𝔇 n e he ha j v

theorem plainUltraproductMap_smul (a : FiniteCoefficientModule A Δ) (y : A) (j : ℕ) (x : PlainCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 (FiniteCoefficientModule.smulHom₂ a y) j x = (fun n => 𝔇.s n y) • x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    unfold plainUltraproductMap
    rw [upMap_mk, ← Submodule.Quotient.mk_smul, up_mk_eq]
    filter_upwards [eventually_kil 𝔇 a] with n ha
    exact hmap_map_smulHom_of_killedAtLevel 𝔇 n a y ha j (x n)

theorem plainUltraproductMap_comm {a b a' b' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b') (h₁ : FiniteCoefficientModule.Hom a a')
    (h₂ : FiniteCoefficientModule.Hom b b') (H : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (j : ℕ) (v : PlainCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 h₂ j (plainUltraproductMap 𝔇 f j v) = plainUltraproductMap 𝔇 f' j (plainUltraproductMap 𝔇 h₁ j v) := by
  rw [← plainUltraproductMap_comp, ← plainUltraproductMap_comp]
  have HH : h₂.comp f = f'.comp h₁ := Subtype.ext (LinearMap.ext H)
  rw [HH]

def plainCohomologySystem (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule M) where
  X W := PlainCohomologyUltraproduct 𝔇 (finiteQuotientModule M W) j
  m W W' h := plainUltraproductMap 𝔇 (qHom M h) j
  m_id W v := plainUltraproductMap_id 𝔇 _ (fun v => by
    induction v using Submodule.Quotient.induction_on; rfl) j v
  m_comp W W' W'' h1 h2 v := by
    have : (qHom M h2).comp (qHom M h1) = qHom M (h1.trans h2) := Subtype.ext (LinearMap.ext fun v => by
      induction v using Submodule.Quotient.induction_on; rfl)
    rw [← plainUltraproductMap_comp, this]

theorem plainCohomologySystem_lim (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : (plainCohomologySystem 𝔇 M j).lim = klSub0 𝔇 M j := rfl

theorem finite_plainCohomologyUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : Finite (PlainCohomologyUltraproduct 𝔇 a j) := by
  obtain ⟨c, hc⟩ := 𝔇.bnd a
  exact up_fin (c j) (by filter_upwards [hc] with n hn; exact hn j)

theorem subsingleton_plainCohomologyUltraproduct_of_topDegree (a : FiniteCoefficientModule A Δ) (j : ℕ) (hj : 𝔇.TopDegree + 1 ≤ j) : Subsingleton (PlainCohomologyUltraproduct 𝔇 a j) := by
  apply up_sub
  filter_upwards [eventually_kil 𝔇 a] with n ha
  exact 𝔇.top n a j ha (by omega)

theorem subsingleton_plainCohomologySystem_lim (Q : ProfiniteCoefficientModule A Δ) (j : ℕ) (hj : 𝔇.TopDegree + 1 ≤ j) : Subsingleton (plainCohomologySystem 𝔇 Q j).lim := by
  refine ⟨fun x y => Subtype.ext (funext fun W => ?_)⟩
  haveI : Subsingleton ((plainCohomologySystem 𝔇 Q j).X W) := subsingleton_plainCohomologyUltraproduct_of_topDegree 𝔇 (finiteQuotientModule Q W) j hj
  exact Subsingleton.elim _ _
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U)

theorem map_sq (n : ℕ) {a b a' b' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b')
    (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (H : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v))
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (ha' : killedAtLevel 𝔇 a' n) (hb' : killedAtLevel 𝔇 b' n) :
    ∀ j v, (𝔇.map n h₂).f j ((𝔇.map n f).f j v) = (𝔇.map n f').f j ((𝔇.map n h₁).f j v) := by
  have HH : h₂.comp f = f'.comp h₁ := Subtype.ext (LinearMap.ext H)
  intro j x
  rw [← 𝔇.map_comp n f h₂ j x ha hb hb', HH, 𝔇.map_comp n h₁ f' j x ha ha' hb']

def kδ0 (hS : T.Snake) (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) :
    (𝔇.D n c).H j →ₗ[𝔇.H n] (𝔇.D n a).H (j + 1) :=
  (Classical.choose (hS (𝔇.H n))) (𝔇.map n f) (𝔇.map n g) j

theorem map_hmap_longExact (hS : T.Snake) (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) :
    Function.Injective ((𝔇.map n f).hmap 0) ∧ ∀ j,
      LinearMap.range ((𝔇.map n f).hmap j) = LinearMap.ker ((𝔇.map n g).hmap j) ∧
      LinearMap.range ((𝔇.map n g).hmap j) = LinearMap.ker (kδ0 𝔇 hS n f g j) ∧
      LinearMap.range (kδ0 𝔇 hS n f g j) = LinearMap.ker ((𝔇.map n f).hmap (j + 1)) :=
  (Classical.choose_spec (hS (𝔇.H n))).1 _ _ _ (𝔇.map n f) (𝔇.map n g) (𝔇.exact n f g ha hb hc hfg)

theorem plain_level_connecting_naturality (hS : T.Snake) (n : ℕ) {a b c a' b' c' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (f' : FiniteCoefficientModule.Hom a' b') (g' : FiniteCoefficientModule.Hom b' c') (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (h₃ : FiniteCoefficientModule.Hom c c')
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (hc : killedAtLevel 𝔇 c n) (ha' : killedAtLevel 𝔇 a' n) (hb' : killedAtLevel 𝔇 b' n)
    (hc' : killedAtLevel 𝔇 c' n) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) (hfg' : FiniteCoefficientModule.IsShortExact₂ f' g')
    (H₁ : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (H₂ : ∀ v, h₃.1 (g.1 v) = g'.1 (h₂.1 v)) (j : ℕ)
    (v : (𝔇.D n c).H j) :
    kδ0 𝔇 hS n f' g' j ((𝔇.map n h₃).hmap j v) = (𝔇.map n h₁).hmap (j + 1) (kδ0 𝔇 hS n f g j v) :=
  (Classical.choose_spec (hS (𝔇.H n))).2 _ _ _ _ _ _ (𝔇.map n f) (𝔇.map n g) (𝔇.map n f')
    (𝔇.map n g') (𝔇.map n h₁) (𝔇.map n h₂) (𝔇.map n h₃)
    (𝔇.exact n f g ha hb hc hfg) (𝔇.exact n f' g' ha' hb' hc' hfg')
    (map_sq 𝔇 n f f' h₁ h₂ H₁ ha hb ha' hb') (map_sq 𝔇 n g g' h₂ h₃ H₂ hb hc hb' hc') j v

def plainUltraproductConnecting (hS : T.Snake) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) :
    PlainCohomologyUltraproduct 𝔇 c j →ₗ[∀ n, 𝔇.H n] PlainCohomologyUltraproduct 𝔇 a (j + 1) :=
  upMap U fun n => kδ0 𝔇 hS n f g j

theorem plainUltraproductMap_long_exact (hS : T.Snake) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) :
    Function.Injective (plainUltraproductMap 𝔇 f 0) ∧ ∀ j,
      LinearMap.range (plainUltraproductMap 𝔇 f j) = LinearMap.ker (plainUltraproductMap 𝔇 g j) ∧
      LinearMap.range (plainUltraproductMap 𝔇 g j) = LinearMap.ker (plainUltraproductConnecting 𝔇 hS f g j) ∧
      LinearMap.range (plainUltraproductConnecting 𝔇 hS f g j) = LinearMap.ker (plainUltraproductMap 𝔇 f (j + 1)) := by
  have E : ∀ᶠ n in (U : Filter ℕ), _ := (eventually_kil 𝔇 a).and ((eventually_kil 𝔇 b).and (eventually_kil 𝔇 c))
  have L : ∀ᶠ n in (U : Filter ℕ), _ := E.mono fun n h => map_hmap_longExact 𝔇 hS n f g h.1 h.2.1 h.2.2 hfg
  refine ⟨up_inj _ (L.mono fun n h => h.1), fun j => ⟨?_, ?_, ?_⟩⟩
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).1)
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).2.1)
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).2.2)

theorem plainUltraproductMap_connecting_naturality (hS : T.Snake) {a b c a' b' c' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (f' : FiniteCoefficientModule.Hom a' b') (g' : FiniteCoefficientModule.Hom b' c') (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (h₃ : FiniteCoefficientModule.Hom c c')
    (hfg : FiniteCoefficientModule.IsShortExact₂ f g) (hfg' : FiniteCoefficientModule.IsShortExact₂ f' g')
    (H₁ : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (H₂ : ∀ v, h₃.1 (g.1 v) = g'.1 (h₂.1 v)) (j : ℕ)
    (v : PlainCohomologyUltraproduct 𝔇 c j) :
    plainUltraproductConnecting 𝔇 hS f' g' j (plainUltraproductMap 𝔇 h₃ j v) = plainUltraproductMap 𝔇 h₁ (j + 1) (plainUltraproductConnecting 𝔇 hS f g j v) := by
  unfold plainUltraproductConnecting plainUltraproductMap
  rw [upMap_comp, upMap_comp]
  refine upMap_congr _ _ ?_ v
  filter_upwards [eventually_kil 𝔇 a, eventually_kil 𝔇 b, eventually_kil 𝔇 c, eventually_kil 𝔇 a', eventually_kil 𝔇 b', eventually_kil 𝔇 c']
    with n ha hb hc ha' hb' hc'
  exact fun w => plain_level_connecting_naturality 𝔇 hS n f g f' g' h₁ h₂ h₃ ha hb hc ha' hb' hc' hfg hfg' H₁ H₂ j w

variable {M N P : ProfiniteCoefficientModule A Δ}

def plainPullbackSystem (f : ProfiniteCoefficientModule.Hom M N) (j : ℕ) : ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule N) := (plainCohomologySystem 𝔇 M j).comp (pull f) (pull_mono f)

def plainPushforwardSystem (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) (j : ℕ) :
    ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule N) := (plainCohomologySystem 𝔇 P j).comp (push g hg) (push_mono g hg)

def plainPullbackHom (f : ProfiniteCoefficientModule.Hom M N) (j : ℕ) : (plainPullbackSystem 𝔇 f j).Hom (plainCohomologySystem 𝔇 N j) where
  f W := plainUltraproductMap 𝔇 (fW f W) j
  comm W W' h v := (plainUltraproductMap_comm 𝔇 (fW f W) (fW f W') _ _ (qHom_fW_natural f h) j v).symm

def plainPushforwardHom (g : ProfiniteCoefficientModule.Hom N P) (hg : ∀ i, ∃ k, ∀ w ∈ P.F k, ∃ v ∈ N.F i, g.1 v = w) (j : ℕ) :
    (plainCohomologySystem 𝔇 N j).Hom (plainPushforwardSystem 𝔇 g hg j) where
  f W := plainUltraproductMap 𝔇 (gW g hg W) j
  comm W W' h v := (plainUltraproductMap_comm 𝔇 (gW g hg W) (gW g hg W') _ _ (qHom_gW_natural g hg h) j v).symm

def plainConnectingHom (hS : T.Snake) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (plainPushforwardSystem 𝔇 g hfg.2.2.2.2 j).Hom (plainPullbackSystem 𝔇 f (j + 1)) where
  f W := plainUltraproductConnecting 𝔇 hS (fW f W) (gW g hfg.2.2.2.2 W) j
  comm W W' h v := plainUltraproductMap_connecting_naturality 𝔇 hS _ _ _ _ _ _ _ (shortExact_openQuotient f g hfg W) (shortExact_openQuotient f g hfg W')
    (qHom_fW_natural f h) (qHom_gW_natural g hfg.2.2.2.2 h) j v
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) {M N P : ProfiniteCoefficientModule A Δ}

def eM0 (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (plainCohomologySystem 𝔇 M j).lim ≃ₗ[∀ n, 𝔇.H n] (plainPullbackSystem 𝔇 f j).lim :=
  LinearEquiv.ofBijective ((plainCohomologySystem 𝔇 M j).restr (pull f) (pull_mono f))
    (hC _ _ _ (plainCohomologySystem 𝔇 M j) (pull f) (pull_mono f) (openStableSubmodule_exists_le_le N) (pull_cof f g hfg))

def eP0 (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (plainCohomologySystem 𝔇 P j).lim ≃ₗ[∀ n, 𝔇.H n] (plainPushforwardSystem 𝔇 g hfg.2.2.2.2 j).lim :=
  LinearEquiv.ofBijective ((plainCohomologySystem 𝔇 P j).restr (push g hfg.2.2.2.2) (push_mono g hfg.2.2.2.2))
    (hC _ _ _ (plainCohomologySystem 𝔇 P j) (push g hfg.2.2.2.2) (push_mono g hfg.2.2.2.2) (openStableSubmodule_exists_le_le N) (push_cof f g hfg))

def a10 (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (plainCohomologySystem 𝔇 M j).lim →ₗ[∀ n, 𝔇.H n] (plainCohomologySystem 𝔇 N j).lim :=
  (plainPullbackHom 𝔇 f j).lmap ∘ₗ (eM0 𝔇 hC f g hfg j).toLinearMap

def b10 (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (plainCohomologySystem 𝔇 N j).lim →ₗ[∀ n, 𝔇.H n] (plainCohomologySystem 𝔇 P j).lim :=
  (eP0 𝔇 hC f g hfg j).symm.toLinearMap ∘ₗ (plainPushforwardHom 𝔇 g hfg.2.2.2.2 j).lmap

def c10 (hS : T.Snake) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) (j : ℕ) :
    (plainCohomologySystem 𝔇 P j).lim →ₗ[∀ n, 𝔇.H n] (plainCohomologySystem 𝔇 M (j + 1)).lim :=
  (eM0 𝔇 hC f g hfg (j + 1)).symm.toLinearMap ∘ₗ (plainConnectingHom 𝔇 hS f g hfg j).lmap ∘ₗ
    (eP0 𝔇 hC f g hfg j).toLinearMap

theorem plain_limit_exact (hS : T.Snake) (hE : T.LimEx) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P)
    (hfg : ProfiniteCoefficientModule.Ses f g) : Function.Injective (a10 𝔇 hC f g hfg 0) ∧ ∀ j,
      LinearMap.range (a10 𝔇 hC f g hfg j) = LinearMap.ker (b10 𝔇 hC f g hfg j) ∧
      LinearMap.range (b10 𝔇 hC f g hfg j) = LinearMap.ker (c10 𝔇 hS hC f g hfg j) ∧
      LinearMap.range (c10 𝔇 hS hC f g hfg j) = LinearMap.ker (a10 𝔇 hC f g hfg (j + 1)) := by
  have L := fun W => plainUltraproductMap_long_exact 𝔇 hS (fW f W) (gW g hfg.2.2.2.2 W) (shortExact_openQuotient f g hfg W)
  have F : ∀ (Q : ProfiniteCoefficientModule A Δ) (j : ℕ) (W : OpenStableSubmodule Q), Finite ((plainCohomologySystem 𝔇 Q j).X W) := fun Q j W => finite_plainCohomologyUltraproduct 𝔇 _ j
  refine ⟨?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · exact (lim_inj _ fun W => (L W).1).comp (eM0 𝔇 hC f g hfg 0).injective
  · refine ex_conj (plainPullbackHom 𝔇 f j).lmap (plainPushforwardHom 𝔇 g hfg.2.2.2.2 j).lmap (a10 𝔇 hC f g hfg j)
      (b10 𝔇 hC f g hfg j) (eM0 𝔇 hC f g hfg j)
      (LinearEquiv.refl _ _) (eP0 𝔇 hC f g hfg j).symm (fun x => rfl) (fun y => rfl) ?_
    exact hE _ _ (nonempty_openStableSubmodule N) (openStableSubmodule_exists_le_le N) _ _ _ _ _ (fun W => F M j _) fun W => ((L W).2 j).1
  · refine ex_conj (plainPushforwardHom 𝔇 g hfg.2.2.2.2 j).lmap (plainConnectingHom 𝔇 hS f g hfg j).lmap (b10 𝔇 hC f g hfg j)
      (c10 𝔇 hS hC f g hfg j) (LinearEquiv.refl _ _)
      (eP0 𝔇 hC f g hfg j).symm (eM0 𝔇 hC f g hfg (j + 1)).symm (fun x => rfl) (fun y => by
        simp only [c10, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]) ?_
    exact hE _ _ (nonempty_openStableSubmodule N) (openStableSubmodule_exists_le_le N) _ _ _ _ _ (fun W => F N j _) fun W => ((L W).2 j).2.1
  · refine ex_conj (plainConnectingHom 𝔇 hS f g hfg j).lmap (plainPullbackHom 𝔇 f (j + 1)).lmap (c10 𝔇 hS hC f g hfg j)
      (a10 𝔇 hC f g hfg (j + 1)) (eP0 𝔇 hC f g hfg j)
      (eM0 𝔇 hC f g hfg (j + 1)).symm (LinearEquiv.refl _ _) (fun x => rfl) (fun y => by
        simp only [a10, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]; rfl) ?_
    exact hE _ _ (nonempty_openStableSubmodule N) (openStableSubmodule_exists_le_le N) _ _ _ _ _ (fun W => F P j _) fun W => ((L W).2 j).2.2

def plainLongExactTriple (hS : T.Snake) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P) (hfg : ProfiniteCoefficientModule.Ses f g) :
    CochainCone.Tri (𝔇.Tr p) where
  A j := LocalizedModule (Sp 𝔇 p) (plainCohomologySystem 𝔇 M j).lim
  B j := LocalizedModule (Sp 𝔇 p) (plainCohomologySystem 𝔇 N j).lim
  E j := LocalizedModule (Sp 𝔇 p) (plainCohomologySystem 𝔇 P j).lim
  al j := locMap (Sp 𝔇 p) (a10 𝔇 hC f g hfg j)
  be j := locMap (Sp 𝔇 p) (b10 𝔇 hC f g hfg j)
  ga j := locMap (Sp 𝔇 p) (c10 𝔇 hS hC f g hfg j)

def plainLongExactSequence (hS : T.Snake) (hE : T.LimEx) (hC : T.LimCof) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N P)
    (hfg : ProfiniteCoefficientModule.Ses f g) : LongExactSequence₂ (𝔇.Tr p) :=
  have L := plain_limit_exact 𝔇 hS hE hC f g hfg
  (plainLongExactTriple 𝔇 p hS hC f g hfg).toLongExactSequence (𝔇.TopDegree + 1) (locMap_inj _ _ L.1)
    (fun j => locMap_ex _ _ _ (L.2 j).1) (fun j => locMap_ex _ _ _ (L.2 j).2.1)
    (fun j => locMap_ex _ _ _ (L.2 j).2.2) (fun j hj => by
      haveI := subsingleton_plainCohomologySystem_lim 𝔇 M j hj
      haveI := subsingleton_plainCohomologySystem_lim 𝔇 N j hj
      haveI := subsingleton_plainCohomologySystem_lim 𝔇 P j hj
      exact ⟨inferInstanceAs (Subsingleton (LocalizedModule _ _)),
        inferInstanceAs (Subsingleton (LocalizedModule _ _)), inferInstanceAs (Subsingleton (LocalizedModule _ _))⟩)

theorem a1_x0 (hC : T.LimCof) (x : A) (g : ProfiniteCoefficientModule.Hom M P) (hfg : ProfiniteCoefficientModule.Ses (xHom x M) g) (j : ℕ)
    (w : (plainCohomologySystem 𝔇 M j).lim) : a10 𝔇 hC (xHom x M) g hfg j w = (fun n => 𝔇.s n x) • w := by
  refine Subtype.ext (funext fun W => ?_)
  have hW : W ≤ pull (xHom x M) W := fun v hv => W.1.smul_mem x hv
  show plainUltraproductMap 𝔇 (fW (xHom x M) W) j (w.1 (pull (xHom x M) W)) = (fun n => 𝔇.s n x) • w.1 W
  rw [← w.2 W _ hW]
  refine (plainUltraproductMap_comp 𝔇 (qHom M hW) (fW (xHom x M) W) j (w.1 W)).symm.trans ?_
  have : (fW (xHom x M) W).comp (qHom M hW) = FiniteCoefficientModule.smulHom₂ (finiteQuotientModule M W) x := Subtype.ext (LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; rfl)
  rw [this]
  exact plainUltraproductMap_smul 𝔇 (finiteQuotientModule M W) x j (w.1 W)

theorem plainLongExactTriple_al_eq_smul (hS : T.Snake) (hC : T.LimCof) (x : A) (g : ProfiniteCoefficientModule.Hom M P) (hfg : ProfiniteCoefficientModule.Ses (xHom x M) g) (j : ℕ)
    (z : LocalizedModule (Sp 𝔇 p) (plainCohomologySystem 𝔇 M j).lim) :
    (plainLongExactTriple 𝔇 p hS hC (xHom x M) g hfg).al j z = 𝔇.alg p x • z := by
  induction z using LocalizedModule.induction_on with
  | h w s =>
    show locMap _ _ _ = _
    rw [locMap_mk, a1_x0]
    show _ = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) • _
    rw [algebraMap_smul, LocalizedModule.smul'_mk]

theorem alg_smul_plain_cokernel_eq_zero (x : A) (g : ProfiniteCoefficientModule.Hom M P) (hfg : ProfiniteCoefficientModule.Ses (xHom x M) g) (j : ℕ)
    (z : LocalizedModule (Sp 𝔇 p) (plainCohomologySystem 𝔇 P j).lim) : 𝔇.alg p x • z = 0 := by
  have hx : ∀ w : P.X, x • w = 0 := fun w => by
    obtain ⟨v, rfl⟩ := hfg.2.1 w
    have : (xHom x M).1 v ∈ LinearMap.ker g.1 := hfg.2.2.1 ▸ LinearMap.mem_range_self _ v
    rw [← LinearMap.map_smul]
    exact this
  have hk : ∀ (W : OpenStableSubmodule P) (y : PlainCohomologyUltraproduct 𝔇 (finiteQuotientModule P W) j), (fun n => 𝔇.s n x) • y = 0 := fun W y => by
    rw [← plainUltraproductMap_smul]
    have : FiniteCoefficientModule.smulHom₂ (finiteQuotientModule P W) x = FiniteCoefficientModule.smulHom₂ (finiteQuotientModule P W) 0 := Subtype.ext (LinearMap.ext fun v => by
      induction v using Submodule.Quotient.induction_on with
      | H v =>
        show Submodule.Quotient.mk (x • v) = Submodule.Quotient.mk ((0 : A) • v)
        rw [hx, zero_smul])
    rw [this, plainUltraproductMap_smul]
    show (fun n => 𝔇.s n 0) • y = 0
    simp only [map_zero]
    exact zero_smul _ y
  induction z using LocalizedModule.induction_on with
  | h w s =>
    show algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) • _ = _
    rw [algebraMap_smul, LocalizedModule.smul'_mk]
    have : (fun n => 𝔇.s n x) • w = 0 := Subtype.ext (funext fun W => hk W (w.1 W))
    rw [this, LocalizedModule.zero_mk]
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem anchoredPlainDeltaFunctor_of_snake (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) : T.AnchoredPlainDeltaFunctor := by
  intro A _ Δ _ Tp _ U 𝔇 p _
  refine ⟨{
    K := fun j M => LocalizedModule (Pk.Sp 𝔇 p) (Pk.plainCohomologySystem 𝔇 M j).lim
    ag := fun j M => inferInstance
    md := fun j M => inferInstance
    D := 𝔇.TopDegree
    top := fun j M hj => by
      haveI : Subsingleton (Pk.plainCohomologySystem 𝔇 M j).lim := Pk.subsingleton_plainCohomologySystem_lim 𝔇 M j (by omega)
      infer_instance
    Ses := ProfiniteCoefficientModule.ShortExactExists
    existsLongExactSequence := fun a b c hs => by
      obtain ⟨f, g, hfg⟩ := hs
      exact ⟨Pk.plainLongExactSequence 𝔇 p hS hE hC f g hfg, fun j => ⟨⟨(Pk.plainLongExactTriple 𝔇 p hS hC f g hfg).eA j⟩,
        ⟨(Pk.plainLongExactTriple 𝔇 p hS hC f g hfg).eB j⟩, ⟨(Pk.plainLongExactTriple 𝔇 p hS hC f g hfg).eE j⟩⟩⟩
    SesX := fun y a c => ∃ x, y = 𝔇.alg p x ∧ ProfiniteCoefficientModule.IsCokernelOfSmul x a c
    longExact_of_sesMul := fun y a c hx => by
      obtain ⟨x, rfl, g, hfg⟩ := hx
      have hfg' : ProfiniteCoefficientModule.Ses (Pk.xHom x a) g := hfg
      exact ⟨Pk.plainLongExactSequence 𝔇 p hS hE hC (Pk.xHom x a) g hfg', fun j =>
        ⟨(Pk.plainLongExactTriple 𝔇 p hS hC (Pk.xHom x a) g hfg').eA j, (Pk.plainLongExactTriple 𝔇 p hS hC (Pk.xHom x a) g hfg').eB j,
          (Pk.plainLongExactTriple 𝔇 p hS hC (Pk.xHom x a) g hfg').eE j, fun v =>
            (CochainCone.Tri.f_three_mul (Pk.plainLongExactTriple 𝔇 p hS hC (Pk.xHom x a) g hfg') j v).trans
              (Pk.plainLongExactTriple_al_eq_smul 𝔇 p hS hC x g hfg' j _)⟩⟩ },
    rfl, fun a b c => Iff.rfl, fun x a c hx => ⟨⟨x, rfl, hx⟩, fun j v => ?_⟩,
    fun M j => ⟨LinearEquiv.refl _ _⟩⟩
  obtain ⟨g, hfg⟩ := hx
  exact Pk.alg_smul_plain_cokernel_eq_zero 𝔇 p x g hfg j v

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

def TruncatedPolynomialCoefficientExtension {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (y : A) (A₀ : Subring A) : Prop :=
  ∃ B : ∀ n, Subring (𝔇.H n), (∀ n, ∀ c ∈ A₀, 𝔇.s n c ∈ B n) ∧ (∀ n, B n ≤ 𝔇.H0 n) ∧
    (∀ n, Algebra.adjoin (B n) (insert (𝔇.s n y) (Set.range (𝔇.ut n))) = ⊤) ∧
    ∀ n (a b : FiniteCoefficientModule A Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)), (∀ v : a.X, y • v = 0) →
      (∀ δ v, e (b.act δ v) = fun i => a.act δ (e v i)) → (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) →
      (∀ v i, e (y • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) →
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥ → (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ →
      ∃ E : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j),
        (∀ j v, E (j + 1) ((𝔇.D n b).d j v) = fun i => (𝔇.D n a).d j (E j v i)) ∧
        (∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, E j (h • v) = fun i => h • E j v i) ∧
        ∀ j v i, E j (𝔇.s n y • v) i = if h : (i : ℕ) = 0 then 0 else E j v ⟨i - 1, by omega⟩

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {R : Type} [CommRing R]

theorem smul_cone_cohomology_eq_zero_of_comp_eq_smul (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (ψ : ∀ j, C.X j →+ C.X j)
    (hψ : ∀ j v, ψ (j + 1) (C.d j v) = C.d j (ψ j v)) (z : R) (h1 : ∀ j v, ψ j (φ.f j v) = z • v)
    (h2 : ∀ j v, φ.f j (ψ j v) = z • v) (j : ℕ) (x : (C.cone φ).H j) : z • x = 0 := by
  obtain ⟨w, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  have hs : z • CochainCone.cocycleClass (C.cone φ) j w hv = CochainCone.cocycleClass (C.cone φ) j (z • w)
      (by rw [LinearMap.map_smul, hv, smul_zero]) := rfl
  rw [hs, CochainCone.hcls_eq_zero_iff]
  cases j with
  | zero =>
    have h2' : φ.f 0 w.1 + CochainCone.shiftedDifferential C 0 w.2 = 0 := congrArg Prod.snd hv
    have h0 : CochainCone.shiftedDifferential C 0 w.2 = 0 := rfl
    rw [h0, add_zero] at h2'
    show z • w ∈ (⊥ : Submodule R ((C.cone φ).X 0))
    rw [Submodule.mem_bot]
    refine Prod.ext ?_ ?_
    · show z • w.1 = 0
      rw [← h1, h2', map_zero]
    · haveI : Subsingleton (C.shX 0) := inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
  | succ k =>
    have h2' : φ.f (k + 1) w.1 + CochainCone.shiftedDifferential C (k + 1) w.2 = 0 := congrArg Prod.snd hv
    rw [CochainCone.shiftedDifferential_succ₂] at h2'
    have hφ : φ.f (k + 1) w.1 = C.d k (CochainCone.toX C k w.2) := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h2'
    refine ⟨(ψ k (CochainCone.toX C k w.2), 0), ?_⟩
    rw [CochainCone.cone_a0]
    refine Prod.ext ?_ ?_
    · show C.d k (ψ k (CochainCone.toX C k w.2)) = z • w.1
      rw [← hψ, ← hφ, h1]
    · show CochainCone.ofX C k (φ.f k (ψ k (CochainCone.toX C k w.2))) = z • w.2
      rw [h2]
      rfl

theorem cone_kill (C : NonnegCochainComplex R) (φ ψ : NonnegCochainMap C C) (z : R) (h1 : ∀ j v, ψ.f j (φ.f j v) = z • v)
    (h2 : ∀ j v, φ.f j (ψ.f j v) = z • v) (j : ℕ) (x : (C.cone φ).H j) : z • x = 0 :=
  smul_cone_cohomology_eq_zero_of_comp_eq_smul C φ (fun j => (ψ.f j).toAddMonoidHom) ψ.comm z h1 h2 j x

theorem smul_cone_cohomology_eq_zero_of_smul_eq_zero (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (z : R) (h : ∀ j (v : C.X j), z • v = 0) (j : ℕ)
    (x : (C.cone φ).H j) : z • x = 0 := by
  obtain ⟨w, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  have hs : z • CochainCone.cocycleClass (C.cone φ) j w hv = CochainCone.cocycleClass (C.cone φ) j (z • w)
      (by rw [LinearMap.map_smul, hv, smul_zero]) := rfl
  have hz : z • w = 0 := by
    refine Prod.ext (h j w.1) ?_
    cases j with
    | zero =>
      haveI : Subsingleton (C.shX 0) := inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
    | succ k => exact h k w.2
  rw [hs, CochainCone.hcls_eq_zero_iff, hz]
  exact zero_mem _
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem killedAtLevel_iff (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) (n : ℕ) :
    killedAtLevel 𝔇 a n ↔ ∀ r ∈ 𝔇.I ^ 𝔇.κ n, ∀ v : a.X, r • v = 0 := by
  unfold killedAtLevel
  rw [eq_bot_iff, Submodule.smul_le]
  simp only [Submodule.mem_top, Submodule.mem_bot, forall_const]

theorem d_kill (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (a : FiniteCoefficientModule A Δ) (ha : killedAtLevel 𝔇 a n) (x : A) (hx : ∀ v : a.X, x • v = 0)
    (j : ℕ) (v : (𝔇.D n a).X j) : 𝔇.s n x • v = 0 := by
  have : FiniteCoefficientModule.smulHom₂ a x = FiniteCoefficientModule.smulHom₂ a 0 := Subtype.ext (LinearMap.ext fun w => by
    show x • w = (0 : A) • w
    rw [hx, zero_smul])
  rw [← 𝔇.map_smul n a x j v ha, this, 𝔇.map_smul n a 0 j v ha, map_zero, zero_smul]

def torsionByModule (a : FiniteCoefficientModule A Δ) (x : A) : FiniteCoefficientModule A Δ where
  X := LinearMap.ker (x • LinearMap.id : a.X →ₗ[A] a.X)
  fin := by haveI := a.fin; exact Subtype.finite
  act := {
    toFun := fun δ => (a.act δ).restrict (fun v hv => by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
      rw [← LinearMap.map_smul, hv, map_zero])
    map_one' := by ext v; simp
    map_mul' := fun δ δ' => by ext v; simp }

def quotientByTorsionModule (a : FiniteCoefficientModule A Δ) (x : A) : FiniteCoefficientModule A Δ where
  X := a.X ⧸ LinearMap.ker (x • LinearMap.id : a.X →ₗ[A] a.X)
  fin := by haveI := a.fin; exact Finite.of_surjective _ (Submodule.mkQ_surjective _)
  act := {
    toFun := fun δ => Submodule.mapQ _ _ (a.act δ) (fun v hv => by
      simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
      rw [← LinearMap.map_smul, hv, map_zero])
    map_one' := by ext v; simp
    map_mul' := fun δ δ' => by ext v; simp }

def torsionByInclusion (a : FiniteCoefficientModule A Δ) (x : A) : FiniteCoefficientModule.Hom (torsionByModule a x) a := ⟨Submodule.subtype _, fun δ v => rfl⟩

def quotientByTorsionProjection (a : FiniteCoefficientModule A Δ) (x : A) : FiniteCoefficientModule.Hom a (quotientByTorsionModule a x) := ⟨Submodule.mkQ _, fun δ v => rfl⟩

theorem ses_torI_torP (a : FiniteCoefficientModule A Δ) (x : A) : FiniteCoefficientModule.IsShortExact₂ (torsionByInclusion a x) (quotientByTorsionProjection a x) :=
  ⟨Subtype.val_injective, Submodule.mkQ_surjective _, by
    show LinearMap.range (Submodule.subtype _) = LinearMap.ker (Submodule.mkQ _)
    rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩

theorem kil_torF_of_kil (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) (x : A) (n : ℕ) (ha : killedAtLevel 𝔇 a n) : killedAtLevel 𝔇 (torsionByModule a x) n := by
  rw [killedAtLevel_iff] at ha ⊢
  intro r hr v
  exact Subtype.ext (ha r hr v.1)

theorem kil_torQ_of_kil (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) (x : A) (n : ℕ) (ha : killedAtLevel 𝔇 a n) : killedAtLevel 𝔇 (quotientByTorsionModule a x) n := by
  rw [killedAtLevel_iff] at ha ⊢
  intro r hr v
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    show Submodule.Quotient.mk (r • v) = 0
    rw [ha r hr v]
    rfl
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {R : Type} [CommRing R]
def sc (C : NonnegCochainComplex R) (c : R) : NonnegCochainMap C C where
  f j := c • LinearMap.id
  comm j v := by simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul]
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ)

theorem natCast_pow_eq_pi (E : ℕ) : ((p : ℕ) : ∀ n, 𝔇.H n) ^ E = fun n => 𝔇.s n (((p : ℕ) : A) ^ E) := by
  funext n
  simp [map_pow, map_natCast]

theorem k_sub (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (E : ℕ)
    (h : ∀ W : OpenStableSubmodule N, ∃ W' ≤ W, ∀ᶠ n in (U : Filter ℕ), ∀ x : 𝔇.FiniteSlopeCohomology n t u (finiteQuotientModule N W') j,
      𝔇.s n (((p : ℕ) : A) ^ E) • x = 0) :
    Subsingleton (LocalizedModule (Sp 𝔇 p) (FiniteSlopeCohomologyLimit 𝔇 t u N j)) := by
  have hw : ∀ w : FiniteSlopeCohomologyLimit 𝔇 t u N j, ((p : ℕ) : ∀ n, 𝔇.H n) ^ E • w = 0 := by
    intro w
    refine Subtype.ext (funext fun W => ?_)
    obtain ⟨W', hW', hk⟩ := h W
    show ((p : ℕ) : ∀ n, 𝔇.H n) ^ E • w.1 W = 0
    rw [← w.2 W' W hW', ← LinearMap.map_smul, natCast_pow_eq_pi]
    rw [up_kill (U := U) (H := 𝔇.H) _ hk (w.1 W'), map_zero]
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ z : LocalizedModule (Sp 𝔇 p) (FiniteSlopeCohomologyLimit 𝔇 t u N j), z = 0 := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h w s =>
      rw [← LocalizedModule.zero_mk (1 : Sp 𝔇 p), LocalizedModule.mk_eq]
      refine ⟨⟨((p : ℕ) : ∀ n, 𝔇.H n) ^ E, E, rfl⟩, ?_⟩
      show ((p : ℕ) : ∀ n, 𝔇.H n) ^ E • (1 : Sp 𝔇 p) • w = ((p : ℕ) : ∀ n, 𝔇.H n) ^ E • s • (0 : FiniteSlopeCohomologyLimit 𝔇 t u N j)
      rw [one_smul, hw, smul_zero, smul_zero]
  rw [h0 x, h0 y]

theorem heckeOperator_congr₂ (n : ℕ) (a b : FiniteCoefficientModule A Δ) (ψ₁ ψ₂ : 𝔇.Gp → (a.X →ₗ[A] b.X)) h₁ f₁ h₂ f₂ (e : ψ₁ = ψ₂) (j : ℕ) v :
    𝔇.hk n a b ψ₁ h₁ f₁ j v = 𝔇.hk n a b ψ₂ h₂ f₂ j v := by
  subst e; rfl

theorem ut_smul_eq_zero_of_act_eq_zero (n : ℕ) (a : FiniteCoefficientModule A Δ) (ha : ∀ δ, 𝔇.cls δ = t → a.act δ = 0) (j : ℕ) (v : (𝔇.D n a).X j) :
    𝔇.ut n t • v = 0 := by
  have h0 : ∀ (k k' : Δ) (g : 𝔇.Gp), 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      (0 : 𝔇.Gp → Module.End A a.X) (𝔇.emb k * g * 𝔇.emb k') =
        (a.act k).comp (((0 : 𝔇.Gp → Module.End A a.X) g).comp (a.act k')) := by
    intro k k' g _ _
    simp
  have hf : {x : 𝔇.Gp ⧸ 𝔇.IwG | (0 : 𝔇.Gp → Module.End A a.X) x.out ≠ 0}.Finite := by
    simp
  have h1 := 𝔇.patchedHeckeKernelAction n a t 0 h0 hf (fun δ hδ => (ha δ hδ).symm) (fun g _ => rfl) j v
  have h0' : ∀ (k k' : Δ) (g : 𝔇.Gp), 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ((0 : A) • (0 : 𝔇.Gp → Module.End A a.X)) (𝔇.emb k * g * 𝔇.emb k') =
        (a.act k).comp ((((0 : A) • (0 : 𝔇.Gp → Module.End A a.X)) g).comp (a.act k')) := by
    intro k k' g _ _
    simp
  have hf' : {x : 𝔇.Gp ⧸ 𝔇.IwG | ((0 : A) • (0 : 𝔇.Gp → Module.End A a.X)) x.out ≠ 0}.Finite := by
    simp
  have h2 := 𝔇.hk_smul n a a 0 h0 hf 0 h0' hf' j v
  rw [← h1, heckeOperator_congr₂ 𝔇 n a a 0 ((0 : A) • 0) h0 hf h0' hf' (smul_zero _).symm, h2, map_zero, zero_smul]
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

theorem key2 {A : Type} [CommRing A] (ϖ u pA : A) (h e : ℕ) (v w : Aˣ) (hhe : h = 0 ∨ 0 < e)
    (hu : u = ϖ ^ h * v) (hp : pA = ϖ ^ e * w) :
    ((v⁻¹ : Aˣ) : A) * (w : A) ^ h * ϖ ^ (h * (e - 1)) * u = pA ^ h := by
  have hv : ((v⁻¹ : Aˣ) : A) * v = 1 := Units.inv_mul v
  subst hu hp
  rcases hhe with rfl | he
  · simp [hv]
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    linear_combination ((w : A) ^ h * ϖ ^ (h * e') * ϖ ^ h) * hv

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ)

theorem pow_smul_finiteSlopeLevel_eq_zero_of_act_torsion (hS : T.Snake) (n : ℕ) (a : FiniteCoefficientModule A Δ) (ha : killedAtLevel 𝔇 a n) (ϖ : A) (k h e : ℕ)
    (hhe : h = 0 ∨ 0 < e) (v w : Aˣ) (hu : u = ϖ ^ h * v) (hp : ((p : ℕ) : A) = ϖ ^ e * w)
    (hact : ∀ δ, 𝔇.cls δ = t → ∀ x : a.X, ((p : ℕ) : A) ^ k • a.act δ x = 0) (j : ℕ)
    (y : 𝔇.FiniteSlopeCohomology n t u a j) : 𝔇.s n (((p : ℕ) : A) ^ (k + h)) • y = 0 := by
  set x0 : A := ((p : ℕ) : A) ^ k
  have ha1 := kil_torF_of_kil 𝔇 a x0 n ha
  have ha2 := kil_torQ_of_kil 𝔇 a x0 n ha
  have hz2 : ∀ δ, 𝔇.cls δ = t → (quotientByTorsionModule a x0).act δ = 0 := by
    intro δ hδ
    refine LinearMap.ext fun z => ?_
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      show Submodule.Quotient.mk (a.act δ z) = 0
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
      exact hact δ hδ z
  set K0 : A := ((v⁻¹ : Aˣ) : A) * (w : A) ^ h * ϖ ^ (h * (e - 1))
  have hK : K0 * u = ((p : ℕ) : A) ^ h := key2 ϖ u _ h e v w hhe hu hp
  have e1 : ∀ j (z : (𝔇.D n (quotientByTorsionModule a x0)).X j), (-𝔇.s n K0) • ((𝔇.ut n t - 𝔇.s n u) • z) =
      𝔇.s n (((p : ℕ) : A) ^ h) • z := by
    intro j z
    rw [sub_smul, ut_smul_eq_zero_of_act_eq_zero 𝔇 t n _ hz2 j z, zero_sub, smul_neg, neg_smul, neg_neg, smul_smul, ← map_mul, hK]
  have k2 : ∀ z : 𝔇.FiniteSlopeCohomology n t u (quotientByTorsionModule a x0) j, 𝔇.s n (((p : ℕ) : A) ^ h) • z = 0 :=
    cone_kill (𝔇.D n (quotientByTorsionModule a x0)) (𝔇.phi n t u (quotientByTorsionModule a x0)) (sc _ (-𝔇.s n K0)) _ (fun j z => e1 j z) (fun j z => by
      show (𝔇.ut n t - 𝔇.s n u) • ((-𝔇.s n K0) • z) = _
      rw [smul_comm]
      exact e1 j z) j
  have k1 : ∀ z : 𝔇.FiniteSlopeCohomology n t u (torsionByModule a x0) j, 𝔇.s n x0 • z = 0 :=
    smul_cone_cohomology_eq_zero_of_smul_eq_zero (𝔇.D n (torsionByModule a x0)) (𝔇.phi n t u (torsionByModule a x0)) _ (fun j z => d_kill 𝔇 n _ ha1 x0 (fun q => Subtype.ext (by
      have := q.2
      rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at this
      exact this)) j z) j
  have L := finiteSlopeLevelMap_longExact 𝔇 t u hS n (torsionByInclusion a x0) (quotientByTorsionProjection a x0) ha1 ha ha2 (ses_torI_torP a x0)
  have hy : 𝔇.s n (((p : ℕ) : A) ^ h) • y ∈ LinearMap.ker (finiteSlopeLevelMap 𝔇 n t u (quotientByTorsionProjection a x0) j) := by
    rw [LinearMap.mem_ker, LinearMap.map_smul, k2]
  rw [← (L.2 j).1] at hy
  obtain ⟨y1, hy1⟩ := hy
  rw [pow_add, map_mul, mul_smul, ← hy1, ← LinearMap.map_smul, k1, map_zero]

theorem subsingleton_localized_finiteSlope_of_act_torsion (hS : T.Snake) (N : ProfiniteCoefficientModule A Δ) (ϖ : A) (k h e : ℕ) (hhe : h = 0 ∨ 0 < e)
    (hu : ∃ v : Aˣ, u = ϖ ^ h * v) (hp : ∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w)
    (hact : ∀ δ x, 𝔇.cls δ = t → ((p : ℕ) : A) ^ k • N.act δ x = 0) (j : ℕ) :
    Subsingleton (LocalizedModule (Sp 𝔇 p) (FiniteSlopeCohomologyLimit 𝔇 t u N j)) := by
  obtain ⟨v, hu⟩ := hu
  obtain ⟨w, hp⟩ := hp
  refine k_sub 𝔇 t u p N j (k + h) fun W => ⟨W, le_rfl, ?_⟩
  filter_upwards [eventually_kil 𝔇 (finiteQuotientModule N W)] with n ha
  refine pow_smul_finiteSlopeLevel_eq_zero_of_act_torsion 𝔇 t u p hS n (finiteQuotientModule N W) ha ϖ k h e hhe v w hu hp (fun δ hδ z => ?_) j
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    show Submodule.Quotient.mk (((p : ℕ) : A) ^ k • N.act δ z) = 0
    rw [hact δ z hδ]
    rfl
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {R : Type} [CommRing R]

theorem nil_kill (C : NonnegCochainComplex R) (S : Subring R) (T : ∀ j, C.X j →+ C.X j)
    (hTd : ∀ j v, T (j + 1) (C.d j v) = C.d j (T j v)) (hTs : ∀ j (r : R) v, r ∈ S → T j (r • v) = r • T j v)
    (φ : NonnegCochainMap C C) (b c y : R) (hb : b ∈ S) (hc : c ∈ S) (hy : y ∈ S) (N : ℕ)
    (hφ : ∀ j v, φ.f j v = b • (c • T j v - v)) (hN : ∀ j (v : C.X j), c ^ N • v = 0) (j : ℕ)
    (x : (C.cone φ).H j) : (y * b) • x = 0 := by
  let Q : ∀ j, AddMonoid.End (C.X j) := fun j => AddMonoidHom.mk' (fun v => c • T j v) (fun v w => by
    rw [map_add, smul_add])
  have hQ : ∀ j v, Q j v = c • T j v := fun j v => rfl
  have hpow : ∀ j (n : ℕ) v, ∃ w, (Q j ^ n) v = c ^ n • w := by
    intro j n
    induction n with
    | zero => exact fun v => ⟨v, by rw [pow_zero, pow_zero, one_smul]; rfl⟩
    | succ n ih =>
      intro v
      obtain ⟨w, hw⟩ := ih v
      refine ⟨T j w, ?_⟩
      rw [pow_succ']
      show Q j ((Q j ^ n) v) = _
      rw [hw, hQ, hTs j _ _ (S.pow_mem hc n), smul_smul, pow_succ']
  have hnil : ∀ j, IsNilpotent (Q j) := fun j => ⟨N, by
    refine AddMonoidHom.ext fun v => ?_
    obtain ⟨w, hw⟩ := hpow j N v
    exact hw.trans ((hN j w).trans rfl)⟩
  let Ui : ∀ j, AddMonoid.End (C.X j) := fun j => ((hnil j).isUnit_one_sub.unit⁻¹ : (AddMonoid.End (C.X j))ˣ)
  have hU1 : ∀ j v, Ui j (v - Q j v) = v := fun j v => by
    have e : Ui j * (1 - Q j) = 1 := by
      have := (hnil j).isUnit_one_sub.unit.inv_mul
      rwa [IsUnit.unit_spec] at this
    exact DFunLike.congr_fun e v
  have hU2 : ∀ j v, Ui j v - Q j (Ui j v) = v := fun j v => by
    have e : (1 - Q j) * Ui j = 1 := by
      have := (hnil j).isUnit_one_sub.unit.mul_inv
      rwa [IsUnit.unit_spec] at this
    exact DFunLike.congr_fun e v
  have hdQ : ∀ j v, C.d j (Q j v) = Q (j + 1) (C.d j v) := fun j v => by
    rw [hQ, hQ, LinearMap.map_smul, hTd]
  have hdU : ∀ j v, C.d j (Ui j v) = Ui (j + 1) (C.d j v) := fun j v => by
    conv_rhs => rw [← hU2 j v, map_sub, hdQ, hU1]
  have hsQ : ∀ j (r : R) v, r ∈ S → Q j (r • v) = r • Q j v := fun j r v hr => by
    rw [hQ, hQ, hTs j r v hr, smul_comm]
  have hsU : ∀ j (r : R) v, r ∈ S → Ui j (r • v) = r • Ui j v := fun j r v hr => by
    conv_lhs => rw [← hU2 j v, smul_sub, ← hsQ j r _ hr, hU1]
  let ψ : ∀ j, C.X j →+ C.X j := fun j => AddMonoidHom.mk' (fun v => (-y) • Ui j v) (fun v w => by
    rw [map_add, smul_add])
  have hφ' : ∀ j v, φ.f j v = -(b • (v - Q j v)) := fun j v => by
    rw [hφ, hQ, ← smul_neg, neg_sub]
  refine smul_cone_cohomology_eq_zero_of_comp_eq_smul C φ ψ (fun j v => ?_) (y * b) (fun j v => ?_) (fun j v => ?_) j x
  · show (-y) • Ui (j + 1) (C.d j v) = C.d j ((-y) • Ui j v)
    rw [LinearMap.map_smul, hdU]
  · show (-y) • Ui j (φ.f j v) = (y * b) • v
    rw [hφ', map_neg, hsU j b _ hb, hU1]
    module
  · show φ.f j ((-y) • Ui j v) = (y * b) • v
    rw [hφ', hsQ j (-y) _ (S.neg_mem hy), ← smul_sub, hU2]
    module
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ)

theorem pow_smul_finiteSlopeLevel_quotient_eq_zero (N : ProfiniteCoefficientModule A Δ) (i n : ℕ) (ha : killedAtLevel 𝔇 (finiteQuotientModule N (filtrationOpen N i)) n) (ϖ : A) (aE h e : ℕ)
    (ψ : 𝔇.Gp → Module.End A N.X) (hha : h < aE)
    (hbi : ∀ k g k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → ψ (𝔇.emb k * g * 𝔇.emb k') = N.act k * ψ g * N.act k')
    (hsupp : ∀ g, ψ g ≠ 0 → ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g) (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)
    (hact : ∀ δ, 𝔇.cls δ = t → ∀ x, N.act δ x = ϖ ^ aE • ψ (𝔇.emb δ) x)
    (hF : ∀ i g, ∀ x ∈ N.F i, ψ g x ∈ N.F i) (v₀ w : Aˣ) (hu : u = ϖ ^ h * v₀)
    (hp : ((p : ℕ) : A) = ϖ ^ e * w) (m : ℕ) (hm : ∀ x, ((p : ℕ) : A) ^ m • x ∈ N.F i) (j : ℕ)
    (y : 𝔇.FiniteSlopeCohomology n t u (finiteQuotientModule N (filtrationOpen N i)) j) : 𝔇.s n (((p : ℕ) : A) ^ h) • y = 0 := by
  have hpm : ∀ (j : ℕ) (v : (𝔇.D n (finiteQuotientModule N (filtrationOpen N i))).X j), 𝔇.s n (((p : ℕ) : A) ^ m) • v = 0 :=
    d_kill 𝔇 n (finiteQuotientModule N (filtrationOpen N i)) ha _ fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        show Submodule.Quotient.mk (((p : ℕ) : A) ^ m • z) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact hm z
  rcases Nat.eq_zero_or_pos e with he | he
  ·
    subst he
    refine smul_cone_cohomology_eq_zero_of_smul_eq_zero (𝔇.D n (finiteQuotientModule N (filtrationOpen N i))) (𝔇.phi n t u (finiteQuotientModule N (filtrationOpen N i))) _ (fun j v => ?_) j y
    have hv0 : v = 0 := by
      have e1 : 𝔇.s n (((w⁻¹ : Aˣ) : A) ^ m * ((p : ℕ) : A) ^ m) = 1 := by
        rw [hp, pow_zero, one_mul, ← mul_pow, Units.inv_mul, one_pow, map_one]
      rw [← one_smul (𝔇.H n) v, ← e1, map_mul, mul_smul, hpm, smul_zero]
    rw [hv0, smul_zero]
  ·
    let Ψ : 𝔇.Gp → Module.End A (finiteQuotientModule N (filtrationOpen N i)).X := fun g => Submodule.mapQ (N.F i) (N.F i) (ψ g) (fun x hx => hF i g x hx)
    have hΨ0 : ∀ g, ψ g = 0 → Ψ g = 0 := fun g hg => LinearMap.ext fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        show Submodule.Quotient.mk (ψ g z) = 0
        rw [hg]
        rfl
    have hoff : ∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0 := fun g hg => by
      by_contra hne
      obtain ⟨δ, hδ, he⟩ := hsupp g hne
      exact hg δ hδ he
    have hΨ : ∀ (k k' : Δ) (g : 𝔇.Gp), 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
        Ψ (𝔇.emb k * g * 𝔇.emb k') = ((finiteQuotientModule N (filtrationOpen N i)).act k).comp ((Ψ g).comp ((finiteQuotientModule N (filtrationOpen N i)).act k')) := by
      intro k k' g hk hk'
      refine LinearMap.ext fun z => ?_
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        show Submodule.Quotient.mk (ψ (𝔇.emb k * g * 𝔇.emb k') z) =
          Submodule.Quotient.mk (N.act k (ψ g (N.act k' z)))
        rw [hbi k g k' hk hk']
        rfl
    have hfΨ : {x : 𝔇.Gp ⧸ 𝔇.IwG | Ψ x.out ≠ 0}.Finite :=
      hfin.subset fun x hx h0 => hx (hΨ0 _ h0)
    have hΨ' : ∀ (k k' : Δ) (g : 𝔇.Gp), 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
        (ϖ ^ aE • Ψ) (𝔇.emb k * g * 𝔇.emb k') = ((finiteQuotientModule N (filtrationOpen N i)).act k).comp (((ϖ ^ aE • Ψ) g).comp ((finiteQuotientModule N (filtrationOpen N i)).act k')) := by
      intro k k' g hk hk'
      refine LinearMap.ext fun z => ?_
      simp only [Pi.smul_apply, hΨ k k' g hk hk', LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.map_smul]
    have hfΨ' : {x : 𝔇.Gp ⧸ 𝔇.IwG | (ϖ ^ aE • Ψ) x.out ≠ 0}.Finite :=
      hfΨ.subset fun x hx h0 => hx (by rw [Pi.smul_apply, h0, smul_zero])
    have hut : ∀ j v, 𝔇.ut n t • v = 𝔇.s n (ϖ ^ aE) • 𝔇.hk n (finiteQuotientModule N (filtrationOpen N i)) (finiteQuotientModule N (filtrationOpen N i)) Ψ hΨ hfΨ j v := by
      intro j v
      rw [← 𝔇.patchedHeckeKernelAction n (finiteQuotientModule N (filtrationOpen N i)) t (ϖ ^ aE • Ψ) hΨ' hfΨ' (fun δ hδ => LinearMap.ext fun z => by
          induction z using Submodule.Quotient.induction_on with
          | H z =>
            show Submodule.Quotient.mk (ϖ ^ aE • ψ (𝔇.emb δ) z) = Submodule.Quotient.mk (N.act δ z)
            rw [hact δ hδ z]) (fun g hg => by rw [Pi.smul_apply, hΨ0 g (hoff g hg), smul_zero]) j v]
      exact 𝔇.hk_smul n (finiteQuotientModule N (filtrationOpen N i)) (finiteQuotientModule N (filtrationOpen N i)) Ψ hΨ hfΨ (ϖ ^ aE) hΨ' hfΨ' j v
    have hv : ((v₀⁻¹ : Aˣ) : A) * v₀ = 1 := Units.inv_mul v₀
    have hbc : u * (((v₀⁻¹ : Aˣ) : A) * ϖ ^ (aE - h)) = ϖ ^ aE := by
      obtain ⟨d, rfl⟩ : ∃ d, aE = h + d := ⟨aE - h, by omega⟩
      rw [hu, Nat.add_sub_cancel_left]
      linear_combination (ϖ ^ h * ϖ ^ d) * hv
    have hϖ : ∀ j (v : (𝔇.D n (finiteQuotientModule N (filtrationOpen N i))).X j), 𝔇.s n (ϖ ^ (e * m)) • v = 0 := by
      intro j v
      have e1 : ϖ ^ (e * m) = ((w⁻¹ : Aˣ) : A) ^ m * ((p : ℕ) : A) ^ m := by
        have hw : ((w⁻¹ : Aˣ) : A) * w = 1 := Units.inv_mul w
        rw [hp, mul_pow, ← pow_mul]
        linear_combination (-(ϖ ^ (e * m))) * (by rw [hw, one_pow] : (((w⁻¹ : Aˣ) : A) * w) ^ m = 1)
      rw [e1, map_mul, mul_smul, hpm, smul_zero]
    have key := nil_kill (𝔇.D n (finiteQuotientModule N (filtrationOpen N i))) (𝔇.H0 n) (𝔇.hk n (finiteQuotientModule N (filtrationOpen N i)) (finiteQuotientModule N (filtrationOpen N i)) Ψ hΨ hfΨ)
      (𝔇.hecke_comm_differential n _ _ Ψ hΨ hfΨ) (fun j r v hr => 𝔇.hk_lin n _ _ Ψ hΨ hfΨ j ⟨r, hr⟩ v)
      (𝔇.phi n t u (finiteQuotientModule N (filtrationOpen N i))) (𝔇.s n u)
      (𝔇.s n (((v₀⁻¹ : Aˣ) : A) * ϖ ^ (aE - h))) (𝔇.s n (((v₀⁻¹ : Aˣ) : A) * (w : A) ^ h * ϖ ^ (h * (e - 1))))
      (𝔇.s0 n _) (𝔇.s0 n _) (𝔇.s0 n _) (e * m) (fun j v => by
        show (𝔇.ut n t - 𝔇.s n u) • v = _
        rw [sub_smul, hut, smul_sub, smul_smul, ← map_mul, hbc]) (fun j v => by
        rw [← map_pow]
        obtain ⟨d, hd⟩ : ∃ d, aE - h = d + 1 := ⟨aE - h - 1, by omega⟩
        have : (((v₀⁻¹ : Aˣ) : A) * ϖ ^ (aE - h)) ^ (e * m) =
            (((v₀⁻¹ : Aˣ) : A) ^ (e * m) * ϖ ^ (d * (e * m))) * ϖ ^ (e * m) := by
          rw [hd, mul_pow, ← pow_mul]
          ring
        rw [this, map_mul, mul_smul, hϖ, smul_zero]) j y
    rwa [← map_mul, key2 ϖ u _ h e v₀ w (Or.inr he) hu hp] at key

theorem subsingleton_localized_finiteSlope_of_pow_smul_mem (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (ϖ : A) (aE h e : ℕ) (ψ : 𝔇.Gp → Module.End A N.X) (hha : h < aE)
    (hbi : ∀ k g k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → ψ (𝔇.emb k * g * 𝔇.emb k') = N.act k * ψ g * N.act k')
    (hsupp : ∀ g, ψ g ≠ 0 → ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g) (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite)
    (hact : ∀ δ, 𝔇.cls δ = t → ∀ x, N.act δ x = ϖ ^ aE • ψ (𝔇.emb δ) x)
    (hF : ∀ i g, ∀ x ∈ N.F i, ψ g x ∈ N.F i) (hu : ∃ v : Aˣ, u = ϖ ^ h * v)
    (hp : ∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) (hm : ∀ i, ∃ m : ℕ, ∀ x, ((p : ℕ) : A) ^ m • x ∈ N.F i) :
    Subsingleton (LocalizedModule (Sp 𝔇 p) (FiniteSlopeCohomologyLimit 𝔇 t u N j)) := by
  obtain ⟨v₀, hu⟩ := hu
  obtain ⟨w, hp⟩ := hp
  refine k_sub 𝔇 t u p N j h fun W => ?_
  obtain ⟨i, hi⟩ := W.2.1
  obtain ⟨m, hm⟩ := hm i
  refine ⟨filtrationOpen N i, hi, ?_⟩
  filter_upwards [eventually_kil 𝔇 (finiteQuotientModule N (filtrationOpen N i))] with n ha
  exact pow_smul_finiteSlopeLevel_quotient_eq_zero 𝔇 t u p N i n ha ϖ aE h e ψ hha hbi hsupp hfin hact hF v₀ w hu hp m hm j
end

end Pk
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem anchoredFiniteSlopeDeltaFunctor_of_snake (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) : T.AnchoredFiniteSlopeDeltaFunctor := by
  intro A _ Δ _ Tp _ U 𝔇 t u p _
  refine ⟨{
    K := fun j M => LocalizedModule (Pk.Sp 𝔇 p) (Pk.finiteSlopeSystem 𝔇 t u M j).lim
    ag := fun j M => inferInstance
    md := fun j M => inferInstance
    D := 𝔇.TopDegree + 1
    top := fun j M hj => by
      haveI : Subsingleton (Pk.finiteSlopeSystem 𝔇 t u M j).lim := Pk.lim_top 𝔇 t u M j (by omega)
      infer_instance
    Ses := ProfiniteCoefficientModule.ShortExactExists
    existsLongExactSequence := fun a b c hs => by
      obtain ⟨f, g, hfg⟩ := hs
      exact ⟨Pk.finiteSlopeLongExactSequence 𝔇 t u p hS hE hC f g hfg, fun j => ⟨⟨(Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC f g hfg).eA j⟩,
        ⟨(Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC f g hfg).eB j⟩, ⟨(Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC f g hfg).eE j⟩⟩⟩
    SesX := fun y a c => ∃ x, y = 𝔇.alg p x ∧ ProfiniteCoefficientModule.IsCokernelOfSmul x a c
    longExact_of_sesMul := fun y a c hx => by
      obtain ⟨x, rfl, g, hfg⟩ := hx
      have hfg' : ProfiniteCoefficientModule.Ses (Pk.xHom x a) g := hfg
      exact ⟨Pk.finiteSlopeLongExactSequence 𝔇 t u p hS hE hC (Pk.xHom x a) g hfg', fun j =>
        ⟨(Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC (Pk.xHom x a) g hfg').eA j, (Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC (Pk.xHom x a) g hfg').eB j,
          (Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC (Pk.xHom x a) g hfg').eE j, fun v => by
            exact (CochainCone.Tri.f_three_mul (Pk.finiteSlopeLongExactTriple 𝔇 t u p hS hC (Pk.xHom x a) g hfg') j v).trans
              (Pk.triK_xHom_al_eq_smul 𝔇 t u p hS hC x g hfg' j _)⟩⟩ },
    rfl, fun a b c => Iff.rfl, fun x a c hx => ⟨⟨x, rfl, hx⟩, fun j v => ?_⟩, fun N hN j => ?_,
    fun M j => ⟨LinearEquiv.refl _ _⟩⟩
  · obtain ⟨g, hfg⟩ := hx
    exact Pk.coker_kill 𝔇 t u p x g hfg j v
  · rcases hN with ⟨ϖ, aE, h, e, ψ, hha, hbi, hsupp, hfin, hact, hF, hu, hp', hm⟩ |
      ⟨ϖ, k, h, e, hhe, hu, hp', hact⟩
    · exact Pk.subsingleton_localized_finiteSlope_of_pow_smul_mem 𝔇 t u p N j ϖ aE h e ψ hha hbi hsupp hfin hact hF hu hp' hm
    · exact Pk.subsingleton_localized_finiteSlope_of_act_torsion 𝔇 t u p hS N ϖ k h e hhe hu hp' hact j

end ChangeOfWeight

end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FiniteSpanClosure
namespace T

def FcQ : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ]
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A),
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A →
  ∀ Q : ProfiniteCoefficientModule A Δ, Module.Finite A Q.X → ∀ j,
  ∃ s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u Q j), ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u Q j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u Q j → A,
    x = ∑ y ∈ s, (Pi.ringHom fun n => 𝔇.s n) (coef y) • y

def FiniteSpanClosed : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ]
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A),
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A →
  ∀ (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j)) (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j),
  (∀ W : Pk.OpenStableSubmodule N, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j → A,
    x.1 W = ∑ y ∈ s, (Pi.ringHom fun n => 𝔇.s n) (coef y) • y.1 W) →
  ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j → A, x = ∑ y ∈ s, (Pi.ringHom fun n => 𝔇.s n) (coef y) • y

def HeckeDivisibility : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A), Function.Injective 𝔇.emb →
  (∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ) →
  {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite →
  ∀ (hC : Pk.T.LimCof) (N F Q : ProfiniteCoefficientModule A Δ) (ι : ProfiniteCoefficientModule.Hom F N) (π : ProfiniteCoefficientModule.Hom N Q) (hs : ProfiniteCoefficientModule.Ses ι π)
    (ϖ : A) (a : ℕ) (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X)),
  (∀ x : N.X, ϖ • x = 0 → x = 0) →
  (∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
    ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k'))) →
  {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite →
  (∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0) →
  (∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) →
  (∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i) →
  ∀ j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u F j), ∃ z : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j,
    (Pi.ringHom fun n => 𝔇.s n) u • Pk.a1 𝔇 t u hC ι π hs j x = (Pi.ringHom fun n => 𝔇.s n) (ϖ ^ a) • z

end T
end FiniteSpanClosure
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FiniteSpanClosure

theorem kill_pow {A : Type} [CommRing A] [IsLocalRing A] (X : Type) [AddCommGroup X] [Module A X] [Finite X]
    (ϖ : A) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal A) : ∃ k : ℕ, ∀ v : X, ϖ ^ k • v = 0 := by
  haveI : IsArtinian A X := isArtinian_of_finite
  let R : ℕ → Submodule A X := fun k => LinearMap.range ((ϖ ^ k) • LinearMap.id : X →ₗ[A] X)
  have hR : ∀ k, R (k + 1) ≤ R k := by
    intro k y hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨ϖ • x, ?_⟩
    show (ϖ ^ k) • (ϖ • x) = (ϖ ^ (k + 1)) • x
    rw [pow_succ, mul_smul]
  let f : ℕ →o (Submodule A X)ᵒᵈ := ⟨fun k => OrderDual.toDual (R k), monotone_nat_of_le_succ hR⟩
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes f
  have hk1 : R k = R (k + 1) := hk (k + 1) (Nat.le_succ k)
  have hY : R k ≤ (Ideal.span {ϖ}) • R k := by
    intro y hy
    rw [hk1] at hy
    obtain ⟨x, rfl⟩ := hy
    show (ϖ ^ (k + 1)) • x ∈ _
    rw [pow_succ', mul_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) ⟨x, rfl⟩
  have hfg : (R k).FG := ⟨(Set.toFinite (R k : Set X)).toFinset, by
    rw [Set.Finite.coe_toFinset, Submodule.span_eq]⟩
  have hjac : Ideal.span {ϖ} ≤ (⊥ : Ideal A).jacobson :=
    le_trans ((Ideal.span_singleton_le_iff_mem _).2 hϖ) (IsLocalRing.maximalIdeal_le_jacobson _)
  have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ (R k) hfg hY hjac
  refine ⟨k, fun v => ?_⟩
  have : (ϖ ^ k) • v ∈ R k := ⟨v, rfl⟩
  rw [h0] at this
  exact this

section
variable {A : Type} [CommRing A] [IsLocalRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem kl_kill (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (ϖ : A)
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal A) (W : Pk.OpenStableSubmodule N) : ∃ k : ℕ, ∀ z : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j,
    (Pi.ringHom fun n => 𝔇.s n) (ϖ ^ k) • z.1 W = 0 := by
  haveI := (Pk.finiteQuotientModule N W).fin
  obtain ⟨k, hk⟩ := kill_pow (Pk.finiteQuotientModule N W).X ϖ hϖ
  refine ⟨k, fun z => ?_⟩
  refine Pk.up_kill (U := U) (H := 𝔇.H) _ ?_ (z.1 W)
  filter_upwards [Pk.eventually_kil 𝔇 (Pk.finiteQuotientModule N W)] with n hn
  intro x
  exact Pk.smul_cone_cohomology_eq_zero_of_smul_eq_zero (𝔇.D n _) (𝔇.phi n t u _) (𝔇.s n (ϖ ^ k))
    (fun j v => Pk.d_kill 𝔇 n _ hn (ϖ ^ k) hk j v) j x
end

end FiniteSpanClosure
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FiniteSpanClosure

section
variable {A R : Type} [CommRing A] [CommRing R] (σ : A →+* R)

theorem fg_image [IsNoetherianRing A] {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (b : M →ₗ[R] P) (sQ : Finset P) (hsQ : ∀ x : P, ∃ coef : P → A, x = ∑ y ∈ sQ, σ (coef y) • y) :
    ∃ s0 : Finset M, ∀ y : M, ∃ coef : M → A, b y = ∑ x ∈ s0, σ (coef x) • b x := by
  classical
  letI : Module A P := Module.compHom P σ
  have hsm : ∀ (c : A) (x : P), c • x = σ c • x := fun _ _ => rfl
  haveI : Module.Finite A P := ⟨⟨sQ, by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨coef, hx⟩ := hsQ x
    rw [hx]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [← hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 hy))⟩⟩
  let S : Submodule A P :=
    { carrier := Set.range b
      add_mem' := fun {x y} hx hy => by
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        exact ⟨x' + y', map_add b x' y'⟩
      zero_mem' := ⟨0, map_zero b⟩
      smul_mem' := fun c x hx => by
        obtain ⟨x', rfl⟩ := hx
        exact ⟨σ c • x', by rw [map_smul]; rfl⟩ }
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian S
  let pre : P → M := fun t => if h : ∃ y, b y = t then h.choose else 0
  have hpre : ∀ t ∈ T, b (pre t) = t := by
    intro t ht
    have h : ∃ y, b y = t := by
      have : t ∈ S := hT ▸ Submodule.subset_span (Finset.mem_coe.2 ht)
      exact this
    simp only [pre, dif_pos h]
    exact h.choose_spec
  have hinj : Set.InjOn pre T := by
    intro x hx y hy hxy
    rw [← hpre x hx, ← hpre y hy, hxy]
  refine ⟨T.image pre, fun y => ?_⟩
  have hy : b y ∈ Submodule.span A (T : Set P) := by rw [hT]; exact ⟨y, rfl⟩
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hy
  refine ⟨fun x => f (b x), ?_⟩
  rw [Finset.sum_image hinj, ← hf]
  refine Finset.sum_congr rfl fun t ht => ?_
  show f t • t = σ (f (b (pre t))) • b (pre t)
  rw [hpre t ht]
  rfl

variable {M : Type} [AddCommGroup M] [Module R M]

theorem iter (ϖ : A) (h : ℕ) (s0 : Finset M)
    (hB : ∀ y : M, ∃ (c : M → A) (z : M), σ (ϖ ^ h) • y = ∑ x ∈ s0, σ (c x) • x + σ ϖ • (σ (ϖ ^ h) • z)) :
    ∀ k (y : M), ∃ (c : M → A) (z : M), σ (ϖ ^ h) • y = ∑ x ∈ s0, σ (c x) • x + σ (ϖ ^ k) • (σ (ϖ ^ h) • z) := by
  intro k
  induction k with
  | zero => intro y; exact ⟨0, y, by simp⟩
  | succ k ih =>
    intro y
    obtain ⟨c, z, hz⟩ := ih y
    obtain ⟨c', z', hz'⟩ := hB z
    refine ⟨fun x => c x + ϖ ^ k * c' x, z', ?_⟩
    rw [hz, hz']
    simp only [map_add, map_mul, map_pow, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, pow_succ]
    abel

theorem step {L P : Type} [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
    (a1 : L →ₗ[R] M) (b : M →ₗ[R] P) (hex : LinearMap.range a1 = LinearMap.ker b) (s0 : Finset M)
    (hs0 : ∀ y : M, ∃ coef : M → A, b y = ∑ x ∈ s0, σ (coef x) • b x) (u ϖ : A) (h a : ℕ) (hha : h < a)
    (v : Aˣ) (hu : u = ϖ ^ h * v) (hH : ∀ x' : L, ∃ z : M, σ u • a1 x' = σ (ϖ ^ a) • z) :
    ∀ y : M, ∃ (c : M → A) (z : M), σ (ϖ ^ h) • y = ∑ x ∈ s0, σ (c x) • x + σ ϖ • (σ (ϖ ^ h) • z) := by
  intro y
  obtain ⟨coef, hc⟩ := hs0 y
  have hk : y - ∑ x ∈ s0, σ (coef x) • x ∈ LinearMap.ker b := by
    rw [LinearMap.mem_ker, map_sub, map_sum, hc, sub_eq_zero]
    exact Finset.sum_congr rfl fun x _ => (map_smul b _ x).symm
  rw [← hex] at hk
  obtain ⟨x', hx'⟩ := hk
  obtain ⟨z0, hz0⟩ := hH x'
  obtain ⟨d, rfl⟩ : ∃ d, a = d + h + 1 := ⟨a - h - 1, by omega⟩
  refine ⟨fun x => ϖ ^ h * coef x, σ (↑v⁻¹ * ϖ ^ d) • z0, ?_⟩
  have e1 : σ (ϖ ^ h) • a1 x' = σ (↑v⁻¹ * ϖ ^ (d + h + 1)) • z0 := by
    have : ϖ ^ h = ↑v⁻¹ * u := by rw [hu, mul_comm (ϖ ^ h), ← mul_assoc, Units.inv_mul, one_mul]
    rw [this, map_mul, mul_smul, hz0, smul_smul, ← map_mul]
  have e2 : y = ∑ x ∈ s0, σ (coef x) • x + a1 x' := by rw [hx']; abel
  rw [e2, smul_add, e1, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by rw [smul_smul, ← map_mul]
  · rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
    congr 2
    ring
end

end FiniteSpanClosure
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FiniteSpanClosure

theorem assemble (hQ : T.FcQ) (hCl : T.FiniteSpanClosed) (hH : T.HeckeDivisibility) (hS : Pk.T.Snake) (hE : Pk.T.LimEx)
    (hC : Pk.T.LimCof) : ChangeOfWeight.T.FinCrit := by
  intro A _ _ _ Δ _ Tp _ U 𝔇 t u p hp hfin hcomp hpm hemb hcls hcos N hN j
  obtain ⟨F, Q, ι, π, ϖ, a, h, e, ψ, hses, hQf, hha, he, ⟨v, hu⟩, htor, ⟨w, hpw⟩, hbi, hfs, hoff, hact,
    hcont⟩ := hN
  set σ := (Pi.ringHom fun n => 𝔇.s n) with hσ
  have hϖ : ϖ ∈ IsLocalRing.maximalIdeal A := by
    have h1 : ϖ ^ e ∈ IsLocalRing.maximalIdeal A := by
      have h2 : ϖ ^ e = ((p : ℕ) : A) * ↑w⁻¹ := by rw [hpw, mul_assoc, Units.mul_inv, mul_one]
      rw [h2]
      exact Ideal.mul_mem_right _ _ hpm
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance e h1
  obtain ⟨sQ, hsQ⟩ := hQ A Δ Tp U 𝔇 t u hfin hcomp Q hQf j
  obtain ⟨s0, hs0⟩ := fg_image σ (Pk.b1 𝔇 t u hC ι π hses j) sQ hsQ
  have hex := ((Pk.finiteSlope_limit_exact 𝔇 t u hS hE hC ι π hses).2 j).1
  have hB := step σ (Pk.a1 𝔇 t u hC ι π hses j) (Pk.b1 𝔇 t u hC ι π hses j) hex s0 hs0 u ϖ h a hha v hu
    (hH A Δ Tp U 𝔇 t u hemb hcls hcos hC N F Q ι π hses ϖ a ψ htor hbi hfs hoff hact hcont j)
  have hI := iter σ ϖ h s0 hB
  refine ⟨s0, h, fun y => ?_⟩
  obtain ⟨coef, hcoef⟩ := hCl A Δ Tp U 𝔇 t u hfin hcomp N j s0 (σ (ϖ ^ h) • y) fun W => by
    obtain ⟨k, hk⟩ := kl_kill 𝔇 t u N j ϖ hϖ W
    obtain ⟨c, z, hz⟩ := hI k y
    refine ⟨c, ?_⟩
    have e2 := congrArg (fun q : (Pk.finiteSlopeSystem 𝔇 t u N j).lim => q.1 W) hz
    have hk2 := hk (σ (ϖ ^ h) • z)
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply] at e2 hk2
    rw [← hσ] at hk2
    exact e2.trans (add_eq_left.mpr hk2)
  refine ⟨fun x => ϖ ^ ((e - 1) * h) * ↑w ^ h * coef x, ?_⟩
  have hph : ((p : ℕ) : A) ^ h = (ϖ ^ ((e - 1) * h) * ↑w ^ h) * ϖ ^ h := by
    rw [hpw, mul_pow, ← pow_mul]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [Pk.natCast_pow_eq_pi 𝔇 p h]
  show σ (((p : ℕ) : A) ^ h) • y = _
  rw [hph, map_mul, mul_smul, hcoef]
  exact Finset.smul_sum.trans (Finset.sum_congr rfl fun x _ =>
    (smul_smul _ _ x).trans (congrArg (fun r : (∀ n, 𝔇.H n) => r • x) (map_mul σ _ _).symm))

end FiniteSpanClosure
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FiniteSpanClosure
open CategoryTheory

theorem konig {X : ℕ → Type} [∀ i, Finite (X i)] (r : ∀ i, X (i + 1) → X i) (hne : ∀ i, Nonempty (X i)) :
    ∃ c : ∀ i, X i, ∀ i, r i (c (i + 1)) = c i := by
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (C := Type) (X := X) fun n => TypeCat.ofHom (r n)
  haveI : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => (inferInstance : Finite (X j.unop))
  haveI : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => hne j.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun i => s (Opposite.op i), fun i => ?_⟩
  have h1 := hs (homOfLE (Nat.le_add_right i 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h1
  exact h1

theorem kill_ideal {A : Type} [CommRing A] [IsLocalRing A] (X : Type) [AddCommGroup X] [Module A X] [Finite X]
    (I : Ideal A) (hI : I ≤ IsLocalRing.maximalIdeal A) : ∃ k : ℕ, ∀ r ∈ I ^ k, ∀ v : X, r • v = 0 := by
  haveI : IsArtinian A X := isArtinian_of_finite
  let R : ℕ → Submodule A X := fun k => I ^ k • ⊤
  have hR : ∀ k, R (k + 1) ≤ R k := fun k => by
    show I ^ (k + 1) • ⊤ ≤ I ^ k • ⊤
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ k))
  let f : ℕ →o (Submodule A X)ᵒᵈ := ⟨fun k => OrderDual.toDual (R k), monotone_nat_of_le_succ hR⟩
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes f
  have hk1 : R k = R (k + 1) := hk (k + 1) (Nat.le_succ k)
  have hY : R k ≤ I • R k := by
    conv_lhs => rw [hk1]
    show I ^ (k + 1) • ⊤ ≤ I • (I ^ k • ⊤)
    rw [pow_succ', Submodule.mul_smul]
  have hfg : (R k).FG := ⟨(Set.toFinite (R k : Set X)).toFinset, by
    rw [Set.Finite.coe_toFinset, Submodule.span_eq]⟩
  have hjac : I ≤ (⊥ : Ideal A).jacobson := le_trans hI (IsLocalRing.maximalIdeal_le_jacobson _)
  have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ (R k) hfg hY hjac
  refine ⟨k, fun r hr v => ?_⟩
  have : r • v ∈ R k := Submodule.smul_mem_smul hr Submodule.mem_top
  rw [h0] at this
  exact this

section
variable {A : Type} [CommRing A] [IsLocalRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem maximalIdeal_pow_smul_limit_component_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (W : Pk.OpenStableSubmodule N) :
    ∃ k : ℕ, ∀ r ∈ IsLocalRing.maximalIdeal A ^ k, ∀ z : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j,
    (Pi.ringHom fun n => 𝔇.s n) r • z.1 W = 0 := by
  haveI := (Pk.finiteQuotientModule N W).fin
  obtain ⟨k, hk⟩ := kill_ideal (A := A) (Pk.finiteQuotientModule N W).X (IsLocalRing.maximalIdeal A) le_rfl
  refine ⟨k, fun r hr z => ?_⟩
  refine Pk.up_kill (U := U) (H := 𝔇.H) _ ?_ (z.1 W)
  filter_upwards [Pk.eventually_kil 𝔇 (Pk.finiteQuotientModule N W)] with n hn
  intro x
  exact Pk.smul_cone_cohomology_eq_zero_of_smul_eq_zero (𝔇.D n _) (𝔇.phi n t u _) (𝔇.s n r)
    (fun j v => Pk.d_kill 𝔇 n _ hn r (hk r hr) j v) j x
end

end FiniteSpanClosure
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FiniteSpanClosure

theorem finiteSpanClosed_holds : T.FiniteSpanClosed := by
  intro A _ _ _ Δ _ Tp _ U 𝔇 t u hfin hcomp N j s x hx
  classical
  set σ := (Pi.ringHom fun n => 𝔇.s n) with hσ
  set m := IsLocalRing.maximalIdeal A with hm
  choose kk hkk using fun i => maximalIdeal_pow_smul_limit_component_eq_zero 𝔇 t u N j (Pk.filtrationOpen N i)
  let K : ℕ → ℕ := fun i => ∑ l ∈ Finset.range (i + 1), kk l + i
  have hKs : ∀ i, K i ≤ K (i + 1) := fun i => by
    simp only [K, Finset.sum_range_succ _ (i + 1)]
    omega
  have hKm : Monotone K := monotone_nat_of_le_succ hKs
  have hKk : ∀ i, kk i ≤ K i := fun i =>
    le_trans (Finset.single_le_sum (fun l _ => Nat.zero_le (kk l)) (Finset.self_mem_range_succ i))
      (Nat.le_add_right _ _)
  have hKi : ∀ i, i ≤ K i := fun i => Nat.le_add_left _ _
  have htr : ∀ (z : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j) {W W' : Pk.OpenStableSubmodule N} (h : W ≤ W'),
      Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom N h) j (z.1 W) = z.1 W' := fun z W W' h => z.2 W W' h
  have hcomb : ∀ {W W' : Pk.OpenStableSubmodule N} (h : W ≤ W') (coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j → A),
      x.1 W = ∑ y ∈ s, σ (coef y) • y.1 W → x.1 W' = ∑ y ∈ s, σ (coef y) • y.1 W' := by
    intro W W' h coef e
    rw [← htr x h, e, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, htr y h]
  have hle : ∀ i, Pk.filtrationOpen N (i + 1) ≤ Pk.filtrationOpen N i := fun i => N.anti (Nat.le_succ i)
  let X : ℕ → Type := fun i => {c : {y // y ∈ s} → A ⧸ m ^ K i //
    ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j → A, (∀ y : {y // y ∈ s}, Ideal.Quotient.mk _ (coef y.1) = c y) ∧
      x.1 (Pk.filtrationOpen N i) = ∑ y ∈ s, σ (coef y) • y.1 (Pk.filtrationOpen N i)}
  haveI hXf : ∀ i, Finite (X i) := fun i => by
    haveI : Finite (A ⧸ m ^ K i) := Ideal.finite_quotient_pow (IsNoetherian.noetherian m) _
    exact Subtype.finite
  have hXn : ∀ i, Nonempty (X i) := fun i => by
    obtain ⟨coef, e⟩ := hx (Pk.filtrationOpen N i)
    exact ⟨⟨fun y => Ideal.Quotient.mk _ (coef y), coef, fun y => rfl, e⟩⟩
  have hpl : ∀ i, m ^ K (i + 1) ≤ m ^ K i := fun i => Ideal.pow_le_pow_right (hKs i)
  let r : ∀ i, X (i + 1) → X i := fun i c => ⟨fun y => Ideal.Quotient.factor (hpl i) (c.1 y), by
    obtain ⟨coef, h1, h2⟩ := c.2
    exact ⟨coef, fun y => by
      show _ = Ideal.Quotient.factor (hpl i) (c.1 y)
      rw [← h1 y, Ideal.Quotient.factor_mk], hcomb (hle i) coef h2⟩⟩
  obtain ⟨c, hc⟩ := konig r hXn
  choose g hg1 hg2 using fun i => (c i).2
  have hstep : ∀ i y, y ∈ s → g (i + 1) y - g i y ∈ m ^ K i := by
    intro i y hy
    rw [← Ideal.Quotient.eq]
    have e1 := hg1 i ⟨y, hy⟩
    have e2 := hg1 (i + 1) ⟨y, hy⟩
    have e3 := congrArg (fun q => q.1 ⟨y, hy⟩) (hc i)
    simp only [r] at e3
    rw [e1, ← e3, ← e2, Ideal.Quotient.factor_mk]
  have htel : ∀ i d y, y ∈ s → g (i + d) y - g i y ∈ m ^ K i := by
    intro i d y hy
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (i + d) y hy
      have h2 : m ^ K (i + d) ≤ m ^ K i := Ideal.pow_le_pow_right (hKm (Nat.le_add_right i d))
      have : g (i + (d + 1)) y - g i y = (g (i + d + 1) y - g (i + d) y) + (g (i + d) y - g i y) := by
        rw [← add_assoc]; ring
      rw [this]
      exact Ideal.add_mem _ (h2 h1) ih
  have hL : ∀ y, y ∈ s → ∃ L : A, ∀ i, L - g i y ∈ m ^ K i := by
    intro y hy
    obtain ⟨L, hL⟩ := hcomp.toIsPrecomplete.prec (f := fun i => g i y) (fun {a b} hab => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub, Ideal.neg_mem_iff]
      exact Ideal.pow_le_pow_right (hKi a) (htel a d y hy))
    refine ⟨L, fun i => ?_⟩
    have h1 := hL (K i)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 := htel i (K i - i) y hy
    rw [Nat.add_sub_cancel' (hKi i)] at h2
    have : L - g i y = (g (K i) y - g i y) - (g (K i) y - L) := by ring
    rw [this]
    exact Ideal.sub_mem _ h2 h1
  let L : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j → A := fun y => if hy : y ∈ s then (hL y hy).choose else 0
  have hLi : ∀ i, x.1 (Pk.filtrationOpen N i) = ∑ y ∈ s, σ (L y) • y.1 (Pk.filtrationOpen N i) := by
    intro i
    rw [hg2 i]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hd : L y - g i y ∈ m ^ kk i := by
      have : L y = (hL y hy).choose := by simp only [L, dif_pos hy]
      rw [this]
      exact Ideal.pow_le_pow_right (hKk i) ((hL y hy).choose_spec i)
    have h0 := hkk i _ hd y
    rw [map_sub, sub_smul, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨L, Subtype.ext (funext fun W => ?_)⟩
  obtain ⟨i, hi⟩ := W.2.1
  have hiW : Pk.filtrationOpen N i ≤ W := hi
  rw [hcomb hiW L (hLi i)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]

end FiniteSpanClosure
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] [IsLocalRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)

theorem maximalIdeal_pow_smul_finiteSlopeUltraproduct_eq_zero (a : FiniteCoefficientModule A Δ) (j : ℕ) : ∃ N, ∀ b ∈ maximalIdeal A ^ N, ∀ v : 𝔇.FiniteSlopeUltraproduct t u a j,
    (Pi.ringHom fun n => 𝔇.s n) b • v = 0 := by
  letI : Module A (𝔇.FiniteSlopeUltraproduct t u a j) := Module.compHom _ (Pi.ringHom fun n => 𝔇.s n)
  haveI := Pk.finite_finiteSlopeUltraproduct 𝔇 t u a j
  exact kill_pow

theorem nakayama_exists_eq_sum_smul_sysK_lim [IsAdicComplete (maximalIdeal A) A] (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (x : A) (hx : x ∈ maximalIdeal A)
    (S : Finset (Pk.finiteSlopeSystem 𝔇 t u N j).lim)
    (h : ∀ y : (Pk.finiteSlopeSystem 𝔇 t u N j).lim, ∃ c : (Pk.finiteSlopeSystem 𝔇 t u N j).lim → A, ∃ y' : (Pk.finiteSlopeSystem 𝔇 t u N j).lim,
      y = ∑ z ∈ S, (Pi.ringHom fun n => 𝔇.s n) (c z) • z + (Pi.ringHom fun n => 𝔇.s n) x • y') :
    ∀ y, ∃ c : (Pk.finiteSlopeSystem 𝔇 t u N j).lim → A, y = ∑ z ∈ S, (Pi.ringHom fun n => 𝔇.s n) (c z) • z :=
  nakayama_exists_eq_sum_smul (Pi.ringHom fun n => 𝔇.s n) (fun W => (Pk.finiteSlopeSystem 𝔇 t u N j).X W) (fun W => (Pk.finiteSlopeSystem 𝔇 t u N j).ev W)
    (fun y hy => Subtype.ext (funext hy)) (fun W => maximalIdeal_pow_smul_finiteSlopeUltraproduct_eq_zero 𝔇 t u (Pk.finiteQuotientModule N W) j) x hx S h

theorem kl_fin0 (N : ProfiniteCoefficientModule A Δ) (hN : N.F 1 = ⊥) (j : ℕ) :
    FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.finiteSlopeSystem 𝔇 t u N j).lim := by
  haveI : Finite ((Pk.finiteSlopeSystem 𝔇 t u N j).X (Pk.filtrationOpen N 1)) := Pk.finite_finiteSlopeUltraproduct 𝔇 t u (Pk.finiteQuotientModule N (Pk.filtrationOpen N 1)) j
  have hinj : Function.Injective (fun y : (Pk.finiteSlopeSystem 𝔇 t u N j).lim => y.1 (Pk.filtrationOpen N 1)) := by
    intro y y' hyy
    refine Subtype.ext (funext fun W => ?_)
    have hle : Pk.filtrationOpen N 1 ≤ W := by
      show N.F 1 ≤ W.1
      rw [hN]; exact bot_le
    rw [← y.2 _ _ hle, ← y'.2 _ _ hle]
    exact congrArg _ hyy
  haveI : Finite (Pk.finiteSlopeSystem 𝔇 t u N j).lim := Finite.of_injective _ hinj
  exact fg_finite _

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]
  [IsAdicComplete (maximalIdeal A) A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)

set_option maxHeartbeats 1000000 in
theorem kl_step (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) {M : Type} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (act : Δ →* Module.End A M) (x : A) (hx : x ∈ maximalIdeal A) (j : ℕ)
    (hQ : FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ (M ⧸ xRng x) (qAct act x)) j).lim)
    (hZ : FinGenA (Pi.ringHom fun n => 𝔇.s n)
      (Pk.finiteSlopeSystem 𝔇 t u (kernelProfiniteModule act (kAct act x) (smulOntoRange x) (hPhi1 act x)) (j + 1)).lim) :
    FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim := by
  haveI : DecidableEq (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim := Classical.decEq _
  have L1 := Pk.finiteSlope_limit_exact 𝔇 t u hS hE hC _ _ (shortExact_ker_phi act x)
  have L2 := Pk.finiteSlope_limit_exact 𝔇 t u hS hE hC _ _ (shortExact_ker_mkQ act x)
  obtain ⟨T, hT⟩ := fg_range (Pi.ringHom fun n => 𝔇.s n) (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j) hQ
  obtain ⟨T', hT'⟩ := fg_range (Pi.ringHom fun n => 𝔇.s n) (Pk.c1 𝔇 t u hS hC _ _ (shortExact_ker_phi act x) j) hZ
  refine ⟨T ∪ T'.image (fun z => Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j z),
    nakayama_exists_eq_sum_smul_sysK_lim 𝔇 t u (adicProfiniteModule₂ M act) j x hx _ fun y => ?_⟩
  have key : ∃ (α : (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim → A)
      (β : (Pk.finiteSlopeSystem 𝔇 t u (kernelProfiniteModule act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x)) j).lim → A)
      (v : (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim),
      y - (Pi.ringHom fun n => 𝔇.s n) x • v = ∑ z ∈ T, (Pi.ringHom fun n => 𝔇.s n) (α z) • z +
        ∑ z ∈ T', (Pi.ringHom fun n => 𝔇.s n) (β z) • Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j z := by
    obtain ⟨α, hα⟩ := hT y
    have h0 := sum_map (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j) T (fun z => (Pi.ringHom fun n => 𝔇.s n) (α z))
      (fun z => z) (fun z => Pk.b1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j z) (fun _ _ => rfl)
    have h1 := h0.trans hα.symm
    obtain ⟨w, hw⟩ := ex_lift (Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j) (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j)
      (L2.2 j).1 y (∑ z ∈ T, (Pi.ringHom fun n => 𝔇.s n) (α z) • z) h1
    obtain ⟨β, hβ⟩ := hT' w
    have h2 := sum_map (Pk.c1 𝔇 t u hS hC _ _ (shortExact_ker_phi act x) j) T' (fun z => (Pi.ringHom fun n => 𝔇.s n) (β z))
      (fun z => z) (fun z => Pk.c1 𝔇 t u hS hC _ _ (shortExact_ker_phi act x) j z) (fun _ _ => rfl)
    have h3 := h2.trans hβ.symm
    obtain ⟨v, hv⟩ := ex_lift (Pk.b1 𝔇 t u hC _ _ (shortExact_ker_phi act x) j) (Pk.c1 𝔇 t u hS hC _ _ (shortExact_ker_phi act x) j)
      (L1.2 j).2.1 w (∑ z ∈ T', (Pi.ringHom fun n => 𝔇.s n) (β z) • z) h3
    have h4 := nat_x act x 𝔇 t u hC j v
    have h5 := combine (Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j) y _ v w _ T' (fun z => (Pi.ringHom fun n => 𝔇.s n) (β z))
      (fun z => z) ((Pi.ringHom fun n => 𝔇.s n) x) hw hv h4
    exact ⟨α, β, v, h5⟩
  obtain ⟨α, β, v, e⟩ := key
  obtain ⟨f, hf⟩ := span_repr (Pi.ringHom fun n => 𝔇.s n) (T ∪ T'.image (fun z => Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j z))
    T T' (fun z => Pk.a1 𝔇 t u hC _ _ (shortExact_ker_mkQ act x) j z) α β (fun z hz => Finset.mem_union_left _ hz)
    (fun z hz => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  exact ⟨f, v, (sub_eq_iff_eq_add.mp e).trans (congrArg (· + _) hf.symm)⟩

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open IsLocalRing

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]
  [IsAdicComplete (maximalIdeal A) A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)

theorem adicProfiniteModule₂_bot {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] (act : Δ →* Module.End A M)
    (s : Finset A) (hs : Submodule.span A (s : Set A) = maximalIdeal A) (hk : ∀ y ∈ s, ∀ v : M, y • v = 0) :
    (adicProfiniteModule₂ M act).F 1 = ⊥ := by
  have hm : ∀ a ∈ maximalIdeal A, ∀ v : M, a • v = 0 := by
    intro a ha
    rw [← hs] at ha
    induction ha using Submodule.span_induction with
    | mem y hy => exact hk y hy
    | zero => intro v; rw [zero_smul]
    | add a b _ _ iha ihb => intro v; rw [add_smul, iha, ihb, add_zero]
    | smul r a _ ih => intro v; rw [smul_eq_mul, mul_smul, ih, smul_zero]
  show (maximalIdeal A ^ 1 • ⊤ : Submodule A M) = ⊥
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr n _ => ?_)
  rw [pow_one] at hr
  exact (Submodule.mem_bot A).mpr (hm r hr n)

theorem kl_fg (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) : ∀ d j : ℕ, 𝔇.TopDegree + 2 ≤ j + d →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (act : Δ →* Module.End A M),
    FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (maximalIdeal A)
  intro d
  induction d with
  | zero =>
    intro j hj M _ _ _ act
    haveI : Subsingleton (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim := Pk.lim_top 𝔇 t u _ j (by omega)
    exact fg_finite _
  | succ d ih =>
    intro j hj
    have key : ∀ T : Finset A, T ⊆ s → ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
        (act : Δ →* Module.End A M), (∀ y ∈ s \ T, ∀ v : M, y • v = 0) →
        FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.finiteSlopeSystem 𝔇 t u (adicProfiniteModule₂ M act) j).lim := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ M _ _ _ act hk
        exact kl_fin0 𝔇 t u _ (adicProfiniteModule₂_bot act s hs fun y hy => hk y (by simpa using hy)) j
      | insert a T haT ihT =>
        intro hsub M _ _ _ act hk
        have has : a ∈ s := hsub (Finset.mem_insert_self a T)
        have hx : a ∈ maximalIdeal A := hs ▸ Submodule.subset_span has
        refine kl_step 𝔇 t u hS hE hC act a hx j ?_ ?_
        · refine ihT (fun y hy => hsub (Finset.mem_insert_of_mem hy)) (M ⧸ xRng (M := M) a) (qAct act a) ?_
          intro y hy v
          induction v using Submodule.Quotient.induction_on with
          | H v =>
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            by_cases hya : y = a
            · subst hya; exact ⟨v, rfl⟩
            · have : y ∈ s \ insert a T := by
                rw [Finset.mem_sdiff] at hy ⊢
                exact ⟨hy.1, fun h => (Finset.mem_insert.mp h).elim hya hy.2⟩
              rw [hk y this v]; exact Submodule.zero_mem _
        · exact ih (j + 1) (by omega) _ _
    intro M _ _ _ act
    exact key s le_rfl M act (fun y hy => by simp at hy)

end
end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem finiteSlopeLimitFinite_of_snake (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) : FiniteSpanClosure.T.FcQ := by
  intro A _ _ _ Δ _ Tp _ U 𝔇 t u hfin hcomp Q hQ j
  haveI := hfin
  haveI := hcomp
  haveI := hQ
  have h1 := AdicFiniteQuotient.kl_fg 𝔇 t u hS hE hC (𝔇.TopDegree + 2) j (by omega) (Q.X ⧸ ⨅ i, Q.F i)
    (AdicFiniteQuotient.quoAct Q.act _ (fun δ v hv => (Submodule.mem_iInf _).mpr fun i =>
      Q.stab i δ v ((Submodule.mem_iInf _).mp hv i)))
  have h2 := AdicFiniteQuotient.fg_equiv _ (LinearEquiv.ofBijective _ (AdicFiniteQuotient.kl_bij 𝔇 t u hS hE hC Q j)).symm h1
  exact h2

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdicFiniteQuotient

open Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U)

abbrev FiniteCohomologyUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : Type := UPr U 𝔇.H (fun n => (𝔇.D n a).H j)

theorem hn0_smul (n : ℕ) (a : FiniteCoefficientModule A Δ) (y : A) (ha : killedAtLevel 𝔇 a n) (j : ℕ) (x : (𝔇.D n a).H j) :
    (𝔇.map n (FiniteCoefficientModule.smulHom₂ a y)).hmap j x = 𝔇.s n y • x := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  rw [CochainCone.hmap_cocycleClass]
  have : 𝔇.s n y • CochainCone.cocycleClass _ j v hv = CochainCone.cocycleClass _ j (𝔇.s n y • v) (by rw [map_smul, hv, smul_zero]) := rfl
  rw [this]
  exact cohomologyClass_congr₃ j _ _ (𝔇.map_smul n a y j v ha)

theorem plainUltraproductMap_comp {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) (x : FiniteCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 (g.comp f) j x = plainUltraproductMap 𝔇 g j (plainUltraproductMap 𝔇 f j x) := by
  unfold plainUltraproductMap
  rw [upMap_comp]
  refine upMap_congr _ _ ?_ x
  filter_upwards [eventually_kil 𝔇 a, eventually_kil 𝔇 b, eventually_kil 𝔇 c] with n ha hb hc
  exact fun v => hmap_eq_comp_of_f_eq _ _ _ j (fun w => 𝔇.map_comp n f g j w ha hb hc) v

theorem plainUltraproductMap_id {a : FiniteCoefficientModule A Δ} (e : FiniteCoefficientModule.Hom a a) (he : ∀ v, e.1 v = v) (j : ℕ) (x : FiniteCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 e j x = x := by
  refine upMap_id _ ?_ x
  filter_upwards [eventually_kil 𝔇 a] with n ha
  have h1 : e = FiniteCoefficientModule.smulHom₂ a 1 := Subtype.ext (LinearMap.ext fun v => by
    rw [he]; simp [FiniteCoefficientModule.smulHom₂])
  refine fun v => hmap_eq_self_of_f_eq _ j (fun w => ?_) v
  rw [h1, 𝔇.map_smul n a 1 j w ha, map_one, one_smul]

theorem plainUltraproductMap_smul (a : FiniteCoefficientModule A Δ) (y : A) (j : ℕ) (x : FiniteCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 (FiniteCoefficientModule.smulHom₂ a y) j x = (fun n => 𝔇.s n y) • x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    unfold plainUltraproductMap
    rw [upMap_mk, ← Submodule.Quotient.mk_smul, up_mk_eq]
    filter_upwards [eventually_kil 𝔇 a] with n ha
    exact hn0_smul 𝔇 n a y ha j (x n)

def finiteCohomologySystem (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : ModuleInverseSystem (∀ n, 𝔇.H n) (OpenStableSubmodule M) where
  X W := FiniteCohomologyUltraproduct 𝔇 (finiteQuotientModule M W) j
  m W W' h := plainUltraproductMap 𝔇 (qHom M h) j
  m_id W v := plainUltraproductMap_id 𝔇 _ (fun v => by
    induction v using Submodule.Quotient.induction_on; rfl) j v
  m_comp W W' W'' h1 h2 v := by
    have : (qHom M h2).comp (qHom M h1) = qHom M (h1.trans h2) := Subtype.ext (LinearMap.ext fun v => by
      induction v using Submodule.Quotient.induction_on; rfl)
    rw [← plainUltraproductMap_comp, this]

theorem finite_finiteCohomologyUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : Finite (FiniteCohomologyUltraproduct 𝔇 a j) := by
  obtain ⟨c, hc⟩ := 𝔇.bnd a
  exact up_fin (c j) (by filter_upwards [hc] with n hn; exact hn j)

theorem subsingleton_finiteCohomologySystem_lim (Q : ProfiniteCoefficientModule A Δ) (j : ℕ) (hj : 𝔇.TopDegree + 1 ≤ j) : Subsingleton (finiteCohomologySystem 𝔇 Q j).lim := by
  have h : ∀ a : FiniteCoefficientModule A Δ, Subsingleton (FiniteCohomologyUltraproduct 𝔇 a j) := fun a => by
    apply up_sub
    filter_upwards [eventually_kil 𝔇 a] with n ha
    exact 𝔇.top n a j ha (by omega)
  refine ⟨fun x y => Subtype.ext (funext fun W => ?_)⟩
  haveI := h (finiteQuotientModule Q W)
  exact Subsingleton.elim (α := FiniteCohomologyUltraproduct 𝔇 (finiteQuotientModule Q W) j) _ _

def kδ0 (hS : T.Snake) (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) :
    (𝔇.D n c).H j →ₗ[𝔇.H n] (𝔇.D n a).H (j + 1) :=
  (Classical.choose (hS (𝔇.H n))) (𝔇.map n f) (𝔇.map n g) j

theorem map_f_comm_of_killed (n : ℕ) {a b a' b' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b')
    (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (H : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v))
    (ha : killedAtLevel 𝔇 a n) (hb : killedAtLevel 𝔇 b n) (ha' : killedAtLevel 𝔇 a' n) (hb' : killedAtLevel 𝔇 b' n) :
    ∀ j x, (𝔇.map n h₂).f j ((𝔇.map n f).f j x) = (𝔇.map n f').f j ((𝔇.map n h₁).f j x) := by
  have HH : h₂.comp f = f'.comp h₁ := Subtype.ext (LinearMap.ext H)
  intro j x
  rw [← 𝔇.map_comp n f h₂ j x ha hb hb', HH, 𝔇.map_comp n h₁ f' j x ha ha' hb']

def ultraproductConnectingMap (hS : T.Snake) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (j : ℕ) :
    FiniteCohomologyUltraproduct 𝔇 c j →ₗ[∀ n, 𝔇.H n] FiniteCohomologyUltraproduct 𝔇 a (j + 1) :=
  Pk.upMap U fun n => kδ0 𝔇 hS n f g j

theorem finiteCohomologyUltraproduct_long_exact (hS : T.Snake) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (hfg : FiniteCoefficientModule.IsShortExact₂ f g) :
    Function.Injective (plainUltraproductMap 𝔇 f 0) ∧ ∀ j,
      LinearMap.range (plainUltraproductMap 𝔇 f j) = LinearMap.ker (plainUltraproductMap 𝔇 g j) ∧
      LinearMap.range (plainUltraproductMap 𝔇 g j) = LinearMap.ker (ultraproductConnectingMap 𝔇 hS f g j) ∧
      LinearMap.range (ultraproductConnectingMap 𝔇 hS f g j) = LinearMap.ker (plainUltraproductMap 𝔇 f (j + 1)) := by
  have E : ∀ᶠ n in (U : Filter ℕ), _ := (eventually_kil 𝔇 a).and ((eventually_kil 𝔇 b).and (eventually_kil 𝔇 c))
  have L : ∀ᶠ n in (U : Filter ℕ), _ := E.mono fun n h =>
    (Classical.choose_spec (hS (𝔇.H n))).1 _ _ _ (𝔇.map n f) (𝔇.map n g) (𝔇.exact n f g h.1 h.2.1 h.2.2 hfg)
  refine ⟨up_inj _ (L.mono fun n h => h.1), fun j => ⟨?_, ?_, ?_⟩⟩
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).1)
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).2.1)
  · exact up_exact _ _ (L.mono fun n h => (h.2 j).2.2)

theorem finiteCohomologyUltraproduct_connecting_naturality (hS : T.Snake) {a b c a' b' c' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (f' : FiniteCoefficientModule.Hom a' b') (g' : FiniteCoefficientModule.Hom b' c') (h₁ : FiniteCoefficientModule.Hom a a') (h₂ : FiniteCoefficientModule.Hom b b') (h₃ : FiniteCoefficientModule.Hom c c')
    (hfg : FiniteCoefficientModule.IsShortExact₂ f g) (hfg' : FiniteCoefficientModule.IsShortExact₂ f' g')
    (H₁ : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (H₂ : ∀ v, h₃.1 (g.1 v) = g'.1 (h₂.1 v)) (j : ℕ)
    (v : FiniteCohomologyUltraproduct 𝔇 c j) :
    ultraproductConnectingMap 𝔇 hS f' g' j (plainUltraproductMap 𝔇 h₃ j v) = plainUltraproductMap 𝔇 h₁ (j + 1) (ultraproductConnectingMap 𝔇 hS f g j v) := by
  unfold ultraproductConnectingMap plainUltraproductMap
  rw [upMap_comp, upMap_comp]
  refine upMap_congr _ _ ?_ v
  filter_upwards [eventually_kil 𝔇 a, eventually_kil 𝔇 b, eventually_kil 𝔇 c, eventually_kil 𝔇 a', eventually_kil 𝔇 b', eventually_kil 𝔇 c']
    with n ha hb hc ha' hb' hc'
  exact fun w => (Classical.choose_spec (hS (𝔇.H n))).2 _ _ _ _ _ _ (𝔇.map n f) (𝔇.map n g) (𝔇.map n f')
    (𝔇.map n g') (𝔇.map n h₁) (𝔇.map n h₂) (𝔇.map n h₃)
    (𝔇.exact n f g ha hb hc hfg) (𝔇.exact n f' g' ha' hb' hc' hfg')
    (map_f_comm_of_killed 𝔇 n f f' h₁ h₂ H₁ ha hb ha' hb') (map_f_comm_of_killed 𝔇 n g g' h₂ h₃ H₂ hb hc hb' hc') j w

theorem finiteCohomologyUltraproduct_map_comm {a b a' b' : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b') (h₁ : FiniteCoefficientModule.Hom a a')
    (h₂ : FiniteCoefficientModule.Hom b b') (H : ∀ v, h₂.1 (f.1 v) = f'.1 (h₁.1 v)) (j : ℕ) (v : FiniteCohomologyUltraproduct 𝔇 a j) :
    plainUltraproductMap 𝔇 h₂ j (plainUltraproductMap 𝔇 f j v) = plainUltraproductMap 𝔇 f' j (plainUltraproductMap 𝔇 h₁ j v) := by
  rw [← plainUltraproductMap_comp, ← plainUltraproductMap_comp]
  have HH : h₂.comp f = f'.comp h₁ := Subtype.ext (LinearMap.ext H)
  rw [HH]
end

end AdicFiniteQuotient
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalizedLimitAnnihilation

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U)

theorem smulHom_quotient_eq_smulHom_zero (M : ProfiniteCoefficientModule A Δ) (W : Pk.OpenStableSubmodule M) (x : A) (hx : ∀ v : M.X, x • v = 0) :
    FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) x = FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) 0 := by
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    show x • (Submodule.Quotient.mk v : M.X ⧸ W.1) = (0 : A) • (Submodule.Quotient.mk v : M.X ⧸ W.1)
    rw [zero_smul, ← Submodule.Quotient.mk_smul, hx v, Submodule.Quotient.mk_zero]

theorem smul_plainUltraproduct_quotient_eq_zero (M : ProfiniteCoefficientModule A Δ) (W : Pk.OpenStableSubmodule M) (x : A) (hx : ∀ v : M.X, x • v = 0) (j : ℕ)
    (z : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule M W) j) : (fun n => 𝔇.s n x) • z = 0 := by
  rw [← Pk.plainUltraproductMap_smul, smulHom_quotient_eq_smulHom_zero M W x hx, Pk.plainUltraproductMap_smul]
  have : (fun n => 𝔇.s n (0 : A)) = 0 := funext fun n => map_zero _
  rw [this, zero_smul]

theorem smul_plainCohomologyLimit_eq_zero (M : ProfiniteCoefficientModule A Δ) (x : A) (hx : ∀ v : M.X, x • v = 0) (j : ℕ) (z : Pk.PlainCohomologyLimit 𝔇 M j) :
    (fun n => 𝔇.s n x) • z = 0 := by
  refine Subtype.ext (funext fun W => ?_)
  show (fun n => 𝔇.s n x) • z.1 W = 0
  exact smul_plainUltraproduct_quotient_eq_zero 𝔇 M W x hx j (z.1 W)

theorem smul_localized_plainCohomologyLimit_eq_zero (p : ℕ) (M : ProfiniteCoefficientModule A Δ) (x : A) (hx : ∀ v : M.X, x • v = 0) (j : ℕ)
    (z : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j)) :
    𝔇.alg p x • z = 0 := by
  have h1 : 𝔇.alg p x = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) := rfl
  rw [h1, algebraMap_smul]
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.smul'_mk, smul_plainCohomologyLimit_eq_zero 𝔇 M x hx j m, LocalizedModule.zero_mk]

theorem k0_kill (p : ℕ) (M : ProfiniteCoefficientModule A Δ) (x : A) (hx : ∀ v : M.X, x • v = 0) (j : ℕ) (K : Type)
    [AddCommGroup K] [Module (𝔇.Tr p) K]
    (e : K ≃ₗ[𝔇.Tr p] LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j)) (v : K) :
    𝔇.alg p x • v = 0 := by
  apply e.injective
  rw [map_smul, smul_localized_plainCohomologyLimit_eq_zero 𝔇 p M x hx j, map_zero]
end

end LocalizedLimitAnnihilation
end ChangeOfWeight
end
end
