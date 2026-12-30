import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight
namespace T
def PathPropagationExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b c N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (J : Ideal R₀.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ₀ : OPt R) (y₁ : OPt R₀) (a₀ a₁ : OPt A) (𝔮 : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 4 * b + 4 ≤ c → c ≤ N → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₀ r - a₀ a ∈ spanAlgebraMapPow ϖ c (OE E)) →
  TanLe J d (ξ₀.comp f) → Chain ϖ c N J d (j.comp (x.comp f)) (ξ₀.comp f, a₀) (y₁, a₁) →
  𝔮.IsPrime → J.map f ≤ 𝔮 → 𝔮 ≤ RingHom.ker ξ₀ → (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮 →
  ∃ ξ₁ : OPt R, ξ₁.comp f = y₁ ∧ 𝔮 ≤ RingHom.ker ξ₁ ∧
    ∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₁ r - a₁ a ∈ spanAlgebraMapPow ϖ (c - b) (OE E)
def BigPrimeUniqueness : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b c N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (J : Ideal R₀.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ : OPt R) (a : OPt A) (𝔮 𝔮' : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 3 * b + 3 ≤ c → c ≤ N → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a', Ideal.Quotient.mk _ a' = j (x r) → ξ r - a a' ∈ spanAlgebraMapPow ϖ c (OE E)) → TanLe J d (ξ.comp f) →
  𝔮.IsPrime → 𝔮'.IsPrime → J.map f ≤ 𝔮 → J.map f ≤ 𝔮' → 𝔮 ≤ RingHom.ker ξ → 𝔮' ≤ RingHom.ker ξ →
  (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮 → (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮' → 𝔮 = 𝔮'
def PrimeDimensionBound₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b c N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (J : Ideal R₀.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ : OPt R) (a : OPt A) (𝔮 : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 3 * b + 3 ≤ c → c ≤ N → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a', Ideal.Quotient.mk _ a' = j (x r) → ξ r - a a' ∈ spanAlgebraMapPow ϖ c (OE E)) → TanLe J d (ξ.comp f) →
  𝔮.IsPrime → J.map f ≤ 𝔮 → 𝔮 ≤ RingHom.ker ξ → quotientKrullDim R 𝔮 ≤ (d + G + 1 : ℕ)
def DimCatC : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (R : Type) [CommRing R] [IsDomain R]
  [Algebra (Localization.Away (l : A.R)) R] [Module.Finite (Localization.Away (l : A.R)) R],
  FiniteDimensional ℚ_[l] E → IsDomain A.R → (l : A.R) ≠ 0 →
  ∀ (x : R) (Q : Ideal R), x ≠ 0 → Q.IsPrime → Ideal.span {x} ≤ Q →
    (∀ Q' : Ideal R, Q'.IsPrime → Ideal.span {x} ≤ Q' → Q' ≤ Q → Q' = Q) →
    ringKrullDim (R ⧸ Q) + 1 = ringKrullDim R
end T

namespace T
def DimLoc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (𝔮 : Ideal A.R), FiniteDimensional ℚ_[l] E →
  𝔮.IsPrime → (l : A.R) ∉ 𝔮 →
  ringKrullDim (Localization.Away ((l : A.R ⧸ 𝔮))) + 1 = quotientKrullDim A 𝔮
def PathPropagationBothEnds : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b c N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (J : Ideal R₀.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ₀ ξ₁ : OPt R) (a₀ a₁ : OPt A) (𝔮 : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 4 * b + 4 ≤ c → c ≤ N → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₀ r - a₀ a ∈ spanAlgebraMapPow ϖ c (OE E)) →
  (∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₁ r - a₁ a ∈ spanAlgebraMapPow ϖ c (OE E)) →
  TanLe J d (ξ₀.comp f) → Chain ϖ c N J d (j.comp (x.comp f)) (ξ₀.comp f, a₀) (ξ₁.comp f, a₁) →
  𝔮.IsPrime → J.map f ≤ 𝔮 → 𝔮 ≤ RingHom.ker ξ₀ → (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮 → 𝔮 ≤ RingHom.ker ξ₁
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight
namespace T
def PartialDilation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (ι₀ : Type) [Finite ι₀] (a : ι₀ → A.R) (ϖ : OE E)
  (c : ℕ), FiniteDimensional ℚ_[l] E → Unif ϖ → (∃ z : OPt A, ∀ i, z (a i) ∈ spanAlgebraMapPow ϖ (c + 1) (OE E)) →
  ∃ (A' : CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[OE E] A'.R),
    (∀ i, ι (a i) ∈ spanAlgebraMapPow ϖ c A'.R * maximalIdeal A'.R) ∧ (∀ r : A'.R, (l : A'.R) * r = 0 → r = 0) ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (φ : A.R →ₐ[OE E] B.R), (∀ r : B.R, (l : B.R) * r = 0 → r = 0) →
      (∀ i, φ (a i) ∈ spanAlgebraMapPow ϖ c B.R * maximalIdeal B.R) → ∃! φ' : A'.R →ₐ[OE E] B.R, φ'.comp ι = φ) ∧
    ∀ y : Pt A, (∀ i, ‖y (a i)‖ < ‖((ϖ : OE E) : Ql l)‖ ^ c) → ∃! y' : Pt A', y'.comp ι = y
def PushEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ R R₁ : CompleteNoetherianLocalAlgebra E) (f : R₀.R →ₐ[OE E] R.R)
  (g : R₀.R →ₐ[OE E] R₁.R), FiniteDimensional ℚ_[l] E →
  ∃ (P : CompleteNoetherianLocalAlgebra E) (f' : R₁.R →ₐ[OE E] P.R) (g' : R.R →ₐ[OE E] P.R), g'.comp f = f'.comp g ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (u : R.R →ₐ[OE E] B.R) (v : R₁.R →ₐ[OE E] B.R), u.comp f = v.comp g →
      ∃! w : P.R →ₐ[OE E] B.R, w.comp g' = u ∧ w.comp f' = v) ∧
    ∀ (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] (x : P.R →ₐ[OE E] Λ) (β : Λ) (G : ℕ),
      QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) ((x.comp g') : R.R →+* Λ)) β G →
      QuasiProjectiveRepresenting Λ (DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ)) β G
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
def OneDegAt {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (V : Ob) (m : Ideal T) (δ : ℕ) : Prop :=
  ∃ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ m ∧ (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ) ∧ 𝒦.Fin ξ V ∧
    ∃! j, lgP ξ (𝒦.K j V) ≠ 0
namespace T
def OneGood : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (V : Ob) (m : Ideal T) (δ : ℕ),
  OneDegAt 𝒦 V m δ → Good 𝒦 V m δ
def EndN : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (h : ℕ)
  (V : ℕ → Ob) (η : ℕ → T) (m : Ideal T) [m.IsPrime], (∀ i, IsFiniteKilledBy 𝒦 I (V i)) →
  (∀ i < h, 𝒦.SesX (η i) (V i) (V (i + 1))) → (∀ i < h, η i ∈ m) → 𝒦.Sup m (V 0) → 𝒦.Sup m (V h)
end T

namespace T
def SeedOne : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (l : ℕ) [Fact l.Prime]
  (E : LocalLiftingRing.Cf l) (h l₀ a : ℕ) (s : PolarisedDeformation.PS E h →+* T) (W : Ideal (PolarisedDeformation.PS E h) → Ob) (m : Ideal T) [m.IsPrime],
  FiniteDimensional ℚ_[l] E → l₀ ≤ h → (∀ J, IsFiniteKilledBy 𝒦 I (W J)) →
  (∀ (J : Ideal (PolarisedDeformation.PS E h)) (x : PolarisedDeformation.PS E h), (∀ y, x * y ∈ J → y ∈ J) → 𝒦.SesX (s x) (W J) (W (J ⊔ Ideal.span {x}))) →
  (∀ J, ∀ x ∈ J, Kills 𝒦 (s x) (W J)) → (∀ i, s (MvPowerSeries.X i) ∈ m) →
  (∀ (J : Ideal (PolarisedDeformation.PS E h)) (P : Ideal T) (_ : P.IsPrime) j, P ≤ m → (j < a ∨ a + l₀ < j) → lgP P (𝒦.K j (W J)) = 0) →
  (∃ (x : Ideal T) (_ : x.IsPrime), x ≤ m ∧ 𝒦.Sup x (W ⊥) ∧ ((h - l₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ x)) →
  (∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m → 𝒦.Sup P (W ⊥) → ringKrullDim (T ⧸ P) ≤ ((h - l₀ + 1 : ℕ) : WithBot ℕ∞)) →
  ((Ideal.Quotient.mk I).comp s).IsIntegral →
  OneDegAt 𝒦 (W ⊥) m (h - l₀ + 1)
end T

namespace T
def PowerSeriesPrimeGrade : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (h k : ℕ) (𝔭 : Ideal (PolarisedDeformation.PS E h)), FiniteDimensional ℚ_[l] E →
  𝔭.IsPrime → ringKrullDim (PolarisedDeformation.PS E h ⧸ 𝔭) + k ≤ (h + 1 : ℕ) →
  ∃ x : Fin k → PolarisedDeformation.PS E h, (∀ i, x i ∈ 𝔭) ∧
    ∀ i y, x i * y ∈ Ideal.span (x '' {j | j < i}) → y ∈ Ideal.span (x '' {j | j < i})
end T

namespace T
def OneGlue : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (S : Type) [CommRing S]
  (ι : S →+* T) (V : Ob) (m ξ : Ideal T) [ξ.IsPrime] (a l₀ dS : ℕ), IsFiniteKilledBy 𝒦 I V → ξ ≤ m → 𝒦.Fin ξ V → 𝒦.Sup ξ V →
  (ξ.comap ι).height ≤ l₀ →
  (∀ j, lgP ξ (𝒦.K j V) ≠ 0 → (a : ℕ∞) + (ξ.comap ι).height ≤ j ∧ j ≤ a + l₀) →
  (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → ringKrullDim (T ⧸ P) + ((P.comap ι).height : WithBot ℕ∞) = dS) →
  ringKrullDim (T ⧸ ξ) ≤ ((dS - l₀ : ℕ) : WithBot ℕ∞) → l₀ ≤ dS →
  OneDegAt 𝒦 V m (dS - l₀)
end T
end ChangeOfWeight
end
end
