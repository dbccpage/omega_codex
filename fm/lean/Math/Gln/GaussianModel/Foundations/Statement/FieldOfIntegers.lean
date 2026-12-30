import Gln.GaussianModel.Foundations.Statement.Codes
import Gln.GaussianModel.Foundations.LargeExtensions.Defs
import Gln.GaussianModel.Foundations.Zeros.Defs

namespace GaussianFoundations.Statement
open Filter Topology Galois Integers

structure LargeExtensions : Prop where
  exists_large (L : Lin) [World L] {P : Type} [Infinite P] : PrimeDivisors L P → (Neutral : Class L).HasSwaps →
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.KeepsSlopes ∧ Large L'
  solves (L : Lin) [World L] [Large L] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (c : Label L G) (S g) :
    c.In Neutral → c.IsCocycle S g → ∃ u : Label L G, u.In Neutral ∧ u.Solves c S g
  closed (L : Lin) [World L] [Large L] : IsClosure (constants L) (constants L)

def LargeThetaModelExists : Prop := ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L), Large L ∧ Nonempty (Integers.Theta L)

variable {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L)

structure ClosedOrbits {Z : Flow} (c : Curve L Z) (D : PrimeDivisors L Nat.Primes) (p₀ : ℕ) (Fr : ℕ → Z) : Prop where
  pos (p) : Z.pos (Fr p) = Real.log p
  unique (p : ℕ) : p.Prime → p₀ ≤ p → ∃ v : c.Periodic, v.period = Fr p ∧ ∀ v' : c.Periodic, Z.pos v'.period = Real.log p → v' ≈ v
  likely : Tendsto (fun p => placesOver D p {w | ¬∃ v : c.Periodic, v.place = w ∧ Z.pos v.period = Real.log p}) cofinite (𝓝 0)

structure FieldOfIntegersStructure : Prop where
  embeds : ∃ Ω : SubField L, IsClosure Θ.field Ω
  acts {F : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field F G) : NoSmallSubgroups G → ∃ (Z : Flow) (N : Cover Θ Z) (e : G ≃ₜ* Z.ker),
      Z.Lie ∧ N.field = F ∧ ∀ (ι : Type) [Finite ι] (g) (X : L.Sub ι), F X → N.act (e g) X = E g X
  cover : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L') (D : PrimeDivisors L' Nat.Primes),
    φ.KeepsSlopes ∧ (Neutral : Class L').HasSwaps ∧ (∀ p, D.div p = φ.div (Θ.primes.div p)) ∧
    ∀ {Z : Flow} (N : Cover Θ Z), Z.Lie → ∃ (A : Z → L.Sub Unit) (θ : Classes Θ.primes Z) (p₀ : ℕ) (Fr : ℕ → Z),
      fieldOf A = N.field ∧ (∀ u z, N.act u (A z) = A (z * u)) ∧ θ.IsCode A ∧ θ.Full ∧ FiniteHeight A ∧
      (∃ c : Curve L' Z, (∀ z, c.A z = φ (A z)) ∧ (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)) ∧ ClosedOrbits c D p₀ Fr) ∧
      Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ N.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0) ∧
      HasLFunctions p₀ fun p => (⟨Z.phase (Fr p), Z.pos_phase _⟩ : Z.ker)

structure FieldOfIntegersProperties : Prop where
  between {Z : Flow} {θ : Classes Θ.primes Z} {A : Z → L.Sub Unit} {Ω : SubField L} : θ.IsCode A → (∃ z, ¬Neutral (A z)) →
    IsClosure Θ.field Ω → Θ.field ≤ fieldOf A ∧ fieldOf A ≤ Ω
  galois {Z : Flow} {θ : Classes Θ.primes Z} {A : Z → L.Sub Unit} : θ.IsCode A → (∃ z, ¬Neutral (A z)) → θ.Full → IsGaloisExt Θ.field (fieldOf A)
  symmetries {Z : Flow} {θ : Classes Θ.primes Z} {A : Z → L.Sub Unit} : θ.IsCode A → (∃ z, ¬Neutral (A z)) → θ.Full → Faithful A →
    ∃ (Z' : Flow) (i : Z' →ₜ* Z) (N : Cover Θ Z'), Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧
      N.field = fieldOf A ∧ (∀ u z, N.act u (A z) = A (z * i u)) ∧ ∀ ε > 0, HoldsForMostPlaces Θ.primes fun x =>
        (∃ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1) ∧ ∀ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1 → dist (i u) (θ.cls x) ≤ ε
  unique {Z : Flow} {θ : Classes Θ.primes Z} {A B : Z → L.Sub Unit} : θ.Full → θ.IsCode A → (∃ z, ¬Neutral (A z)) → Faithful A →
    θ.IsCode B → (∃ z, ¬Neutral (B z)) → Faithful B → fieldOf A = fieldOf B

structure FieldOfIntegersLaws : Prop where
  embeddings {Ω : SubField L} (τ : PartialFieldEmb Θ.field L) : IsClosure Θ.field Ω → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) →
    τ.range ≤ Ω → ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s)
  automorphisms {Ω : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field Ω G) : IsClosure Θ.field Ω → ∃ β : ℝ → PartialFieldEmb Ω L, (∀ s t, β s (Θ.A t) = Θ.A (t + s)) ∧
      (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Ω X → β 0 X = X ∧ (Continuous fun s => β s X) ∧
        ∀ s, Ω (β s X) ∧ (Neutral X → β s X = X) ∧ (∀ t, β (s + t) X = β t (β s X)) ∧ ∀ g, β s (E g X) = E g (β s X)) ∧
      ∀ τ : PartialFieldEmb Ω L, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) → τ.range ≤ Ω →
        ∃! u : ℝ × G, ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Ω X → τ X = β u.1 (E u.2 X)

def LargestGaloisExtensionBaseChange : Prop := ∀ {Ω : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field Ω G), IsClosure Θ.field Ω → ∀ (L' : Lin) [World L'] [Large L'] (φ : Ext L L'), φ.KeepsSlopes →
  let K' := fieldOf fun t => φ (Θ.A t)
  let Ω' := constants L' ⊔ Ω.image ⟨φ.toEmb, φ.map_perm⟩
  IsClosure K' Ω' ∧ ∃ E' : GalExt K' Ω' G, ∀ (ι : Type) [Finite ι] (g) (X : L.Sub ι), Ω X → E' g (φ X) = φ (E g X)

def FieldOfIntegers : Prop := LargeThetaModelExists ∧
  ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] (Θ : Integers.Theta L), FieldOfIntegersStructure Θ ∧ FieldOfIntegersProperties Θ ∧ FieldOfIntegersLaws Θ ∧ LargestGaloisExtensionBaseChange Θ

end GaussianFoundations.Statement
