import Mathlib

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix Kronecker

namespace GrothendieckKatz

section Connections

variable (k A M : Type) [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]

structure Connection where
  nabla : Derivation k A A →ₗ[A] M →+ M
  leibniz : ∀ (D : Derivation k A A) (a : A) (m : M), nabla D (a • m) = a • nabla D m + D a • m
  integrable : ∀ (D D' : Derivation k A A) (m : M),
    nabla ⁅D, D'⁆ m = nabla D (nabla D' m) - nabla D' (nabla D m)

structure Model where
  R : Subalgebra ℤ k
  B : Subalgebra R A
  fg : R.FG
  smooth : Algebra.Smooth R B
  injective : Function.Injective (B.val.toLinearMap.liftBaseChange k)
  fraction : ∀ a : A, ∃ s ∈ Algebra.adjoin k (B : Set A),
    IsUnit s ∧ s * a ∈ Algebra.adjoin k (B : Set A)

variable {k A M} {n : ℕ}

def Connection.matrix (C : Connection k A M) (e : Basis (Fin n) A M) (D : Derivation k A A) :
    Matrix (Fin n) (Fin n) A :=
  e.toMatrix fun j => C.nabla D (e j)

def Connection.pCurvature (C : Connection k A M) (e : Basis (Fin n) A M) (p : ℕ)
    (D D' : Derivation k A A) : Matrix (Fin n) (Fin n) A :=
  e.toMatrix fun j => (C.nabla D)^[p] (e j) - C.nabla D' (e j)

def Connection.PCurvaturesIn (C : Connection k A M) (e : Basis (Fin n) A M)
    (𝔥 : Set (Matrix (Fin n) (Fin n) A)) : Prop :=
  ∃ 𝓜 : Model k A,
    (∀ D : Derivation k A A, Set.MapsTo D 𝓜.B 𝓜.B → ∀ i j, C.matrix e D i j ∈ 𝓜.B) ∧
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ D D' : Derivation k A A,
      Set.MapsTo D 𝓜.B 𝓜.B → Set.MapsTo D' 𝓜.B 𝓜.B →
      (∀ f ∈ 𝓜.B, ∃ b ∈ 𝓜.B, D^[p] f = D' f + p * b) →
      ∃ N ∈ 𝔥, ∀ i j, ∃ b ∈ 𝓜.B, C.pCurvature e p D D' i j = N i j + p * b

end Connections

section Varieties

variable (k : Type) [Field k] {X Y : Scheme.{0}} [X.Over (Spec (.of k))]

scoped instance sectionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra

structure BundleConnection (E : X.Modules) where
  onAffine : ∀ U : X.Opens, IsAffineOpen U → Connection k Γ(X, U) Γ(E, U)
  restrict : ∀ (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (D : Derivation k Γ(X, U) Γ(X, U)) (D' : Derivation k Γ(X, V) Γ(X, V)),
    (∀ f, D' (X.presheaf.map (homOfLE h).op f) = X.presheaf.map (homOfLE h).op (D f)) →
    ∀ m, (onAffine V hV).nabla D' (E.presheaf.map (homOfLE h).op m) =
      E.presheaf.map (homOfLE h).op ((onAffine U hU).nabla D m)

variable {k} {E : X.Modules}

def BundleConnection.ZeroPCurvatures (C : BundleConnection k E) : Prop :=
  ∃ (U : X.Opens) (hU : IsAffineOpen U) (n : ℕ) (e : Basis (Fin n) Γ(X, U) Γ(E, U)),
    Nonempty U ∧ (C.onAffine U hU).PCurvaturesIn e {0}

def structureModule (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

def evalPullback {π : Y ⟶ X} (ℓ : (Scheme.Modules.pullback π).obj E ⟶ structureModule Y)
    (U : X.Opens) (m : Γ(E, U)) : Γ(Y, π ⁻¹ᵁ U) :=
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ ℓ) U m

def BundleConnection.IsTrivialOn (C : BundleConnection k E) (π : Y ⟶ X) : Prop :=
  ∃ (n : ℕ) (φ : (Scheme.Modules.pullback π).obj E ≅ ∏ᶜ fun _ : Fin n => structureModule Y),
    ∀ (U : X.Opens) (hU : IsAffineOpen U) (D : Derivation k Γ(X, U) Γ(X, U))
      (D' : Derivation ℤ Γ(Y, π ⁻¹ᵁ U) Γ(Y, π ⁻¹ᵁ U)), (∀ f, D' (π.app U f) = π.app U (D f)) →
      ∀ (m : Γ(E, U)) (i : Fin n),
        evalPullback (φ.hom ≫ Pi.π _ i) U ((C.onAffine U hU).nabla D m) =
          D' (evalPullback (φ.hom ≫ Pi.π _ i) U m)

end Varieties

def GrothendieckConjecture : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral X] (E : X.Modules)
    [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E] (C : BundleConnection k E),
    C.ZeroPCurvatures ↔
      ∃ (Y : Scheme.{0}) (π : Y ⟶ X), IsFinite π ∧ Etale π ∧ Surjective π ∧ C.IsTrivialOn π

inductive Construction : Type
  | unit
  | self
  | dual (c : Construction)
  | sum (c c' : Construction)
  | tensor (c c' : Construction)

namespace Construction

@[reducible] def Index (n : ℕ) : Construction → Type
  | unit => Unit
  | self => Fin n
  | dual c => c.Index n
  | sum c c' => c.Index n ⊕ c'.Index n
  | tensor c c' => c.Index n × c'.Index n

instance (priority := low) fintype (n : ℕ) : ∀ c : Construction, Fintype (c.Index n)
  | unit => PUnit.fintype
  | self => Fin.fintype n
  | dual c => fintype n c
  | sum c c' => @instFintypeSum _ _ (fintype n c) (fintype n c')
  | tensor c c' => @instFintypeProd _ _ (fintype n c) (fintype n c')

instance (priority := low) (n : ℕ) (c : Construction) : DecidableEq (c.Index n) := Classical.decEq _

variable {n : ℕ} {S : Type} [CommRing S]

def act : ∀ c : Construction, GL (Fin n) S → Matrix (c.Index n) (c.Index n) S
  | unit, _ => 1
  | self, g => g.val
  | dual c, g => (c.act g⁻¹)ᵀ
  | sum c c', g => Matrix.fromBlocks (c.act g) 0 0 (c'.act g)
  | tensor c c', g => c.act g ⊗ₖ c'.act g

def lieAct : ∀ c : Construction, Matrix (Fin n) (Fin n) S → Matrix (c.Index n) (c.Index n) S
  | unit, _ => 0
  | self, N => N
  | dual c, N => -(c.lieAct N)ᵀ
  | sum c c', N => Matrix.fromBlocks (c.lieAct N) 0 0 (c'.lieAct N)
  | tensor c c', N => c.lieAct N ⊗ₖ 1 + 1 ⊗ₖ c'.lieAct N

end Construction

structure AlgebraicGroup (L : Type) [Field L] (n : ℕ) where
  points : ∀ (S : Type) [CommRing S] [Algebra L S], Subgroup (GL (Fin n) S)
  closed : ∃ I : Set (MvPolynomial (Fin n × Fin n) L),
    ∀ (S : Type) [CommRing S] [Algebra L S] (g : GL (Fin n) S),
      g ∈ points S ↔ ∀ f ∈ I, MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f = 0

section GaloisGroup

variable {k L V : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module L V] {n : ℕ}

def AlgebraicGroup.lieAlgebra (G : AlgebraicGroup L n) : Set (Matrix (Fin n) (Fin n) L) :=
  {N | ∃ g ∈ G.points (DualNumber L), g.val = 1 + N.map fun a => a • DualNumber.eps}

def Connection.IsHorizontal (C : Connection k L V) (e : Basis (Fin n) L V) (c : Construction)
    (W : Submodule L (c.Index n → L)) : Prop :=
  ∀ D : Derivation k L L, ∀ w ∈ W, D ∘ w + c.lieAct (C.matrix e D) *ᵥ w ∈ W

def Connection.IsGenericGaloisGroup (C : Connection k L V) (e : Basis (Fin n) L V)
    (G : AlgebraicGroup L n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra L S] (g : GL (Fin n) S),
    g ∈ G.points S ↔ ∀ (c : Construction) (W : Submodule L (c.Index n → L)), C.IsHorizontal e c W →
      ∀ w ∈ W, c.act g *ᵥ (algebraMap L S ∘ w) ∈ Submodule.span S {algebraMap L S ∘ v | v ∈ W}

end GaloisGroup

def KatzConjecture : Prop :=
  ∀ (k L V : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [AddCommGroup V] [Module L V] (n : ℕ) (e : Basis (Fin n) L V) (C : Connection k L V),
    ∃ G : AlgebraicGroup L n, C.IsGenericGaloisGroup e G ∧ C.PCurvaturesIn e G.lieAlgebra ∧
      ∀ H : AlgebraicGroup L n, C.PCurvaturesIn e H.lieAlgebra → G.lieAlgebra ⊆ H.lieAlgebra

end GrothendieckKatz
