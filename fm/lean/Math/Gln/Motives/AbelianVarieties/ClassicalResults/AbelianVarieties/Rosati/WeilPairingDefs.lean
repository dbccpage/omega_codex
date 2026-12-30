import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.TateModuleStatements
import Gln.Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements
import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj Matrix Polynomial MainClauses.AbelianCuspForms

abbrev spec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

def Integral {ℓ n : ℕ} [Fact ℓ.Prime] (a : Fin n → ℚ_[ℓ]) : Prop := ∀ i, ‖a i‖ ≤ 1

structure IsSemilinear {k : Type} [Field k] (τ : k ≃+* k) (A A' : AbelianVariety k) (x : A.X.left ⟶ A'.X.left) :
    Prop where
  comm : x ≫ A'.X.hom = A.X.hom ≫ spec (τ : k →+* k)
  mul (T : Scheme.{0}) (t s : T ⟶ Spec (.of k)) (a b : Over.mk t ⟶ A.X) (a' b' : Over.mk s ⟶ A'.X) :
    a'.left = a.left ≫ x → b'.left = b.left ≫ x → (a' * b').left = (a * b).left ≫ x

def TranslationFixesModule {k : Type} [Field k] (A : AbelianVariety k) (𝓜 : A.X.left.Modules) (y : A.Pt) : Prop :=
  Nonempty ((Scheme.Modules.pullback (RiemannForm.translation A.X.hom (law A.X) (homAsPoint y))).obj 𝓜 ≅ 𝓜)

def StPull : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (A A' : AbelianVariety k)
  (x : A.X.left ⟶ A'.X.left) (𝓛 : A'.X.left.Modules) (n : ℕ) (y z : A.Pt) (y' z' : A'.Pt) (c : k),
  IsSemilinear τ A A' x → y ^ n = 1 → y.left ≫ x = spec (τ : k →+* k) ≫ y'.left → z.left ≫ x = spec (τ : k →+* k) ≫ z'.left →
  RiemannForm.IsLevelPairingValue A'.X.hom (law A'.X) 𝓛 n (homAsPoint y') (homAsPoint z') c →
  RiemannForm.IsLevelPairingValue A.X.hom (law A.X) ((Scheme.Modules.pullback x).obj 𝓛) n (homAsPoint y) (homAsPoint z) (τ c)

def StFormPull : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (A A' : AbelianVariety k)
  (x : A.X.left ⟶ A'.X.left) (𝓛 : A'.X.left.Modules) (ℓ n n' : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt)
  (S' : Coord ℓ n' A'.Pt) (ζ : ℕ → k) (Ψ : Matrix (Fin n') (Fin n') ℚ_[ℓ]) (F : Matrix (Fin n') (Fin n) ℚ_[ℓ]) (c : ℚ_[ℓ]),
  IsSemilinear τ A A' x → IsRootSystem ℓ ζ → ‖c‖ ≤ 1 →
  (∀ m d : ℕ, ‖c - d‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ → τ (ζ m) = ζ m ^ d) →
  (∀ a, (S.p (.ofAdd a)).left ≫ x = spec (τ : k →+* k) ≫ (S'.p (.ofAdd (F *ᵥ a))).left) →
  IsForm A' S' 𝓛 ζ Ψ → IsForm A S ((Scheme.Modules.pullback x).obj 𝓛) ζ (c • (Fᵀ * Ψ * F))

def StAmpleConj : Prop := ∀ (k : Type) [Field k] (τ : k ≃+* k) (A : AbelianVariety k) (s : A.X.left ⟶ A.X.left)
  (𝓛 : A.X.left.Modules), IsIso s → s ≫ A.X.hom = A.X.hom ≫ spec (τ : k →+* k) → Ample A 𝓛 →
  Ample A ((Scheme.Modules.pullback s).obj 𝓛)

def StAmpleInvariant : Prop := ∀ (K : Type) [Field K] [CharZero K] (A : AbelianVariety K)
  (B : AbelianVariety (AlgebraicClosure K)) (pr : B.X.left ⟶ A.X.left), IsBaseChange (algebraMap _ _) A.X B.X pr →
  ∃ 𝓛 : B.X.left.Modules, Ample B 𝓛 ∧ ∀ (σ : GaloisGroup K) (s : B.X.left ⟶ B.X.left), s ≫ pr = pr →
    s ≫ B.X.hom = B.X.hom ≫ spec (σ : AlgebraicClosure K →+* AlgebraicClosure K) →
    Nonempty ((Scheme.Modules.pullback s).obj 𝓛 ≅ 𝓛)

def StFormSize : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : AbelianVariety k) (ℓ n : ℕ)
  [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (ζ : ℕ → k) (𝓜 : A.X.left.Modules) (Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
  IsRootSystem ℓ ζ → Ample A 𝓜 → IsForm A S 𝓜 ζ Ψ → Ψ.det ≠ 0 ∧ ‖(h0 A 𝓜 : ℚ_[ℓ]) ^ 2‖ = ‖Ψ.det‖

def StRadical : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (P : AbelianVariety k) (𝓝 : P.X.left.Modules),
  Scheme.Modules.IsInvertible 𝓝 → ∃ (C : AbelianVariety k) (j : C.X ⟶ P.X) (N : ℕ), IsMonHom j ∧
    IsClosedImmersion j.left ∧ 0 < N ∧ (∀ y : C.Pt, TranslationFixesModule P 𝓝 (y ≫ j)) ∧ ∀ t : P.Pt, TranslationFixesModule P 𝓝 t → ∃ y : C.Pt, y ≫ j = t ^ N

def StTriple : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : AbelianVariety k) (x : A.X ⟶ A.X)
  (𝓛 : A.X.left.Modules), IsMonHom x → Scheme.Modules.IsInvertible 𝓛 →
  ∃ (P : AbelianVariety k) (p₁ p₂ p₃ : P.X ⟶ A.X) (𝓝 : P.X.left.Modules), IsMonHom p₁ ∧ IsMonHom p₂ ∧ IsMonHom p₃ ∧
    Function.Bijective (fun t : P.Pt => ((t ≫ p₁, t ≫ p₂, t ≫ p₃) : A.Pt × A.Pt × A.Pt)) ∧ Scheme.Modules.IsInvertible 𝓝 ∧
    ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (ζ : ℕ → k) (Ψ F : Matrix (Fin n) (Fin n) ℚ_[ℓ]), IsRootSystem ℓ ζ →
      IsForm A S 𝓛 ζ Ψ → S.Induces S (· ≫ x) F → ∀ (t : P.Pt) (a b c : Fin n → ℚ_[ℓ]), t ≫ p₁ = S.p (.ofAdd a) →
        t ≫ p₂ = S.p (.ofAdd b) → t ≫ p₃ = S.p (.ofAdd c) →
        (TranslationFixesModule P 𝓝 t ↔ Integral (Ψ *ᵥ a) ∧ Integral ((Ψ * F) *ᵥ a) ∧ Integral ((Fᵀ * Ψ) *ᵥ b - Ψ *ᵥ c))

def StIsogeny : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (C A : AbelianVariety k) (q : C.X ⟶ A.X)
  (ℓ : ℕ), ℓ.Prime → IsMonHom q → {y : C.Pt | (∃ m : ℕ, y ^ ℓ ^ m = 1) ∧ y ≫ q = 1}.Finite →
  (∀ z : A.Pt, (∃ m : ℕ, z ^ ℓ ^ m = 1) → ∃ y : C.Pt, y ≫ q = z) →
  ∃ (s : A.X ⟶ C.X) (m : ℕ), IsMonHom s ∧ 0 < m ∧ s ≫ q = 𝟙 A.X ^ m

def StAdjoint : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : AbelianVariety k) (x : A.X ⟶ A.X)
  (𝓛 : A.X.left.Modules), IsMonHom x → Ample A 𝓛 → ∃ (x' : A.X ⟶ A.X) (m : ℕ), IsMonHom x' ∧ 0 < m ∧
    ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (ζ : ℕ → k) (Ψ F G : Matrix (Fin n) (Fin n) ℚ_[ℓ]), IsRootSystem ℓ ζ →
      IsForm A S 𝓛 ζ Ψ → S.Induces S (· ≫ x) F → S.Induces S (· ≫ x') G → m • (Fᵀ * Ψ) = Ψ * G

def StPositive : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : AbelianVariety k)
  (𝓛 : A.X.left.Modules) (x : A.X ⟶ A.X) (U : ℚ[X]), Ample A 𝓛 → IsMonHom x →
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (n : ℕ) (S : Coord ℓ n A.Pt) (ζ : ℕ → k) (Ψ F u : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
    IsRootSystem ℓ ζ ∧ IsForm A S 𝓛 ζ Ψ ∧ S.Induces S (· ≫ x) F ∧ Fᵀ * Ψ * F = Ψ * u ∧
      (-u).charpoly = U.map (algebraMap ℚ _)) → 0 ≤ U.nextCoeff

def Matches {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {B : AbelianVariety (AlgebraicClosure K)}
    (pr : B.X.left ⟶ A.X.left) {ℓ n n' : ℕ} [Fact ℓ.Prime] {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])}
    (S : TateModule A ρ) (T : Coord ℓ n' B.Pt) (e : (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Fin n' → ℚ_[ℓ]) : Prop :=
  ∀ a, (T.p (.ofAdd (e a))).left ≫ pr = (S.point a).left

def StPolarised : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
  (B : AbelianVariety (AlgebraicClosure K)) (pr : B.X.left ⟶ A.X.left), IsBaseChange (algebraMap _ _) A.X B.X pr →
  ∃ 𝓛 : B.X.left.Modules, Ample B 𝓛 ∧ ∀ (ℓ n : ℕ) [Fact ℓ.Prime]
    (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ),
    ∃ (n' : ℕ) (T : Coord ℓ n' B.Pt) (e : (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Fin n' → ℚ_[ℓ]) (ζ : ℕ → AlgebraicClosure K)
      (Ψ : Matrix (Fin n') (Fin n') ℚ_[ℓ]), Matches pr S T e ∧ IsRootSystem ℓ ζ ∧ IsForm B T 𝓛 ζ Ψ ∧ Ψᵀ = -Ψ ∧
      ∀ σ a b, e (ρ σ a) ⬝ᵥ Ψ *ᵥ e (ρ σ b) = Weights.Statement.χ ℓ σ * e a ⬝ᵥ Ψ *ᵥ e b

theorem join (pull : StPull) (formPull : StPull → StFormPull) (ampleConj : StAmpleConj)
    (ampleInvariant : StAmpleConj → StAmpleInvariant) (formSize : StFormSize) (radical : StRadical)
    (triple : StFormPull → StTriple) (isogeny : StIsogeny)
    (adjoint : StFormSize → StRadical → StTriple → StIsogeny → StAdjoint) (positive : StFormSize → StPositive)
    (polarised : StFormPull → StAmpleInvariant → StPolarised)
    (weak : StPolarised → StFormSize → StAdjoint → StPositive → StWeak) (traceForm : StTraceForm)
    (strict : StWeak → StTraceForm → StRosati) : StRosati :=
  strict (weak (polarised (formPull pull) (ampleInvariant ampleConj)) formSize
    (adjoint formSize radical (triple (formPull pull)) isogeny) (positive formSize)) traceForm

end AbelianMotives.ClassicalResults₂.Rosati
