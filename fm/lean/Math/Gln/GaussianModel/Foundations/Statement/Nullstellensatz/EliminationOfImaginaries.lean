import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois

variable {V : ℕ → Type} {K L Ω : Lin} [Sited K] [Sited L] [Sited Ω]

abbrev TypeOverField (K : Lin) (V : ℕ → Type) := TermValueList (SumIndex (ElementIndices K) V)

def onPair (D : TypeOverField K (SumIndex V V) → ℝ) (j : SitedFieldEmbedding K Ω) (B B' : Family V Ω) : ℝ := D (typeOver j (B.join B'))

def pairTypes (τ : TypeOverField K V) : Set (TypeOverField K (SumIndex V V)) :=
  {π | ∃ (E : Extension K) (B B' : Family V E.Ω), typeOver E.j B = τ ∧ typeOver E.j B' = τ ∧ typeOver E.j (B.join B') = π}

structure IsCompactInvariant (τ : TypeOverField K V) (D : TypeOverField K (SumIndex V V) → ℝ) : Prop where
  continuous : ContinuousOn D (pairTypes τ)
  self (E : Extension K) {B} : typeOver E.j B = τ → onPair D E.j B B = 0
  symm (E : Extension K) {B B'} : typeOver E.j B = τ → typeOver E.j B' = τ → onPair D E.j B B' = onPair D E.j B' B
  triangle (E : Extension K) {B B' B''} : typeOver E.j B = τ → typeOver E.j B' = τ → typeOver E.j B'' = τ →
    onPair D E.j B B'' ≤ onPair D E.j B B' + onPair D E.j B' B''
  bounded : ∀ ε > 0, ∃ N, ∀ (E : Extension K) (n) (B : Fin n → Family V E.Ω), (∀ a, typeOver E.j (B a) = τ) →
    (Pairwise fun a b => ε < onPair D E.j (B a) (B b)) → n ≤ N

structure IsClassSpace {K : Lin} [Tensor K] [Complete K] (C : Closure K) (τ : TypeOverField K V) (D : TypeOverField K (SumIndex V V) → ℝ)
    {P : Type} [MetricSpace P] [MulAction C.Γ P] (cls : TypeOverField C.Ω V → P) : Prop where
  dist_eq (E : Extension C.Ω) {B B'} : typeOver (E.j.comp C.j) B = τ → typeOver (E.j.comp C.j) B' = τ →
    onPair D (E.j.comp C.j) B B' = dist (cls (typeOver E.j B)) (cls (typeOver E.j B'))
  onto (p : P) : ∃ (E : Extension C.Ω) (B : _), typeOver (E.j.comp C.j) B = τ ∧ cls (typeOver E.j B) = p
  smul (g : C.Γ) (E : Extension C.Ω) {B} : typeOver (E.j.comp C.j) B = τ → g • cls (typeOver E.j B) = cls (typeOver (E.j.comp (C.ρ g)) B)

def EliminationOfImaginaries : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K →
  ∀ (C : Closure K) (E : Extension C.Ω) (V : ℕ → Type) (B : Family V E.Ω) (D), let τ := typeOver (E.j.comp C.j) B
  Flat (E.j.comp C.j) B → IsCompactInvariant τ D →
    (∀ (E' : Extension C.Ω) (B' B''), typeOver (E'.j.comp C.j) B' = τ → typeOver E'.j B' = typeOver E'.j B'' →
      onPair D (E'.j.comp C.j) B' B'' = 0) ∧
    ∃ (P : Type) (_ : MetricSpace P) (_ : MulAction C.Γ P) (cls : TypeOverField C.Ω V → P), IsClassSpace C τ D cls ∧
      IsIsometricSMul C.Γ P ∧ ContinuousSMul C.Γ P ∧ MulAction.IsPretransitive C.Γ P ∧
      let K₀ := C.ρ.fixedBy (MulAction.stabilizer C.Γ (cls (typeOver E.j B)))
      ∀ (E' : Extension C.Ω) (B'), typeOver (E'.j.comp C.j) B' = τ →
        (cls (typeOver E'.j B') = cls (typeOver E.j B) ↔ typeOver (E'.j.comp K₀.incl) B' = typeOver (E.j.comp K₀.incl) B)

inductive SingletonIndex (m : ℕ) : ℕ → Type
  | mk : SingletonIndex m m

def Family.only {m : ℕ} (X : Ω.Sub (Fin m)) : Family (SingletonIndex m) Ω
  | _, .mk => X

def CompactConjugatesOfFlatElement : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (C : Closure K) (E : Extension C.Ω) (m) (X : E.Ω.Sub (Fin m)),
  Flat (E.j.comp C.j) (.only X) → (∀ E' : Extension K, IsCompact {Y | typeOver E'.j (.only Y) = typeOver (E.j.comp C.j) (.only X)}) →
    ∀ E' : Extension C.Ω, {Y | typeOver E'.j (.only Y) = typeOver E.j (.only X)}.Subsingleton

def ImaginariesHypothesesNonvacuous : Prop := ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (C : Closure K) (E : Extension C.Ω) (m : _) (X X' : E.Ω.Sub (Fin m)) (D : _),
  let τ := typeOver (E.j.comp C.j) (.only X)
  Rich K ∧ Flat (E.j.comp C.j) (.only X) ∧ (∀ E' : Extension K, IsCompact {Y | typeOver E'.j (.only Y) = τ}) ∧ IsCompactInvariant τ D ∧
    typeOver (E.j.comp C.j) (.only X') = τ ∧ onPair D (E.j.comp C.j) (.only X) (.only X') ≠ 0

end GaussianFoundations.Nullstellensatz
