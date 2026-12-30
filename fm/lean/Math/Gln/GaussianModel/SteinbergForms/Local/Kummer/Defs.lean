import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Defs
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

namespace SteinbergForms.Local.Kummer

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots Shtuka)

variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {S : Type} {κ μ : σ → Type}

def near (z : Shtuka Cl n) : Filter (Shtuka Cl n) := comap Shtuka.entry (𝓝 z.entry)

variable (n) in
def box (a : ℕ) : Set (Shtuka Cl n) := {z | ∀ i j, ‖z.entry i j (ℓ ^ a) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2}

variable (n) in
def core (a : ℕ) : Set (Shtuka Cl n) := {z | ∀ i j, ‖z.entry i j (ℓ ^ a) - 1‖ < (ℓ : ℝ)⁻¹ ^ 2}

variable (n) in
abbrev Deck := Fin n → Fin n → ℤ_[ℓ]

def shift (a : ℕ) (z : Shtuka Cl n) (b : Deck n) : Shtuka Cl n :=
  ⟨fun i j => z.entry i j + (b i j / ℓ ^ a : ℚ_[ℓ]) • Roots.unity, by simpa using z.minor⟩

instance instMeasurableSpacePadicIntℓ : MeasurableSpace ℤ_[ℓ] := borel _
instance instBorelSpacePadicIntℓ : BorelSpace ℤ_[ℓ] := ⟨rfl⟩

variable (n) in
def haar : Measure (Deck n) := .addHaarMeasure ⊤

instance : IsProbabilityMeasure (haar n) := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
instance : (haar n).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

def mean (a : ℕ) (τ : Shtuka Cl n → ℝ) (z : Shtuka Cl n) : ℝ := ∫ b, τ (shift a z b) ∂haar n

variable (n) in
def generators (a : ℕ) : Set (Shtuka Cl n → Cl) := {f | (∃ 𝕜, f ∈ Shtuka.Poly n 𝕜) ∧ ∀ z ∈ box n a, ‖f z‖ ≤ 1}

inductive IsChart (a : ℕ) : (U : Set (Shtuka Cl n)) → (G : Set (Shtuka Cl n → Cl)) → (ω : Shtuka Cl n → ℝ) → Prop
  | base : IsChart a (box n a) (generators n a) 0
  | cut {U G ω f} {c : Cl} : IsChart a U G ω → (∃ g ∈ Subring.closure G, U.EqOn f g) → c ≠ 0 → ‖c‖ < 1 →
    IsChart a {z ∈ U | ‖c‖ ≤ ‖f z‖} (insert (c / f ·) G) fun z => ω z + Real.logb ‖c‖ ‖f z‖

def PolyOn (U : Set S) (G : Set (S → Cl)) (a : S → ∀ i, Matrix (μ i) (κ i) Cl) : Prop :=
  ∃ (s : Finset (S → Cl)) (𝕜 : Coef), ↑s ⊆ G ∧ ∀ i u v, ∃ f ∈ Algebra.adjoin 𝕜.int (s : Set (S → Cl)), U.EqOn (a · i u v) f

variable (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (U : Set (Shtuka Cl n)) (G : Set (Shtuka Cl n → Cl))

variable (σ) in
structure Stage where
  J : Type
  [finite : Finite J]
  Col : σ → Type
  [fintype : ∀ i, Fintype (Col i)]
  [hasChart : HasChart Col]
  Row : J → σ → Type
  mat : Shtuka Cl n → ∀ j i, Matrix (Row j i) (Col i) Cl
  mark : J → K.Sub Unit
  depth : ℝ
  depth_pos : 0 < depth
  poly (j) : PolyOn U G (mat · j)
  slow (j) : ∀ z ∈ U, SlowAt (mat · j) (near z ⊓ 𝓟 U) depth

attribute [instance] Stage.finite Stage.fintype Stage.hasChart

variable {K U G} in
def Stage.test (P : Stage σ K U G) (δ : ℝ) (z : Shtuka Cl n) : ℝ := Local.test (P.mat z) P.mark (δ * P.depth)

def Computed (τ : Shtuka Cl n → ℝ) : Prop := ∃ P : ℕ → Stage σ K U G,
  (∀ ε > 0, ∀ᶠ m in atTop, ∀ z ∈ U, (P m).test 1 z ≤ τ z + ε) ∧ ∀ z ∈ U, ∀ δ > 0, ∀ ε > 0, ∀ᶠ m in atTop, τ z - ε ≤ (P m).test δ z

def IsRank (a : ℕ) (O : Set (Shtuka Cl n)) (τ : Shtuka Cl n → ℝ) : Prop :=
  ∃ (U : ℕ → ℕ → ℕ → Set (Shtuka Cl n)) (ω : ℕ → ℕ → ℕ → Shtuka Cl n → ℝ),
    (∀ j k l, U j k l ⊆ O ∧ ∃ G, IsChart a (U j k l) G (ω j k l) ∧ Computed K (U j k l) G τ) ∧
    ∀ z ∈ O ∩ core n a, ∀ η > 0, ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ᶠ l in atTop, z ∈ U j k l ∧ ω j k l z ≤ η

def IsRational (h : Cl) (z : Shtuka Cl n) : Prop := ∃ α π : Fin n → ℚ_[ℓ], ∀ i j, z.log i j = (α i * π j) • h

end SteinbergForms.Local.Kummer
