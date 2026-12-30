import Gln.GaussianModel.SteinbergForms.Theta.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Basic
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Half.Coef
open SteinbergRankThree (AdicField ordOp Entries)
open scoped NNReal

section
variable [SteinbergRankThree.Datum] {σ : Scale} {α P : Type} [Leaf P]

variable (σ) in
structure Space where
  Row : σ → Type
  [fintype : ∀ i, Fintype (Row i)]
  [decEq : ∀ i, DecidableEq (Row i)]
  poly : σ.Poly fun i => Fintype.card (Row i)
  nonempty : ∀ᶠ i in σ.𝒰, Nonempty (Row i)
  size : ℝ
  size_pos : 0 < size

attribute [instance] Space.fintype Space.decEq

abbrev Space.End (V : Space σ) : Type := ∀ i, Matrix (V.Row i) (V.Row i) Cl

def IsInt {ι κ : σ → Type} (a : ∀ i, Matrix (ι i) (κ i) Cl) : Prop := ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, Entries 𝕜.int (a i)

variable (σ α) in
structure Fibre extends Space σ where
  gen : α → toSpace.End
  Rel : Type
  [finite : Fintype Rel]
  rel : Rel → toSpace.End
  int_gen (a) : IsInt (gen a)
  int_rel (j) : IsInt (rel j)

attribute [instance] Fibre.finite

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Fintype α]

namespace Fibre
variable (p q : Fibre σ α)

def sum (R : Chart p.Row) (Y : α → K.Mod Unit) : K.Mod Unit :=
  (Finset.univ.sup fun j => (ordOp K R (p.rel j)).lattice) ⊔ Finset.univ.sup fun a => (ordOp K R (p.gen a)).val.act (Y a)

structure Fits {ρ : σ → Type} [∀ i, DecidableEq (ρ i)] (R : Chart ρ) (X : K.Mod Unit) (Y : α → K.Mod Unit) : Prop where
  one : ordOp K R (fun _ => 1) = 1
  base : Lies (↑R.sites)ᶜ X
  marks (a) : Lies (↑R.sites)ᶜ (Y a)

open Classical in
@[irreducible] def cost (X : K.Mod Unit) (Y : α → K.Mod Unit) : ℝ :=
  if h : ∃ R : Chart p.Row, Fits R X Y then p.size * len (ball 0) (X ⊔ p.sum h.choose Y) else 0

def corank (Y : α → K.Sub Unit) : ℝ := limUnder atTop fun θ : ℝ => p.cost (ball θ) (fun a => lat (Y a)) / θ

def share (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] [DecidableEq α] (a : α) : ℝ :=
  p.size - p.corank fun b => if b = a then (⊤ : K.Sub Unit) else ⊥

variable (K) in
def ThetaConfigurationLe (θ ε : ℝ) : Prop := ∀ ⦃X : K.Mod Unit⦄ ⦃Y : α → K.Mod Unit⦄, ball θ ≤ X → X ≤ ball 0 → (∀ a, Y a ≤ ball 0) →
  p.cost X Y ≤ q.cost X Y + ε * gens (ball 0) X

variable (K) in
def Near (θ ε : ℝ) : Prop := p.ThetaConfigurationLe K q θ ε ∧ q.ThetaConfigurationLe K p θ ε

def Computes (p : Fibre σ (Option α)) (c : Theta.Config K α) : Prop := ∀ Y : α → K.Sub Unit,
  (p.corank fun a => a.elim ⊥ Y) = p.size - ∑ a, (1 - rk (c.ker a)) * rk (Y a) ∧
    c.count Y = 1 + (p.corank fun a => a.elim ⊤ Y) - p.corank fun a => a.elim ⊥ Y

end Fibre

variable (σ α) in
structure Motion (Y : Set P) extends Space σ where
  gen : α → P → toSpace.End
  Rel : Type
  [finite : Fintype Rel]
  rel : Rel → P → toSpace.End
  int : ∃ 𝕜, ∀ j i u v, (Sum.elim rel gen j · i u v) ∈ Integral 𝕜 Y

attribute [instance] Motion.finite

def expand {ι : Type} (C : ℕ) (z : P) (a : P → Matrix ι ι Cl) : Matrix ι ι (MvPowerSeries (Var P) Cl) :=
  .of fun u v => MvPowerSeries.rescale (fun _ => (ℓ : Cl) ^ C) (taylor z (a · u v))

namespace Motion
variable {Y : Set P} (M : Motion σ α Y) {z : P}

theorem isInt (h : z ∈ Y) (j) : IsInt (Sum.elim M.rel M.gen j z) := by
  obtain ⟨𝕜, k⟩ := M.int
  obtain ⟨𝕜', s⟩ := Coef.exists_subset (Set.finite_range (coord z))
  exact ⟨𝕜 ⊔ 𝕜', .of_forall fun i u v => ⟨((k j i u v).1.mono le_sup_left).apply_mem fun c => le_sup_right (a := 𝕜) (s ⟨c, rfl⟩), (k j i u v).2 z h⟩⟩

abbrev fibre (h : z ∈ Y) : Fibre σ α := ⟨M.toSpace, (M.gen · z), M.Rel, (M.rel · z), fun a => M.isInt h (.inr a), fun j => M.isInt h (.inl j)⟩

abbrev spared (h : z ∈ Y) {s : M.End} (k : IsInt s) : Fibre σ α :=
  { M.fibre h with Rel := Option M.Rel, finite := inferInstance, rel := (·.elim s (M.rel · z)), int_rel := Option.rec k (M.fibre h).int_rel }

structure Trivial (C : ℕ) (η ε : ℝ) (z : P) (s : M.End) (𝕜 : Coef) (i : σ) (U : Matrix (M.Row i) (M.Row i) (MvPowerSeries (Var P) Cl)) : Prop where
  zero : ∃ e : ℕ, e ≤ ε * σ.N i ∧ U.map (·.coeff 0) = (ℓ : Cl) ^ e • 1
  int (d : Var P →₀ ℕ) : Entries 𝕜.int (U.map (·.coeff d))
  gen (a : α) {d : Var P →₀ ℕ} : d.degree < η * σ.N i → 𝕜.columns ((U * expand C z (M.gen a · i)).map (·.coeff d)) ≤
    𝕜.columns (M.gen a z i) ⊔ (𝕜.columns (s i) ⊔ ⨆ j, 𝕜.columns (M.rel j z i))
  rel (j : M.Rel) {d : Var P →₀ ℕ} : d.degree < η * σ.N i → 𝕜.columns ((U * expand C z (M.rel j · i)).map (·.coeff d)) ≤
    𝕜.columns (s i) ⊔ ⨆ j, 𝕜.columns (M.rel j z i)

variable (K) in
structure Presents (p : P → Fibre σ α) (θ ε : ℝ) : Prop where
  le (z : P) (h : z ∈ Y) : (M.fibre h).ThetaConfigurationLe K (p z) θ ε
  slow : ∃ C, ∃ η > 0, ∀ z (h : z ∈ Y), ∃ (s : M.End) (k : IsInt s), (p z).ThetaConfigurationLe K (M.spared h k) θ ε ∧ ∃ 𝕜, ∀ᶠ i in σ.𝒰, ∃ U, M.Trivial C η (ε / (p z).size) z s 𝕜 i U

end Motion
end

variable [Datum] {σ : Scale} {α : Type} [Fintype α]

structure Bounds where
  C : ℕ
  near : ℝ → Set G
  δ : ℝ≥0
  one_le : 1 ≤ C
  near_mem {ε : ℝ} : 0 < ε → near ε ∈ 𝓝 1
  δ_pos : 0 < δ

def IsBounded (R : ℕ) (h : GL (Fin n) ℚ_[ℓ]) : Prop := ∀ j k, ‖h.1 j k‖ ≤ ℓ ^ R ∧ ‖h⁻¹.1 j k‖ ≤ ℓ ^ R

def patch (R : ℕ) (δ : ℝ≥0) (z₀ : Hs₂) : Set Hs₂ := {z ∈ region Hs₂ R | ∀ j, Lam.spread (z j) (z₀ j) ≤ 1 + δ}

variable (α) in
structure Deformation (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (R : ℕ) (B : Bounds) (r : Width) where
  fibre (g : G) (h : LocalGL₂) (z : Hs₂) : Fibre σ α
  free (g h z) : IsEmpty (fibre g h z).Rel
  size_le (g h) : ∀ z ∈ region Hs₂ R, (fibre g h z).size ≤ B.C
  scalar (c : Fin 2 → ℚ_[ℓ]ˣ) (g h) : fibre g ((fun j => .scalar (Fin n) (c j)) * h) = fibre g h
  invariant (γ : Γ) (g h) : ∀ z ∈ region Hs₂ R, ∀ θ ≥ 0, (fibre (Γ.toG γ * g) (unitMat γ.1 * h) z).Near K (fibre g h z) θ 0
  frame (j) {a} (g h) : IsBounded R a → ∀ z ∈ region Hs₂ R, (Pi.mulSingle j a : LocalGL₂) • z ∈ region Hs₂ R → ∀ θ ≥ 0,
    (fibre g (h * Pi.mulSingle j a) z).Near K (fibre g h ((Pi.mulSingle j a : LocalGL₂) • z)) θ (B.C * r j)
  vertex (j) {a} (g h) : IsBounded 0 a → ∀ z ∈ region Hs₂ R, z j ∈ region (Hs m) 0 → ∀ θ ≥ 0,
    (fibre g (h * Pi.mulSingle j a) z).Near K (fibre g h ((Pi.mulSingle j a : LocalGL₂) • z)) θ 0
  slow (g h) : ∀ z ∈ region Hs₂ R, ∀ z' ∈ region Hs₂ R, ∀ θ ≥ 0, ∀ η > 0, (∀ j k, ‖(z' j).vec k - (z j).vec k‖ ≤ (ℓ : ℝ) ^ (-B.C - θ / (η * r j))) →
    (fibre g h z').Near K (fibre g h z) θ (B.C * η * θ)
  continuous (g h) {u : G} : ∀ ε > 0, u ∈ B.near ε → ∀ z ∈ region Hs₂ R, ∀ θ ≥ 0,
    (fibre (g * u) h z).Near K (fibre g h z) θ (ε * θ)
  analytic (g h) : ∀ z₀ ∈ region Hs₂ R, ∀ θ ≥ 0, ∀ ε > 0, ∃ M : Motion σ α (patch R B.δ z₀), M.Presents K (fibre g h) θ ε

end SteinbergForms.Deform
