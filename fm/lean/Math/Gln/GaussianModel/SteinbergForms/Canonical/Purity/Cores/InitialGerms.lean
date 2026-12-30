import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.LineBasis
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.LatticeCore
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Defs

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {J ι : Type} [Finite ι] (X : Target Y) (𝒱 : Ultrafilter J)

def Expr (O : Set X.G) (A : Y.Pt → K.Sub ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (T : κ → Stalk K X.G X.P) (ψ : κ → Cell X.G) (R : K.Sub (κ × Unit ⊕ ι)),
  (∀ i, X.V.Fits (T i) (ψ i) ∧ (ψ i).supp ⊆ O) ∧ ∀ y, R.relImage (Stalk.block T ψ (X.pt y)) = A y

variable {X} in
noncomputable def _root_.SteinbergForms.Canonical.PairedFactors.Line.kernel {U w b τ} {B : Y.Pt → K.Sub Unit} (ℓ : Line X U B w b τ) (y : Y.Pt) : K.Sub Unit := ℓ.Γ (ℓ.ker y)

variable (Y) in
structure Basis (w : Fin 2 → ℝ) where
  ι : J → Type
  [fintype (j) : Fintype (ι j)]
  (A B : J → Y.Pt → K.Sub Unit)
  P (j) : ι j → Y.Pt → Bop K
  ρ (j) : ι j → Y.Pt → K.Map Unit Unit
  kills (j i y) : B j y ≤ (ρ j i y).ker
  firm : ∀ η > 0, ∀ᶠ j in 𝒱, IsApproximateBasis (A j) (B j) (P j) w η
  corank : ∀ η > 0, ∀ᶠ j in 𝒱, ∀ y, Nat.card (ι j) * exc ⊤ (B j y) ≤ 1 + η
  unit : IsUnit (Cores.mk 𝒱 fun j y => ∑ i, ρ j i y * Bop.val (P j i y))

attribute [instance] Basis.fintype

variable {𝒱} in
noncomputable def Basis.read {w} (b : Basis Y 𝒱 w) (z : ∀ j, b.ι j → Y.Pt → Bop K) : Germ Y 𝒱 := Cores.mk 𝒱 fun j y => ∑ i, b.ρ j i y * Bop.val (z j i y)

structure Seed (O : Set X.G) (w : Fin 2 → ℝ) (B δ : ℝ) where
  α : Type
  [fintype : Fintype α]
  G : α → Germ Y 𝒱
  form (a) : (G a).IsForm fun _ => std n w
  γ : Option (Fin 2 → Fin n) → α → J → Bop K
  u : (Germ Y 𝒱)ˣ
  eq : u.1 = ∑ a, const (γ none a) * G a
  tails : tl δ u.1 ≤ δ ∧ tl δ u⁻¹.1 ≤ δ
  z : (Fin 2 → Fin n) → Option (Fin 2 → Fin n) → Germ Y 𝒱
  poles (I l) : (z I l).IsForm fun _ => B • walls I + std n (δ • 1 - w)
  agree : ∃ x, 1 - δ ≤ rank x ∧ ∀ I, ∑ l, z I l * ∑ a, const (γ l a) * G a = x
  {width : Fin 2 → ℝ}
  line : Basis Y 𝒱 width
  expr : ∀ᶠ j in 𝒱, Expr X O (line.A j)
  s : α → ∀ j, line.ι j → Bop K
  first : α
  unit : IsUnit (line.read fun j i _ => s first j i)
  comm (a) : (line.read fun j i _ => s first j i) * G a = (line.read fun j i _ => s a j i) * G first

attribute [instance] Seed.fintype

end SteinbergForms.Canonical.Folding.Cores
