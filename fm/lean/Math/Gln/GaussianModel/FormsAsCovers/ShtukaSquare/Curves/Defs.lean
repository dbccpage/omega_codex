import Gln.GaussianModel.AllRanks.Laplacian.Main
import Gln.GaussianModel.AllRanks.Ball.Main
import Gln.GaussianModel.AllRanks.Chain.Green
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
variable {E : Type} [VField E] {n : ℕ} [NeZero n]

abbrev V (n : ℕ) := Fin n → 𝔸

def TranslateVolumeLe (B : Set (V n)) (M : ℝ) (S : Set (V n)) : Prop := ∀ w, volume {a ∈ B | w + a ∈ S} ≤ .ofReal M

structure Far (B : Set (V n)) (δ : ℝ) (ν : Measure (V n)) : Prop where
  prob : IsProbabilityMeasure ν
  le {S} : MeasurableSet S → ∀ u ∈ B, ν.real S ≤ ν.real ((· + u) ⁻¹' S) + δ

def Similar (α₀ α : Profile (FarGroup n)) : Prop := ∃ g : V n ≃ₜ+ V n, ∀ u, α (shift u) = α₀ (shift (g u))

structure IsLattice (N : (lin E).Sub Unit) (Λ : E) : Prop where
  int : 0 ≤ v Λ
  le : ran Λ ≤ N

def length (η : ℝ) (X : (lin E).Sub Unit) (Λ : E) : ℝ := lenQuot η X Λ / η

def Inside (η ε : ℝ) (X Y : (lin E).Sub Unit) : Prop := ∀ Λ, IsLattice X Λ → length η Y Λ ≤ ε

variable (E) in
structure Jets (α : Profile (FarGroup n)) (W : ℝ) where
  line : Maass.Curve (lin E) (FarGroup n) (FarGroup n)
  [isLine : line.IsLine]
  frame : Maass.Frame (lin E) (FarGroup n) (FarGroup n)
  mem : frame ∈ line.frames
  width : frame.width = W
  pos : 0 < α.mass
  wide : 2 * α.mass ≤ W

attribute [instance] Jets.isLine

namespace Jets
variable {α α' : Profile (FarGroup n)} {W : ℝ} (J : Jets E α W) (J' : Jets E α' W) (η δ M : ℝ) (B : Set (V n))

def N : (lin E).Sub Unit := J.frame.K 0
def K (a : V n) : (lin E).Sub Unit := J.frame.K (α.about (shift a))
def unit : ℝ := J.frame.unit * α.mass

def share (Λ : E) (a : V n) : ℝ := length η (J.K a) Λ / J.unit
def share₂ (Λ : E) (a b : V n) : ℝ := length η (J.K a ⊔ J'.K b) Λ / (J.unit * J'.unit)

def Sound (ν : Measure (V n)) : Prop :=
  ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → length η ⊥ Λ / rk J.N - δ * rk Z ≤ ∫ a, J.share η Λ a ∂ν

def Even : Prop := ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → ∃ m, TranslateVolumeLe B M {a | δ * rk Z < |J.share η Λ a - m|}

def Even₂ : Prop := ∀ Z Λ, On (J.frame.sites ∪ J'.frame.sites)ᶜ Z → IsLattice (J.N ⊓ J'.N ⊓ Z) Λ → ∀ d,
  ∃ m, TranslateVolumeLe B M {a | δ * rk Z < |J.share₂ J' η Λ a (a + d) - m|}

structure Large (Λ : E) : Prop extends IsLattice (J.N ⊓ J'.N) Λ where
  disjoint : Disjoint J.frame.sites J'.frame.sites
  large : (1 - δ) * (rk J.N * rk J'.N) ≤ length η ⊥ Λ

def Small (Λ : E) (a b : V n) : Prop := ∀ u ∈ B, ∀ u' ∈ B, J.share₂ J' η Λ (a + u) (b + u') ≤ δ

end Jets

instance ballSpace [HasPure E] (F : FunField (lin E) (FarGroup n)) [F.Line] [F.Closed] : Ball.Space F.Space := { n, A := F.Rat, L := F.laplacian }

def IsChainOf (A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)) (c : Chain n) : Prop :=
  ∃ (L : Type) (_ : VField L) (_ : HasPure L) (φ : E →ᵥ L) (F : FunField (lin L) (FarGroup n)) (_ : F.Line) (_ : F.Closed) (e : A.Ext F.curve),
    e.pt 1 = 0 ∧ (∀ T ∈ A.frames, e.frame T ∈ F.var.frames) ∧ (∀ X : (lin E).Sub Unit, e.emb X = F.emb (linEmb φ.toOpHom X)) ∧
      c.fwd.green = Ball.shell F.Space

def Sparse (c : Chain n) (K : Set (V n)) (f : ℝ) : Prop := ∀ s, c.fwd.green s f (K \ {0}) = 0

def TranslateEnergyLe (c : Chain n) (K : Set (V n)) (φ : Ball.CompactlySupportedFunctions n) (H : ℝ) : Prop :=
  ∃ f, Sparse c K f ∧ ∀ t w, (∫ u, φ.cor φ u ∂c.fwd.green f t) - ∫ u, φ.cor φ (w + u) ∂c.fwd.green f t ≤ H

variable (n) in
def deep : Filter (Chain n × ℝ) := .generate {s | ∃ K, ∃ (φ : Ball.CompactlySupportedFunctions n) (ε : ℝ), IsCompact K ∧ φ.Nonneg ∧ Test.IsTest φ ∧ 0 < ε ∧
  s = {p | 0 < p.2 ∧ TranslateEnergyLe p.1 K φ (ε * p.2)}}

def Collides (c : Chain n) (K : Set (V n)) (τ : ℝ) (u : V n) : Prop := ∃ e f, u ∈ c.fwd.stab e ∧ Sparse c K f ∧ τ ≤ (c.fwd.green e f).real {0}

variable (α₀ : Profile (FarGroup n)) (U : Set (V n))

def SchwarzClaim : Prop := ∀ δ > 0, ∃ C, ∀ α, Similar α₀ α → ∀ B, IsCompact B → ∃ K, IsCompact K ∧
  ∀ (E : Type) [VField E] W (J : Jets E α W) c, IsChainOf J.line c → ∀ η > 0, ∀ u, Collides c K (C * η) u →
    TranslateVolumeLe B (C * W) {a | ¬Inside η (δ * J.unit) (J.K (a + u)) (J.K a)}

def LiouvilleClaim : Prop := ∀ δ > 0, ∃ C > 0, ∀ α, Similar α₀ α → ∀ W B, IsCompact B → ∀ᶠ p in deep n,
  ∀ (E : Type) [VField E] (J : Jets E α W), IsChainOf J.line p.1 → J.Even p.2 δ (C * W) B ∧
    ∀ J' : Jets E α W, J'.line = J.line → Disjoint J.frame.sites J'.frame.sites → J.Even₂ J' p.2 δ (C * W) B

def BoundaryClaim : Prop := ∀ W, ∃ (B : Set (V n)) (k : ℕ) (C : ℝ), IsCompact B ∧ ∀ α α', Similar α₀ α → Similar α₀ α' →
  ∃ K, IsCompact K ∧ ∃ s ∈ deep n, ∀ S, IsCompact S → ∃ s' ∈ deep n,
    ∀ (E : Type) [VField E] (J : Jets E α W) (J' : Jets E α' W) c c' η, IsChainOf J.line c → IsChainOf J'.line c' → (c, η) ∈ s → (c', η) ∈ s' →
    ∀ ν ν', Far B (1 / 50) ν → Far B (1 / 50) ν' → J.Sound η (1 / 50) ν → J'.Sound η (1 / 50) ν' →
    ∀ u ∈ S, (∀ j ∈ Ioo 0 k, j • u ∉ U) → ∀ Λ z z', J.Large J' η 2⁻¹ Λ →
      (∀ a ∈ B, ∀ j < k, J.Small J' η (1 / 50) U Λ (z + a + j • u) (z' + a + j • u)) → ¬Collides c K (C * η) u

def LabelsClaim : Prop := ∃ C > 0, ∃ U₀ ∈ 𝓝 (0 : V n), ∀ W ≥ 1, ∃ δ > 0, ∃ B, IsCompact B ∧
  ∀ g h : V n →+ V n, g ≠ .id _ → (∀ a ∈ B, g a - a ∈ U₀ ∧ h (g a) - a ∈ U₀) → ∃ A : Finset (V n),
    ∀ α α', Similar α₀ α → Similar α₀ α' → ∃ s ∈ deep n,
    ∀ (E : Type) [VField E] (J : Jets E α W) (J' : Jets E α' W) c c' η, IsChainOf J.line c → IsChainOf J'.line c' → (c, η) ∈ s → (c', η) ∈ s →
    ∀ ν ν', Far B δ ν → Far B δ ν' → J.Sound η δ ν → J'.Sound η δ ν' →
    ∀ r Λ Λ' z z', C * W * r ^ 2 ≤ 1 → J.Large J' η r Λ → J.Large J' η r Λ' →
      ¬∀ a ∈ A, J.Small J' η δ U Λ (z + h (g a)) (z' + a) ∧ J.Small J' η δ U Λ' (z + h a) (z' + a)

end FormsAsCovers.Blur.Curves
