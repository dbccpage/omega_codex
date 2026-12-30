import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic
import Gln.GaussianModel.Foundations.Graphs.Boxes.ThinBoxBounds
import Gln.GaussianModel.Foundations.Classes.PartialEmbeddings
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory
variable {Z : Flow}

def mass (φ : Z → ℝ) : ℝ := ∫ σ, φ σ

def comass (φ : Z → ℝ) : ℝ := ∫ σ, Z.exp σ * φ σ

def conv (φ ψ : Z → ℝ) (z : Z) : ℝ := ∫ y, φ (z * y⁻¹) * ψ y

structure IsOpenProfile (ψ : Z → ℝ) : Prop where
  nonneg : 0 ≤ ψ
  lsc : LowerSemicontinuous ψ
  bdd : BddAbove (Set.range ψ)
  compact : HasCompactSupport ψ

structure Thin (δ : ℝ) (z : Z) (α : Z → ℝ) : Prop where
  profile : IsProfile α
  le (σ) : α σ ≤ δ
  near {σ} : α σ ≠ 0 → dist σ z ≤ δ

structure Within (φ ψ : Z → ℝ) : Prop where
  profile : IsProfile φ
  continuous : Continuous φ
  lt : ∀ σ ∈ tsupport φ, φ σ < ψ σ

def Fits (ℓ : ℝ → ℝ → ℝ → ℝ) (ψ α₁ α₂ : Z → ℝ) : Prop := ∀ σ ϑ, ℓ (ψ σ) (α₁ (σ * ϑ)) ((Z.exp σ)⁻¹ * α₂ ϑ) = 0

inductive Mixed {L : Lin} (P : Class L) : ((L.Sub Unit → L.Sub Unit) → L.Sub Unit) → Prop
  | fixed {A} : P A → Mixed P fun _ => A
  | moved {B} : P B → Mixed P fun e => e B
  | inf {Φ Ψ} : Mixed P Φ → Mixed P Ψ → Mixed P fun e => Φ e ⊓ Ψ e
  | sup {Φ Ψ} : Mixed P Φ → Mixed P Ψ → Mixed P fun e => Φ e ⊔ Ψ e

structure Square (L : Lin) [World L] (Z : Flow) where
  (Const Alg Reg : Class L)
  const_neutral : Const ≤ Neutral
  const_alg : Const ≤ Alg
  alg_reg : Alg ≤ Reg
  ample : Const.Ample
  copious_alg : Alg.IsCopyClosedClass
  copious_reg : Reg.IsCopyClosedClass
  reg_step {Y' Y : L.Sub Unit} : Reg Y' → Reg Y → IsSubbundlePair Y' Y → ∀ a, Reg (step Y' Y a)
  reg_le : (∀ Y' Y : L.Sub Unit, Alg Y' → Alg Y → IsSubbundlePair Y' Y → ∀ a, Alg (step Y' Y a)) → Reg ≤ Alg
  prices : SmoothingHypothesisPrice L
  reg_smoothing {A : L.Sub Unit} : Reg A → ∀ b w, Reg (smoothing b A w)
  tr : Z → PartialRankEmbedding Alg L
  alg_tr {ι : Type} [Finite ι] {X : L.Sub ι} (u) : Alg X → Alg (tr u X)
  tr_one {ι : Type} [Finite ι] {X : L.Sub ι} : Alg X → tr 1 X = X
  tr_tr {ι : Type} [Finite ι] {X : L.Sub ι} (u z) : Alg X → tr u (tr z X) = tr (z * u) X
  tr_const {ι : Type} [Finite ι] {X : L.Sub ι} (u) : Const X → tr u X = X
  tr_perm {ι : Type} [Finite ι] {X : L.Sub ι} (u g) : Alg X → tr u (perm g X) = perm g (tr u X)
  continuous_tr {X : L.Sub Unit} : Alg X → Continuous fun u => tr u X
  Point : Type 1
  generic : Filter Point
  [neBot : generic.NeBot]
  [countableInter : CountableInterFilter generic]
  dom : Point → Class L
  val (y) : PartialRankEmbedding (dom y) L
  eventually_dom {X : L.Sub Unit} : Alg X → ∀ᶠ y in generic, dom y X
  dom_tr {y} {X : L.Sub Unit} (u) : dom y X → dom y (tr u X)
  const_val {y} {X : L.Sub Unit} : dom y X → Const (val y X)
  val_const {X : L.Sub Unit} : Const X → ∀ᶠ y in generic, val y X = X
  on_val {X : L.Sub Unit} {S} : Alg X → On S X → ∀ᶠ y in generic, On S (val y X)
  distant {Φ} : Mixed Alg Φ → ∀ᶠ y in generic, Tendsto (fun u => rk (Φ fun X => tr u X)) (cocompact Z) (𝓝 (rk (Φ fun X => val y X)))
  Div : Type
  [monoid : AddCommMonoid Div]
  degree : Div →+ ℝ
  degree_nonneg (J) : 0 ≤ degree J
  len : Div → L.Sub Unit → L.Sub Unit → ℝ
  graph : Point → (Z → ℝ) → Div
  degree_graph (y) {φ} : IsProfile φ → degree (graph y φ) = mass φ
  graph_add (y) {φ ψ} : IsProfile φ → IsProfile ψ → graph y (φ + ψ) = graph y φ + graph y ψ
  Bump : (Z → ℝ) → Prop
  genus : ℝ
  exists_bump {δ : ℝ} : 0 < δ → ∃ ψ, Bump ψ ∧ IsProfile ψ ∧ Continuous ψ ∧ Z.adj ψ = ψ ∧ 0 < ψ 1 ∧ ∀ σ, ψ σ ≠ 0 → dist σ 1 ≤ δ
  box : ℝ → ℝ → ℝ → ℝ
  isEven : Boxes.IsEven box
  box_eq_zero {a : ℝ} : a < 1 → ∃ b > 0, box 1 a b = 0

attribute [instance] Square.neBot Square.countableInter Square.monoid
variable {L : Lin} [World L]

structure Factor (C : Square L Z) where
  width : ℝ
  sites : Set Site
  T : ℝ → L.Sub Unit
  Γ : L.Sub Unit → L.Sub Unit
  van : C.Div → L.Sub Unit
  K : (Z → ℝ) → L.Sub Unit
  width_pos : 0 < width
  countable : sites.Countable
  const_T (w) : C.Const (T w)
  on_T (w) : On sites (T w)
  T_mono : Monotone T
  T_width : T width = ⊤
  const_Γ (A) : C.Const (Γ A)
  Γ_inf (A B) : Γ (A ⊓ B) = Γ A ⊓ Γ B
  Γ_const {X} : C.Const X → On sitesᶜ X → Γ X = X
  perm_Γ {g : Equiv.Perm Site} : (∀ s ∈ sites, g s = s) → ∀ A, perm g (Γ A) = Γ (perm g A)
  const_van (J) : C.Const (van J)
  on_van (J) : On sites (van J)
  rk_sections {A w} : C.Reg A → On sitesᶜ A → w ≤ width → ∀ J, width * rk (Γ A ⊓ van J ⊓ T w) = h0 ⊥ A (w - C.degree J)
  lead {B X w w'} : C.Reg B → Bdl B → On sitesᶜ B → C.Const X → On sitesᶜ X → 0 ≤ w → w ≤ w' → w' ≤ width →
    (w' - w) * exc B X - h1 ⊥ B w ≤ width * exc (Γ B ⊓ T w') (X ⊔ T w)
  excess_le_length {B X} : C.Reg B → Bdl B → On sitesᶜ B → C.Const X → On sitesᶜ X → ∀ J J',
    width * exc (Γ B ⊓ van J) (X ⊔ van (J + J')) ≤ C.len J' B X
  length_le_excess {B X} : C.Reg B → Bdl B → On sitesᶜ B → C.Const X → On sitesᶜ X → ∀ J,
    C.len J B X ≤ width * exc (Γ B) (X ⊔ van J) + h1 ⊥ B (width - C.degree J)
  alg_K (φ) : C.Alg (K φ)
  on_K (φ) : On sites (K φ)
  K_sup {φ ψ} : IsProfile φ → IsProfile ψ → K (φ ⊔ ψ) = K φ ⊓ K ψ
  tr_K {φ} : IsProfile φ → ∀ u, C.tr u (K φ) = K (Z.shift u φ)
  val_K : ∀ᶠ y in C.generic, ∀ φ, IsProfile φ → C.dom y (K φ) ∧ C.val y (K φ) = van (C.graph y φ)
  van_add_graph (J) : ∀ᶠ y in C.generic, ∀ φ, IsProfile φ → van (J + C.graph y φ) = van J ⊓ van (C.graph y φ)
  ht_bump {ψ h w} : C.Bump ψ → 0 < h → 0 ≤ w → w ≤ width → ∀ u, Bdl (K (h • Z.shift u ψ) ⊓ T w) ∧
    width * ht (K (h • Z.shift u ψ) ⊓ T w) ≤ h * Z.exp u * (w * mass ψ + C.genus * h)
  len_box {ψ α₁ α₂ B} : IsProfile ψ → IsProfile α₁ → IsProfile α₂ → Fits C.box ψ α₁ α₂ → C.Reg B → Bdl B → On sites B → B ≤ K ψ →
    ∀ᶠ y in C.generic, C.len (C.graph y α₂) B (van (C.graph y α₁)) ≤ 0
  values {A} : C.Alg A → On sitesᶜ A → ∀ ε > 0, ∃ δ > 0, ∀ α, Thin δ 1 α → exc (Γ A) (K α ⊔ A) ≤ ε * mass α
  of_values {A N} : C.Alg A → Bdl A → On sitesᶜ A → C.Const N →
    (∀ ε > 0, ∃ δ > 0, ∀ α, Thin δ 1 α → exc N (K α ⊔ A) ≤ ε * mass α) → N ≤ Γ A

variable {C : Square L Z}

structure Factor.Copy (F G : Factor C) (g : Equiv.Perm Site) : Prop where
  width : G.width = F.width
  sites : G.sites = g '' F.sites
  T (w) : G.T w = perm g (F.T w)
  Γ (A) : G.Γ (perm g A) = perm g (F.Γ A)
  van (J) : G.van J = perm g (F.van J)
  K (φ) : G.K φ = perm g (F.K φ)

namespace Square
variable (C)

class Wide : Prop where
  out {n : ℕ} : 0 < n → ∃ F : Factor C, F.width = n ∧ ∀ g, ∃ G, F.Copy G g

open Classical in
def V (ψ : Z → ℝ) (w w' : ℝ) : ℝ := if h : ∃ F : Factor C, w ≤ F.width then h.choose.width * h0 ⊥ (h.choose.K ψ ⊓ h.choose.T w) w' else 0

def defect (ψ : Z → ℝ) (a a' : ℝ) : ℝ := a * a' - C.V ψ (mass ψ + a) (comass ψ + a')

structure Fin (ψ : Z → ℝ) : Prop where
  isOpen : IsOpenProfile ψ
  bounded : ∃ c, ∀ a ≥ 0, ∀ a' ≥ 0, C.defect ψ a a' ≤ c

def E (ψ : Z → ℝ) : ℝ := sSup (Set.image2 (C.defect ψ) (.Ici 0) (.Ici 0))

class Sharp : Prop where
  out {ψ α₁ α₂} : C.Fin ψ → Continuous ψ → IsProfile α₁ → IsProfile α₂ → ∀ ε > 0, ∀ w, ∃ F : Factor C, w ≤ F.width ∧ ∃ᶠ y in C.generic,
    (∫ σ, Z.exp σ * ∫ ϑ, C.box (ψ σ) (α₁ (σ * ϑ)) ((Z.exp σ)⁻¹ * α₂ ϑ)) - ε ≤ F.width * C.len (C.graph y α₂) (F.K ψ) (F.van (C.graph y α₁))

class Subadditive : Prop where
  out {φ ψ} : C.Fin φ → C.Fin ψ → C.Fin (φ + ψ) ∧ √(C.E (φ + ψ)) ≤ √(C.E φ) + √(C.E ψ)

class Flat : Prop where
  out {ψ a} : C.Fin ψ → 0 < a → Tendsto (C.defect ψ a) atTop (𝓝 (C.E ψ))

class OneWidth : Prop where
  out {ψ a c} : IsOpenProfile ψ → 0 < a → (∀ a' ≥ 0, C.defect ψ a a' ≤ c) → C.Fin ψ

class Cancels : Prop where
  out {ψ} : C.Fin ψ → ∀ ε > 0, ∃ δ > 0, ∀ R, C.Fin R → C.E R ≤ δ → C.E ψ ≤ C.E (ψ + R) + ε

class Composes : Prop where
  out {φ ψ} : C.Fin φ → Continuous φ → C.Fin ψ → Continuous ψ → C.Fin (conv φ ψ) ∧ C.E (conv φ ψ) ≤ C.E φ * C.E ψ

end Square
end GaussianFoundations.Rules
