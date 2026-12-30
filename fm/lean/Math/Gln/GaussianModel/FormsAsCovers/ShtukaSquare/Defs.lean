import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

class Sections (R : Type) extends CField R where
  sec : ℝ → AddSubgroup R
  const_mem {c : R} : c ∈ const → c ∈ sec 0
  mul_mem {a b : ℝ} {s s' : R} : s ∈ sec a → s' ∈ sec b → s * s' ∈ sec (a + b)

abbrev sec (R : Type) [Sections R] (t : ℝ) : AddSubgroup R := Sections.sec t

variable (R : Type) [Sections R]

structure Space where
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  Amb : Type
  [group : AddCommGroup Amb]
  [left : Module R Amb]
  [right : Module Λ Amb]
  [comm : SMulCommClass R Λ Amb]
  Γ : ℝ → Submodule Λ Amb
  smul_mem {a t : ℝ} {s : R} {ξ : Amb} : s ∈ sec R a → ξ ∈ Γ t → s • ξ ∈ Γ (a + t)
  finite (t) : G (Γ t) ⊥ ≠ ∞

attribute [instance] Space.ring Space.group Space.left Space.right Space.comm

namespace Space
variable {R} (Y : Space R)

def times (s : R) (X : Submodule Y.Λ Y.Amb) : Submodule Y.Λ Y.Amb := X.map (DistribSMul.toLinearMap Y.Λ Y.Amb s)

abbrev im (s : R) (t : ℝ) : Submodule Y.Λ Y.Amb := Y.times s (Y.Γ t)

def len (X : Submodule Y.Λ Y.Amb) : ℝ := (Y.G X ⊥).toReal

end Space

structure Geometry extends Space R where
  kernel {ι : Type} [Fintype ι] {g p : ι → R} {t : ℝ} {ξ : ι → Amb} : (∀ j, ξ j ∈ Γ t) → ∑ j, g j • ξ j = 0 → ∑ j, p j • ξ j ≠ 0 →
    ∃ b : ι → R, (∀ j, b j ∈ sec R t) ∧ ∑ j, g j * b j = 0 ∧ ∑ j, p j * b j ≠ 0
  solve {ι : Type} [Fintype ι] {g : ι → R} {a : R} {t : ℝ} :
    (∀ᶠ n : ℕ in atTop, G (toSpace.im a (n : ℝ)⁻¹) (⨆ j, toSpace.im (g j) (t + (n : ℝ)⁻¹)) = 0) → ∃ b : ι → R, (∀ j, b j ∈ sec R t) ∧ ∑ j, g j * b j = a
  limits : Filter ((ℕ → R) → R)
  [neBot : limits.NeBot]
  [countable : CountableInterFilter limits]
  lim_const (a : R) : ∀ᶠ L in limits, L (fun _ => a) = a
  lim_add (x y : ℕ → R) : ∀ᶠ L in limits, L (x + y) = L x + L y
  lim_mul (x y : ℕ → R) : ∀ᶠ L in limits, L (x * y) = L x * L y
  lim_norm (x : ℕ → R) : ∀ᶠ L in limits, Tendsto (‖x ·‖) (hyperfilter ℕ) (𝓝 ‖L x‖)
  lim_consts {x : ℕ → R} : (∀ n, x n ∈ consts R) → ∀ᶠ L in limits, L x ∈ consts R
  lim_sec {x : ℕ → R} {t : ℝ} : (∀ n, x n ∈ sec R t) → ∀ᶠ L in limits, L x ∈ sec R t
  lim_len {ι : Type} [Fintype ι] {x : ι → ℕ → R} {w : ℝ} (t : ℝ) : (∀ j n, x j n ∈ sec R w) →
    ∀ᶠ L in limits, Tendsto (fun n => toSpace.len (⨆ j, toSpace.im (x j n) t)) (hyperfilter ℕ) (𝓝 (toSpace.len (⨆ j, toSpace.im (L (x j)) t)))

attribute [instance] Geometry.neBot Geometry.countable

variable {R} (𝔾 : Type) [Group 𝔾] [MulSemiringAction 𝔾 R]

structure Space.Symmetric (Y : Space R) : Prop where
  const (g : 𝔾) {c : R} : c ∈ consts R → g • c = c
  sec (g : 𝔾) {t : ℝ} {s : R} : s ∈ sec R t → g • s ∈ sec R t
  len (g : 𝔾) {ι : Type} [Fintype ι] {s : ι → R} {w : ℝ} (t : ℝ) : (∀ j, s j ∈ Blur.sec R w) → Y.len (⨆ j, Y.im (g • s j) t) = Y.len (⨆ j, Y.im (s j) t)

def Space.Homogeneous (Y : Space R) (C : ℝ) : Prop :=
  ∀ ⦃w t : ℝ⦄ ⦃σ : R⦄, 0 < w → C * w ≤ w + t → σ ∈ sec R w → σ ≠ 0 → Y.G (Y.Γ (w + t)) (⨆ (g : 𝔾) (c : consts R), Y.im (c * g • σ) t) = 0

end FormsAsCovers.Blur
