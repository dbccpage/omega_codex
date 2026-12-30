import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.FiniteTestFunction
import Gln.GaussianModel.SteinbergForms.Unitary.Building.Hecke

noncomputable section
namespace SteinbergForms.Definite
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing
open IsLattice (Periodic)
open Unitary.Building (periods mean)
open scoped MatrixGroups
variable [Datum] {p : ℕ} [Fact p.Prime]

structure HassePrinciple : Prop where
  pow (a : F) : (∀ v : Place F, (ℓ : NumberField.RingOfIntegers F) ∉ v.asIdeal → ∃ b : v.adicCompletion F, b ^ n = algebraMap F _ a) → ∃ b, b ^ n = a
  two : ℓ = 2 → ¬8 ∣ n

structure IsHarmonic (φ : AllPlacesGroup → ℝ) : Prop where
  continuous : Continuous φ
  periodic : Periodic Γ.diag φ
  level (g) : Minors.faceStabiliser .univ ≤ periods fun x : LocalSL => φ (g, x)
  mean_eq (g s) : mean s (fun x : LocalSL => φ (g, x)) = 0

def steinberg (e : LeafGroup → ℝ) : Submodule ℝ (AllPlacesGroup → ℝ) :=
  .span ℝ {f | ∃ φ, IsHarmonic φ ∧ (fun x => ∫ g : G, e (G.toGc g) * φ (x * (g, 1))) = f}

def image (e : LeafGroup → ℝ) : Submodule ℂ (NormOneGroup D FullAdeleRing → ℂ) :=
  .span ℂ {f | ∃ φ : NormOneGroup D FullAdeleRing → ℂ, Continuous φ ∧ Periodic (NormOneGroup.of (B := D) FullAdeleRing) φ ∧ (fun x => ∫ g, e (Full.toGc g) * φ (x * g)) = f}

def act (e : LeafGroup → ℝ) (φ : (Full D)ˣ → ℂ) (x : (Full D)ˣ) : ℂ := ∫ g : NormOneGroup D FullAdeleRing, e (Full.toGc g) * φ (x * g)

structure IsIwahori (a : Mat ℚ_[p]) : Prop where
  le (i j) : ‖a i j‖ ≤ 1
  lt {i j} : j < i → ‖a i j‖ < 1
  diag (i) : ‖a i i‖ = 1

structure Wide where
  group : Subgroup (Full D)ˣ
  le_units : group ≤ CM.units
  level : ∃ N ≠ 0, steady N ≤ group
  finite {N} : N ≠ 0 → ((steady N).subgroupOf group).FiniteIndex
  onto (c) : ∃ h ∈ group, CM.det h = c
  real {h} (r) : h ∈ group → LeafGroup.conj (Full.toAddr h) (realFactor.incl r) = realFactor.incl r
  p : ℕ
  [prime : Fact p.Prime]
  P : SplitPrime D p
  iwahori {h} : h ∈ group → ∃ c : ℚ_[p], IsIwahori (c • (P.full.glAt h).1)

attribute [instance] Wide.prime

structure IsTame (e : LeafGroup → ℝ) : Prop where
  continuous : Continuous e
  le : ∃ b : LeafGroup → ℝ, Integrable b ∧ ∀ᶠ v in 𝓝 1, ∀ u, |e u| ≤ b (v * u)

structure IsTest (U : Wide) (e : LeafGroup → ℝ) : Prop extends IsTame e where
  isFinite : Minors.IsFinite e
  finite : FiniteDimensional ℂ (image e)
  symm (u) : e u⁻¹ = e u
  keeps {h} (u) : h ∈ U.group → e (LeafGroup.conj (Full.toAddr h) u) = e u
  twist {α : realFactor.R ≃ₜ* realFactor.R} (u) : KeepsCosets realFactor.U α → e (realFactor.extend α u) = e u
  central {g : NormOneGroup D FullAdeleRing} (u) : Full.Scalar g.1 → e (u * Full.toGc g) = e u
  level : ∃ N ≠ 0, ∀ u, ∀ g ∈ NormOneGroup.level D ∅ N, e (u * Full.toGc g) = e u
  support : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral →
    ∀ g : NormOneGroup D FullAdeleRing, e (Full.toGc g) ≠ 0 → P.full.glAt g ∈ integralGL ℚ_[p]
  iwahori_support {g : NormOneGroup D FullAdeleRing} : e (Full.toGc g) ≠ 0 → IsIwahori (U.P.full.glAt g).1
  iwahori_level {k : SL(n, ℚ_[U.p])} (u) : IsIwahori k.1 → e (u * Full.toGc (U.P.full.sl k)) = e u

structure Family (U : Wide) (e : LeafGroup → ℝ) (a : Place F → ℂ) where
  r : ℕ
  b : Fin (r + 1) → Place F → ℂ
  φ : Fin (r + 1) → (Full D)ˣ → ℂ
  isForm (j) : IsForm (b j) (φ j)
  norm_eq (j) : ∀ᶠ v in cofinite, (pnorm v).Prime → ‖b j v‖ = ‖a v‖
  finrank_le : Module.finrank ℂ (image e) ≤ r + 1
  independent : LinearIndependent ℂ fun j (x : NormOneGroup D FullAdeleRing) => act e (φ j) x
  first : b 0 = a
  lives {h} : h ∈ U.group → ∃ x : NormOneGroup D FullAdeleRing, act e (φ 0) (x * h) ≠ 0

end SteinbergForms.Definite
