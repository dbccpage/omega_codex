import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.GradedFamilies
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.IsogenyBaseChange
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.IsogenyTwist
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory Equiv
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

structure IsDiffuse (t : Bop K) (S : Set Site) : Prop where
  on_sites : t.On S
  norm_le : ‖t‖ ≤ 1
  shift : ∃ g : (Bop K)ˣ, g.1.On S ∧ ‖g.1‖ ≤ 1 ∧ g * t = (t + 1) * g

variable [AdicField σ K] [Tate]

variable (K) in
structure TwistData₂ (B J : Type) where
  i : Bop K
  u : B → Coeffs (Bop K)
  t : J → Bop K
  pencil : J → Pencil B
  sites : B ⊕ J → Set Site
  countable (k) : (sites k).Countable
  apart : Pairwise fun k l => Disjoint (sites k) (sites l)
  sq : i ^ 2 = -1
  on_i : i.On ∅
  norm_i : ‖i‖ ≤ 1
  isIsogeny (b) : (u b).IsIsogeny (algebraMap Cl _ Tate.t)
  on_u (b) : ∀ a ∈ (u b).entries, a.On (sites (.inl b))
  norm_u (b) : ∀ a ∈ (u b).entries, ‖a‖ ≤ 1
  diffuse (j) : IsDiffuse (t j) (sites (.inr j))

variable {B J P Γ H : Type} [Leaf P] {R G : Type*} [Ring R] [AddCommMonoid G]

def finePoint (L : Jets K P) (y : P → Clˣ) : Pt L.End :=
  ⟨L.fineMul y fun w => (Tate.point w).x₀, L.fineMul y fun w => (Tate.point w).x₁, L.fineMul y fun w => (Tate.point w).η⟩

namespace TwistData₂
variable (D : TwistData₂ K B J)

section
variable (L : Jets K P) (y : B → P → Clˣ)

def point (b : B) (f : Bool) : Pt L.End := ((D.u b).map L.left).point (finePoint L (y b)) f

def eqn (b : B) : L.End := (finePoint L (y b)).η - (D.point L y b false).η

def segre (j : J) : Matrix (Fin 2) (Fin 2) L.End :=
  (D.point L y (D.pencil j).a (D.pencil j).flavour).segre ((D.point L y (D.pencil j).b (D.pencil j).flavour).turn (L.left D.i ^ (D.pencil j).n))

def z (j : J) (k : Fin 2) : L.End := D.segre L y j 0 k + L.left (D.t j) * D.segre L y j 1 k

variable [Module R L.Fun] [SMulCommClass L.End R L.Fun]

variable (R) in
def solutions : Submodule R L.Fun := ⨅ b, LinearMap.ker (DistribSMul.toLinearMap R L.Fun (D.eqn L y b))

def twist (N : Submodule R L.Fun) (c : J →₀ ℕ) : Submodule R L.Fun := spread (D.z L y) (N ⊓ D.solutions R L y) c
end

def margin [Fintype B] [Fintype J] (d : B → G) : G := ∑ j, 4 • (d (D.pencil j).a + d (D.pencil j).b) + ∑ b, 2 • d b

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure Fits (L : Label K P Γ H) (y : B → Character P Γ) (T : G → Submodule (UnitBallSubring₆ K) L.Fun) (d : B → G) : Prop where
  avoid (k) : Disjoint (D.sites k) L.allSites
  left {a : Bop K} : a.On (⋃ k, D.sites k) → ‖a‖ ≤ 1 → HasDeg T (L.left a) 0
  net (b) : IsNet T (finePoint L.toJets (y b)).x (d b)
  deg (b) : HasDeg T (finePoint L.toJets (y b)).η (2 • d b)
  finite (a) : dim (.span (Bop K)ᵐᵒᵖ (T a : Set L.Fun)) ≠ ⊤

end TwistData₂

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

variable (σ P Γ H) in
def LatticeDegree : Type := Additive (⟨⟨{a : Cocycle σ P Γ × (σ → H → P → ℝ≥0) | IsNefApproximable a.1 a.2}, IsNefApproximable.mul⟩, IsNefApproximable.one⟩ : Submonoid _)
  deriving AddCommMonoid

namespace LatticeDegree
omit [Tate]
variable (a b : LatticeDegree σ P Γ H) {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {α : Type*}

def mk (h : IsNefApproximable j ρ) : LatticeDegree σ P Γ H := Additive.ofMul ⟨(j, ρ), h⟩
def cocycle : Cocycle σ P Γ := (Additive.toMul a).1.1
def weight : σ → H → P → ℝ≥0 := (Additive.toMul a).1.2
theorem isFair_twist : IsNefApproximable a.cocycle a.weight := (Additive.toMul a).2

@[simp] theorem cocycle_mk (h : IsNefApproximable j ρ) : (mk h).cocycle = j := rfl
@[simp] theorem weight_mk (h : IsNefApproximable j ρ) : (mk h).weight = ρ := rfl
@[simp] theorem cocycle_zero : (0 : LatticeDegree σ P Γ H).cocycle = 1 := rfl
@[simp] theorem weight_zero : (0 : LatticeDegree σ P Γ H).weight = 1 := rfl
@[simp] theorem cocycle_add : (a + b).cocycle = a.cocycle * b.cocycle := rfl
@[simp] theorem weight_add : (a + b).weight = a.weight * b.weight := rfl
@[simp] theorem cocycle_nsmul (n : ℕ) : (n • a).cocycle = a.cocycle ^ n := rfl
@[simp] theorem weight_nsmul (n : ℕ) : (n • a).weight = a.weight ^ n := rfl

@[simp] theorem cocycle_sum (s : Finset α) (a : α → LatticeDegree σ P Γ H) : (∑ k ∈ s, a k).cocycle = ∏ k ∈ s, (a k).cocycle := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem weight_sum (s : Finset α) (a : α → LatticeDegree σ P Γ H) : (∑ k ∈ s, a k).weight = ∏ k ∈ s, (a k).weight := by
  induction s using Finset.cons_induction <;> simp [*]

end LatticeDegree
end SteinbergRankThree.Isogeny
