import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.WeightLattice
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaFunctions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Defs

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory
open scoped NNReal

def KosExact {R V A ι : Type*} [Ring R] [AddCommGroup V] [Module R V] [SetLike A V] [LinearOrder ι] (q : ι → Module.End R V)
    (M : Finset ι → A) : Prop := ∀ x : Finset ι → V, (∀ S, x S ∈ M S) → kos q x = 0 → ∃ y : Finset ι → V, (∀ S, y S ∈ M S) ∧ kos q y = x

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q Γ H : Type} [Leaf P]

def sqrtN (i : σ) : ℕ := (expo 1 i).sqrt

def IsNearMult (F : σ → P → Cl) : Prop := ∃ f, IsMult f ∧ IsNull fun i z => F i z - f i z

open Classical in
@[irreducible] def Jets.times (J : Jets K P) (F : σ → P → Cl) : J.End := if h : IsNearMult F then J.mul h.choose else 0

def Jets.fineMul [Monoid Q] (J : Jets K P) (u : P → Q) (f : Q → Cl) : J.End := J.times fun i z => f (u z ^ sqrtN i)

variable (Q) in
class IsTorus [Monoid Q] [Leaf Q] : Prop where
  isFn_pow (n : ℕ) : IsFn ⊥ fun y : Q => y ^ n
  pow_mem {y : Q} {R} (n : ℕ) : y ∈ region Q R → y ^ n ∈ region Q (n * R)
  finite : (generators Q).Finite

def Akin (ρ τ : σ → H → P → ℝ≥0) : Prop := ∀ δ > 0, Close δ ρ τ

def bulk (t : ℝ) (i : σ) (_ : H) (_ : P) : ℝ≥0 := size t i

variable [TopologicalSpace H] [MeasureSpace H]

def IsNearWeight (ρ : σ → H → P → ℝ≥0) : Prop := ∀ δ > 0, ∃ τ, IsWeight τ ∧ Close δ ρ τ

def Cuts.Avoids (L : Cuts K P H) (a : Bop K) : Prop := ∃ S, a.On S ∧ Disjoint S (L.sites ∪ L.chart.sites)

variable [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure Label.Raises (L : Label K P Γ H) (Φ : L.End) (k : Cocycle σ P Γ) (τ : σ → H → P → ℝ≥0) : Prop where
  near : IsNearWeight τ
  mem {j s} : s ∈ L.sections j → Φ s ∈ L.sections (j * k)
  le {ρ s} : IsWeight ρ → L.Le s ρ → ∀ ε > 0, L.Le (Φ s) (bulk ε * (ρ * τ))

variable [TatePeriod]

variable (P Γ) in
@[ext] structure _root_.SteinbergRankThree.Bundles.Character where
  toFun : P → Clˣ
  hom : Γ →* Period
  isFn : IsFn ⊥ toFun
  smul (γ z) : toFun (γ • z) = hom γ • toFun z

end SteinbergRankThree.Lam

namespace SteinbergRankThree.Bundles.Character
open Maass Half Lam
open scoped NNReal

variable [Datum] [TatePeriod] {σ : Scale} {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] (u : Character P Γ)

instance : CoeFun (Character P Γ) fun _ => P → Clˣ := ⟨toFun⟩

def cocycle (t : ℝ) : Cocycle σ P Γ := (Torus.polarisation.cocycle t).comap u.hom u u.isFn u.smul

def weight (t : ℝ) (i : σ) (_ : H) (z : P) : ℝ≥0 := (ℓ : ℝ≥0) ^ (expo t i * Torus.val (u z) ^ 2)

end SteinbergRankThree.Bundles.Character
