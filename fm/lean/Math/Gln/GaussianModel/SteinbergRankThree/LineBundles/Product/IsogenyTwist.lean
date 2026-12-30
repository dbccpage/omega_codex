import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Defs

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Equiv
open scoped NNReal

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K]

structure Symbol (S : Set Site) where
  n : ℕ
  coeff : Fin n → Bop K
  fn : Fin n → (Fin 2 → Clˣ) → Cl
  on_coeff (k) : (coeff k).On S
  gaussian (k) : IsGaussian (fn k)

structure Twist where
  sites : Set Site
  countable : sites.Countable
  (eqn pencil : Fin 2 → Symbol K sites)
  margin : ℕ

variable {K} [AdicField σ K] {P Γ H I : Type} [Leaf P]

def Symbol.act {S} (s : Symbol K S) (J : Jets K P) (g : Perm Site) (y : P → Fin 2 → Clˣ) : J.End :=
  ∑ k, J.left (g • s.coeff k) * J.fineMul y (s.fn k)

variable [TatePeriod] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure Twist.Setup (τ : Twist K) (L : Label K P Γ H) (I : Type) where
  y : I → Fin 2 → Character P Γ
  copy : I → Perm Site
  apart : Pairwise fun a b => Disjoint (copy a '' τ.sites) (copy b '' τ.sites)
  avoid (a) : Disjoint (copy a '' τ.sites) L.allSites

namespace Twist.Setup

variable {τ : Twist K} {L : Label K P Γ H} (X : τ.Setup L I)

def eqn (a : I) (b : Fin 2) : L.End := (τ.eqn b).act L.toJets (X.copy a) fun z k => X.y a k z
def pencil (a : I) (b : Fin 2) : L.End := (τ.pencil b).act L.toJets (X.copy a) fun z k => X.y a k z

def solutions : Submodule (UnitBallSubring₆ K) L.Fun := ⨅ (a) (b), LinearMap.ker ((X.eqn a b).restrictScalars _)

def twist (N : Submodule (UnitBallSubring₆ K) L.Fun) (c : I →₀ ℕ) : Submodule (UnitBallSubring₆ K) L.Fun :=
  ⨆ (l : List (I × Fin 2)) (_ : (l.map fun e => Finsupp.single e.1 1).sum = c),
    (N ⊓ X.solutions).map ((l.map fun e => X.pencil e.1 e.2).prod.restrictScalars _)

variable [Fintype I]

def cocycle (t : ℝ) : Cocycle σ P Γ := ∏ a, ∏ k, (X.y a k).cocycle t
def weight (t : ℝ) : σ → H → P → ℝ≥0 := ∏ a, ∏ k, (X.y a k).weight t

def lat [IsFoliation P Γ H] (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) (c : I →₀ ℕ) : Submodule (UnitBallSubring₆ K) L.Fun :=
  X.twist (L.lat (j * X.cocycle τ.margin) (ρ * X.weight τ.margin)) c

structure Regular [IsLamination P Γ H] : Prop where
  commute (a b a' b') : Commute (X.pencil a b) (X.pencil a' b')
  raises : ∃ d : ℕ, ∀ a b, L.Raises (X.pencil a b) (∏ k, (X.y a k).cocycle d) (∏ k, (X.y a k).weight d)
  sectionSystem {p : Polarisation P Γ} {j ρ} (W : BasePointFreeSections P Γ H) (c) : IsGood p j ρ →
    KosExact (fun k => (W.sect k).scalar L.toCuts 1) fun S => X.lat (j * W.line.cocycle 1 ^ S.card) (ρ * W.line.weight 1 ^ S.card) c
  pencil {p : Polarisation P Γ} {j ρ} (a c) : IsGood p j ρ → KosExact (X.pencil a) fun S => X.lat j ρ (c + .single a S.card)

end Twist.Setup

def Twist.Regular (τ : Twist K) : Prop := ∀ ⦃P Γ H I : Type⦄ [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [IsLamination P Γ H] [Fintype I] {L : Label K P Γ H} (X : τ.Setup L I), X.Regular

end SteinbergRankThree.Bundles
