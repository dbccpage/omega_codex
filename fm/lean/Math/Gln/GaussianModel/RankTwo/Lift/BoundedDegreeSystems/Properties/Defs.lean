import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.FrameHullBounds
import Gln.GaussianModel.RankTwo.Foundations.Cuts.LatticeCuts
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Minimiser
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

def Amb.HasCut (F V : Amb K P) (w γ : Weight P) (t H ε : ℝ) : Prop := ∀ S : Set Site, S.Countable → ∃ (U : Set Site) (J : _) (g : ℕ → _) (n : ℕ),
  t ≤ n * V.rank ∧ Disjoint S U ∧ Spare (F.sites ∪ U) V.sites g ∧ (∀ k, Disjoint S (g k '' V.sites)) ∧ J ≤ (F * V).source ∧ Lies (F.sites ∪ U ∪ V.sites) J ∧
    (F * V).share w H J ≤ ε ∧ (F * V).share γ H J ≤ ε ∧ H ≤ F.share w H (RankTwoForms.cut g J (.range n) F.source) + ε

namespace Kit.Data
variable (𝒦 : Kit.Data K P) (A M ε : ℝ)

structure Canonical (L : ℝ) : Prop where
  rel_eq (N) : 𝒦.rel N = (𝒦.w + 𝒦.γ).minimiser (L * 𝒦.unit N.gen) (span N.source) N.kernel
  jet_eq (N θ) : 𝒦.jet N θ = 𝒦.γ.lenMinimiser (L * 𝒦.unit N.gen) N.source (vanish N.source N.kernel fun _ => θ)

def sideFibres : Set (Set P) := range fun i => {z | 𝒦.side z = i}

structure Pure (N : Amb K P) : Prop where
  late : ∃ T F, 𝒦.Basic T ∧ Amb.Prod 𝒦.Basic F ∧ F.gen < T.gen ∧ Disjoint T.sites F.sites ∧ T * F = N
  size : N.tot + N.count ≤ 𝒦.H

def slack : ℝ := 𝒦.η / (99 * 𝒦.H ^ 4)

def Exceeds (N : Amb K P) (a : Bool → ℝ) : Prop := ∀ i, a i ∈ Icc (N.deg i) (N.deg i + 𝒦.slack ^ 3)

def Counted (N : Amb K P) : Prop := ∃ a, 𝒦.Exceeds N a ∧ N.Counts 𝒦.w 𝒦.γ 𝒦.sideFibres (𝒦.unit N.gen) (a true) (a false) M ε

structure Knife (i : Bool) (S : Set Site) (V : Amb K P) : Prop where
  valid : V.Valid
  disjoint : Disjoint S V.sites
  source : V.source = 1
  gen : V.gen = 0
  deg : V.deg i = A
  deg' : V.deg (!i) = 0
  cut {F} : 𝒦.Basic F → F.deg i ∈ Ioc 0 𝒦.H → F.sites ⊆ S → F.HasCut V 𝒦.w 𝒦.γ (F.deg i / A) 𝒦.H (𝒦.slack ^ 3)
  counted {N} : 𝒦.Pure N → N.sites ⊆ S → 𝒦.Counted M ε (N * V)
  matched {N} : i = true → 𝒦.Pure N → N.sites ⊆ S → ∃ a, 𝒦.Exceeds N a ∧ N.Matches V 𝒦.γ (𝒦.unit N.gen) (a true) (a false) A M ε

structure BoundedDegreeHypotheses : Prop extends 𝒦.Stock, 𝒦.Canonical (4 * M ^ 2) where
  η_le : 𝒦.η ≤ 1
  le_A : (99 * 𝒦.H ^ 4 / 𝒦.η) ^ 3 ≤ A
  le_M : 2 * A ≤ M
  ε_pos : 0 < ε
  ε_le : M ^ 9 * ε ≤ 1
  old {N} : Amb.Prod 𝒦.Basic N → 𝒦.w.IsMeanExchangeable fun z => span N.source ⊓ N.kernel z
  counted {N} : 𝒦.Pure N → 𝒦.Counted M ε N
  share_le {N i t X} : 𝒦.Pure N → t ∈ Icc 0 𝒦.H → X ≤ N.source →
    N.share 𝒦.γ ((𝒦.page i).mass * t / 2) X ≤ 𝒦.H * N.share (𝒦.page i) t X + 𝒦.η
  exists_knife (i) {S : Set Site} : S.Countable → ∃ B V, (99 * 𝒦.H ^ 4 / 𝒦.η) ^ 3 ≤ B ∧ 2 * B ≤ M ∧ 𝒦.Knife B M ε i S V
  exists_square {θ} {S : Set Site} : θ ∈ Ioc 0 𝒦.H → S.Countable → ∃ (D W : Amb K P) (a : Bool → ℝ), D.Valid ∧ W.Valid ∧ Disjoint D.sites W.sites ∧
    Amb.Prod 𝒦.Basic (D * W) ∧ Disjoint S (D * W).sites ∧ (D * W).gen = 0 ∧ (D * W).count ≤ 9 ∧ (∀ i, (D * W).deg i = θ ∧ a i ∈ Ioc θ (θ + 1)) ∧
    D.Counts 𝒦.w 𝒦.γ 𝒦.sideFibres (𝒦.unit 0) (a true) (a false) M ((a true - θ) * (a false - θ) * ε)

end Kit.Data
end RankTwoForms.Lift
