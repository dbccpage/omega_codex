import Gln.GaussianModel.RankTwo.Heights.Frames.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.IteratedCuts
import Mathlib.Order.Filter.Pointwise

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField Pointwise

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  (𝓢 : Surface K Q.P) (i : Fin 2)

def lattices : Submonoid (Samp K Q.P) :=
  .closure {X | ∃ (N A B : _) (_ : HasLim B), (S.surf.map f).V.field A ∧ Q.Values 𝓢.w A B ∧ Q.Values 𝓢.g A B ∧ sampledSystem₂ N B = X}

structure IsAlg (X : Samp K Q.P) : Prop where
  mem : X ∈ lattices 𝓢
  rank (z) : X.rank z = 𝓢.w X.rank
  pos : 0 < 𝓢.w X.rank

structure Absorbs (y : Fin 2 → ℝ) (ξ : ℝ) (t : Finset (Sys Ω)) (T : Samp K Q.P) (κ : ℝ) : Prop where
  isAlg : IsAlg 𝓢 T
  pos : 0 < κ
  hull {Z Y Λ} : Z ∈ t → Z.Over S.const ⊤ → Q.IsLattice 𝓢.w (sysOver S f Z) Y → 0 ≤ Λ →
    (T * Y).hull 𝓢.w (Λ * κ) ≤ (S.hull Z y Λ + ξ * Λ) * (κ * (𝓢.w T.rank * Z.rank))

def Adds (y y' : Fin 2 → ℝ) (ε : ℝ) (X : Samp K Q.P) : Prop :=
  ∀ t, ∃ t', ∀ ⦃ξ T κ⦄, Absorbs 𝓢 y ξ t' T κ → Absorbs 𝓢 y' (ξ + ε) t (X * T) κ

def under (a : Fin 2 → ℝ) : Filter (Samp K Q.P) :=
  𝓟 {X | IsAlg 𝓢 X} ⊓ ⨅ (y) (y') (ε > 0) (_ : ∀ i, 0 < y i ∧ y i + a i < y' i), 𝓟 {X | Adds 𝓢 y y' ε X}

def pads (a : Fin 2 → ℝ) : Filter (Samp K Q.P × ℝ) := ⨅ (y) (ξ > 0) (t) (_ : ∀ i, a i < y i), 𝓟 {p | Absorbs 𝓢 y ξ t p.1 p.2}

def IsFlat (γ μ : ℝ) (X : Samp K Q.P) : Prop := (1 - γ) * (μ * 𝓢.w X.rank) ≤ (X.map red).hull 𝓢.w μ

def axis : Grids K 𝓢.w := ![𝓢.grids, 𝓢.grids.swap] i

structure IsCuttingBlock (ε : ℝ) (V : Samp K Q.P) (A : ℝ) : Prop where
  isAlg : IsAlg 𝓢 V
  size : V.size = 1
  plain : ∃ s, Q.plain s = V ∧ Member.degree s i.rev ≤ ε
  large : ε⁻¹ ≤ A
  fine : 𝓢.w V.rank * A ≤ ε
  fills : ∃ τ ≤ ε / A, ∃ η ≤ ε, (axis 𝓢 i).FillsRow V A τ η

structure IsRuler (c ε : ℝ) (L : Samp K Q.P) : Prop where
  rank : L.HasRank 𝓢.w (𝓢.w L.rank)
  pos : 0 < 𝓢.w L.rank
  hull : ∃ t, ∀ p > 0, ∀ᶠ q in atTop, ∀ ⦃y ξ T κ Λ⦄, y i = p → y i.rev = q → Absorbs 𝓢 y ξ t T κ → 0 ≤ Λ →
    (T * L).hull 𝓢.w Λ ≤ ((p + c + ε) * q * κ + (ξ + ε) * Λ) * (𝓢.w T.rank * 𝓢.w L.rank)

def HasWideGeneratingCuts (V : Samp K Q.P × ℝ) (c ε : ℝ) : Prop := (∃ L, IsRuler 𝓢 i c ε L ∧ L.HasCut 𝓢.w V.1 (c / (𝓢.w V.1.rank * V.2)) (𝓢.w L.rank) ε) ∧
  ∃ L, IsRuler 𝓢 i c ε L ∧ (L.map red).HasCut 𝓢.w (V.1.map red) (c / (𝓢.w V.1.rank * V.2)) (𝓢.w L.rank) ε

def cuttingBlockFilter : Filter (Samp K Q.P × ℝ) := ⨅ ε > 0, 𝓟 {V | IsCuttingBlock 𝓢 i ε V.1 V.2} ⊓
  (⨅ (y) (_ : ∀ k, 0 < y k), 𝓟 {V | Adds 𝓢 y (fun k => y k + (Pi.single i V.2 : _ → ℝ) k + ε) ε V.1}) ⊓
    ⨅ c > 0, 𝓟 {V | HasWideGeneratingCuts 𝓢 i V c ε}

def Cuttable (V : Fin 2 → Samp K Q.P × ℝ) (c : Fin 2 → ℝ) (H ε : ℝ) (X : Samp K Q.P) : Prop :=
  ∀ (N : Space K Q.P) (M : Fin 2 → Space K Q.P) (g : Fin 2 → ℕ → Equiv.Perm Site) (n : Fin 2 → ℕ) (U : Set Site), N.Valid → N.toSample₂ = X →
    (∀ i, (M i).Valid ∧ (M i).toSample₂ = (V i).1 ∧ n i * ((M i).rank * (V i).2) ≤ c i) → U.Countable → (∀ k, g 0 k '' (M 0).sites ⊆ U) →
    Spare N.sites (M 0).sites (g 0) → Spare (N.sites ∪ U) (M 1).sites (g 1) →
    ∃ J : Fin 2 → K.Sub Unit, On (N.sites ∪ (M 0).sites) (J 0) ∧ On (N.sites ∪ U ∪ (M 1).sites) (J 1) ∧
      (∀ i, J i ≤ N.source ∧ 𝓢.w.share (N * M i).kernel (J i) ≤ ε * (N * M i).rank) ∧
      (1 - ε) * H ≤ N.share 𝓢.w (fun _ => H) (lat (cut (g 1) (J 1) (.range (n 1)) (cut (g 0) (J 0) (.range (n 0)) N.source)))

def late (a : Fin 2 → ℝ) : Filter (Samp K Q.P × ℝ) :=
  pads 𝓢 a ⊓ (under 𝓢 a).comap Prod.fst ⊓ ⨅ (θ > 0) (ε > 0), 𝓟 {p | p.1.BalancedAt 𝓢.w θ ε (a 0 * a 1 * p.2)}

structure ExactFrameFilterProperties : Prop where
  fits : 𝓢.Fits Q
  knives_neBot (i : Fin 2) : (cuttingBlockFilter 𝓢 i).NeBot
  obeys {a ε} : (∀ i, 0 < a i) → 0 < ε → ∃ᶠ X in late 𝓢 a, 𝓢.Obeys X.1 (a 1) (a 0) ε
  cuts {a H ε} : (∀ i, 0 < a i) → 0 < H → 0 < ε → ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∀ᶠ X in late 𝓢 a,
    Cuttable 𝓢 ![V, V'] (fun i => (1 - ε) * a i) H ε X.1
  mul {a b} : (∀ i, 0 < a i) → (∀ i, 0 < b i) → Tendsto (fun p => (p.1.1 * p.2.1, p.2.2)) ((late 𝓢 a).curry (late 𝓢 b)) (late 𝓢 (a + b))
  mul_cuttingBlock (i : Fin 2) {a θ ε} : (∀ i, 0 < a i) → 0 < θ → 0 < ε →
    ∀ᶠ V in cuttingBlockFilter 𝓢 i, ∀ᶠ X in late 𝓢 a, (X.1 * V.1).BalancedAt 𝓢.w θ ε (V.2 * a i.rev * X.2)
  mul_cuttingBlocks {a θ ε} : (∀ i, 0 < a i) → 0 < θ → 0 < ε →
    ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∀ᶠ X in late 𝓢 a, (X.1 * V.1 * V'.1).BalancedAt 𝓢.w θ ε (V.2 * V'.2 * X.2)

end RankTwoForms.Heights.ExactFrameFilter
