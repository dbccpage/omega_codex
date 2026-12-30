import Gln.GaussianModel.RankTwo.Lift.SmallCubes
import Gln.GaussianModel.RankTwo.Descent.Modules.FieldLimit
import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HullAsTest

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Heights Lattices

@[irreducible] def zone (k : ℕ) : Set Site := .range fun n => Infinite.natEmbedding Site (k.pair n)

theorem countable_zone (k) : (zone k).Countable := by unfold zone; exact Set.countable_range _

theorem infinite_zone (k) : (zone k).Infinite := by
  unfold zone; exact Set.infinite_range_of_injective fun _ _ h => by simpa using h

theorem disjoint_zone (i k : ℕ) (h : i ≠ k := by decide) : Disjoint (zone i) (zone k) := by
  simp [zone, Set.disjoint_range_iff, h]

abbrev reserved : Set Site := zone 1 ∪ zone 2 ∪ zone 3 ∪ zone 4 ∪ zone 5

theorem countable_reserved : reserved.Countable := by simp [countable_zone]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

variable (Ω) in
structure SubspacePairCondition where
  U : Set Lattices.Lat
  (A A' : Ω.Sub Unit)
  (ρ ρ' Λ m : ℝ)
  measurable : MeasurableSet U
  on_A : On (zone 1) A
  on_A' : On (zone 3) A'
  pos : 0 < Λ

def SubspacePairCondition.rank (q : SubspacePairCondition Ω) : ℝ := (1 - rk q.A) * (1 - rk q.A')

structure SubspacePairCondition.Fits (q : SubspacePairCondition Ω) (𝒮 : Sizes S j) (Γ Γ' : E.Sub Unit) : Prop where
  neutral_fst : 𝒮.neutral Γ
  neutral_snd : 𝒮.neutral Γ'
  on_fst : On (zone 1 ∪ zone 2) Γ
  on_snd : On (zone 3 ∪ zone 4) Γ'
  rk_fst : rk Γ ≤ q.ρ * (1 - rk q.A)
  rk_snd : rk Γ' ≤ q.ρ' * (1 - rk q.A')

variable (S) in
structure Pad where
  N : S.const.lin.Sub Unit
  A : Ω.Sub Unit
  (v err : ℝ)
  on_N : On (zone 1) N
  on_A : On (zone 1) A

def Pad.rank (Z : Pad S) : ℝ := exc (S.const.incl Z.N) Z.A

variable (𝓛 : Legs S j) (s : Finset (SubspacePairCondition Ω)) (t : Finset (Pad S))

structure Frame where
  N : E.Sub Unit
  A : (Fun E).Sub Unit
  (κ r : ℝ)
  pos : 0 < κ
  r_pos : 0 < r
  rank : exc (Fun.const E N) A = r
  neutral : 𝓛.neutral N
  field : (surface S j).field A
  le : A ≤ Fun.const E N
  off_source : On reservedᶜ N
  off : On reservedᶜ A
  B : MainLog → 𝓛.Q.P → 𝓛.K.Sub Unit
  values (u) : 𝓛.Values u A (B u)
  b : Ω.Sub Unit → 𝓛.Q.P → 𝓛.K.Sub Unit
  values' (A) : 𝓛.Values 0 (fn S j A) (b A)
  (Γ Γ' : SubspacePairCondition Ω → E.Sub Unit)
  fits : ∀ q ∈ s, q.Fits 𝓛.toSizes (Γ q) (Γ' q)
  R : Pad S → E.Sub Unit

variable {𝓛 s} in
structure Frame.Good (F : Frame 𝓛 s) (ε θ Θ : ℝ) (Y : E.Sub Unit) (u : MainLog) : Prop where
  share : ∀ Z ∈ t, 𝓛.Q.w.share (fun z => F.B u z ⊔ F.b Z.A z) (𝓛.emb u (F.R Z)) ≤ F.r * (Z.err + ε)
  excessModLe : ∀ Z ∈ t, excMod Θ (𝓛.emb u Y ⊓ 𝓛.emb 0 (j Z.N)) (𝓛.emb u (F.R Z)) ≤ F.κ * F.r * (Z.rank * Z.v + ε)
  fills : ∀ q ∈ s, F.κ * F.r * (q.rank * q.m - ε) * θ ≤ (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)).lenHull (q.Λ * F.κ)
    (lat (𝓛.emb u (Y ⊓ (F.Γ q ⊓ F.Γ' q)))) fun z => sub (F.B u z ⊔ F.b (q.A ⊔ q.A') z) ⊔ ball θ

def HasModules : Prop := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∃ (F : Frame 𝓛 s) (C : ℕ), 1 ≤ ε * F.κ ∧ ∀ᶠ Θ : ℝ in atTop, ∃ (Y : E.Sub Unit) (a : MainLog) (b : ℝ),
  Y ≤ F.N ∧ On reservedᶜ Y ∧ 𝓛.BothSizesLeCost (Θ ^ C) Y ∧ |rk Y - 2 * (F.κ * F.r)| ≤ ε * (F.κ * F.r) ∧ 0 < b ∧ legCube a b ⊆ legBox 0 1 ∧ 1 ≤ b * Θ ^ C ∧
    MeasureTheory.volume.real {u ∈ legCube a b | ¬F.Good t ε θ Θ Y u} ≤ ε * third b

structure Net where
  l : Filter ℕ
  size : ℕ → ℕ
  point (c : ℕ) : Fin (size c + 1) → G

namespace Net
variable (𝒩 : Net)

abbrev w (c : ℕ) : Weight (Fin (𝒩.size c + 1)) := .uniform _

abbrev P : Type := Σ c, Fin (𝒩.size c + 1)

abbrev most : Filter 𝒩.P := Descent.inMean 𝒩.l 𝒩.w

variable (S j) in
abbrev value (x : 𝒩.P) (m : Member) : E.Sub Unit := j (S.const.toLin (S.value (𝒩.point x.1 x.2) m))

variable (S j) in
abbrev Values {ι : Type} [Finite ι] (A : (Fun E).Sub ι) (a : 𝒩.P → E.Sub ι) : Prop :=
  Tracks 𝒩.most (fun _ => (Fun.const E).invOn) (𝒩.value S j) (fun m => fn S j (S.member m)) a A

structure IsGenericEquidistributed : Prop where
  le : 𝒩.l ≤ atTop
  generic : TendsToType 𝒩.most (fun _ => (Fun.const E).invOn) (𝒩.value S j) fun m => fn S j (S.member m)
  law {α : Type} [Finite α] (p : α → Equiv.Perm Site) (m : α → Member) : ∀ q ∈ s, ∀ θ > 0, ∀ ε > 0, ∀ᶠ c in 𝒩.l, ∀ X,
    |(𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U) fun z => exc X (redMod θ (blockOf (𝓛.Q.value z) p m))) -
      (𝒩.w c).restrict {k | ↑(𝒩.point c k) ∈ q.U} fun k => exc X (redMod θ (𝓛.emb 0 (blockOf (𝒩.value S j ⟨c, k⟩) p m)))| ≤ ε

end Net

structure Chart (α : Type) [Fintype α] where
  r : ℝ
  pos : 0 < r
  (Γ Γ' : SubspacePairCondition Ω → E.Sub Unit)
  fits : ∀ q ∈ s, q.Fits 𝓛.toSizes (Γ q) (Γ' q)
  M : SubspacePairCondition Ω → E.Sub α
  neutral (q) : 𝓛.neutral (M q)
  on_M (q) : On (zone 5) (M q)
  rk_M (q) : q.Λ * rk (M q) ≤ 2 * (Fintype.card α * r)

open Classical in
variable {𝓛 s} in
structure Chart.IsStage {α : Type} [Fintype α] (𝒞 : Chart 𝓛 s α) (g : α → G) (a : Ω.Sub Unit → α → E.Sub Unit) (ε θ Θ : ℝ)
    (ker : α → E.Sub Unit) (rel : Pad S → E.Sub Unit) : Prop where
  on_ker (k) : On (zone 0) (ker k)
  on_rel : ∀ Z ∈ t, On (zone 0 ∪ reserved) (rel Z)
  rank (k) : 1 - rk (ker k) ≤ 𝒞.r
  excessLeHalfAdd : ∀ Z ∈ t, exc (j Z.N) (rel Z) ≤ Z.rank * Z.v / 2 + ε
  share : ∀ Z ∈ t, ∑ k, excMod Θ (𝓛.emb 0 (rel Z)) (𝓛.emb 0 (ker k ⊔ a Z.A k)) ≤ Fintype.card α * 𝒞.r * (Z.err + ε)
  fills : ∀ q ∈ s, Fintype.card α * 𝒞.r * (q.rank * q.m / q.Λ - ε) ≤
    excMod θ (𝓛.emb 0 ((𝒞.Γ q ⊓ 𝒞.Γ' q).tens (𝒞.M q))) (𝓛.emb 0 (kernels fun k => if ↑(g k) ∈ q.U then ker k ⊔ a (q.A ⊔ q.A') k else ⊤))

end RankTwoForms.Lift.Near
