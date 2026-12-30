import Gln.GaussianModel.RankTwo.Heights.Frames.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Defs
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

def pairAt (δ r : ℝ) (u : MainLog) : Member × Member := (skew δ r * ratio u, (skew δ r).mirror * ratio u)

structure Huge.Fits (ℋ : Huge S j) (𝓢 : Surface ℋ.K ℋ.Q.P) : Prop where
  w_eq : 𝓢.w = ℋ.Q.w
  g_eq : 𝓢.g = ℋ.γ
  plane_eq : 𝓢.plane = ℋ.Q.plane
  fits : 𝓢.Fits ℋ.Q.toSample
  steady : ℋ.Q.Steady ℋ.Q.w

def Legs.HasExactFrames (𝓛 : Legs S j) (𝓢 : Surface 𝓛.K 𝓛.Q.P) : Prop := ∀ P : (δ r κ : ℝ) → MainLog → Samp 𝓛.K 𝓛.Q.P → Prop,
  (∀ (I : Type) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (δ r κ : I → ℝ) (u : I → MainLog) (M : I → _), (∀ i, 0 < δ i ∧ 0 < r i ∧ u i ∈ legBox 𝓛.lo 𝓛.hi) →
    Tendsto δ 𝒰 (𝓝 0) → 𝓢.Bases (Q := 𝓛.Q.toSample) 𝒰 (fun i => pairAt (δ i) (r i) (u i)) M (fun i => κ i / (u i).1.exp) →
      ∃ i, P (δ i) (r i) (κ i) (u i) (M i)) →
  ∀ z > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∃ᶠ p in bases S j z, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∃ M, 𝓛.Holds u p.1 M ∧ P δ r p.2 u M.toSample₂

variable (S) in
structure IsPieceBase (t : Finset (Sys Ω)) (σ z ε : ℝ) (O : Sys Ω) (κ : ℝ) : Prop extends S.variety.IsBaseAt t (σ * z) z ε O κ where
  piece : ∃ s, IsPieceOf S.const O (S.prod s) ∧ σ * (S.prod s).rank ≤ O.rank ∧ Member.total s ≤ z

variable (Ω) in
structure Stage where
  (w ε δ r κ : ℝ)
  O : Sys Ω

def Stage.n (x : Stage Ω) : ℕ := ⌊x.w / x.δ⌋₊

variable (S) in
def Stage.base (x : Stage Ω) : Sys Ω := x.O * S.prod (blocks x.δ x.r x.n x.n)

variable (S) in
def stages : Filter (Stage Ω) := (𝓝[>] 0).bind fun w => (𝓝[>] 0).bind fun ε => (𝓟 (Ioi 0)).bind fun σ => (𝓝[>] 0).bind fun z =>
  (𝓝[>] 0).bind fun δ => atTop.bind fun r => atTop.bind fun t => (𝓟 {p : _ × _ | IsPieceBase S t σ z ε p.1 p.2}).map fun p => ⟨w, ε, δ, r, p.2, p.1⟩

structure Huge.IsSeed (ℋ : Huge S j) (x : Stage Ω) (u : MainLog) (M : Space ℋ.K ℋ.Q.P) : Prop extends ℋ.Holds u ((fn S j).sysMap (x.base S)) M where
  iso : ∃ Z, ℋ.Reduces u ((fn S j).sysMap x.O) Z ∧ (∀ z, Z.rank z = x.O.rank) ∧ (Z * ℋ.plain u (blocks x.δ x.r x.n x.n)).Iso M.toSample₂
  flat : ((x.base S).hull S.const (x.w * x.w * x.κ) - x.ε * x.κ) * M.rank ≤ (M.toSample₂.map ValuedField.red).hull ℋ.Q.w (x.w * x.w * x.κ)

end RankTwoForms.Heights
