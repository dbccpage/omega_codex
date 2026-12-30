import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TermHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.FunctionalsAndRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BaseHypotheses

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main.AssembledFrameData
open Filter Topology Choices GaussianFoundations.Laurent Grand Grand.Variety
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Prime.Term (TestConstants Query Floor)
open Prime.Rays (IsLow Likens)
open Robustness.Covers (Cvx)
attribute [local instance] Prime.Settled.field
variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas} {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η}
  {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} {P : 𝔅.Placing δ m} {S : C.Shared 𝔸} {s : ℚ} {w : Prime.Weight C.Λ} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {ρ ι : Type} [Fintype ρ]

variable (𝔅) in
abbrev consts (n : F.ι) := ((Variety.emb (Prime.Yoneda.Bunch (𝔅.𝕊.stage.Y n).C) (Op 𝔅.home.Ω)).comp Prime.Yoneda.Bunch.incl).comp (Prime.CompatibleModelChange.root (𝔅.𝕊.stage.Y n)).j

variable (P) in
structure Placing.IsRoomy : Prop where
  strict (x) : ∃ γ : ℕ → ℝ, ∀ n, 0 < γ (F.L n) ∧ γ (F.L n) • H.1 ≤ ((P.place x).e n).1
  early (x) : ∀ j ≤ δ.W, ∃ i, (P.place x).start i + j * 2 ^ π.Δ.i = P.k x

variable (C H s ρ) in
structure Likeness where
  (w q : Deg H) (Z K : ℕ → Deg H) (β : ℕ) (ε : ℝ)
  Good : ρ → Deg H → (ℕ → Deg H) → Deg H → ∀ 𝕋, Prime.Rays.Rank (X := C.top) H 𝕋 → Prop
  nef : Cvx q ∧ Cvx (w - q) ∧ 0 < β
  solid (i) : ∃ u, Robustness.Good.IsSolid C u ∧ (∃ a > (0 : ℝ), Robustness.Good.tameSize C ≤ a • u) ∧ (Z i).1 = u ∘ C.place 0
  low : ∃ D ≥ 0, Prime.Strong.Below C.top ((C.fast + C.slow) ∘ C.place 0) D ∧ ∀ i, ∃ c : ℝ, (Z i).1 ≤ c • D
  dom (i) : ∃ c ≥ (0 : ℝ), Cvx (c • Z i + K i)
  wall (i) : (K i).1 = (C.bandData.B s - i • C.fast)⁺ ∘ C.place 0

def Likeness.ArisesFromRankFunctions (ℓ : Likeness C H s ρ) (M : ℕ) [NeZero δ.N] [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
    [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {x} (t : P.Term S s w count apart x) (u : ∀ c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) : Prop :=
  ∃ (l : ℝ) (ours : t.aim.PieceTestData t.T.V.poles (P.k x.toSpot) δ.W δ.K (18 * δ.K ^ 2 + 1) l (size + 2 : ℝ)⁻¹ δ.E u) (g : ρ → Deg H) (i : ℕ),
    letI Θ := t.aim.Θ; letI Φ m := Θ.D.h m - Θ.𝔹.h
    Θ.β ≤ ℓ.β ∧ (∀ p, IsLow Θ.𝔹.h (g p) M) ∧
    (∀ᶠ m in hyperfilter ℕ, letI e := (ℓ.β * (m + 1)) • ℓ.K i; Transport.AreSmall C.top.self {e.1} ((δ.K : ℝ)⁻¹ • Θ.D.h m) ∧ Cvx (Θ.D.h m + e)) ∧
    ∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) (O : Prime.CellChoice (𝔅.consts t.n) c),
      Prime.Strong.Spreads ℓ.Good (fun _ => ℓ.K i) (fun m => ℓ.β * (m + 1)) δ.K ℓ.ε Θ.𝔹.h Φ g O.𝕋 (ours.τ O.𝕋 (-1)) ∧
      ∀ σ, (σ = ours.τ O.𝕋 (-1) ∨ ∃ p, ℓ.Good p Θ.𝔹.h Φ (g p) O.𝕋 σ) →
        Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (O.𝕋 i) (Θ.D.ample i) (Prime.Rays.bare C.top.self H)) δ.K σ

variable (P S w) in
def Likeness.HasTerms (ℓ : Likeness C H s ρ) (M : ℕ) (r : ℝ) (Ψ : ℕ → C.T.P → ℝ) : Prop := ∀ {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)
  [NeZero δ.N] [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)] [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)],
  (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter → ∀ x : Query.Task P.place, x.A ≤ cost → ∀ D b, ∀ᶠ n in F.frame.𝒰, ∀ i, ∃ z W base : Deg H,
    (z.1 = C.fast ∘ C.place 0 ∧ W.1 = (C.bandData.B s ∘ C.place 0)⁺) ∧
    ((∃ u, Prime.Strong.Sinks C u ∧ base.1 = u ∘ C.place 0) ∧ (S.supportCondition s).Opens C.top (C.place 0) z base ∧ (S.supportCondition s).Suits C.top (C.place 0) z W base) ∧
    IsConvex (base.1 - Ψ i ∘ C.place 0) ∧ ∀ t : P.Term S s w count apart x, t.n = n ∧ t.D = D ∧ t.b = b ∧ t.base = base ∧ t.aim.Θ.β = ℓ.β →
      Placing.Term.HasRankFunctions r t (ℓ.ArisesFromRankFunctions M t)

variable (g S s ρ) in
def Judges (N₁ N₂ o M : ℕ) : Prop := ∀ J, ∀ᶠ T : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ E ≥ 1, ∀ C₀ ≥ 1, ∀ α > 0, ∃ α' > 0, ∃ ε₀ > 0, ∀ η₀ > 0, ∀ᶠ η in 𝓝[>] 0,
  ∀ (ι : Type) [Finite ι], ∀ᶠ letters in atTop, ∀ᶠ H in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ {Q} {F : C.Frame Q H} {κ a π size y K ε cost m}
    {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} (P : 𝔅.Placing ⟨J, N, W, E⟩ m) {j r w Ψ} {ω : ρ → ℝ → ℝ}, π.α = α ∧ j ≤ J → F.frame.IsFull → P.IsRoomy →
    (∀ β > 0, ∃ ℓ : Likeness C H s ρ, ℓ.β = β ∧ ℓ.ε ∈ Set.Icc 0 ε₀ ∧ (∀ᶠ n in F.frame.𝒰, IsLow (2 ^ π.Δ.i • F.frame.deg (Products.Steps.tick .one π.q 1) n) ((2 : ℝ) • ℓ.w) 1) ∧
    (∀ p, (∀ B, 0 < ω p B) ∧ Likens ι (Robustness.Degrees.coords C.dim N₁ N₂) (Prime.Term.bareRing S.B.holds (ground g)) ℓ.w ℓ.q ℓ.Z ℓ.K (fun m => ℓ.β * (m + 1)) J j o T (T + T : ℕ) ℓ.ε C₀ η₀ α' (ω p) (ℓ.Good p)) ∧
    ℓ.HasTerms P S w M r Ψ) → P.EventuallyHasRankFunctions S s r w Ψ

end FormsAsCovers.Summit.Main.AssembledFrameData
