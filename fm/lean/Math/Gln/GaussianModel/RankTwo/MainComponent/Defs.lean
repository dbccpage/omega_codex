import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic
import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Finset Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type}

def Grids.Alike {w : Weight P} (G : Grids K w) : Prop := ∀ᶠ C in G.filter, ∀ (r r') (F : (C.γ → K.Sub Unit) → (C.γ → P) → ℝ),
  (G.mean fun ω => F ((C.cone ω).ker r) (C.pt ω r)) = G.mean fun ω => F ((C.cone ω).ker r') (C.pt ω r')

variable (K P) in
structure Surface where
  (w g : Weight P)
  [isMean : w.IsMean]
  [isMean' : g.IsMean]
  plane : P → Lattices.Lat
  law {φ : Lattices.Lat → ℝ} : Measurable φ → Bdd φ → (w fun z => φ (plane z)) = ∫ Λ, φ Λ
  grids : Grids K w
  gauss : grids.Gauss g
  base : grids.Ω → Lattices.Lat
  plane_pt : ∀ᶠ C in grids.filter, ∀ ω r c, plane (C.pt ω r c) = base ω
  diagonal : ∀ᶠ C in grids.filter, ∀ ω, (C.cone ω).HasDiagonal
  multiplies : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ C in grids.filter, ∀ ω c, (C.cone ω).Multiplies c η
  alike : grids.Alike
  alike_swap : grids.swap.Alike

attribute [instance] Surface.isMean Surface.isMean'

abbrev Level := SimpleFunc Lattices.Lat ℝ

instance : Coe ℝ Level := ⟨.const _⟩

variable (K P I) in
structure Fam where
  source : I → K.Sub Unit
  kernel : I → P → K.Sub Unit
  [hasLim (i) : HasLim (kernel i)]

attribute [instance] Fam.hasLim

def Fam.familySample (N : Fam K P I) (i : I) : Samp K P := RankTwoForms.sampledSystem₂ (N.source i) (N.kernel i)
def Fam.ker (N : Fam K P I) (i : I) (z : P) : K.Sub Unit := N.source i ⊓ N.kernel i z
def Fam.lat (N : Fam K P I) (i : I) : K.Mod Unit := ValuedField.lat (N.source i)

instance : Mul (Fam K P I) := ⟨fun N V => ⟨fun i => N.source i ⊓ V.source i, fun i z => N.kernel i z ⊔ V.kernel i z⟩⟩

def Fam.times (N : Fam K P I) (E : I → K.Sub Unit) : Fam K P I := ⟨fun i => N.source i ⊓ E i, N.kernel⟩

structure Fam.IsSupportedOn (N : Fam K P I) (S : I → Set Site) : Prop where
  source (i) : GaussianFoundations.On (S i) (N.source i)
  kernel (i z) : GaussianFoundations.On (S i) (N.kernel i z)

variable (𝓢 : Surface K P) (𝒰 : Ultrafilter I)

def Grids.Determined {w : Weight P} (G : Grids K w) (N : Fam K P I) (Y : I → K.Mod Unit) (Θ d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r t, d ≤ C.γ.mass t →
    (G.mean fun ω => C.len (Y i ⊓ C.van (N.ker i) ω {r} t Θ) (C.van (N.ker i) ω {r} univ Θ)) ≤ ε * w (N.familySample i).rank

namespace Surface
variable (X : I → Samp K P) (κ : I → ℝ) (a b : ℝ)

structure Even : Prop where
  rank_eq (i z) : (X i).rank z = 𝓢.w (X i).rank
  rank_pos (i) : 0 < 𝓢.w (X i).rank

structure Rect : Prop extends 𝓢.Even X where
  fst_nonneg : 0 ≤ a
  snd_nonneg : 0 ≤ b
  rows : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ M, (X i).Iso M → 𝓢.grids.RowBound M (b + ε)
  columns : ∀ ε > 0, ∀ᶠ i in 𝒰, 𝓢.grids.swap.RowBound (X i) (a + ε)
  fills : ∀ ε > 0, ∀ᶠ i in 𝒰, 𝓢.grids.Fills (X i) (a - ε) (b - ε) ε
  sees : ∀ᶠ i in 𝒰, 𝓢.gauss.Sees (X i) (b + 1)
  old (i) : (X i).HasMeanExchangeableKernel 𝓢.g
  points_condition (i) : (X i).HasMeanExchangeableKernel 𝓢.w
  steady (i) : ∀ k ≥ 0, ∀ Y ≤ lat (X i).source, ∃ c, Tendsto (fun z => len Y (twist k (lat (X i).source) ⊔ sub ((X i).kernel z))) 𝓢.g.ae (𝓝 c)

structure Flat : Prop extends 𝓢.Rect 𝒰 X a b where
  fst_pos : 0 < a
  snd_pos : 0 < b
  unit_pos (i) : 0 < κ i
  le_hull : ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, (a * b - ε) * (κ i * 𝓢.w (X i).rank) ≤ (X i).hullAt 𝓢.w θ (a * b * κ i)
  hull_le : ∀ θ > 0, ∀ Λ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, (X i).hullAt 𝓢.w θ (Λ * κ i) ≤ (a * b + ε) * (κ i * 𝓢.w (X i).rank)

structure Stock (p : (I → Samp K P) → ℝ → ℝ → Prop) : Prop where
  flat {X : I → Samp K P} {a b : ℝ} : p X a b → 𝓢.Flat 𝒰 X κ a b
  block {X : I → Samp K P} {a b A : ℝ} : p X a b → 0 < A → ∃ V, 𝓢.Rect 𝒰 V A 0 ∧ p (X * V) (a + A) b
  mirror {X : I → Samp K P} {a b B : ℝ} : p X a b → 0 < B → ∃ V, 𝓢.Rect 𝒰 V 0 B ∧ p (X * V) a (b + B)
  separate {m : Level} {ε : ℝ} : 0 ≤ m → 0 < ε → ∃ C, ∀ ⦃X a b⦄, p X a b → C ≤ a → C ≤ b → ∀ᶠ i in 𝒰, ∀ N A [HasLim A], sampledSystem₂ N A = X i →
    let σ := 𝓢.w.lenShare (vanish (lat N) A fun z => m (𝓢.plane z))
    ∀ Y ≤ lat N, ∃ J ≤ Y, Y ≲ J ∧ σ J ≤ ε * 𝓢.w (X i).rank ∧ len Y J ≤ a * b * κ i * (σ Y + ε * 𝓢.w (X i).rank)

def IsFrame : Prop := ∃ p, 𝓢.Stock 𝒰 κ p ∧ p X a b

variable (N : Fam K P I) (Y J : I → K.Mod Unit) (m : Level) (k : ℝ)

def share : ℝ := limUnder (𝒰 : Filter I) fun i => 𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) (Y i) / 𝓢.w (N.familySample i).rank

def gaussShare : ℝ := limUnder (𝒰 : Filter I) fun i => 𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) (Y i) / 𝓢.w (N.familySample i).rank

def LengthLe (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in 𝒰, Y i ≲ J i ∧ len (Y i) (J i) ≤ (c + ε) * (κ i * 𝓢.w (N.familySample i).rank)

structure Has : Prop where
  le : J ≤ N.lat
  points : 𝓢.share 𝒰 N J m = 0
  gauss : 𝓢.gaussShare 𝒰 N J k = 0

def dim : ℝ := sInf {c | ∃ J, 𝓢.Has 𝒰 N J m k ∧ 𝓢.LengthLe 𝒰 κ N Y J c}

end Surface

def density (a b k τ : ℝ) : ℝ := (τ + a - k)⁺ * (τ + b - k)⁺

class Rows : Prop where
  rows {N : Fam K P I} {a b Y k Θ} : 𝓢.Rect 𝒰 N.familySample a b → 𝓢.Has 𝒰 N Y 0 k → 0 ≤ k → 0 ≤ Θ → 𝓢.grids.Determined 𝒰 N Y Θ (Θ + b - k)
  columns {N : Fam K P I} {a b Y k Θ} : 𝓢.Rect 𝒰 N.familySample a b → 𝓢.Has 𝒰 N Y 0 k → 0 ≤ k → 0 ≤ Θ → 𝓢.grids.swap.Determined 𝒰 N Y Θ (Θ + a - k)
  exponent {N : Fam K P I} {a b Y k} : 𝓢.Rect 𝒰 N.familySample a b → 𝓢.Has 𝒰 N Y 0 k → 𝓢.Has 𝒰 N Y (k - min a b : ℝ) k

class OppositeSectionBounds : Prop where
  dim_le_row {N : Fam K P I} {κ a b Y} {m : Level} {c t : ℝ} : 𝓢.IsFrame 𝒰 N.familySample κ a b → Y ≤ N.lat → (∀ Λ, m Λ ∈ Set.Icc 0 t) →
    (∀ ε > 0, ∀ᶠ i in 𝒰, ∃ᶠ C in 𝓢.grids.filter, ∃ r,
    (𝓢.grids.mean fun ω => C.rowLen (N.ker i) (Y i) (m (𝓢.base ω)) r ω) ≤ (c + ε) * 𝓢.w (N.familySample i).rank) → 𝓢.dim 𝒰 κ N Y m 0 ≤ (a + t) * c
  dim_le {N : Fam K P I} {κ a b Y k} {m : Level} {c} : 𝓢.IsFrame 𝒰 N.familySample κ a b → 𝓢.Has 𝒰 N Y 0 k → 0 ≤ k → 0 ≤ m → 0 ≤ c →
    (∀ Λ, 0 < m Λ → density a b k (m Λ) ≤ c) → 𝓢.dim 𝒰 κ N Y m k ≤ c * 𝓢.share 𝒰 N Y m
  raise {N : Fam K P I} {κ a b k} {m m' : Level} : 𝓢.IsFrame 𝒰 N.familySample κ a b → 0 ≤ k → 0 ≤ m → m ≤ m' →
    𝓢.dim 𝒰 κ N N.lat m' k ≤ 𝓢.dim 𝒰 κ N N.lat m k + ∫ Λ, ∫ τ in m Λ..m' Λ, density a b k τ

class Maximum : Prop where
  gaussShare_le {N : Fam K P I} {a b Y} {m : Level} : 𝓢.Rect 𝒰 N.familySample a b → Y ≤ N.lat → 0 ≤ m → 𝓢.gaussShare 𝒰 N Y (∫ Λ, m Λ) ≤ 𝓢.share 𝒰 N Y m

class Curve : Prop where
  le_dim {b k : ℝ} {m : Level} : 0 < b → 0 ≤ m → ∫ Λ, max (m Λ) (k - b) ≤ k → ∀ ε > 0, ∀ᶠ a in atTop, ∀ (N : Fam K P I) κ, 𝓢.IsFrame 𝒰 N.familySample κ a b →
    a * ((∫ Λ, ∫ τ in 0..m Λ, (τ + b - k)⁺) - ε) ≤ 𝓢.dim 𝒰 κ N N.lat m k - 𝓢.dim 𝒰 κ N N.lat 0 k
  dim_le {b k : ℝ} {m : Level} : 0 < b → 0 ≤ m → (∀ Λ, (∫ Λ, m Λ) - b ≤ m Λ) → ∫ Λ, m Λ ≤ k → ∀ ε > 0, ∀ᶠ a in atTop, ∀ (N : Fam K P I) κ Y,
    𝓢.IsFrame 𝒰 N.familySample κ a b → 𝓢.Has 𝒰 N Y m 0 → 𝓢.dim 𝒰 κ N Y 0 k ≤ a * ((k - ∫ Λ, m Λ) * 𝓢.gaussShare 𝒰 N Y k + ε)

class Lines : Prop where
  matching {N V : Fam K P I} {S κ a b A Y k} : 𝓢.IsFrame 𝒰 N.familySample κ a b → 𝓢.Rect 𝒰 V.familySample A 0 → 𝓢.IsFrame 𝒰 (N * V).familySample κ (a + A) b → N.IsSupportedOn S →
    V.IsSupportedOn Sᶜ → (∀ i, Lies (S i) (Y i)) → Y ≤ N.lat → 0 ≤ k → A * 𝓢.dim 𝒰 κ N Y 0 k ≤ (a + b) * 𝓢.dim 𝒰 κ (N * V) (Y ⊓ V.lat) 0 k
  dim_le {N : Fam K P I} {κ a b Y k} {m : Level} : 𝓢.IsFrame 𝒰 N.familySample κ a b → 𝓢.Has 𝒰 N Y m 0 → 0 ≤ m → (∀ Λ, (∫ Λ, m Λ) - b ≤ m Λ) → ∫ Λ, m Λ ≤ k →
    𝓢.dim 𝒰 κ N Y 0 k ≤ (a + b) * (k - ∫ Λ, m Λ) * 𝓢.gaussShare 𝒰 N Y k

class Exact : Prop where
  dim_eq {N : Fam K P I} {κ a b k} {m : Level} : 𝓢.IsFrame 𝒰 N.familySample κ a b → k ≤ min a b → (∀ Λ, m Λ ∈ Set.Icc 0 k) →
    𝓢.dim 𝒰 κ N N.lat m k = a * b * k - ∫ Λ, ∫ τ in m Λ..k, density a b k τ

end RankTwoForms.Component
