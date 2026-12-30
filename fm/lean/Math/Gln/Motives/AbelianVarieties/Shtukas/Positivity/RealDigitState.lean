import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology

structure Flags (W : HeightedPlaceSystem) (I : Index) (m : Motive) where
  n : I → ℕ
  k : ℕ
  a : ℕ
  top : ℕ
  le_top : 2 * a + 100 ≤ top
  x : I → ℝ
  x_pos (i) : 0 < x i
  size_x : I.HasSize x a
  three_le : 3 ≤ a
  β (τ : ℕ) (i : I) : W.Flag (Res ℤ_[2] ℤ_[2] (n i))
  P (s : I → ℝ) (τ : ℕ) (i : I) : W.Flag (Res ℤ_[2] (m.O × (Fin k → ℤ_[2])) (n i))
  Zx (s : I → ℝ) (τ : ℕ) (i : I) : W.Flag (Res ℤ_[2] m.O (n i))
  Z (δ : I → ℝ) (τ : ℕ) (i : I) : W.Flag (Res ℤ_[2] m.O (n i))
  Lo (δ : I → ℝ) (τ : ℕ) (i : I) : W.Flag (Res ℤ_[2] (m.O × (Fin k → ℤ_[2])) (n i))
  Un (τ : ℕ) (i : I) : W.Flag (Res ℤ_[2] (m.O × (Fin k → ℤ_[2])) (n i))
  T (j : ℕ) (i : I) : W.Flag (Res ℤ_[2] ℤ_[2] (n i))

namespace Flags
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (D : Flags W I m)

abbrev X (i : I) := Res ℤ_[2] (m.O × (Fin D.k → ℤ_[2])) (D.n i)

def y₂ (i : I) : D.X i →+ Res ℤ_[2] m.O (D.n i) := Res.map (D.n i) (.fst _ _ _)

def yr (l : Fin D.k) (i : I) : D.X i →+ Res ℤ_[2] ℤ_[2] (D.n i) :=
  Res.map (D.n i) (LinearMap.proj l ∘ₗ LinearMap.snd _ m.O (Fin D.k → ℤ_[2]))

def conj (g : I → GalQ) (i : I) : Res ℤ_[2] m.O (D.n i) →+ Res ℤ_[2] m.O (D.n i) := Res.map (D.n i) (m.V.conj (g i))

structure Near (δ s : I → ℝ) : Prop where
  pos (i) : 0 < δ i
  pos' (i) : 0 < s i
  le : I.Negligible (δ / s)
  ge : I.SizeLE (s / δ) D.a

abbrev At (_ : Flags W I m) (p : ℕ) (P : (I → W.Place) → Prop) : Prop := Shtuka.HoldsAtPlacesOverPrimeSequence W (fun _ => m.V) (fun _ => p) P

variable [NoisesExist] (φ : W.Fibre I)

def _root_.ShtukaTheory.Positive.times {X : I → Type} [∀ i, AddCommGroup (X i)] (c : I → ℤ) : φ.E X →+ φ.E X :=
  φ.hom fun i => c i • AddMonoidHom.id (X i)

def real (τ : ℕ) : AddSubgroup (φ.E D.X) := ⨅ l, (φ.N (D.β τ)).comap (φ.hom (D.yr l))

def Graph (τ : ℕ) (A : AddSubgroup (φ.E D.X)) : Prop := ∀ y ∈ A, φ.hom D.y₂ y = 0 → y ∈ D.real φ τ

structure Turns (c : I → ℤ) (g : I → GalQ) (Θ : I → Matrix (Fin D.k) (Fin D.k) ℝ) (s' s : I → ℝ) : Prop where
  adic : ∀ τ ≤ 3 * D.top, ∀ y ∈ φ.N (D.Zx s' τ), φ.hom (D.conj g) y ∈ φ.N (D.Zx s τ)
  both : ∀ τ ≤ 3 * D.top, ∀ y' ∈ φ.N (D.P s' τ), ∃ y ∈ φ.N (D.P s (τ + 12)),
    φ.hom D.y₂ y = times φ c (φ.hom (D.conj g) (φ.hom D.y₂ y')) ∧
    ∀ l, φ.hom (D.yr l) y = ∑ l', times φ (fun i => round (c i * Θ i l l')) (φ.hom (D.yr l') y')

structure Basic (p : ℕ) : Prop where
  state_β {τ} : τ ≤ 4 * D.top → ∀ φ : W.Fibre I, φ.State (D.β τ)
  state_T (j) (φ : W.Fibre I) : φ.State (D.T j)
  state {s τ} : (∀ i, 0 < s i) → τ ≤ 4 * D.top → ∀ φ : W.Fibre I,
    φ.State (D.P s τ) ∧ φ.State (D.Zx s τ) ∧ φ.State (D.Z s τ) ∧ φ.State (D.Lo s τ) ∧ φ.State (D.Un τ)
  times_β {τ b : ℕ} {c : I → ℤ} (φ : W.Fibre I) : τ + b ≤ 4 * D.top → I.SizeLE (fun i => c i) b →
    ∀ y ∈ φ.N (D.β τ), times φ c y ∈ φ.N (D.β (τ + b))
  cancel_β {τ τ' b : ℕ} {c : I → ℤ} (φ : W.Fibre I) : τ + b ≤ 4 * D.top → τ' ≤ 4 * D.top → I.IntSize c b →
    ∀ y ∈ φ.N (D.β τ'), times φ c y ∈ φ.N (D.β (τ + b)) → y ∈ φ.N (D.β τ)
  times_P {s} {τ b : ℕ} {c : I → ℤ} (φ : W.Fibre I) : (∀ i, 0 < s i) → τ + b ≤ 4 * D.top → I.SizeLE (fun i => c i) b →
    ∀ y ∈ φ.N (D.P s τ), times φ c y ∈ φ.N (D.P s (τ + b))
  le_real {s τ} (φ : W.Fibre I) : (∀ i, 0 < s i) → τ + 3 ≤ 4 * D.top → φ.N (D.P s τ) ≤ D.real φ (τ + 3)
  real_le {s τ} (φ : W.Fibre I) : (∀ i, 0 < s i) → τ ≤ 4 * D.top → D.real φ τ ⊓ (φ.hom D.y₂).ker ≤ φ.N (D.P s τ)
  dim_real {τ} (φ : W.Fibre I) : τ ≤ 4 * D.top → dim (D.real φ τ ⊓ (φ.hom D.y₂).ker) = D.k * τ
  dims {s τ} (φ : W.Fibre I) : (∀ i, 0 < s i) → τ ≤ 4 * D.top →
    dim (φ.N (D.P s τ)) = τ + D.k * τ ∧ dim (φ.N (D.Zx s τ)) = τ ∧ dim (φ.N (D.Z s τ)) = τ + D.a
  Map_secondCoordinate_le {s τ} (φ : W.Fibre I) : (∀ i, 0 < s i) → τ ≤ 4 * D.top → (φ.N (D.P s τ)).map (φ.hom D.y₂) ≤ φ.N (D.Zx s τ)
  le_Z {δ s τ} (φ : W.Fibre I) : D.Near δ s → τ ≤ 4 * D.top →
    φ.N (D.Zx s τ) ⊔ (φ.N (D.Lo δ τ) ⊔ φ.N (D.Un τ)).map (φ.hom D.y₂) ≤ φ.N (D.Z δ τ)
  height {s τ} : (∀ i, 0 < s i) → τ ≤ 4 * D.top → W.HeightLE (D.P s τ) (s * I.U)
  lipschitz {τ} : τ ≤ 4 * D.top → ∃ C, ∀ s s' : I → ℝ, (∀ i, 0 < s i) → (∀ i, 0 < s' i) →
    ∀ᶠ i in I.𝒰, dist (D.P s τ i) (D.P s' τ i) ≤ C * |Real.log (s i / s' i)| * √(I.U i)
  graph {δ s s' τ} : D.Near δ s → D.Near δ s' → τ ≤ 3 * D.top → let φ := W.generic I
    D.Graph φ τ (φ.N (D.P s τ) ⊔ φ.N (D.Lo δ τ) ⊔ (φ.N (D.P s' τ) ⊔ φ.N (D.Un τ)))
  fill {δ s τ} : D.Near δ s → 2 * D.a + 3 ≤ τ → τ ≤ 3 * D.top → D.At p fun ω => ∀ Δ, let φ := W.fibre I ω Δ
    φ.N (D.Z δ τ) ≤ φ.N (D.Zx s τ) ⊔ (φ.N (D.Lo δ τ)).map (φ.hom D.y₂)
  same {s s' Δ τ} : (∀ i, 0 < s i) → (∀ i, 0 < s' i) → I.HasSize (s' / s) 0 → I.Negligible (Δ * D.x / s) →
    τ ≤ 3 * D.top → D.At p fun ω => (W.fibre I ω Δ).N (D.Zx s τ) ≤ (W.fibre I ω Δ).N (D.Zx s' τ)
  fixed {s s' Δ τ} : (∀ i, 0 < s i) → (∀ i, 0 < s' i) → I.Negligible (Δ * D.x / s) → I.Negligible (Δ * D.x / s') →
    τ ≤ 3 * D.top → D.At p fun ω => let φ := W.fibre I ω Δ
    ∀ y ∈ φ.N (D.Zx s τ), φ.hom (D.conj fun i => W.frob (ω i)) y = y → y ∈ φ.N (D.Zx s' τ)

def Periodic (p : ℕ) : Prop := ∃ (f : ℕ) (c : I → ℤ) (B : ℝ) (Θ : W.Place → ℕ → Matrix (Fin D.k) (Fin D.k) ℝ),
  1 ≤ f ∧ I.IntSize c 12 ∧ (∀ ω j, (Θ ω j).transpose * Θ ω j = 1) ∧ ∀ s : I → ℝ, (∀ i, 0 < s i) → (∀ i, s i ≤ 1) →
  D.At p fun ω => ∀ Δ : I → ℝ, (∀ i, Δ i ≤ s i * Real.exp (-B * I.U i)) → ∀ j : I → ℕ, (∀ i, 1 ≤ j i) →
    let s' i := (p : ℝ) ^ (f * j i) * s i
    let g i := W.frob (ω i) ^ (f * j i)
    D.Turns (W.fibre I ω Δ) c g (fun i => Θ (ω i) (j i)) s' s ∧
    D.Turns (W.fibre I ω Δ) c g⁻¹ (fun i => (Θ (ω i) (j i)).transpose) s s'

def HasUnit (p : ℕ) : Prop := ∀ Δ : I → ℝ, (∀ i, 0 < Δ i) → I.Moderate Δ⁻¹ → D.At p fun ω => let φ := W.fibre I ω Δ
  φ.N (D.Un D.top) ≤ φ.N (D.P 1 D.top) ⊔ φ.N (D.Lo 1 D.top)

structure Constant (δ : I → ℝ) (ω : I → W.Place) : Prop where
  graph : ∀ τ ≤ D.top, D.Graph (W.fibre I ω 0) τ ((W.fibre I ω 0).N (D.P 1 τ))
  fixed : ∀ τ ≤ D.top, ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → let φ := W.fibre I ω 0
    ∀ y, φ.hom (D.conj fun i => W.frob (ω i)) (φ.hom D.y₂ y) = φ.hom D.y₂ y → (y ∈ φ.N (D.P s τ) ↔ y ∈ φ.N (D.P 1 τ))
  low {j τ} (f : ∀ i, Res ℤ_[2] ℤ_[2] (D.n i) →+ D.X i) : 2 * D.a + 3 ≤ τ → τ ≤ D.top →
    (∀ᶠ i in I.𝒰, ∀ b, D.conj (fun i => W.frob (ω i)) i (D.y₂ i (f i b)) = D.y₂ i (f i b)) →
    (W.fibre I ω 0).Mor (D.T j) (D.P 1 τ) f →
    (∀ u : ℚ, 0 < u → (W.fibre I ω 0).Mor (D.T j) (D.P (fun i => u * δ i * √(D.x i)) τ) f) ∧
    let φ := W.fibre I ω fun i => δ i * I.U i ^ 20
    (φ.N (D.T j)).map (φ.hom f) ≤ φ.N (D.P δ τ) ⊔ φ.N (D.Lo δ τ)

def Sign (v : Spot) : Prop := ∀ (x : I → m.O) (q), m.Fixed W v x q → ∀ δ : I → ℝ, (∀ i, 0 < δ i) →
  ∀ᶠ ω in I.nearly fun _ => W.anchored m.V.G v, D.Constant δ ω → ∀ᶠ i in I.𝒰, 0 ≤ q i

end Flags

def PeriodsExist [NoisesExist] (W : HeightedPlaceSystem) : Prop := ∀ (I : Index) (m : Motive) (X : Colours W) (K : ℝ)
    (F : X.RealForm m.V m.tr) (p : ℕ), X.IsCover K → p.Prime → p ∉ X.S →
  ∃ D : Flags W I m, D.Basic p ∧ (F.Full → D.HasUnit p → ¬X.Wild K p) ∧
    (¬X.Wild K p → D.Periodic p ∧ ∀ v : Spot, v.p = p → D.Sign v)

end ShtukaTheory.Positive
