import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Isotropy
import Gln.GaussianModel.SteinbergForms.Frames.Width.SystemWidth

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem Width.eventually_pos : ∀ᶠ w : Width in atTop, w.Pos := (eventually_ge_atTop 1).mono fun _ => Width.pos_one.mono

theorem DimGroup.tendsto_vol (G : DimGroup) : Tendsto G.vol atTop atTop := tendsto_atTop.2 fun b => by
  filter_upwards [eventually_ge_atTop fun _ => max b 1] with w l
  grw [← G.vol_mono (fun _ => by simp) l, G.vol_const, ← le_self_pow₀ le_sup_right (by simpa using G.m_pos.ne'), ← le_max_left]

namespace Variety.Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)

@[irreducible] def floor (τ : ℝ) (A : Ω.Sub Unit) : Ω.Sub Unit := greatestMax (fun Y => v.const Y) fun Y => τ * rk Y - exc Y A

structure IsEquation (δ : ℝ) (ψ Ψ : Cell G) (Y A : Ω.Sub Unit) : Prop where
  pos : 0 < exc ⊤ A
  holds : v.acts ψ Y A ≤ δ * exc ⊤ A
  cuts : (exc ⊤ A - v.acts Ψ Y A) * Ψ.area ≤ (1 + δ) * exc ⊤ A * ψ.area

def Isolates (δ : ℝ) (w : Width) (ψ β : Cell G) (Y A : Ω.Sub Unit) : Prop :=
  ∀ T ∈ v.frames, w ≤ T.width → ∀ U : Set Site, U.Countable → Disjoint T.sites U → On (T.sites ∪ U)ᶜ Y → On (T.sites ∪ U)ᶜ A →
    ∃ C D Y', v.const C ∧ v.const D ∧ v.field Y' ∧ On (T.sites ∪ U)ᶜ C ∧ On Uᶜ D ∧ On (T.sites ∪ U)ᶜ Y' ∧ D ≤ T.space ∧
      rk C ≤ exc ⊤ A ∧ exc ⊤ (C ⊔ A) ≤ δ * exc ⊤ A ∧ exc Y' Y ≤ δ * exc ⊤ A ∧
        exc D (T.K v.pt β ⊔ A ⊓ T.space) ≤ δ * exc ⊤ A * (T.unit * β.area) ∧
          exc (C ⊓ T.space) (D ⊔ Y' ⊓ T.space) ≤ (1 + δ) * exc ⊤ A * (T.unit * ψ.area)

def KeepsShares (δ : ℝ) (U : Set Site) (A C : Ω.Sub Unit) (σ : ℝ → Ω.Sub Unit) : Prop :=
  ∀ Y, v.const Y → On Uᶜ Y → |(∫ τ in 0..1, exc Y (σ τ)) - exc Y A * exc ⊤ C| ≤ δ * (exc ⊤ A * exc ⊤ C)

structure Matches (ε K : ℝ) (ψ : Cell G) (M : Ω.Sub Unit) (σ Z : ℝ → Ω.Sub Unit) : Prop where
  le : ∫ τ in 0..1, exc (σ (τ / K)) (v.shade ψ τ M) ≤ ε * exc ⊤ M
  ge : ∫ τ in 0..1, exc (v.shade ψ τ M) (σ (τ / K) ⊔ Z τ) ≤ ε * exc ⊤ M

structure IsShade (F : SubField Ω) (ψ : Cell G) (c : ℝ) (M : Ω.Sub Unit) (σ : ℝ → Ω.Sub Unit) : Prop where
  mem (τ) : F (σ τ)
  on {U} : On U M → ∀ τ, On U (σ τ)
  mono : Monotone σ
  integral : ∫ τ in 0..1, exc ⊤ (σ τ) = exc ⊤ M
  stable {τ Y} : 0 ≤ τ → F Y → c * (v.acts ψ (σ τ ⊔ Y) M - v.acts ψ Y M) ≤ τ * exc (σ τ) Y

def Spread (ε b : ℝ) (w : Width) (X : Sys Ω) : Prop := ∃ a, v.Within ε a X ∧ ∀ i, a ≤ b * w i

namespace Spread

variable {v} {ε δ b c : ℝ} {w : Width} {X Y : Sys Ω} (h : v.Spread ε b w X)
include h
omit [IsRich Ω]

theorem «over» : X.Over v.const v.field := let ⟨_, k, _⟩ := h; k.over

theorem mono (p : w.Pos) (e : ε ≤ δ) (l : b ≤ c) : v.Spread δ c w X :=
  let ⟨a, k, m⟩ := h; ⟨a, k.mono e le_rfl, fun i => (m i).trans (mul_le_mul_of_nonneg_right l (p i).le)⟩

theorem mul (k : v.Spread δ c w Y) : v.Spread (ε + δ) (b + c) w (X * Y) :=
  let ⟨_, x, l⟩ := h; let ⟨_, y, m⟩ := k; ⟨_, x.mul y, fun i => by linarith [l i, m i]⟩

theorem hull_le {T : Frame Ω G P} {u : Width} (y : v.HasWidth Y u) (m : T ∈ v.frames) (l : T.width + u ≤ c • w) (p : 0 < δ) : ∀ᶠ α : Cell G in G.thin,
    ∀ Λ ≥ 0, α.area * (v.pad T α * (Y * X)).hull v.const (Λ / α.area) ≤ (c + b) ^ (2 * G.m) * G.vol w + δ + (δ + ε) * Λ := by
  obtain ⟨a, ⟨-, Z, z, k⟩, le⟩ := h
  filter_upwards [(y.mul z).hull_le T.width_pos p, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α h f n Λ o
  have q := Cell.area_pos.2 n
  grw [((k.mul_left y.over).mul_left (v.over_pad m f n)).hull_le (by positivity), mul_add, h T m rfl Λ o, ← G.vol_smul,
    G.vol_mono (b := (c + b) • w) (add_nonneg T.width_pos.le (y.mul z).nonneg) fun i => by have := l i; simp at this ⊢; linarith [le i]]
  exact le_of_eq (by field)

end Spread

end Variety.Var

end SteinbergForms
