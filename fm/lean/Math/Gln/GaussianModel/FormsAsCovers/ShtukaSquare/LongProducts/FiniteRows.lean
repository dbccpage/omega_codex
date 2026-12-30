import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.StructureModule
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes

namespace FormsAsCovers.Blur.Long
open GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety Grand.Toric FormsAsCovers.Blur.True
open scoped Pointwise

variable {K F σ α : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ}

inductive IsProduct [DecidableEq α] (N : α → Set F) : (α → ℕ) → Set F → Prop
  | one : IsProduct N 0 1
  | mul {a : α → ℕ} {M : Set F} (j : α) (g : 𝔖) : IsProduct N a M → (∀ x ∈ N j, ∀ y ∈ M, g • x ⫫ y) → IsProduct N (a + Pi.single j 1) ((g • ·) '' N j * M)

variable (X : Tower K F late σ d)

noncomputable def size (M : Set (UltraPower F late)) (t : σ → ℚ) : ℝ := (Rk (⨆ f ∈ M, X.im f (real t)) ⊥).toReal

structure IsRow (N : Set (UltraPower F late)) : Prop where
  finite : N.Finite
  unit : ∃ s ∈ N, IsUnit s
  sec : ∃ a, N ⊆ X.𝒜 a

def HasVolume [DecidableEq α] (N : α → Set (UltraPower F late)) (a : α → ℕ) (t : σ → ℚ) (v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ M, IsProduct N (m • a) M → |size X M (m • t) / m ^ (d * Fintype.card σ) - v| ≤ ε

structure HasVolumes : Prop where
  form {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {N : α → Set (UltraPower F late)} {T : β → σ → ℚ} : (∀ j, IsRow X (N j)) → (∀ i, Pos (T i)) →
    ∃ c : (Fin (d * Fintype.card σ) → α ⊕ β) → ℝ, 0 ≤ c ∧ ∀ (a : α → ℕ) (b : β → ℕ), b ≠ 0 → HasVolume X N a (∑ i, b i • T i) (∑ f, c f * ∏ j, (Sum.elim a b (f j) : ℕ))
  bogomolov {α : Type} [Fintype α] [DecidableEq α] {N : α → Set (UltraPower F late)} {a : α → ℕ} {t : σ → ℚ} {v ε : ℝ} : (∀ j, IsRow X (N j)) → Pos t →
    HasVolume X N a t v → 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ {β : Type} [Fintype β] [DecidableEq β] {N' : β → Set (UltraPower F late)} {b M B D w},
      IsProduct N (m • a) M → (∀ j, IsRow X (N' j)) → IsProduct N' b B → M ⊆ B → B ⊆ X.𝒜 D → HasVolume X N' b (m • t) w →
        let u : ℝ := m ^ (d * Fintype.card σ)
        (size X B (m • t) - u * v) * (u * v) ≤ X.len (D + real (m • t)) * (w - u * (v - ε))

structure HasCube {E : Type} [AddCommGroup E] [Module ℚ E] (x : AddChar E F) (ψ : Fin (d * Fintype.card σ) → E) (v : ℝ) : Prop where
  scalar (φ : E) : IsScalar (x φ)
  pos : 0 < v
  narrow {e : ℚ} : 0 < e → ∃ δ > (0 : ℚ), ∃ c, ∀ i, ∀ q ∈ Set.Icc 0 δ, c * x (q • ψ i) ∈ X.scalars fun _ => e
  upper {ε : ℝ} : 0 < ε → ∃ δ > (0 : ℚ), ∀ j : ℕ, 0 < j → ∀ S ⊆ points (j • ∑ i, seg (ψ i)), S.Finite →
    DimLe K late X.κ (fun i => x '' S * X.pad (fun _ => j * δ) i) (fun _ => ∅) ((v + ε) * j ^ (d * Fintype.card σ))
  lower {j : ℕ} {e : ℚ} {u : ℝ} : 0 < e → 0 < u → u < v * j ^ (d * Fintype.card σ) → ∃ S ⊆ points (j • ∑ i, seg (ψ i)), S.Finite ∧
    ∀ c < 1, ∀ᶠ i in late, c ≤ excess K (X.κ i * u) (x '' S * X.pad (fun _ => e) i) ∅

end FormsAsCovers.Blur.Long
