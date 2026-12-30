import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Basic

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

theorem Ultrafilter.exists_map_eq {α β : Type*} {f : α → β} {l : Filter α} {𝒲 : Ultrafilter β} (h : ↑𝒲 ≤ l.map f) :
    ∃ 𝒱 : Ultrafilter α, ↑𝒱 ≤ l ∧ Filter.map f 𝒱 = 𝒲 := by
  have : (l ⊓ Filter.comap f 𝒲).NeBot := by rw [← map_neBot_iff f, Filter.push_pull, inf_eq_right.2 h]; infer_instance
  exact (Ultrafilter.exists_le (l ⊓ Filter.comap f 𝒲)).imp fun _ k => ⟨k.trans inf_le_left, 𝒲.unique (map_le_iff_le_comap.2 (k.trans inf_le_right))⟩

def DimGroup.rod (G : DimGroup) (i : Fin 2) (a : ℝ) : Filter (Cell G) := (𝓝[>] (0 : ℝ)).bind fun b => G.plateau (update (fun _ => b) i a)

namespace Variety.Var

variable (v : S.Var)

def leaves (E : Cell G) (Y A : Ω.Sub Unit) : ℝ := exc ⊤ A - v.acts E Y A

def deep (i : Fin 2) (t : ℝ) (T : Width) (f : Profile G) (Y A : Ω.Sub Unit) : ℝ :=
  v.leaves (T • cube f) Y A - (t / T i) ^ G.m * v.leaves (update T i t • cube f) Y A

def Isotropic (H : Set G := .univ) : Prop := ∀ {i} {s t : ℝ} {T : Width}, T.Pos → 0 < s → s < t → t < T i → ∃ c > 0,
  ∀ {R : Set Site} {Y A Y' A' : Ω.Sub Unit} {ρ : ℝ}, v.field Y → v.field A → v.field Y' → v.field A' → On R Y → On R A → On Rᶜ Y' → On Rᶜ A' →
    0 < ρ → (∃ᶠ E in G.rod i s, ρ ≤ v.acts E Y A) → ∀ ε > 0, ∀ 𝒱 : Ultrafilter (Profile G), ↑𝒱 ≤ SteinbergRankThree.plateau G 1 → ∃ u ∈ H, ∀ᶠ f in 𝒱,
      v.leaves (T • cube f) (v.act u Y ⊔ Y') (v.act u A ⊔ A') ≤ exc ⊤ A * v.leaves (T • cube f) Y' A' - c * ρ * v.deep i t T f Y' A' + ε

end Variety.Var

end SteinbergForms
