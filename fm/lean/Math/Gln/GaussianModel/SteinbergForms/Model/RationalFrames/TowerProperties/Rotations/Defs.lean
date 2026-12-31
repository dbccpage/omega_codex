import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.Defs
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Defs

namespace SteinbergForms.Rotation
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

def TurnsFor (T : Fin 4 → Frame Ω G P) (x : P) (Q : Finset G) (E E₁ E' α β β₁ φ : Cell G) (n ε : ℝ) (U Z : Ω.Sub Unit) : Prop := ∃ u ∈ Q,
  letI N := ⨅ a, (T a).space
  letI M := N ⊓ Z ⊔ N ⊓ (T 0).D (T 3) α
  exc M ((T 0).K x E ⊔ (T 1).K x β ⊔ (T 2).K x β) + exc (N ⊓ U ⊓ (T 0).K x E') (M ⊔ ((T 0).K x E ⊔ (T 1).K x β ⊔ (T 2).K x φ)) / n ≤
    (1 + ε) * exc (N ⊓ U ⊔ M) (N ⊓ (T 0).K x E₁ ⊔ N ⊓ (T 1).K x (β₁.about u) ⊔ N ⊓ (T 0).D (T 2) (β₁.about u))

def Turning (v : S.Var) (T : Fin 4 → Frame Ω G P) (Q : Finset G) (τ : Width) (i : Fin 2) (t : ℝ) (α β β₁ φ : Cell G) (n ε : ℝ) : Prop :=
  ∃ V ∈ 𝓝 (1 : G), ∀ {E E₁ E' : Cell G}, E ≠ 0 → E₁.HasBox E → E₁.Within V τ → E'.HasBox E (update E.peak i t) → ∀ {U Z}, v.field U → v.field Z →
    On (T 0).sitesᶜ U → On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Z → Z ≤ (T 3).space → TurnsFor T v.pt Q E E₁ E' α β β₁ φ n ε U Z

def Rotates [IsRich Ω] (v : S.Var) (H : Set G) : Prop := ∃ V ∈ 𝓝 (1 : G), ∃ F ⊆ v.frames, (∃ᶠ T in v.fresh, T ∈ F) ∧
  ∀ {i} {s t : ℝ} {τ : Width}, τ.Pos → 0 < s → s < t → t ≤ τ i → ∃ w, ∃ c > 0, ∀ {T : Fin 4 → Frame Ω G P} {α β β₁ φ : Cell G} {ε : ℝ},
    (∀ a, T a ∈ F ∧ w ≤ (T a).width) → (Pairwise fun a b => Disjoint (T a).sites (T b).sites) → β ≠ 0 → β₁.HasBox β → β₁.Within V τ → α.Within V τ →
      φ.Within β.supp (update β.peak i s) → 0 < ε → ∃ Q : Finset G, ↑Q ⊆ H ∧ Turning v T Q τ i t α β β₁ φ (c / β.peak i ^ G.m) ε

theorem iInf_eq_four (X : Fin 4 → Ω.Sub Unit) : ⨅ a, X a = X 1 ⊓ X 2 ⊓ (X 3 ⊓ X 0) := eq_of_forall_le_iff fun _ => by
  simp [Fin.forall_fin_succ]; tauto

theorem exists_le_of_tendsto {I J : Type*} {l : Filter I} {Q : Finset J} {a : I → ℝ} {b : J → I → ℝ} {x} {y : J → ℝ} (s : Tendsto a l (𝓝 x))
    (t : ∀ u, Tendsto (b u) l (𝓝 (y u))) (h : ∃ᶠ i in l, ∃ u ∈ Q, a i ≤ b u i) : ∃ u ∈ Q, x ≤ y u := by
  by_contra! k
  obtain ⟨_, ⟨u, m, h⟩, k⟩ := (h.and_eventually ((eventually_all_finset Q).2 fun u m => (t u).eventually_lt s (k u m))).exists
  exact h.not_gt (k u m)

end SteinbergForms.Rotation
