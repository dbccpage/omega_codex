import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Robustness.Inner InteriorAlongRays Set
open Grand.Limit (Divisors IsConvex)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

def IsEven (C : Inner.Cover X) (N : ℕ) (h h' α : Deg C.H) (η m : ℝ) (M : C.Mod) : Prop := ∀ y ∈ Icc (0 : ℝ) N, ∀ z ∈ Icc (0 : ℝ) N, 1 ≤ y + z → ∀ w ∈ Icc (0 : ℝ) 1,
  ∀ y' ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, ∀ am : IsAmple C.A (y' • h + z' • h'),
    Ranks.koszulHomologyLength₃ am.axes M (y • h + z • h' + w • α) ≤ η ∧ len (M.obj (y • h + z • h' + w • α)) ≤ m

variable (𝒰 : Ultrafilter ι) (C : ι → Inner.Cover X) (D : ι → Set (P → ℝ))

abbrev Tests := ∀ i, Test (C i).H

structure IsFixed (h : Degs C) : Prop where
  ample (i : ι) : IsAmple (C i).A (h i)
  dom : ∃ k : ℝ, ∀ᶠ i in 𝒰, Dom (C i).A (k • (C i).p) (h i)

def Normed (t : Tests C) (h : Degs C) (a : ℝ) : Prop := ∀ ⦃h' : Degs C⦄, (∀ i, h' i - h i ∈ (C i).A.nef) → Deep X 𝒰 t D h' a

structure Suits (N : ℕ) (t : Tests C) (h : Degs C) : Prop where
  norm : Normed 𝒰 C D t h 1
  small : ∀ᶠ i in 𝒰, AreSmall (C i).Y (D i) ((N : ℝ)⁻¹ • h i)

variable {𝒰 C D} in
theorem Suits.more {N t} {h h' : Degs C} (s : Suits 𝒰 C D N t h) (l : ∀ i, h' i - h i ∈ (C i).A.nef) : Suits 𝒰 C D N t h' :=
  ⟨fun _ k => s.1 fun i => by simpa using add_mem (k i) (l i), s.2.mono fun i k Z m => (k Z m).imp_right (.imp fun _ => .imp_right
    (·.mono (smul_sub (N : ℝ)⁻¹ (h' i) (h i) ▸ (C i).A.nef.smul_mem (by positivity) (l i))))⟩

structure AreRanks (N : ℕ) (σ : Degs C → Tests C → (∀ i, (C i).Mod) → ℝ) : Prop where
  rank ⦃h t⦄ (f : IsFixed 𝒰 C h) : Suits 𝒰 C D N t h → Ranks.IsRank 𝒰 (L := fun i => (C i).stage ∅ (f.1 i)) N (σ h t)
  rays ⦃h h' α : Degs C⦄ ⦃t⦄ ⦃R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ⦄ ⦃η m : ℝ⦄ : (∀ i, (C i).Rel ≤ R i) → IsFixed 𝒰 C h → IsFixed 𝒰 C h' →
    (∀ i, h' i - h i ∈ (C i).A.nef) → Suits 𝒰 C D N t h → 0 < η → (∀ᶠ i in 𝒰, Dom (C i).A ((2⁻¹ : ℝ) • h i) (α i) ∧ IsEven (C i) N (h i) (h' i) (α i) η m ((C i).Γ.sp (R i))) →
    letI M i := ((C i).Γ.sp (R i)).twist ((8⁻¹ : ℝ) • h' i + α i)
    |σ h t M - σ h' t M| ≤ N * η
  twist ⦃h α : Degs C⦄ ⦃t⦄ ⦃R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ⦄ ⦃η m ξ : ℝ⦄ : (∀ i, (C i).Rel ≤ R i) → IsFixed 𝒰 C h → Suits 𝒰 C D N t h → 0 < η →
    ξ ∈ Icc 0 8⁻¹ → (∀ᶠ i in 𝒰, Dom (C i).A (ξ • h i) (α i) ∧ IsEven (C i) N (h i) (h i) (α i) η m ((C i).Γ.sp (R i))) →
    |σ h t (fun i => ((C i).Γ.sp (R i)).twist (α i)) - σ h t fun i => (C i).Γ.sp (R i)| ≤ N * (η + ξ * m)
  rankTestCondition ⦃h t t'⦄ ⦃R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ⦄ ⦃η m ε : ℝ⦄ : (∀ i, (C i).Rel ≤ R i) →
    IsFixed 𝒰 C h → Suits 𝒰 C D N t h → Suits 𝒰 C D N t' h → Normed 𝒰 C D (t - t') h ε →
    0 < η → ε ∈ Icc 0 1 → (∀ᶠ i in 𝒰, IsEven (C i) N (h i) (h i) 0 η m ((C i).Γ.sp (R i))) →
    |σ h t (fun i => (C i).Γ.sp (R i)) - σ h t' fun i => (C i).Γ.sp (R i)| ≤ N * (η + ε * m)
  edge ⦃h W : Degs C⦄ ⦃t⦄ ⦃R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ⦄ ⦃η m Δ : ℝ⦄ : (∀ i, (C i).Rel ≤ R i) →
    IsFixed 𝒰 C h → Suits 𝒰 C D N t h → Deep X 𝒰 t (fun i => insert (W i).1 (D i)) h Δ →
    0 < η → Δ ∈ Icc 0 1 → (∀ᶠ i in 𝒰, 0 ≤ (W i).1 ∧ W i ∈ (C i).A.nef ∧ Dom (C i).A ((N : ℝ)⁻¹ • h i) (W i) ∧ IsEven (C i) N (h i) (h i) 0 η m ((C i).Γ.sp (R i)) ∧
      ∀ y ∈ Icc (1 : ℝ) N, Lies η ((C i).Γ.row (y • h i - W i)) ((R i).row (y • h i))) → |σ h t fun i => (C i).Γ.sp (R i)| ≤ N * (η + Δ * m)

def Ignores (t : Tests C) (K : ℕ) (Δ : ℝ) : Prop := ∀ θ > (0 : ℝ), ∃ W : Degs C, (∀ i, W i ∈ (C i).A.nef ∧ 0 ≤ (W i).1) ∧
  (∀ a > (0 : ℝ), K * a ≤ 1 → Deep X 𝒰 t (fun i => insert (a • W i).1 (D i)) (fun i => (C i).p + W i) Δ) ∧
  ∃ k : ℝ, ∀ᶠ i in 𝒰, Dom (C i).A (k • (C i).p) (W i) ∧ X.Effective (θ • (C i).q.1 - |(W i).1 - (C i).e.1|)

end FormsAsCovers.Summit.Robustness.Fine
