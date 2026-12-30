import Gln.GaussianModel.FormsAsCovers.Correspondence.PrimeMeans

namespace FormsAsCovers.Period

open GaussianFoundations FormsAsCovers.Close
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {F : Type} [Field F] [NumberField F] {Z : Flow}

structure Profile (ψ : Z → ℝ) : Prop where
  nonneg (σ) : 0 ≤ ψ σ
  continuous : Continuous ψ
  compact : HasCompactSupport ψ

theorem isCompact_abs_pos_sub_le (r s : ℝ) : IsCompact {σ : Z | |Z.pos σ - s| ≤ r} :=
  (((isCompact_closedBall s r).prod Z.isCompact_ker).image (f := fun x => Z.real x.1 * x.2) (by fun_prop)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun σ m => ⟨(Z.pos σ, Z.phase σ), ⟨m, by simp⟩, by simp⟩

theorem Profile.comp {Y : Flow} {ψ : Y → ℝ} (h : Profile ψ) (q : Z.Hom Y) : Profile (ψ ∘ q) :=
  let ⟨r, l⟩ := h.3.exists_bound_of_continuousOn Y.continuous_pos.continuousOn
  ⟨fun _ => h.1 _, h.2.comp (map_continuous q), .intro (isCompact_abs_pos_sub_le r 0) fun _ n => by_contra fun z => n (by simpa using l _ (subset_closure z))⟩

structure Window (r s : ℝ) (ψ : Z → ℝ) : Prop extends Profile ψ where
  near {σ} : ψ σ ≠ 0 → |Z.pos σ - s| < r

def move (θ : Z) (ψ : Z → ℝ) : Z → ℝ := fun σ => ψ (θ⁻¹ * σ)

def Inside (φ ψ : Z → ℝ) : Prop := ∀ σ ∈ tsupport φ, φ σ < ψ σ

structure IsDenseProfileMonoid (𝒯 : AddSubmonoid (Z → ℝ)) : Prop where
  profile {ψ} : ψ ∈ 𝒯 → Profile ψ
  between {φ ψ} : Profile φ → Profile ψ → Inside φ ψ → ∃ χ ∈ 𝒯, φ ≤ χ ∧ χ ≤ ψ

variable (F Z) in
structure Boxes (ι : Type*) where
  prime : ι → Place F
  Divides : ι → (Z → ℝ) → (Z → ℝ) → Prop
  of_le (J) {φ ψ} : Profile φ → Profile ψ → φ ≤ ψ → Divides J φ ψ

namespace Boxes

variable {ι : Type*} (B : Boxes F Z ι)

def IsPeriod (𝔭 : Place F) (θ : Z) : Prop := ∃ l : Filter ι, l.NeBot ∧ (∀ᶠ J in l, B.prime J = 𝔭) ∧
  ∀ (j : ℤ) ⦃φ ψ⦄, Profile φ → Profile ψ → Inside (move (θ ^ j) φ) ψ → ∀ᶠ J in l, B.Divides J φ ψ

def map {Y : Flow} (q : Z.Hom Y) : Boxes F Y ι :=
  ⟨B.prime, fun J φ ψ => B.Divides J (φ ∘ q) (ψ ∘ q), fun J _ _ a b l => B.of_le J (a.comp q) (b.comp q) fun _ => l _⟩

variable (S : Finset (Place F)) (A : Set ι) (𝒯 : AddSubmonoid (Z → ℝ)) (r : ℝ) (t : ℝ → ι → (Z → ℝ) → ℝ)

def Enough : Prop :=
  ∀ (J) (I : Finset (𝒯 × 𝒯)), B.prime J ∉ S → (∀ x ∈ I, B.Divides J x.1 x.2) → ∃ J' ∈ A, B.prime J' = B.prime J ∧ ∀ x ∈ I, B.Divides J' x.1 x.2

def IsLipschitz (𝔭 : Place F) (u : ι → (Z → ℝ) → ℝ) : Prop :=
  ∀ ⦃K⦄, IsCompact K → ∃ C, ∀ J ∈ A, B.prime J = 𝔭 → ∀ φ ∈ 𝒯, ∀ ψ ∈ 𝒯, ∀ χ ∈ 𝒯, B.Divides J φ ψ → B.Divides J ψ χ → φ.support ⊆ K → ψ.support ⊆ K →
    χ.support ⊆ K → ∀ δ > 0, (∀ σ, χ σ ≤ φ σ + δ) → |u J ψ - u J φ| ≤ C * δ

structure IsLocal : Prop where
  pos : 0 < r
  supply : IsDenseProfileMonoid 𝒯
  enough : B.Enough S A 𝒯
  near (𝔭 s) : B.IsLipschitz A 𝒯 𝔭 (t s)
  add {s J φ ψ} : J ∈ A → φ ∈ 𝒯 → ψ ∈ 𝒯 → t s J (φ + ψ) = t s J φ + t s J ψ
  same {s s' J J' ψ} : J ∈ A → J' ∈ A → ψ ∈ 𝒯 → Window r s ψ → Window r s' ψ → t s J ψ = t s' J' ψ

def Relates (𝔭 : Place F) (I : Finset ℕ) (c : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ s, ∀ ψ ∈ 𝒯, ∀ ε > 0, ∃ u : ℕ → ι → (Z → ℝ) → ℝ, (∀ j ∈ I, B.IsLipschitz A 𝒯 𝔭 (u j)) ∧ ∀ J ∈ A, B.prime J = 𝔭 →
    |∑ j ∈ I, u j J ψ| ≤ ε ∧ ∀ j ∈ I, ∀ φ ∈ 𝒯, Window r (s + j * ℓ) φ → u j J φ = c j * t (s + j * ℓ) J φ

def SatisfiesHeckeRecurrence (𝔭 : Place F) (h : Polynomial ℂ) : Prop :=
  ∃ I, h.support ⊆ I ∧ ∀ L : ℂ →L[ℝ] ℝ, B.Relates A 𝒯 r t 𝔭 I (L <| h.coeff ·) (Real.log (pnorm 𝔭))

end Boxes

end FormsAsCovers.Period
