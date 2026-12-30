import Gln.Reciprocity.FontaineMazur.Character.Cover.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs

noncomputable section

open MeasureTheory Filter FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ)
  (w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ) (list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ))

def nearPrimes (U : Subgroup Gal(Ω/ℚ)) (ε : ℝ) : Set ℕ :=
  {p | p.Prime ∧ p ∉ bad ∧ ∀ φ, IsGoodFrobenius bad p φ →
    φ ∈ U ∧ ∀ τ ∈ list, ‖σ (τ φ) / (√p : ℝ) ^ w τ - σ (τ 1)‖ ≤ ε}

theorem nearPrimes_mono {U U' : Subgroup Gal(Ω/ℚ)} {ε ε' : ℝ} (le : U ≤ U') (le' : ε ≤ ε') :
    nearPrimes σ bad w list U ε ⊆ nearPrimes σ bad w list U' ε' :=
  fun _ ⟨prime, good, h⟩ => ⟨prime, good, fun φ hφ => ⟨le (h φ hφ).1, fun τ hτ => ((h φ hφ).2 τ hτ).trans le'⟩⟩

def nearOne : Filter ℕ where
  sets := {s | ∃ U : OpenNormalSubgroup Gal(Ω/ℚ), inertiaOutside Ω bad ≤ U.toSubgroup ∧
    ∃ ε > 0, nearPrimes σ bad w list U.toSubgroup ε ⊆ s}
  univ_sets := ⟨⟨⊤, Subgroup.normal_top⟩, le_top, 1, one_pos, Set.subset_univ _⟩
  sets_of_superset := fun ⟨U, le, ε, pos, h⟩ sub => ⟨U, le, ε, pos, h.trans sub⟩
  inter_sets := fun ⟨U, le, ε, pos, h⟩ ⟨U', le', ε', pos', h'⟩ => ⟨U ⊓ U', le_inf le le', min ε ε', lt_min pos pos',
    Set.subset_inter ((nearPrimes_mono σ bad w list inf_le_left inf_le_left).trans h)
      ((nearPrimes_mono σ bad w list inf_le_right inf_le_right).trans h')⟩

theorem nearPrimes_mem {U : Subgroup Gal(Ω/ℚ)} (normal : U.Normal) (isOpen : IsOpen (U : Set Gal(Ω/ℚ)))
    (le : inertiaOutside Ω bad ≤ U) {ε : ℝ} (pos : 0 < ε) : nearPrimes σ bad w list U ε ∈ nearOne σ bad w list :=
  ⟨⟨⟨U, isOpen⟩, normal⟩, le, ε, pos, le_rfl⟩

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K]

structure ReadsList (G : Ground Λ) (V : Frobenius P K) (π : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup)
    (f : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → K → ℂ) : Prop where
  base : G.HasBaseCurve P
  cover : V.IsExactCover G (nearOne σ bad w list)
  onto : ∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → Function.Surjective (π U)
  isOpen : ∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → IsOpen ((π U).ker : Set K)
  compatible : ∀ U U' : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → U ≤ U' → ∀ k (γ : Gal(Ω/ℚ)), π U k = γ → π U' k = γ
  continuous : ∀ τ ∈ list, Continuous (f τ)
  rank_le : ∀ τ ∈ list, Module.rank ℂ (translates (f τ)) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ)
  one : ∀ τ ∈ list, f τ 1 = σ (τ 1)
  large : ∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → ∀ ε > (0 : ℝ), ∀ᶠ p in atTop, (V.law p).real
    {k | ∃ φ, IsGoodFrobenius bad p φ ∧ π U k = φ ∧ ∀ τ ∈ list, ‖f τ k - σ (τ φ) / (√p : ℝ) ^ w τ‖ ≤ ε}ᶜ ≤ ε
  separates_galois : ∀ p, p.Prime → p ∉ bad →
    V.Separates G p {k | ∃ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup ∧ π U k ≠ 1}
  separates : ∀ p, p.Prime → p ∉ bad → V.Separates G p
    {k | (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → π U k = 1) ∧ ∃ τ ∈ list, f τ k⁻¹ ≠ f τ 1}
  exact : ∀ p, p.Prime → p ∉ bad → V.Separates G p {1}ᶜ → ∀ τ ∈ list, ∀ (i : ℕ) (U : OpenNormalSubgroup _),
    inertiaOutside Ω bad ≤ U.toSubgroup →
    ∀ᵐ k ∂V.law p, ∃ φ, IsGoodFrobenius bad p φ ∧ π U k = φ ∧ f τ (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ)

end FontaineMazurTheory.Character
