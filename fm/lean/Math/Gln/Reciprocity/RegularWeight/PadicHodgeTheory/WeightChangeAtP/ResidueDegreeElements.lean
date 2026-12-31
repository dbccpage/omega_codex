import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain NumberField

namespace SemistableCompatibility.FrobeniusElementResidueDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_q {f : ℕ} (hf : 0 < f) : ‖((p ^ f : ℕ) : Qp p)‖ < 1 := by
  rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ hf.ne'

theorem sub_root {H : Subgroup (Γ p)} {f f₁ : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hf₁ : 0 < f₁)
    (hfix : ∀ ζ : Qp p, ζ ^ (p ^ f₁) = ζ → ∀ g ∈ H, g ζ = ζ) : f₁ ≤ f := by
  have q1 : 1 < p ^ f₁ := Nat.one_lt_pow hf₁.ne' (Fact.out : p.Prime).one_lt
  have q1' : 1 < p ^ f := Nat.one_lt_pow hf.1.ne' (Fact.out : p.Prime).one_lt
  have sub : NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX p (p ^ f₁) ⊆ NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX p (p ^ f) := by
    intro ζ hζ
    have hζ' : ζ ^ p ^ f₁ = ζ := (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self q1).1 hζ
    have n := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.norm_root q1 hζ'
    have h1 := hf.2 ζ (fun g hg => hfix ζ hζ' g hg) n
    have h2 : (ζ ^ p ^ f) ^ p ^ f₁ = ζ ^ p ^ f := by rw [← pow_mul, mul_comm, pow_mul, hζ']
    refine (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self q1').2 ?_
    by_contra hne
    exact NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far q1 (norm_q hf₁) h2 hζ' hne h1
  have := Finset.card_le_card sub
  rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX q1 (norm_q hf₁), NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX q1' (norm_q hf.1)] at this
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 this

theorem frob_ex {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) :
    ∃ g ∈ H, Deg g 0 f := by
  open EichlerShimuraIwahori.EmbeddingPlaceFrobenius in
  obtain ⟨k, hk, e⟩ := ex_k H hH
  have : NumberField k := ⟨⟩
  have := (padicEmbeddingPlaceChoice p).max.isPrime
  have hpr : ((padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb)).IsPrime := Ideal.comap_isPrime _ _
  have hne : (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) ≠ ⊥ := fun h => by
    have : ((p : ℕ) : 𝓞 k) ∈ (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact (padicEmbeddingPlaceChoice p).mem
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero this
  let w : HeightOneSpectrum (𝓞 k) := ⟨_, hpr, hne⟩
  let v : UnitarySimilitudeShimura.Over k w := ⟨(padicEmbeddingPlaceChoice p).P, (padicEmbeddingPlaceChoice p).max, rfl⟩
  obtain ⟨⟨f₁, hf₁⟩, h⟩ := EichlerShimuraIwahori.rDw p k w v (padicEmbeddingPlaceChoice p).mem
  obtain ⟨h1, g, hg, d, -⟩ := h (padicEmbeddingPlaceChoice p).j (padicEmbeddingPlaceChoice p).ind f₁ hf₁
  have hD := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v (padicEmbeddingPlaceChoice p).ind hf₁ h1
  rw [e] at h1 hg hD
  have le1 : f₁ ≤ f := sub_root hf.1 h1.1 fun ζ hζ g hg => hD.2 g hg ζ hζ
  have e2 : f = f₁ := le_antisymm (Nat.le_of_dvd h1.1 (hf.2 f₁ h1)) le1
  exact ⟨g, hg, e2 ▸ d⟩

theorem deg_mul {h F : Γ p} {f : ℕ} (hh : Deg h 0 0) (hF : Deg F 0 f) : Deg (h * F) 0 f := fun x hx => by
  have hy : ‖(F x) ^ p ^ f‖ ≤ 1 := by
    rw [norm_pow, norm_gal]; exact pow_le_one₀ (norm_nonneg _) hx
  have a1 := hh _ hy
  have a2 := hF x hx
  simp only [pow_zero, pow_one] at a1 a2 ⊢
  rw [AlgEquiv.mul_apply, ← map_pow, ← sub_add_sub_cancel _ ((F x) ^ p ^ f) _]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt a1 a2)

end
end SemistableCompatibility.FrobeniusElementResidueDegree
