import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FourierCoefficients

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex LatticeAveraging
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real

namespace LatticeAveraging
variable {g : ℕ}

def space (Ω : Period g) (k : ℕ) (χ : (HomologyBasisIndex g → ℤ) → ℂ) : Submodule ℂ (E g → ℂ) where
  carrier := {φ | Theta Ω ((k : ℂ) • 1) χ φ}
  add_mem' h h' := ⟨h.diff.add h'.diff, fun a v => by rw [Pi.add_apply, Pi.add_apply, h.shift, h'.shift, mul_add]⟩
  zero_mem' := ⟨differentiable_const _, fun a v => by simp⟩
  smul_mem' c _ h := ⟨h.diff.const_smul c, fun a v => by
    rw [Pi.smul_apply, Pi.smul_apply, h.shift, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

theorem rank_space {Ω : Period g} {k : ℕ} {χ : (HomologyBasisIndex g → ℤ) → ℂ} (hΩ : Principal Ω) (hk : 0 < k) (hχ : ∀ a, χ a ≠ 0) :
    Module.rank ℂ (space Ω k χ) ≤ (k ^ g : ℕ) := by
  refine rank_le fun s hs => ?_
  have h := (hs.comp _ s.equivFin.symm.injective).map' (space Ω k χ).subtype (Submodule.ker_subtype _)
  exact AppellHumbert₂.count AppellHumbert₂.symplectic AppellHumbert₂.fourier g Ω k _ χ _ hΩ hk hχ (fun i => (s.equivFin.symm i).1.2) h

end LatticeAveraging

theorem lHeis : HeisenbergRepresentationIrreducible := by
  intro g k Ω χ φ φ' hΩ hk hχ h0 h h'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  obtain ⟨ψ, ψ', h1, -, hψ⟩ := form hΩ
  have hr := rank_space hΩ hk hχ
  haveI : Module.Finite ℂ (space Ω k χ) := Module.rank_lt_aleph0_iff.1 (hr.trans_lt Cardinal.natCast_lt_aleph0)
  have hf : Module.finrank ℂ (space Ω k χ) ≤ k ^ g := Module.finrank_le_of_rank_le hr
  let S : (HomologyBasisIndex g → ℤ) → (E g → ℂ) →ₗ[ℂ] (E g → ℂ) := fun a => sh k ((k : ℝ)⁻¹ • lat Ω a)
  have hS : ∀ a, ∀ f ∈ space Ω k χ, S a f ∈ space Ω k χ := by
    intro a f hf
    have h2 := theta_sh hf ((k : ℝ)⁻¹ • lat Ω a)
    have h3 : (fun b => χ b * ee (2 * k * B (lat Ω b) ((k : ℝ)⁻¹ • lat Ω a))) = χ := by
      funext b
      rw [B_smul, hψ, mul_assoc, mul_inv_cancel_left₀ hk', ee_two_mul_eq_one, mul_one]
    rwa [h3] at h2
  have hc : ∀ a b f, S a (S b f) = en k (a ⬝ᵥ ψ *ᵥ b) • S b (S a f) := by
    intro a b f
    refine (sh_comm _ _ _ _).trans ?_
    rw [B_smul, smul_B, hψ, en]
    congr 2
    field_simp
  let U : (HomologyBasisIndex g → Fin k) → space Ω k χ →ₗ[ℂ] space Ω k χ := fun a => (S (up a)).restrict (hS _)
  have hU : ∀ (c : (HomologyBasisIndex g → Fin k) → ℂ) (f : space Ω k χ), ((∑ a, c a • U a) f : E g → ℂ) = ∑ a, c a • S (up a) f := by
    intro c f
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    rfl
  have hli : LinearIndependent ℂ U := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 b
    have h2 : ∀ m : HomologyBasisIndex g → ℤ, ∑ a, en k (m ⬝ᵥ (up a - up b)) • c a • S (up a) φ = 0 := by
      intro m
      have h3 := hU c ⟨_, hS (ψ' *ᵥ m) φ h⟩
      rw [hc0] at h3
      have h4 : S (ψ' *ᵥ m) (∑ a, en k (m ⬝ᵥ (up a - up b)) • c a • S (up a) φ) = 0 := by
        rw [← smul_zero (en k (-(m ⬝ᵥ up b))), show (0 : E g → ℂ) = _ from h3, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc (up a), mulVec_mulVec, h1, one_mulVec, map_smul, map_smul, dotProduct_sub, sub_eq_add_neg, intExpChar_add,
          dotProduct_comm m (up a)]
        simp only [smul_smul]
        congr 1; ring
      by_contra h5
      exact sh_ne _ _ h5 h4
    have h3 : ∑ m : HomologyBasisIndex g → Fin k, ∑ a, en k (up m ⬝ᵥ (up a - up b)) • c a • S (up a) φ = 0 := by simp only [h2, Finset.sum_const_zero]
    rw [Finset.sum_comm] at h3
    simp only [← Finset.sum_smul, orth hk, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    by_contra h4
    exact smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hk.ne')) (smul_ne_zero h4 (sh_ne _ _ h0)) h3
  have htop := hli.span_eq_top_of_card_eq_finrank' (le_antisymm hli.fintype_card_le_finrank (by
    rw [Module.finrank_linearMap]
    refine (Nat.mul_le_mul hf hf).trans_eq ?_
    simp [pow_add]))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (htop ▸ Submodule.mem_top
    (x := ((LinearMap.proj z).comp (space Ω k χ).subtype).smulRight ((φ z)⁻¹ • (⟨φ', h'⟩ : space Ω k χ))))
  have h2 := hU c ⟨φ, h⟩
  rw [hc] at h2
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, ?_⟩
  have h3 : φ z • (φ z)⁻¹ • φ' = φ' := smul_inv_smul₀ hz _
  refine Eq.trans ?_ (h2.symm.trans h3)
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [S, ← rat_div, up, Int.cast_natCast]
  rfl

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
