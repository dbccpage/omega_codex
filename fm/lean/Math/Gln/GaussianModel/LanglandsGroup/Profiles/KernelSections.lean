import Gln.GaussianModel.LanglandsGroup.Profiles.Defs
import Gln.GaussianModel.Foundations.CurveSquare.Symmetry
import Gln.GaussianModel.Foundations.Classes.DirectSums

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules

variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {φ α Ψ : Z → ℝ}

theorem Composes.shift_adj (h : Composes φ (Z.adj α) Ψ) (u : Z) : Composes (Z.shift u φ) (Z.adj (Z.shift u α)) Ψ := by
  intro σ τ p q
  have := Z.exp_pos σ; have := Z.exp_pos τ; have := Z.exp_pos u
  have e : Z.adj α (u * τ) = (Z.exp u)⁻¹ * Z.adj (Z.shift u α) τ := by simp only [Flow.adj, Flow.shift, mul_inv_rev, Z.exp_mul]; ring
  convert h (σ * u⁻¹) (u * τ) p (by rw [e]; positivity) using 2
  · rfl
  · rw [e, Z.exp_mul, Z.exp_inv]; field_simp
  · group

theorem Composes.fits (b : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0) (h : Composes φ (Z.adj α) Ψ) (p : 0 ≤ φ) (q : 0 ≤ α) :
    Fits C.box Ψ φ α := by
  intro σ τ
  obtain p | p : 0 = φ (σ * τ) ∨ 0 < φ (σ * τ) := (p _).eq_or_lt
  · simp [← p]
  obtain q | q : 0 = α τ ∨ 0 < α τ := (q _).eq_or_lt
  · simp [← q]
  have := Z.exp_pos σ; have := Z.exp_pos τ
  have k := h (σ * τ) τ⁻¹ p (by simp only [Flow.adj, inv_inv, Z.exp_inv]; positivity)
  refine C.box_le ?_ le_rfl le_rfl (b p.le (by positivity))
  simp only [Flow.adj, inv_inv, Z.exp_inv, Z.exp_mul, mul_inv_cancel_right] at k
  exact le_of_eq_of_le (by field_simp) k

theorem le_rk_sections (G : Factor C) {B : L.Sub Unit} (o : G.Off B) (b : Bdl B) : rk B - ht B / G.width ≤ rk (G.Γ B) := by
  have p := G.width_pos
  have := h0_sub_h1 ⊥ B G.width
  have := h1_nonneg (Y' := ⊥) (Y := B) ⟨Class.bot _, b, bot_le⟩ G.width
  have := G.rk_Γ B o
  rw [sub_le_comm, le_div_iff₀ p]
  simp only [ht_bot, rk_bot] at *
  linarith

variable [C.Wide] (b : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0) (d : Disjoint F.sites G.sites) (h : Composes φ (Z.adj α) Ψ)
  (o : IsOpenProfile Ψ) (p : IsProfile φ) (q : IsProfile α)
include b d h o p q

theorem sections_le : G.Γ (F.K Ψ) ≤ F.K φ ⊔ G.K α := by
  simpa using Factor.triangle d o p q (h.fits b p.1 q.1) IsOpenProfile.zero.profile IsOpenProfile.zero.profile

theorem sections_le_shift (w : ℝ) (u : Z) : G.Γ (F.K Ψ ⊓ F.T w) ≤ G.K (Z.shift u α) ⊔ F.K (Z.shift u φ) ⊓ F.T w := by
  rw [G.Γ_inf, G.Γ_eq (F.T w)]
  grw [sections_le b d (h.shift_adj u) o (p.shift u) (q.shift u)]
  have := inf_sup_pow (X := F.K (Z.shift u φ)) (X' := F.T w) (Q := G.K (Z.shift u α)) F.indep F.indep
  simp only [Lin.Sub.pow_unit] at this
  rw [sup_comm (G.K _), this]
  exact inf_le_inf_left _ le_sup_left

end LanglandsGroupTheory
