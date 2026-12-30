import Gln.GaussianModel.RankTwo.Square.Kernels.Energy
import Gln.GaussianModel.RankTwo.Square.NormalClosure.StripEnergy
import Gln.GaussianModel.RankTwo.Square.Tilings

noncomputable section
namespace GaussianFoundations.Rules
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} [C.Wide] {α χ ψ : Z → ℝ} {w w' : ℝ}

theorem Factor.slopesGe_of_leading (F : Factor C) (fin : C.Fin ψ) (i : IsOpenProfile χ) (a : C.Fin α) (l : w ≤ F.width) (small : mass α ≤ w - comass ψ)
    (lχ : w' < comass χ) (lead : ∀ G : Factor C, Disjoint F.sites G.sites → F.Γ (G.K ψ) ≤ F.K α ⊔ G.K χ) : SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) w' := by
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite a) w
  have s' := subquotient_step_right s w'; have le := le_step s w'; have low := slopesLe_step s w'
  have o := on_step (S := F.sites) s (by member) (by member) w'
  rw [← step_eq_right s]
  generalize step (F.K α ⊓ F.T w) (F.T w) w' = X at *
  refine F.eq_of_le s'.3 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨G, wide, d⟩ := C.exists_factor F.countable (max (mass ψ) ((mass α * mass ψ + C.E ψ) / ε))
  rw [max_le_iff, div_le_iff₀ hε] at wide
  obtain ⟨D, e⟩ : ∃ D, D = F.Γ (G.K ψ) ⊓ F.T w := ⟨_, rfl⟩
  have n : Neutral D := by rw [e]; member
  have k : D ≤ X ⊔ G.K χ := by have := lead G d; grw [← le, inf_sup_indep F.indep F.indep, e]; order
  replace k := SmoothingHypothesisPrice.h0_le C.prices s' F.indep F.indep le_sup_left (sup_le s'.3 (e.trans_le inf_le_right)) (sup_le le_sup_left k) (-w') (comass χ)
  rw [low.h0_eq s' (by simp), G.h0_K_comass i] at k
  replace k := (le_h0' (Bdl.sup s'.1 n.1) le_sup_left le_rfl _).trans k
  replace k : D ≤ X := sup_eq_left.1 (eq_of_le_of_rk_le le_sup_left (by nlinarith [ht_sup_neutral s'.1 n])).symm
  replace k := mul_le_mul_of_nonneg_left (excess_mono₃ k (le_refl (F.K α ⊓ F.T w))) F.width_pos.le
  rw [excess_of_ge₂ le, excess_eq_rank_sub_rank_inf₂, e, ← inf_inf_distrib_right, mul_sub, F.rk_Γ_T (G.K ψ) l, F.rk_Γ_K (G.K ψ) a.profile l] at k
  have h₁ := fin.le_V (w' := w) wide.1 (by linarith [mass_nonneg a.profile])
  have h₂ := C.V_le fin.1 G.width (w - mass α)
  rw [max_eq_left (by linarith [wide.1]), max_eq_left (by linarith)] at h₂
  rw [← G.h0_K fin.1] at h₁ h₂
  have r := (eq_div_iff F.width_pos.ne').1 (F.rk_jets a.profile (by linarith [comass_nonneg fin.profile]) l)
  have : mass α - ε ≤ h0 ⊥ (G.K ψ) w - h0 ⊥ (G.K ψ) (w - mass α) := le_of_mul_le_mul_left (by linarith [wide.2]) G.width_pos
  linarith

end GaussianFoundations.Rules

namespace RankTwoForms.Square
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {ψ α₁ α₂ φ₁ φ₂ : Posn → ℝ} {ξ : Posn} {ℓ h ε : ℝ}

def Fits (ψ α₁ α₂ : Posn → ℝ) : Prop := ∀ σ ϑ : Posn, α₁ (σ + ϑ) ≠ 0 → α₂ ϑ ≠ 0 → α₁ (σ + ϑ) + exp (-σ.1) * α₂ ϑ ≤ ψ σ

theorem Fits.raw (f : Fits ψ α₁ α₂) (q₁ : Profile α₁) (q₂ : Profile α₂) :
    Rules.Fits Q.curve.square.box (ψ ∘ posFlow.out) (α₁ ∘ posFlow.out) (α₂ ∘ posFlow.out) := fun σ ϑ => by
  by_cases a : α₁ (posFlow.out σ + posFlow.out ϑ) = 0; simp [a]
  by_cases b : α₂ (posFlow.out ϑ) = 0; simp [b]
  exact Q.curve.square.box_le (exp_neg _ ▸ f _ _ a b) le_rfl le_rfl (Q.normal.binomial (q₁.1 _) (mul_nonneg (inv_nonneg.2 (exp_nonneg _)) (q₂.1 _)))

theorem fits_strip {ξ' x : Posn} {ℓ' h' m M : ℝ} (n : 0 ≤ h') (a : x.1 ≤ ξ.1 - ξ'.1 - sideOf ℓ') (b : ξ.1 + sideOf ℓ - ξ'.1 ≤ x.1 + sideOf m)
    (c : 2 * dist (ξ.2 - ξ'.2) x.2 + sideOf ℓ + sideOf ℓ' ≤ sideOf m) (l : 0 < h' → h + exp (-x.1) * h' ≤ M) (near : dist (ξ.2 - ξ'.2) x.2 < 4⁻¹ := by simp) :
    Fits (strip x m M) (strip ξ ℓ h) (strip ξ' ℓ' h') := fun σ ϑ s t => by
  have s' := mem_boxAt_of_strip s; have t' := mem_boxAt_of_strip t
  have : σ ∈ boxAt x m := by
    have := add_mem_boxAt_add s' (neg_mem_boxAt.1 ((neg_neg ϑ).symm ▸ t'))
    rw [add_neg_cancel_right, ← add_sub_assoc, ← sub_eq_add_neg] at this
    refine boxAt_subset a ?_ ?_ ?_ this <;>
      simp only [sideOf_volOf (add_nonneg (sideOf_nonneg ℓ) (sideOf_nonneg ℓ')), Prod.fst_sub, Prod.snd_sub, sub_zero] <;> linarith
  simp only [strip_of_mem s', strip_of_mem t', strip_of_mem this] at t ⊢
  exact le_trans (by gcongr; exact this.1.1.le) (l (n.lt_of_ne' t))

theorem fits_strip_sub {ξ' : Posn} {ℓ' h' M : ℝ} (n : 0 ≤ h') (l : 0 < h' → h + exp (ξ'.1 + sideOf ℓ' - ξ.1) * h' ≤ M) :
    Fits (strip (ξ - ξ' - (sideOf ℓ', 0)) (volOf (sideOf ℓ' + sideOf ℓ)) M) (strip ξ ℓ h) (strip ξ' ℓ' h') := by
  have e := sideOf_volOf (add_nonneg (sideOf_nonneg ℓ') (sideOf_nonneg ℓ))
  exact fits_strip n le_rfl (by simp [e]; linarith) (by simp [e]; linarith) fun p => (l p).trans_eq' (by simp; left; ring)

theorem Factor.triangle {F G : Q.Factor} (d : Disjoint F.sites G.sites) (o : OpenProfile ψ) (q₁ : Profile α₁) (q₂ : Profile α₂) (f : Fits ψ α₁ α₂)
    (p₁ : Profile φ₁) (p₂ : Profile φ₂) : F.D G ψ ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α₁) ⊔ G.K (φ₂ + α₂) :=
  Rules.Factor.triangle d o q₁.raw q₂.raw (f.raw q₁ q₂) p₁.raw p₂.raw

theorem Factor.D_le {F G : Q.Factor} (d : Disjoint F.sites G.sites) (o : OpenProfile ψ) (q₁ : Profile α₁) (q₂ : Profile α₂) (f : Fits ψ α₁ α₂) :
    F.D G ψ ≤ F.K α₁ ⊔ G.K α₂ := by simpa using triangle d o q₁ q₂ f .zero .zero

variable (Q)

theorem exists_slopesGe (e : 0 < ε) : ∃ δ > 0, ∀ (F : Q.Factor) w (ξ : Posn) ℓ h, 0 < w → w ≤ F.width → 0 < ℓ → ℓ ≤ δ → 0 < h → h ≤ δ * w →
    SlopesGe 0 (F.K (strip ξ ℓ h) ⊓ F.T w) (F.T w) ((1 - ε) * w * exp ξ.1) := by
  obtain ⟨r, k, r₁⟩ := exists_between (max_lt one_pos (sub_lt_self 1 e))
  obtain ⟨r₀, k⟩ := max_lt_iff.1 k
  obtain ⟨η, p, a⟩ := ((show Continuous fun η => exp η * r by fun_prop).continuousAt (x := 0).eventually_lt_const (u := 1) (by simpa)).exists_gt
  have v := volOf_pos p; have side := sideOf_volOf p.le
  obtain ⟨δ, q, b⟩ := ((show Continuous fun δ => δ * δ + volOf (η + sideOf δ) * (δ + exp η * (r / volOf η)) by fun_prop).continuousAt (x := 0).eventually_lt_const
    (u := 1) (lt_of_eq_of_lt (by simp; field_simp) a)).exists_gt
  refine ⟨δ, q, fun F w ξ ℓ h w₀ w₁ ℓ₀ ℓ₁ h₀ h₁ => ?_⟩
  have n : 0 ≤ r / volOf η * w := by positivity
  have s ℓ := add_nonneg p.le (sideOf_nonneg ℓ)
  have f : Q.Tame (strip (-η, 0) (volOf (η + sideOf ℓ)) (h + exp η * (r / volOf η * w))) := Q.tame_strip (by positivity)
  refine F.raw.slopesGe_of_leading f.adj (openProfile_strip (ξ := ξ) (ℓ := volOf η) n) (Q.tame_strip h₀.le) w₁ ?_ ?_ fun G d =>
    (Factor.D_symm (G := ⟨G⟩) d f.isOpen).ge.trans (Factor.D_le (G := ⟨G⟩) d f.isOpen (profile_strip h₀.le) (profile_strip n)
      (fits_strip n (by simp [side]) (by simp [sideOf_volOf (s ℓ)]) (by simp [sideOf_volOf (s ℓ), side]; linarith) (by simp)))
  · rw [mass_comp_out, comass_comp_out, comass_adj, mass_strip ℓ₀.le, mass_strip (volOf_nonneg (s ℓ)), le_sub_iff_add_le]
    have := volOf_nonneg (s δ)
    grw [volOf_mono (s ℓ) (show _ ≤ η + sideOf δ by gcongr), ℓ₁, h₁]; nlinarith
  · grw [comass_comp_out, ← le_comass_strip v.le n]
    exact (show _ < r * w * exp ξ.1 by gcongr).trans_eq (by field_simp)

end RankTwoForms.Square
