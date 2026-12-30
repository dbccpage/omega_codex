import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
section

open Matrix

namespace DeRhamReciprocity.F.InvariantLineTraceAlgebra

variable {K : Type} [Field K]

theorem cross_zero (V : Submodule K (Fin 2 → K)) (hV : V ≠ ⊤) (v u : Fin 2 → K)
    (hv : v ∈ V) (hu : u ∈ V) : v 0 * u 1 - v 1 * u 0 = 0 := by
  by_contra hd
  apply hV
  rw [eq_top_iff]
  intro x _
  have hx : x = ((x 0 * u 1 - x 1 * u 0) / (v 0 * u 1 - v 1 * u 0)) • v
      + ((v 0 * x 1 - v 1 * x 0) / (v 0 * u 1 - v 1 * u 0)) • u := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
  rw [hx]
  exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hu)

theorem eig_of_cross (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (hv : v ≠ 0)
    (h : v 0 * (M *ᵥ v) 1 - v 1 * (M *ᵥ v) 0 = 0) : ∃ c : K, M *ᵥ v = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; funext i; fin_cases i
      · exact h0
      · exact h1
    refine ⟨(M *ᵥ v) 1 / v 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      have e : v 1 * (M *ᵥ v) 0 = 0 := by rw [h0] at h; linear_combination -h
      rw [h0, mul_zero]
      exact (mul_eq_zero.1 e).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨(M *ᵥ v) 0 / v 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination h

theorem det_eq (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (hv : v ≠ 0) (c : K)
    (h : M *ᵥ v = c • v) : M.det = c * (M.trace - c) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [det_fin_two, trace_fin_two]
  have e0 : (M 0 0 * M 1 1 - M 0 1 * M 1 0 - c * (M 0 0 + M 1 1 - c)) * v 0 = 0 := by
    linear_combination (M 1 1 - c) * h0 - M 0 1 * h1
  have e1 : (M 0 0 * M 1 1 - M 0 1 * M 1 0 - c * (M 0 0 + M 1 1 - c)) * v 1 = 0 := by
    linear_combination (-M 1 0) * h0 + (M 0 0 - c) * h1
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h1'; apply hv; funext i; fin_cases i
      · exact hv0
      · exact h1'
    have := (mul_eq_zero.1 e1).resolve_right hv1
    linear_combination this
  · have := (mul_eq_zero.1 e0).resolve_right hv0
    linear_combination this

end DeRhamReciprocity.F.InvariantLineTraceAlgebra
end
section

open Matrix

namespace DeRhamReciprocity.F.TraceGramVanishing

variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem det_mul_transpose_four_two_eq_zero (A : Matrix (Fin 4) (Fin 2) K) : (A * Aᵀ).det = 0 := by
  by_contra hne
  have hu : IsUnit (A * Aᵀ) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
  have e1 := Matrix.rank_of_isUnit (A * Aᵀ) hu
  have e2 := Matrix.rank_mul_le_left A Aᵀ
  have e3 := Matrix.rank_le_width A
  simp only [Fintype.card_fin] at e1
  omega

theorem gram_zero (H : Subgroup Γ) (r : Γ → Matrix (Fin 2) (Fin 2) K)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b) (hdet : ∀ g, (r g).det ≠ 0)
    (V : Submodule K (Fin 2 → K)) (hst : ∀ g ∈ H, ∀ v ∈ V, r g *ᵥ v ∈ V)
    (hbot : V ≠ ⊥) (htop : V ≠ ⊤) (h : Fin 4 → Γ) (hh : ∀ a, h a ∈ H) :
    (Matrix.of fun a b : Fin 4 => (r (h a * h b)).trace).det = 0 := by
  obtain ⟨v, hvV, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hex : ∀ g ∈ H, ∃ c : K, r g *ᵥ v = c • v := fun g hg =>
    InvariantLineTraceAlgebra.eig_of_cross _ v hv (InvariantLineTraceAlgebra.cross_zero V htop v _ hvV (hst g hg v hvV))
  classical
  let lam : Γ → K := fun g => if hc : ∃ c : K, r g *ᵥ v = c • v then hc.choose else 0
  have hlam : ∀ g ∈ H, r g *ᵥ v = lam g • v := by
    intro g hg
    have hc := hex g hg
    simp only [lam, dif_pos hc]
    exact hc.choose_spec
  let mu : Γ → K := fun g => (r g).trace - lam g
  have hdm : ∀ g ∈ H, (r g).det = lam g * mu g := fun g hg =>
    InvariantLineTraceAlgebra.det_eq _ v hv _ (hlam g hg)
  have hlm : ∀ a ∈ H, ∀ b ∈ H, lam (a * b) = lam a * lam b := by
    intro a ha b hb
    have e : lam (a * b) • v = (lam a * lam b) • v := by
      rw [← hlam _ (H.mul_mem ha hb), hmul a ha b hb, ← mulVec_mulVec, hlam b hb, mulVec_smul,
        hlam a ha, smul_smul, mul_comm]
    exact smul_left_injective K hv e
  have hmm : ∀ a ∈ H, ∀ b ∈ H, mu (a * b) = mu a * mu b := by
    intro a ha b hb
    have hab := H.mul_mem ha hb
    have hne : lam (a * b) ≠ 0 := by
      intro h0; apply hdet (a * b); rw [hdm _ hab, h0, zero_mul]
    have e : lam (a * b) * mu (a * b) = lam (a * b) * (mu a * mu b) := by
      rw [← hdm _ hab, hmul a ha b hb, det_mul, hdm a ha, hdm b hb, hlm a ha b hb]
      ring
    exact mul_left_cancel₀ hne e
  have htr : ∀ a ∈ H, ∀ b ∈ H, (r (a * b)).trace = lam a * lam b + mu a * mu b := by
    intro a ha b hb
    have : (r (a * b)).trace = lam (a * b) + mu (a * b) := by simp only [mu]; ring
    rw [this, hlm a ha b hb, hmm a ha b hb]
  let A : Matrix (Fin 4) (Fin 2) K := Matrix.of fun a i => ![lam (h a), mu (h a)] i
  have hA : (Matrix.of fun a b : Fin 4 => (r (h a * h b)).trace) = A * Aᵀ := by
    ext a b
    simp only [of_apply, mul_apply, transpose_apply, Fin.sum_univ_two, A,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact htr _ (hh a) _ (hh b)
  rw [hA]
  exact det_mul_transpose_four_two_eq_zero A

end DeRhamReciprocity.F.TraceGramVanishing
end
section

open Matrix

namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation

theorem traceGramDetVanishes_holds : TraceGramDetVanishes := by
  intro p _ H ρ h hrep hh hirr
  simp only [AutomorphyLiftingStatement.Irr, not_forall] at hirr
  obtain ⟨V, hst, hV⟩ := hirr
  simp only [not_or] at hV
  have hmul : ∀ a ∈ H, ∀ b ∈ H, (AutomorphyLiftingStatement.gen ρ (a * b)).val = (AutomorphyLiftingStatement.gen ρ a).val * (AutomorphyLiftingStatement.gen ρ b).val := by
    intro a ha b hb
    simp only [AutomorphyLiftingStatement.gen, hrep.1 a ha b hb, map_mul, Units.val_mul]
  have hdet : ∀ g, (AutomorphyLiftingStatement.gen ρ g).val.det ≠ 0 := fun g =>
    Matrix.det_ne_zero_of_right_inverse (Units.mul_inv (AutomorphyLiftingStatement.gen ρ g))
  have key := TraceGramVanishing.gram_zero H (fun g => (AutomorphyLiftingStatement.gen ρ g).val) hmul hdet V hst hV.1 hV.2 h hh
  have hc : ((gram ρ h : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)
      = (Matrix.of fun a b : Fin 4 => ((AutomorphyLiftingStatement.gen ρ (h a * h b)).val).trace).det := by
    change (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) (gram ρ h) = _
    rw [gram, RingHom.map_det]
    congr 1
  apply Subtype.val_injective
  rw [hc, key]
  rfl

end DeRhamReciprocity.F.IwahoriDiamondInterpolation

end
