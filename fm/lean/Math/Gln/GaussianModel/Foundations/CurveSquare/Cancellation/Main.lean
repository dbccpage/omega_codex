import Gln.GaussianModel.Foundations.CurveSquare.Cancellation.Sections
import Gln.GaussianModel.Foundations.CurveSquare.Energy

noncomputable section
namespace GaussianFoundations.Rules.Cancel
open Filter Topology MeasureTheory GaussianFoundations.Flow Factor
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} [C.Wide] {F G : Factor C} {J : C.Div} {α ψ R : Z → ℝ} {v w δ η : ℝ}

variable (C) in
theorem exists_mass_one : ∃ V, C.Fin V ∧ mass V = 1 :=
  (C.eventually_diagonal one_pos).exists.elim fun _ a => ⟨_, (a.fin.smul (inv_pos.2 a.mass_pos).le).1, by simp [a.mass_pos.ne']⟩

section
variable (d : Disjoint F.sites G.sites) (a : C.Diagonal δ α) (r : C.Fin R) (p : 0 ≤ w) (l : w ≤ G.width) (l₁ : w + mass R ≤ F.width)
include d a r p l l₁

theorem ht_diag_le : F.width * G.width * (ht (diag F G α R w) - comass R * rk (diag F G α R w)) ≤ w * C.E R := by
  have s := isSubbundlePair_bot (G.bundle_kernel_inf_truncation a.fin l).1
  have i := (HarderNarasimhanLattice.integrable_posPart_add (integrable_slopes s) w).mul_const (comass R)
  have k : F.width * ht (diag F G α R w) ≤ ∫ x, max (x + w) 0 * comass R + C.E R ∂slopes ⊥ (G.K α ⊓ G.T w) := by
    have neg := (slopesLe_iff_ae s).1 (slopesLe_bot _)
    rw [diag, F.ht_Γ_K r s.2 l₁, ← integral_const_mul]
    refine integral_mono_of_nonneg (neg.mono fun x h => ?_) (i.add (integrable_const _)) (neg.mono fun x h => ?_) <;>
      have k := F.bundle_kernel_inf_truncation r (by linarith : x + (w + mass R) ≤ F.width)
    · exact mul_nonneg F.width_pos.le (ht_nonneg k.1)
    · simpa only [← add_assoc, add_sub_cancel_right] using k.2
  have e : F.width * rk (diag F G α R w) = _ := F.rk_Γ_K (G.K α ⊓ G.T w) r.profile l₁
  rw [add_sub_cancel_right] at e
  rw [integral_add i (integrable_const _), integral_mul_const, ← h0_eq_integral s, ← e, integral_const, slopes_univ s, rk_bot, smul_eq_mul] at k
  have b := (G.rk_K_T a.fin.profile l).trans_le (max_le (sub_le_self _ a.mass_pos.le) p)
  have := G.width_pos; have := r.nonneg
  linear_combination G.width * k + C.E R * b

theorem le_h0_span (e : C.degree J = w - mass α) (f : C.Fin (R + ψ)) (v : ℝ) :
    mass α * C.V (R + ψ) (w + mass R) (comass R + v) - w * C.E R ≤
      F.width * G.width * (h0 ⊥ (span F G J α ψ R w) (comass R + v) - v * rk (diag F G α R w)) := by
  have n : Neutral (G.van J ⊓ G.T w) := by member
  have b : Bdl (diag F G α R w) := by have := F.bundle_kernel_of_finite r; unfold diag; member
  have h : h0 ⊥ (first F G J ψ R w) (comass R + v) = _ :=
    ((adds_sub_sub (F.bundle_kernel_inf_truncation f l₁).1 n.1 F.indep).alike_left (Class.bot _) n).h0_eq _
  have rN := G.rk_van_T J l
  rw [e, sub_sub_cancel, max_eq_left a.mass_pos.le] at rN
  rw [h0_eq_peak, rk_bot] at h
  have u := subbundle_peak (first F G J ψ R w) (comass R + v); have le := peak_le (first F G J ψ R w) (comass R + v)
  generalize peak (first F G J ψ R w) _ = U at *
  have meet : U ⊓ diag F G α R w = ⊥ := by rw [eq_bot_iff, ← meet_right d a e l, diag_eq d]; unfold first at le; order
  have sum := rk_sup_add_inf U (diag F G α R w)
  rw [meet, rk_bot] at sum
  have k := le_h0_bot (A := span F G J α ψ R w) (Bdl.sup u b) (sup_le_sup_right (le_sup_of_le_left le) _) (comass R + v)
  have := F.width_pos; have := G.width_pos
  linear_combination F.width * G.width * (k + ht_sup_le u b - (comass R + v) * sum - h) + ht_diag_le d a r p l l₁ -
    congr($rN * $(F.h0_K_T f.1 l₁ (comass R + v)))

end

variable [C.Subadditive]

theorem V_add_le (f : C.Fin ψ) (m : mass ψ < w) (p : 0 ≤ v) (hη : 0 < η) :
    ∃ c ≥ 0, ∀ R, C.Fin R → C.V (R + ψ) (w + mass R) (comass R + v) ≤ C.V ψ w v + c * C.E R + η := by
  have pw := (mass_nonneg f.profile).trans m.le
  obtain ⟨G, l⟩ := C.exists_wide w
  obtain ⟨V, fin, one⟩ := exists_mass_one C
  obtain ⟨θ, hθ, upper⟩ := h0_span_le G f m l p hη
  obtain ⟨α, rank, a, small⟩ := ((rk_span_le G f m l fin one hθ).and <| (C.eventually_diagonal one_pos).and <|
    C.eventually_mass_le ((mass_nonneg f.profile).trans_lt m)).exists
  have pα := a.mass_pos
  refine ⟨2 * w / mass α, by positivity, fun R r => le_of_mul_le_mul_left ?_ pα⟩
  obtain ⟨F, l₁, d⟩ := C.exists_factor G.countable (w + mass R)
  obtain ⟨y, rank⟩ := (rank d.symm r l₁).exists
  have e : C.degree (C.graph y ((w - mass α) • V)) = w - mass α := by
    rw [C.degree_graph y (fin.profile.smul (sub_nonneg.2 small)), mass_smul, one, mul_one]
  linear_combination upper d.symm a e r l₁ rank + le_h0_span d.symm a r pw l l₁ e (Square.Subadditive.out r f).1 v -
    C.E R * mul_div_cancel₀ (2 * w) pα.ne'

instance cancels : C.Cancels where
  out {ψ} f ε hε := by
    obtain ⟨a, p, a', p', k⟩ : ∃ a ≥ 0, ∃ a' ≥ 0, C.E ψ - ε / 3 < C.defect ψ a a' := by
      by_contra! h; linarith [Square.E_le h]
    replace k := k.trans_le (C.defect_mono f.1 p p' (lt_add_one a).le le_rfl)
    have q : 0 < ε / 3 := by positivity
    obtain ⟨c, hc, h⟩ := V_add_le f (by linarith : _ < mass ψ + (a + 1)) (add_nonneg (comass_nonneg f.profile) p') q
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt q c
    refine ⟨δ, hδ, fun R r e => ?_⟩
    have low := (Square.Subadditive.out f r).1.defect_le (by linarith : 0 ≤ a + 1) p'
    rw [Square.defect] at low k
    rw [mass_add f.profile r.profile, comass_add f.profile r.profile, add_right_comm, add_comm (comass ψ), add_assoc (comass R)] at low
    simp only [add_comm _ ψ] at h
    linear_combination low + k + h R r + c * e + small

end GaussianFoundations.Rules.Cancel
