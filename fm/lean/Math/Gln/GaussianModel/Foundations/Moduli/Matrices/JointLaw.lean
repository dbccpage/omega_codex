import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Main

namespace GaussianFoundations.Moduli.Matrices
open Lines Filter Set

section
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} {T : Lines.Tripod L i} {T' : Lines.Tripod L j} {D : ℝ → L} (h : T.IsGraph T' D) {a c t : ℝ}
include h

theorem law_on (ha : a ≤ t) (hc : c ∈ Icc 0 t) :
    Lines.rk {i, j} (Lines.total T.x T'.x a ⊓ D c ⊓ Lines.total T.deg T'.deg t) = T.unit * T'.unit / 2 * ((t - c) ^ 2 - (max a c - c) ^ 2) := by
  convert h.rk_strip hc.1 (le_max_right a c) (max_le ha hc.2) using 1
  · rw [Graded.strip, (T.flag_x.total T'.flag_x).anti.map_sup]
    nth_rw 1 [← inf_eq_left.2 (h.le_total_x c)]; ac_rfl
  · ring

theorem law_off (c) (p : 0 ≤ t) : Lines.total T.x T'.m (t - c) ⊓ D c ⊓ Lines.total T.deg T'.deg t = ⊥ := by
  have n := h.ne
  have fin : FinRank {i, j} (Lines.total T.x T'.m (t - c) ⊓ D c ⊓ Lines.total T.deg T'.deg t) := by legs
  generalize e : Lines.total T.x T'.m (t - c) ⊓ D c ⊓ Lines.total T.deg T'.deg t = Y at *
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := le_inf_iff.1 e.ge |>.imp_left le_inf_iff.1
  have deg (s) : Y ⊓ T.x s ≤ T'.deg (t - s) := by
    grw [h₃, T.total_deg_eq_iInf T'.1 n, iInf_le _ s, inf_comm, Exact.inf_mixed {i}, (T.isCompl s).symm.inf_eq_bot]; simp
  have layer (s δ) : Y ⊓ T.x s ≤ T.x (s + δ) ⊔ T'.deg (t - s) ⊓ T'.x (c - δ) ⊓ T'.m (t - c - (s + δ)) := by
    rw [Exact.inf_sup' {j}, Exact.inf_sup' {j}]
    refine le_inf (le_inf (le_sup_of_le_right (deg s)) ?_) (inf_le_of_left_le (h₁.trans (total_le_sup T.flag_x.anti T'.flag_m.anti (by simp))))
    grw [h₂, h.symm.inf_x_le, total_comm]; exact total_le_sup T.flag_x.anti T'.flag_x.anti (by linarith)
  have := le_of_steps (f := fun s => -Lines.rk {i, j} (Y ⊓ T.x s)) (2 * T.unit * T'.unit) p <| eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) s _ _ => by
    have u := T.unit_pos; have u' := T'.unit_pos
    have l := T.flag_x.anti (le_add_of_nonneg_right d.le : s ≤ s + δ)
    have clip {v : ℝ → L} (f : IsFlag v) (b) : v b = v (max b 0) := by simp [f.anti.map_sup, f.top]
    have small : rank {j} (T'.deg (t - s) ⊓ T'.x (c - δ) ⊓ T'.m (t - c - (s + δ))) ≤ .ofReal (T'.unit * (2 * δ)) := by
      rw [clip T'.flag_x, clip T'.flag_m, T'.rank_eq _ (le_max_right ..) (le_max_right ..)]; gcongr; grind
    have lies : Lies {j} (T'.deg (t - s) ⊓ T'.x (c - δ) ⊓ T'.m (t - c - (s + δ))) := by legs
    have le := le_inf inf_le_right (layer s δ)
    generalize T'.deg (t - s) ⊓ T'.x (c - δ) ⊓ T'.m (t - c - (s + δ)) = V at *
    rw [Exact.inf_mixed {i}, inf_eq_right.2 l, sup_comm] at le
    have : Lines.exc {i, j} (Y ⊓ T.x s) (T.x (s + δ)) ≤ T.unit * (s + δ - s) * (T'.unit * (2 * δ)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by rw [add_sub_cancel_left]; positivity) ((excess_mono {i, j} le le_rfl).trans ?_)
      rw [excess_sup_self {i, j}, excess_mul_rank {i} {j}, ENNReal.ofReal_mul' (by positivity)]
      exact mul_le_mul' (T.flag_x.excess_le (fun _ => T.corank_x _) (by linarith)) small
    rw [Lines.realExcess_eq {i, j} _ _, inf_assoc, inf_eq_right.2 l] at this; linarith
  have z : Y ⊓ T.x t = ⊥ := le_bot_iff.1 ((deg t).trans_eq (T'.deg_eq_bot (by simp)))
  exact (Lines.rk_eq_zero {i, j}).1 (le_antisymm (by simpa [z, T.flag_x.top] using this) (Lines.rk_nonneg ..))

end

theorem joint_laws {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} {D} (t : A.IsTripod) (t' : A'.IsTripod) (g : A.IsGraph A' D) :
    (Flags.total A.deg A'.deg 1).IsSpace ∧
    (∀ a ∈ Icc 0 1, ∀ c ∈ Icc 0 1, (Flags.total A.x A'.x a ⊓ D c ⊓ Flags.total A.deg A'.deg 1).rank.toReal =
      A.unit * A'.unit / 2 * ((1 - c) ^ 2 - (max a c - c) ^ 2)) ∧
    ∀ c, (Flags.total A.x A'.m (1 - c) ⊓ D c ⊓ Flags.total A.deg A'.deg 1).rank.toReal = 0 := by
  have := t.nontrivial; have := t'.nontrivial
  obtain ⟨T, m⟩ := t.exists_models ![A.space, A'.space] 0 rfl
  obtain ⟨T', m'⟩ := t'.exists_models ![A.space, A'.space] 1 rfl
  have h := (m.isGraph_iff m' zero_ne_one).2 g
  have e (u v s c) : (Flags.total u v s ⊓ D c ⊓ Flags.total A.deg A'.deg 1).rank.toReal = Lines.rk {0, 1}
      (Lines.total (fun t => Model.leg _ 0 m.space (u t)) (fun t => Model.leg _ 1 m'.space (v t)) s ⊓ m.pair m' h.ne (D c) ⊓ Lines.total T.deg T'.deg 1) := by
    rw [← (m.pair m' h.ne).rank_eq, m.deg, m'.deg]; simp only [InfHomClass.map_inf, Model.Chart.pair_total]; rfl
  refine ⟨((t.isSpace 1).tens (t'.isSpace 1)).mono ((m.pair m' h.ne).le_iff.1 ?_), fun a ha c hc => ?_, fun c => ?_⟩
  · simpa only [Model.Chart.pair_total, Model.Chart.pair_tens, m.deg, m'.deg] using T.total_deg_le T'.1 1
  · rw [e, ← m.x, ← m'.x, ← m.unit, ← m'.unit]; exact law_on h ha.2 hc
  · rw [e, ← m.x, ← m'.m, law_off h c zero_le_one, Lines.rk_bot]

end GaussianFoundations.Moduli.Matrices
