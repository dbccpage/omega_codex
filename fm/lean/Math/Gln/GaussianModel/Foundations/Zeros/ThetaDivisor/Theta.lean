import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.LargeWidths
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.LeadingTerm

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {c : ℕ} {J S s t : Finset ℕ} {w : ℕ → ℝ}

namespace Leaves
variable (P : Leaves L T)

theorem cls_couple (d : ∀ l ∈ S, l ∉ P.C ∧ l ∉ J) : P.Cls J 0 (P.couple S P.C) := by
  simpa using Cls.couple (P := P) (ψ := 0) ⟨⟨by simp, by simp⟩, by simp, fun _ _ => T.fits_zero P.m_nonneg P.m'_nonneg,
    fun _ _ => T.fits_zero le_rfl le_rfl⟩ d subset_rfl

theorem wide_couple (k : P.Widths (P.C.card * P.m' + 1) w) (h : S ⊆ s \ P.C) (l : S.card ≤ P.C.card) : T.Wide s w (P.couple S P.C) := by
  refine (P.cls_couple (J := (s \ P.C) \ S) (by grind)).wide le_rfl k ?_
  have := P.m'_nonneg
  grw [Finset.sdiff_sdiff_eq_self h, l]; simp

theorem χJ_affine (h : c ∈ s) (J w ψ) : ∃ a b, ∀ v, P.χJ J s (update w c v) ψ = a + b * v := by
  choose a b e using T.χ_affine h w
  simp only [χJ, e, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  exact ⟨_, _, fun _ => rfl⟩

theorem lower (hC : P.C ⊆ s) (ht : t ⊆ P.C) : ∃ u, ∀ w, P.Widths (P.C.card * P.m' + 1) w → (∀ c ∈ P.C, c ∉ t → u ≤ w c) →
    ∀ S ⊆ s \ P.C, S.card + t.card ≤ P.C.card → ∀ J ⊆ (s \ P.C) \ S, P.WeightedIntersectionRank J s w (P.couple S P.C) = P.χJ J s w (P.couple S P.C) := by
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨u, h⟩ := ((s \ P.C).powerset.eventually_all.2 fun J hJ => P.large (J := J) (by grind) s hC (by grind) 0 le_rfl).exists
    exact ⟨u, fun w k l S hS _ J hJ => h J (mem_powerset.2 (hJ.trans sdiff_subset)) w _ ⟨fun i => l _ i (by simp), k.2⟩
      (P.cls_couple (by clear * - hS hJ; grind))⟩
  | insert c t nt ih =>
    obtain ⟨hc, ht⟩ := insert_subset_iff.1 ht
    obtain ⟨u, ih⟩ := ih ht
    refine ⟨u, fun w k big S hS few J hJ => ?_⟩
    obtain ⟨r, nc, rfl⟩ : ∃ r, c ∉ r ∧ insert c r = s := ⟨s.erase c, by simp, insert_erase (hC hc)⟩
    rw [card_insert_of_notMem nt] at few
    have pos : 0 < P.C.card * P.m' + 1 := by have := P.m'_nonneg; positivity
    let F (S) := P.F r w (P.couple S P.C) (P.couple S P.C · c)
    have bF (S) : Bdl (F S) := P.bdl_F_of_nonneg _ _ fun _ _ => (P.sym_couple ..).1 _ _
    have bN (S J) := Bdl.inf (P.isBundle_layer c w J) (bF S)
    have roch {S} (hS : S ⊆ insert c r \ P.C) (l : S.card ≤ P.C.card) : SlopesGe 0 ⊥ (F S) (-w c) ∧
        ∀ v, (∏ i ∈ r, w i) * (v * rk (F S) - Degrees.ht (F S)) = T.χ (insert c r) (update w c v) (P.couple S P.C) := by
      obtain ⟨n, n', h, hf, hv⟩ := (P.wide_couple k hS l).split nc
      refine (P.roch r h hf hv).imp_right fun e v => ?_
      rw [T.χ_eq_euler nc (P.sym_couple ..) (fun i hi => update_of_ne (ne_of_mem_of_not_mem hi nc) ..) (fun _ _ _ _ => rfl) fun _ _ => rfl, update_self]
      exact e v
    have known {S J} (hS : S ⊆ insert c r \ P.C) (l : S.card + t.card ≤ P.C.card) (hJ : J ⊆ (insert c r \ P.C) \ S) (v) :
        (∏ i ∈ r, w i) * (v * rk (P.N c w J ⊓ F S) - Degrees.ht (P.N c w J ⊓ F S)) = P.χJ J (insert c r) (update w c v) (P.couple S P.C) := by
      obtain ⟨a, b, e⟩ := P.χJ_affine (hC hc) J w (P.couple S P.C)
      obtain ⟨x, y⟩ := of_eventually_h0 (W := ∏ i ∈ r, w i) (d := a) (r := b) (bN S J) <| by
        filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (P.C.card * P.m' + 1)] with v x y
        rw [← e, ← ih _ (k.update le_rfl hc y) (by clear * - x big; grind) S hS l J hJ, P.VJ_insert_eq_prod_mul_h0 hc (by clear * - hJ; grind) nc (P.sym_couple ..)
          (by simpa using pos.trans_le y) (fun _ h => update_of_ne h ..) (fun _ _ _ _ => rfl) fun _ _ => rfl, update_self]
      rw [e, ← x]; linarith
    have ge : SlopesGe 0 ⊥ (P.N c w J ⊓ F S) (-w c) := by
      induction J using Finset.induction_on with
      | empty => simpa using SlopesGe.self 0 (⊥ : L.Sub Unit) _
      | insert l J n ge =>
        obtain ⟨hl, hJ'⟩ := insert_subset_iff.1 hJ
        obtain ⟨hl, nS⟩ := mem_sdiff.1 hl
        have hS' := insert_subset hl hS
        have card := card_insert_of_notMem nS
        obtain ⟨m, nC⟩ : l ∈ r ∧ l ∉ P.C := by clear * - hl hc; grind
        have e : P.couple S P.C + P.couple {l} P.C = P.couple (insert l S) P.C := by rw [P.couple_insert nS, add_comm]
        have entry {i} (hi : i ∈ P.C) : P.couple (insert l S) P.C l i = P.f := by simp [couple, hi, nC]
        obtain ⟨g, x⟩ := roch hS' (by omega)
        have le : F (insert l S) ≤ F S := inf_le_inf (e ▸ P.D_add_le r w (P.sym_couple ..) (P.sym_couple ..)) (inf_mono_fun fun i _ =>
          P.K_anti _ _ (isBoundedProfile_of_nonneg ((P.sym_couple ..).1 i c)) (isBoundedProfile_of_nonneg ((P.sym_couple ..).1 i c))
            (e ▸ le_add_of_nonneg_right (a := P.couple S P.C i c) ((P.sym_couple {l} P.C).1 i c)))
        have inside : F (insert l S) ≤ P.N c w (insert l J) := P.le_N_insert J fun i hi => by
          rw [sec, ← k.leaf nC]; split
          · exact entry hc ▸ inf_le_of_right_le (inf_le m)
          · exact entry hi ▸ P.le_D.1 inf_le_left i (mem_of_mem_insert_of_ne (hC hi) (mt (congrArg _) ‹_›)) l m (ne_of_mem_of_not_mem hi nC).symm
        rw [← eq_of_le_of_rk_le (sup_le (inf_le_inf_right _ (P.N_le_insert _ _ n)) (le_inf inside le))]
        · simpa using (ge hJ').sup g (isSubbundlePair_bot (bN ..)) (isSubbundlePair_bot (bF _))
        have y := fun v => P.χJ_insert n (insert c r) (update w c v) (P.couple S P.C)
        simp only [e, ← x, ← known hS (by omega) hJ, ← known hS (by omega) hJ', ← known (J := J) hS' (by omega) (by clear * - hJ' n; grind)] at y
        have z := rk_sup_add_inf (P.N c w J ⊓ F S) (F (insert l S))
        rw [inf_assoc, inf_eq_right.2 le] at z
        refine le_of_mul_le_mul_left (le_of_eq ?_) (prod_pos (s := r) fun i _ => k.pos pos i)
        linear_combination y 1 - y 0 - (∏ i ∈ r, w i) * z
    have x := known hS (by omega) hJ (w c)
    rw [update_eq_self] at x
    rw [← x, P.VJ_insert_eq_prod_mul_h0 hc (by clear * - hJ; grind) nc (P.sym_couple ..) (k.pos pos c) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl,
      ge.h0_eq (isSubbundlePair_bot (bN ..)) (by simp), ht_bot, rk_bot]
    ring

theorem corank_nonneg (k : P.Widths (P.C.card * P.m' + 1) w) (d : ∀ j ∈ J, j ∉ P.C) : 0 ≤ P.corank J (P.C ∪ J) w 0 := by
  obtain ⟨u, h⟩ := P.lower (s := P.C ∪ J) subset_union_left subset_rfl
  have x := h w k (by tauto) ∅ (by simp) (by simp) J (by clear * - d; grind)
  rw [χJ_eq, ← P.volume_eq (P.wide_couple k (by simp) (by simp)), couple_empty] at x
  have : P.WeightedIntersectionRank J (P.C ∪ J) w 0 ≤ P.V (P.C ∪ J) w 0 :=
    mul_le_mul_of_nonneg_left (rk_mono inf_le_right) (prod_nonneg fun i _ => (k.pos (by have := P.m'_nonneg; positivity) i).le)
  linarith

end Leaves

namespace PointEnsembleRules
variable (P : PointEnsembleRules L T)
include P

theorem det_nonneg {f : Test Z} {k : ℕ} (p : 0 ≤ f) (one : k * μ f = 1) : 0 ≤ T.tr.det (range k) fun _ _ => star (f : U Z) * f := by
  refine T.tr.det_const_nonneg _ _ k (ν f) fun b pb => ?_
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt pb (k : ℝ)
  obtain ⟨m', fits⟩ := T.exists_fits (lt_add_of_pos_right (μ f) pε)
  let X : Leaves L T := ⟨P, range k, f, 1 + b, _, m', p, fits, by rw [card_range]; linarith⟩
  refine ⟨k * m' + 1, fun J hJ => (X.corank_nonneg (J := J) (w := fun i => if i < k then k * m' + 1 else 1 + b)
    ⟨by simp +contextual [X], by simp +contextual [X, -not_lt]⟩ (by simpa [X])).trans_eq
    (sum_congr rfl fun S hS => congrArg _ (T.tr.det_congr fun i _ j _ => ?_))⟩
  have hS := mem_powerset.1 hS
  simp only [mat, Trace.withDiag, zero_add, Leaves.couple, X, Trace.star, mem_range]
  by_cases a : i < k
  · have n : i ∉ S := by clear * - a hS hJ; grind
    have e : (range k ∪ J).erase i ∩ S = S := by clear * - n hS; grind
    have e' : j ∈ S ∧ k ≤ j ↔ j ∈ S := and_iff_left_of_imp fun h => hJ j (hS h)
    simp [a, n, apply_ite ν, e, e', apply_ite Unitization.inr, apply_ite (star : U Z → U Z)]
  · have e : {j ∈ (range k ∪ J).erase i | j < k} = range k := by clear * - a; grind
    by_cases n : i ∈ S <;> simp [a, n, apply_ite μ, ← sum_filter, e, one, apply_ite Unitization.inr]

theorem thetaNonneg : ThetaNonneg T.τ := by
  suffices ∀ f : Test Z, 0 ≤ f → ∀ k, 0 ≤ theta (moment T.τ f) k 0 from fun f m => this (.mk f m)
  intro f p k
  have pow (l) : ∃ g : Test Z, ⇑g = (conv (conv (transpose f) f))^[l] (conv (transpose f) f) ∧ (star (f : U Z) * f) ^ (l + 1) = g := by
    induction l with
    | zero => exact ⟨star f * f, by simp⟩
    | succ l ih => exact ih.elim fun g h => ⟨star f * f * g, by rw [iterate_succ_apply', pow_succ', h.2, ← h.1]; simp⟩
  rw [show moment T.τ f = fun l => T.tr.t ((star (f : U Z) * f) ^ (l + 1)) from funext fun l => (pow l).elim fun g h => by
    rw [moment, ← h.1, h.2]; exact (zero_add _).symm, ← T.tr.det_eq_theta _ k (card_range _) (self_mem_range_succ k)]
  simp only [zero_add, pow_one, ite_self]
  obtain rfl | n := eq_or_ne f 0
  · exact (T.tr.det_eq_zero (self_mem_range_succ k) (by simp)).ge
  obtain ⟨z, n⟩ := DFunLike.ne_iff.1 n
  have pos : 0 < μ f := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero f.bdd.compact p n
  obtain ⟨t, pt, e⟩ : ∃ t > 0, (k + 1 : ℕ) * (t * μ f) = 1 := ⟨((k + 1 : ℕ) * μ f)⁻¹, by positivity, by field_simp⟩
  have := P.det_nonneg (k := k + 1) (Test.smul_nonneg pt.le p) (by rwa [map_smul])
  simp only [Unitization.inr_smul, star_smul, star_trivial, smul_mul_smul_comm, T.tr.det_smul] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
