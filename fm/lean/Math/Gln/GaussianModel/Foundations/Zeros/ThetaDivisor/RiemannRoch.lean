import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.ImposingZeros

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter Topology
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {s : Finset ℕ} {w w' n n' : ℕ → ℝ} {ψ : ℕ → ℕ → Test Z} {f g : ℕ → Test Z} {y : ℕ} {v : ℝ}

def Tr.Wide (T : Tr Z) (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : Prop := Sym ψ ∧ ∃ m : ℕ → ℕ → ℝ,
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → T.Fits (ψ i j) (m i j) (m j i)) ∧ ∀ i ∈ s, ∑ j ∈ s.erase i, m i j < w i

namespace Tr.Wide

theorem mono (h : T.Wide s w ψ) (l : ∀ i ∈ s, w i ≤ w' i) : T.Wide s w' ψ :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i hi => (h.2 i hi).trans_le (l i hi)⟩⟩

theorem pos (h : T.Wide s w ψ) (hy : y ∈ s) : 0 < w y :=
  have ⟨h, _, k, l⟩ := h
  (sum_nonneg fun j hj => (μ_nonneg (h.nonneg y j)).trans (k y hy j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).le.1).trans_lt (l y hy)

theorem room (h : T.Wide s w ψ) : ∃ ε > 0, T.Wide s (fun i => w i - ε) ψ := by
  obtain ⟨h, m, k, l⟩ := h
  obtain ⟨ε, l, p⟩ := ((s.eventually_all.2 fun i hi => eventually_add_mul_lt (l i hi) 1).and eventually_mem_nhdsWithin).exists
  exact ⟨ε, p, h, m, k, fun i hi => by linarith [l i hi]⟩

theorem split (h : T.Wide (insert y s) w ψ) (hy : y ∉ s) : ∃ n n' : ℕ → ℝ, T.Wide s (fun i => w i - n i) ψ ∧
    (∀ i ∈ s, 0 ≤ ψ i y ∧ T.Fits (ψ i y) (n i) (n' i)) ∧ ∑ i ∈ s, n' i < w y := by
  obtain ⟨h, m, k, l⟩ := h
  refine ⟨(m · y), m y, ⟨h, m, fun i hi j hj => k i (by simp [hi]) j (by simp [hj]), fun i hi => ?_⟩,
    fun i hi => ⟨h.nonneg _ _, k i (by simp [hi]) y (by simp) (ne_of_mem_of_not_mem hi hy)⟩, erase_insert hy ▸ l y (by simp)⟩
  linarith [l i (by simp [hi]), sum_erase_insert hy hi (m i)]

theorem width_pos (h : T.Wide s (fun i => w i - n i) ψ) (a : Adm s n f) (i) (hi : i ∈ s) : 0 < w i := by
  linarith [h.pos hi, μ_nonneg (a i hi).1, (a i hi).2]

end Tr.Wide

namespace PointEnsembleRules
variable (P : PointEnsembleRules L T)

def Roch (s : Finset ℕ) : Prop := ∀ ⦃w n n' : ℕ → ℝ⦄ ⦃ψ⦄ ⦃f : ℕ → Test Z⦄ ⦃v⦄, T.Wide s (fun i => w i - n i) ψ →
  (∀ i ∈ s, 0 ≤ f i ∧ T.Fits (f i) (n i) (n' i)) → ∑ i ∈ s, n' i < v →
    SlopesGe 0 ⊥ (P.F s w ψ f) (-v) ∧ ∀ u, (∏ i ∈ s, w i) * (u * rk (P.F s w ψ f) - ht (P.F s w ψ f)) = T.euler s w ψ f u

theorem Roch.h0_eq {P : PointEnsembleRules L T} (H : P.Roch s) (h : T.Wide s (fun i => w i - n i) ψ) (hf : ∀ i ∈ s, 0 ≤ f i ∧ T.Fits (f i) (n i) (n' i))
    (hv : ∑ i ∈ s, n' i < v) : (∏ i ∈ s, w i) * h0 ⊥ (P.F s w ψ f) v = T.euler s w ψ f v := by
  obtain ⟨g, e⟩ := H h hf hv
  rw [← e, g.h0_eq (isSubbundlePair_bot (P.bdl_F_of_nonneg w ψ fun i hi => (hf i hi).1)) (by simp), ht_bot, rk_bot]; ring

def defect (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) (f : ℕ → Test Z) : ℝ := -((∏ i ∈ s, w i) * ht (P.F s w ψ f)) - T.euler s w ψ f 0

section
variable (ih : ∀ t ⊂ s, P.Roch t)
include ih

theorem volume_of_smaller (h : T.Wide s w ψ) : P.V s w ψ = T.χ s w ψ := by
  induction s using Finset.induction_on with
  | empty => simp [V, D, Tr.χ]
  | insert y s hy _ =>
    obtain ⟨n, n', k, hf, hv⟩ := h.split hy
    rw [P.V_insert hy h.1 (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (h.pos (by simp)),
      T.χ_eq_euler hy h.1 (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl, (ih s (ssubset_insert hy)).h0_eq k hf hv]

variable (h : T.Wide s (fun i => w i - n i) ψ)
include h

theorem rk_of_smaller {φ : ℕ → Z → ℝ} (a : ∀ i ∈ s, IsBoundedProfile (φ i) ∧ mass (φ i) ≤ n i) :
    (∏ i ∈ s, w i) * rk (P.D s w ψ ⊓ P.KernelInfimum s w φ) = T.χ s (fun i => w i - mass (φ i)) ψ := by
  rw [P.rk_fibre h.1 fun i hi => ⟨(a i hi).1, by linarith [h.pos hi, (a i hi).2]⟩]
  exact P.volume_of_smaller ih (h.mono fun i hi => by linarith [(a i hi).2])

theorem euler_of_smaller (a : Adm s n f) (v) : T.euler s w ψ f v = T.euler s w ψ f 0 + (∏ i ∈ s, w i) * rk (P.F s w ψ f) * v := by
  rw [T.euler_eq, F, P.rk_of_smaller ih h fun i hi => ⟨isBoundedProfile_of_nonneg (a i hi).1, (a i hi).2⟩]; rfl

theorem tendsto_defect (a : Adm s n f) :
    Tendsto (fun v => (∏ i ∈ s, w i) * h0 ⊥ (P.F s w ψ f) v - T.euler s w ψ f v) atTop (𝓝 (P.defect s w ψ f)) :=
  (((Rules.tendsto_sub_h0 (P.bdl_F_of_nonneg w ψ fun i hi => (a i hi).1)).const_mul _).neg.sub_const _).congr fun v => by
    rw [P.euler_of_smaller ih h a v]; ring

theorem defect_le_update (a : Adm s n f) (m : y ∈ s) {φ : Test Z} (q : 0 ≤ φ) (l : μ (f y + φ) ≤ n y) :
    P.defect s w ψ f ≤ P.defect s w ψ (update f y (f y + φ)) := by
  refine le_of_tendsto_of_tendsto (P.tendsto_defect ih h a) (P.tendsto_defect ih h (a.update (add_nonneg (a y m).1 q) l)) ?_
  obtain ⟨t, hy, rfl⟩ : ∃ t, y ∉ t ∧ insert y t = s := ⟨s.erase y, by simp, insert_erase m⟩
  obtain ⟨x, x', k, fit, -⟩ := h.split hy
  obtain ⟨ε, p, k⟩ := k.room
  choose b hb using fun j => T.exists_fits (lt_add_of_pos_right (μ (f j)) p)
  obtain ⟨v, hv⟩ := φ.bdd.compact.bddAbove_image (f := fun z => ∑ j ∈ t, (b j + Z.exp z * x' j)) (by fun_prop)
  have p' : 0 < (w y - n y) / 3 := div_pos (h.pos m) three_pos
  obtain ⟨c, hf⟩ := T.exists_fits (lt_add_of_pos_right (μ (f y)) p')
  obtain ⟨c', hφ⟩ := T.exists_fits (lt_add_of_pos_right (μ φ) p')
  filter_upwards [eventually_gt_atTop (c + c' + (v + 1))] with u hu
  have := P.impose (N := ⊤) hy h.1 (fun i hi => (a i hi).1) q hf hφ (by rw [map_add] at l; linarith) hu
    (prod_pos (s := t) fun i hi => h.width_pos a i (by simp [hi])) Bdl.top (Class.top _) (by simp) (T.falls hy h.1 w f φ) fun z hz v' l =>
    (top_inf_eq (P.F t w ψ _)).symm ▸ (ih t (ssubset_insert hy)).h0_eq (n := fun j => μ (f j) + ε + x j) (k.mono fun i hi => by linarith [(a i (by simp [hi])).2])
      (fun j hj => ⟨add_nonneg (a j (by simp [hj])).1 (shift_nonneg (fit j hj).1 z), (hb j).add ((fit j hj).2.shift z)⟩) (by linarith [hv ⟨z, hz, rfl⟩])
  simp only [top_inf_eq, prod_insert hy] at this ⊢
  linarith

theorem defect_mono (a : Adm s n f) (b : Adm s n g) (l : ∀ i ∈ s, f i ≤ g i) (e : ∀ i ∉ s, f i = g i) : P.defect s w ψ f ≤ P.defect s w ψ g := by
  suffices ∀ t ⊆ s, P.defect s w ψ f ≤ P.defect s w ψ (t.piecewise g f) by
    convert this s subset_rfl; ext1 i; by_cases hi : i ∈ s <;> simp [*]
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert y t hy k =>
    intro i
    obtain ⟨m, i⟩ := insert_subset_iff.1 i
    simpa [piecewise_insert, hy] using (k i).trans (P.defect_le_update ih h
      (fun j hj => by by_cases e : j ∈ t <;> simp [e, a j hj, b j hj]) m (sub_nonneg.2 (l y m)) (by simpa [hy] using (b y m).2))

theorem defect_nonneg (a : Adm s n f) : 0 ≤ P.defect s w ψ f := by
  refine le_trans ?_ (P.defect_mono ih h (f := s.piecewise 0 f) (fun i hi => by simpa [hi] using (μ_nonneg (a i hi).1).trans (a i hi).2) a
    (fun i hi => by simpa [hi] using (a i hi).1) (by simp +contextual))
  have : P.KernelInfimum s w (s.piecewise 0 f ·) = ⊤ := (Finset.inf_eq_top_iff ..).2 fun i hi => by simpa [hi] using P.K_zero i (h.width_pos a i hi)
  rw [defect, F, this, T.euler_zero w ψ (by simp +contextual), inf_top_eq, (P.const_neutral (P.const_D ..)).2]; simp

end

theorem roch (s : Finset ℕ) : P.Roch s := by
  induction s using Finset.strongInduction with | H s ih => ?_
  intro w n n' ψ f v h hf hv
  have a : Adm s n f := fun i hi => ⟨(hf i hi).1, (hf i hi).2.le.1⟩
  have pW := prod_pos (h.width_pos a)
  obtain ⟨C, pC, hC⟩ := T.exists_error s w ψ n
  have error {g} (a : Adm s n g) : P.defect s w ψ g + (∏ i ∈ s, w i) * (ht (P.F s w ψ g) - rk (P.F s w ψ g) * ∑ i ∈ s, ν (g i)) ≤ C * ∑ i ∈ s, T.E (g i) := by
    rw [defect]; linarith [neg_le_of_abs_le (hC g a), P.euler_of_smaller ih h a (∑ i ∈ s, ν (g i))]
  constructor
  ·
    refine P.slopesGe_of_affine (P.isBundle_of_profile ..) (h.width_pos a) hf hv (fun g a y hy => ?_) (div_nonneg pC pW.le) fun g a => ?_
    · obtain ⟨x, x', e⟩ := T.χ_affine hy (fun i => w i - μ (g i)) ψ
      refine ⟨(x + x' * w y) / ∏ i ∈ s, w i, -x' / ∏ i ∈ s, w i, fun φ p l => ?_⟩
      have := P.rk_of_smaller ih h (φ := update (g ·) y φ) fun i hi => by
        by_cases e : i = y
        exacts [by simp [e, p, l], by simp [e, isBoundedProfile_of_nonneg (a i hi).1, (a i hi).2]]
      rw [P.Ks_eq_erase_inf hy, P.Ks_congr_of_eqOn (φ' := (g ·)) w (by simp +contextual), update_self, ← inf_assoc,
        funext (apply_update (fun i φ => w i - mass φ) (fun i => ⇑(g i)) y φ)] at this
      field_simp; linarith [this.trans (e _)]
    · rw [div_mul_eq_mul_div, le_div_iff₀' pW, ← F]; linarith [error a, P.defect_nonneg ih h a]
  ·
    suffices P.defect s w ψ f = 0 by intro u; rw [defect] at this; linarith [P.euler_of_smaller ih h a u]
    refine (P.defect_nonneg ih h a).antisymm' (le_of_forall_gt fun η p => ?_)
    obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (C * s.card)
    choose! g l x _ E using fun i hi => (hf i hi).2.exists_ge p
    have b : Adm s n (s.piecewise g f) := fun i hi => by simp [hi, x, (a i hi).1.trans (l i hi)]
    have slope := slopesLe_zero.1 (P.slopesLe_kernelInfimum w fun i hi => (b i hi).1) _ (P.bdl_F_of_nonneg w ψ fun i hi => (b i hi).1) bot_le inf_le_right
    have E := sum_le_card_nsmul s (fun i => T.E (s.piecewise g f i)) ε fun i hi => by simp [hi, E]
    rw [ht_bot, rk_bot] at slope; rw [nsmul_eq_mul] at E
    linarith [error b, P.defect_mono ih h a b (by simp +contextual [l]) (by simp +contextual), mul_le_mul_of_nonneg_left slope pW.le,
      mul_le_mul_of_nonneg_left E pC]

theorem volume_eq (h : T.Wide s w ψ) : P.V s w ψ = T.χ s w ψ := P.volume_of_smaller (fun t _ => P.roch t) h

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
