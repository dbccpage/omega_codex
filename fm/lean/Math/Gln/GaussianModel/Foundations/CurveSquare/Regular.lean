import Gln.GaussianModel.Foundations.CurveSquare.Jets

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A B K T X X' Y Y' : L.Sub Unit} {α : Z → ℝ} {w ε : ℝ}

theorem mem_of_near {P : Class L} (c : P.IsCopyClosedClass) (h : ∀ δ > 0, ∃ Q X, Indep B Q ∧ 0 < rk Q ∧ P X ∧ dist (B ⊓ Q) X ≤ δ * rk Q) : P B := by
  refine (c.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos hε) (2 / ε + 1)
  obtain ⟨Q, X, i, q, m, near⟩ := h δ hδ
  obtain ⟨S, T, cS, cT, d, oB, oQ⟩ := i.exists_countable
  have k (n : ℕ) : ∃ R Y, P Y ∧ On Sᶜ R ∧ (1 - rk R) * (1 + n * rk Q) ≤ 1 ∧ dist (B ⊓ R) Y ≤ n * (δ * rk Q) := by
    induction n with
    | zero => exact ⟨⊥, ⊥, by simp⟩
    | succ n ih =>
      obtain ⟨R, Y, m', o, r, near'⟩ := ih
      obtain ⟨A, cA, oA⟩ := exists_on R
      obtain ⟨g, fix, d'⟩ := exists_copy cS cT cA d
      have o' : On Sᶜ (perm g Q) := On.compl (On.image oQ g) (Site.image_of_fix fix ▸ (Set.disjoint_image_iff g.injective).2 d)
      rw [← (perm g).dist_eq, Hom.map_inf, On.fixed oB fix] at near
      refine ⟨R ⊔ perm g Q, Y ⊔ perm g X, P.sup m' (c.perm g m), by in_class, ?_, ?_⟩ <;> push_cast
      · rw [(On.indep oA (On.image oQ g) d').rk_sup, Emb.rk_eq]
        have := sub_nonneg.2 (rk_le_one R)
        linarith [show 0 ≤ (1 - rk R) * ((n + 1) * rk Q ^ 2) by positivity]
      · rw [(On.indep_compl oB o).inf_sup (On.indep_compl oB o')]; exact (dist_sup_sup ..).trans (by linarith)
  obtain ⟨R, Y, m, o, r, near⟩ := k ⌈2 / ε / rk Q⌉₊
  have l₁ := (div_le_iff₀ q).1 (Nat.le_ceil (2 / ε / rk Q))
  have l₂ := (lt_div_iff₀ q).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := 2 / ε / rk Q) (by positivity)))
  have r' := sub_nonneg.2 (rk_le_one R)
  have : (1 - rk R) * (2 / ε) ≤ 1 := by nlinarith
  rw [← mul_div_assoc, div_le_one hε] at this
  refine ⟨Y, m, (dist_triangle_left _ _ (B ⊓ R)).trans_lt ?_⟩
  rw [dist_of_le inf_le_left, (On.indep_compl oB o).rk_inf]; nlinarith [rk_le_one B, rk_le_one Q]

theorem mul_excess_le_gap_quotient (h' : IsSubbundlePair Y' X) (k' : IsSubbundlePair Y' X') (h : X ≤ Y) (k : X' ≤ Y) (v w : ℝ) : (w - v) * exc X X' ≤
    (h0 Y' Y v - (ht Y' - ht X + v * (rk X - rk Y'))) + (h0 Y' Y w - (ht Y' - ht X' + w * (rk X' - rk Y'))) := by
  unfold exc
  linarith [le_h0' (Bdl.inf h'.2 k'.2) (le_inf h'.3 k'.3) (inf_le_of_left_le h) v, le_h0' (Bdl.sup h'.2 k'.2) (le_sup_of_le_left h'.3) (sup_le h k) w,
    ht_sup_add_inf h'.2 k'.2, congrArg (v * ·) (rk_sup_add_inf X X')]

theorem layer {S} (s : IsSubbundlePair K T) (h : IsSubbundlePair Y' Y) (k : On S K := by member) (t : On S T := by member) (y' : On Sᶜ Y' := by member) (y : On Sᶜ Y := by member) :
    IsSubbundlePair (K ⊔ Y' ⊓ T) (K ⊔ Y ⊓ T) ∧ rk (K ⊔ Y ⊓ T) - rk (K ⊔ Y' ⊓ T) = (rk T - rk K) * (rk Y - rk Y') ∧
    ht (K ⊔ Y' ⊓ T) - ht (K ⊔ Y ⊓ T) = (rk T - rk K) * (ht Y' - ht Y) + (rk Y - rk Y') * (ht K - ht T) ∧
    ∀ v w, h0 (K ⊔ Y' ⊓ T) (K ⊔ Y ⊓ T) (v - w) ≤ (rk T - rk K) * h0 Y' Y v + h0 K T (-w) := by
  have p : Adds Y' Y K T (K ⊔ Y' ⊓ T) (K ⊔ Y ⊓ T) := by simpa using adds_layer h s (On.indep_compl (S := S) (by in_class) (by in_class)).symm
  have r {Y} (y : On Sᶜ Y) : rk (K ⊔ Y ⊓ T) = rk K + rk Y * (rk T - rk K) := by
    simpa using rk_layer_pow (On.indep_compl t y).symm (On.indep_compl k y).symm s.3
  refine ⟨p.isSubbundlePair_tensor, by rw [r y, r y']; ring, p.ht_eq, fun v w => (p.symm.h0_le_add w _).trans ?_⟩
  rw [add_sub_cancel]; nlinarith [h0_nonneg s (-w), rk_le_one Y, rk_nonneg Y']

variable [C.Wide]

private theorem image (F : Factor C) (f : C.Fin α) (l : w ≤ F.width) (A) (o : F.Off A := by member) :
    rk (F.K α ⊓ F.T w ⊔ F.Γ A ⊓ F.T w) - rk (F.K α ⊓ F.T w) = (h0 ⊥ A w - h0 ⊥ A (w - mass α)) / F.width ∧
    comass α / F.width * h0 ⊥ A (w - mass α) ≤ ht (F.K α ⊓ F.T w) - ht (F.K α ⊓ F.T w ⊔ F.Γ A ⊓ F.T w) := by
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite f) w
  have n : Neutral (F.Γ A ⊓ F.T w) := by member
  have low := F.comass_mul_le f.1 (Bdl.inf s.1 n.1) (by order)
  have r := F.rk_Γ_K A f.profile l; have r' := F.rk_Γ_T A l
  rw [inf_inf_distrib_right, inf_comm] at r
  rw [mul_comm, ← eq_div_iff F.width_pos.ne'] at r r'
  rw [r] at low
  exact ⟨by linear_combination rk_sup_add_inf (F.K α ⊓ F.T w) (F.Γ A ⊓ F.T w) + r' - r, by linear_combination low + ht_sup_add_inf s.1 n.1 + n.2⟩

private theorem near_max (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) (a : ℝ) (hε : 0 < ε) : ∃ (F : Factor C) (w : ℝ), 0 < w ∧ w ≤ F.width ∧
    On F.sitesᶜ Y' ∧ On F.sitesᶜ Y ∧ ∀ᶠ α in C.thin, ∃ X, C.Alg X ∧ IsSubbundlePair (F.K α ⊓ F.T w ⊔ Y' ⊓ F.T w) X ∧ X ≤ F.K α ⊓ F.T w ⊔ Y ⊓ F.T w ∧
      mass α / F.width * (h0 Y' Y (-a) - 11 * ε) ≤
        ht (F.K α ⊓ F.T w ⊔ Y' ⊓ F.T w) - ht X + (-a - w) * (rk X - rk (F.K α ⊓ F.T w ⊔ Y' ⊓ F.T w)) := by
  have b' := isSubbundlePair_bot h.1
  obtain ⟨m, mε, ma, tail⟩ := ((eventually_ge_atTop ε).and ((eventually_ge_atTop |a|).and ((tendsto_h1 b').eventually_le_const hε))).exists
  obtain ⟨v, (va : v < -a), top⟩ := ((eventually_lt_atBot (-a)).and ((tendsto_h0 (isSubbundlePair_top h.2)).eventually_le_const hε)).exists
  obtain ⟨S, c, o', o⟩ := Site.exists_large ((eventually_on Y').and (eventually_on Y))
  obtain ⟨F, l, d⟩ := C.exists_factor c (3 * m)
  replace o := On.compl o d.symm; replace o' := On.compl o' d.symm
  have k := F.width_pos; have m0 := hε.trans_le mε
  rw [abs_le] at ma
  have values {Y} (y : C.Alg Y) (o : On F.sitesᶜ Y) {b : ℝ} (p : 0 < b) : ∀ᶠ α in C.thin, ∀ B ≤ Y,
      b * exc (F.K α ⊓ F.T (3 * m) ⊔ F.Γ B ⊓ F.T (3 * m)) (F.K α ⊓ F.T (3 * m) ⊔ Y ⊓ F.T (3 * m)) ≤ ε * (mass α / F.width) := by
    obtain ⟨δ, q, e⟩ := F.values y o (ε / F.width / b) (by positivity)
    filter_upwards [C.eventually_diagonal q] with α d B le
    grw [← sup_inf_assoc_of_le Y inf_le_right, excess_inf_le₂, F.excess_jets_le₃ (F.Γ B), (excess_eq_zero₂ (b := F.T _)).2 (by simp), le, e α d.1]
    apply le_of_eq; field_simp; ring
  refine ⟨F, 3 * m, by positivity, l, o', o, ?_⟩
  filter_upwards [F.jets (by positivity) l hε, C.eventually_diagonal one_pos, C.eventually_mass_le hε, values y o (sub_pos.2 va),
    values y' o' (b := a + 3 * m) (by linarith [ma.1])] with α ⟨mw, _, jets⟩ d small e e'
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite d.fin) (3 * m)
  have r := F.rk_jets d.1.1 mw l
  have r0 := div_pos d.mass_pos k
  have hB := h0_step h a; have sB := subquotient_left_step h a
  obtain ⟨rB, dB⟩ := image F d.fin l (step Y' Y a) ⟨C.reg_step (C.alg_reg y') (C.alg_reg y) h a, on_step h o' o a⟩
  replace e := e _ (step_le h a); replace e' := e' _ le_rfl
  generalize step Y' Y a = B at *
  replace rB := rB.trans_le (c := mass α / F.width * rk B) (by rw [div_mul_eq_mul_div]; gcongr; linarith [h0_le_add' B (sub_le_self (3 * m) d.mass_pos.le)])
  rw [d.comass] at dB
  replace dB := (mul_le_mul_of_nonneg_left (le_h0_bot sB.2 le_rfl _) r0.le).trans dB
  obtain ⟨ρ, rY, lack⟩ : ∃ ρ, mass α / F.width * ρ ≤ (h0 ⊥ Y' (3 * m) - h0 ⊥ Y' (3 * m - mass α)) / F.width ∧ (a + 3 * m) * (rk Y' - ρ) ≤ 4 * ε := by
    refine ⟨rk (step ⊥ Y' (-(3 * m - mass α))), ?_, ?_⟩
    · rw [div_mul_eq_mul_div]; gcongr ?_ / _; have := h0_add_le b' (3 * m - mass α) (3 * m); rw [rk_bot] at this; linarith
    · nlinarith [mul_quot_step_le b' (-(3 * m - mass α)) m, rk_mono (step_le b' (-(3 * m - mass α))), ma.2]
  rw [← (image F d.fin l Y').1] at rY
  have u₁ := (layer (S := F.sites) s (isSubbundlePair_top h.2)).2.2.2 v (3 * m)
  have u₂ := (layer (S := F.sites) s b').2.2.2 (3 * m) (3 * m)
  have P := (layer (S := F.sites) s h).1
  have sub : F.K α ⊓ F.T (3 * m) ⊔ F.Γ Y' ⊓ F.T (3 * m) ≤ F.K α ⊓ F.T (3 * m) ⊔ F.Γ B ⊓ F.T (3 * m) := by grw [sB.3]
  have aK : C.Alg (F.K α ⊓ F.T (3 * m)) := by member
  have bK := s.1
  generalize F.K α ⊓ F.T (3 * m) = K at *
  rw [r] at u₁ u₂; rw [top_inf_eq, sup_eq_right.2 s.3] at u₁; rw [bot_inf_eq, sup_bot_eq] at u₂
  have bX : Bdl (K ⊔ F.Γ B ⊓ F.T (3 * m)) := by member
  refine ⟨(K ⊔ F.Γ B ⊓ F.T (3 * m)) ⊓ (K ⊔ Y ⊓ F.T (3 * m)) ⊔ (K ⊔ Y' ⊓ F.T (3 * m)), by member,
    ⟨P.1, Bdl.sup (Bdl.inf bX P.2) P.1, le_sup_right⟩, sup_le inf_le_right P.3, ?_⟩
  replace u₁ := (le_h0' (Bdl.sup bX P.2) le_sup_right (by simp [s.3]) _).trans u₁
  replace u₂ := (le_h0' (Bdl.inf bX P.1) (by simp) inf_le_right _).trans u₂
  generalize K ⊔ F.Γ B ⊓ F.T (3 * m) = X, K ⊔ F.Γ Y' ⊓ F.T (3 * m) = X', K ⊔ Y ⊓ F.T (3 * m) = Q, K ⊔ Y' ⊓ F.T (3 * m) = Q' at *
  have m₁ := ht_sup_add_inf (Bdl.inf bX P.2) P.1; have m₂ := rk_sup_add_inf (X ⊓ Q) Q'
  rw [inf_assoc, inf_eq_right.2 P.3] at m₁ m₂
  rw [exc] at e; rw [excess_eq_rank_sub_rank_inf₂] at e'
  have t : 0 ≤ a + 3 * m := by linarith [ma.1]
  have hY : h0 ⊥ Y' (3 * m) ≤ 3 * m * rk Y' - ht Y' + ε := by
    have := h0_sub_h1 ⊥ Y' (3 * m); rw [ht_bot, rk_bot] at this; linarith [h1_anti b' (by linarith : m ≤ 3 * m)]
  rw [hB]; generalize mass α / F.width = q at *
  linear_combination m₁ + ht_sup_add_inf bX P.2 + (a + 3 * m) * (m₂ + rk_sup_add_inf X Q) + u₁ + u₂ + 2 * jets + e + e' + dB +
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add rB rY) (rk_mono (inf_le_inf_right Q' sub))) t +
    q * (top + hY + lack + small + mul_le_mul_of_nonneg_left (rk_le_one B) d.mass_pos.le)

namespace Square

theorem alg_step (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) (a : ℝ) : C.Alg (step Y' Y a) := by
  refine mem_of_near C.copious_alg fun δ hδ => ?_
  obtain ⟨b, close, (lt : b < a)⟩ := (((Metric.tendsto_nhds.1 (tendsto_step h a) _ (half_pos hδ)).filter_mono
    (nhdsWithin_mono a Set.Iio_subset_Iic_self)).and self_mem_nhdsWithin).exists
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, b = a - 2 * c := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (mul_pos hc (half_pos hδ)) 28
  obtain ⟨F, w, p, l, o', o, near⟩ := near_max y' y h (a - c) hε
  obtain ⟨α, ⟨X, x, sX, lX, near⟩, ⟨mw, low, jets⟩, d⟩ := (near.and ((F.jets p l hε).and (C.eventually_diagonal one_pos))).exists
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite d.fin) w
  have r := F.rk_jets d.1.1 mw l
  have r0 := div_pos d.mass_pos F.width_pos
  have rQ : rk (F.T (mass α)) = mass α / F.width := by rw [eq_div_iff F.width_pos.ne', mul_comm, F.rk_T (mw.trans l), max_eq_left d.mass_pos.le]
  have os := on_step h o' o
  have oa := os a
  have cut : (F.K α ⊓ F.T w ⊔ step Y' Y a ⊓ F.T w) ⊓ F.T (mass α) = step Y' Y a ⊓ F.T (mass α) := by
    have := inf_sup_indep (X := F.K α) (Y := F.T (mass α)) (Q := step Y' Y a) F.indep F.indep
    rw [F.K_inf_T_eq_bot d.1.1 (mw.trans l) le_rfl, bot_sup_eq] at this
    have t := F.T_mono mw
    exact le_antisymm (le_inf (le_trans (by order) this.ge) inf_le_right) (by order)
  refine ⟨F.T (mass α), X ⊓ F.T (mass α), F.indep', rQ ▸ r0, by member, ?_⟩
  grw [← cut, dist_inf_inf, dist_self, add_zero, rQ]
  replace low := slopesGe_zero.1 low _ s.1 le_rfl s.3
  have oK : On F.sites (F.K α ⊓ F.T w) := by member
  generalize F.K α ⊓ F.T w = K at *
  have up := fun v => (layer (S := F.sites) s h).2.2.2 v w
  have lay t := layer s (subquotient_left_step h t) oK (by member) o' (os t)
  have gap t : h0 (K ⊔ Y' ⊓ F.T w) (K ⊔ Y ⊓ F.T w) (-t - w) - (ht (K ⊔ Y' ⊓ F.T w) - ht (K ⊔ step Y' Y t ⊓ F.T w) +
      (-t - w) * (rk (K ⊔ step Y' Y t ⊓ F.T w) - rk (K ⊔ Y' ⊓ F.T w))) ≤ 2 * ε * (mass α / F.width) := by
    have := up (-t)
    rw [(lay t).2.1, (lay t).2.2.1, r]; rw [h0_step h, r] at this; rw [r] at low
    linarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 (rk_mono (le_step h t))),
      mul_le_mul_of_nonneg_left ((sub_le_self _ (rk_nonneg Y')).trans (rk_le_one (step Y' Y t))) (mul_pos hε r0).le]
  have e₁ := mul_excess_le_gap_quotient (lay a).1 sX (by grw [step_le h]) lX (-a - w) (-(a - c) - w)
  have e₂ := mul_excess_le_gap_quotient sX (lay (a - 2 * c)).1 lX (by grw [step_le h]) (-(a - c) - w) (-(a - 2 * c) - w)
  have two := layer s (subquotient_step_step_of_le h lt.le) oK (by member) (os _) (os _)
  have tri := excess_triangle₄ X (K ⊔ step Y' Y (a - 2 * c) ⊓ F.T w) (K ⊔ step Y' Y a ⊓ F.T w)
  rw [excess_of_ge₂ two.1.3, two.2.1, r] at tri; rw [dist_comm, dist_of_le (step_anti h lt.le)] at close; rw [r] at up
  rw [dist_eq_excess_add_excess]; refine le_of_mul_le_mul_left ?_ hc
  generalize mass α / F.width = q at *
  linear_combination e₁ + e₂ + gap a + gap (a - 2 * c) + 2 * (near + up (-(a - c)) + jets) + c * tri + c * q * close.le + q * small.le

theorem reg_alg : C.Reg ≤ C.Alg := C.reg_le fun _ _ => alg_step

theorem alg_smoothing (a : C.Alg A) (b w : ℝ) : C.Alg (smoothing b A w) := reg_alg (C.reg_smoothing (C.alg_reg a) b w)
theorem alg_peak (a : C.Alg A) (w : ℝ) : C.Alg (peak A w) := reg_alg (C.reg_peak (C.alg_reg a) w)

theorem tr_smoothing (a : C.Alg A) (u : Z) (b w : ℝ) : C.tr u (smoothing b A w) = smoothing (Z.exp u * b) (C.tr u A) (Z.exp u * w) := by
  have k {A : L.Sub Unit} (a : C.Alg A) u b w : let X := C.tr u (smoothing b A w)
      Bdl X ∧ Z.exp u * hp b A w = -ht X - |Z.exp u * b| * exc X (C.tr u A) + Z.exp u * w * rk X := by
    have s := alg_smoothing a b w
    have h := ht_tr s (subbundle_smoothing ..) u
    exact ⟨h.1, by rw [h.2, (C.tr u).exc_apply_apply s a, (C.tr u).rk_eq s, hp_eq, abs_mul, abs_of_pos (Z.exp_pos u)]; ring⟩
  have e := Z.exp_pos u
  have k₁ := k a u b w; have k₂ := k (C.alg_tr u a) u⁻¹ (Z.exp u * b) (Z.exp u * w)
  simp only [C.tr_tr _ _ a, mul_inv_cancel, C.tr_one a, exp_inv, inv_mul_cancel_left₀ e.ne'] at k₂
  have s := alg_smoothing (C.alg_tr u a) (Z.exp u * b) (Z.exp u * w)
  refine (le_smoothing k₁.1 (((inv_mul_le_iff₀ e).1 (k₂.2.trans_le (le_hp k₂.1 ..))).trans k₁.2.le)).antisymm ?_
  simpa [C.tr_tr _ _ s, C.tr_one s] using (C.tr u).mono (C.alg_tr _ s) (alg_smoothing a b w)
    (le_smoothing k₂.1 (((le_inv_mul_iff₀ e).2 (k₁.2.trans_le (le_hp k₁.1 ..))).trans k₂.2.le))

end Square
end GaussianFoundations.Rules
