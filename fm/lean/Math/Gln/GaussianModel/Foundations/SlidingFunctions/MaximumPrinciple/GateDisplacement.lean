import Gln.GaussianModel.Foundations.SlidingFunctions.Box.MainMarking
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.Ramps.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces)
variable {L : Lin} [World L] {ℓ N n s : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R)

def err (N : ℕ) : ℝ := (4 * c.C + 6) / √N

omit [Fact ℓ.Prime] in
theorem err_pos (p : 0 < N) : 0 < err c N := by have := c.C_pos; unfold err; positivity

omit [Fact ℓ.Prime] in
theorem err_small (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ N in atTop, K * err c N ≤ ε :=
  ((tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K).eventually_le_const (by simpa)

theorem d2_mark_le_err {b : Fin s → ℤ_[ℓ]} {δ : Controls ℓ → UnitAddCircle} {δ' : Controls ℓ → ℝ} {E : Set (Controls ℓ)} (h : Ample N n b) (F : Finitary δ) (F' : Finitary δ')
    (rare : unif.real E ≤ (N : ℝ)⁻¹) (e : ∀ u ∉ E, ∃ t : ℝ, δ u = t ∧ |t - δ' u| ≤ ((ℓ : ℝ) ^ N)⁻¹) :
    d2 (c.mark N n b δ) (c.mark N n b fun u => ↑(δ' u)) ≤ err c N := by
  refine (c.d2_mark_le_of_rare h F (F'.map _) rare fun u m => ?_).trans ?_
  · obtain ⟨t, e, l⟩ := e u m
    rw [e, dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans l
  · rw [sqrt_inv, ← div_eq_mul_inv, ← add_div, err]; gcongr ?_ / _; linarith [c.C_pos]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {M : Coefs ℓ} (B : Frame M)
  {δ : Z → Controls ℓ → ℝ} (v : L.Place) (a : ℝ) {τ τ' : Aut L}

def moved (τ : Aut L) (Y : L.SubspaceFlag) : ℝ := rampDist v a (τ • Y) Y

theorem moved_mul (τ τ' Y) : moved v a (τ * τ') Y ≤ moved v a τ Y + moved v a τ' Y := by
  have := rampDist_triangle v a (τ • τ' • Y) (τ • Y) Y
  rwa [rampDist_aut, add_comm, ← mul_smul] at this

theorem moved_inv (τ Y) : moved v a τ⁻¹ Y = moved v a τ Y := by
  rw [moved, ← rampDist_aut v a τ, smul_inv_smul, rampDist_comm, moved]

theorem moved_le (τ Y Y') : moved v a τ Y ≤ d2 (τ • Y') Y' + 2 * rampDist v a Y' Y := by
  unfold moved
  linarith [rampDist_triangle v a (τ • Y) (τ • Y') Y, rampDist_triangle v a (τ • Y') Y' Y, rampDist_aut v a τ Y Y', rampDist_comm v a Y Y',
    rampDist_le_l2Dist v a (τ • Y') Y']

variable [Averaging L] {T c B}

theorem aut_box (h : Marked (T.main c B N n δ)) (τ : Aut L) (t z) : τ • T.box c B N n δ t z = T.avg (fun ζ => τ • T.main c B N n δ ζ) t z :=
  (T.avg_aut h t z τ).symm

theorem aut_box_congr (h : Marked (T.main c B N n δ)) (e : ∀ ζ, τ • T.natural c M N n δ 0 ζ = τ' • T.natural c M N n δ 0 ζ) (t z) :
    τ • T.box c B N n δ t z = τ' • T.box c B N n δ t z := by
  simp only [aut_box h, Tower.main, aut_smul, e]

omit [Averaging L] in
theorem on_aut_main {S} (e : ∀ ζ, (τ • T.natural c M N n δ 0 ζ).In (On S ·)) (ζ) : (τ • T.main c B N n δ ζ).In (On S ·) := by
  rw [Tower.main, aut_smul]; exact (e ζ).smul (isLat_class _) _

theorem on_aut_box {S} (h : Marked (T.main c B N n δ)) (e : ∀ ζ, (τ • T.natural c M N n δ 0 ζ).In (On S ·)) (t z) :
    (τ • T.box c B N n δ t z).In (On S ·) := aut_box h τ t z ▸ T.on_avg (h.aut τ) t z (on_aut_main e)

omit [Averaging L] in
theorem total_le_of_most {f : Z → ℝ} {z} {η : ℝ} {P : PrimePlace L → Prop} (p : 0 ≤ η) (l : ∀ ζ, f ζ ∈ Icc 0 4)
    (few : window D 1 (Z.pos z) {ω | ¬P ω} ≤ .ofReal η) (e : ∀ ω, P ω → Z.pos (T.θ ω * z⁻¹) ∈ Ioo 0 (1 / 2) → f (T.θ ω * z⁻¹) ≤ η) :
    T.total (fun ζ => B.strength T.galois ζ * f ζ) z ≤ 8 * B.top * η := by
  set μ := window D 1 (Z.pos z) with hμ
  have m := measurableSet_toMeasurable μ {ω | ¬P ω}
  have i : Integrable ((toMeasurable μ {ω | ¬P ω}).indicator fun _ => (4 : ℝ)) μ := (integrable_const _).indicator m
  have top := B.top_pos
  calc _ = ∫ ω, B.strength T.galois (T.θ ω * z⁻¹) * f (T.θ ω * z⁻¹) ∂μ := by
        rw [hμ, window_eq_restrict]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω k => by_contra fun e => k ?_).symm
        have := Frame.pos_mem (left_ne_zero_of_mul e)
        rw [T.pos_θ_mul_inv] at this; grind
    _ ≤ ∫ ω, B.top * (η + (toMeasurable μ {ω | ¬P ω}).indicator (fun _ => 4) ω) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (B.strength_nonneg _ _) (l _).1) (((integrable_const _).add i).const_mul _) (.of_forall fun ω => ?_)
        have : 0 ≤ (toMeasurable μ {ω | ¬P ω}).indicator (fun _ => (4 : ℝ)) ω := indicator_nonneg (by simp) _
        by_cases k : B.strength T.galois (T.θ ω * z⁻¹) = 0
        · simp only [k, zero_mul]; positivity
        refine mul_le_mul (B.strength_le _ _) ?_ (l _).1 top.le
        by_cases h : P ω
        · linarith [e ω h (Frame.pos_mem k)]
        · rw [indicator_of_mem (subset_toMeasurable μ {ω | ¬P ω} h)]; linarith [(l (T.θ ω * z⁻¹)).2]
    _ ≤ _ := by
        rw [integral_const_mul, integral_add (integrable_const _) i, integral_indicator_const _ m, integral_const, smul_eq_mul, smul_eq_mul]
        have a : μ.real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D _)
        have b : μ.real (toMeasurable μ {ω | ¬P ω}) ≤ η := ENNReal.toReal_le_of_le_ofReal p (by rwa [measure_toMeasurable])
        grw [a, b]; linarith

theorem d2_box_le {t z} {η : ℝ} {P : PrimePlace L → Prop} (h : Marked (T.main c B N n δ)) (p : 0 ≤ η)
    (few : window D 1 (Z.pos z) {ω | ¬P ω} ≤ .ofReal η) (e : ∀ ω, P ω → Z.pos (T.θ ω * z⁻¹) ∈ Ioo 0 (1 / 2) →
      d2 (τ • T.natural c M N n δ 0 (T.θ ω * z⁻¹)) (T.natural c M N n δ 0 (T.θ ω * z⁻¹)) ≤ η) :
    d2 (τ • T.box c B N n δ t z) (T.box c B N n δ t z) ≤ 8 * B.top * η := by
  rw [aut_box h]
  refine (T.d2_avg_le (h.aut τ) h t z).trans ?_
  simp only [Tower.main, aut_smul, Flag.d2_smul _ _ (B.strength_nonneg _ _)]
  refine total_le_of_most p (fun ζ => ⟨d2_nonneg _ _, (d2_le_norm_add _ _).trans ?_⟩) few e
  have : ‖T.natural c M N n δ 0 ζ‖ ≤ 1 := c.norm_mark_le ..
  rw [norm_aut]; linarith

theorem moved_push_le {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} {S : Finset ℕ} (hY : Marked (T.main c B N n δ)) (hX : Marked (T.main c B N n 0)) (p : 0 < N)
    (l : N + M.slack ≤ n) (dδ : ∀ ζ, DependsOn (δ ζ) S) (fe : Finitary e) (de : DependsOn e (↑S)ᶜ) (t z) :
    moved v a (R.gate (push 0 n e)) (T.box c B N n δ t z) ≤ 16 * B.top * err c N + 2 * moved v a (R.gate (push 0 n e)) (T.box c B N n 0 t z) := by
  set P := R.gate (push 0 n e)
  set P' := R.gate (push 1 n e)
  set E := R.gate (exchange ℓ M.s n)
  set A := R.gate (mix ℓ M.s n)
  let U (S : Set ℕ) := R.site '' (block 0 M.s 0 n ∪ .inr '' S)
  have copy (b : Fin M.s → ℤ_[ℓ]) (δ) : E • c.mark N n b δ = c.flag N fun x => coefficient 1 n b x + δ (x ∘ .inr) := by simp [E, Lead.mark, c.digits_lemma1]
  have off (b : Fin M.s → ℤ_[ℓ]) {δ S} (d : DependsOn δ Sᶜ) : (E • c.mark N n b δ).In (On (U S)ᶜ ·) := fun t => by
    rw [copy]
    refine On.mono (c.on N (dependsOn_map (dependsOn_union (dependsOn_coefficient 1 n b) (dependsOn_controls d)) fun x => x.1 + x.2) t)
      (R.disjoint_sites (Set.disjoint_left.2 ?_)).subset_compl_right
    rintro (⟨r, i, a⟩ | a) <;> simp +contextual
  have onY (ζ) : ((1 : Aut L) • T.natural c M N n δ 0 ζ).In (On (U S) ·) := by rw [one_smul]; exact c.on_mark _ _ _ (dependsOn_map (dδ ζ) _)
  have onX (S ζ) : (E • T.natural c M N n 0 0 ζ).In (On (U S)ᶜ ·) := off _ fun _ _ _ => rfl
  set Y := T.box c B N n δ t z
  set X := T.box c B N n 0 t z
  have h1 : moved v a P (Y + E • X) = moved v a P Y := by
    rw [moved, aut_add, ← mul_smul, aut_box_congr (τ' := E) hX fun ζ => by
      simp [mul_smul, Tower.natural, copy, P, c.digits_lemma1, coefficient_push_ne]]
    refine rampDist_add_apart v a (S := U univ) (on_aut_box hY (fun ζ => ?_) t z) (one_smul (Aut L) Y ▸ on_aut_box hY (fun ζ => ?_) t z) (on_aut_box hX (onX _) t z)
    · rw [Tower.natural, c.push_mark fe]; exact c.on_mark _ _ _ (dependsOn_univ _)
    · rw [one_smul]; exact c.on_mark _ _ _ (dependsOn_univ _)
  have h2 : moved v a P' (Y + E • X) = moved v a P X := by
    rw [moved, aut_add, ← mul_smul, aut_box_congr (τ' := 1) hY fun ζ => (c.push_mark_ne e one_ne_zero).trans (one_smul ..).symm,
      aut_box_congr (τ' := E * P) hX fun ζ => by simp [mul_smul, Tower.natural, P, P', c.push_mark fe, copy, c.digits_lemma1, coefficient_push fe],
      one_smul, add_comm, add_comm Y, rampDist_add_apart v a (S := (U S)ᶜ) (on_aut_box hX (fun ζ => ?_) t z) (on_aut_box hX (onX _) t z)
        (by simpa using on_aut_box hY onY t z), mul_smul, rampDist_aut, moved]
    rw [mul_smul, Tower.natural, c.push_mark fe]
    exact off _ fun x y k => by simp [de k]
  have h3 : moved v a A (Y + E • X) ≤ 8 * B.top * err c N := by
    have m := hY.add (hX.aut E)
    rw [aut_box hX, ← T.avg_add_apart (S := U S) hY (hX.aut E) t z (by simpa using on_aut_main (B := B) onY) (on_aut_main (onX _))]
    refine (rampDist_le_l2Dist ..).trans ?_
    rw [← T.avg_aut m]
    refine (T.d2_avg_le (m.aut A) m t z).trans ?_
    simp only [Tower.main, aut_smul, ← Flag.smul_add _ _ (B.strength_nonneg _ _), Flag.d2_smul _ _ (B.strength_nonneg _ _)]
    refine total_le_of_most (P := fun _ => True) (err_pos c p).le (fun ζ => ⟨d2_nonneg _ _, (d2_le_norm_add _ _).trans ?_⟩) (by simp) fun ω _ _ => ?_
    · have le (δ) : ‖T.natural c M N n δ 0 ζ‖ ≤ 1 := c.norm_mark_le ..
      grw [norm_aut, Flag.norm_add_le, norm_aut, le, le]; norm_num
    generalize T.θ ω * z⁻¹ = ζ
    have am := M.ample p l 0 (T.galois ζ)
    have := c.d2_add_known (am.variesOn_shift (r := 0) le_rfl ((dependsOn_coefficient 1 n (M.form 0 (T.galois ζ))).mono
      (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right) (Finitary.map ⟨S, dδ ζ⟩ ((↑) : ℝ → UnitAddCircle)))
      (am.variesOn (k := fun _ => ()) le_rfl fun _ _ _ => rfl)
    refine le_trans (le_of_eq ?_) (this.trans (by rw [err]; gcongr; norm_num))
    rw [Tower.natural, Tower.natural, copy]
    simp [aut_add, A, Lead.mark, c.digits_lemma1, add_right_comm]
  have : P = (A * P')⁻¹ * (P' * A) := by rw [eq_inv_mul_iff_mul_eq]; simp only [P, P', A, ← map_mul, push_mul_mix fe]
  have k := moved_mul v a (A * P')⁻¹ (P' * A) (Y + E • X)
  rw [← this, moved_inv] at k
  linarith [moved_mul v a A P' (Y + E • X), moved_mul v a P' A (Y + E • X)]

end GaussianFoundations.SlidingFunctions.Max
