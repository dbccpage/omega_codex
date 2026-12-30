import Gln.GaussianModel.MaassForms.TwoLegs.Flow.CountInvariance

noncomputable section
namespace Maass.Legs.Flowing
open GaussianFoundations Finset Filter Topology Blocks.Flowing Reduction Box
open Ideles (Place pnorm)
open Motives.Fields (Fermat IsFrob eventually_fermat)
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓦 : Wide τ F L} {X : Marked F L} {ε : ℝ} {m k : ℕ} {g : F ≃ₐ[ℚ] F}

@[simps] def conj (g : F ≃ₐ[ℚ] F) (X : Marked F L) : Marked F L := ⟨fun b => X (g.symm b), X.finite.preimage g.symm.injective.injOn, fun _ => X.neutral _⟩

@[simp] theorem conj_one : conj 1 X = X := rfl
theorem conj_conj (g') : conj g (conj g' X) = conj (g * g') X := rfl
theorem conj_zero (z : X 0 = ⊤) (g) : conj g X 0 = ⊤ := by simpa
theorem support_conj : (conj g X).support = X.support.map g.toEquiv.toEmbedding := by ext; rw [mem_map_equiv]; simp
theorem card_conj : #(conj g X).support = #X.support := by rw [support_conj, card_map]
theorem mean_conj : (conj g X).mean = X.mean := by simp [Marked.mean, expect, support_conj]

theorem eventually_conj (X : Marked F L) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 g, IsFrob p 𝔭 g →
    ∀ c ∈ insert 0 (conj g X).support, ∃ b, X b = conj g X c ∧ Fermat p 𝔭 b c :=
  ((insert 0 X.support).eventually_all.2 fun b _ => eventually_fermat b).mono fun p h prime 𝔭 g frob c m =>
    ⟨g.symm c, rfl, by simpa using h (g.symm c) (by simpa using m) prime 𝔭 g frob⟩

theorem sum_steps (𝓜 : Matrices τ F Adic.Admissible L) (X s) (d : ℝ) (k) : ∑ i ∈ range k, (rk (step 𝓜 X s 0 ((i + 1) * d)) - rk (step 𝓜 X s 0 (i * d))) ≤ 1 := by
  have := sum_range_sub (fun i : ℕ => rk (step 𝓜 X s 0 (i * d))) k
  push_cast at this
  grw [this, ← rk_nonneg (step 𝓜 X s 0 (0 * d)), rk_le_card]; simp

variable (H : ExactLine 𝓦.toMatrices) (z : X 0 = ⊤)
include H z

theorem value_eq_bot (u : Dial L) (o : ∀ b, On u.sitesᶜ (X b)) (e : #X.support = 0) {s : ℝ} (p : 0 < s) : value 𝓦.toMatrices u X s 0 = ⊥ := by
  simpa [Marked.mean, card_eq_zero.1 e] using H.rk_value u p z o

variable [HasBlocks]

theorem eventually_steps (two : g * g = 1) (m0 : 0 < m) (E j : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭, IsFrob p 𝔭 g → ∀ β > 0,
    j * exc (red ((β * Real.log (pnorm 𝔭)) • 𝓦.div (some 𝔭)) (step 𝓦.toMatrices (conj g X) (m * β) 0 (E * β)))
      (red _ (step 𝓦.toMatrices X (p * (m * β)) 0 (p * ((E + (3 * j + 4) * (#X.support + 1)) * β)))) ≤ 2 * #X.support + 3 := by
  obtain ⟨D, hD⟩ : ∃ D, D = E + (j + 1) * (#X.support + 1) + 1 := ⟨_, rfl⟩
  have low (S : Finset F) : ∀ᶠ p : ℕ in atTop, ∀ 𝔭 : Place F, p ≤ pnorm 𝔭 → ∀ 𝓑 : Blocks F L,
      ht (𝓑.plot (jetMat S m D)) / (𝓑.scale * Real.log (pnorm 𝔭)) ≤ 1 := by
    obtain ⟨C, -, low⟩ := exists_ht_jetMat L S
    refine ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C * (D : ℝ) ^ 2) |> eventually_forall_ge_atTop.2).mono
      fun p h 𝔭 l 𝓑 => ?_
    have := 𝓑.scale_pos
    exact div_le_one_of_le₀ (by grw [low, h _ l, mul_comm]; rfl) (by positivity)
  filter_upwards [eventually_conj X, eventually_conj (conj g X), low (insert 0 X.support), low (insert 0 (conj g X).support)]
    with p there back low low' prime 𝔭 frob β b
  obtain ⟨𝓑, h, off⟩ := exists_blocks 𝓦 X b
  have p0 := prime.pos
  have lp := Real.log_pos (Ideles.one_lt_pnorm' 𝔭)
  have thick {X : Marked F L} (Y : 𝓑.Line) (e : Y.mark = X) : p * (rk (Y.sections m D) - #X.support) ≤ rk (Y.sections (p * (m + 1)) (p * D)) := by
    have a := count_mul H X (s := (p * (m + 1) : ℕ) * β) (D / (m + 1)) (by positivity)
    have c := count_mul H X (s := (m + 1) * β) (D / (m + 1)) (by positivity)
    have d := (H.count_sub X (s := m * β) (s' := (m + 1) * β) (D * β) (by positivity) (by linarith)).2
    rw [show (p * (m + 1) : ℕ) * β * (D / (m + 1)) = (p * D : ℕ) * β by push_cast; field, ← h.rk_sections _ e (by positivity)] at a
    rw [show (m + 1) * β * (D / (m + 1)) = D * β by field] at c
    rw [← h.rk_sections _ e m0, c] at d
    push_cast at a
    exact le_of_mul_le_mul_left (by linear_combination (p : ℝ) * d - a) b
  let Y := X.line 𝓑 off _ (subset_insert 0 _)
  let Y' := (conj g X).line 𝓑 (fun _ => off _) _ (subset_insert 0 _)
  have n : #Y.pts = #X.support + 1 := card_insert_of_notMem (by simpa)
  have n' : #Y'.pts = #X.support + 1 := (card_insert_of_notMem (by simpa)).trans (by rw [card_conj])
  replace back := back prime 𝔭 g frob
  rw [conj_conj, two, conj_one] at back
  have a := frobenius (X := Y) (X' := Y') (k := 1) (j := j) (D := D) (E := E + #X.support + 1) (there prime 𝔭 g frob) (by simpa [Y]) (Y'.mem_unmarkedPoints₂.2 ⟨mem_insert_self .., conj_zero z g⟩)
    p0 lp (by simp) (by rw [n']; linarith) m
  have c := rk_upper (X := Y') (X' := Y) (k := 1) back p0 lp (by simp) m D
  grw [show ht (𝓑.plot (jetMat Y'.pts m D)) / _ ≤ 1 from low' 𝔭 (frob.le_pnorm prime) 𝓑, ← thick (X := X) Y rfl, h.div_eq, smul_smul, mul_comm _ β] at a
  grw [show ht (𝓑.plot (jetMat Y.pts m D)) / _ ≤ 1 from low 𝔭 (frob.le_pnorm prime) 𝓑, ← thick (X := conj g X) Y' rfl, card_conj] at c
  refine le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ ((red _).mono (h.step_le (Y := Y') (D := E + #X.support + 1) rfl m0 (conj_zero z g) ?_))
    ((red _).mono ((h.le_step (Y := Y) (m := p * (m + 1)) (D := p * (D + 2 * j * #Y.pts)) rfl (by positivity) z ?_).trans (H.step_anti X _ _ ?_))))
    j.cast_nonneg) (le_of_mul_le_mul_left (a := (p : ℝ)) (by linarith) (by positivity))
  · push_cast [card_conj]; linarith
  · rw [← mul_assoc, n, hD]; gcongr ?_ * _; norm_cast; nlinarith
  · rw [← mul_assoc]; gcongr ?_ * _; norm_cast; nlinarith

variable (u : Dial L) (o : ∀ b, On u.sitesᶜ (X b))
include o

omit [HasBlocks] in
theorem distAt_le_of_steps {V : L.Div} (v : PosDiv V) {s s' : ℝ} (p : 0 < s) (p' : 0 < s') (k0 : 0 < k)
    (h : ∀ i ∈ range k, exc (red V (step 𝓦.toMatrices (conj g X) s 0 (i * (s * #X.support / k))))
      (red V (step 𝓦.toMatrices X s' 0 ((i + 1) * (s' * #X.support / k)))) ≤ 1 / k) :
    distAt V (value 𝓦.toMatrices u X s' 0) (value 𝓦.toMatrices u (conj g X) s 0) ≤ 20 / k := by
  have : NeZero k := .of_pos k0
  have one : (1 : ℝ) ≤ 1 / k * k := by simp [k0.ne']
  have l {s : ℝ} (p : 0 < s) : |s * #X.support - k * (s * #X.support / k)| ≤ 1 / k * (k * (s * #X.support / k)) := by
    rw [mul_div_cancel₀ _ (by positivity), sub_self, abs_zero]; positivity
  have a := dist_value_cells u H p one (conj_zero z g) (fun _ => o _) (by positivity) (card_conj (X := X) ▸ l p)
  have b := dist_value_cells u H p' one z o (by positivity) (l p')
  rw [card_conj] at a
  let A (i : ℕ) := step 𝓦.toMatrices (conj g X) s 0 (i * (s * #X.support / k))
  let B (i : ℕ) := step 𝓦.toMatrices X s' 0 (i * (s' * #X.support / k))
  have oA (i : Fin k) : (cells u k).Off (A i) := off_cells u k (H.on_step p (conj_zero z g) fun _ => o _)
  have oB (i : Fin k) : (cells u k).Off (B i) := off_cells u k (H.on_step p' z o)
  have e (A B : L.Sub Unit) : distAt V B A = 2 * exc (red V A) (red V B) + (rk B - rk A) := by
    rw [distAt_eq v, dist_comm, dist_eq_two_mul_excess, (red V).rk_eq, (red V).rk_eq]; ring
  have S : ∑ i ∈ range k, exc (red V (A i)) (red V (B i)) ≤ 2 := by
    grw [sum_le_sum fun i m => (excess_triangle₄ _ _ _).trans (add_le_add (h i m) (excess_of_ge₂ ((red V).mono (monotone_step X s' 0 (by gcongr; simp)))).le),
      sum_add_distrib]
    simp only [(red V).rk_eq]; grw [sum_steps]; simp [k0.ne']; norm_num
  have M := distAt_mix_le (Q := cells u k) v u.neutral.partition oB oA
  simp only [e (A _), mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum] at M
  grw [← Partition.rk_mix _ oA, ← Partition.rk_mix _ oB, sum_cells u k (fun i => exc (red V (A i)) (red V (B i))) fun _ => exc_nonneg .., S] at M
  have c := (abs_le.1 ((abs_distAt_sub_le v ..).trans (add_le_add b a))).2
  replace a := (abs_le.1 ((abs_rk_sub_le ..).trans a)).2
  replace b := (abs_le.1 ((abs_rk_sub_le ..).trans b)).1
  rw [H.rk_value u p (conj_zero z g) fun _ => o _, mean_conj] at a
  rw [H.rk_value u p' z o] at b
  simp only [div_eq_mul_inv (20 : ℝ), div_eq_mul_inv (2 : ℝ), one_div, A, B] at a b c M ⊢; linarith

theorem exists_congruent (two : ∀ g : F ≃ₐ[ℚ] F, g * g = 1) (e : 0 < ε) : ∃ h > 0, ∀ᶠ p : ℕ in atTop, ∀ g, p.Prime → ∀ 𝔭, IsFrob p 𝔭 g → ∀ s > 0,
    distAt ((h * s * Real.log (pnorm 𝔭)) • 𝓦.div (some 𝔭)) (value 𝓦.toMatrices u X (p * s) 0) (value 𝓦.toMatrices u (conj g X) s 0) ≤ ε := by
  obtain ⟨k, small, k0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (20 : ℝ)).eventually_le_const e).and (eventually_gt_atTop 0)).exists
  obtain ⟨w, w0, hw⟩ : ∃ w > 0, (3 * (k * (2 * #X.support + 3)) + 4) * (#X.support + 1) = w := ⟨_, by positivity, rfl⟩
  refine ⟨1 / (k * w), by positivity, eventually_all.2 fun g => ((range k).eventually_all.2 fun i _ =>
    eventually_steps H z (two g) (mul_pos k0 w0) (i * (w * #X.support)) (k * (2 * #X.support + 3))).mono fun p h prime 𝔭 frob s s0 => ?_⟩
  have p0 := prime.pos
  have t : 0 < 1 / (k * w) * s * Real.log (pnorm 𝔭) := mul_pos (by positivity) (Real.log_pos (Ideles.one_lt_pnorm' 𝔭))
  refine (distAt_le_of_steps H z u o (.smul ⟨𝓦.div_nonneg _, 𝓦.divisorDegree_div _ ▸ 𝓦.unit_pos⟩ t) s0 (by positivity) k0 fun i m => ?_).trans small
  obtain n | n := (#X.support).eq_zero_or_pos
  · rw [n, show step 𝓦.toMatrices (conj g X) s 0 _ = ⊥ from sSup_eq_bot.2 fun _ ⟨T, _, _, l, _⟩ => (T.width_pos.not_ge (by simpa using l)).elim]
    grw [excess_le_rk₂, (red _).rk_eq]; simp
  replace h := h i m prime 𝔭 frob (1 / (k * w) * s) (by positivity)
  rw [show (k * w : ℕ) * (1 / (k * w) * s) = s by push_cast; field, ← le_div_iff₀' (by positivity)] at h
  refine (excess_mono₃ ((red _).mono (monotone_step _ _ _ (le_of_eq ?_))) ((red _).mono (monotone_step _ _ _ ?_))).trans (h.trans_eq (by push_cast; field))
  · push_cast; field
  grw [show (3 * (k * (2 * #X.support + 3) : ℕ) + 4 : ℝ) * (#X.support + 1) ≤ w * #X.support from mod_cast hw.trans_le (Nat.le_mul_of_pos_right _ n)]
  apply le_of_eq; push_cast; field

theorem exists_bdl_near_value_ht_le (e : 0 < ε) : ∃ C, ∀ s > 0, ∃ Y, Bdl Y ∧ dist Y (value 𝓦.toMatrices u X s 0) ≤ ε ∧ ht Y ≤ C * s := by
  obtain n | n := (#X.support).eq_zero_or_pos
  · exact ⟨0, fun s p => ⟨⊥, Bdl.bot, by simp [value_eq_bot H z u o n p, e.le], by simp⟩⟩
  obtain ⟨k, small, k0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).eventually_le_const e).and (eventually_gt_atTop 0)).exists
  have : NeZero k := .of_pos k0
  obtain ⟨C, C0, low⟩ := exists_ht_jetMat L X.support
  refine ⟨C * (k * (5 * #X.support) + #X.support + 1 + 1 : ℕ) ^ 2 * 𝓦.unit / (5 * k), fun s p => ?_⟩
  obtain ⟨β, b, rfl⟩ : ∃ β > 0, (5 * k : ℕ) * β = s := ⟨s / (5 * k), by positivity, by push_cast; field⟩
  obtain ⟨𝓑, h, off⟩ := exists_blocks 𝓦 X b
  let Y := X.line 𝓑 off _ subset_rfl
  have eq m D : Y.step m 0 D = (Y.sections m (D + 1)).map (.pull fun _ => 0) := by
    have e (x : Fin (D + 1) → L.M) : (Blocks.Jet.poly 𝓑 x).val 0 = x 0 := Blocks.Jet.poly_val x 0
    ext; simp [Blocks.Line.step, Lin.Sub.mem_map, Blocks.Jet.aff_id, e]
  obtain ⟨B, bdl, l, d⟩ := exists_low_value (k := k) (δ := 1 / k) (d := 5 * #X.support * β) u H p (by simp [k0.ne']) z o (by positivity)
    (by rw [show (5 * k : ℕ) * β * #X.support - k * (5 * #X.support * β) = 0 by push_cast; ring, abs_zero]; positivity)
    (B := fun i => Y.step (5 * k) 0 (i * (5 * #X.support) + #X.support + 1)) fun _ => eq .. ▸ Bdl.map (ht_sections ..).1
  refine ⟨B, bdl, d.trans ?_, l.trans ?_⟩
  · grw [sum_le_sum fun i _ => ?_, sum_steps 𝓦.toMatrices X ((5 * k : ℕ) * β) (5 * #X.support * β) k, ← small]
    · apply le_of_eq; ring
    have : (1 : ℝ) ≤ #X.support := mod_cast n
    rw [dist_comm, dist_of_le (h.step_le (Y := Y) rfl (by positivity) z (by push_cast; linarith))]
    exact sub_le_sub_right (rk_mono (h.le_step (Y := Y) rfl (by positivity) z (by push_cast; nlinarith))) _
  have := 𝓑.scale_pos
  grw [sum_le_card_nsmul _ _ (C * (k * (5 * #X.support) + #X.support + 1 + 1 : ℕ) ^ 2 * 𝓑.scale) fun i m => ?_]
  · rw [h.scale_eq, card_range, nsmul_eq_mul]; apply le_of_eq; push_cast; field
  rw [eq]
  exact (ht_map_le _ (ht_sections ..).1).trans ((ht_sections ..).2.trans ((low ..).trans (by gcongr; exact (mem_range.1 m).le)))

end Maass.Legs.Flowing
