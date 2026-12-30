import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Congruence
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinAverages

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Tower D Z} {h h' t η s B : ℝ}
  {μ : Measure (PrimePlace L)} [IsFiniteMeasure μ] {θ : PrimePlace L → Z} {m Y Y' : Z → L.SubspaceFlag}

theorem eventually_pow_le (K : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ ξ ≥ log j ^ 2, (j : ℝ) ^ K ≤ exp ξ := by
  filter_upwards [eventually_log_ge K, eventually_gt_atTop 0] with j k p ξ l
  rw [← log_le_iff_le_exp (by positivity), log_pow]; nlinarith [log_natCast_nonneg j]

theorem window_le (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D P)

theorem defect_le (y : BddFlags Y) (y' : BddFlags Y') (k : Measurable θ) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (p : 0 < h)
    (near : ∀ ξ, ∫ z in unitBand Z ξ, d2 (Y z) (Y' z) ≤ η) (t ξ) : defect D Y θ μ h t ξ ≤ defect D Y' θ μ h t ξ + μ.real univ * (2 * η) := by
  have swap {Y : Z → L.SubspaceFlag} (y : BddFlags Y) :
      defect D Y θ μ h t ξ = ∫ ω, (∫ z in unitBand Z ξ, flagDist ω.2 (D.thick h (Z.pos z - t) ω) (Y z) (Y (z * θ ω))) ∂μ :=
    integral_integral_swap (BddReal.integrable (by unfold Function.uncurry; fun_prop))
  rw [swap y, swap y', ← smul_eq_mul, ← integral_const, ← integral_add (BddReal.integrable (by fun_prop)) (integrable_const _)]
  refine integral_mono_ae (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) (o.mono fun ω o => ?_)
  refine (integral_mono (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) fun z => (flagDist_le_add _ _ _ (Marks.thick_pos o p _) (Y' z)
    (Y' (z * θ ω))).trans (add_le_add le_rfl (add_le_add (Averages.dist_le_d2 ..) (Averages.dist_le_d2 ..)))).trans ?_
  rw [integral_add, integral_add, (preserving_mul (θ ω) ξ).integral_comp (measurableEmbedding_mulRight _) fun z => d2 (Y z) (Y' z)]
  · linarith [near ξ, near (ξ + Z.pos (θ ω))]
  all_goals exact BddReal.integrable (by fun_prop)

theorem ae_onPrime (p) : ∀ᵐ ω ∂onPrime D p, LiesOver D ω.1 ω.2 := (measurableEmbedding_prodMk_left p).ae_map_iff.2 (ae_liesOver D p)

theorem ramps_le (y : BddFlags Y) (k : Measurable θ) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (b : 1 ≤ B) (moment : ∀ z, (Y z).MomentLE B) (ps : 0 < s)
    (p : 0 < h') (l : 4 * (B / s) * h' ≤ h) (t ξ) : ∫ z in unitBand Z ξ, ∫ ω, rampDist ω.2 (D.thick h' (Z.pos z - t) ω) (Y z) (Y (z * θ ω)) ∂μ ≤
      μ.real univ * (3 * s) + B / s ^ 2 * defect D Y θ μ h t ξ := by
  have tail (z) : √((Y z).sqTail ((B / s) ^ 2)) ≤ s := sqrt_le_iff.2 ⟨ps.le,
    Boxes.sqTail_le (le_trans (moment z) (ENNReal.ofReal_le_ofReal (by field_simp; exact b))) (by positivity) (sq_nonneg s)⟩
  calc _ ≤ ∫ z in unitBand Z ξ, ∫ ω, 3 * s + B / s ^ 2 * flagDist ω.2 (D.thick h (Z.pos z - t) ω) (Y z) (Y (z * θ ω)) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => rampDist_nonneg ..) (BddReal.integrable (by fun_prop)) <| .of_forall fun z =>
          integral_mono_ae (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) <| o.mono fun ω o => by
            have root {x} (n : 0 ≤ x) : √(4 * (B / s) * x) ≤ s + B / s ^ 2 * x :=
              sqrt_le_iff.2 ⟨by positivity, le_of_eq_of_le (by field_simp) (four_mul_le_sq_add ..)⟩
            grw [rampDist_le_reduced (R := B / s) (b := D.thick h (Z.pos z - t) ω) o.regular _ _ (Marks.thick_pos o p _) (by positivity)
              (le_of_eq_of_le (by simp [PrimeDivisors.thick, mul_assoc]) (Marks.thick_le o (by positivity) l le_rfl)), tail, tail, ← flagDist,
              root (flagDist_nonneg ..)]
            linarith
    _ = _ := by
      rw [integral_congr_ae (.of_forall fun z => integral_add (integrable_const _) (BddReal.integrable (by fun_prop))),
        integral_add (integrable_const _) (BddReal.integrable (by fun_prop))]
      simp [integral_const_mul, defect]

variable [Averaging L]

theorem defect_near {S} {q : Onto Z Z'} {A} (M : Models T m t η S q A) (b : Marked m) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (p : 0 < h) (k : ℕ) (ξ) :
    |defect D (T.avg m t) (T.θ · ^ k) μ h t ξ - defect D A.Y (A.C.frob · ^ k) μ h A.t ξ| ≤ μ.real univ * (2 * η) := by
  have y := A.bddFlags_Y.comp q.measurePreserving.measurable; have := A.C.measurable_frob
  have y' : BddFlags fun z => T.avg m t z := by fun_prop
  have e : defect D A.Y (A.C.frob · ^ k) μ h A.t ξ = defect D (fun z => A.Y (q z)) (T.θ · ^ k) μ h t ξ := by
    rw [defect, ← onBand, ← (preserving_onto q ξ).map_eq, integral_map (preserving_onto q ξ).aemeasurable (BddReal.measurable (by fun_prop)).aestronglyMeasurable]
    simp [defect, M.frob, M.t_eq, q.pos_hom]
  rw [e, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨defect_le y' y (by fun_prop) o p (by simpa only [d2_comm] using M.near) .., defect_le y y' (by fun_prop) o p M.near ..⟩

theorem window_near {S} {q : Onto Z Z'} {A} (M : Models T m t η S q A) (b : Marked m) (p : 0 < h) (n : 0 ≤ η) (ξ P) :
    |defect D (T.avg m t) T.θ (window D 1 P) h t ξ - defect D A.Y A.C.frob (window D 1 P) h A.t ξ| ≤ 8 * η := by
  have := defect_near (μ := window D 1 P) M b Marks.ae_lies p 1 ξ
  simp only [pow_one] at this; grw [window_le] at this; linarith

variable (T) [HasModels T]

theorem crossing_pow (a : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ h ∈ Icc ((j : ℝ) ^ a)⁻¹ (j ^ a), ∀ d, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D (T.avg m t) T.θ (window D 1 P) h t ξ' ≤ d) → ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ,
      defect D (T.avg m t) (T.θ · ^ k) (onPrime D p) (h / 4) t ξ ≤ 16 / 3 * d + ((j : ℝ) ^ a)⁻¹ := by
  obtain ⟨b, models⟩ := HasModels.fine (T := T) (a + 1)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + a + 1) * 3) (by omega)
  obtain ⟨K', two⟩ := models (K * 6 + (b + a + 1)) (by omega) (K * 6 + (b + a + 1) * 3) (by omega)
  filter_upwards [one, two, eventually_pow_le (K * 20), eventually_pow_le (K' * 20), eventually_cast_ge 200] with j one two f f' big H m fine t h mem d ξ far hyp p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have ph : 0 < h := lt_of_lt_of_le (by positivity) mem.1
  have := log_prime_pos p
  obtain ⟨Z', q, A, M, eb, small, far, g, c⟩ : ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t ((j : ℝ) ^ (a + 1))⁻¹ ∅ q A ∧ A.b = j ^ b ∧
      A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ A.R ^ 20 ≤ exp ξ ∧ p ∈ A.C.good ∧
      (A.R ^ 6 ≤ log p ∨ A.Tiles ∧ log p * A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w) := by
    obtain l | l := le_total ((j : ℝ) ^ (K * 6)) (log p)
    · obtain ⟨Z', q, A, M, eb, -, e, R, -, g⟩ := one H m fine t ∅ countable_empty
      exact ⟨Z', q, A, M, eb, by rw [e, pow_mul], by rw [R, ← pow_mul]; exact f ξ far, g p good, .inl (by rwa [R, ← pow_mul])⟩
    obtain ⟨Z', q, A, M, eb, w, e, R, tiles, g⟩ := two H m fine t ∅ countable_empty
    refine ⟨Z', q, A, M, eb, by rw [e, ← pow_mul]; gcongr; omega, by rw [R, ← pow_mul]; exact f' ξ far, g p good, .inr ⟨tiles, ?_, ?_⟩⟩
    · grw [e, l, ← pow_mul, pow_add _ (K * 6)]; field_simp; rfl
    have le {i} (k : i ≤ K * 6 + (b + a)) : 200 * (j : ℝ) ^ i ≤ j ^ (K * 6 + (b + a + 1)) := by grw [big, ← pow_succ']; exact pow_le_pow_right₀ j₁ (by omega)
    grw [eb, w, l, mem.2, mul_assoc, ← pow_add, Nat.cast_pow]
    linarith [le (i := b) (by omega), le (i := a + K * 6) (by omega), one_le_pow₀ (n := b) j₁]
  have le : (j : ℝ) ^ a ≤ j ^ (b + a + 1) := pow_le_pow_right₀ j₁ (by omega)
  have key := stage_crossing (n := j ^ (b + a + 1)) (h := h) (d := d + 8 * ((j : ℝ) ^ (a + 1))⁻¹) M.levels
    (by push_cast; linarith [le_self_pow₀ j₁ (b + a).add_one_ne_zero]) (by rwa [Nat.cast_pow])
    (by push_cast; exact ⟨le_trans (by grw [le]) mem.1, mem.2.trans le⟩) far g (by rwa [Nat.cast_pow])
    (fun ξ' l => (hyp ξ' l).mono fun P k => by linarith [(abs_le.1 (window_near M fine.marked ph (by positivity) ξ' P)).1]) k
  grw [sub_le_iff_le_add.1 (le_of_abs_le (defect_near M fine.marked (ae_onPrime p) (div_pos ph four_pos) k ξ)), key, eb, probReal_univ]
  simp only [Nat.cast_pow]; simp only [pow_add]; field_simp; linarith

theorem crossing : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∀ ε ≥ (j : ℝ)⁻¹, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, ∫ z in unitBand Z ξ',
      ∫ ω, flagDist ω.2 (D.thick (4 * h) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε) →
    ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, flagDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ 100 * ε := by
  filter_upwards [crossing_pow T 2, eventually_cast_ge 4] with j c big H m fine t h mem ε l ξ far hyp p good k
  have pj : 0 < (j : ℝ)⁻¹ := by positivity
  have le : ((j : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ := by gcongr; nlinarith
  have := c H m fine t (4 * h) ⟨by linarith [mem.1], by nlinarith [mem.2]⟩ ε ξ far hyp p good k
  simp only [defect, integral_onPrime, mul_div_cancel_left₀ h four_ne_zero] at this; linarith

theorem thin (A : ℕ) : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ ξ ≥ log j ^ 2, ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ,
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨b, models⟩ := HasModels.fine (T := T) (A * 3 + 13)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + (A * 3 + 13)) * 2) (by omega)
  use K + A + 11
  filter_upwards [one, crossing_pow T (K + (A * 3 + 13)), eventually_pow_le (K * 20), eventually_cast_ge 1000] with j one c f big H m fine t ξ far p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have marked := fine.marked
  obtain ⟨Z', q, S, M, eb, -, e, R, -⟩ := one H m fine t ∅ countable_empty
  obtain ⟨G⟩ := exists_grid (n := j ^ (b + (A * 3 + 13))) M.levels (by push_cast; exact le_trans (by linarith) (le_self_pow₀ j₁ (by omega)))
    (by rw [e, pow_mul, Nat.cast_pow])
  replace c := c H m fine t ((j : ℝ) ^ K)⁻¹ ⟨by gcongr; omega, (inv_le_one_of_one_le₀ (one_le_pow₀ j₁)).trans (one_le_pow₀ j₁)⟩ (108 / j ^ (A * 3 + 13)) ξ far
    (fun ξ' l => (tendsto_exp_atTop.eventually_ge_atTop (S.R ^ 20)).frequently.mono fun P k => by
      grw [← R, sub_le_iff_le_add.1 (le_of_abs_le (window_near M marked (inv_pos.2 S.R_pos) (by positivity) ξ' P)),
        G.thin (by rw [R, ← pow_mul]; exact f ξ' (le_trans far l)) k, eb, Nat.cast_pow, pow_add _ b]
      field_simp; norm_num) p good k
  have r := ramps_le (Y := fun z => T.avg m t z) (θ := (T.θ · ^ k)) (B := j ^ 9) (s := ((j : ℝ) ^ (A + 1))⁻¹) (h' := ((j : ℝ) ^ (K + A + 11))⁻¹)
    (h := ((j : ℝ) ^ K)⁻¹ / 4) (by fun_prop) (by fun_prop) (ae_onPrime (D := D) p) (one_le_pow₀ j₁)
    (fun z => le_trans (T.momentLE_avg fine.1 t z) (ENNReal.ofReal_le_ofReal (by
      grw [show 8 * log j + 4 ≤ (j : ℝ) ^ 2 by nlinarith only [big, log_le_self j.cast_nonneg]]; linarith))) (by positivity) (by positivity)
    (by simp only [pow_add]; field_simp; linarith) t ξ
  simp only [integral_onPrime] at r
  grw [r, c, probReal_univ, ← pow_le_pow_right₀ j₁ (Nat.le_add_left (A * 3 + 13) K)]; simp only [pow_add, pow_mul]; field_simp; nlinarith only [big]

theorem thin_steady (B : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m →
    ∀ t, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      ∫ ω, rampDist ω.2 (D.thick (exp (-log j ^ 2)) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε := by
  intro ε pε
  obtain ⟨C, one, large⟩ := exists_ge_ge 1 ((8 * (1 / 2) + 4) ^ 4 * B)
  obtain ⟨b, δ, pδ, models⟩ := HasModels.steady (T := T) B ((ε / 24) ^ 3 / C) (by positivity)
  obtain ⟨n, big, small⟩ := ((eventually_cast_ge 100).and ((tendsto_const_div_atTop_nhds_zero_nat (b : ℝ)).eventually_le_const
    (u := (ε / 24) ^ 3 / C / 25) (by positivity))).exists
  refine ⟨δ, pδ, fun U u => ?_⟩
  obtain ⟨K, -, models⟩ := models _ le_rfl ((n : ℝ) ^ 2)⁻¹ ⟨by positivity, by grw [← big]; norm_num⟩ U u
  filter_upwards [models, eventually_pow_le (K * 20), eventually_pow_le (K + 1), eventually_cast_ge (4 * (C / (ε / 24))), eventually_gt_atTop 0]
    with j models f f' l pj H m tame marking steady t ξ far P far'
  have marked := marking.marked
  obtain ⟨Z', q, A, M, eb, -, e, R, -⟩ := models H m tame marking steady t ∅ default countable_empty
  obtain ⟨G⟩ := exists_grid M.levels big e.le
  rw [pow_mul, ← R] at f
  refine (ramps_le (Y := fun z => T.avg m t z) (s := ε / 24) (h := A.R⁻¹) (by fun_prop) T.measurable_θ Marks.ae_lies one
    (fun z => le_trans (T.momentLE_avg marking t z) (ENNReal.ofReal_le_ofReal large)) (by positivity) (exp_pos _)
    (by grw [l, exp_neg, ← f' _ le_rfl, R, pow_succ]; field_simp; rfl) t ξ).trans ?_
  grw [sub_le_iff_le_add.1 (le_of_abs_le (window_near M marked (inv_pos.2 A.R_pos) (by positivity) ξ P)), G.thin (f ξ far) (f P far'), eb, small, window_le]
  field_simp; norm_num

end GaussianFoundations.SlidingFunctions.Cells.Crossing
