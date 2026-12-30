import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.FormAndMark
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.HalvingDescent

noncomputable section

open Function Real Filter NumberField CatZeroCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading.Pair

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (ι : InfinitePlace B.E)

theorem norm_slope (w : ℕ) (X : ℝ) (a : 𝓞 B.E) : ‖slope ι w X a‖ ≤ ‖B.emb a‖ / √X ^ w := by
  rw [slope, Pi.norm_single, norm_div, Complex.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_le_pi_norm _ _

theorem single_trueValue (q i : ℕ) (φ : Γ) :
    (Pi.single ι (trueValue T ι q i φ) : B.Space) = slope ι T.w (q ^ i) (T.trace (φ ^ i)) := by
  have : √((q : ℝ) ^ i) = √q ^ i := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, mul_self_sqrt q.cast_nonneg]
  rw [slope, this, ← pow_mul, Complex.ofReal_pow]

variable {T} in
theorem short_places {F : Place T → ℝ} {a C : ℝ} (lt : a < 1)
    (h : ∀ᶠ p in filter T, 𝔼 v, F ⟨p, v⟩ ^ 2 ≤ C * (p.k : ℝ) ^ a) : (places (filter T)).Short F :=
  Scale.Small.average_of_expect (Scale.small_power lt h) (Scale.small_of_nonpos fun _ => neg_nonpos.2 (sq_nonneg _))

variable {T} in
theorem eventually_of_atTop {Q : ℝ → Prop} (h : ∀ᶠ X in atTop, Q X) : ∀ᶠ p in filter T, Q p.X :=
  (tendsto_low (single T)).eventually (Case.eventually_of_atTop h)

theorem noise_short_dist_infoSubWholeBox (γ : Place T → Γ) : (places (filter T)).Short fun j => dist (T.fibrePointNoiseBox j.1.S j.1.k j.1.X)
    (j.1.S.relabel (T.act (2 * j.1.k) (γ j)) (T.reader.box j.1.S j.1.k (2 * j.1.k) 1 j.1.X (γ j)) ∔ j.1.S.neg _) := by
  obtain ⟨a, C, lt, h⟩ := T.exists_noise_dist_infoSubWholeBox_sq_le
  exact short_places lt ((eventually_of_atTop h).mono fun p h => Finset.expect_le Finset.univ_nonempty fun v _ =>
    h p.S (p.low (single T)).sees p.k p.k_pos (p.low (single T)).k_le _)

theorem isLower_infoSubWholeBox_for_noise : (lower (filter T)).IsLower (fun j => T.fibrePointNoiseBox j.1.S j.1.k j.1.X) fun j _ v =>
    Set.range fun a => B.along (2 * j.1.k) (T.ρ (j.1.S.frob v) T.vec) (B.mul 1 j.1.k (2 * j.1.k) a) := by
  refine (lower (filter T)).isLower
    (x := fun j _ v => lineNoiseFibrePoint j.1.S.toPoints j.1.k (2 * j.1.k) (T.ρ (j.1.S.frob v) T.vec) (T.coord (j.1.S.frob v)))
    (fun j => T.isBarycentre_lower j.1.S j.1.large.pos fun _ g =>
      lineNoiseFibrePoint j.1.S.toPoints j.1.k (2 * j.1.k) (T.ρ g T.vec) (T.coord g)) fun x => ?_
  have hom := ((places (filter T)).isAlmostHom fun j => B.along (2 * j.1.k) (T.ρ (j.1.S.frob (x.v j)) T.vec)).comp
    (Scale.isAlmostHom_mul (fun _ => (1 : B.Space)) (fun j : Place T => j.1.k) fun j => 2 * j.1.k)
  have := hom.represents_range (P := fun j => j.1.S.toPoints)
    (fun j => (B.shift (2 * j.1.k) j.1.k).comp (B.atLevel (2 * j.1.k) (T.coord (j.1.S.frob (x.v j)))))
    fun j => FibrePointBoxesNoise.coord_line (T.coord_vec _) (by omega)
  simpa only [lineNoiseFibrePoint, AddMonoidHom.comp_apply] using this

abbrev farBox (j : Place T) : j.1.S.Point (T.Reg (2 * j.1.k)) :=
  j.1.S.relabel (T.act (2 * j.1.k) (j.1.S.frob j.2 ^ j.1.i)⁻¹)
    (T.reader.box j.1.S j.1.k (2 * j.1.k) 1 (j.1.q ^ j.1.i * j.1.X) 1) ∔ j.1.S.neg _

theorem group_farBox (E : Elements (filter T))
    (crude : (places (filter T)).IsCrudeSubgroup₂ (P := fun j => j.1.S.toPoints) fun j => T.fibrePointNoiseBox j.1.S j.1.k j.1.X) :
    (places (filter T)).IsCrudeSubgroup₂ (farBox T) ∧ (E.group fun j => T.fibrePointNoiseBox j.1.S j.1.k j.1.X) = E.group (farBox T) := by
  have := ((double T).bounded (filter T)).moderate_level B T.M
  have far := ((isSection_box T).pull (Scale.Pulls.average (pulls_high (single T) le_rfl))).isCrudeSubgroup
  replace far := (relabel_spec E far (fun j => T.act (2 * j.1.k) (j.1.S.frob j.2 ^ j.1.i)⁻¹)
    (fun j => (T.rep (2 * j.1.k) (j.1.S.frob j.2 ^ j.1.i)⁻¹⁻¹).toAddMonoidHom) fun _ _ => rfl).1
  simp only [Points.relabel_coneAdd, Points.relabel_neg] at far
  have near := noise_short_dist_infoSubWholeBox T fun j => (j.1.S.frob j.2 ^ j.1.i)⁻¹
  have := crude.near near
  obtain ⟨C, h⟩ := T.isBalanced.box_congruent T.isIntegral 1
  refine ⟨far, (E.group_eq_of_dist crude.self near).trans
    (E.group_eq_of_short_disagreement _ (farBox T) (short_places (C := C) (a := 19 / 20) (by norm_num) ?_))⟩
  filter_upwards [(tendsto_low (single T)).eventually (eventually_size_le T C)] with p ⟨_, _, large, level⟩
  have one : (1 : ℝ) ≤ p.k := mod_cast p.k_pos
  refine le_trans (Finset.expect_le_expect fun v _ => ?_) (h p.S (n := 2 * p.k) level p.k_pos (by omega) (by simp) one_pos
    (le_trans (by gcongr; norm_num) large) p.large.pos (by nlinarith [p.large.pos]) p.prime p.good p.i
    fun v => (p.S.frob v ^ p.i)⁻¹)
  rw [Points.Pairing.localDistance_coneAdd_neg, Points.Pairing.dis_relabel_relabel, mul_inv_cancel]
  exact le_add_of_nonneg_right (sq_nonneg _)

abbrev meanError {T : Member B W} (p : Pair T) (t n : ℕ) : ℝ := 𝔼 v : p.S.Place p.q, error T ι p.S p.i p.X t n v

theorem small_halve : (scale (filter T)).Small fun p => 2 * p.meanError ι p.k p.k - p.meanError ι (2 * p.k) (2 * p.k) := by
  suffices (places (filter T)).Small fun j =>
      2 * error T ι j.1.S j.1.i j.1.X j.1.k j.1.k j.2 - error T ι j.1.S j.1.i j.1.X (2 * j.1.k) (2 * j.1.k) j.2 by
    simpa only [Finset.expect_sub_distrib, ← Finset.mul_expect] using this.expect
  refine Scale.small_of_elements (fun j : Place T => j.1.S.atDepth j.2 j.1.X) fun E => ?_
  have := ((double T).bounded (filter T)).moderate_level B T.M
  obtain ⟨l₁, u₁, _, _, hl₁, hu₁, e₁⟩ := exists_maps ι (single T) le_rfl E
  obtain ⟨l₂, u₂, _, _, hl₂, hu₂, e₂⟩ := exists_maps ι (double T) le_rfl E
  rw [E.value_sub, E.value_const_mul, map_ofNat, e₁, e₂, sub_nonpos]
  have box := (isSection_box T).pull (Scale.Pulls.average (pulls_low (single T) le_rfl))
  have near := (noise_short_dist_infoSubWholeBox T fun _ => 1).dist_symm
  simp only [map_one, Points.relabel_one] at near box
  obtain ⟨far, same⟩ := group_farBox T E (box.isCrudeSubgroup.near near)
  have above := isUpper_box (places (filter T)) (·.1.high (single T)) (fun _ => le_rfl) (fun j => j.1.k) (fun j => 2 * j.1.k)
    (fun j => (j.1.S.frob j.2 ^ j.1.i)⁻¹) fun _ => by omega
  have bound := T.one_le_bound
  refine Elements.rank_halve ((single T).bounded _) hl₁ hl₂ hu₁ hu₂ (fun _ _ _ => ⟨_, T.coord_vec _⟩)
    (fun _ _ _ => T.reader.surjective _) (fun x => Scale.mild_of_le T.bound fun j => ?_)
    (fun x => Scale.mild_of_le (T.bound * √3 ^ T.w) fun j => ?_) (Scale.mild_of_le T.bound fun j => ?_)
    ((isLower_infoSubWholeBox_for_noise T).near near.dist_symm) above box.isCrudeSubgroup far ((E.group_eq_of_dist box.self near).trans same)
    (box.eq_zero E) (box.exists_mem E)
  · obtain ⟨prime, le : j.1.X ≤ _, -⟩ := mem_window.1 (x.mem j)
    have := prime.pos
    rw [Member.formSlope, norm_smul, norm_of_nonneg (by positivity)]
    grw [(T.dualTrace_spec (j.1.large.isFrob (x.mem j) (x.v j))).2, le]
    rw [mul_left_comm, div_mul_eq_mul_div, ← mul_pow, mul_self_sqrt (by positivity), div_self (by positivity), mul_one]
  · have large := (j.1.high (single T)).isLarge
    grw [norm_slope, div_le_iff₀ (pow_pos (sqrt_pos.2 large.pos) _), (T.trace_spec (large.isFrob (x.mem j) (x.v j))).2,
      large.le_three_mul (x.mem j), sqrt_mul zero_le_three, mul_pow, mul_assoc]
  · have := j.1.prime.pos
    grw [single_trueValue, norm_slope, div_le_iff₀ (by positivity)]
    exact (T.trace_pow_spec (j.1.S.isFrob j.1.prime j.1.good j.2) _).2

def top : Filter (Pair T) := filter T ⊓ 𝓟 {p | log p.X ^ 2 ≤ p.k}

theorem small_log : (places (top T)).Small fun j => log (3 * (j.1.q ^ j.1.i * j.1.X)) := by
  refine Scale.Small.average (f := fun p : Pair T => log (3 * (p.q ^ p.i * p.X)))
    (Scale.small_power (C := 2) one_half_lt_one (eventually_inf_principal.2 (eventually_iff.2 fun q prime _ i => ?_)))
  filter_upwards [eventually_ge_atTop (3 * q ^ i : ℝ)]
  rintro _ large p rfl rfl rfl le
  have := prime.pos
  rw [← sqrt_eq_rpow, ← mul_assoc, log_mul (by positivity) p.large.pos.ne']
  linarith [le_sqrt_of_sq_le le, log_le_log (by positivity) large]

theorem mild_top {c : Place T → B.Space}
    (h : ∀ j : Place T, ∃ r : ℝ, r ≤ 3 * (j.1.q ^ j.1.i * j.1.X) ∧ ‖c j‖ ≤ T.bound * √r ^ T.w) : (places (top T)).Mild c := by
  refine ⟨_, ((places (top T)).small_const (log T.bound)).add ((small_log T).const_mul T.w), fun j => ?_⟩
  obtain ⟨r, le, h⟩ := h j
  have one := j.1.large.1.trans j.1.le_high
  have := T.one_le_bound
  rw [exp_add, exp_nat_mul, exp_log (by linarith), exp_log (by linarith)]
  refine h.trans ?_
  gcongr
  exact sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem small_top : (scale (top T)).Small fun p => p.meanError ι p.k p.k := by
  refine Scale.Small.expect (F := fun j : Place T => error T ι j.1.S j.1.i j.1.X j.1.k j.1.k j.2)
    (Scale.small_of_elements (fun j : Place T => j.1.S.atDepth j.2 j.1.X) fun E => ?_)
  have := ((single T).bounded (top T)).moderate_level B B.Adic
  obtain ⟨l, u, _, _, hl, hu, e⟩ := exists_maps ι (single T) (l := top T) inf_le_left E
  have spec (j : Place T) := T.trace_pow_spec (j.1.S.isFrob j.1.prime j.1.good j.2) j.1.i
  have key := Elements.comp_eq_mul ((single T).bounded (top T)) hl hu (T.reader.form 1)
    (fun j => T.ρ (j.1.S.frob j.2 ^ j.1.i)⁻¹ T.vec) (ω := fun j => (√j.1.X ^ T.w) • 1)
    (ω' := fun j => slope ι T.w (j.1.q ^ j.1.i * j.1.X) 1) (a₀ := fun j => T.trace (j.1.S.frob j.2 ^ j.1.i))
    (mild_top T fun j => ⟨j.1.X, by linarith [j.1.le_high, j.1.large.pos], by
      rw [norm_smul, norm_one, norm_of_nonneg (by positivity), mul_comm]; gcongr; exact T.one_le_bound⟩)
    (Scale.mild_of_le 1 fun j => (norm_slope ..).trans (by
      rw [map_one, norm_one]
      exact div_le_self zero_le_one (one_le_pow₀ (one_le_sqrt.2 (j.1.large.1.trans j.1.le_high)))))
    (mild_top T fun j => ⟨_, by nlinarith [j.1.large.1, pow_nonneg (j.1.q.cast_nonneg (α := ℝ)) j.1.i], (spec j).2⟩)
    (fun j => by rw [(spec j).1, T.form_apply, inv_inv, mul_one]) (fun x => ?_) fun x => ?_
  · rw [e, key, sub_eq_zero.2 (congrArg _ (funext fun j => ?_)), E.rank_zero]
    have : (√j.1.X : ℂ) ≠ 0 := mod_cast (sqrt_pos.2 j.1.large.pos).ne'
    rw [← slope_eq_mul, single_trueValue, smul_one_mul, slope, slope, ← Pi.single_smul, sqrt_mul (by positivity), mul_pow,
      Complex.real_smul]
    congr 1
    push_cast
    field_simp
  · have spec (j : Place T) := T.dualTrace_spec (j.1.large.isFrob (x.mem j) (x.v j))
    have le (j : Place T) : x.p j ≤ 3 * (j.1.q ^ j.1.i * j.1.X) := by
      linarith [j.1.large.le_three_mul (x.mem j), j.1.le_high]
    have pos (j : Place T) := (mem_window.1 (x.mem j)).1.pos
    refine ⟨fun j => T.dualTrace (j.1.S.frob (x.v j)), fun j => x.p j ^ T.w, mild_top T fun j => ⟨_, le j, (spec j).2⟩,
      ((small_log T).const_mul T.w).mono fun j => ?_, fun j => ⟨pow_pos (pos j) _, ?_, ?_⟩⟩ <;> have := pos j
    · rw [Nat.cast_pow, log_pow]; gcongr; exact le j
    · rw [(spec j).1, T.form_apply, mul_one, Nat.cast_pow]
    · rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, Member.formSlope, smul_smul, Nat.cast_pow,
        mul_div_cancel₀ _ (by positivity), smul_one_mul]
  · have spec (j : Place T) := T.trace_spec ((j.1.high (single T)).isFrob (x.mem j) (x.v j))
    exact ⟨fun j => T.trace (j.1.S.frob (x.v j)),
      mild_top T fun j => ⟨_, (j.1.high (single T)).isLarge.le_three_mul (x.mem j), (spec j).2⟩,
      fun j => ⟨by rw [(spec j).1, T.form_mul], slope_eq_mul ..⟩⟩

theorem small_meanError : (scale (filter T)).Small fun p => p.meanError ι p.k p.n := by
  have level := (Scale.small_of_elements (S := places (filter T)) (fun j : Place T => j.1.S.atDepth j.2 j.1.X) fun E =>
    (E.value_sub _ _).trans_le (sub_nonpos.2 (value_error_le ι (single T) le_rfl E))).expect
  suffices (scale (filter T)).Small fun p => p.meanError ι p.k p.k from
    (level.add this).mono fun p => by simp only [Finset.expect_sub_distrib, sub_add_cancel, le_rfl]
  obtain ⟨a₁, C₁, -, lt₁, nonneg, h₁⟩ := small_halve T ι
  obtain ⟨a₂, C₂, -, lt₂, -, h₂⟩ := small_top T ι
  obtain ⟨C, -, descent⟩ := exists_le_of_doubling (max_lt lt₁ lt₂) (max C₁ C₂)
  have weaken {k : ℕ} (one : 1 ≤ k) {a a' C C' : ℝ} (h : a ≤ a') (h' : C ≤ C') (nonneg : 0 ≤ C') :
      C * (k : ℝ) ^ a ≤ C' * (k : ℝ) ^ a' := by gcongr; exact mod_cast one
  refine Scale.small_power (C := max C (max C₁ C₂)) (max_lt lt₁ lt₂) (eventually_iff.2 fun q prime good i => ?_)
  filter_upwards [eventually_iff.1 h₁ q prime good i, eventually_iff.1 (eventually_inf_principal.1 h₂) q prime good i,
    tendsto_log_atTop.eventually_ge_atTop 5]
  rintro _ h₁ h₂ large p rfl rfl rfl
  obtain big | few := le_or_gt ⌈log p.X ^ 2⌉₊ p.k
  · exact (h₂ p rfl rfl rfl (Nat.ceil_le.1 big)).trans (weaken p.k_pos (by simp) (by simp) (by positivity))
  let at' (k) (ge : p.k ≤ k) (lt : k < 2 * ⌈log p.X ^ 2⌉₊) : Pair T :=
    ⟨p.S, k, k, p.q, p.i, p.X, p.k_pos.trans ge, le_rfl, by
      have : (k : ℝ) < 2 * ⌈log p.X ^ 2⌉₊ := mod_cast lt
      push_cast
      nlinarith [Nat.ceil_lt_add_one (sq_nonneg (log p.X)), sq_nonneg (log p.X)], p.prime, p.good, p.large, p.sees⟩
  refine (descent (fun k => p.meanError ι k k) p.k ⌈log p.X ^ 2⌉₊ p.k_pos (by omega) (fun k ge lt => ?_)
    fun k ge big lt => ?_).trans (weaken p.k_pos le_rfl (by simp) (by positivity))
  · exact sub_le_iff_le_add'.1 ((h₁ (at' k ge (by omega)) rfl rfl rfl).trans
      (weaken (p.k_pos.trans ge) (by simp) (by simp) (by positivity)))
  · exact (h₂ (at' k ge lt) rfl rfl rfl (Nat.ceil_le.1 big)).trans
      (weaken (p.k_pos.trans ge) (by simp) (by simp) (by positivity))

end FontaineMazurTheory.Fine.HalfLevelBoxReading.Pair
