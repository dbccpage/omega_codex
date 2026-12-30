import Gln.Reciprocity.FontaineMazur.Boxes.Reading.ReadingLimits

noncomputable section

open Real Filter Function NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces

variable {B : Boxes.Base} {Ω Ω' α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {t n T : ℕ}
  {ξ ξ' : Ω → B.Torus} {ζ : Ω' → B.Torus} {Z : Ω → α} {W : Ω → β} {ε r Λ : ℝ} {F : Finset B.Torus}

namespace Points

variable (P : Points)

private theorem sq_le_of_le_five {d a b c K : ℝ} (pos : 0 ≤ d) (ha : 100 * a ^ 2 ≤ K) (hb : 100 * b ^ 2 ≤ K)
    (hc : 100 * c ^ 2 ≤ K) (le : d ≤ 2 * (a + b) + c) : d ^ 2 ≤ K :=
  (pow_le_pow_left₀ pos le 2).trans (by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c), sq_nonneg a])

theorem isTame_of_isMark {x : P.Point Ω} (h : P.IsMark x) : P.IsTame ‖x‖ x := fun ε pos le => by
  refine ⟨Unit, inferInstance, inferInstance, P.sum x 0, 1, ?_, by
    simpa using le_div_self (EuclideanCone.norm_nonneg x) pos le, by simpa using pos.le⟩
  obtain ⟨A, D, _, _, _, _, e, h⟩ := h
  refine ⟨A, D × Unit, ‹_›, ‹_›, inferInstance, inferInstance,
    (Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl _)), h.imp ?_ ?_⟩ <;>
  · rintro rfl
    rw [← P.relabel_relabel, ← P.sum_zero (A := D), relabel_prodAssoc_symm, P.relabel_prodCongr, relabel_zero]

theorem isTame_zero (h : 0 ≤ Λ) : P.IsTame Λ (0 : P.Point Ω) := fun ε pos _ => ⟨Unit, inferInstance, inferInstance, _, 0, P.isMark_info isUniform_id,
    by simpa using div_nonneg h pos.le, by simpa [EuclideanCone.zero_smul] using pos.le⟩

variable {P} in
theorem IsTame.mono {x : P.Point Ω} (h : P.IsTame Λ x) (le : Λ ≤ r) : P.IsTame r x := fun ε pos one => by
  obtain ⟨D, _, _, y, a, mark, norm, near⟩ := h ε pos one
  exact ⟨D, ‹_›, ‹_›, y, a, mark, norm.trans (by gcongr), near⟩

variable {P} in
theorem IsTame.smul {x : P.Point Ω} (h : P.IsTame Λ x) (a : ℝ≥0) : P.IsTame ((1 + a) ^ 2 * Λ) (a • x) := fun ε pos one => by
  obtain ⟨D, _, _, y, b, mark, norm, near⟩ :=
    h (ε / (1 + a)) (by positivity) ((div_le_self pos.le (by simp)).trans one)
  have := EuclideanCone.norm_nonneg y
  refine ⟨D, ‹_›, ‹_›, y, a * b, mark, ?_, ?_⟩
  · calc _ = a * (b * ‖y‖) := mul_assoc ..
      _ ≤ (1 + a) * (Λ / (ε / (1 + a))) := by gcongr ?_ * ?_; simp
      _ = _ := by field_simp
  · rw [mul_smul, dist_smul_smul]
    calc _ ≤ (1 + a) * (ε / (1 + a)) := by gcongr ?_ * ?_; simp
      _ = _ := by field_simp

variable {P} in
theorem IsTame.relabel {x : P.Point Ω} (h : P.IsTame Λ x) (e : Ω ≃ Ω') : P.IsTame Λ (P.relabel e x) := fun ε pos one => by
  obtain ⟨D, _, _, y, a, ⟨A, A', _, _, _, _, f, mark⟩, norm, near⟩ := h ε pos one
  refine ⟨D, ‹_›, ‹_›, P.relabel (e.prodCongr (.refl D)) y, a,
    ⟨A, A', ‹_›, ‹_›, ‹_›, ‹_›, f.trans (e.prodCongr (.refl D)), ?_⟩, by rwa [norm_relabel],
    by rwa [proj_relabel_prodCongr, ← relabel_smul, dist_relabel]⟩
  simpa only [← P.relabel_relabel, (P.relabel_injective _).eq_iff] using mark

variable {P} in
theorem IsTame.norm_le {x : P.Point Ω} (h : P.IsTame Λ x) : ‖x‖ ≤ Λ + 1 := by
  obtain ⟨D, _, _, y, a, -, norm, near⟩ := h 1 one_pos le_rfl
  grw [EuclideanCone.norm_def, dist_triangle _ (a • P.proj y), near, ← EuclideanCone.norm_def,
    EuclideanCone.norm_smul, norm_proj_le, norm]
  linarith

variable [P.Descends]

theorem relabel_reading (h : Fills t ξ) (e : Ω ≃ Ω') :
    P.relabel e (P.reading t ξ) = P.reading t fun x => ξ (e.symm x) := by
  have := ((P.isConeEmbedding_relabel e).isometry.continuous.tendsto _).comp (P.tendsto_shiftedReading h)
  refine tendsto_nhds_unique this ((P.tendsto_shiftedReading (h.comp_equiv e.symm)).congr fun n => ?_)
  rw [comp_apply, shiftedReading, shiftedReading, relabel_proj_info]

theorem relabel_reading_eq (h : Fills t ξ) (e : Ω ≃ Ω') (eq : ∀ x, ζ (e x) = ξ x) :
    P.relabel e (P.reading t ξ) = P.reading t ζ := by
  rw [P.relabel_reading h]
  simp only [← eq, Equiv.apply_symm_apply]

theorem reading_comp_fst (h : Fills t ξ) : (P.reading t fun x : Ω × Ω' => ξ x.1) = P.sum (P.reading t ξ) 0 := by
  have := ((P.isConeEmbedding_inl Ω Ω').isometry.continuous.tendsto _).comp (P.tendsto_shiftedReading h)
  exact tendsto_nhds_unique (P.tendsto_shiftedReading h.comp_fst) (this.congr fun _ => P.sum_proj_info_zero _)

theorem reading_comp_snd (h : Fills t ξ) : (P.reading t fun x : Ω' × Ω => ξ x.2) = P.sum 0 (P.reading t ξ) := by rw [← P.relabel_prodComm, ← P.reading_comp_fst h, P.relabel_reading h.comp_fst]; rfl

theorem reading_add_const (h : Fills t ξ) (a : B.Torus) : (P.reading t fun x => ξ x + a) = P.reading t ξ := by
  simpa using P.dist_reading_add_coneAdd_le_sqrt (t := t) (ξ := ξ) (Z := fun _ => ())
    (fun b hb => by simpa using h b hb) (isUniform_const _) fun _ => a

theorem reading_eq_info (h : Fills t ξ) (digits : ∀ x, B.ϖ ^ t • ξ x = 0) : P.reading t ξ = P.info ξ := by
  refine tendsto_nhds_unique (P.tendsto_shiftedReading h) (tendsto_const_nhds.congr fun n => ?_)
  have uniform : IsUniform ξ := by simpa only [B.round_eq_self (digits _)] using h.isUniform_round
  rw [← P.proj_sum_eq_left (P.info ξ) (P.info fun d : B.Digits n => d), ← P.info_prodMap uniform isUniform_id]
  refine congrArg _ (P.info_congr fun x y => ?_)
  simp only [Prod.mk.injEq, add_comm (ξ _), B.round_add _ (digits _)]
  exact and_congr_left fun eq => by rw [eq, add_right_inj]

theorem norm_reading_le (h : Fills t ξ) : ‖P.reading t ξ‖ ≤ √(t * B.unit) := by
  refine le_of_tendsto' ((P.tendsto_shiftedReading h).dist (tendsto_const_nhds (x := 0))) fun n => ?_
  rw [← P.proj_sum_eq_left 0 (P.whole (B.Digits n)), ← info_snd]
  refine (P.dist_proj_le ..).trans ?_
  rw [P.info_pair (h.isIndependent_shift _), dist_coneAdd_self, P.norm_info (h.add_snd _).isUniform_round,
    (h.add_snd _).logRange_round]

theorem dist_reading_info_sq_le_log (h : Fills t ξ) (hr : 0 ≤ r) (m : ℕ) :
    100 * dist (P.reading t ξ) (P.info fun x => B.round t (ξ x)) ^ 2 ≤ B.carry * (log (2 + r) + log m) := by
  have norm := (le_sqrt (EuclideanCone.norm_nonneg _) (by positivity [B.unit_pos])).1 (P.norm_reading_le h)
  rw [dist_comm, dist_sq_eq, P.norm_info_sq h.isUniform_round, h.logRange_round]
  nlinarith [P.le_inner_info_round_reading h, B.one_le_carry, log_natCast_nonneg m,
    log_le_log two_pos (le_add_of_nonneg_right hr)]

theorem dist_reading_info_sq_le (h : Fills t ξ) :
    dist (P.reading t ξ) (P.info fun x => B.round t (ξ x)) ^ 2 ≤ B.carry := by
  have := P.dist_reading_info_sq_le_log h le_rfl 1
  rw [Nat.cast_one, log_one, add_zero, add_zero] at this
  nlinarith [B.one_le_carry, log_le_self zero_le_two]

theorem dist_reading_le (h : Fills t ξ) (h' : Fills t ξ') (near : ∀ x, B.len t (ξ x - ξ' x) ≤ ε) :
    dist (P.reading t ξ) (P.reading t ξ') ≤ B.modulus ε := le_of_tendsto_of_tendsto ((P.tendsto_shiftedReading h).dist (P.tendsto_shiftedReading h')) (B.tendsto_modulus t ε)
    ((eventually_ge_atTop t).mono fun _ le => (P.dist_proj_le ..).trans (P.dist_info_shift_le h h' near le))

theorem dist_reading_sq_le (h : Fills t ξ) (h' : Fills t ξ') (few : ∀ x, ∃ y ∈ F, B.len t (ξ x - ξ' x - y) ≤ r) :
    dist (P.reading t ξ) (P.reading t ξ') ^ 2 ≤ B.carry * (log (2 + r) + log F.card) := by
  have hr : 0 ≤ r := (few (Classical.arbitrary _)).elim fun _ h => (B.len_nonneg ..).trans h.2
  refine sq_le_of_le_five dist_nonneg (P.dist_reading_info_sq_le_log h hr _) (P.dist_reading_info_sq_le_log h' hr _)
    (P.dist_info_sq_le_carry (t := t) h.isUniform_round h'.isUniform_round ξ ξ' hr
      (fun x => (few x).imp fun _ h => ⟨h.1, h.2.trans (by nlinarith [B.one_le_radius])⟩) fun _ _ => id) ?_
  exact (dist_triangle4_right ..).trans (add_le_add_left (le_mul_of_one_le_left (by positivity) one_le_two) _)

theorem norm_reading_sq_le (h : Fills t ξ) : ‖P.reading t ξ‖ ^ 2 ≤ t * B.unit := (le_sqrt (EuclideanCone.norm_nonneg _) (by positivity [B.unit_pos])).1 (P.norm_reading_le h)

theorem le_norm_reading_sq (h : Fills t ξ) : t * B.unit - B.carry ≤ ‖P.reading t ξ‖ ^ 2 := by
  have := sq_nonneg (dist (P.info fun x => B.round t (ξ x)) (P.reading t ξ))
  rw [dist_sq_eq, P.norm_info_sq h.isUniform_round, h.logRange_round] at this
  nlinarith [P.le_inner_info_round_reading h, B.one_le_carry, log_le_self zero_le_two]

theorem mass_reading_le (h : Fills t ξ) : P.mass (P.reading t ξ) ≤ t * B.unit := by
  rw [← neg_le_neg_iff, ← neg_inner]
  refine P.le_inner_reading_of_forall_le h fun n => ?_
  have uniform := (h.isIndependent_shift (B.read n (.id : B.Adic →ₗ[B.Adic] B.Adic))).pair
  rw [← noise_infoSubWhole_snd, noise_inner_infoSubWhole_left, P.inner_info_of_factorsThrough isUniform_snd uniform fun _ _ h => (Prod.mk.inj h).2,
    P.mass_info uniform, h.logRange_shift, logRange_of_surjective Prod.snd_surjective]
  linarith


theorem inner_info_reading_nonneg (h : Fills t ξ) (Z : Ω → α) : 0 ≤ ⟪P.info Z, P.reading t ξ⟫ := P.le_inner_reading_of_forall_le h fun _ => by rw [← info_comp_fst]; exact P.inner_info_nonneg ..

theorem inner_info_reading_le_mass (h : Fills t ξ) (Z : Ω → α) :
    ⟪P.info Z, P.reading t ξ⟫ ≤ P.mass (P.reading t ξ) := by
  by_cases hZ : IsUniform Z
  · obtain ⟨W, frame⟩ := hZ.exists_isFrame
    have := inner_add_inner_le (P.reading t ξ) (P.info Z) (P.info W)
    simp only [P.info_coneAdd_info_of_isFrame frame, EuclideanCone.inner_comm (P.reading t ξ), whole_inner] at this
    linarith [P.inner_info_reading_nonneg h W]
  · simpa [P.info_of_not_isUniform hZ] using P.inner_info_reading_nonneg h fun x => x

theorem le_mass_reading (h : Fills t ξ) : t * B.unit - B.carry ≤ P.mass (P.reading t ξ) :=
  le_trans (by nlinarith [B.one_le_carry, log_le_self zero_le_two])
    ((P.le_inner_info_round_reading h).trans (P.inner_info_reading_le_mass h _))

theorem inner_info_add_inner_noise_reading (h : Fills t ξ) (indep : IsIndependent W Z) :
    ⟪P.info Z, P.reading t ξ⟫ + ⟪P.noise W, P.reading t ξ⟫ ≤ 0 := by
  have := inner_add_inner_le (P.reading t ξ) (P.info W) (P.info Z)
  simp only [← P.info_pair indep, EuclideanCone.inner_comm (P.reading t ξ)] at this
  rw [noise_inner_infoSubWhole_left]
  linarith [P.inner_info_reading_le_mass h fun x => (W x, Z x)]

theorem inner_noise_reading (h : Fills t ξ) (hW : IsUniform W) (le : ξ.FactorsThrough W) :
    ⟪P.noise W, P.reading t ξ⟫ = 0 := by
  refine le_antisymm (by simpa [noise_inner_infoSubWhole_left] using P.inner_info_reading_le_mass h W)
    (P.le_inner_reading_of_forall_le h fun n => ?_)
  rw [← P.noise_infoSubWhole_of_injective (Z := fun d : B.Digits n => d) injective_id, ← P.noise_infoSubWhole_prodMap hW isUniform_id,
    EuclideanCone.inner_comm, P.noise_inner_info_infoSubWhole_of_factorsThrough (hW.prodMap isUniform_id)]
  exact fun x y eq => by simp only [le (Prod.mk.inj eq).1, (Prod.mk.inj eq).2]

theorem inner_info_reading (h : Fills t ξ) (indep : IsIndependent W Z) (le : ξ.FactorsThrough W) :
    ⟪P.info Z, P.reading t ξ⟫ = 0 := by
  linarith [P.inner_info_add_inner_noise_reading h indep, P.inner_noise_reading h indep.left le,
    P.inner_info_reading_nonneg h Z]

theorem le_inner_noise_reading (h : Fills t ξ) (h' : Fills t ξ') (hW : IsUniform W) (le : ξ'.FactorsThrough W)
    (near : ∀ x, B.len t (ξ x - ξ' x) ≤ ε) : -(B.modulus ε ^ 2 / 2) ≤ ⟪P.noise W, P.reading t ξ⟫ := by
  refine le_of_tendsto_of_tendsto (((B.tendsto_modulus t ε).pow 2).div_const 2).neg
    (tendsto_const_nhds.coneInner (P.tendsto_shiftedReading h)) ((eventually_ge_atTop t).mono fun n hn =>
      le_trans ?_ (P.inner_le_inner_proj ..))
  rw [← P.noise_infoSubWhole_of_injective (Z := fun d : B.Digits n => d) injective_id, ← P.noise_infoSubWhole_prodMap hW isUniform_id,
    EuclideanCone.inner_comm]
  refine le_trans ?_ (P.noise_neg_dist_sq_le_inner_infoSubWhole (h.isIndependent_shift _).pair
    (h'.isIndependent_shift (B.read n .id)).pair (hW.prodMap isUniform_id)
    (fun x y eq => by simp only [le (Prod.mk.inj eq).1, (Prod.mk.inj eq).2])
    (by rw [h.logRange_shift, h'.logRange_shift]))
  linarith [pow_le_pow_left₀ dist_nonneg (P.dist_info_shift_le h h' near hn) 2]

theorem inner_info_reading_le (h : FillsGiven n ξ Z) (le : t ≤ n) :
    ⟪P.info Z, P.reading t ξ⟫ ≤ B.error (n - t) ^ 2 / 2 := by
  by_cases hZ : IsUniform Z
  · have fills := h.fills.mono le
    rw [Base.error]
    linarith [P.inner_info_add_inner_noise_reading fills (h.isIndependent hZ),
      P.le_inner_noise_reading fills (fills.round le) h.fills.isUniform_round .rfl
        fun _ => B.len_sub_round_le_div le _]
  · rw [P.info_of_not_isUniform hZ, EuclideanCone.inner_zero_left]; positivity

theorem relabel_sum_reading_whole (h : Fills t ξ) (e : Equiv.Perm (Ω × Ω')) (k : Ω' → B.Torus)
    (fst : ∀ x, ξ (e x).1 = ξ x.1 + k x.2) (snd : ∀ x, (e x).2 = x.2) :
    P.relabel e (P.sum (P.reading t ξ) (P.whole Ω')) = P.sum (P.reading t ξ) (P.whole Ω') := by
  simpa [info_fst] using
    P.dist_relabel_sum_proj_le (ε := 0) h (isUniform_fst (B := Unit)) e k (by simp [fst]) snd

omit [P.Descends] in
theorem _root_.FontaineMazurTheory.Boxes.Fills.exists_shear (h : Fills n ξ) {k : Ω' → B.Torus} (digits : ∀ z, B.ϖ ^ n • k z = 0) :
    ∃ e : Equiv.Perm (Ω × Ω'), (∀ x, ξ (e x).1 = ξ x.1 + k x.2) ∧ ∀ x, (e x).2 = x.2 := by
  choose σ hσ using fun z => h _ (digits z)
  exact ⟨.prodCongrLeft σ, fun x => hσ x.2 x.1, fun _ => rfl⟩

theorem reading_add_coneAdd (h : Fills n ξ) (le : t ≤ n) {k : Ω' → B.Torus} (digits : ∀ z, B.ϖ ^ n • k z = 0) :
    (P.reading t fun x : Ω × Ω' => ξ x.1 + k x.2) ∔ P.sum 0 (P.whole Ω') =
      P.sum (P.reading t ξ) (P.whole Ω') := by
  obtain ⟨e, fst, snd⟩ := h.exists_shear digits
  replace h := h.mono le
  apply P.relabel_injective e
  rw [P.relabel_sum_reading_whole h e k fst snd, relabel_coneAdd,
    P.relabel_reading_eq (ζ := fun x => ξ x.1) (h.add_snd k) e fst, P.reading_comp_fst h, ← info_snd,
    P.relabel_info_eq e (W := Prod.snd) (by simp only [snd, implies_true]), info_snd, sum_coneAdd_sum]
  simp

theorem dist_reading_add_coneAdd_le (h : Fills n ξ) (le : t ≤ n) (k : Ω' → B.Torus) :
    dist ((P.reading t fun x : Ω × Ω' => ξ x.1 + k x.2) ∔ P.sum 0 (P.whole Ω'))
      (P.sum (P.reading t ξ) (P.whole Ω')) ≤ B.error (n - t) := by
  rw [← P.reading_add_coneAdd h le fun z => B.smul_round n (k z)]
  exact (dist_coneAdd_right_le ..).trans (P.dist_reading_le ((h.mono le).add_snd k)
    ((h.mono le).add_snd fun z => B.round n (k z)) fun x => by simpa using B.len_sub_round_le_div le _)

theorem dist_reading_add_coneAdd_info_le (h : FillsGiven n ξ Z) (hZ : IsUniform Z) (le : t ≤ n)
    (k : α → B.Torus) : dist ((P.reading t fun x => ξ x + k (Z x)) ∔ P.info Z) (P.reading t ξ ∔ P.info Z) ≤
      2 * B.error (n - t) := by
  refine (P.dist_reading_add_coneAdd_le_sqrt (h.mono le) hZ k).trans ?_
  rw [two_mul (B.error _)]
  refine add_le_add ?_ ?_ <;> rw [sqrt_le_left (B.error_nonneg _)]
  · linarith [P.inner_info_reading_le (h.add k) le]
  · linarith [P.inner_info_reading_le h le]

theorem dist_relabel_sum_reading_le (h : Fills t ξ) (h' : Fills T ζ) (e : Equiv.Perm (Ω × Ω')) (a : 𝓞 B.E)
    (fst : ∀ x, ξ (e x).1 = ξ x.1 + a • ζ x.2) (snd : ∀ x, (e x).2 = x.2) :
    dist (P.relabel e (P.sum (P.reading t ξ) (P.reading T ζ))) (P.sum (P.reading t ξ) (P.reading T ζ)) ≤
      B.modulus (‖B.emb a * B.radix ^ t / B.radix ^ T‖ * B.radius) := by
  have lim := ((Isometry.of_dist_eq fun x y : P.Point Ω' =>
    P.dist_sum_right (P.reading t ξ) x y).continuous.tendsto _).comp (P.tendsto_shiftedReading h')
  refine le_of_tendsto' ((((P.isConeEmbedding_relabel e).isometry.continuous.tendsto _).comp lim).dist lim)
    fun n => P.dist_relabel_sum_proj_le h (h'.isIndependent_shift _).pair e
      (fun y => a • (y.1 - B.read n .id y.2)) (fun x d => ?_) snd
  grw [fst, add_sub_cancel_left, ← smul_sub, B.len_smul_le' t T, sub_sub_eq_add_sub, B.len_sub_round_le]

theorem dist_reading_add_coneAdd_reading_le (h : Fills n ξ) (h' : Fills T ζ) {k : ℕ} (le : t + k ≤ T)
    (le' : t ≤ n) {a : 𝓞 B.E} (ha : a = B.ϖ ^ k ∨ a = -B.ϖ ^ k) (digits : ∀ z, B.ϖ ^ n • ζ z = 0) :
    dist ((P.reading t fun x : Ω × Ω' => ξ x.1 + a • ζ x.2) ∔ P.sum 0 (P.reading T ζ))
      (P.sum (P.reading t ξ) (P.reading T ζ)) ≤ B.error (T - (t + k)) := by
  obtain ⟨e, fst, snd⟩ := h.exists_shear (k := fun z => a • ζ z) fun z => by rw [smul_comm, digits, _root_.smul_zero]
  replace h := h.mono le'
  rw [← P.dist_relabel e, relabel_coneAdd, P.relabel_reading_eq (ζ := fun x => ξ x.1) (h.add_snd fun z => a • ζ z) e fst,
    P.reading_comp_fst h, ← P.reading_comp_snd h',
    P.relabel_reading_eq (ζ := fun x => ζ x.2) h'.comp_snd e fun x => congrArg ζ (snd x), P.reading_comp_snd h',
    sum_coneAdd_sum, coneAdd_zero, zero_coneAdd, dist_comm]
  refine (P.dist_relabel_sum_reading_le h h' e a fst snd).trans (B.modulus_mono ?_)
  rw [div_eq_inv_mul B.radius]
  refine mul_le_mul_of_nonneg_right ?_ B.radius_pos.le
  have := B.norm_mul_div_le 1 le
  rcases ha with rfl | rfl <;> simpa [pow_add, mul_comm, div_eq_mul_inv] using this

theorem dist_relabel_sum_reading_sq_le (h : Fills t ξ) (h' : Fills T ζ) (e : Equiv.Perm (Ω × Ω'))
    {a : 𝓞 B.E} (ha : ‖B.emb a * B.radix ^ t / B.radix ^ T‖ ≤ r)
    (few : ∀ x, ∃ y ∈ F, B.len t (ξ (e x).1 - ξ x.1 - a • ζ x.2 - y) ≤ r) (snd : ∀ x, (e x).2 = x.2) :
    dist (P.relabel e (P.sum (P.reading t ξ) (P.reading T ζ))) (P.sum (P.reading t ξ) (P.reading T ζ)) ^ 2 ≤
      B.carry * (log (2 + r) + log F.card) := by
  have hr : 0 ≤ r := (_root_.norm_nonneg _).trans ha
  have uniform := h.isUniform_round.prodMap h'.isUniform_round
  refine sq_le_of_le_five dist_nonneg (P.dist_reading_info_sq_le_log h hr _) (P.dist_reading_info_sq_le_log h' hr _)
    (P.dist_info_sq_le_carry (t := t) (uniform.comp_equiv e) uniform (fun x => ξ (e x).1)
      (fun x => ξ x.1 + B.round t (a • B.round T (ζ x.2))) hr
      (fun x => (few x).imp fun y hy => ⟨hy.1, ?_⟩) fun x y same => ?_) ?_
  · rw [show ξ (e x).1 - (ξ x.1 + B.round t (a • B.round T (ζ x.2))) - y = ξ (e x).1 - ξ x.1 - a • ζ x.2 - y +
      a • (ζ x.2 - B.round T (ζ x.2)) + (a • B.round T (ζ x.2) - B.round t (a • B.round T (ζ x.2))) by module]
    grw [B.len_add_le, B.len_add_le, hy.2, B.len_smul_le' t T, B.len_sub_round_le T, B.len_sub_round_le t]
    nlinarith [B.one_le_radius]
  · simp only [Prod.mk.injEq, snd, same, B.round_add _ (B.smul_round ..)]
    exact and_congr_left fun eq => by rw [eq, add_left_inj]
  · have near := P.dist_sum_le (P.reading t ξ) (P.info fun x => B.round t (ξ x)) (P.reading T ζ)
      (P.info fun x => B.round T (ζ x))
    rw [← P.info_prodMap h.isUniform_round h'.isUniform_round] at near
    set y := P.info fun x : Ω × Ω' => (B.round t (ξ x.1), B.round T (ζ x.2))
    rw [← P.dist_relabel e _ y, show P.relabel e (P.info _) = y from P.relabel_info_eq e fun _ _ => Iff.rfl, dist_comm y]
    refine (dist_triangle4_right _ _ (P.relabel e y) y).trans ?_
    rw [dist_relabel]
    linarith

end Points

theorem Model.heightLE_reading_zero (M : Model) [M.HasReadings] (h : Fills t ξ) : M.HeightLE (M.reading t ξ) 0 := (HasReadings.isClosed_constants Ω).mem_of_tendsto (M.tendsto_shiftedReading h)
    (.of_forall fun _ => HasReadings.height_proj (M.height_info _))

theorem Model.height_of_isTame (M : Model) [M.HasReadings] {x : M.Point Ω} (h : M.IsTame Λ x) :
    M.HeightLE x 0 := by
  refine (HasReadings.isClosed_constants (M := M) Ω).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨D, _, _, y, a, mark, -, near⟩ := h (min (ε / 2) 1) (by positivity) (min_le_right ..)
  exact ⟨a • M.proj y, by simpa using M.height_smul (HasReadings.height_proj (M.height_of_isMark mark)) a,
    (near.trans (min_le_left ..)).trans_lt (half_lt_self pos)⟩

theorem _root_.FontaineMazurTheory.Boxes.Base.exists_isTame_reading (B : Boxes.Base) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Points) [P.Descends]
    {Ω : Type} [Finite Ω] [Nonempty Ω] {t : ℕ} {ξ : Ω → B.Torus}, Fills t ξ →
    P.IsTame (C * (t + 1)) (P.reading t ξ) := by
  obtain ⟨C, hC, small⟩ := B.exists_error_le
  have := B.unit_pos
  refine ⟨1 + (2 + 2 * C) * B.unit, le_add_of_nonneg_right (by positivity), fun P _ Ω _ _ t ξ h ε pos one => ?_⟩
  have inv : 1 ≤ ε⁻¹ := (one_le_inv₀ pos).2 one
  obtain ⟨k, le, le'⟩ : ∃ k : ℕ, C * (2 * ε⁻¹) ≤ k ∧ k ≤ C * (2 * ε⁻¹) + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have uniform := (h.isIndependent_shift (B.read (t + k) (.id : B.Adic →ₗ[B.Adic] B.Adic))).pair
  refine ⟨B.Digits (t + k), inferInstance, inferInstance, _, 1, P.isMark_info uniform, ?_, ?_⟩
  · rw [NNReal.coe_one, one_mul]
    refine ((fun x : ℝ => (by nlinarith [sq_nonneg (x - 1)] : x ≤ 1 + x ^ 2)) _).trans ?_
    rw [P.norm_info_sq uniform, h.logRange_shift, B.log_card_digits, Nat.cast_add]
    have ht := t.cast_nonneg (α := ℝ)
    calc _ = 1 + (2 * t + k) * B.unit := by ring
      _ ≤ (t + 1) * ε⁻¹ + (2 + 2 * C) * ((t + 1) * ε⁻¹) * B.unit := by
        gcongr ?_ + ?_ * _ <;> nlinarith [show 0 ≤ C * t * ε⁻¹ by positivity]
      _ = _ := by ring
  · rw [one_smul]
    refine (P.dist_reading_shiftedReading_le h (Nat.le_add_right t k)).trans ?_
    rw [Nat.add_sub_cancel_left]
    refine (small (Λ := 2 * ε⁻¹) (by linarith) (le_trans ?_ le)).trans (by rw [mul_inv, inv_inv]; linarith)
    gcongr _ * ?_
    exact log_le_self (by positivity)

end FontaineMazurTheory.Traces
