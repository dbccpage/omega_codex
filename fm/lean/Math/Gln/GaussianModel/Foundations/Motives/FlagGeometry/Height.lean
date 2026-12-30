import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Completeness

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem measurableSet_step (y : Flag α) {U : Set α} (h : IsOpen U) : MeasurableSet {t | y t ∈ U} :=
  MeasurableSet.of_mem_nhdsGT (α := ℝᵒᵈ) fun t m => y.tendsto_lt t (h.mem_nhds m)

variable [CompleteSpace α]

theorem inf_add_sup (y z : Flag α) : y ⊓ z + y ⊔ z = y + z := by
  refine (add_eq (fun a b => ?_) ?_).symm
  · obtain l | l := le_total a b
    · exact le_trans (by have := z.step_le l; simp only [Flag.inf_apply, Flag.sup_apply]; order) (inf_le_add _ _ le_rfl)
    · exact le_trans (by have := y.step_le l; simp only [Flag.inf_apply, Flag.sup_apply]; order) (inf_le_add _ _ (add_comm a b).le)
  have := (integrates_rk_sub (y ⊔ z) z).unique (integrates_rk_sub y (y ⊓ z)) fun t => excess_eq_rank_sub_rank_inf₂ (y t) (z t)
  rw [mean_add]; linarith

theorem exists_fold {p : Flag α → Flag α → Prop} (fold : ∀ y z c, p y z → p ((y ⊓ z).shift c) ((y ⊔ z).shift (-c))) {y z : Flag α} (h : p y z)
    {ε : ℝ} (pos : 0 < ε) : ∃ y z, p y z ∧ dist y z < ε := by
  by_contra! far
  have r : 0 < rk (⊤ : α) := (rk_nonneg _).lt_of_ne fun e => by have := dist_sq_le y z; rw [← e] at this; nlinarith [far y z h]
  have step y z (h : p y z) : ∃ y' z', p y' z' ∧ d2 y' z' ^ 2 + ε ^ 2 / rk (⊤ : α) ≤ d2 y z ^ 2 := by
    refine ⟨_, _, fold y z (ε / rk (⊤ : α) / 2) h, ?_⟩
    have a := congrArg (‖·‖ ^ 2) (inf_add_sup y z)
    have b : ‖y ⊓ z‖ ^ 2 + ‖y ⊔ z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_sq, norm_sq, law_inf, law_sup, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
        ← integral_add (by exact ((memLp_fst y z).inf (memLp_snd y z)).integrable_sq) (by exact ((memLp_fst y z).sup (memLp_snd y z)).integrable_sq),
        integral_quad y z 1 0 1 0 0 0 (by grind)]; ring
    have c := (integrates_dist y z).unique (integrates_rk_sub (y ⊔ z) (y ⊓ z)) fun t => dist_eq_rk ..
    obtain ⟨δ, p, rfl⟩ : ∃ δ > 0, ε = δ * rk (⊤ : α) := ⟨ε / rk (⊤ : α), by positivity, by field_simp⟩
    rw [pow_two (δ * _), mul_div_assoc (δ * _), mul_div_cancel_right₀ _ r.ne']
    simp only [Flag.norm_add_sq, d2_sq, norm_shift_sq, pair_shift_left, pair_shift_right, mean_shift] at a ⊢
    linarith [mul_le_mul_of_nonneg_left (c ▸ far y z h) p.le]
  have all (n : ℕ) : ∃ y' z', p y' z' ∧ d2 y' z' ^ 2 + n * (ε ^ 2 / rk (⊤ : α)) ≤ d2 y z ^ 2 := by
    induction n with
    | zero => exact ⟨y, z, h, by simp⟩
    | succ n ih => obtain ⟨y, z, h, l⟩ := ih; obtain ⟨y, z, h, k⟩ := step y z h; exact ⟨y, z, h, by push_cast; linarith⟩
  obtain ⟨n, l⟩ := exists_lt_nsmul (by positivity : 0 < ε ^ 2 / rk (⊤ : α)) (d2 y z ^ 2)
  obtain ⟨y', z', -, k⟩ := all n
  rw [nsmul_eq_mul] at l; linarith [sq_nonneg (d2 y' z')]

end

section
variable {L L' : Lin} [Ranked L] [Degrees L] [Ranked L'] [Degrees L'] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {c : ℝ}

theorem eht_eq_ofReal_of_finiteHeight (h : Bdl X) : extendedHeight X = .ofReal (ht X) := by simp [extendedHeight, h]
theorem eheight_ne_top : extendedHeight X ≠ ∞ ↔ Bdl X := by simp [extendedHeight]
theorem eheight_le_iff (h : 0 ≤ c) : extendedHeight X ≤ .ofReal c ↔ Bdl X ∧ ht X ≤ c := by by_cases b : Bdl X <;> simp [extendedHeight, b, h]
theorem eheight_eq_zero : extendedHeight X = 0 ↔ Neutral X := by simpa [neutral_iff_le] using eheight_le_iff (X := X) le_rfl
@[simp] theorem eheight_top : extendedHeight (⊤ : L.Sub ι) = 0 := eheight_eq_zero.2 Neutral.top
@[simp] theorem eheight_bot : extendedHeight (⊥ : L.Sub ι) = 0 := eheight_eq_zero.2 Neutral.bot

theorem le_eheight {Y : L'.Sub κ} (h : Bdl Y → Bdl X ∧ ht X ≤ ht Y) : extendedHeight X ≤ extendedHeight Y := by
  by_cases b : Bdl Y
  · rw [eht_eq_ofReal_of_finiteHeight b, eheight_le_iff (ht_nonneg b)]; exact h b
  · simp [extendedHeight, b]

theorem lowerSemicontinuous_eheight : LowerSemicontinuous (extendedHeight : L.Sub ι → _) := lowerSemicontinuous_iff_isClosed_preimage.2 fun c => by
  cases c with
  | top => simp
  | coe c => convert Degrees.closed (L := L) (ι := ι) c; ext X; simpa using eheight_le_iff (X := X) c.coe_nonneg

theorem eheight_inf_add_sup (X Y : L.Sub ι) : extendedHeight (X ⊓ Y) + extendedHeight (X ⊔ Y) ≤ extendedHeight X + extendedHeight Y := by
  by_cases a : Bdl X; by_cases b : Bdl Y
  · simp only [eht_eq_ofReal_of_finiteHeight, a, b, Bdl.inf a b, Bdl.sup a b, ← ofReal_add, ht_nonneg]; exact ofReal_le_ofReal (by linarith [ht_sup_add_inf a b])
  all_goals simp [extendedHeight, *]

theorem eheight_inf_le (X Y : L.Sub ι) : extendedHeight (X ⊓ Y) ≤ extendedHeight X + extendedHeight Y := le_self_add.trans (eheight_inf_add_sup X Y)
theorem eheight_sup_le (X Y : L.Sub ι) : extendedHeight (X ⊔ Y) ≤ extendedHeight X + extendedHeight Y := le_add_self.trans (eheight_inf_add_sup X Y)

variable (y z : Flag (L.Sub ι))

@[fun_prop] theorem measurable_extendedHeight : Measurable fun t => extendedHeight (y t) :=
  measurable_of_Ioi fun c => y.measurableSet_step (lowerSemicontinuous_eheight.isOpen_preimage c)

variable {y} in
theorem height_eq_zero : y.height = 0 ↔ y.In fun X => Neutral X := by
  rw [height, lintegral_eq_zero_iff y.measurable_extendedHeight]
  exact ⟨fun h => y.in_of_ae (closed_neutral ι) (h.mono fun _ => eheight_eq_zero.1), fun h => .of_forall fun t => eheight_eq_zero.2 (h t)⟩

variable {y} in
theorem ae_finiteHeight (h : y.height ≠ ∞) : ∀ᵐ t, Bdl (y t) := (ae_lt_top y.measurable_extendedHeight h).mono fun _ l => eheight_ne_top.1 l.ne

variable {y} in
theorem integrates_ht (h : y.height ≠ ∞) : Integrates (fun t => ht (y t)) y.height.toReal := by
  have e : ∀ᵐ t, (extendedHeight (y t)).toReal = ht (y t) := (ae_finiteHeight h).mono fun t b => by simp [extendedHeight, b, ht_nonneg]
  have m := y.measurable_extendedHeight
  exact ⟨(integrable_toReal_of_lintegral_ne_top m.aemeasurable h).congr e, (integral_congr_ae e).symm.trans (integral_toReal m.aemeasurable (ae_lt_top m h))⟩

@[simp] theorem height_const (c) : (const c : Flag (L.Sub ι)).height = 0 := height_eq_zero.2 ((isLat_class _).const c)
@[simp] theorem height_zero : (0 : Flag (L.Sub ι)).height = 0 := height_const 0
@[simp] theorem height_shift (c) : (y.shift c).height = y.height := by simpa [height] using lintegral_sub_right_eq_self (fun t => extendedHeight (y t)) c

@[simp] theorem height_smul (c : ℝ) : (c • y).height = .ofReal c * y.height := by
  obtain l | l := le_or_gt c 0
  · rw [← smul_max]; simp [l, ofReal_of_nonpos]
  simp only [height, y.smul_apply l, div_eq_inv_mul]
  rw [← lintegral_map y.measurable_extendedHeight (by fun_prop), Real.map_volume_mul_left (by positivity)]; simp [abs_of_pos l]

@[simp] theorem height_ind (X : L.Sub ι) : (ind X).height = extendedHeight X := by
  have e t : extendedHeight (ind X t) = (Ioc (0 : ℝ) 1).indicator (fun _ => extendedHeight X) t := by
    rw [ind_apply, indicator_apply]; split_ifs <;> first | (exfalso; grind) | simp
  simp [height, e]

theorem height_inf_add_sup : (y ⊓ z).height + (y ⊔ z).height ≤ y.height + z.height := by
  simp only [height, ← lintegral_add_left (measurable_extendedHeight _)]; exact lintegral_mono fun _ => eheight_inf_add_sup ..

theorem height_inf_le : (y ⊓ z).height ≤ y.height + z.height := le_self_add.trans (height_inf_add_sup y z)
theorem height_sup_le : (y ⊔ z).height ≤ y.height + z.height := le_add_self.trans (height_inf_add_sup y z)

theorem height_min_le (c) : (y.comp _ (.min c)).height ≤ y.height := lintegral_mono fun t => by
  obtain l | l := le_or_gt t c
  · rw [y.comp_apply (a := t) _ (by grind)]
  · rw [y.comp_apply_bot _ (by grind)]; simp

theorem height_max_le (c) : (y.comp _ (.max c)).height ≤ y.height := lintegral_mono fun t => by
  obtain l | l := le_or_gt t c
  · rw [y.comp_apply_top _ (by grind)]; simp
  · rw [y.comp_apply (a := t) _ (by grind)]

theorem height_map_le {f : Map (L.Sub ι) (L'.Sub κ)} (h : ∀ X, Bdl X → Bdl (f X) ∧ ht (f X) ≤ ht X) : (y.map f).height ≤ y.height :=
  lintegral_mono fun _ => le_eheight (h _)

theorem lowerSemicontinuous_height : LowerSemicontinuous (height : Flag (L.Sub ι) → _) :=
  lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun z h => by
    obtain ⟨y, m, t⟩ := exists_ae_tendsto h
    exact (lintegral_mono_ae (t.mono fun t l => (lowerSemicontinuous_eheight.le_liminf _).trans (liminf_le_liminf_of_le l))).trans <|
      (lintegral_liminf_le (u := atTop) fun n => (y n).measurable_extendedHeight).trans (liminf_le_of_frequently_le' (.of_forall m))

theorem height_le_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {y : I → Flag (L.Sub ι)} {z C} (t : Tendsto y l (𝓝 z))
    (h : ∀ᶠ i in l, (y i).height ≤ C) : z.height ≤ C := (lowerSemicontinuous_height.isClosed_preimage C).mem_of_tendsto t h

variable [Complete L]

theorem height_add_le : (y + z).height ≤ y.height + z.height := by
  refine (lowerSemicontinuous_height.isClosed_preimage _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨a, b, ⟨e, h⟩, d⟩ := exists_fold (p := fun a b => a + b = y + z ∧ a.height + b.height ≤ y.height + z.height)
    (fun a b c h => ⟨by simp [shift_add, add_shift, inf_add_sup, h.1], by simpa using (height_inf_add_sup a b).trans h.2⟩) ⟨rfl, le_rfl⟩ p
  wlog l : a.height ≤ b.height generalizing a b
  · exact this b a (by rwa [dist_comm]) (by rwa [add_comm]) (by rwa [add_comm]) (le_of_not_ge l)
  refine ⟨a + a, le_trans ?_ h, by rw [← e, add_comm a]; exact (dist_add_le ..).trans_lt (by rwa [dist_comm])⟩
  rw [add_self, height_smul, ofReal_ofNat, two_mul]; gcongr

theorem height_mid_le : 2 * (mid y z).height ≤ y.height + z.height := by simpa [← two_smul_mid] using height_add_le y z

end

variable {L : Lin} [World L] {ι : Type} [Finite ι]

@[simp] theorem eheight_perm (g) (X : L.Sub ι) : extendedHeight (perm g X) = extendedHeight X := by by_cases b : Bdl X <;> simp [extendedHeight, b, ht_perm]
@[simp] theorem height_perm (g) (y : Flag (L.Sub ι)) : (y.map (.ofEmb (perm g))).height = y.height := by simp [height]

end GaussianFoundations.Flag
