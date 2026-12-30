import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LeadingTerms

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory
open Set (Iic Iio Ioi Ioc Icc Ico univ)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {M N P : K.Mod ι} {s t u : ℝ}

def leadFunction (M N : K.Mod ι) : StieltjesFunction ℝ :=
  ⟨(rkLead M · N), monotone_rkLead M N, fun s => continuousWithinAt_Ioi_iff_Ici.1 (tendsto_rkLead M N s)⟩

def relLaw (M N : K.Mod ι) : Measure ℝ := (leadFunction M N).measure

instance : IsFiniteMeasure (relLaw M N) := (leadFunction M N).isFiniteMeasure (tendsto_rkLead_atBot M N) (tendsto_rkLead_atTop M N)

theorem relLaw_Ioc (M N : K.Mod ι) (s t) : relLaw M N (Ioc s t) = .ofReal (rkLead M t N - rkLead M s N) := (leadFunction M N).measure_Ioc s t

theorem tendsto_rkLead_zero (c : core N ≤ core M) : Tendsto (rkLead M · N) atBot (𝓝 0) := by
  simpa only [excess_eq_zero₂.2 (inf_le_left.trans c)] using tendsto_rkLead_atBot M N

theorem relLaw_Iic (M N : K.Mod ι) (t) (w : N ≲ M := by within) : relLaw M N (Iic t) = .ofReal (rkLead M t N) :=
  ((leadFunction M N).measure_Iic (tendsto_rkLead_zero w.core_le) t).trans (by rw [sub_zero]; rfl)

theorem real_relLaw_Iic (M N : K.Mod ι) (t) (w : N ≲ M := by within) : (relLaw M N).real (Iic t) = rkLead M t N := by
  simp [Measure.real, relLaw_Iic M N t w]

theorem relLaw_univ (M N : K.Mod ι) (w : M ≋ N := by within) : relLaw M N univ = .ofReal (freeRk M) :=
  ((leadFunction M N).measure_univ (tendsto_rkLead_zero w.2.core_le) (tendsto_rkLead_atTop M N)).trans (by simp [← w.span_eq, excess_of_ge₂, freeRk])

theorem real_relLaw_univ (M N : K.Mod ι) (w : M ≋ N := by within) : (relLaw M N).real univ = freeRk M := by simp [Measure.real, relLaw_univ M N w]

theorem ae_relLaw_ge (l : N ≤ twist s M) : ∀ᵐ e ∂relLaw M N, s ≤ e := by
  have h (q : ℚ) : ∀ᵐ e : ℝ ∂relLaw M N, q < s → q < e := eventually_imp_distrib_left.2 fun h => by
    simpa [ae_iff, rkLead_eq_zero l h, Iic] using relLaw_Iic M N q
  exact (ae_all_iff.2 h).mono fun e h => le_of_forall_rat_lt_imp_le fun q l => (h q l).le

theorem relLaw_swap (M N : K.Mod ι) : relLaw N M = (relLaw M N).map Neg.neg := Measure.ext_of_Ico _ _ fun a b _ => by
  have h s : Function.leftLim (leadFunction N M) s = _ := leftLim_eq_of_tendsto (tendsto_rkLead_left N M s)
  rw [Measure.map_apply measurable_neg measurableSet_Ico, Set.neg_preimage, Set.neg_Ico, relLaw_Ioc, relLaw, StieltjesFunction.measure_Ico, h, h,
    sub_sub_sub_cancel_left]

theorem integral_relLaw_swap (M N : K.Mod ι) (f : ℝ → ℝ) : ∫ e, f e ∂relLaw N M = ∫ e, f (-e) ∂relLaw M N := by
  rw [relLaw_swap, measurableEmbedding_neg.integral_map]

theorem ae_relLaw_le (l : twist t M ≤ N) : ∀ᵐ e ∂relLaw M N, e ≤ t := by
  have h := ae_relLaw_ge (twist_le_iff.1 l)
  rw [relLaw_swap] at h; simpa using ae_of_ae_map measurable_neg.aemeasurable h

theorem exists_ae_relLaw (M N : K.Mod ι) (w : M ≋ N := by within) : ∃ t, ∀ᵐ e ∂relLaw M N, e ∈ Icc (-t) t :=
  w.exists_pos.imp fun _ h => (ae_relLaw_ge (twist_le_iff.1 h.2.2)).and (ae_relLaw_le h.2.1)

theorem integrable_relLaw {f : ℝ → ℝ} (c : Continuous f) (w : M ≋ N := by within) : Integrable f (relLaw M N) := by
  obtain ⟨t, h⟩ := exists_ae_relLaw M N
  rw [← Measure.restrict_eq_self_of_ae_mem h]; exact c.integrableOn_Icc

@[simp] theorem relLaw_move (g) (M N : K.Mod ι) : relLaw (move g M) (move g N) = relLaw M N := by simp [relLaw, leadFunction]

theorem relLaw_twist_right (t) (M N : K.Mod ι) : relLaw M (twist t N) = (relLaw M N).map (· + t) := Measure.ext_of_Ioc _ _ fun a b _ => by
  simp [Measure.map_apply (measurable_add_const t), relLaw_Ioc]

theorem relLaw_twist_left (t) (M N : K.Mod ι) : relLaw (twist t M) N = (relLaw M N).map (· - t) := Measure.ext_of_Ioc _ _ fun a b _ => by
  simp [Measure.map_apply (measurable_sub_const t), relLaw_Ioc]

@[simp] theorem relLaw_twist (t) (M N : K.Mod ι) : relLaw (twist t M) (twist t N) = relLaw M N := by simp [relLaw, leadFunction]

@[simp] theorem relLaw_self (M : K.Mod ι) : relLaw M M = ENNReal.ofReal (freeRk M) • .dirac 0 := Measure.ext_of_Iic _ _ fun t => by
  rw [relLaw_Iic M M t]
  obtain h | h := le_or_gt 0 t
  · simp [h, rkLead_eq_freeRk (twist_le M h)]
  · simp [h, rkLead_eq_zero (twist_zero M).ge h]

theorem relLaw_prod (M N : K.Mod ι) (P Q : K.Mod κ) : relLaw (M.prod P) (N.prod Q) = relLaw M N + relLaw P Q := Measure.ext_of_Ioc _ _ fun a b h => by
  simp only [Measure.add_apply, relLaw_Ioc, rkLead_prod, add_sub_add_comm]
  exact ENNReal.ofReal_add (sub_nonneg.2 (monotone_rkLead M N h.le)) (sub_nonneg.2 (monotone_rkLead P Q h.le))

@[simp] theorem Basis.relLaw_down {E : K.Sub κ} (b : Basis M E) (N : K.Mod ι) : relLaw (ball 0) (b.down N) = relLaw M N := by simp [relLaw, leadFunction]

theorem relLaw_inf_twist (t) (M N : K.Mod ι) (w : N ≲ M := by within) : relLaw M (N ⊓ twist t M) = (relLaw M N).map (max · t) := by
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [relLaw_Iic M _ s, Measure.map_apply (by fun_prop) measurableSet_Iic]
  obtain h | h := le_or_gt t s
  · simp [h, ← relLaw_Iic M N s w, Iic]
  · simp [h.not_ge, rkLead_eq_zero (M := M) (inf_le_right (a := N)) h, Iic]

theorem relLaw_sup_twist (t) (M N : K.Mod ι) (w : M ≋ N := by within) : relLaw M (N ⊔ twist t M) = (relLaw M N).map (min · t) := by
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [relLaw_Iic M _ s, Measure.map_apply (by fun_prop) measurableSet_Iic]
  obtain h | h := le_or_gt t s
  · simp [h, relLaw_univ M N w, rkLead_eq_freeRk (le_sup_of_le_right (antitone_twist M h)), Iic]
  · simp [h, h.not_ge, ← relLaw_Iic M N s w.2, Iic]

theorem len_twist_right_eq_law (t) (M N : K.Mod ι) (w : N ≲ M := by within) : len N (twist t M) = ∫ e, max (t - e) 0 ∂relLaw M N := by
  obtain ⟨c, p, l⟩ := (w.trans (within_twist t M)).exists_pos
  rw [twist_le_iff, twist_twist, neg_add_eq_sub] at l
  have b : ∀ᵐ e ∂relLaw M N, max (t - e) 0 ≤ c := (ae_relLaw_ge l).mono fun e h => max_le (by linarith) p.le
  have i : Integrable (fun e => max (t - e) 0) (relLaw M N) := .of_mem_Icc 0 c (by fun_prop) (b.mono fun _ h => ⟨le_max_right .., h⟩)
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := c) (rkLead M · N) t
  rw [sub_zero, intervalIntegral.integral_of_le p.le] at e
  rw [i.integral_eq_integral_Ioc_meas_le (.of_forall fun _ => le_max_right ..) b, len_twist_eq_integral l (by linarith), ← e]
  refine setIntegral_congr_fun measurableSet_Ioc fun u m => ?_
  rw [← real_relLaw_Iic M N _]; congr 1; grind

theorem len_twist_left_eq_law (t) (M N : K.Mod ι) (w : M ≲ N := by within) : len (twist t M) N = ∫ e, max (e - t) 0 ∂relLaw M N := by
  rw [len_twist_left t M N, len_twist_right_eq_law _ N M, integral_relLaw_swap]; simp only [neg_sub_neg]

theorem len_eq_law (M N : K.Mod ι) (w : M ≲ N := by within) : len M N = ∫ e, max e 0 ∂relLaw M N := by simpa using len_twist_left_eq_law 0 M N
theorem len_eq_law' (M N : K.Mod ι) (w : N ≲ M := by within) : len N M = ∫ e, max (-e) 0 ∂relLaw M N := by simpa using len_twist_right_eq_law 0 M N

theorem vol_eq_law (M N : K.Mod ι) (w : M ≋ N := by within) : vol M N = ∫ e, e ∂relLaw M N := by
  rw [vol, len_eq_law M N, len_eq_law' M N, ← integral_sub (integrable_relLaw (by fun_prop)) (integrable_relLaw (by fun_prop))]; simp

theorem len_add_len_eq_law (M N : K.Mod ι) (w : M ≋ N := by within) : len M N + len N M = ∫ e, |e| ∂relLaw M N := by
  rw [len_eq_law M N, len_eq_law' M N, ← integral_add (integrable_relLaw (by fun_prop)) (integrable_relLaw (by fun_prop))]; simp

def divisor (M N : K.Mod ι) (u : ℝ) : ℝ := sInf {t | u ≤ rkLead M t N}

theorem divisor_le_iff (h : u ∈ Ioc 0 (freeRk M)) (w : M ≋ N := by within) : divisor M N u ≤ t ↔ u ≤ rkLead M t N := by
  obtain ⟨c, -, a, b⟩ := w.exists_pos
  refine ⟨fun l => ge_of_tendsto (tendsto_rkLead M N t) (eventually_nhdsWithin_of_forall fun s k => ?_),
    fun l => csInf_le ⟨-c, fun s k => not_lt.1 fun l => (h.1.trans_le k).ne' (rkLead_eq_zero (twist_le_iff.1 b) l)⟩ l⟩
  obtain ⟨r, m, l⟩ := exists_lt_of_csInf_lt (s := {t | u ≤ rkLead M t N}) ⟨c, h.2.trans (rkLead_eq_freeRk a).ge⟩ (l.trans_lt k)
  exact le_trans m (monotone_rkLead M N l.le)

theorem monotoneOn_divisor (M N : K.Mod ι) (w : M ≋ N := by within) : MonotoneOn (divisor M N) (Ioc 0 (freeRk M)) :=
  fun _ a _ b l => (divisor_le_iff a w).2 (l.trans ((divisor_le_iff b w).1 le_rfl))

theorem aemeasurable_divisor (M N : K.Mod ι) (w : M ≋ N := by within) : AEMeasurable (divisor M N) (volume.restrict (Ioc 0 (freeRk M))) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (monotoneOn_divisor M N)

theorem map_divisor (M N : K.Mod ι) (w : M ≋ N := by within) : (volume.restrict (Ioc 0 (freeRk M))).map (divisor M N) = relLaw M N := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_divisor M N) measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioc, relLaw_Iic M N t,
    ← sub_zero (rkLead ..), ← Real.volume_Ioc]
  congr 1; ext u
  exact ⟨fun h => ⟨h.2.1, (divisor_le_iff h.2 w).1 h.1⟩, fun h => have m := Set.Ioc_subset_Ioc_right (rkLead_le_freeRk ..) h; ⟨(divisor_le_iff m w).2 h.2, m⟩⟩

theorem integral_relLaw {f : ℝ → ℝ} (c : Measurable f) (M N : K.Mod ι) (w : M ≋ N := by within) :
    ∫ e, f e ∂relLaw M N = ∫ u in Ioc 0 (freeRk M), f (divisor M N u) := by
  rw [← map_divisor M N, integral_map (aemeasurable_divisor M N) c.aestronglyMeasurable]

theorem integrableOn_divisor {f : ℝ → ℝ} (c : Continuous f) (M N : K.Mod ι) (w : M ≋ N := by within) :
    IntegrableOn (fun u => f (divisor M N u)) (Ioc 0 (freeRk M)) :=
  Integrable.comp_aemeasurable (map_divisor M N ▸ integrable_relLaw c w) (aemeasurable_divisor M N)

theorem vol_eq_divisor (M N : K.Mod ι) (w : M ≋ N := by within) : vol M N = ∫ u in Ioc 0 (freeRk M), divisor M N u :=
  (vol_eq_law M N).trans (integral_relLaw measurable_id M N)

theorem divisor_le_add (l : twist t N ≤ P) (h : u ∈ Ioc 0 (freeRk M)) (w : M ≲ N := by within) (w' : P ≲ M := by within) :
    divisor M P u ≤ divisor M N u + t := (divisor_le_iff h).2 (((divisor_le_iff (N := N) h).1 le_rfl).trans (rkLead_le_of_twist_le M l _))

theorem divisor_anti (l : N ≤ P) (h : u ∈ Ioc 0 (freeRk M)) (w : M ≲ N := by within) (w' : P ≲ M := by within) : divisor M P u ≤ divisor M N u := by
  simpa using divisor_le_add ((twist_zero N).trans_le l) h

theorem integral_abs_divisor_sub_le (M N P : K.Mod ι) (w : M ≋ N := by within) (w' : M ≋ P := by within) :
    ∫ u in Ioc 0 (freeRk M), |divisor M N u - divisor M P u| ≤ len N P + len P N := by
  have a := integrableOn_divisor continuous_id' M (N ⊓ P); have b := integrableOn_divisor continuous_id' M (N ⊔ P)
  have e : vol M (N ⊓ P) - vol M (N ⊔ P) = len N P + len P N := by
    rw [← vol_add_vol M N (N ⊔ P), ← vol_add_vol M N (N ⊓ P), vol_of_le (le_sup_left : N ≤ _), vol_of_ge (inf_le_left : _ ≤ N)]; simp
  rw [← e, vol_eq_divisor M _, vol_eq_divisor M _, ← integral_sub a b]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (a.sub b) (ae_restrict_of_forall_mem measurableSet_Ioc fun u h => ?_)
  exact abs_sub_le_iff.2 ⟨sub_le_sub (divisor_anti inf_le_left h) (divisor_anti le_sup_right h),
    sub_le_sub (divisor_anti inf_le_right h) (divisor_anti le_sup_left h)⟩

theorem abs_integral_relLaw_sub_le {f : ℝ → ℝ} {C} (c : LipschitzWith C f) (M N P : K.Mod ι) (w : M ≋ N := by within) (w' : M ≋ P := by within) :
    |∫ e, f e ∂relLaw M N - ∫ e, f e ∂relLaw M P| ≤ C * (len N P + len P N) := by
  have k := c.continuous
  rw [integral_relLaw k.measurable M N, integral_relLaw k.measurable M P, ← integral_sub (integrableOn_divisor k M N) (integrableOn_divisor k M P)]
  grw [← integral_abs_divisor_sub_le M N P]; rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (((integrableOn_divisor continuous_id' M N).sub (integrableOn_divisor continuous_id' M P)).abs.const_mul _)
    (.of_forall fun _ => c.dist_le_mul ..)

end RankTwoForms.ValuedField
