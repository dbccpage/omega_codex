import Gln.GaussianModel.RankTwo.Lattices.Adele

noncomputable section
namespace RankTwoForms.Angle
open NumberField MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal
variable {x y : Adele} {a : FldInt} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance isClosed_one : IsClosed ((1 : Submodule FldInt Adele) : Set Adele) := letI : TopologicalSpace FldInt := ⊥
  (congrArg IsClosed (Set.ext fun _ => Submodule.mem_one)).mpr isClosedEmbedding_toAdele.isClosed_range
instance : NormedAddCommGroup Angle := Submodule.Quotient.normedAddCommGroup _

@[simp] theorem coe_zero : ((0 : Adele) : Angle) = 0 := rfl
theorem coe_add (x y : Adele) : ((x + y : Adele) : Angle) = (x : Angle) + y := rfl
theorem coe_sub (x y : Adele) : ((x - y : Adele) : Angle) = (x : Angle) - y := rfl
theorem coe_neg (x : Adele) : ((-x : Adele) : Angle) = -(x : Angle) := rfl
theorem coe_mul (a : FldInt) (x : Adele) : ((a * x : Adele) : Angle) = a • (x : Angle) := rfl
theorem coe_natCast_mul (k : ℕ) (x : Adele) : ((k * x : Adele) : Angle) = k • (x : Angle) := by rw [← nsmul_eq_mul]; rfl
theorem coe_intCast_mul (k : ℤ) (x : Adele) : ((k * x : Adele) : Angle) = k • (x : Angle) := by rw [← zsmul_eq_mul]; rfl
theorem coe_eq_zero_iff : (x : Angle) = 0 ↔ ∃ a : FldInt, (a : Adele) = x := (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_one
theorem coe_eq_coe_iff : (x : Angle) = y ↔ ∃ a : FldInt, x + a = y := by
  rw [eq_comm, ← sub_eq_zero, ← coe_sub, coe_eq_zero_iff]; simp only [eq_sub_iff_add_eq']
@[simp] theorem coe_int (a : FldInt) : ((a : Adele) : Angle) = 0 := coe_eq_zero_iff.2 ⟨a, rfl⟩
theorem coe_surjective : Surjective fun x : Adele => (x : Angle) := Submodule.Quotient.mk_surjective _
theorem isOpenQuotientMap_coe : IsOpenQuotientMap fun x : Adele => (x : Angle) := Submodule.isOpenQuotientMap_mkQ _
@[fun_prop] theorem continuous_coe : Continuous (Submodule.Quotient.mk : Adele → Angle) := isOpenQuotientMap_coe.continuous
theorem norm_coe_le (x : Adele) : ‖(x : Angle)‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le ..
theorem norm_coe (h : ‖x‖ ≤ 1 / 2) : ‖(x : Angle)‖ = ‖x‖ := (norm_coe_le x).antisymm <| QuotientAddGroup.le_norm_iff.2 fun y (e : (y : Angle) = x) => by
  obtain ⟨a, rfl⟩ := coe_eq_coe_iff.1 e
  rcases eq_or_ne a 0 with rfl | n
  · simp
  have := norm_sub_le (y + a) y
  rw [add_sub_cancel_left] at this; linarith [one_le_norm_toAdele n]
theorem exists_norm_eq (z : Angle) : ∃ x : Adele, (x : Angle) = z ∧ ‖x‖ = ‖z‖ := by
  obtain ⟨x, m, e⟩ := (isClosed_singleton.preimage continuous_coe).exists_infDist_eq_dist (coe_surjective z) 0
  exact ⟨x, m, ((e.trans (dist_zero_left _)).symm).trans (QuotientAddGroup.norm_eq_infDist z).symm⟩
theorem norm_le (z : Angle) : ‖z‖ ≤ Adele.cellSize := by
  obtain ⟨x, rfl⟩ := coe_surjective z
  simpa using (norm_coe_le _).trans (Adele.norm_sub_floor x)
theorem norm_smul_le (a : FldInt) (z : Angle) : ‖a • z‖ ≤ ‖(a : Adele)‖ * ‖z‖ := by
  obtain ⟨x, rfl, e⟩ := exists_norm_eq z
  grw [← e, ← coe_mul, norm_coe_le, norm_mul_le]

def ofArch : Arch →+ Angle := (1 : Submodule FldInt Adele).mkQ.toAddMonoidHom.comp Adele.inf.toAddMonoidHom
theorem ofArch_apply (x) : ofArch x = (Adele.inf x : Angle) := rfl
theorem ofArch_surjective : Surjective ofArch := coe_surjective.forall.2 fun x => by
  obtain ⟨a, e⟩ := toModN_surjective x.2
  exact ⟨x.1 - toArch a, coe_eq_coe_iff.2 ⟨a, Prod.ext (sub_add_cancel ..) ((zero_add _).trans e)⟩⟩
theorem ofArch_eq_zero {x} : ofArch x = 0 ↔ ∃ a ∈ datum.N, toArch a = x := by
  rw [ofArch_apply, coe_eq_zero_iff]; simp [Prod.ext_iff, toModN_eq_zero, and_comm]
theorem ofArch_mul (a : FldInt) (x) : ofArch (toArch a * x) = a • ofArch x := by
  rw [ofArch_apply, ofArch_apply, ← coe_mul]; congr 1; ext : 1 <;> simp
@[fun_prop] theorem continuous_ofArch : Continuous ofArch := continuous_coe.comp Adele.continuous_inf
theorem isOpenQuotientMap_ofArch : IsOpenQuotientMap ofArch :=
  ⟨ofArch_surjective, continuous_ofArch, isOpenQuotientMap_coe.isOpenMap.comp Adele.isOpenEmbedding_inf.isOpenMap⟩
theorem exists_descend {M : Type*} [AddGroup M] (f : Arch →+ M) (h : ∀ a ∈ datum.N, f (toArch a) = 0) : ∃ e : Angle →+ M, ∀ x, e (ofArch x) = f x :=
  ⟨ofArch.liftOfSurjective ofArch_surjective ⟨f, fun _ m => by obtain ⟨a, k, rfl⟩ := ofArch_eq_zero.1 m; exact h a k⟩, fun _ => by simp⟩

instance : CompactSpace Angle := ⟨((isCompact_closedBall 0 Adele.cellSize).image continuous_coe).of_isClosed_subset isClosed_univ fun z _ =>
  (exists_norm_eq z).imp fun _ h => ⟨mem_closedBall_zero_iff.2 (h.2.trans_le (norm_le z)), h.1⟩⟩
instance : PathConnectedSpace Angle := ofArch_surjective.pathConnectedSpace continuous_ofArch
instance : ContinuousConstSMul FldInt Angle := ⟨fun a => AddMonoidHomClass.continuous_of_bound (DistribSMul.toAddMonoidHom Angle a) _ (norm_smul_le a)⟩
instance instMeasurableSpace : MeasurableSpace Angle := borel _
instance instBorelSpace : BorelSpace Angle := ⟨rfl⟩
irreducible_def haar : Measure Angle := (volume.restrict (Adele.cell 1)).map fun x : Adele => (x : Angle)
instance : MeasureSpace Angle := ⟨haar⟩
@[fun_prop] theorem measurable_coe : Measurable (Submodule.Quotient.mk : Adele → Angle) := continuous_coe.measurable
theorem preserving_coe : MeasurePreserving (fun x : Adele => (x : Angle)) (volume.restrict (Adele.cell 1)) := ⟨measurable_coe, haar_def.symm⟩
instance : IsProbabilityMeasure (volume : Measure Angle) := ⟨by simpa using (preserving_coe.measure_preimage nullMeasurableSet_univ).symm⟩
instance : (volume : Measure Angle).IsAddLeftInvariant := (forall_measure_preimage_add_iff _).1 <| coe_surjective.forall.2 fun t A m => by
  have k := (Adele.measurableSet_cell (W := 1).preimage (measurable_sub_const t)).inter (measurable_coe m)
  rw [← preserving_coe.measure_preimage (measurable_const_add _ m).nullMeasurableSet, ← preserving_coe.measure_preimage m.nullMeasurableSet,
    Measure.restrict_apply' Adele.measurableSet_cell, ← lintegral_indicator_one (measurable_coe m)]
  refine .trans (congrArg _ (by ext; simp [and_comm])) ((measure_preimage_add volume t _).trans ((lintegral_indicator_one k).symm.trans ?_))
  rw [Adele.lintegral_eq_tsum, ← lintegral_tsum fun _ => by exact ((measurable_one.indicator k).comp (measurable_add_const _)).aemeasurable]
  refine lintegral_congr fun x => ?_
  have e (a : FldInt) : x + a - t ∈ Adele.cell 1 ↔ a = -Adele.floor (x - t) := by
    rw [← neg_eq_iff_eq_neg, eq_comm, Adele.floor_eq_iff, map_neg, sub_neg_eq_add, add_sub_right_comm]
  classical simp [indicator, e, ite_and]
instance instIsAddHaarMeasureVolume : (volume : Measure Angle).IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ _ isCompact_univ (by simp) (by simp) (by simp)
instance : (volume : Measure Angle).IsNegInvariant := inferInstance

theorem volume_eq_tsum {S : Set Adele} (m : MeasurableSet S) : volume S = ∫⁻ x in Adele.cell 1, ∑' a : FldInt, S.indicator 1 (x + a) := by
  rw [← lintegral_indicator_one m, Adele.lintegral_eq_tsum, ← lintegral_tsum fun _ => by exact ((measurable_one.indicator m).comp (measurable_add_const _)).aemeasurable]
theorem volume_ball_le (z : Angle) (r) : volume (closedBall z r) ≤ volume (closedBall (0 : Adele) r) ∧
    (r < 1 / 2 → volume (closedBall z r) = volume (closedBall (0 : Adele) r)) := by
  have e (x : Adele) : ‖(x : Angle)‖ ≤ r ↔ ∃ a : FldInt, ‖x + a‖ ≤ r := ⟨fun h => by
    obtain ⟨y, e, l⟩ := exists_norm_eq x
    exact (coe_eq_coe_iff.1 e.symm).imp fun _ e => by rwa [e, l], fun ⟨a, h⟩ => by simpa using (norm_coe_le _).trans h⟩
  rw [Measure.addHaar_closedBall_center, ← preserving_coe.measure_preimage (by measurability), volume_eq_tsum measurableSet_closedBall,
    ← lintegral_indicator_one (measurable_coe measurableSet_closedBall)]
  simp only [indicator, mem_preimage, mem_closedBall_zero_iff, Pi.one_apply]
  refine ⟨lintegral_mono fun x => ?_, fun l => lintegral_congr fun x => ?_⟩ <;> split_ifs with h <;> rw [e] at h
  · exact le_trans (by simp [h.choose_spec]) (ENNReal.le_tsum h.choose)
  · simp
  · obtain ⟨a, h⟩ := h
    rw [tsum_eq_single a fun b n => ite_eq_right fun k => ?_, ite_eq_left h]
    have := norm_sub_le (x + b) (x + a)
    rw [add_sub_add_left_eq_sub, ← map_sub] at this; linarith [one_le_norm_toAdele (sub_ne_zero.2 n)]
  · simp [not_exists.1 h]
instance : NullSingletonClass (volume : Measure Angle) := ⟨fun z => by simpa using (volume_ball_le z 0).1⟩

theorem map_cell (k : ℕ) : (volume.restrict (Adele.cell k)).map (fun x : Adele => (x : Angle)) = (k ^ fldDeg : ℝ≥0∞) • volume := by
  rw [Adele.restrict_cell, Measure.map_finset_sum (by fun_prop)]
  simp [Measure.map_map measurable_coe (measurable_add_const _), comp_def, preserving_coe.map_eq, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
theorem volume_closedBall : ∃ c > 0, ∀ (z : Angle), ∀ r ∈ Ico 0 (1 / 2), volume.real (closedBall z r) = c * r ^ fldDeg := by
  obtain ⟨c, p, C, -, h⟩ := Adele.volume_closedBall
  exact ⟨c, p, fun z r m => by rw [Measure.real, (volume_ball_le z r).2 m.2, ← Measure.real, h 0 r m.1, ite_eq_left (by linarith [m.2])]⟩
theorem volume_closedBall_le : ∃ C > 0, ∀ (z : Angle), ∀ r ≥ 0, volume.real (closedBall z r) ≤ C * r ^ fldDeg := by
  obtain ⟨c, p, C, -, h⟩ := Adele.volume_closedBall
  refine ⟨max c C, by positivity, fun z r m => (ENNReal.toReal_mono measure_closedBall_lt_top.ne (volume_ball_le z r).1).trans ((h 0 r m).trans_le ?_)⟩
  gcongr; split_ifs <;> simp

def lift (z : Angle) : Adele := z.out - Adele.floor z.out
@[simp] theorem coe_lift (z : Angle) : (lift z : Angle) = z := by simp [lift]
theorem lift_coe (x : Adele) : lift x = x - Adele.floor x := by
  obtain ⟨a, e⟩ := coe_eq_coe_iff.1 (Submodule.Quotient.mk_out (x : Angle)).symm
  simp [lift, ← e]
theorem lift_mem (z) : lift z ∈ Adele.cell 1 := Adele.sub_floor_mem _
theorem lift_of_mem (h : x ∈ Adele.cell 1) : lift x = x := by simp [lift_coe, Adele.floor_eq_iff, h]
theorem norm_lift_le (z) : ‖lift z‖ ≤ Adele.cellSize := Adele.norm_sub_floor _
@[fun_prop] theorem measurable_lift : Measurable lift := (continuous_coe.measurable.measurable_comp_iff_of_surjective coe_surjective).1 <| by
  simpa only [comp_def, lift_coe] using! measurable_id.sub (Adele.measurable_floor toAdele)
theorem preserving_lift : MeasurePreserving lift volume (volume.restrict (Adele.cell 1)) := ⟨measurable_lift, by
  rw [← preserving_coe.map_eq, Measure.map_map measurable_lift measurable_coe]
  exact (Measure.map_congr (ae_restrict_of_forall_mem Adele.measurableSet_cell fun _ => lift_of_mem)).trans Measure.map_id⟩
theorem lift_injective : Injective lift := LeftInverse.injective coe_lift
theorem integral_cell (f : Angle → E) : ∫ x in Adele.cell 1, f x = ∫ z, f z := by
  simp [← preserving_lift.integral_comp (measurable_lift.measurableEmbedding lift_injective)]
theorem lintegral_cell (f : Angle → ℝ≥0∞) : ∫⁻ x in Adele.cell 1, f x = ∫⁻ z, f z := by
  simp [← preserving_lift.lintegral_comp_emb (measurable_lift.measurableEmbedding lift_injective)]

irreducible_def levelBasis : Module.Basis (Fin fldDeg) ℤ datum.N := Module.finBasisOfFinrankEq _ _ <|
  (Ideal.finrank_eq_finrank intBasis _ datum.N_ne_bot).trans (RingOfIntegers.rank Fld)
theorem toArch_level (a : datum.N) : toArch a.1 = ∑ i, (levelBasis.repr a i : ℝ) • toArch (levelBasis i).1 := by
  conv_lhs => rw [← levelBasis.sum_repr a]
  simp [-Module.Basis.sum_repr, Int.cast_smul_eq_zsmul]
theorem exists_periods : ∃ b : Module.Basis (Fin fldDeg) ℝ Arch, ∀ i, b i = toArch (levelBasis i).1 := by
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (fun i => toArch (levelBasis i).1) ?_ (Module.finrank_eq_card_basis archBasis).symm,
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..)⟩
  rw [← archBasis.span_eq, Submodule.span_le, range_subset_iff]
  refine fun i => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 natLevel_pos.ne')).1 <| (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨_, (toArch_level ⟨_, datum.N.mul_mem_right (intBasis i) natLevel_mem⟩).symm.trans (by rw [archBasis_apply, Nat.cast_smul_eq_nsmul]; simp)⟩
def periods : Module.Basis (Fin fldDeg) ℝ Arch := exists_periods.choose
theorem periods_apply (i) : periods i = toArch (levelBasis i).1 := exists_periods.choose_spec i
theorem periods_repr (a : datum.N) (i) : periods.repr (toArch a.1) i = levelBasis.repr a i := by
  rw [toArch_level]; simp only [← periods_apply, periods.repr_sum_self]
theorem exists_torus : ∃ e : Angle ≃ₜ+ (Fin fldDeg → UnitAddCircle), ∀ x i, e (ofArch x) i = (periods.repr x i : ℝ) := by
  obtain ⟨e, h⟩ := exists_descend (M := _ → UnitAddCircle) (.mk' (fun x i => (periods.repr x i : ℝ)) fun _ _ => by ext; simp)
    fun a m => by ext; simp [periods_repr ⟨a, m⟩]
  have c : Continuous e := isOpenQuotientMap_ofArch.continuous_comp_iff.1 <| by
    simp only [comp_def, h]; exact continuous_pi fun i => continuous_quot_mk.comp (periods.coord i).continuous_of_finiteDimensional
  have b : Bijective e := ⟨(injective_iff_map_eq_zero e).2 <| ofArch_surjective.forall.2 fun x z => by
    choose k z using fun i => (AddCircle.coe_eq_zero_iff _).1 (congrFun ((h x).symm.trans z) i)
    exact ofArch_eq_zero.2 ⟨_, (levelBasis.equivFun.symm k).2, periods.ext_elem fun i => by
      rw [periods_repr, ← z, ← levelBasis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp⟩,
    fun z => ⟨ofArch (periods.equivFun.symm fun i => (z i).out), by
      simp only [h, AddMonoidHom.mk'_apply, ← periods.equivFun_apply, LinearEquiv.apply_symm_apply]; simp⟩⟩
  exact ⟨.mk' (c.homeoOfEquivCompactToT2 (f := .ofBijective e b)) e.map_add, fun x => congrFun (h x)⟩
def torus : Angle ≃ₜ+ (Fin fldDeg → UnitAddCircle) := exists_torus.choose
theorem torus_ofArch (x i) : torus (ofArch x) i = (periods.repr x i : ℝ) := exists_torus.choose_spec x i
theorem preserving_torus : MeasurePreserving torus := AddMonoidHom.measurePreserving (f := torus.toAddMonoidHom) torus.continuous torus.surjective <| by
  simp [volume_pi, Measure.pi_univ]

theorem smul_surjective (n : a ≠ 0) : Surjective fun z : Angle => a • z := ofArch_surjective.forall.2 fun x =>
  ⟨ofArch (toArch (a : Fld)⁻¹ * x), by simp [← ofArch_mul, ← mul_assoc, ← map_mul, n]⟩
theorem preserving_smul (n : a ≠ 0) : MeasurePreserving fun z : Angle => a • z :=
  (DistribSMul.toAddMonoidHom Angle a).measurePreserving (continuous_const_smul a) (smul_surjective n) rfl
def frac : Fld →ₗ[FldInt] Angle where
  toFun x := ofArch (toArch x)
  map_add' _ _ := by simp
  map_smul' a x := by rw [RingHom.id_apply, ← ofArch_mul, ← map_mul]; rfl
theorem frac_apply (x) : frac x = ofArch (toArch x) := rfl
theorem frac_eq_zero {x} : frac x = 0 ↔ ∃ a ∈ datum.N, a = x := by simp only [frac_apply, ofArch_eq_zero, toArch.injective.eq_iff]
theorem smul_frac (a : FldInt) (x) : a • frac x = frac (a * x) := (frac.map_smul a x).symm
theorem smul_eq_zero_iff (n : a ≠ 0) {z : Angle} : a • z = 0 ↔ ∃ b ∈ datum.N, frac (b / a) = z := by
  refine ⟨fun h => ?_, fun ⟨b, m, e⟩ => by rw [← e, smul_frac, frac_eq_zero]; exact ⟨b, m, (mul_div_cancel₀ _ (by simpa)).symm⟩⟩
  obtain ⟨x, rfl⟩ := ofArch_surjective z
  rw [← ofArch_mul, ofArch_eq_zero] at h
  exact h.imp fun b h => ⟨h.1, by rw [frac_apply, div_eq_inv_mul, map_mul, h.2]; simp [← mul_assoc, ← map_mul, n]⟩
theorem card_torsion (n : a ≠ 0) : Nat.card {z : Angle // a • z = 0} = intNorm a := by
  let f : FldInt →+ Angle := .mk' (fun b => frac (b / a)) (by simp [add_div])
  have k : f.ker = (Ideal.span {a} * datum.N).toAddSubgroup := by
    ext b
    refine (frac_eq_zero.trans (exists_congr fun c => and_congr_right fun _ => ?_)).trans Ideal.mem_span_singleton_mul.symm
    rw [eq_div_iff (by simpa), mul_comm]; norm_cast
  have : f.ker.relIndex datum.N.toAddSubgroup * datum.N.absNorm = (Ideal.span {a} * datum.N).absNorm := by
    rw [k]; exact AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono (Ideal.mul_le_inf.trans inf_le_right))
  rw [AddSubgroup.relIndex_ker, map_mul] at this
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ => smul_eq_zero_iff n)).trans (Nat.mul_right_cancel natLevel_pos this)

theorem sum_re (x : Fld) : ∑ v : InfinitePlace Fld, v.mult * (toArch x v).re = Algebra.trace ℚ Fld x := by
  classical
  have := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) ℂ (x := x))
  rw [← (RingHom.equivRatAlgHom Fld ℂ).sum_comp, Complex.re_sum, ← Finset.sum_fiberwise _ InfinitePlace.mk] at this
  refine .trans (Finset.sum_congr rfl fun v _ => ?_) (this.symm.trans (by simp))
  rw [← v.card_filter_mk_eq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun φ m => ?_
  obtain rfl | rfl := InfinitePlace.mk_eq_iff.1 (v.mk_embedding.trans (Finset.mem_filter.1 m).2.symm) <;> rfl

theorem coe_rat_eq_zero {q : ℚ} : ((q : ℝ) : UnitAddCircle) = 0 ↔ ∃ k : ℤ, k = q := by
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]; norm_cast

open scoped nonZeroDivisors in
theorem level_iff {δ : FldInt} (h : Ideal.span {δ} = datum.N * differentIdeal ℤ FldInt) :
    δ ≠ 0 ∧ ∀ x : Fld, (∃ a ∈ datum.N, a = x) ↔ ∀ m : FldInt, ∃ k : ℤ, k = Algebra.trace ℚ Fld (m * x / δ) := by
  have z := FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero (α := FractionalIdeal FldInt⁰ Fld))
  have e := congrArg (fun I : Ideal FldInt => (I : FractionalIdeal FldInt⁰ Fld)) h
  simp only [FractionalIdeal.coeIdeal_mul, coeIdeal_differentIdeal ℤ ℚ Fld, FractionalIdeal.coeIdeal_span_singleton, eq_mul_inv_iff_mul_eq₀ z] at e
  have n : δ ≠ 0 := by rintro rfl; exact datum.N_ne_bot (by simpa using e.symm)
  refine ⟨n, fun x => (FractionalIdeal.mem_coeIdeal FldInt⁰).symm.trans ?_⟩
  simp only [← e, FractionalIdeal.mem_singleton_mul, ← inv_mul_eq_iff_eq_mul₀ (show algebraMap _ Fld δ ≠ 0 by simpa), exists_eq_right', FractionalIdeal.mem_dual one_ne_zero]
  simp [FractionalIdeal.mem_one_iff, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem toArch_div (x y : Fld) (v) : toArch x v / toArch y v = toArch (x / y) v := (map_div₀ v.embedding ..).symm

theorem exists_char : ∃ (δ : FldInt) (e : Angle →+ UnitAddCircle), Ideal.span {δ} = datum.N * differentIdeal ℤ FldInt ∧
    ∀ x, e (ofArch x) = (∑ v : InfinitePlace Fld, v.mult * (x v / toArch δ v).re : ℝ) := by
  obtain ⟨δ, h⟩ := datum.principal
  refine ⟨δ, (exists_descend (M := UnitAddCircle) (.mk' (fun x => (∑ v : InfinitePlace Fld, v.mult * (x v / toArch δ v).re : ℝ))
    fun _ _ => by simp only [ArchOf.add_apply, add_div, Complex.add_re, mul_add, Finset.sum_add_distrib]; rfl) fun a m => ?_).imp fun _ e => ⟨h.symm, e⟩⟩
  simpa only [AddMonoidHom.mk'_apply, toArch_div, sum_re, coe_rat_eq_zero, map_one, one_mul] using ((level_iff h.symm).2 a).1 ⟨a, m, rfl⟩ 1
def conductor : FldInt := exists_char.choose
def char : Angle →+ UnitAddCircle := exists_char.choose_spec.choose
theorem span_conductor : Ideal.span {conductor} = datum.N * differentIdeal ℤ FldInt := exists_char.choose_spec.choose_spec.1
theorem char_ofArch (x) : char (ofArch x) = (∑ v : InfinitePlace Fld, v.mult * (x v / toArch conductor v).re : ℝ) := exists_char.choose_spec.choose_spec.2 x
theorem conductor_ne_zero : conductor ≠ 0 := (level_iff span_conductor).1
theorem char_frac (x) : char (frac x) = (Algebra.trace ℚ Fld (x / conductor) : ℝ) := by simp only [frac_apply, char_ofArch, toArch_div, sum_re]
@[fun_prop] theorem continuous_char : Continuous char := isOpenQuotientMap_ofArch.continuous_comp_iff.1 <| by
  simp only [comp_def, char_ofArch]; exact continuous_quot_mk.comp (by fun_prop)
theorem exists_linear (m : FldInt) : ∃ l : Arch →L[ℝ] ℝ, ∀ x, char (m • ofArch x) = l x :=
  ⟨AddMonoidHom.toRealLinearMap (.mk' (fun x => ∑ v : InfinitePlace Fld, v.mult * ((toArch m * x) v / toArch conductor v).re)
    fun _ _ => by simp only [ArchOf.add_apply, add_div, Complex.add_re, mul_add, Finset.sum_add_distrib]) (continuous_finsetSum _ fun _ _ => by fun_prop),
    fun x => by rw [← ofArch_mul, char_ofArch]; rfl⟩
theorem norm_char_le : ∃ C > 0, ∀ z, ‖char z‖ ≤ C * ‖z‖ := by
  obtain ⟨l, h⟩ := exists_linear 1
  refine ⟨‖l‖ + 1, by positivity, fun z => ?_⟩
  obtain ⟨x, rfl, e⟩ := exists_norm_eq z
  rw [← e]
  rcases le_or_gt 1 ‖x‖ with o | o
  · grw [AddCircle.norm_le_half_period _ one_ne_zero, ← o, abs_one]; linarith [norm_nonneg l]
  · grw [show (x : Angle) = (1 : FldInt) • ofArch x.1 by rw [one_smul, ofArch_apply]; exact congrArg _ (Prod.ext rfl (Adele.snd_eq_zero o)), h,
      QuotientAddGroup.norm_mk_le_norm, l.le_opNorm, norm_fst_le]
    linarith [norm_nonneg x]
theorem char_surjective : Surjective char := QuotientAddGroup.mk_surjective.forall.2 fun t => ⟨ofArch ((t / fldDeg) • toArch conductor), by
  have n v : toArch conductor v ≠ 0 := by simp [toArch_apply, conductor_ne_zero]
  simp only [char_ofArch, ArchOf.smul_apply, Complex.real_smul, mul_div_cancel_right₀ _ (n _), Complex.ofReal_re]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ (mod_cast fldDeg_pos.ne')]⟩
theorem preserving_char : MeasurePreserving char := char.measurePreserving continuous_char char_surjective (by simp)
theorem mode_eq_zero {m : FldInt} (h : ∀ z, char (m • z) = 0) : m = 0 := by_contra fun n => by
  obtain ⟨z, e⟩ := char_surjective.comp (smul_surjective n) (1 / 2 : ℝ)
  have := congrArg norm (e.symm.trans (h z))
  rw [AddCircle.norm_half_period_eq] at this; simp at this
theorem exists_int_of_char {x : Fld} (h : ∀ a ∈ datum.N, char (frac (x * a)) = 0) : ∃ m : FldInt, m = x := by
  refine ⟨⟨x, isIntegral_trans (A := FldInt) _ <| isIntegral_of_smul_mem_submodule (IsLocalization.coeSubmodule Fld datum.N)
    (by simpa using (IsFractionRing.coeSubmodule_injective _ Fld).ne datum.N_ne_bot) ((IsNoetherian.noetherian _).map _) x ?_⟩, rfl⟩
  rintro _ ⟨a, k, rfl⟩
  exact ((level_iff span_conductor).2 _).2 fun m => coe_rat_eq_zero.1 (by simpa [char_frac, mul_left_comm] using h _ (datum.N.mul_mem_left m k))
theorem exists_modeEquiv : ∃ e : FldInt ≃+ (Fin fldDeg → ℤ), ∀ m z, char (m • z) = ∑ i, e m i • torus z i := by
  let T : Fld →ₗ[ℚ] Fin fldDeg → ℚ := .pi fun i => Algebra.trace ℚ Fld ∘ₗ .mulRight ℚ ((levelBasis i).1 / conductor : Fld)
  have t x i : T x i = Algebra.trace ℚ Fld (x * (levelBasis i).1 / conductor) := by simp [T, mul_div_assoc]
  have key (m : Fld) x : char (ofArch (toArch m * x)) = (∑ i, T m i * periods.repr x i : ℝ) := by
    conv_lhs => rw [← periods.sum_repr x]
    simp only [Finset.mul_sum, map_sum, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun i _ => (char_ofArch _).trans (congrArg _ ?_)
    simp only [t, ← sum_re, ← toArch_div, map_mul, periods_apply, Finset.mul_sum, mul_smul_comm, ArchOf.smul_apply, smul_div_assoc, Complex.smul_re, Finset.sum_mul]
    simp only [smul_eq_mul, mul_comm]
  have int {x} {k : _ → ℤ} (h : ∀ i, T x i = k i) : ∃ m : FldInt, m = x := exists_int_of_char fun a m => by
    simp only [frac_apply, map_mul, key, h, periods_repr ⟨a, m⟩]; norm_cast; simp [-Int.cast_sum]
  choose e h using fun (m : FldInt) i => ((level_iff span_conductor).2 _).1 ⟨_, (levelBasis i).2, rfl⟩ m
  simp only [← t] at h
  have main m z : char (m • z) = ∑ i, e m i • torus z i := by
    obtain ⟨x, rfl⟩ := ofArch_surjective z
    simp only [← ofArch_mul, key, ← h, torus_ofArch, QuotientAddGroup.mk_sum, ← AddCircle.coe_zsmul, zsmul_eq_mul, Rat.cast_intCast]
  have inj : Injective T := (injective_iff_map_eq_zero T).2 fun x z => by
    obtain ⟨m, rfl⟩ := int (x := x) (k := 0) (by simp [z])
    simpa using mode_eq_zero (m := m) fun _ => by simp [main, show ∀ i, e m i = 0 by simpa [z] using h m]
  refine ⟨.ofBijective (AddMonoidHom.mk' e fun a b => funext fun i => by qify; simp [h])
    ⟨fun a b (k : e a = e b) => RingOfIntegers.ext (inj (funext fun i => by rw [← h, ← h, k])), fun k => ?_⟩, main⟩
  obtain ⟨x, s⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj fun i => k i
  obtain ⟨m, rfl⟩ := int (congrFun s)
  exact ⟨m, funext fun i => Int.cast_injective ((h m i).trans (congrFun s i))⟩
theorem eq_zero_of_char {z} (h : ∀ m : FldInt, char (m • z) = 0) : z = 0 := by
  obtain ⟨e, k⟩ := exists_modeEquiv
  exact torus.injective (funext fun i => by simpa [k, Pi.single_apply] using h (e.symm (Pi.single i 1)))
theorem dvd_iff_char {m : FldInt} : a ∣ m ↔ ∀ z : Angle, a • z = 0 → char (m • z) = 0 := by
  refine ⟨fun ⟨b, e⟩ z h => by simp [e, mul_comm a, mul_smul, h], fun h => ?_⟩
  rcases eq_or_ne a 0 with rfl | n
  · simpa using mode_eq_zero fun z => h z (zero_smul ..)
  obtain ⟨b, e⟩ := exists_int_of_char (x := m / a) fun b k => by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← smul_frac]; exact h _ ((smul_eq_zero_iff n).2 ⟨b, k, rfl⟩)
  exact ⟨b, RingOfIntegers.ext (show (m : Fld) = a * b by rw [e, mul_div_cancel₀ _ (by simpa)])⟩

def angleCharacter (m : FldInt) : C(Angle, ℂ) :=
  ⟨fun z => (char (m • z)).toCircle, continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (by fun_prop))⟩
theorem torusCharacter_apply₂ (m z) : angleCharacter m z = (char (m • z)).toCircle := rfl
@[simp] theorem norm_angleCharacter (m z) : ‖angleCharacter m z‖ = 1 := Circle.norm_coe _
@[simp] theorem angleCharacter_zero (z) : angleCharacter 0 z = 1 := by simp [torusCharacter_apply₂]
@[simp] theorem angleCharacter_apply_zero (m) : angleCharacter m 0 = 1 := by simp [torusCharacter_apply₂]
theorem angleCharacter_add (m k z) : angleCharacter (m + k) z = angleCharacter m z * angleCharacter k z := by simp [torusCharacter_apply₂, add_smul, AddCircle.toCircle_add]
theorem angleCharacter_apply_add (m z w) : angleCharacter m (z + w) = angleCharacter m z * angleCharacter m w := by simp [torusCharacter_apply₂, AddCircle.toCircle_add]
theorem torusCharacter_neg (m z) : angleCharacter (-m) z = star (angleCharacter m z) := by
  simp only [torusCharacter_apply₂, neg_smul, map_neg, AddCircle.toCircle_neg]; exact Circle.coe_inv_eq_conj _
theorem angleCharacter_apply_neg (m z) : angleCharacter m (-z) = star (angleCharacter m z) := by rw [← torusCharacter_neg]; simp [torusCharacter_apply₂]
theorem torusCharacter_smul (m a : FldInt) (z) : angleCharacter m (a • z) = angleCharacter (m * a) z := by simp [torusCharacter_apply₂, mul_smul]
theorem angleCharacter_eq_one_iff {m z} : angleCharacter m z = 1 ↔ char (m • z) = 0 := by
  rw [torusCharacter_apply₂, Circle.coe_eq_one, (AddCircle.injective_toCircle one_ne_zero).eq_iff' AddCircle.toCircle_zero]
theorem integral_angleCharacter_comp {A : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd A] (μ : Measure A) [μ.IsAddLeftInvariant] (f : A →+ Angle) {m t}
    (n : char (m • f t) ≠ 0) : ∫ z, angleCharacter m (f z) ∂μ = 0 := eq_zero_of_mul_eq_self_left (mt angleCharacter_eq_one_iff.1 n) <| by
  simpa only [map_add, angleCharacter_apply_add, integral_const_mul] using integral_add_left_eq_self (μ := μ) (fun z => angleCharacter m (f z)) t
theorem integral_torusCharacter_eq_zero {m} (n : m ≠ 0) : ∫ z, angleCharacter m z = 0 := integral_angleCharacter_comp volume (.id _) (not_forall.1 (mt mode_eq_zero n)).choose_spec
theorem closure_span_angleCharacter : (Submodule.span ℂ (range angleCharacter)).topologicalClosure = ⊤ := by
  obtain ⟨e, h⟩ := exists_modeEquiv
  have s : Surjective (ContinuousMap.compCLM ℂ ℂ ⟨torus, torus.continuous⟩) := fun f => ⟨f.comp ⟨torus.symm, torus.symm.continuous⟩, by ext; simp⟩
  rw [← s.denseRange.topologicalClosure_map_submodule UnitAddTorus.span_mFourier_closure_eq_top, Submodule.map_span, ← range_comp, ← e.surjective.range_comp]
  congr 3; ext m z
  rw [torusCharacter_apply₂, h]
  exact map_prod ((Circle.coeHom.compAddChar AddCircle.toCircle_addChar).toMonoidHom) (fun i => .ofAdd (e m i • torus z i)) _
theorem hasSum_sq_angleCharacter {f : Angle → ℂ} (h : MemLp f 2) : HasSum (fun m => ‖∫ z, f z * angleCharacter m z‖ ^ 2) (∫ z, ‖f z‖ ^ 2) := by
  let T := ContinuousMap.toLp (α := Angle) (E := ℂ) 2 volume ℂ
  have o : Orthonormal ℂ (T ∘ angleCharacter) := by
    classical
    refine orthonormal_iff_ite.2 fun m k => (ContinuousMap.inner_toLp ..).trans ?_
    simp only [← Complex.star_def, ← torusCharacter_neg, ← angleCharacter_add]
    split_ifs with e
    exacts [by simp [e], integral_torusCharacter_eq_zero (mt add_neg_eq_zero.1 (Ne.symm e))]
  have := (HilbertBasis.mk o (by simpa [Submodule.map_span, range_comp] using
    (ContinuousMap.toLp_denseRange ℂ volume ℂ (p := 2) (by simp)).topologicalClosure_map_submodule closure_span_angleCharacter)).hasSum_inner_mul_inner h.toLp h.toLp
  have a m : inner ℂ (T (angleCharacter m)) h.toLp = ∫ z, f z * angleCharacter (-m) z := integral_congr_ae <| by
    filter_upwards [h.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (angleCharacter m)] with z a b using by rw [a, b]; simp [torusCharacter_neg]
  have b : inner ℂ h.toLp h.toLp = ∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) := integral_congr_ae (h.coeFn_toLp.mono fun z e => by simp [e])
  simp only [← inner_conj_symm h.toLp (T _), HilbertBasis.coe_mk, comp_apply, a, b, Complex.conj_mul', integral_complex_ofReal] at this
  exact (Equiv.neg _).hasSum_iff.1 (by exact_mod_cast this)

theorem denseRange_smul {z : Angle} (h : ∀ a : FldInt, a • z = 0 → a = 0) : DenseRange fun a : FldInt => a • z := by
  let K := ((smulAddHom FldInt Angle).flip z).range.topologicalClosure
  have c : IsClosed (K : Set Angle) := isClosed_closure
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  let μ : Measure K := .addHaar
  let I (ν : Measure Angle) [IsFiniteMeasure ν] := (L1.integralCLM' ℂ).comp (ContinuousMap.toLp (E := ℂ) 1 ν ℂ)
  have i (ν : Measure Angle) [IsFiniteMeasure ν] f : I ν f = ∫ z, f z ∂ν :=
    ((L1.integral_eq' ℂ _).symm.trans (L1.integral_eq_integral _)).trans (integral_congr_ae (ContinuousMap.coeFn_toLp ν f))
  have j (f : C(Angle, ℂ)) : I (μ.map (↑)) f = ∫ z, f z ∂μ := (i ..).trans (integral_map (by fun_prop) (by fun_prop))
  have : I (μ.map (↑)) = (μ.real univ : ℂ) • I volume :=
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 closure_span_angleCharacter) <| forall_mem_range.2 fun m => by
      rw [j]
      rcases eq_or_ne m 0 with rfl | n
      · simp [i]
      obtain ⟨a, k⟩ := not_forall.1 (mt (h m ∘ eq_zero_of_char) n)
      simpa [i, integral_torusCharacter_eq_zero n] using integral_angleCharacter_comp μ K.subtype (m := m) (t := ⟨a • z, subset_closure ⟨a, rfl⟩⟩) (smul_comm a m z ▸ k)
  have := congr($this ⟨fun w => (infDist w K : ℝ), by fun_prop⟩).symm
  rw [j] at this
  simp [i, infDist_zero_of_mem, integral_complex_ofReal, measureReal_univ_pos.ne'] at this
  exact fun w => (c.mem_iff_infDist_zero ⟨0, K.zero_mem⟩).2 <| by_contra fun n =>
    ((continuous_infDist_pt _).integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) (fun _ => infDist_nonneg) n).ne' this

end RankTwoForms.Angle
