import Gln.GaussianModel.RankTwo.Lattices.RayClasses

noncomputable section
namespace RankTwoForms
open NumberField MeasureTheory Filter Topology Set Metric
open scoped ENNReal

theorem fldDeg_eq : fldDeg = ∑ v : InfinitePlace Fld, v.mult := InfinitePlace.sum_mult_eq.symm
theorem pow_fldDeg (R : ℝ) : R ^ fldDeg = ∏ v : InfinitePlace Fld, R ^ v.mult := by rw [fldDeg_eq, Finset.prod_pow_eq_pow_sum]
instance : Countable FldInt := intBasis.equivFun.injective.countable

open Classical in
theorem exists_mixed : ∃ e : mixedEmbedding.mixedSpace Fld ≃ₗ[ℝ] Arch, ∀ x, e (mixedEmbedding Fld x) = toArch x := by
  refine ⟨⟨⟨⟨fun x => .of (fun v => if r : v.IsReal then x.1 ⟨v, r⟩ else x.2 ⟨v, v.not_isReal_iff_isComplex.1 r⟩) (by simp +contextual), fun _ _ => ?_⟩, fun _ _ => ?_⟩,
    fun x => (fun v => (x v).re, fun v => x v), fun _ => ?_, fun x => ?_⟩, fun _ => ?_⟩
  pick_goal 3
  · ext v; exacts [by simp [v.2], by simp [InfinitePlace.not_isReal_iff_isComplex.2 v.2]]
  all_goals ext v; by_cases r : v.IsReal <;> simp [r, toArch_apply]
  exact Complex.ext rfl (x.im_eq_zero r).symm
theorem exists_archBasis : ∃ b : Module.Basis (Fin fldDeg) ℝ Arch, ∀ i, b i = toArch (intBasis i) := by
  classical
  obtain ⟨e, h⟩ := exists_mixed
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (fun i => toArch (intBasis i)) ?_ (by rw [← e.finrank_eq, mixedEmbedding.finrank, Fintype.card_fin]), congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..)⟩
  rw [← ((mixedEmbedding.latticeBasis Fld).map e).span_eq, Submodule.span_le, range_subset_iff]
  intro j
  rw [Module.Basis.map_apply, mixedEmbedding.latticeBasis_apply, h, integralBasis_apply, ← intBasis.sum_repr (RingOfIntegers.basis Fld j)]
  simp only [map_sum, map_zsmul]
  exact Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (mem_range_self i)) _
def archBasis : Module.Basis (Fin fldDeg) ℝ Arch := exists_archBasis.choose
theorem archBasis_apply (i) : archBasis i = toArch (intBasis i) := exists_archBasis.choose_spec i
@[simp] theorem archBasis_repr (a : FldInt) (i) : archBasis.repr (toArch a) i = intBasis.repr a i := by
  conv_lhs => rw [← intBasis.sum_repr a]
  simp only [map_sum, map_zsmul, ← archBasis_apply]; simp [Finsupp.single_apply]
@[simp] theorem norm_toArch_apply (x : Fld) (v) : ‖toArch x v‖ = v x := v.norm_embedding_eq x
theorem denseRange_toArch : DenseRange toArch := by
  refine .of_comp (g := fun q : _ → ℚ => ∑ i, q i • (intBasis i : Fld)) ?_
  convert archBasis.equivFunL.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast) archBasis.equivFunL.symm.continuous
  funext q
  refine .trans ?_ (archBasis.equivFun_symm_apply _).symm
  simp [archBasis_apply, ← map_ratCast_smul toArch ℚ ℝ]

def archNorm : Arch →* ℝ := ⟨⟨fun x => ∏ v, ‖x v‖ ^ v.mult, by simp⟩, by simp [mul_pow, Finset.prod_mul_distrib]⟩
theorem archNorm_apply (x) : archNorm x = ∏ v, ‖x v‖ ^ v.mult := rfl
theorem archNorm_nonneg (x) : 0 ≤ archNorm x := by rw [archNorm_apply]; positivity
theorem archNorm_le (x) : archNorm x ≤ ‖x‖ ^ fldDeg := by
  rw [pow_fldDeg, archNorm_apply]; gcongr; apply ArchOf.norm_apply_le
@[fun_prop] theorem continuous_archNorm : Continuous archNorm := by rw [funext archNorm_apply]; fun_prop
theorem archNorm_toArch (x : Fld) : archNorm (toArch x) = |Algebra.norm ℚ x| := by
  rw [← InfinitePlace.prod_eq_abs_norm]; simp [archNorm_apply]
theorem abs_norm_eq (x : Arch) : |Algebra.norm ℝ x| = archNorm x := by
  rw [Algebra.norm_eq_matrix_det archBasis]
  have c := (Algebra.leftMulMatrix archBasis).toLinearMap.continuous_of_finiteDimensional.matrix_det.abs
  refine denseRange_toArch.induction_on x (isClosed_eq c continuous_archNorm) fun x => ?_
  let b := intBasis.localizationLocalization ℚ (nonZeroDivisors ℤ) Fld
  have e i : toArch (b i) = archBasis i := by simp [b, archBasis_apply]
  have r a i : archBasis.repr (toArch a) i = b.repr a i := by
    conv_lhs => rw [← b.sum_repr a]
    simp only [map_sum, map_ratCast_smul toArch ℚ ℝ, e, ← Rat.cast_smul_eq_qsmul ℚ (b.repr a _)]; simp [Finsupp.single_apply]
  rw [archNorm_toArch, Algebra.norm_eq_matrix_det b, Rat.cast_abs, Rat.cast_det]
  congr 2; ext i j; simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, ← r, map_mul toArch, e]
def intNorm : FldInt →*₀ ℕ := ⟨⟨fun a => Ideal.absNorm (.span {a}), by simp⟩, by simp, fun a b => by simp [Int.natAbs_mul]⟩
theorem intNorm_eq_card (a) : intNorm a = Nat.card (FldInt ⧸ Ideal.span {a}) := rfl
theorem archNorm_int (a : FldInt) : archNorm (toArch a) = intNorm a := by simp [archNorm_toArch, intNorm, ← Algebra.coe_norm_int]
@[simp] theorem intNorm_natCast (k : ℕ) : intNorm k = k ^ fldDeg := by
  rw [← map_natCast (algebraMap ℤ FldInt), intNorm, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap_of_basis intBasis]; simp
@[simp] theorem intNorm_eq_zero {a} : intNorm a = 0 ↔ a = 0 := Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot
theorem dvd_intNorm (a : FldInt) : a ∣ intNorm a := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)

instance : DiscreteTopology ModN := Finite.instDiscreteTopology
theorem ModN.norm_le (x : ModN) : ‖x‖ ≤ 1 := by classical exact (by split_ifs <;> simp : (if x = 0 then 0 else 1 : ℝ) ≤ 1)
theorem ModN.norm_eq {x : ModN} (h : x ≠ 0) : ‖x‖ = 1 := by classical exact (by simp [h] : (if x = 0 then 0 else 1 : ℝ) = 1)
theorem toModN_surjective : Function.Surjective toModN := Ideal.Quotient.mk_surjective
theorem toModN_eq_zero {a} : toModN a = 0 ↔ a ∈ datum.N := Ideal.Quotient.eq_zero_iff_mem
def natLevel : ℕ := datum.N.absNorm
theorem natLevel_pos : 0 < natLevel := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 datum.N_ne_bot)
@[simp] theorem natLevel_eq_zero : (natLevel : ModN) = 0 := (map_natCast toModN _).symm.trans (toModN_eq_zero.2 (Ideal.absNorm_mem _))
theorem natLevel_mem : (natLevel : FldInt) ∈ datum.N := Ideal.absNorm_mem _

@[simp] theorem toAdele_fst (a : FldInt) : (a : Adele).1 = toArch a := rfl
@[simp] theorem toAdele_snd (a : FldInt) : (a : Adele).2 = toModN a := rfl
theorem toAdele_injective : Function.Injective toAdele := fun _ _ e => RingOfIntegers.ext (toArch.injective (congrArg Prod.fst e))
@[simp] theorem toAdele_inj {a b : FldInt} : (a : Adele) = b ↔ a = b := toAdele_injective.eq_iff
@[simp] theorem toAdele_eq_zero {a : FldInt} : (a : Adele) = 0 ↔ a = 0 := map_eq_zero_iff _ toAdele_injective
theorem one_le_norm_toArch {a : FldInt} (h : a ≠ 0) : 1 ≤ ‖toArch a‖ :=
  (one_le_pow_iff_of_nonneg (norm_nonneg _) fldDeg_pos.ne').1 (le_trans (by simpa [archNorm_int, Nat.one_le_iff_ne_zero]) (archNorm_le _))
theorem isClosedEmbedding_toAdele : letI : TopologicalSpace FldInt := ⊥; IsClosedEmbedding toAdele :=
  letI : TopologicalSpace FldInt := ⊥; have : DiscreteTopology FldInt := ⟨rfl⟩
  isClosedEmbedding_of_pairwise_le_dist one_pos fun a b n => by
    dsimp only; rw [dist_eq_norm, ← map_sub]; exact (one_le_norm_toArch (sub_ne_zero.2 n)).trans (norm_fst_le (toAdele _))
theorem one_le_norm_toAdele {a : FldInt} (h : a ≠ 0) : 1 ≤ ‖(a : Adele)‖ := (one_le_norm_toArch h).trans (norm_fst_le (toAdele a))
theorem norm_toAdele (a : FldInt) : ‖(a : Adele)‖ = ‖toArch a‖ := by
  obtain rfl | n := eq_or_ne a 0
  exacts [by simp, max_eq_left ((ModN.norm_le _).trans (one_le_norm_toArch n))]
theorem intNorm_le (a : FldInt) : intNorm a ≤ ‖(a : Adele)‖ ^ fldDeg := by rw [← archNorm_int, norm_toAdele]; apply archNorm_le

namespace Adele
variable {x : Adele} {W R : ℝ}

theorem volume_unitCube : volume (archBasis.parallelepiped : Set Arch) * volume (univ : Set ModN) = 1 := by
  have a := (Measure.measure_pos_of_nonempty_interior volume archBasis.parallelepiped.interior_nonempty).ne'
  have b : volume (archBasis.parallelepiped : Set Arch) ≠ ⊤ := archBasis.parallelepiped.isCompact.measure_ne_top
  change _ * (ModN.mass * Measure.count univ) = _
  rw [ModN.mass_def, ← funext archBasis_apply, ← Module.Basis.coe_parallelepiped, Measure.count_univ, ENat.card_eq_coe_natCard]
  lift volume (archBasis.parallelepiped : Set Arch) to NNReal using b with c
  have := Nat.card_pos (α := ModN)
  have : c ≠ 0 := mod_cast a
  rw [ENNReal.toNNReal_coe, ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_eq_one]; field_simp
theorem finrank_arch : Module.finrank ℝ Arch = fldDeg := (Module.finrank_eq_card_basis archBasis).trans (Fintype.card_fin _)
instance instCharZero : CharZero Adele := (RingHom.fst Arch ModN).charZero
instance : (volume : Measure ModN).IsAddHaarMeasure :=
  have : (Measure.count : Measure ModN).IsOpenPosMeasure := ⟨fun _ _ n => Measure.count_ne_zero n⟩
  have : (Measure.count : Measure ModN).IsAddHaarMeasure := ⟨⟩
  Measure.IsAddHaarMeasure.nnreal_smul _ fun e => by simpa [show (volume : Measure ModN) = ModN.mass • .count from rfl, e] using volume_unitCube
instance instIsAddHaarMeasureVolume : (volume : Measure Adele).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
instance : (volume : Measure Adele).IsNegInvariant := inferInstance
instance : NullSingletonClass (volume : Measure Adele) := inferInstanceAs (NullSingletonClass (Measure.prod volume volume))

theorem smul_eq (a : FldInt) (x : Adele) : a • x = a * x := rfl
@[simp] theorem norm_natCast (k : ℕ) : ‖(k : Adele)‖ = k := by rw [← map_natCast toAdele, norm_toAdele]; simpa using norm_algebraMap' Arch (k : ℝ)
@[simp] theorem norm_intCast (k : ℤ) : ‖(k : Adele)‖ = |(k : ℝ)| := by rw [← map_intCast toAdele, norm_toAdele]; simpa using norm_algebraMap' Arch (k : ℝ)
theorem norm_apply_le (x : Adele) (v) : ‖x.1 v‖ ≤ ‖x‖ := (x.1.norm_apply_le v).trans (norm_fst_le x)
theorem norm_le_iff (o : 1 ≤ R) : ‖x‖ ≤ R ↔ ∀ v, ‖x.1 v‖ ≤ R := by simp [norm_prod_le_iff, ArchOf.norm_le_iff, (ModN.norm_le _).trans o]
theorem snd_eq_zero (h : ‖x‖ < 1) : x.2 = 0 := not_not.1 fun n => ((norm_snd_le x).trans_lt h).ne (ModN.norm_eq n)

@[simps] def inf : Arch →ₙ+* Adele := ⟨⟨fun x => (x, 0), by simp⟩, rfl, by simp⟩
@[simp] theorem norm_inf (x) : ‖inf x‖ = ‖x‖ := by simp
theorem isOpenEmbedding_inf : IsOpenEmbedding inf := ⟨isEmbedding_prodMkLeft 0, by
  convert (isOpen_discrete {(0 : ModN)}).preimage (continuous_snd (X := Arch)); ext ⟨x, y⟩; simp [eq_comm]⟩
@[fun_prop] theorem continuous_inf : Continuous inf := isOpenEmbedding_inf.continuous

theorem volume_closedBall : ∃ c > 0, ∃ C > 0, ∀ (x : Adele), ∀ R ≥ 0, volume.real (closedBall x R) = (if R < 1 then c else C) * R ^ fldDeg := by
  have k {s : Set ModN} (n : s.Nonempty) : 0 < volume.real (closedBall (0 : Arch) 1) * volume.real s :=
    mul_pos (ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne)
      (ENNReal.toReal_pos ((isOpen_discrete s).measure_ne_zero _ n) (measure_ne_top _ _))
  refine ⟨_, k (singleton_nonempty 0), _, k univ_nonempty, fun x R p => ?_⟩
  have e : closedBall (0 : ModN) R = if R < 1 then {0} else univ := by
    ext y; by_cases z : y = 0 <;> split_ifs <;> simp [*, ModN.norm_eq]; linarith
  rw [Measure.addHaar_real_closedBall_center, ← Prod.mk_zero_zero, ← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Measure.addHaar_real_closedBall' _ _ p, finrank_arch, e]
  split_ifs <;> ring
theorem map_mul_volume (u : IsUnit x) : volume.map (x * ·) = ENNReal.ofReal (archNorm x.1)⁻¹ • volume := by
  have d : |(Algebra.lmul ℝ Arch x.1).det| = archNorm x.1 := abs_norm_eq _
  have a := Measure.map_linearMap_addHaar_eq_smul_addHaar volume (abs_ne_zero.1 (d.trans_ne ((u.map (MonoidHom.fst ..)).map archNorm).ne_zero))
  have b := AddMonoidHom.measurePreserving (μ := volume) (ν := volume) (f := AddMonoidHom.mulLeft x.2) continuous_of_discreteTopology
    (IsUnit.isUnit_iff_mulLeft_bijective.1 (u.map (MonoidHom.snd ..))).2 rfl
  rw [abs_inv, d] at a
  conv_rhs => rw [Measure.volume_eq_prod, ← Measure.prod_smul_left, ← a, ← b.2, Measure.map_prod_map _ _ (by fun_prop) b.1]
  rfl

def cell (W : ℝ) : Set Adele := {x | ∀ i, archBasis.repr x.1 i ∈ Ioc 0 W}
@[measurability] theorem measurableSet_cell : MeasurableSet (cell W) :=
  measurableSet_setOfPred.2 (.forall fun i => measurableSet_Ioc.mem.comp ((archBasis.coord i).continuous_of_finiteDimensional.measurable.comp measurable_fst))
theorem cell_mono : Monotone cell := fun _ _ l _ h i => Ioc_subset_Ioc_right l (h i)
theorem volume_cell (p : 0 ≤ W) : volume (cell W) = .ofReal (W ^ fldDeg) := by
  have a : (archBasis.map archBasis.equivFunL.toLinearEquiv).addHaar = volume := by
    rw [show archBasis.map archBasis.equivFunL.toLinearEquiv = Pi.basisFun ℝ _ by ext i j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm],
      Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
  rw [show cell W = (archBasis.equivFunL ⁻¹' univ.pi fun _ => Ioc 0 W) ×ˢ univ by ext; simp [cell], Measure.volume_eq_prod, Measure.prod_prod,
    Measure.addHaarMeasure_unique volume archBasis.parallelepiped, Measure.smul_apply, smul_eq_mul, mul_right_comm, volume_unitCube,
    ← Module.Basis.addHaar_def, ← Measure.map_apply (by fun_prop) (.univ_pi fun _ => measurableSet_Ioc), Module.Basis.map_addHaar, a]
  simp [volume_pi_pi, p]
@[simp] theorem volume_cell_one : volume (cell 1) = 1 := by simp [volume_cell]
instance : IsProbabilityMeasure (volume.restrict (cell 1)) := ⟨by simp⟩
theorem exists_cellSize : ∃ C ≥ 1, (∀ x : Arch, ‖x‖ ≤ C * ‖archBasis.equivFun x‖) ∧ ∀ x : Arch, ‖archBasis.equivFun x‖ ≤ C * ‖x‖ := by
  obtain ⟨A, p, a⟩ := archBasis.equivFunL.toContinuousLinearMap.bound
  obtain ⟨B, q, b⟩ := archBasis.equivFunL.symm.toContinuousLinearMap.bound
  refine ⟨1 + A + B, by linarith, fun x => ?_, fun x => (a x).trans (by gcongr; linarith)⟩
  grw [← show B ≤ 1 + A + B by linarith]; exact le_trans (by simp) (b (archBasis.equivFunL x))
def cellSize : ℝ := exists_cellSize.choose
theorem one_le_cellSize : 1 ≤ cellSize := exists_cellSize.choose_spec.1
theorem cellSize_pos : 0 < cellSize := one_pos.trans_le one_le_cellSize
theorem abs_repr_le (x : Adele) (i) : |archBasis.repr x.1 i| ≤ cellSize * ‖x‖ :=
  ((norm_le_pi_norm _ i).trans (exists_cellSize.choose_spec.2.2 x.1)).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) cellSize_pos.le)
theorem norm_le_of_repr (o : 1 ≤ W) (h : ∀ i, |archBasis.repr x.1 i| ≤ W) : ‖x‖ ≤ cellSize * W := max_le
  ((exists_cellSize.choose_spec.2.1 x.1).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by linarith)).2 h) cellSize_pos.le))
  ((ModN.norm_le _).trans (one_le_mul_of_one_le_of_one_le one_le_cellSize o))
theorem norm_le_of_mem_cell (o : 1 ≤ W) (h : x ∈ cell W) : ‖x‖ ≤ cellSize * W := norm_le_of_repr o fun i => (abs_of_pos (h i).1).trans_le (h i).2

def floor (x : Adele) : FldInt := intBasis.equivFun.symm fun i => ⌈archBasis.repr x.1 i⌉ - 1
theorem floor_eq_iff {a : FldInt} : floor x = a ↔ x - a ∈ cell 1 := by
  rw [floor, LinearEquiv.symm_apply_eq, funext_iff]
  refine forall_congr' fun i => ?_
  simp [sub_eq_iff_eq_add, Int.ceil_eq_iff, add_comm]
theorem sub_floor_mem (x) : x - floor x ∈ cell 1 := floor_eq_iff.1 rfl
@[simp] theorem floor_add (x) (a : FldInt) : floor (x + a) = floor x + a := floor_eq_iff.2 (by simpa using sub_floor_mem x)
theorem norm_sub_floor (x) : ‖x - floor x‖ ≤ cellSize := by simpa using norm_le_of_mem_cell le_rfl (sub_floor_mem x)
theorem measurable_floor {X : Type*} [MeasurableSpace X] (f : FldInt → X) : Measurable fun x => f (floor x) :=
  let : MeasurableSpace FldInt := ⊤
  measurable_from_top.comp (measurable_to_countable' fun a => by
    simpa [preimage, floor_eq_iff] using (measurableSet_cell (W := 1)).preimage (measurable_sub_const (toAdele a)))
theorem lintegral_eq_tsum (f : Adele → ℝ≥0∞) : ∫⁻ x, f x = ∑' a : FldInt, ∫⁻ x in cell 1, f (x + a) := by
  have e (a : FldInt) : (· - toAdele a) ⁻¹' cell 1 = floor ⁻¹' {a} := by ext; simp [floor_eq_iff]
  rw [← setLIntegral_univ, ← show ⋃ a, floor ⁻¹' {a} = univ by simp [iUnion_eq_univ_iff],
    lintegral_iUnion (fun a => e a ▸ measurable_sub_const _ measurableSet_cell) (pairwise_disjoint_fiber _)]
  refine tsum_congr fun a => ?_
  simpa [e] using (measurePreserving_sub_right volume (toAdele a)).setLIntegral_comp_preimage_emb (measurableEmbedding_subRight _) (f <| · + a) (cell 1)

def digit {k : ℕ} (j : Fin fldDeg → Fin k) : FldInt := intBasis.equivFun.symm fun i => j i
theorem digit_bijective {k : ℕ} (p : 0 < k) : Function.Bijective fun j : _ → Fin k => Ideal.Quotient.mk (.span {(k : FldInt)}) (digit j) := by
  have r (j : _ → Fin k) i : intBasis.repr (digit j) i = j i := congrFun (intBasis.equivFun.apply_symm_apply _) i
  have d (a : FldInt) : ↑k ∣ a ↔ ∀ i, ↑k ∣ intBasis.repr a i := ⟨fun ⟨b, e⟩ i => by rw [e, ← nsmul_eq_mul, map_nsmul]; simp, fun h => by
    rw [← intBasis.sum_repr a]; exact Finset.dvd_sum fun i _ => by simpa using (Int.cast_dvd_cast (α := FldInt) _ _ (h i)).mul_right _⟩
  have e (a b) : Ideal.Quotient.mk (.span {(k : FldInt)}) a = Ideal.Quotient.mk _ b ↔ ∀ i, (intBasis.repr b i : ZMod k) = intBasis.repr a i := by
    simp [Ideal.Quotient.eq, Ideal.mem_span_singleton, d, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have := NeZero.of_pos p
  refine ⟨fun j l h => funext fun i => ?_, Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨fun i => ⟨_, (intBasis.repr a i : ZMod k).val_lt⟩, by simp [e, r]⟩⟩
  simpa [r, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.ext_iff] using ((e ..).1 h i).symm
@[simp] theorem repr_digit {k : ℕ} (j : _ → Fin k) (i) : intBasis.repr (digit j) i = j i := congrFun (intBasis.equivFun.apply_symm_apply _) i
theorem norm_digit_le {k : ℕ} (j : _ → Fin k) : ‖(digit j : Adele)‖ ≤ cellSize * k :=
  norm_le_of_repr (mod_cast (j ⟨0, fldDeg_pos⟩).pos) fun i => by simp
theorem restrict_cell (k : ℕ) : volume.restrict (cell k) = ∑ j : _ → Fin k, (volume.restrict (cell 1)).map (· + (digit j : Adele)) := by
  have m (j : _ → Fin k) x : x ∈ (· - toAdele (digit j)) ⁻¹' cell 1 ↔ ∀ i, ⌈archBasis.repr x.1 i⌉₊ = j i + 1 :=
    forall_congr' fun i => by simp [Nat.ceil_eq_iff, add_comm]
  have e : cell k = ⋃ j : _ → Fin k, (· - toAdele (digit j)) ⁻¹' cell 1 := by
    ext x; simp only [mem_iUnion, m]
    refine (forall_congr' fun i => ?_).trans (Classical.skolem (p := fun i (j : Fin k) => ⌈archBasis.repr x.1 i⌉₊ = j + 1))
    rw [mem_Ioc, ← Nat.ceil_pos, ← Nat.ceil_le]
    generalize ⌈archBasis.repr x.1 i⌉₊ = n
    exact ⟨fun h => ⟨⟨n - 1, by omega⟩, by grind⟩, by grind⟩
  rw [e, Measure.restrict_iUnion (fun j l n => disjoint_left.2 fun x a b => n (funext fun i => by have := (m ..).1 a i; have := (m ..).1 b i; omega))
    fun _ => measurable_sub_const _ measurableSet_cell, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [← ((measurePreserving_add_right volume (toAdele (digit j))).restrict_preimage_emb (measurableEmbedding_addRight _) (_ ⁻¹' _)).2, preimage_preimage]

theorem finite_ball (x : Adele) (R) : (toAdele ⁻¹' closedBall x R).Finite :=
  letI : TopologicalSpace FldInt := ⊥; have : DiscreteTopology FldInt := ⟨rfl⟩
  (isClosedEmbedding_toAdele.isCompact_preimage (isCompact_closedBall x R)).finite_of_discrete
theorem volume_floor {s : Set FldInt} (f : s.Finite) : volume (floor ⁻¹' s) = s.ncard := by
  have e (a : FldInt) : floor ⁻¹' {a} = (· + -toAdele a) ⁻¹' cell 1 := by ext; simp [floor_eq_iff, sub_eq_add_neg]
  lift s to Finset FldInt using f
  rw [← sum_measure_preimage_singleton _ fun a _ => e a ▸ measurable_add_const _ measurableSet_cell]; simp [e]
theorem card_ball_mem (x R) :
    ((toAdele ⁻¹' closedBall x R).ncard : ℝ) ∈ Icc (volume.real (closedBall x (R - cellSize))) (volume.real (closedBall x (R + cellSize))) := by
  have v := volume_floor (finite_ball x R)
  have d (y : Adele) := abs_le.1 ((abs_dist_sub_le y (floor y) x).trans ((dist_eq_norm ..).trans_le (norm_sub_floor y)))
  rw [← ENNReal.toReal_natCast, ← v]
  exact ⟨measureReal_mono (fun y (h : dist _ _ ≤ _) => show dist _ _ ≤ _ by linarith [d y]) (by simp [v]),
    measureReal_mono (fun y (h : dist _ _ ≤ _) => show dist _ _ ≤ _ by linarith [d y]) measure_closedBall_lt_top.ne⟩
theorem card_ball_le : ∃ C > 0, ∀ x, ∀ R ≥ (1 : ℝ), (toAdele ⁻¹' closedBall x R).ncard ≤ C * R ^ fldDeg := by
  obtain ⟨_, -, C, p, h⟩ := volume_closedBall
  have := cellSize_pos
  refine ⟨C * (1 + cellSize) ^ fldDeg, by positivity, fun x R o => (card_ball_mem x R).2.trans ?_⟩
  rw [h _ _ (by linarith), ite_eq_right (by linarith), mul_assoc, ← mul_pow]; gcongr; nlinarith
theorem card_ball : ∃ C > 0, ∀ x, ∀ R ≥ (1 : ℝ), |(toAdele ⁻¹' closedBall x R).ncard - volume.real (closedBall x R)| ≤ C * R ^ fldDeg / R := by
  obtain ⟨c, q, C, p, h⟩ := volume_closedBall
  have := cellSize_pos
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 fldDeg_pos
  rw [e] at h ⊢
  refine ⟨C * ((cellSize + 1) * (n + 1 : ℕ) * (cellSize + 2) ^ n), by positivity, fun x R o => ?_⟩
  have k {t : ℝ} (l : |t - R| ≤ cellSize + 1) : |C * t ^ (n + 1) - C * R ^ (n + 1)| ≤ C * ((cellSize + 1) * (n + 1 : ℕ) * (cellSize + 2) ^ n) * R ^ (n + 1) / R := by
    have := abs_le.1 l
    grw [← mul_sub, abs_mul, abs_of_pos p, abs_pow_sub_pow_le, l,
      show max |t| |R| ≤ (cellSize + 2) * R by simp only [max_le_iff, abs_le]; and_intros <;> nlinarith, mul_pow]
    apply le_of_eq; rw [Nat.add_sub_cancel]; field_simp; ring
  obtain ⟨a, b⟩ := card_ball_mem x R
  rw [h _ _ (by linarith), ite_eq_right (by linarith)] at b ⊢
  refine abs_le.2 ⟨?_, by linarith [le_of_abs_le (@k (R + cellSize) (by simp [abs_of_pos this]))]⟩
  by_cases l : R - cellSize < 1
  · exact (abs_le.1 (@k 0 (abs_le.2 ⟨by linarith, by linarith⟩))).1.trans (by simp)
  · rw [h _ _ (by linarith), ite_eq_right l] at a; linarith [abs_le.1 (@k (R - cellSize) (by simp [abs_of_pos this]))]

end Adele

@[simp] theorem auxNorm_pos (c) : 0 < auxNorm c := Real.exp_pos _
@[simp] theorem auxNorm_zero : auxNorm 0 = 1 := by simp [auxNorm]
theorem auxNorm_add (c e) : auxNorm (c + e) = auxNorm c * auxNorm e := by simp [auxNorm, add_mul, Finset.sum_add_distrib, Real.exp_add]
theorem auxNorm_neg (c) : auxNorm (-c) = (auxNorm c)⁻¹ := by simp [auxNorm, Real.exp_neg]

theorem fldRoot_eq {r : ℝ} (p : 0 < r) : fldRoot r = r ^ (2 * fldDeg : ℝ)⁻¹ := (Real.rpow_def_of_pos p _).symm
theorem fldRoot_pow {r : ℝ} (p : 0 < r) : fldRoot r ^ (2 * fldDeg) = r := by
  rw [fldRoot_eq p]; exact_mod_cast Real.rpow_inv_natCast_pow p.le (mul_ne_zero two_ne_zero fldDeg_pos.ne')
theorem fldRoot_mul {r t : ℝ} (p : 0 < r) (q : 0 < t) : fldRoot (r * t) = fldRoot r * fldRoot t := by simp only [fldRoot, Real.log_mul p.ne' q.ne', add_div, Real.exp_add]
theorem fldRoot_inv (r : ℝ) : fldRoot r⁻¹ = (fldRoot r)⁻¹ := by simp only [fldRoot, Real.log_inv, neg_div, Real.exp_neg]
theorem fldRoot_le_fldRoot {r t : ℝ} (p : 0 < r) (l : r ≤ t) : fldRoot r ≤ fldRoot t := by unfold fldRoot; gcongr
theorem one_le_fldRoot {r : ℝ} (o : 1 ≤ r) : 1 ≤ fldRoot r := Real.one_le_exp (div_nonneg (Real.log_nonneg o) (by positivity))
theorem fldRoot_le_sqrt {r : ℝ} (o : 1 ≤ r) : fldRoot r ≤ √r := by
  rw [fldRoot_eq (by linarith), Real.sqrt_eq_rpow, one_div]; gcongr; simpa using fldDeg_pos.nat_succ_le
theorem tendsto_fldRoot : Tendsto fldRoot atTop atTop := Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by simpa using fldDeg_pos))

namespace Leg
variable (s w : Leg) {r : ℝ}

instance instMeasurableSpace : MeasurableSpace Leg := inferInstanceAs (MeasurableSpace LogLeg)
instance instBorelSpace : BorelSpace Leg := inferInstanceAs (BorelSpace LogLeg)
@[fun_prop] theorem measurable_log : Measurable Leg.log := measurable_id
@[fun_prop] theorem measurable_exp : Measurable Leg.exp := measurable_id

@[simp] theorem val_snd : s.val.2 = 1 := rfl
theorem isUnit_val : IsUnit s.val := .of_mul_eq_one _ s.val_mul_inv
@[simp] theorem coe_half : (s.half : ℝ) = √s := by simp [half, ← Real.exp_half, inv_mul_eq_div]
@[simp] theorem cls_half : s.half.cls = 0 := rfl
theorem norm_val_eq (v) : ‖s.val.1 v‖ = Real.exp (archLog s.log v).re := Complex.norm_exp _
theorem norm_root_eq (v) : ‖s.root.1 v‖ = Real.exp ((archLog s.log v).re / 2) := by simp [root, Complex.norm_exp, inv_mul_eq_div]
@[simp] theorem archNorm_val : archNorm s.val.1 = s * auxNorm s.cls := by
  have k i : ∑ v : InfinitePlace Fld, v.mult * (datum.logRoot i v).re = Real.log (datum.aux (some i)).asIdeal.absNorm := by
    have := archNorm_int (datum.auxGen i)
    simp only [archNorm_apply, toArch_apply, ← datum.exp_logRoot, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, intNorm,
      MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, datum.span_auxGen] at this
    simpa [mul_left_comm _ (datum.ord i : ℝ), ← Finset.mul_sum, NeZero.ne] using congrArg Real.log this
  simp only [archNorm_apply, norm_val_eq, ← Real.exp_nat_mul, ← Real.exp_sum, auxNorm, toReal, ← Real.exp_add, ← k]
  simp [archLog_apply, mul_add, Finset.sum_add_distrib, datum.trace, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_left_comm]
theorem archNorm_root : archNorm s.root.1 = √(s * auxNorm s.cls) := by
  rw [← archNorm_val, ← root_mul_self, Prod.fst_mul, map_mul, Real.sqrt_mul_self (archNorm_nonneg _)]
theorem map_mul_volume : volume.map (s.val * ·) = ENNReal.ofReal (s * auxNorm s.cls)⁻¹ • volume := by rw [Adele.map_mul_volume s.isUnit_val, archNorm_val]
@[simp] theorem archLog_real (t : ℝ) (v) : archLog (t, 0) v = (t / fldDeg : ℝ) := by simp [archLog_apply, datum.log_real]
theorem val_real (r : ℝ) (v) : (real r).val.1 v = (fldRoot r ^ 2 : ℝ) := by simp [val, ← Complex.exp_nat_mul]; ring_nf
theorem root_real (r : ℝ) (v) : (real r).root.1 v = fldRoot r := by simp [root]; ring_nf
theorem exists_val {x : Arch} (u : ∀ v, x v ≠ 0) (p : ∀ v : InfinitePlace Fld, v.IsReal → 0 ≤ (x v).re) :
    ∃ s : Leg, s.val = (x, 1) ∧ s.cls = 0 ∧ ∀ v, archLog s.log v = (x v).log :=
  ⟨.exp (LogLeg.ofMain (datum.log.symm (.of (fun v => (x v).log) fun v r => by simp [Complex.log_im, Complex.arg_eq_zero_iff, p v r, x.im_eq_zero r]))),
    by simp [val, cls, ArchOf.ext_iff, archLog_apply, Complex.exp_log, u]⟩

def skew : ℝ := Real.exp ‖archLog (0, s.log.2)‖
theorem one_le_skew : 1 ≤ s.skew := Real.one_le_exp (norm_nonneg _)
theorem skew_pos : 0 < s.skew := Real.exp_pos _
@[simp] theorem skew_real (r) : (real r).skew = 1 := by simp [skew, Prod.mk_zero_zero]
@[simp] theorem skew_one : skew 1 = 1 := by simp [skew, Prod.mk_zero_zero]
@[simp] theorem skew_inv : s⁻¹.skew = s.skew := by rw [skew, ← norm_neg, ← map_neg]; simp [skew]
theorem skew_mul_le : (s * w).skew ≤ s.skew * w.skew := by unfold skew; grw [← Real.exp_add, ← norm_add_le, ← map_add]; simp
@[fun_prop] theorem continuous_skew : Continuous skew := by unfold skew; fun_prop
theorem norm_archLog_le : ∃ C > 0, ∀ x, ‖archLog x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, p, h⟩ := datum.log.toContinuousLinearMap.bound
  refine ⟨C + ∑ i, ‖datum.logRoot i‖, by positivity, fun x => ?_⟩
  rw [add_mul, Finset.sum_mul]
  refine norm_add_le_of_le ((h _).trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (norm_fst_le x.2)) p.le)) (norm_sum_le_of_le _ fun i _ => ?_)
  grw [norm_zsmul_le, norm_le_pi_norm x.2.2, norm_snd_le, norm_snd_le, mul_comm]
theorem skew_le : ∃ C > 0, ∀ s : Leg, s.skew ≤ Real.exp (C * ‖s.log.2‖) :=
  norm_archLog_le.imp fun _ h => ⟨h.1, fun s => by simpa [skew] using h.2 (0, s.log.2)⟩
theorem abs_re_sub (v) : |(archLog s.log v).re - s.log.1 / fldDeg| ≤ ‖archLog (0, s.log.2)‖ := by
  have : archLog s.log = archLog (s.log.1, 0) + archLog (0, s.log.2) := by simp [← map_add]
  rw [this, ArchOf.add_apply, archLog_real, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (ArchOf.norm_apply_le _ v)
theorem norm_val_apply (v) : ‖s.val.1 v‖ ∈ Icc (fldRoot s ^ 2 / s.skew) (s.skew * fldRoot s ^ 2) := by
  have := abs_le.1 (s.abs_re_sub v)
  simp only [norm_val_eq, skew, fldRoot, Real.log_exp, sq, ← Real.exp_add, ← Real.exp_sub, mem_Icc, Real.exp_le_exp, div_mul_eq_div_div_swap]
  constructor <;> linarith
theorem norm_root_apply (v) : ‖s.root.1 v‖ ∈ Icc (fldRoot s / s.skew) (s.skew * fldRoot s) := by
  have := abs_le.1 (s.abs_re_sub v)
  simp only [norm_root_eq, skew, fldRoot, Real.log_exp, ← Real.exp_add, ← Real.exp_sub, mem_Icc, Real.exp_le_exp, div_mul_eq_div_div_swap]
  constructor <;> linarith
theorem norm_val_le : ‖s.val‖ ≤ s.skew * max 1 (fldRoot s ^ 2) :=
  (Adele.norm_le_iff (one_le_mul_of_one_le_of_one_le s.one_le_skew le_sup_left)).2 fun v => (s.norm_val_apply v).2.trans (by simp [s.skew_pos])
theorem norm_root_le : ‖s.root‖ ≤ s.skew * max 1 (fldRoot s) :=
  (Adele.norm_le_iff (one_le_mul_of_one_le_of_one_le s.one_le_skew le_sup_left)).2 fun v => (s.norm_root_apply v).2.trans (by simp [s.skew_pos])
theorem norm_val_le_exp : ∃ C > 0, ∀ s : Leg, ‖s.val‖ ≤ Real.exp (C * ‖s‖) ∧ ‖s.val - 1‖ ≤ Real.exp (C * ‖s‖) - 1 := by
  refine norm_archLog_le.imp fun C ⟨p, h⟩ => ⟨p, fun s => ?_⟩
  have o : 0 ≤ Real.exp (C * ‖s‖) - 1 := by simp; positivity
  suffices ‖s.val - 1‖ ≤ _ from ⟨by linarith [norm_sub_norm_le s.val 1, norm_one (α := Adele)], this⟩
  refine max_le (ArchOf.norm_le_iff.2 fun v => ?_) (by simpa using o)
  grw [norm_eq, ← h, ← ArchOf.norm_apply_le _ v]
  simpa [val] using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (archLog s.log v) 1

theorem unit_add (k l) : unit (k + l) = unit k * unit l := by ext <;> simp [unit, mul_add]
@[simp] theorem unit_zero : unit 0 = 1 := by ext <;> simp [unit]
theorem unit_neg (k) : unit (-k) = (unit k)⁻¹ := by ext <;> simp [unit]
theorem _root_.RankTwoForms.rayClass_eq_iff {c e : Cls} : rayClass c = rayClass e ↔ ∀ i, ↑(datum.ord i) ∣ e i - c i :=
  funext_iff.trans (forall_congr' fun _ => ZMod.intCast_eq_intCast_iff_dvd_sub ..)
@[simp] theorem position_unit_log (k) : posn (unit k).log = 0 := by
  ext <;> simp [unit]
  rw [← map_zero rayClass, rayClass_eq_iff]; simp
theorem position_log_eq_iff {s w : Leg} : posn s.log = posn w.log ↔ ∃ k, s * unit k = w := by
  refine ⟨fun e => ?_, fun ⟨k, e⟩ => by rw [← e, log_mul, map_add, position_unit_log, add_zero]⟩
  choose k h using fun i => (AddCircle.coe_eq_zero_iff 1 (x := w.log.2.1 i - s.log.2.1 i)).1 (sub_eq_zero.2 (congrArg (·.2.1 i) e.symm))
  choose l m using rayClass_eq_iff.1 (congrArg (·.2.2) e)
  exact ⟨(k, l), ext (Prod.ext ((add_zero _).trans (congrArg (·.1) e))
    (Prod.ext (funext fun i => by simpa [unit, eq_sub_iff_add_eq'] using h i) (funext fun i => by simp [unit, ← m])))⟩
def maxTurn : ℝ := max 1 ‖fun i => (datum.ord i : ℝ)‖
theorem one_le_maxTurn : 1 ≤ maxTurn := le_sup_left
theorem norm_lift_fst_le (z : Posn) : ‖z.lift.2.1‖ ≤ 2⁻¹ := (pi_norm_le_iff_of_nonneg (by simp)).2 fun i =>
  have h := (AddCircle.equivIco 1 (-2⁻¹ : ℝ) (z.2.1 i)).2
  abs_le.2 ⟨h.1, h.2.le.trans (by norm_num)⟩
theorem norm_lift_le (z : Posn) : ‖z.lift.2‖ ≤ maxTurn := max_le_max ((norm_lift_fst_le z).trans (by norm_num)) <|
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans (by simpa [RayClass.lift, -ZMod.natCast_val] using ZMod.val_le _) (norm_le_pi_norm _ i)
theorem exists_balanced : ∃ k, ‖(s * unit k).log.2‖ ≤ maxTurn :=
  (position_log_eq_iff (w := .exp (posn s.log).lift)).1 (position_lift _).symm |>.imp fun _ e => by rw [e]; apply norm_lift_le
theorem exists_balanced_fst : ∃ k, ‖(s * unit (k, 0)).log.2.1‖ ≤ 2⁻¹ :=
  ⟨fun i => -round (s.log.2.1 i), (pi_norm_le_iff_of_nonneg (by simp)).2 fun i => by simpa [unit, sub_eq_add_neg] using abs_sub_round (s.log.2.1 i)⟩
@[simp] theorem cls_unit_zero (k) : (unit (k, 0)).cls = 0 := funext fun _ => mul_zero _
theorem exists_maxSkew : ∃ C ≥ 1, ∀ s : Leg, ‖s.log.2‖ ≤ maxTurn → s.skew ≤ C :=
  let ⟨C, p, h⟩ := skew_le; ⟨_, Real.one_le_exp (mul_nonneg p.le (zero_le_one.trans one_le_maxTurn)), fun s l => by grw [h, l]⟩
def maxSkew : ℝ := exists_maxSkew.choose
theorem one_le_maxSkew : 1 ≤ maxSkew := exists_maxSkew.choose_spec.1
theorem skew_le_maxSkew {s : Leg} (h : ‖s.log.2‖ ≤ maxTurn) : s.skew ≤ maxSkew := exists_maxSkew.choose_spec.2 s h

end Leg

@[fun_prop] theorem Posn.measurable_lift : Measurable Posn.lift := measurable_fst.prodMk <|
  (measurable_pi_iff.2 fun i => by exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) (-2⁻¹)).measurable.comp (measurable_snd.fst.eval (a := i)))).prodMk
    ((measurable_of_finite RayClass.lift).comp measurable_snd.snd)
theorem exists_balanced_arch {x : Arch} (n : ∀ v, x v ≠ 0) : ∃ k, ∀ v,
    ‖(Leg.unit (k, 0)).val.1 v * x v‖ ∈ Icc (fldRoot (archNorm x) ^ 2 / Leg.maxSkew) (Leg.maxSkew * fldRoot (archNorm x) ^ 2) := by
  obtain ⟨s, e, z, -⟩ := Leg.exists_val (x := .ofReal (‖x ·‖)) (by simpa) (by simp)
  refine s.exists_balanced_fst.imp fun k b v => ?_
  have l : (s * .unit (k, 0)).skew ≤ _ := Leg.skew_le_maxSkew (max_le_max (b.trans (by norm_num)) (by simp [z]))
  have a : archNorm x = s := by simpa [e, z, archNorm_apply] using s.archNorm_val
  have := (s * .unit (k, 0)).skew_pos
  obtain ⟨c, d⟩ := (s * .unit (k, 0)).norm_val_apply v
  grw [l] at c d
  simpa [a, Leg.val_mul, e, mul_comm] using And.intro c d
theorem exists_balanced (a : FldInt) : ∃ u : FldIntˣ, toModN u = 1 ∧ ‖((u * a : FldInt) : Adele)‖ ≤ Leg.maxSkew * fldRoot (intNorm a) ^ 2 := by
  obtain rfl | n := eq_or_ne a 0
  · exact ⟨1, by simp, by have := Leg.one_le_maxSkew; simp; positivity⟩
  obtain ⟨k, b⟩ := exists_balanced_arch (x := toArch a) fun v => by simpa [toArch_apply]
  obtain ⟨u, h⟩ := Leg.exists_unit k
  refine ⟨u, (congrArg Prod.snd h).symm, ?_⟩
  rw [norm_toAdele, ArchOf.norm_le_iff]
  exact fun v => by simpa [archNorm_int, h] using (b v).2

end RankTwoForms
