import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Ideles

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Set NumberField.mixedEmbedding
open Maass.Legs (Pattern)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} {L : Lin} [World L] {δ ε M : ℝ} {d : ℕ}

theorem exists_below {P : Pattern L (Fin d → ℝ)} (b : Balanced P δ) (e : 0 < ε) : ∃ (I : Finset (L.Sub Unit)) (φ : L.Sub Unit → (Fin d → ℝ) → ℝ),
    (∀ Y ∈ I, rk Y = 1 / 2 ∧ Y ∈ range P ∧ Continuous (φ Y) ∧ HasCompactSupport (φ Y) ∧ ∀ u, φ Y u ∈ Icc 0 1 ∧ (φ Y u ≠ 0 → P u = Y)) ∧
    ∀ h : L.Sub Unit → ℝ, (∀ Y, h Y ∈ Icc 0 1) → (∫ u in unitCube d, h (P u)) - ε ≤ ∑ Y ∈ I, (∫ u, φ Y u) * h Y := by
  let I := P.finite.toFinset.filter (rk · = 1 / 2)
  let ν := volume.restrict (unitCube d)
  let O (Y) := interior {u | P u = Y}
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (I.card : ℝ)
  have (Y : L.Sub Unit) : ∃ φ : (Fin d → ℝ) → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ u, φ u ∈ Icc 0 1 ∧ (φ u ≠ 0 → P u = Y)) ∧ ν.real (O Y) ≤ (∫ u, φ u) + η := by
    obtain ⟨K, s, k, l⟩ := (isOpen_interior (s := {u | P u = Y})).measurableSet.exists_isCompact_lt_add (μ := ν) (MeasureTheory.measure_ne_top (volume.restrict (unitCube d)) (O Y)) (ENNReal.ofReal_pos.2 p).ne'
    obtain ⟨φ, one, zero, c, r⟩ := exists_continuous_one_zero_of_isCompact k isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 s)
    refine ⟨φ, φ.continuous, c, fun u => ⟨r u, fun n => interior_subset (s := {u | P u = Y}) (not_not.1 (mt (zero ·) n))⟩, ?_⟩
    have i : 0 ≤ ∫ u, φ u := integral_nonneg fun u => (r u).1
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) (l.le.trans ?_)
    rw [ENNReal.ofReal_add i p.le]; gcongr
    exact (Measure.restrict_apply_le ..).trans ((φ.continuous.integrable_of_hasCompactSupport c).measure_le_integral (.of_forall fun u => (r u).1) fun _ m => (one m).ge)
  choose φ c k r l using this
  refine ⟨I, φ, fun Y m => ⟨(Finset.mem_filter.1 m).2, by simpa using (Finset.mem_filter.1 m).1, c Y, k Y, r Y⟩, fun h r => ?_⟩
  have : ∫ u, h (P u) ∂ν = ∫ u, ∑ Y ∈ I, (O Y).indicator (fun _ => h Y) u ∂ν := integral_congr_ae <| by
    filter_upwards [ae_restrict_of_ae P.steady, ae_restrict_mem measurableSet_unitCube] with u s m
    rw [Finset.sum_eq_single_of_mem (P u) (by simp [I, b.rk_eq u m]) fun Y _ n => indicator_of_notMem (fun m => n (Eq.symm (interior_subset (s := {u | P u = Y}) m))) _,
      indicator_of_mem (mem_interior_iff_mem_nhds.2 s)]
  rw [this, integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_interior]
  grw [Finset.sum_le_sum (g := fun Y => (∫ u, φ Y u) * h Y + η) fun Y _ => ?_]
  · simp [Finset.sum_add_distrib, small.le]
  · rw [integral_indicator_const _ measurableSet_interior, smul_eq_mul]; nlinarith [l Y, (r Y).1, (r Y).2]

section
variable (𝔩) (g : mixedSpace F ≃L[ℝ] Fin d → ℝ)

variable {𝔩} in
def re : Away 𝔩 →+ Fin d → ℝ := .mk' (fun v => g (Away.inf v)) (by simp)

@[fun_prop] theorem continuous_re : Continuous (re (𝔩 := 𝔩) g) := g.continuous.comp Away.continuous_inf

@[simp] theorem re_realAddr (x) : re g (realAddr 𝔩 x) = g x := congrArg g (inf_realAddr x)

def height : ℝ := volume.real (re g ⁻¹' unitCube d ∩ (Line.integral 𝔩 : Set (Away 𝔩)))

theorem isCompact_strip {K} (k : IsCompact K) : IsCompact (re g ⁻¹' K ∩ (Line.integral 𝔩 : Set (Away 𝔩))) :=
  isCompact_integral (g.toHomeomorph.isCompact_preimage.2 k)

theorem map_re : 0 < height 𝔩 g ∧ (volume.restrict (Line.integral 𝔩 : Set (Away 𝔩))).map (re g) = (height 𝔩 g).toNNReal • volume := by
  set ν := (volume.restrict (Line.integral 𝔩 : Set (Away 𝔩))).map (re g)
  have e {K} (m : MeasurableSet K) : ν K = volume (re g ⁻¹' K ∩ (Line.integral 𝔩 : Set (Away 𝔩))) := by
    rw [Measure.map_apply (continuous_re 𝔩 g).measurable m, Measure.restrict_apply' isOpen_integral.measurableSet]
  have : ν.IsAddHaarMeasure :=
    { lt_top_of_isCompact _ k := e k.measurableSet ▸ (isCompact_strip 𝔩 g k).measure_lt_top
      open_pos := fun O o ⟨x, m⟩ => e o.measurableSet ▸ ((o.preimage (continuous_re 𝔩 g)).inter isOpen_integral).measure_ne_zero _ ⟨realAddr 𝔩 (g.symm x), by simpa, realAddr_mem _⟩
      map_add_left_eq_self x := Measure.ext fun K m => by
        rw [Measure.map_apply (measurable_const_add x) m, e (measurable_const_add x m), e m, ← measure_preimage_add _ (realAddr 𝔩 (g.symm x)) (re g ⁻¹' K ∩ _)]
        congr 1; ext v; simp [(Line.integral 𝔩).add_mem_cancel_left (realAddr_mem _)] }
  have h := ν.isAddLeftInvariant_eq_smul volume
  have : height 𝔩 g = ν.addHaarScalarFactor volume := by
    rw [height, Measure.real, ← e measurableSet_unitCube]; conv_lhs => rw [h]
    simp
  rw [this, Real.toNNReal_coe]
  exact ⟨Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure .., h⟩

theorem exists_div {φ : (Fin d → ℝ) → ℝ} (n : ∀ u, 0 ≤ φ u) (c : Continuous φ) (k : HasCompactSupport φ) :
    ∃ D : Div 𝔩, (∀ v, D v = if v ∈ Line.integral 𝔩 then φ (re g v) else 0) ∧ D.mass = height 𝔩 g * ∫ u, φ u := by
  refine ⟨divisor ((Line.integral 𝔩 : Set (Away 𝔩)).indicator fun v => φ (re g v)) (indicator_nonneg fun _ _ => n _)
    (IsClopen.continuous_indicator ⟨(Line.integral 𝔩).isClosed_of_isOpen isOpen_integral, isOpen_integral⟩ (by fun_prop))
    (.intro (isCompact_strip 𝔩 g k) fun v h => indicator_apply_eq_zero.2 fun m => image_eq_zero_of_notMem_tsupport fun t => h ⟨t, m⟩), fun _ => by simp [indicator], ?_⟩
  rw [mass_div, coe_divisor, integral_indicator isOpen_integral.measurableSet, ← integral_map (continuous_re 𝔩 g).aemeasurable c.aestronglyMeasurable, (map_re 𝔩 g).2]
  simp [NNReal.smul_def, (map_re 𝔩 g).1.le]

end

structure Marking (μ : Away 𝔩 → L.Sub Unit) (M δ : ℝ) : Prop where
  pos : 0 < M
  neutral (v) : Neutral (μ v)
  rk_eq {v} : μ v ≠ ⊤ → rk (μ v) = 1 / 2
  outer : ∀ ε > 0, ∃ D : Div 𝔩, D.mass ≤ M * (1 + ε) ∧ ∀ v, μ v ≠ ⊤ → 1 ≤ D v
  inner : ∀ ε > 0, ∃ (I : Finset (L.Sub Unit)) (D : L.Sub Unit → Div 𝔩), (∀ Y ∈ I, Y ≠ ⊤ ∧ Y ∈ range μ ∧ ∀ v, D Y v ≤ 1 ∧ (D Y v ≠ 0 → μ v = Y)) ∧
    M * (1 - ε) ≤ ∑ Y ∈ I, (D Y).mass ∧ ∀ {Ω : Lin} [Tensor Ω] (j : PartialFieldEmb (Integers.constants L) Ω) (Z), M * (rk Z / 2 - δ - ε) ≤ ∑ Y ∈ I, (D Y).mass * exc Z (j Y)

theorem le_integral_excess {P : Pattern L (Fin d → ℝ)} (b : Balanced P δ) {Ω : Lin} [Tensor Ω] (j : PartialFieldEmb (Integers.constants L) Ω) (Z) :
    rk Z / 2 - δ ≤ ∫ u in unitCube d, exc Z (j (P u)) := by
  have i : IntegrableOn (fun u => rk (Z ⊓ j (P u))) (unitCube d) := by
    refine Integrable.of_bound (.restrict ?_) 1 (.of_forall fun _ => by simpa [abs_of_nonneg] using rk_le_one _)
    rw [← Measure.restrict_eq_self_of_ae_mem (s := {u | ContinuousAt (fun u => rk (Z ⊓ j (P u))) u})
      (P.steady.mono fun u h => (EventuallyEq.fun_comp h fun Y => rk (Z ⊓ j Y)).continuousAt)]
    exact (continuousOn_of_forall_continuousAt fun _ => id).aestronglyMeasurable (measurableSet_of_continuousAt _)
  simp only [excess_eq_rank_sub_rank_inf₂]
  rw [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul]
  linarith [b.le_of_mem j.toPartialRankEmbedding Z P.neutral]

theorem marking (g : mixedSpace F ≃L[ℝ] Fin d → ℝ) {P : Pattern L (Fin d → ℝ)} (b : Balanced P δ) :
    Marking (fun v => if v ∈ Line.integral 𝔩 then P (re g v) else ⊤) (height 𝔩 g) δ := by
  have p := (map_re 𝔩 g).1
  have mem {v} (h : (if v ∈ Line.integral 𝔩 then P (re g v) else ⊤) ≠ ⊤) : v ∈ Line.integral 𝔩 ∧ re g v ∈ (unitCube d) := by have := b.eq_top (re g v); grind
  refine ⟨p, fun v => by split; exacts [P.neutral _, Class.top _], fun h => by simpa only [(mem h).1, ite_true] using b.rk_eq _ (mem h).2, fun ε e => ?_, fun ε e => ?_⟩
  · have : volume (Icc (0 : Fin d → ℝ) 1) < .ofReal (1 + ε) := by simpa [Real.volume_Icc_pi]
    simp only [isCompact_Icc.measure_eq_biInf_integral_hasCompactSupport, iInf_lt_iff] at this
    obtain ⟨φ, c, k, one, n, l⟩ := this
    obtain ⟨D, q, m⟩ := exists_div 𝔩 g n c k
    exact ⟨D, by grw [m, (ENNReal.ofReal_lt_ofReal_iff'.1 l).1], fun v h => by simp [q, (mem h).1, one (unitCube_subset (mem h).2)]⟩
  obtain ⟨I, φ, h, sum⟩ := exists_below b e
  choose half mem c k r using h
  choose! D q m using fun Y i => exists_div 𝔩 g (fun u => (r Y i u).1.1) (c Y i) (k Y i)
  have key (h : L.Sub Unit → ℝ) (r : ∀ Y, h Y ∈ Icc 0 1) : height 𝔩 g * ((∫ u in unitCube d, h (P u)) - ε) ≤ ∑ Y ∈ I, (D Y).mass * h Y := by
    grw [sum h r, Finset.mul_sum]; exact Finset.sum_le_sum fun Y i => by rw [m Y i, mul_assoc]
  refine ⟨I, D, fun Y i => ⟨fun t => by simpa [t] using half Y i, ?_, fun v => ?_⟩, by simpa [-measureReal_restrict_apply] using key 1 (by simp), fun j Z => ?_⟩
  · obtain ⟨u, rfl⟩ := mem Y i; exact ⟨realAddr 𝔩 (g.symm u), by simp [realAddr_mem]⟩
  · rw [q Y i]; split; exacts [(r Y i _).imp_left (·.2), by simp]
  · grw [le_integral_excess b j Z]; exact key (fun Y => exc Z (j Y)) fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_one _)⟩

end SteinbergRankThree.Line.Theta
