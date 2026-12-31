import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Variation
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open Filter Topology MeasureTheory Set
variable {Z : Flow} {ξ : ℕ → ℝ} {f g φ : Z → ℝ} {a B : ℝ} {X : Type*} {l : Filter X} {z : X → Z}

variable (Z) in
def generic : Filter Z := .comk (fun S => Tendsto (fun ξ => volume.restrict (unitBand Z ξ) S) atTop (𝓝 0)) (by simp)
  (fun _ t _ s => tendsto_nhds_bot_mono' t fun _ => measure_mono s)
  fun _ t _ t' => tendsto_nhds_bot_mono' (by simpa using t.add t') fun _ => measure_union_le ..

theorem generic_le : generic Z ≤ comap Z.pos atTop := tendsto_iff_comap.1 <| tendsto_atTop.2 fun a => mem_comk.2 <|
  tendsto_const_nhds.congr' <| (eventually_ge_atTop a).mono fun ξ l =>
    (ae_iff.1 (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun _ m => l.trans m.1)).symm

theorem tendsto_generic (b : BddReal f) (t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |f z - a|) atTop (𝓝 0)) : Tendsto f (generic Z) (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε e => mem_comk.2 ?_
  rw [← ENNReal.tendsto_toReal_zero_iff]
  refine squeeze_zero (by simp) (fun ξ => ?_) (by simpa using t.div_const ε)
  simpa only [le_div_iff₀' e, compl_ofPred, not_lt] using! mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (unitBand Z ξ))
    (.of_forall fun _ => abs_nonneg _) (b.sub (.const a)).abs.integrable ε

def point (ξ : ℕ → ℝ) (x : ℕ × Z) : Z := x.2 * Z.real (ξ x.1)

variable (Z) in
def along (ξ : ℕ → ℝ) : Filter (ℕ × Z) := atTop ×ˢ 𝓝 1 ⊓ comap (point ξ) (generic Z)

theorem tendsto_point : Tendsto (point ξ) (along Z ξ) (generic Z) := tendsto_iff_comap.2 inf_le_right
theorem tendsto_index : Tendsto Prod.fst (along Z ξ) atTop := tendsto_fst.mono_left inf_le_left

theorem neBot_along (r : Tendsto ξ atTop atTop) : (along Z ξ).NeBot := by
  refine inf_neBot_iff.2 fun s h s' ⟨S, g, sub⟩ => ?_
  obtain ⟨I, i, U, u, sub'⟩ := mem_prod_iff.1 h
  have p : 0 < volume (interior U ∩ Z.pos ⁻¹' Ioo 0 1) := by
    obtain ⟨t, m, k⟩ := ((((Z.continuous_real.tendsto' 0 1 Z.real_zero).eventually_mem (interior_mem_nhds.2 u)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
    exact (isOpen_interior.inter (isOpen_Ioo.preimage Z.continuous_pos)).measure_pos _ ⟨_, m, by simpa using k⟩
  obtain ⟨n, l, m⟩ := ((r.eventually ((mem_comk.1 g).eventually_lt_const p)).and i).exists
  by_contra e
  rw [Measure.restrict_apply' (band_measurableSet ..), ← measure_preimage_mul_right _ (Z.real (ξ n))] at l
  exact l.not_ge (measure_mono fun w ⟨a, b, c⟩ => ⟨fun k => e ⟨(n, w), sub' ⟨m, interior_subset a⟩, sub k⟩,
    by simp only [unitBand, mem_preimage, Z.pos_mul, Z.pos_real]; constructor <;> linarith⟩)

variable (Z) in
def vol (B : ℝ) : Measure Z := volume.restrict {ζ | |Z.pos ζ| ≤ B}

instance : IsFiniteMeasure (vol Z B) := isFiniteMeasure_restrict.2 (isCompact_within Z B).measure_ne_top

def cut (B : ℝ) (g : Z → ℝ) : Z → ℝ := {ζ | |Z.pos ζ| ≤ B}.indicator g

theorem within_cut (m : Measurable g) (b : IsLocallyBounded g) (B) : Within B (cut B g) := ⟨m.indicator (isCompact_within Z B).measurableSet,
  fun B => (b B).imp fun _ h ζ l => (norm_indicator_le_norm_self ..).trans (h ζ l), fun l => by simp [cut, l.not_ge]⟩

theorem of_bddReal (b : BddReal g) : IsLocallyBounded g := fun _ => b.2.imp fun _ h ζ _ => h ζ

theorem Within.confined (h : Within B g) : Confined g := ⟨⟨h.1, h.exists_le⟩, B, fun _ n => not_lt.1 (mt h.zero n)⟩

theorem integral_vol (g : Z → ℝ) : ∫ ζ, g ζ ∂vol Z B = ∫ ζ, cut B g ζ := (integral_indicator (isCompact_within Z B).measurableSet).symm

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

theorem ae_cut (B z) : ∀ᵐ ω ∂near D B (Z.pos z), ∀ g, cut B g (T.θ ω * z⁻¹) = g (T.θ ω * z⁻¹) :=
  ae_near.2 (.of_forall fun ω m g => indicator_of_mem (by rwa [mem_ofPred, pos_div]) g)

theorem integral_near (g : Z → ℝ) (z) : ∫ ω, g (T.θ ω * z⁻¹) ∂near D B (Z.pos z) = T.total (cut B g) z := by
  rw [near, ← integral_indicator (measurableSet_le (by fun_prop) (by fun_prop))]
  simp only [Frobenius.total, cut, indicator, mem_ofPred, pos_div]

variable [Averaging L]

theorem tendsto_total (h : Confined g) : Tendsto (T.total g) (generic Z) (𝓝 (∫ ζ, g ζ)) :=
  tendsto_generic (T.bddReal_total h measurable_id) (T.tendsto_mean_total h)

theorem spreads (t : Tendsto z l (generic Z)) (B) : Spreads l (fun x => near D B (Z.pos (z x))) (fun x ω => T.θ ω * (z x)⁻¹) (vol Z B) where
  measurable _ := T.measurable_θ.mul_const _
  tendsto g b := by simpa only [integral_near, integral_vol] using! (tendsto_total T (within_cut b.1 (of_bddReal b) B).confined).comp t
  cut δ d := by
    refine ⟨fun ζ => ⌊max (-|B|) (min |B| (Z.pos ζ)) / δ⌋, .Icc ⌊-|B| / δ⌋ ⌊|B| / δ⌋, Measurable.floor (by fun_prop),
      fun ζ => Finset.mem_Icc.2 ⟨Int.floor_mono (by gcongr; simp), Int.floor_mono (by gcongr; simp)⟩, fun j => ENNReal.toReal_le_of_le_ofReal d.le ?_⟩
    rw [vol, Measure.restrict_apply' (isCompact_within Z B).measurableSet]
    refine le_of_le_of_eq (measure_mono ?_) ((Z.volume_setOf_pos_mem_Ico (j * δ) ((j + 1) * δ)).trans (by congr 1; ring))
    rintro ζ ⟨e : _ = j, m : _ ≤ B⟩
    simpa [abs_le.1 (m.trans (le_abs_self B)), Int.floor_eq_iff, le_div_iff₀ d, div_lt_iff₀ d] using e

theorem eventually_close {δ} (d : 0 < δ) : ∀ᶠ x in along Z ξ, dist x.2 1 < δ := Metric.tendsto_nhds.1 (tendsto_snd.mono_left inf_le_left) δ d

theorem eventually_pos : ∀ᶠ x in along Z ξ, |Z.pos x.2| ≤ 1 :=
  (eventually_close one_pos).mono fun x l => by simpa using (Z.abs_pos_sub_le x.2 1).trans l.le

variable {T}

omit [Averaging L] in
theorem near_along {ψ} (h : T.HasMean ξ ψ φ) (B) : ∃ C, ∀ᶠ x in along Z ξ, ∀ᵐ ω ∂near D B (Z.pos (point ξ x)), |ψ x.1 (T.θ ω)| ≤ C :=
  (h.near (B + 1)).imp fun C b => by
    filter_upwards [tendsto_index.eventually b, eventually_pos] with x b one
    exact ae_near.2 ((ae_near.1 b).mono fun ω k m => k (by rw [point, Z.pos_mul] at m; grind))

theorem tendsto_along {ψ} (h : T.HasMean ξ ψ φ) (w : Within B g) :
    Tendsto (fun x => ∫ ω, ψ x.1 (T.θ ω) * g (T.θ ω * (point ξ x)⁻¹) ∂weights D) (along Z ξ) (𝓝 (∫ ζ, φ ζ * g ζ)) := by
  refine w.tendsto_mul T (ψ := fun x : ℕ × Z => ψ x.1) (fun _ => h.2 _) (near_along h _).choose_spec h.4 h.5 (fun f c w => ?_)
    fun _ _ w => (tendsto_total T w.confined).comp tendsto_point
  obtain ⟨C, b⟩ := h.near (B + 2)
  obtain ⟨K, mass⟩ := near_le T (B + 2)
  refine tendsto_of_abs (|C| * K + 1) fun ε e => ?_
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 (w.compact.uniformContinuous_of_continuous c) ε e
  filter_upwards [tendsto_index.eventually b, eventually_pos, eventually_close d, (h.1.comp tendsto_index).eventually mass,
    Metric.tendsto_nhds.1 ((h.6 f c w.compact).comp tendsto_index) ε e] with x b one close mass h₁
  have w₁ := w.mono (B' := B + 2) (by linarith)
  have w₂ : Within (B + 2) fun ζ => f (ζ * x.2⁻¹) := ⟨by fun_prop, locallyBounded (by fun_prop), fun m => w.zero (by rw [Z.pos_mul, Z.pos_inv]; grind)⟩
  have h₂ := norm_integral_le_of_norm_le_const (C := |C| * ε)
    (f := fun ω => ψ x.1 (T.θ ω) * (f (T.θ ω * (Z.real (ξ x.1))⁻¹ * x.2⁻¹) - f (T.θ ω * (Z.real (ξ x.1))⁻¹))) <| b.mono fun ω b =>
      norm_mul_le_of_le (b.trans (le_abs_self C)) (u (by rwa [← dist_inv_inv, inv_one, ← dist_mul_left (T.θ ω * (Z.real (ξ x.1))⁻¹), mul_one] at close)).le
  rw [← (w₂.sub w₁).integral_eq T] at h₂
  simp only [mul_sub, Function.comp, Real.dist_eq] at h₁ h₂ mass
  grw [integral_sub (w₂.integrable_mul T (h.2 _) b) (w₁.integrable_mul T (h.2 _) b), Z.pos_real, mass, Real.norm_eq_abs] at h₂
  simp only [point, mul_inv_rev, ← mul_assoc]
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith [abs_lt.1 h₁]

theorem tendsto_types {t : ℕ} {k : Z → Fin t} {ψ : Fin t → ℕ → Z → ℝ} {φ : Fin t → Z → ℝ} (m : Measurable k) (h : ∀ i, T.HasMean ξ (ψ i) (φ i))
    (b : BddReal g) : Tendsto (fun x => ∫ ω, g (T.θ ω * (point ξ x)⁻¹) * ψ (k (T.θ ω * (point ξ x)⁻¹)) x.1 (T.θ ω) ∂near D B (Z.pos (point ξ x)))
      (along Z ξ) (𝓝 (∫ ζ, g ζ * cut B (fun ζ => φ (k ζ) ζ) ζ ∂vol Z B)) := by
  have b' (i) := b.indicator (m (.singleton i))
  have w (i) := within_cut (b' i).1 (of_bddReal (b' i)) B
  have sum (a : Fin t → ℝ) (ζ) : ∑ i, a i * cut B ((k ⁻¹' {i}).indicator g) ζ = a (k ζ) * cut B g ζ := by
    by_cases n : |Z.pos ζ| ≤ B <;> simp [cut, indicator, n]
  have := tendsto_finsetSum .univ fun i _ => tendsto_along (h i) (w i)
  rw [← integral_finsetSum _ fun i _ => ((w i).mul (h i).4 (h i).5).integrable] at this
  convert this.congr' ?_ using 2
  · simp only [sum, integral_vol]
    congr with ζ
    by_cases n : |Z.pos ζ| ≤ B <;> simp [cut, n, mul_comm]
  filter_upwards [eventually_all.2 fun i => (near_along (h i) B).choose_spec] with x l
  rw [← integral_finsetSum _ fun i _ => (w i).integrable_mul T ((h i).2 _) (l i)]
  simp only [sum, (within_cut b.1 (of_bddReal b) B).integral_eq]
  exact integral_congr_ae ((ae_cut T B _).mono fun ω e => by simp only [e, mul_comm])

end GaussianFoundations.SlidingFunctions.Means
