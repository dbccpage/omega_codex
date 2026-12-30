import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.LatticeGroup

noncomputable section
namespace SteinbergRankThree.Constants.Images
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf Filter Topology MeasureTheory Set

theorem exists_mean {α : Type} {m m₀ : MeasurableSpace α} {μ : Measure α} (le : m ≤ m₀) {e g : α → ℝ} (ie : Integrable e μ) (ig : Integrable g μ)
    (pe : ∀ v, 0 ≤ e v) (pg : ∀ v, 0 ≤ g v) (h : ∀ᵐ v ∂μ, 0 < e v → 0 < g v) :
    ∃ ψ : α → ℝ, Measurable[m] ψ ∧ (∀ v, 0 ≤ ψ v) ∧ ∀ s, Measurable[m] s → ∫ v, ψ v * g v * s v ∂μ = ∫ v, e v * s v ∂μ := by
  let ν (f : α → ℝ) := (μ.withDensity fun v => .ofReal (f v)).trim le
  have key {f s : α → ℝ} (i : Integrable f μ) (p : ∀ v, 0 ≤ f v) (k : Measurable[m] s) : ∫ v, s v ∂ν f = ∫ v, f v * s v ∂μ := by
    rw [← integral_trim le k.stronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀ i.aemeasurable.ennreal_ofReal (by simp)]; simp [p]
  have := isFiniteMeasure_withDensity_ofReal ie.2
  have := isFiniteMeasure_withDensity_ofReal ig.2
  have ac : ν e ≪ ν g := .trim (fun S z => by
    rw [withDensity_apply_eq_zero' (by fun_prop)] at z ⊢
    rw [measure_eq_zero_iff_ae_notMem] at z ⊢
    filter_upwards [h, z] with v h z k using z ⟨by simpa using h (by simpa using k.1), k.2⟩) le
  have k := (Measure.measurable_rnDeriv (ν e) (ν g)).ennreal_toReal
  refine ⟨_, k, by simp, fun s l => ?_⟩
  rw [← key ie pe l, ← integral_toReal_rnDeriv_mul ac, key ig pg (k.fun_mul l)]; simp [mul_assoc, mul_left_comm]

variable {L : Lin} [World L] [Sheaves L] [Places L] {M : SubField L} {J K : L.Place → ℝ} {I : L.Sheaf Unit} {T : Set L.Place}

theorem tangent (j : Integrable J) (k : Integrable K) (m : Measurable J) (p : ∀ v, 0 ≤ J v) (q : ∀ v, 0 ≤ K v) :
    (∫ v, K v * (1 - tail I v (J v))) - ∫ v, J v * (1 - tail I v (J v)) ≤ lenMod K I - lenMod J I := by
  have i {f : L.Place → ℝ} (h : Integrable f) : Integrable fun v => f v * (1 - tail I v (J v)) :=
    h.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun v => by simp [abs_of_nonneg])
  rw [← integral_sub (i k) (i j), lenMod, lenMod, ← integral_sub (integrable_lenTo I k) (integrable_lenTo I j)]
  refine integral_mono ((i k).sub (i j)) ((integrable_lenTo I k).sub (integrable_lenTo I j)) fun v => ?_
  obtain l | l := le_total (J v) (K v)
  · have := le_lenTo_sub I v (p v) l; simp only [Nat.card_unique, Nat.cast_one] at this; linarith
  · have := lenTo_sub_le I v (q v) l; simp only [Nat.card_unique, Nat.cast_one] at this; linarith

theorem discrepancy {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (j : Integrable J) (k : Integrable K) (p : ∀ v, 0 ≤ J v) (l : ∀ᵐ v, J v ≤ K v) :
    ((∫ v, K v) - ∫ v, J v) * ((rk X + rk Y) / 2) ≤ lenMod K (sheaf X ⊔ sheaf Y) - lenMod J (sheaf X ⊔ sheaf Y) := by
  rw [← integral_sub k j, ← integral_mul_const, lenMod, lenMod, ← integral_sub (integrable_lenTo _ k) (integrable_lenTo _ j)]
  refine integral_mono_ae ((k.sub j).mul_const _) ((integrable_lenTo _ k).sub (integrable_lenTo _ j)) (l.mono fun v l => ?_)
  refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 l)).trans (le_lenTo_sub _ v (p v) l)
  linarith [tail_le_share (sheaf X ⊔ sheaf Y) v (J v), share_sup v x y, @dist_nonneg _ _ (val v X) (val v Y)]

theorem Divisible.exists_image {V : L.Div} (h : Divisible M T) (m : MeasurableSet[sets M] T) (p : 0 ≤ V) (half : 1 / 2 ≤ ∫ v in T, order V v) :
    ∃ J, (∀ v ∉ T, J v = 0) ∧ IsImage M V J := by
  obtain ⟨g, sg, mg, pg, -, pos⟩ := h 1 one_pos
  have mass : 0 < ∫ v in T, order V v := by linarith
  let e v := T.indicator (order V) v / ∫ v in T, order V v
  have ie : Integrable e := ((integrable_order V).indicator m.1).div_const _
  have pe v : 0 ≤ e v := div_nonneg (indicator_nonneg (fun _ _ => order_nonneg ..) v) mass.le
  have one : ∫ v, e v = 1 := by rw [integral_div, integral_indicator m.1, div_self mass.ne']
  replace pg := indicator_nonneg (s := T) fun v _ => pg v
  obtain ⟨ψ, mψ, pψ, mean⟩ := exists_mean (sets_le (M := M)) ie (m.2 g sg).1 pe pg (pos.mono fun v h => by by_cases t : v ∈ T <;> simp [e, t, h])
  let J v := ψ v * T.indicator g v
  have one' : ∫ v, J v = 1 := by simpa only [mul_one, one] using mean (fun _ => 1) measurable_const
  have iJ := integrable_of_integral_eq_one one'
  have pJ v : 0 ≤ J v := mul_nonneg (pψ v) (pg v)
  have mJ (t : ℝ) : Measurable (t • J) := ((mψ.mono sets_le le_rfl).mul (mg.indicator m.1)).const_smul t
  have signed {t : ℝ} (l : 0 ≤ t) : Signed M (t • J) := by
    have := h.signed (m.2 g sg) (mg.indicator m.1) (fun _ n => indicator_of_notMem n _) (mψ.const_mul t)
    simp only [mul_assoc] at this
    exact this (fun v => mul_nonneg l (pJ v)) (iJ.const_mul t)
  refine ⟨J, fun v n => by simp [J, n], pJ, one', fun t => (le_total 0 t).elim signed fun l => by simpa using signed_neg (signed (neg_nonneg.2 l)),
    fun X Y x y a b t l => ?_⟩
  have q := smul_div_nonneg (t := 2 * t) (by positivity) p
  have slope := mean _ ((measurable_slope (Class.sup _ (images_sheaf x) (images_sheaf y)) (signed l.le) (mJ t) fun v => mul_nonneg l.le (pJ v)).const_sub 1)
  have jensen := tangent (I := sheaf X ⊔ sheaf Y) (iJ.smul t) (ie.smul t) (mJ t) (fun v => mul_nonneg l.le (pJ v)) fun v => mul_nonneg l.le (pe v)
  have deeper := discrepancy a b (ie.smul t) (integrable_order ((2 * t) • V)) (fun v => mul_nonneg l.le (pe v)) <|
    (order_smul (c := 2 * t) p (by positivity)).mono fun v o => by
      have : e v ≤ 2 * order V v := (div_le_iff₀ mass).2 ((indicator_le_self' (fun _ _ => order_nonneg ..) v).trans (by nlinarith [order_nonneg V v]))
      rw [o, Pi.smul_apply, smul_eq_mul]; nlinarith
  change ∫ v, J v * _ = _ at slope
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, one, integral_order q] at slope jensen deeper
  rw [Probe.lenDist, mul_distAt_eq q a b]; rw [slope] at jensen; linarith

end SteinbergRankThree.Constants.Images
