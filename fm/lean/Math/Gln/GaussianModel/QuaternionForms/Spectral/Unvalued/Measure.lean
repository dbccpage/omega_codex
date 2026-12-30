import Gln.GaussianModel.QuaternionForms.Spectral.Unvalued.Defs
import Gln.GaussianModel.QuaternionForms.Spectral.Unvalued.Fitting
import Gln.GaussianModel.QuaternionForms.Spectral.Unvalued.Types
import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Puiseux.Theorems

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Plain

variable {K K' R R' : Type} [OpField K] [OpField K'] [NRing R] [NRing R'] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}
  {ρ ρ' ρ'' τ : Act R K} {x : RankType R} {a b : R} {f h : K}

theorem exists_isSummandQuotient_field (l : ρ 1 * f = f) (i : ∀ a, a ⫫ z → f ∣ ρ a * f) {δ : Type*} [MulAction 𝔖 δ] {w : δ} (p : ρ ⫫ w) (q : f ⫫ w) :
    ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ' 1 ∣ f ∧ f ∣ ρ' 1 ∧ ρ' ⫫ w ∧ ρ'' ⫫ w := by
  obtain ⟨y, e, r⟩ := q.exists_fresh (OpField.regular f) fun g e y h => by simpa [e] using congrArg (g • ·) h
  have u : f * (y * ρ 1) * f = f := by simpa [mul_assoc, l] using e
  obtain ⟨ρ', ρ'', d, e, h⟩ := exists_isSummandQuotient_idem (e := f * (y * ρ 1)) (by rw [← mul_assoc, u]) (by rw [← mul_assoc, l]) (by simp [mul_assoc])
    (fun a p => mul_assoc (ρ a) .. ▸ ((Dvd.intro _ u).trans (i a p)).mul_right _) p (q.mul (r.mul (unit_apart p)))
  exact ⟨ρ', ρ'', d, e ▸ Dvd.intro _ u, ⟨_, e⟩, h⟩

theorem _root_.QuaternionForms.Plain.exists_image (m : ρ.Maps τ f) : ∃ τ' τ'', τ.IsSummandQuotient τ' τ'' ∧ ρ.Maps τ' f ∧ f ∣ τ' 1 ∧ ‖τ' 1‖ = ‖f‖ := by
  obtain ⟨z, e⟩ := m.exists_frame
  obtain ⟨τ', τ'', d, p, ⟨c, q⟩, -⟩ := exists_isSummandQuotient_field m.left (fun a p => ⟨_, e a p⟩) apart_unit apart_unit
  exact ⟨τ', τ'', d, d.maps_sub m p, ⟨c, q⟩, (q ▸ rank_mul_le_left ..).antisymm (let ⟨_, p⟩ := p; p ▸ rank_mul_le_left ..)⟩

theorem _root_.QuaternionForms.Plain.exists_summand (m : ρ.Maps ρ f) (i : f * f = f) {δ : Type*} [MulAction 𝔖 δ] {w : δ} (p : ρ ⫫ w) (q : f ⫫ w) :
    ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ.IsSummandQuotient ρ'' ρ' ∧ ρ' 1 = f ∧ ρ' ⫫ w ∧ ρ'' ⫫ w := by
  obtain ⟨z, e⟩ := m.exists_frame
  obtain ⟨ρ', ρ'', d, rfl, h⟩ := exists_isSummandQuotient_idem i m.left m.right (fun a p => ⟨_, e a p⟩) p q
  refine ⟨ρ', ρ'', d, ⟨(add_comm ..).trans d.add, .of (z, ρ, ρ'') ?_ fun a p => ?_, .of (z, ρ, ρ') (by simp) fun a p => ?_⟩, rfl, h⟩
  · simp [d.quot_one, mul_sub, m.left]
  all_goals simp only [apart_prod] at p
  · simp [d.quot_apply p.2.1 p.2.2, d.quot_one, mul_sub, sub_mul, ← mul_assoc, m.left, e a p.1]
  · simp [d.sub_apply p.2.1 p.2.2, mul_assoc, ← e a p.1]

theorem _root_.QuaternionForms.Plain.isUnit_pad : IsUnit (ρ.pad a) ↔ ‖ρ 1‖ ≤ ‖ρ a‖ := by
  have := rank_mul_le_left (ρ 1) (ρ a)
  rw [isUnit_iff_rank, pad, rank_add_of_blocks (e := ρ 1) (f := ρ 1) (by simp) (by simp [mul_sub]) (by simp) (by simp [sub_mul]), rank_one_sub (by simp)]
  grind [unit_mul_apply]

variable [HasConst R] [HasConst R']

theorem _root_.QuaternionForms.Plain.exists_measures (K R : Type) [OpField K] [NRing R] [HasConst R] : ∃ ν : Act R K → Measure (RankType R), ∀ ρ, (ν ρ).Regular ∧
    ν ρ univ = .ofReal ‖ρ 1‖ ∧ (∀ ρ' ρ'' a, ρ.IsSummandQuotient ρ' ρ'' → ν ρ' (regular a) ≤ ν ρ (regular a)) ∧
      ∀ a, a ⫫ ρ → ∫ x, x.rank a ∂ν ρ ≤ ‖ρ a‖ ∧ (IsUnit (ρ.pad a) → ∀ᵐ x ∂ν ρ, x ∈ regular a) := by
  obtain ⟨E, _, ⟨j⟩⟩ : ∃ (E : Type) (_ : VField E), Nonempty (K →ᵣ 𝒪 E) :=
    let ⟨P⟩ := nonempty_puiseux K; ⟨_, P.field, ⟨(𝒪.ofConst _).comp P.const.toNHom⟩⟩
  let T (x : Pt R) : RankType R := ((𝒪.incl _).comp x.hom).tp
  have m : Measurable[baire _, baire _] T := baire_eq (R := R) ▸
    @measurable_generateFrom _ _ (baire _) _ _ (forall_mem_range.2 fun a => Pt.baire_rank a (measurableSet_singleton 1))
  have k : IsKernel fun x => Measure.dirac (T x) :=
    ⟨fun _ => regular_dirac _, ⟨1, by simp⟩, fun c => by simp only [integral_dirac]; exact Measurable.comp c.baire m⟩
  refine ⟨fun ρ => mix (j.toAct.comp ρ).measure fun x => .dirac (T x), fun ρ => ⟨inferInstance, (k.mix_apply _ .univ).trans (by simp [Act.measure_univ]),
    fun ρ' ρ'' a d => by simp [k.mix_apply _ (baire_regular a), (d.push j.toAct).measure], fun a p => ⟨?_, fun u => ?_⟩⟩⟩
  · simpa [k.integral_mix _ (RankType.continuous_rank a), T] using integral_rank_le (ρ := j.toAct.comp ρ) (a := a) (by apart)
  · refine k.ae_mix_of_isClosed _ (isClosed_regular a) (mem_of_superset Measure.support_mem_ae_of_regular fun x m => ?_)
    simpa [regular, T] using isUnit_iff_rank.1 ((isUnit_of_support (a := a) m (by apart) (by simpa using u.map j)).map (𝒪.incl _))

theorem _root_.QuaternionForms.Plain.exists_isSpectrum (ρ : Act R K) :
    ∃ ν, ρ.IsSpectrum ν ∧ ∀ a, a ⫫ ρ → ∫ x, x.rank a ∂ν ≤ ‖ρ a‖ ∧ (IsUnit (ρ.pad a) → ∀ᵐ x ∂ν, x ∈ regular a) := by
  choose ν r t l h using exists_measures K R
  refine ⟨ν ρ, ⟨r ρ, fun a => le_antisymm (ge_of_tendsto tendsto_sInf ?_) (norm_fitting_eq_sInf_ranks.ge.trans ?_)⟩, h ρ⟩
  · filter_upwards [powers_isPow, powers_apart ρ] with b ⟨n, k⟩ p
    have s : regular a ⊆ regular b := by clear p; induction k <;> simp [regular_mul, *]
    have i := mul_meas_ge_le_integral_of_nonneg (μ := ν ρ) (.of_forall (RankType.rank_nonneg · b))
      ((RankType.continuous_rank b).integrable_of_hasCompactSupport (.of_compactSpace _)) 1
    rw [one_mul] at i
    exact (measureReal_mono fun x m => (s m).ge).trans (i.trans (h ρ b p).1)
  · obtain ⟨ρ', ρ'', d, -, e, -⟩ := exists_summand (maps_fitting (ρ := ρ) (a := a)) fitting_mul_self apart_unit apart_unit
    obtain ⟨g, p⟩ := exists_apart_copy a ρ'
    have u := (h ρ' _ p).2 (isUnit_pad.2 (by simpa [← norm_fitting_eq_sInf_ranks, fittingProjection_summand d, e] using sInf_ranks_le ((IsPow.one a).smul g) p))
    rw [regular_smul, ae_mem_iff_measure_eq (isClosed_regular a).nullMeasurableSet, t, e] at u
    exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 (u.ge.trans (l _ _ _ a d))

instance finite_spectrum (ρ : Act R K) : IsFiniteMeasure ρ.spectrum := inferInstance

theorem isSpectrum (ρ : Act R K) : ρ.IsSpectrum ρ.spectrum := by
  have := (exists_isSpectrum ρ).imp fun _ => And.left
  simpa [spectrum, this] using this.choose_spec

theorem spectrum_spec (p : a ⫫ ρ) : ∫ x, x.rank a ∂ρ.spectrum ≤ ‖ρ a‖ ∧ (IsUnit (ρ.pad a) → ∀ᵐ x ∂ρ.spectrum, x ∈ regular a) := by
  obtain ⟨ν, ⟨_, e⟩, h⟩ := exists_isSpectrum ρ
  obtain rfl : ν = ρ.spectrum := RankType.measure_ext_invertible fun a => (measureReal_eq_measureReal_iff).1 ((e a).trans (ρ.isSpectrum.2 a).symm)
  exact h a p

theorem integral_spectrum_le (p : a ⫫ ρ) : ∫ x, x.rank a ∂ρ.spectrum ≤ ‖ρ a‖ := (spectrum_spec p).1

theorem _root_.QuaternionForms.Plain.spectrum_regular : ρ.spectrum (regular a) = .ofReal ‖fittingProjection ρ a‖ := by
  rw [← ofReal_measureReal, norm_fitting_eq_sInf_ranks]; exact congrArg _ (ρ.isSpectrum.2 a)

theorem _root_.QuaternionForms.Plain.spectrum_eq {ν : Measure (RankType R)} (r : ν.Regular) (h : ∀ a, .ofReal ‖fittingProjection ρ a‖ = ν (regular a)) : ρ.spectrum = ν :=
  RankType.measure_ext_invertible fun a => spectrum_regular.trans (h a)

theorem spectrum_univ (ρ : Act R K) : ρ.spectrum univ = .ofReal ‖ρ 1‖ := by
  rw [← regular_one, spectrum_regular, tendsto_nhds_unique_of_eventuallyEq (tendsto_norm_powers_fitting ρ 1) (tendsto_const_nhds (x := ‖ρ 1‖))]
  filter_upwards [powers_isPow] with b ⟨n, h⟩
  induction h <;> simp [*]

theorem spectrum_eq_of_rank {τ : Act R K'} {c : ℝ} (l : 0 ≤ c) (e : ∀ a, a ⫫ z → ‖τ a‖ = c * ‖ρ a‖) : τ.spectrum = ENNReal.ofReal c • ρ.spectrum :=
  spectrum_eq (.smul (by simp)) fun a => by
    simp [spectrum_regular, l, tendsto_nhds_unique_of_eventuallyEq (tendsto_norm_powers_fitting τ a) ((tendsto_norm_powers_fitting ρ a).const_mul c) ((powers_apart z).mono e)]

@[simp] theorem spectrum_smul (g : 𝔖) (ρ : Act R K) : (g • ρ).spectrum = ρ.spectrum := by
  simpa using spectrum_eq_of_rank (ρ := ρ) (τ := g • ρ) (z := (ρ, g • ρ)) zero_le_one fun a p => by
    obtain ⟨k, e, f⟩ := (apart_prod.1 p).1.exists_glue (g := 1) (h := g) (by simpa using (apart_prod.1 p).2)
    rw [← rank_smul k (ρ a), ← smul_apply_smul, e, f, one_smul, one_mul]

@[simp] theorem spectrum_toAct_comp (j : K →ᵣ K') (ρ : Act R K) : (j.toAct.comp ρ).spectrum = ρ.spectrum := by
  simpa using spectrum_eq_of_rank (ρ := ρ) (τ := j.toAct.comp ρ) (z := ()) zero_le_one

theorem spectrum_eq_map {τ : Act R' K} {φ : R' →ᵣ R} (e : ∀ a, a ⫫ z → τ a = ρ (φ a)) : τ.spectrum = ρ.spectrum.map (RankType.comap φ) :=
  spectrum_eq (regular_map (RankType.continuous_comap φ)) fun a => by
    obtain ⟨w, l⟩ := exists_frame (z, ρ, τ)
    have p n := l.of_frame (tensorPower_apart w n a)
    simp only [apart_prod, forall_and] at p
    rw [Measure.map_apply (RankType.continuous_comap φ).measurable (isClosed_regular a).measurableSet,
      tendsto_nhds_unique (tendsto_pow (isPow_tensorPower w · a) p.2.2)
        ((tendsto_pow (fun n => (isPow_tensorPower w n a).map φ) fun n => φ.apart (p.2.1 n)).congr fun n => by rw [e _ (p.1 n)])]
    exact spectrum_regular.symm

theorem tendsto_rank_pow {p : ℕ → R} (h : ∀ n, IsPow a n (p n)) (k : ∀ n, p n ⫫ ρ) :
    Tendsto (fun n => ‖ρ (p n)‖) atTop (𝓝 (ρ.spectrum.real {x | x.rank a = 1})) := (norm_fitting_eq_sInf_ranks.trans (ρ.isSpectrum.2 a).symm) ▸ tendsto_pow h k

@[simp] theorem spectrum_toAct (y : R →ᵣ K) : y.toAct.spectrum = .dirac y.tp := spectrum_eq (regular_dirac _) fun a => by
  have r {n b} (h : IsPow a n b) : ‖y b‖ = ‖y a‖ ^ n := by
    induction h with
    | zero => simp
    | succ g _ p h => rw [map_mul, Apart.rank_mul (by apart)]; simp [h, pow_succ]
  have t := (tendsto_pow (ρ := y.toAct) (isPow_tensorPower default · a) fun _ => by apart).congr fun n => r (isPow_tensorPower default n a)
  obtain e | l := (rank_le_one (y a)).eq_or_lt
  · simp_all [regular, eq_comm (a := (1 : ℝ))]
  · simp [tendsto_nhds_unique t (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l), regular, l.ne]

theorem _root_.QuaternionForms.Plain.integrable_rank (ρ : Act R K) (a : R) : Integrable (fun x : RankType R => x.rank a) ρ.spectrum :=
  (RankType.continuous_rank a).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem isUnit_pad_iff (p : a ⫫ ρ) : IsUnit (ρ.pad a) ↔ ∀ᵐ x ∂ρ.spectrum, x.rank a = 1 := ⟨(ρ.spectrum_spec p).2, fun h =>
  isUnit_pad.2 (by simpa [integral_congr_ae h, measureReal_def, spectrum_univ] using integral_spectrum_le p)⟩

theorem rank_eq_one_of_spectrum (m : x ∈ ρ.spectrum.support) (p : a ⫫ ρ) (u : IsUnit (ρ.pad a)) : x.rank a = 1 :=
  Measure.support_subset_of_isClosed (isClosed_regular a) ((isUnit_pad_iff p).1 u) m

theorem rank_eq_zero_of_spectrum (m : x ∈ ρ.spectrum.support) (p : a ⫫ ρ) (e : ρ a = 0) : x.rank a = 0 :=
  Measure.support_subset_of_isClosed (isClosed_eq (RankType.continuous_rank a) continuous_const)
    ((integral_eq_zero_iff_of_nonneg (RankType.rank_nonneg · a) (integrable_rank ρ a)).1
      (le_antisymm (by simpa [e] using integral_spectrum_le p) (integral_nonneg (RankType.rank_nonneg · a)))) m

theorem dvd_of_spectrum {y : R →ᵣ K'} (m : y.tp ∈ ρ.spectrum.support) (p : a ⫫ ρ) (q : b ⫫ ρ) {c : R} (r : c ⫫ ρ) (e : ρ a = ρ b * ρ c) : y b ∣ y a :=
  ⟨y c, by simpa [sub_eq_zero] using rank_eq_zero_of_spectrum m (a := a - b * c) (by apart) (by simp [e])⟩

theorem IsSummandQuotient.spectrum (d : ρ.IsSummandQuotient ρ' ρ'') : ρ.spectrum = ρ'.spectrum + ρ''.spectrum :=
  spectrum_eq regular_add fun a => by simp [spectrum_regular, norm_fitting_eq_add d, ENNReal.ofReal_add]

theorem Maps.spectrum_eq (m : ρ.Maps τ f) (r : ‖ρ 1‖ ≤ ‖f‖) (r' : ‖τ 1‖ ≤ ‖f‖) : ρ.spectrum = τ.spectrum := Plain.spectrum_eq inferInstance fun a => by
  have p := rank_frobenius f (ρ 1) (fittingProjection ρ a)
  have q := rank_frobenius (fittingProjection τ a) (τ 1) f
  have := rank_mul_le_left (fittingProjection τ a) f
  simp only [m.left, m.right, act_one_mul_fitting, fitting_mul_act_one, fitting_mul_of_maps m] at p q this
  rw [spectrum_regular]; congr 1; linarith [rank_mul_le_right f (fittingProjection ρ a)]

theorem Maps.exists_spectrum (m : ρ.Maps τ f) : ∃ ν ≤ ρ.spectrum, ν ≤ τ.spectrum ∧ ν univ = .ofReal ‖f‖ := by
  obtain ⟨τ', τ'', t, m, -, r⟩ := Plain.exists_image m
  obtain ⟨z, e⟩ := m.exists_frame
  obtain ⟨y, q⟩ := OpField.regular f
  have k : f * (ρ 1 * (1 - y * f)) = 0 := by rw [← mul_assoc, m.right, mul_one_sub, ← mul_assoc, q, sub_self]
  obtain ⟨ρ', ρ'', d, ⟨u, p⟩, ⟨w, q⟩, -⟩ := exists_isSummandQuotient_field (ρ := ρ) (f := ρ 1 * (1 - y * f)) (z := z) (by simp [← mul_assoc])
    (fun a p => ⟨ρ a * (ρ 1 * (1 - y * f)), by
      linear_combination (norm := noncomm_ring) ρ 1 * y * τ' a * k - (ρ 1 * y * e a p + ρ.one_mul_apply a) * (ρ 1 * (1 - y * f))⟩) apart_unit apart_unit
  have s := (d.maps_quot m (by rw [q, ← mul_assoc, k, zero_mul])).spectrum_eq (by
    convert rank_mul_le_right (ρ'' 1 * y) f using 2
    linear_combination (norm := noncomm_ring) ρ'' 1 * p + d.quot_mul_sub * u - d.quot.right * (1 - y * f)) r.le
  exact ⟨τ'.spectrum, d.spectrum ▸ Measure.le_add_left s.ge, t.spectrum ▸ Measure.le_add_right le_rfl, r ▸ spectrum_univ _⟩

theorem Maps.spectrum_le_of_injective (m : ρ.Maps τ f) (r : ‖ρ 1‖ ≤ ‖f‖) : ρ.spectrum ≤ τ.spectrum :=
  let ⟨_, _, t, m, _, e⟩ := Plain.exists_image m; t.spectrum ▸ Measure.le_add_right (m.spectrum_eq r e.le).le

theorem Maps.spectrum_le_of_surjective (m : ρ.Maps τ f) (r : ‖τ 1‖ ≤ ‖f‖) : τ.spectrum ≤ ρ.spectrum := by
  obtain ⟨ν, p, q, e⟩ := m.exists_spectrum
  have := isFiniteMeasure_of_le _ p
  rwa [← Measure.eq_of_le_of_measure_univ_eq q ((q _).antisymm (by rw [e, spectrum_univ]; gcongr))]

theorem Maps.spectrum_exact (m : ρ'.Maps ρ f) (n : ρ.Maps ρ'' h) (e : h * f = 0) (r : ‖ρ' 1‖ ≤ ‖f‖) (r' : ‖ρ'' 1‖ ≤ ‖h‖) (t : ‖ρ 1‖ ≤ ‖f‖ + ‖h‖) :
    ρ.spectrum = ρ'.spectrum + ρ''.spectrum := by
  obtain ⟨τ', τ'', d, m, ⟨c, p⟩, q⟩ := Plain.exists_image m
  rw [← d.add, rank_add (by simp) (by simp) d.sub_mul_quot d.quot_mul_sub] at t
  rw [d.spectrum, m.spectrum_eq r q.le, (d.maps_quot n (by simp [p, ← mul_assoc, e])).spectrum_eq (by linarith) r']

end QuaternionForms.Act
