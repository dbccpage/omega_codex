import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.GenericRank.RankDropVolume
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Metric

variable [Datum] {K : Lin} [Tensor K] {N : ℕ}

theorem exists_ballProb_le (n : N ≠ 0) :
    ∃ κ ≥ 0, ∀ O, MeasurableSet O → ballProb.real O ≤ κ * volume.real {x ∈ levelCell N 1 | (2 : ℝ) • realPart₂ x ∈ O} := by
  let μ := (volume.restrict (Addr.multiples N : Set Addr)).map fun x => (2 : ℝ) • realPart₂ x
  have e {O} (m : MeasurableSet O) : μ O = volume {x | (2 : ℝ) • realPart₂ x ∈ O ∧ x ∈ Addr.multiples N} := by
    have c : Measurable fun x => (2 : ℝ) • realPart₂ x := (continuous_realPart₂₂.const_smul (2 : ℝ)).measurable
    rw [Measure.map_apply c m, Measure.restrict_apply (c m)]; rfl
  have : IsFiniteMeasureOnCompacts μ := ⟨fun O k => by
    obtain ⟨r, h⟩ := k.isBounded.subset_closedBall 0
    refine (e k.measurableSet).trans_lt ((isCompact_closedCell N (r / 2)).measure_lt_top.trans_le' (measure_mono fun x m => ⟨m.2, ?_⟩))
    simpa [norm_smul, size_eq, le_div_iff₀'] using h m.1⟩
  have : μ.IsAddLeftInvariant := (forall_measure_preimage_add_iff μ).1 fun v O m => by
    rw [e m, e (measurable_const_add v m), eq_comm, ← measure_preimage_add _ (re ((2 : ℝ)⁻¹ • v))]
    simp [add_mem_cancel_left]
  have h := μ.isAddLeftInvariant_eq_smul volume
  generalize μ.addHaarScalarFactor volume = c at h
  have p : c ≠ 0 := fun z => (volume_levelCell_pos n one_pos).ne' <| by
    have := (e .univ).symm
    simp only [h, z, zero_smul] at this
    rw [Measure.real, measure_mono_null (s := levelCell N 1) (fun x m => by exact ⟨trivial, m.1⟩) this]; rfl
  refine ⟨(volume.real (closedBall (0 : RealAddress) 1))⁻¹ * (c : ℝ)⁻¹, by positivity, fun O m => ?_⟩
  have l : μ.real (O ∩ closedBall 0 1) ≤ volume.real {x ∈ levelCell N 1 | (2 : ℝ) • realPart₂ x ∈ O} := by
    rw [Measure.real, e (m.inter measurableSet_closedBall)]
    refine measureReal_mono (fun x k => ⟨⟨k.2, ?_⟩, k.1.1⟩) (volume_ne_top_of_subset (Set.sep_subset ..))
    linarith [show 2 * size x ≤ 1 by simpa [norm_smul, size_eq] using k.1.2]
  grw [← l]
  simp [ballProb, h, Measure.real, m, mul_assoc, p]

theorem exists_le_mean_add (n : N ≠ 0) : ∃ κ ≥ 0, ∀ f : Addr → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∀ v ∈ Addr.lattice N, ∀ x, f (x + v) = f x) →
    ∀ r ≤ 1, r ≤ mean 2⁻¹ f + κ * volume.real {x ∈ levelCell N 1 | f x < r} := by
  obtain ⟨κ, p, h⟩ := exists_ballProb_le n
  refine ⟨κ, p, fun f c pos per r l => ?_⟩
  let O := {v : RealAddress | f (re ((2 : ℝ)⁻¹ • v)) < r}
  have m : MeasurableSet O := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have e : {x ∈ levelCell N 1 | f x < r} = {x ∈ levelCell N 1 | (2 : ℝ) • realPart₂ x ∈ O} :=
    Set.sep_ext_iff.2 fun x k => by simp [O, ← per _ (addrFinitePart_mem_lattice.2 k.1) (re _)]
  have i := (integrable_const (μ := ballProb) (1 : ℝ)).indicator m
  have : r ≤ ∫ v, f (re ((2 : ℝ)⁻¹ • v)) + O.indicator (fun _ => 1) v ∂ballProb := by
    refine le_trans (by simp) (integral_mono (integrable_const r) ((integrable_ballProb c _).add i) fun v => ?_)
    by_cases k : v ∈ O
    · simpa [k] using l.trans (le_add_of_nonneg_left (pos _))
    · simpa [k] using not_lt.1 k
  grw [e, ← h O m]
  simpa [integral_add (integrable_ballProb c _) i, m, mean_eq_integral] using this

theorem Coords.IsPolynomial.even_sup [Complete K] [IsRich K] {𝒞 : Coords K} (h : 𝒞.IsPolynomial) (a) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R in atTop, ∀ y s u u' v,
    rk (𝒞.val a y s u' ⊔ 𝒞.val a y s (u' + v)) ≤ mean R (fun t => rk (𝒞.val a y s (u + t) ⊔ 𝒞.val a y s (u + v + t))) + ε := by
  obtain ⟨η, e, rfl⟩ : ∃ η > 0, 5 * η = ε := ⟨ε / 5, by positivity, by ring⟩
  obtain ⟨C, l, fib, h⟩ := h
  obtain ⟨k, hk, V, nh, h⟩ := h a η e
  obtain ⟨N, n, per⟩ := 𝒞.periodic a
  obtain ⟨S, cS, o⟩ := 𝒞.on a
  obtain ⟨κ, p, mk⟩ := exists_le_mean_add n
  have : Tendsto (fun j : ℕ => κ * (C * ((C + k ^ 2 / dilRatio ^ j) ^ 3 - C ^ 3) / η)) atTop (𝓝 0) :=
    (Continuous.tendsto' (f := fun x => κ * (C * ((C + x) ^ 3 - C ^ 3) / η)) (by fun_prop) 0 0 (by simp)).comp
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_dilRatio))
  obtain ⟨j, small⟩ := (this.eventually_le_const e).exists
  obtain ⟨g, md, lat⟩ : ∃ g : Gt, modulus g = dilRatio ^ j ∧ ∀ v ∈ Addr.lattice N, v * g.1.1 ∈ Addr.lattice N :=
    ⟨dil ^ (-j : ℤ), by rw [modulus_dil_zpow]; simp, fun _ => mul_dil_mem_lattice.2⟩
  filter_upwards [eventually_mean_mean_units 1 g.1⁻¹ 1 2⁻¹ e] with R big y s u u' v
  let A (u x : Addr) := 𝒞.val a y s (u + x * g.1.1) ⊔ 𝒞.val a y s (u + v + x * g.1.1)
  have cont (u) : Continuous fun x => rk (A u x) := by fun_prop
  have fn (u) : ∀ᶠ 𝒥 in l (g • y), 𝒥.IsFunction (k * (Real.exp s / modulus g)) (Real.exp s / k) {x | x * g.1.1 ∈ V} η fun x => 𝒞.val a y s (u + x * g.1.1) :=
    by simpa only [inv_smul_smul, add_comm u] using h (g • y) g s u
  set r := rk (𝒞.val a y s u' ⊔ 𝒞.val a y s (u' + v))
  have key (u) : r - 4 * η ≤ mean 2⁻¹ fun x => rk (A u x) := by
    have := modulus_pos g
    have vol := (fib (g • y)).volume_le (A := A u) (c := {x ∈ levelCell N 1 | rk (A u x) < r - 3 * η}) (u := 0) (u' := (u' - u) * g.1⁻¹.1)
      (((fn u).and (fn (u + v))).mono fun _ h => h.1.sup h.2) (by positivity) (by positivity)
      ((continuous_mul_const _).tendsto' 0 0 (zero_mul _) nh) cS (fun _ => (On _).sup (o ..) (o ..))
      ((isOpen_levelCell n).inter (isOpen_lt (cont u) continuous_const)) (fun x m => by simpa using levelCell_subset_unitCell le_rfl m.1) e.le
      fun x m => by rw [show rk (A u ((u' - u) * g.1⁻¹.1)) = r by simp [A, r, add_right_comm u v]]; linarith [m.2]
    rw [← le_div_iff₀' e, show k * (Real.exp s / modulus g) / (Real.exp s / k) = k ^ 2 / modulus g by field_simp, md] at vol
    have := mk _ (cont u) (fun _ => rk_nonneg _) (fun w m x => by simp only [A, add_mul, ← add_assoc, per _ (lat w m)]) (r - 3 * η)
      (by linarith [show r ≤ 1 from rk_le_one _])
    grw [vol, small] at this; linarith
  have near := (abs_le.1 (big _ (cont u) fun x => (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _))).2
  have lo : r - 4 * η ≤ mean R fun t => mean 2⁻¹ fun x => rk (A u ((1 : Addrˣ) * t * g.1⁻¹.1 + x)) :=
    le_mean fun t _ => by simpa [A, add_mul, ← add_assoc, add_right_comm u v (re t)] using key (u + re t)
  simp only [A, Units.val_one, one_mul, Units.inv_mul_cancel_right] at near lo
  linarith

end SteinbergRankThree.Separation
