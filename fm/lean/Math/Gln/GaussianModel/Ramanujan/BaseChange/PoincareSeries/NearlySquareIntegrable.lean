import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation
import Gln.GaussianModel.Ramanujan.BaseChange.HeckeOperators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise
variable {n d : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {a : E} {f Θ P : GA n E → ℂ} {h : Hecke n} {m : ℤ}

namespace Series

variable (v) in
theorem exists_unramified (c : Continuous f) (k : HasCompactSupport f) : ∃ f', Continuous f' ∧ HasCompactSupport f' ∧ IsUnramified v f' ∧
    ∀ W, Continuous W → IsUnramified v W → ∫ g, W g * conj (f' g) ∂.haar = ∫ g, f g * W g ∂.haar := by
  let K := (maximalCompact n v).map (matrixAt v)
  have t : IsCompact (K : Set (GA n E)) := Bounded.isCompact_maximalCompact.image continuous_matrixAt
  have : CompactSpace K := isCompact_iff_compactSpace.1 t
  let μ : Measure K := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have z (g) (o : g ∉ tsupport f * (K : Set (GA n E))) (x : K) : f (g * x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => o ⟨_, h, _, x⁻¹.2, mul_inv_cancel_right g _⟩
  refine ⟨fun g => ∫ x, conj (f (g * x)) ∂μ, ?_, .intro (k.isCompact.mul t) fun g o => by simp [z g o], fun x p g => ?_, fun W w u => ?_⟩
  · rw [← μ.restrict_univ]; exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_univ
  · simpa only [mul_assoc] using! integral_mul_left_eq_self (μ := μ) (fun x => conj (f (g * x))) ⟨_, x, p, rfl⟩
  simp only [integral_conj, Complex.conj_conj, ← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)
    (.intro ((k.isCompact.mul t).prod isCompact_univ) fun ⟨g, x⟩ o => by simp [z g fun h => o ⟨h, trivial⟩])]
  refine integral_eq_const (.of_forall ?_)
  rintro ⟨_, x, p, rfl⟩
  rw [eq_comm, ← integral_mul_right_eq_self _ (matrixAt v x)]
  simp only [u x p, mul_comm (W _)]

variable (v h m) in
theorem exists_translates : ∃ (s : Finset (GL (Fin n) (Loc v))) (c : _ → ℂ), ∀ φ, hecke v h m φ = fun g => ∑ x ∈ s, c x * φ (g * matrixAt v x) :=
  have ⟨s, c, e, _⟩ := exists_sum h m (v.adicCompletionIntegers E) (Loc v)
  ⟨s, c, fun _ => funext fun _ => e _⟩

theorem continuous_hecke (c : Continuous f) : Continuous (hecke v h m f) := by
  obtain ⟨S, z, e⟩ := exists_translates v h m
  rw [e]; exact continuous_finsetSum _ fun _ _ => continuous_const.mul (c.comp (continuous_mul_const _))

theorem integral_hecke (i : ∀ x, Integrable (fun g => f (g * x) * P g) (vol n E)) : ∫ g, hecke v h m f g * P g ∂vol n E =
    atOne (v.adicCompletionIntegers E) h m fun x => ∫ g, f (g * matrixAt v x) * P g ∂vol n E := by
  obtain ⟨s, c, e, -⟩ := exists_sum h m (v.adicCompletionIntegers E) (Loc v)
  simp only [hecke, e, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun _ _ => (i _).const_mul _

theorem integral_adjoint (c : Measurable Θ) (i : Integrable Θ (vol n E)) (left : ∀ γ g, Θ (global γ * g) = Θ g) (u : IsUnramified v Θ)
    (s : IsSeed a f) (w : IsUnramified v (series f)) (e : HasDegree d h) :
    ∫ g, hecke v (adjoint h) (d - m) (series f) g * conj (Θ g) ∂vol n E = conj (∫ g, hecke v h m Θ g * conj (series f g) ∂vol n E) := by
  obtain ⟨B, b⟩ := s.series_bounded
  replace b (g) : ‖series f g‖ ≤ B := enorm_le_coe.1 (b g)
  have move (x) : ∫ g, series f (g * x⁻¹) * conj (Θ g) ∂vol n E = ∫ g, series f g * conj (Θ (g * x)) ∂vol n E := by
    rw [← integral_vol_mul (by simp [mul_assoc, left, s.series_global]) x]; simp
  rw [integral_hecke, integral_hecke, Spherical.atOne_adjoint _ _ e]
  · simp only [map_inv, move, Complex.star_def, ← integral_conj, map_mul, Complex.conj_conj, mul_comm (Θ _)]
  · exact fun k p x => by simp only [fun g => spherical_iff.1 w g k p x]
  · exact fun k p x => by simp only [map_inv, move, fun g => spherical_iff.1 u g k p x]
  · exact fun x => .mul_bdd ⟨(c.comp (measurable_mul_const x)).aestronglyMeasurable,
      (lintegral_vol_mul (f := (‖Θ ·‖ₑ)) (by simp [left]) x).trans_lt i.2⟩ s.measurable_series.aestronglyMeasurable.star
      (.of_forall fun g => (Complex.norm_conj _).trans_le (b g))
  · exact fun x => (Complex.conjLIE.integrable_comp_iff.2 i).bdd_mul (s.measurable_series.comp (measurable_mul_const x)).aestronglyMeasurable
      (.of_forall fun _ => b _)

theorem mul_le_add {x y M : ℝ≥0∞} {δ : ℝ} (p : 0 ≤ δ) (q : δ ≤ 1) (l : x ≤ M) : x * y ≤ x ^ 2 + M ^ δ * y ^ (2 - δ) := by
  obtain o | o := le_total y x
  · exact le_add_right (by rw [sq]; gcongr)
  have := sub_nonneg.2 q
  refine le_add_left (calc
    _ = x ^ δ * x ^ (1 - δ) * y ^ (1 : ℝ) := by simp [← ENNReal.rpow_add_of_nonneg _ _ p this]
    _ ≤ M ^ δ * y ^ (1 - δ) * y ^ (1 : ℝ) := by gcongr
    _ = _ := by rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ this zero_le_one]; ring_nf)

end Series

open Series in
theorem Tempered.slow [NeZero n] (t : Tempered n v) (ne : a ≠ 0) {Θ κ : GA n E → ℂ} (c : Continuous Θ) (left : ∀ γ g, Θ (global γ * g) = Θ g)
    (u : IsUnramified v Θ) (near : ∀ p : ℝ, 1 ≤ p → p < 2 → ∫⁻ g, ‖Θ g‖ₑ ^ p ∂vol n E < ⊤) (c' : Continuous κ) (k : HasCompactSupport κ)
    {m : ℕ} {h : Hecke n} (s : Small (n * m) h) : Slow fun k => ‖∫ g, κ g * whittaker a (hecke v (h ^ k) (m * k) Θ) g ∂.haar‖ₑ := by
  obtain ⟨f, cf, kf, uf, mean⟩ := exists_unramified v c' k
  have sd := isSeed_seed cf kf a
  have w := unramified_series (unramified_seed (a := a) uf)
  let Q (k : ℕ) := hecke v (adjoint h ^ k) (((n * m : ℕ) - m) * k) (series (seed a f))
  obtain ⟨B, b⟩ := sd.series_bounded
  obtain ⟨A, sup⟩ : ∃ A : ℝ≥0, ∀ k g, ‖Q k g‖ₑ ≤ ((A + 1) ^ k * B : ℝ≥0) := by
    obtain ⟨S, z, e⟩ := exists_translates v (adjoint h) ((n * m : ℕ) - m)
    refine ⟨∑ x ∈ S, ‖z x‖₊, fun k => ?_⟩
    simp only [Q, hecke_pow w, enorm_le_coe] at b ⊢
    induction k with
    | zero => simpa using b
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply', e, pow_succ', mul_assoc]
      grw [nnnorm_sum_le, nnnorm_mul_le, ih, ← Finset.sum_mul]
      gcongr; simp
  have sq (k) : ∫⁻ g, ‖Q k g‖ₑ ^ 2 ∂vol n E ≤ eLpNorm (series (seed a f)) 2 (vol n E) ^ 2 := by
    grw [← t a _ ne sd (unramified_seed uf) _ _ (((n * m : ℕ) - m) * k) (s.adjoint.pow k)]
    simpa [Q] using (eLpNorm_nnreal_pow_eq_lintegral (f := Q k) (μ := vol n E) two_ne_zero
      (continuous_hecke ((narrow_seed kf).continuous (continuous_mean cf kf _))).aestronglyMeasurable).ge
  have eq (k : ℕ) : ‖∫ g, κ g * whittaker a (hecke v (h ^ k) (m * k) Θ) g ∂.haar‖ₑ = ‖∫ g, Q k g * conj (Θ g) ∂vol n E‖ₑ := by
    obtain ⟨S, z, e⟩ := exists_translates v (h ^ k) (m * k)
    have ch : Continuous (hecke v (h ^ k) (m * k) Θ) := continuous_hecke c
    rw [← mean _ (continuous_whittaker ch) fun x p g => by simp only [whittaker, ← mul_assoc, unramified_hecke u x p],
      ← integral_poincare cf kf ch (by simp [e, mul_assoc, left]), ← RCLike.enorm_conj, poincare,
      ← integral_adjoint c.measurable ⟨c.aestronglyMeasurable, by simpa using! near 1 le_rfl one_lt_two⟩ left u sd w (s.pow k).1]
    simp [Q, sub_mul]
  intro r l
  obtain ⟨δ, lt, p, q⟩ : ∃ δ : ℝ, (A + 1) ^ δ < r ∧ δ ∈ Set.Ioo 0 1 :=
    ((((tendsto_const_nhds (x := A + 1)).nnrpow (tendsto_id (x := 𝓝 0)) (by simp)).eventually_lt_const (by simpa)).filter_mono
      nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨X, x, -⟩ := ENNReal.lt_iff_exists_coe.1 (sd.series_memLp 2).eLpNorm_lt_top
  obtain ⟨Y, y, -⟩ := ENNReal.lt_iff_exists_coe.1 (near (2 - δ) (by linarith) (by linarith))
  refine ⟨X ^ 2 + B ^ δ * Y, fun k => (eq k).trans_le ?_⟩
  grw [enorm_integral_le_lintegral_enorm]
  simp only [enorm_mul, RCLike.enorm_conj]
  grw [lintegral_mono fun g => mul_le_add p.le q.le (sup k g), lintegral_add_right _ (by fun_prop), lintegral_const_mul _ (by fun_prop), sq, x, y,
    ← ENNReal.coe_rpow_of_nonneg _ p.le]
  norm_cast
  grw [NNReal.mul_rpow, ← NNReal.rpow_natCast_mul, mul_comm (k : ℝ), NNReal.rpow_mul_natCast, lt, add_mul]
  exact add_le_add (le_mul_of_one_le_right' (one_le_pow₀ l.le)) (le_of_eq (by ring))

end RamanujanBound.Change
