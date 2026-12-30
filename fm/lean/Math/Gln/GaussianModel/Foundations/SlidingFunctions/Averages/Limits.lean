import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Tower
open GaussianFoundations.Motives MeasureTheory Set Filter Topology Real
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {f g : Z → ℝ} {B ξ : ℝ}

private theorem along_real (c : Continuous f) (h : Confined f) : Tendsto (fun t => T.total f (Z.real t)) atTop (𝓝 (∫ ζ, f ζ)) :=
  (T.equidistributed f c h.hasCompactSupport).congr fun t => Eq.trans
    (by simp [(measurableEmbedding_prodMk_left _).integral_map, (Integers.weight_pos _).le, ← Z.real_neg, Z.real_comm])
    (integral_sum_measure (T.integrable_total h _)).symm

private theorem upper {f : ℕ → Z → ℝ} {t : ℕ → ℝ} (far : Tendsto t atTop atTop) (m : ∀ n, Measurable (f n)) (b : ∀ n ζ, |f n ζ| ≤ B)
    (s : ∀ n ζ, f n ζ ≠ 0 → |Z.pos ζ| ≤ ξ) (c : ∀ᵐ ζ, Tendsto (fun x : ℕ × Z => f x.1 x.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (g ζ))) {a} (l : ∫ ζ, g ζ < a) :
    ∀ᶠ n in atTop, T.total (f n) (Z.real (t n)) < a := by
  let F (k : ℕ) ζ := ⨆ x : Ici k × Z, f x.1 x.2 - (k + 1) * dist x.2 ζ
  have top (k : ℕ) (n x ζ) : f n x - (k + 1) * dist x ζ ≤ B := (sub_le_self _ (by positivity)).trans (le_of_abs_le (b ..))
  have ge {k n} (h : k ≤ n) (x ζ) : f n x - (k + 1) * dist x ζ ≤ F k ζ := le_ciSup_of_le ⟨B, forall_mem_range.2 fun _ => top ..⟩ (⟨n, h⟩, x) le_rfl
  have le {k n} (h : k ≤ n) (ζ) : f n ζ ≤ F k ζ := by simpa using ge h ζ ζ
  have cont (k) : Continuous (F k) := (LipschitzWith.of_le_add_mul' (k + 1) fun ζ ζ' => ciSup_le fun x => by
    have := ge x.1.2 x.2 ζ'; grw [dist_triangle x.2 ζ ζ'] at this; simp only [F] at this; linarith).continuous
  have bound (k ζ) : |F k ζ| ≤ B := abs_le.2 ⟨(neg_le_of_abs_le (b ..)).trans (le le_rfl ζ), ciSup_le fun _ => top ..⟩
  have p := (abs_nonneg _).trans (b 0 1)
  have zero (k ζ) (n : ¬|Z.pos ζ| ≤ ξ + B) : F k ζ = 0 := by
    refine le_antisymm (ciSup_le fun x => ?_) (le_trans (by grind) (le le_rfl ζ))
    have := s x.1 x.2; have := b x.1 x.2; have := Z.abs_pos_sub_le x.2 ζ; have : 0 ≤ k * dist x.2 ζ := by positivity
    clear ge le top bound; grind
  have conf (k) : Confined (F k) := ⟨⟨(cont k).measurable, B, bound k⟩, _, fun ζ => not_imp_comm.1 (zero k ζ)⟩
  have lim : Tendsto (fun k => ∫ ζ, F k ζ) atTop (𝓝 (∫ ζ, g ζ)) := by
    refine tendsto_integral_of_dominated_convergence ({ζ | |Z.pos ζ| ≤ ξ + B}.indicator fun _ => B) (fun k => (cont k).aestronglyMeasurable)
      (Confined.integrable_volume ⟨(BddReal.const B).indicator (measurableSet_le (by fun_prop) (by fun_prop)), _, fun _ => mem_of_indicator_ne_zero⟩)
      (fun k => .of_forall fun ζ => le_indicator_apply (fun _ => bound ..) fun n => by simp [zero k ζ n]) (c.mono fun ζ c => tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩)
    · exact ((c.comp (tendsto_id.prodMk tendsto_const_nhds)).eventually_const_lt l).mono fun k l => l.trans_le (le le_rfl ζ)
    obtain ⟨e, l, u⟩ := exists_between l
    obtain ⟨⟨N, δ⟩, ⟨-, q⟩, h⟩ := (atTop_basis.prod Metric.nhds_basis_ball).eventually_iff.1 (c.eventually_le_const l)
    filter_upwards [eventually_ge_atTop N, (tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually_ge_atTop (B - e)] with k n j
    refine (ciSup_le fun x => ?_).trans_lt u
    obtain d | d := lt_or_ge (dist x.2 ζ) δ
    · exact (sub_le_self _ (by positivity)).trans (@h (x.1, x.2) ⟨n.trans x.1.2, d⟩)
    · grw [← d, le_of_abs_le (b ..)]; dsimp only at q j; linarith
  obtain ⟨k, l⟩ := (lim.eventually_lt_const l).exists
  filter_upwards [((T.along_real (cont k) (conf k)).comp far).eventually_lt_const l, eventually_ge_atTop k] with n l h
  exact (T.total_mono ⟨⟨m n, B, b n⟩, ξ, s n⟩ (conf k) (le h) _).trans_lt l

theorem tendsto_total_of_continuously {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Z → ℝ} {z : ι → Z}
    (far : Tendsto (fun i => Z.pos (z i)) l atTop) (m : ∀ i, Measurable (f i)) (b : ∀ i ζ, |f i ζ| ≤ B) (s : ∀ᶠ i in l, ∀ ζ, f i ζ ≠ 0 → |Z.pos ζ| ≤ ξ)
    (c : ∀ᵐ ζ, Tendsto (fun x : ι × Z => f x.1 x.2) (l ×ˢ 𝓝 ζ) (𝓝 (g ζ))) : Tendsto (fun i => T.total (f i) (z i)) l (𝓝 (∫ ζ, g ζ)) := by
  refine tendsto_of_subseq_tendsto fun i t => ?_
  obtain ⟨φ, h, s⟩ := extraction_of_eventually_atTop (t.eventually s)
  obtain ⟨u, -, ψ, k, lim⟩ := Z.isCompact_ker.tendsto_subseq fun n => Z.pos_phase (z (i (φ n)))
  refine ⟨φ ∘ ψ, ?_⟩
  replace t := t.comp (h.comp k).tendsto_atTop
  let F n ζ := f (i (φ (ψ n))) (ζ * (Z.phase (z (i (φ (ψ n)))))⁻¹)
  have M (n) : Measurable (F n) := (m _).comp (by fun_prop)
  have S (n ζ) (x : F n ζ ≠ 0) : |Z.pos ζ| ≤ ξ := by simpa using s _ _ x
  have C : ∀ᵐ ζ, Tendsto (fun x : ℕ × Z => F x.1 x.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (g (ζ * u⁻¹))) :=
    ((measurePreserving_mul_right volume u⁻¹).quasiMeasurePreserving.ae c).mono fun ζ c =>
      (c.comp ((t.comp tendsto_fst).prodMk (tendsto_snd.mul (lim.comp tendsto_fst).inv)) :)
  rw [← integral_mul_right_eq_self g u⁻¹]
  refine (tendsto_order.2 ⟨fun a l => ?_, fun a => T.upper (far.comp t) M (fun _ _ => b ..) S C⟩).congr fun n => ?_
  · simpa [Frobenius.total, integral_neg] using T.upper (B := B) (f := (-F · ·)) (far.comp t) (fun n => (M n).neg) (by simp [F, b]) (by simpa using S)
      (C.mono fun _ => Tendsto.neg) (a := -a) (by simpa only [integral_neg, neg_lt_neg_iff])
  · simp only [Frobenius.total, F, Function.comp, mul_assoc, ← mul_inv_rev, ← Z.real_comm, Z.real_mul_phase]

theorem _root_.GaussianFoundations.SlidingFunctions.Averages.tendsto_total (h : Confined f) (c : ∀ᵐ ζ, ContinuousAt f ζ) : Tendsto (T.total f) (comap Z.pos atTop) (𝓝 (∫ ζ, f ζ)) :=
  let ⟨⟨m, _, b⟩, _, s⟩ := h
  T.tendsto_total_of_continuously (f := fun _ => f) tendsto_comap (fun _ => m) (fun _ => b) (.of_forall fun _ => s) (c.mono fun _ c => c.tendsto.comp tendsto_snd)

theorem _root_.GaussianFoundations.SlidingFunctions.Averages.tendsto_mean_total (h : Confined f) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |T.total f z - ∫ ζ, f ζ|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a l => .of_forall fun _ => l.trans_le (by positivity), fun ε p => ?_⟩
  have q : 0 < ε / 7 := by positivity
  obtain ⟨g, s, l, c, i⟩ := h.integrable_volume.exists_hasCompactSupport_integral_sub_le q
  have k := Confined.of_continuous c s
  have d := (h.sub k).abs
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_comap.1 (Metric.tendsto_nhds.1
    (Averages.tendsto_total T k (.of_forall fun _ => c.continuousAt)) _ q))] with ξ e
  refine (setIntegral_mono_on (g := fun z => T.total (fun ζ => |f ζ - g ζ|) z + 2 * (ε / 7)) (BddReal.integrable (by fun_prop))
    ((T.bddReal_total d measurable_id).add (.const _)).integrable (band_measurableSet ..) fun z m => ?_).trans_lt ?_
  · have a := T.abs_total_le (f := fun ζ => f ζ - g ζ) z
    have b := (norm_integral_le_integral_norm _).trans l
    specialize e _ m.1 z rfl
    rw [T.total_sub h k] at a
    rw [integral_sub h.integrable_volume i] at b
    simp only [Real.dist_eq, Real.norm_eq_abs] at b e; clear * - a b e; grind
  · rw [integral_add (T.bddReal_total d measurable_id').integrable (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [Real.norm_eq_abs] at l
    linarith [T.mean_total_le d.integrable_volume d.measurable (by simp) ξ]

end GaussianFoundations.SlidingFunctions.Tower
