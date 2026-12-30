import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.ExpandingSubmodule

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Parts
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {ρ : Act R (𝒪 E)} {a : R} {s r t c : ℝ}
  {p : ℕ → R}

namespace Parts

def meanTo (μ : Measure (Pt R)) (a : R) (s : ℝ) : ℝ := (∫⁻ x, min (x.len a) (.ofReal s) ∂μ).toReal

theorem meanTo_eq (μ : Measure (Pt R)) : meanTo μ a s = ∫ x, (min (x.len a) (.ofReal s)).toReal ∂μ :=
  (integral_toReal (by fun_prop) (by simp)).symm

theorem lintegral_min_ne_top (μ : Measure (Pt R)) [IsFiniteMeasure μ] : ∫⁻ x, min (x.len a) (.ofReal s) ∂μ ≠ ∞ :=
  ne_top_of_le_ne_top (lintegral_const_lt_top ENNReal.ofReal_ne_top).ne (lintegral_mono fun _ => min_le_right ..)

theorem tendsto_meanTo (μ : Measure (Pt R)) [IsFiniteMeasure μ] (h : ∀ n, IsPow a n (p n)) (o : 0 ≤ s) :
    Tendsto (fun n : ℕ => (∫ x, x.lenTo (n * s) (p n) ∂μ) / n) atTop (𝓝 (meanTo μ a s)) := by
  simp_rw [meanTo_eq, ← integral_div]
  refine tendsto_integral_filter_of_norm_le_const (.of_forall fun _ => by fun_prop) ⟨s, .of_forall fun n => .of_forall fun x => ?_⟩
    (.of_forall fun x => by simpa using tendsto_lenTo_isPow (fun n => ((h n).map x.hom).map (𝒪.incl _)) (by simp) s)
  simpa [abs_of_nonneg] using div_le_of_le_mul₀ n.cast_nonneg o ((x.lenTo_le (by positivity) (p n)).trans_eq (mul_comm n.cast s))

theorem _root_.QuaternionForms.Pt.measure_ext_lenTo [HasConst R] {μ ν : Measure (Pt R)} [μ.Regular] [ν.Regular]
    (e : ∀ a s, 0 ≤ s → ∫⁻ x, .ofReal (x.lenTo s a) ∂μ = ∫⁻ x, .ofReal (x.lenTo s a) ∂ν) : μ = ν := Pt.measure_ext_min fun a s o =>
  (ENNReal.toReal_eq_toReal_iff' (lintegral_min_ne_top μ) (lintegral_min_ne_top ν)).1 <|
    tendsto_nhds_unique (tendsto_meanTo μ (isPow_tensorPower default · a) o.le) <| (tendsto_meanTo ν (isPow_tensorPower default · a) o.le).congr fun n => by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (by simp)) (by fun_prop), ← e _ _ (by positivity),
        integral_eq_lintegral_of_nonneg_ae (.of_forall (by simp)) (by fun_prop)]

theorem eventually_le_lenTo [VComplete E] (ρ : Act R (𝒪 E)) (o : 0 ≤ s) (l : r < meanTo ρ.measure a s) :
    ∀ᶠ n : ℕ in atTop, ∃ b, IsPow a n b ∧ b ⫫ ρ ∧ n * r ≤ lenTo (n * s) (ρ.pad b : E) := by
  obtain ⟨A, _, _, χ, φ, ι, e, c, K⟩ := exists_algebra ρ
  obtain ⟨t, q, l⟩ := exists_between l
  obtain ⟨τ, w⟩ := exists_within E (lt_add_of_pos_right s (sub_pos.2 q))
  lift τ to 𝒪 E using le_v_of_le w.le o
  obtain ⟨f, F⟩ := exists_frame (χ, ρ)
  replace K := K.mono fun x m => Pt.len_of_above m τ
  obtain ⟨χ', χ'', u, d, U, I, N⟩ := exists_escaping (b := ι τ) (lies_prod.1 F).1 (φ a) (by
    rw [lintegral_congr_ae K, lintegral_const]; exact ENNReal.mul_ne_top w.hasMean.len (by simp))
  have : meanTo ρ.measure a s ≤ u := ENNReal.toReal_le_of_le_ofReal U <| by
    rw [d.measure, ae_add_measure_iff] at K
    rw [← I, Act.measure_eq_map e, lintegral_map (by fun_prop) (by fun_prop), d.measure, lintegral_add_measure]
    exact add_le_add (lintegral_mono fun _ => min_le_left ..) (lintegral_mono_ae (K.2.mono fun _ k => k ▸ min_le_of_right_le (le_len w.le)))
  filter_upwards [N t (l.trans_le this)] with n N
  have P := F.of_frame (tensorPower_apart f n a)
  have Q := (lies_prod.1 F).1.of_frame (tensorPower_apart f n τ)
  refine ⟨_, isPow_tensorPower f n a, (apart_prod.1 P).2, ?_⟩
  have L : n * s ≤ n * (s + (t - r)) := by gcongr; linarith
  have W : Within 0 (n * (s + (t - r))) (χ.pad (ι (standardTensorPower f n τ)) : E) := by
    have := within_mix (e := (χ 1 : E)) Act.coe_unit_mul (by simp) (by simp only [𝒪.incl_apply]; apart) (by apart)
      ((w.isPow ((isPow_tensorPower f n τ).map (𝒪.incl E))).mono (r := 0) (by positivity) le_rfl) (within_one.mono le_rfl (L.trans' (by positivity)))
    rw [Act.coe_pad, c _ Q, (show standardTensorPower f n τ ⫫ χ 1 by apart).comm]
    rwa [mul_one] at this
  obtain ⟨D, k⟩ := exists_isRow (ρ.pad (standardTensorPower f n a) : E) (χ.pad (ι (standardTensorPower f n τ)))
  obtain ⟨x, y, X, Y, rfl⟩ := k.span
  specialize N (.mk x X) (.mk y Y)
  rw [← map_tensorPower, ← map_tensorPower, show χ.pad (φ (standardTensorPower f n a)) = ρ.pad (standardTensorPower f n a) by simp [Act.pad, e _ P, e 1 one_apart]] at N
  have := (ENNReal.ofReal_le_ofReal_iff (lenTo_nonneg ..)).1 (N.trans (k.len_le_lenTo W))
  nlinarith [lenTo_sub_le (by positivity) L (ρ.pad (standardTensorPower f n a) : E), rks_nonneg (n * s) (ρ.pad (standardTensorPower f n a) : E)]

theorem tendsto_slope (μ : Measure (Pt R)) [IsFiniteMeasure μ] {l : Filter ℝ} [l.IsCountablyGenerated] (o : 0 ≤ s) (t : l ≤ 𝓝[≠] s)
    (k : ∀ᶠ r in l, 0 ≤ r) (h : ∀ᵐ x ∂μ, x.len a = .ofReal s → ∀ᶠ r in l, s < r) :
    Tendsto (fun r => (meanTo μ a r - meanTo μ a s) / (r - s)) l (𝓝 (μ.real univ - μ.real {x | x.len a ≤ .ofReal s})) := by
  have I (r) : Integrable (fun x : Pt R => (min (x.len a) (.ofReal r)).toReal) μ :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right ..))
  have M : MeasurableSet {x : Pt R | x.len a ≤ .ofReal s} := measurableSet_le (by fun_prop) (by fun_prop)
  simp_rw [meanTo_eq, ← integral_sub (I _) (I _), ← integral_div, ← measureReal_compl M, ← integral_indicator_one M.compl]
  refine tendsto_integral_filter_of_norm_le_const (.of_forall fun _ => (((I _).sub (I _)).div_const _).1) ⟨1, k.mono fun r k => .of_forall fun x => ?_⟩
    (h.mono fun x h => tendsto_nhds_of_eventually_eq ?_)
  · rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    cases x.len a <;> simp [ENNReal.toReal_min, k, o]; grind
  · simp only [indicator_apply, mem_compl_iff, mem_ofPred_eq, Pi.one_apply]
    have n : ∀ᶠ r in l, r ≠ s := t self_mem_nhdsWithin
    replace t := t.trans nhdsWithin_le_nhds
    generalize x.len a = u at h
    cases u with
    | top => filter_upwards [k, n] with r k n; simp [k, o, sub_eq_zero, n]
    | coe u =>
      have : ∀ᶠ r : ℝ in l, (u ≤ s → u < r) ∧ (s < u → r < u) := by
        obtain g | g | g := lt_trichotomy (u : ℝ) s
        · filter_upwards [t (lt_mem_nhds g)]; grind
        · filter_upwards [h (by simp [← g])]; grind
        · filter_upwards [t (gt_mem_nhds g)]; grind
      filter_upwards [k, n, this] with r k n g
      simp [ENNReal.toReal_min, k, o, ENNReal.le_ofReal_iff_toReal_le, div_eq_iff (sub_ne_zero.2 n)]; grind

end Parts

section
variable (h : ∀ n, IsPow a n (p n)) (k : ∀ n, p n ⫫ ρ)
include h k

theorem Act.tendsto_lenTo_pow (s : ℝ) :
    Tendsto (fun n : ℕ => lenTo (n * s) (ρ.pad (p n) : E) / n) atTop (𝓝 (∫⁻ x, min (x.len a) (.ofReal s) ∂ρ.measure).toReal) := by
  obtain o | o := le_total s 0
  · simp [ENNReal.ofReal_of_nonpos o, lenTo_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) o)]
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => ?_⟩
  · obtain ⟨E', _, _, j, -⟩ := exists_scalars E
    obtain ⟨t, q, l⟩ := exists_between l
    filter_upwards [eventually_le_lenTo (a := a) (r := t) (j.int.toAct.comp ρ) o (by simpa [meanTo]), eventually_gt_atTop 0] with n ⟨b, B, P, L⟩ N
    obtain ⟨g, e⟩ := exists_pad_pow (h n) B (by have := k n; apart) P
    exact q.trans_le ((le_div_iff₀' (by simpa)).2 (by rw [e] at L; simpa using L))
  · exact ((tendsto_meanTo ρ.measure h o).eventually_lt_const l).mono fun n => lt_of_le_of_lt (by grw [Act.lenTo_pad_le (k n)])

theorem Parts.eventually_rks_lt (o : 0 ≤ s) (u : 0 ≤ t) (l : ρ.measure.real {x | x.len a ≤ .ofReal s} < c) :
    ∀ᶠ n : ℕ in atTop, rks (n * s + t) (ρ (p n) : E) < c := by
  have G : ∀ᶠ r in 𝓝[>] s, s < r := self_mem_nhdsWithin
  obtain ⟨r, L, g⟩ := (((tendsto_slope ρ.measure o (nhdsGT_le_nhdsNE s) (G.mono fun _ g => o.trans g.le) (.of_forall fun _ _ => G)).eventually_const_lt
    (sub_lt_sub_left l _)).and G).exists
  rw [lt_div_iff₀ (sub_pos.2 g), real_univ] at L
  filter_upwards [(((Act.tendsto_lenTo_pow h k r).sub (Act.tendsto_lenTo_pow h k s)).sub (tendsto_const_div_atTop_nhds_zero_nat t)).eventually_const_lt
    (L.trans_eq (sub_zero _).symm), tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n L N
  rw [← sub_div, ← sub_div, lt_div_iff₀ N] at L
  have A := lenTo_sub_le (s := n * s + t) (r := n * r + t) (by positivity) (by gcongr) (ρ.pad (p n) : E)
  rw [one_sub_rks_pad (by positivity)] at A
  refine lt_of_mul_lt_mul_left ?_ (mul_pos N (sub_pos.2 g)).le
  linarith [lenTo_sub_le (s := n * s) (by positivity) (le_add_of_nonneg_right u) (ρ.pad (p n) : E),
    mul_nonneg u (rks_nonneg (n * s) (ρ.pad (p n) : E)), lenTo_mono (s := n * r) (ρ.pad (p n) : E) (le_add_of_nonneg_right u)]

theorem Act.tendsto_rks_pow (l : 0 < s) (e : ρ.measure {x | x.len a = .ofReal s} = 0) :
    Tendsto (fun n : ℕ => rks (n * s) (ρ (p n) : E)) atTop (𝓝 (ρ.measure.real {x | x.len a ≤ .ofReal s})) := by
  refine tendsto_order.2 ⟨fun c q => ?_, fun c q => by simpa using eventually_rks_lt h k l.le le_rfl q⟩
  have G : ∀ᶠ r in 𝓝[<] s, 0 ≤ r ∧ r < s := Ico_mem_nhdsLT l
  obtain ⟨r, L, o, g⟩ := (((tendsto_slope ρ.measure l.le (nhdsLT_le_nhdsNE s) (G.mono fun _ => And.left)
    ((measure_eq_zero_iff_ae_notMem.1 e).mono fun _ => Not.elim)).eventually_lt_const (sub_lt_sub_left q _)).and G).exists
  rw [div_lt_iff_of_neg (sub_neg.2 g), real_univ] at L
  filter_upwards [((Act.tendsto_lenTo_pow h k r).sub (Act.tendsto_lenTo_pow h k s)).eventually_const_lt L,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n L N
  rw [← sub_div, lt_div_iff₀ N] at L
  have A := le_lenTo_sub (s := n * r) (r := n * s) (by positivity) (by gcongr) (ρ.pad (p n) : E)
  rw [one_sub_rks_pad (by positivity)] at A
  exact lt_of_mul_lt_mul_left (by linarith) (mul_pos N (sub_pos.2 g)).le

theorem Act.tendsto_rks_pow_const (l : 0 ≤ s) : Tendsto (fun n => rks s (ρ (p n) : E)) atTop (𝓝 (ρ.measure.real {x | x.len a = 0})) := by
  refine tendsto_order.2 ⟨fun c q => .of_forall fun n => ?_, fun c q => by simpa using eventually_rks_lt (c := c) h k le_rfl l (by simpa)⟩
  have M : MeasurableSet {x : Pt R | x.len a = 0} := Pt.measurable_len a (.singleton 0)
  have : 1 - rks 0 (ρ.pad (p n) : E) ≤ ρ.measure.real {x | x.len a = 0}ᶜ := le_of_tendsto (tendsto_lenTo_div_zero _) <| by
    filter_upwards [self_mem_nhdsWithin] with r (o : 0 < r)
    grw [div_le_iff₀ o, Act.lenTo_pad_le (k n), ← smul_eq_mul, ← integral_indicator_const _ M.compl]
    refine integral_mono_of_nonneg (.of_forall (by simp)) ((integrable_const r).indicator M.compl) (.of_forall fun x => ?_)
    by_cases e : x.len a = 0
    · simpa [e, x.len_isPow (h n)] using x.lenTo_le_len r (p n)
    · simpa [e] using x.lenTo_le o.le _
  rw [one_sub_rks_pad le_rfl, measureReal_compl M, real_univ] at this
  linarith [rks_mono (ρ (p n) : E) l]

end

theorem Act.measure_eq_of_rks_scale [HasConst R] {τ : Act R (𝒪 E')} (l : 0 ≤ c) (o : 0 < t)
    (e : ∀ a, a ⫫ z → ∀ s, rks s (τ a : E') = c * rks (s / t) (ρ a : E)) : τ.measure = ENNReal.ofReal c • ρ.measure.map (Pt.scale t) := by
  have := regular_map (μ := ρ.measure) (Pt.continuous_scale o)
  have := Measure.Regular.smul (μ := ρ.measure.map (Pt.scale t)) (x := .ofReal c) (by simp)
  refine Pt.measure_ext_min fun a s p => ?_
  choose b B P using fun n => exists_isPow a n (τ, ρ, z)
  simp only [apart_prod, forall_and] at P
  refine (ENNReal.toReal_eq_toReal_iff' (lintegral_min_ne_top _) (lintegral_min_ne_top _)).1 (tendsto_nhds_unique (Act.tendsto_lenTo_pow B P.1 s) ?_)
  convert (Act.tendsto_lenTo_pow B P.2.1 (s / t)).const_mul (c * t) using 2 with n
  · have u := e 1 one_apart 0
    rw [zero_div, rks_idem Act.coe_unit_mul le_rfl, rks_idem Act.coe_unit_mul le_rfl] at u
    rw [lenTo, lenTo, ← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_congr (g := fun r => c * (1 - rks (r / t) (ρ.pad (b n) : E))) fun r m => by
        have : 0 ≤ r := (uIcc_of_le (show 0 ≤ n * s by positivity) ▸ m).1
        simp only [one_sub_rks_pad this, one_sub_rks_pad (div_nonneg this o.le), u, e _ (P.2.2 n), mul_sub],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (1 - rks · (ρ.pad (b n) : E)) o.ne']
    simp [mul_div_assoc, mul_assoc]
  · rw [lintegral_smul_measure, lintegral_map (by fun_prop) (Pt.continuous_scale o).measurable]
    nth_rw 1 [← mul_div_cancel₀ s o.ne']
    simp [Pt.len_scale o, ENNReal.ofReal_mul o.le, ← mul_min, lintegral_const_mul', l, o.le, mul_assoc]

theorem Act.measure_eq_of_rks [HasConst R] {τ : Act R (𝒪 E')} (l : 0 ≤ c) (e : ∀ a, a ⫫ z → ∀ s, rks s (τ a : E') = c * rks s (ρ a : E)) :
    τ.measure = ENNReal.ofReal c • ρ.measure := by
  simpa [show Pt.scale (R := R) 1 = id from funext (by simp)] using Act.measure_eq_of_rks_scale (z := z) (ρ := ρ) (τ := τ) l one_pos (by simpa)

end QuaternionForms
