import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.SectionSupport
import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Jacquet

noncomputable section

open Filter Topology MeasureTheory FontaineMazurTheory.Automorphy.Hecke
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k l N d : ℕ} {y : G K (k + l)} {m : G K k × G K l}
  {u : Fin k → Fin l → Adele K} {e : Place K →₀ ℕ}

def embed (v : Place K) : v.adicCompletion K →+ Adele K := .mk' (fun x => (0, AutomorphicRepresentationsGL.upd v 0 x)) fun x y =>
  Prod.ext (add_zero _).symm <| AutomorphicRepresentationsGL.ext_ev fun w => by
    obtain rfl | ne := eq_or_ne w v
    exacts [by simp [AutomorphicRepresentationsGL.ev_update_self], by simp [AutomorphicRepresentationsGL.ev_update_ne ne]]

@[simp] theorem at_embed (x) : at_ v (embed v x) = x := AutomorphicRepresentationsGL.ev_update_self ..

theorem at_embed_ne {w} (ne : w ≠ v) (x) : at_ w (embed v x) = 0 := AutomorphicRepresentationsGL.ev_update_ne ne ..

@[fun_prop] theorem continuous_embed : Continuous (embed v) := by
  have : Continuous (AutomorphicRepresentationsGL.upd v 0) := AutomorphicRepresentationsGL.continuous_update_finiteAdele v (zero_mem _)
  exact continuous_const.prodMk this

def localPsi (v : Place K) : AddChar (v.adicCompletion K) ℂ := (psi K).compAddMonoidHom (embed v)

variable (K) in
theorem eventually_unramified : ∀ᶠ N in divisible, ∀ v : Place K, ¬Divides v N → IsUnramified (localPsi v) := by
  filter_upwards [(eventually_all_finite (eventually_cofinite.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)))).2 fun v _ =>
    (tendsto_norm_natCast v).eventually_lt_const one_pos] with N h v hv
  obtain ⟨a, x, le, ne⟩ := not_not.1 fun k => hv (norm_natCast_lt_one_iff.1 (h v k))
  have eq (x) : localPsi v x = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v x := by
    simp [localPsi, embed, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update, LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI]
  exact ⟨continuous_psi.comp continuous_embed, fun x h => by simp [eq, a x h], x, le, fun h => ne (Circle.ext ((eq x).symm.trans h))⟩

theorem single_upper_eq (x : Fin n → Fin n → v.adicCompletion K) : single v (upper x) = upper fun i j => embed v (x i j) := by
  refine ext_components ((infinite_single _).trans ((map_upper _ _).trans upper_zero).symm) fun w => ?_
  conv_rhs => rw [component, map_upper]
  obtain rfl | ne := eq_or_ne w v
  exacts [by simp, by simp only [component_single_ne ne, at_embed_ne ne]; exact upper_zero.symm]

theorem single_unipotent {g : Local v n} (h : g ∈ unipotent n _) :
    single v g ∈ unipotent n (Adele K) ∧ psi K (superSum (single v g).val) = localPsi v (superSum g.val) := by
  obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 h
  rw [single_upper_eq, superSum_upper, superSum_upper]
  exact ⟨upper_mem _, congrArg (psi K) (by simp [superSum, apply_ite (embed v)])⟩

structure IsModel (N : ℕ) (β : Place K → Fin n → ℂ) (W : G K n → ℂ) : Prop where
  continuous : Continuous W
  bounded : ∃ M, ∀ g, ‖W g‖ ≤ M
  level : OfLevel N W
  ne_zero : ∀ v, ¬Divides v N → ∀ i, β v i ≠ 0
  eigen : ∀ v, ¬Divides v N → IsEigenAt v (β v) W
  transforms : ∀ u ∈ unipotent n (Adele K), ∀ g, W (u * g) * psi K (superSum u.val) = W g

theorem IsModel.local {β : Place K → Fin n → ℂ} {W : G K n → ℂ} (h : IsModel N β W) (hv : ¬Divides v N) {g : G K n}
    (one : component v g = 1) : Eigen (fun i => .mk0 _ (h.ne_zero v hv i)) (fun y => W (g * single v y)) ∧
      Transforms (localPsi v) fun y => W (g * single v y) := by
  refine ⟨⟨(h.eigen v hv).fixed g, fun r _ le y => ?_⟩, fun u hu y => ?_⟩
  · rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm, sqrtCard_eq]
    simpa only [heckeAt, diagonal_uniformizer_eq_torusAt, Science.SphericalFunctions.heckeOperator, map_mul, mul_assoc, root, Units.val_mk0] using
      (h.eigen v hv).eq _ (unif_unif v) r le (g * single v y)
  · simp only [map_mul, ← (commute_single one u).left_comm, ← (single_unipotent hu).2, h.transforms _ (single_unipotent hu).1]

def part (v : Place K) : (Fin k → Fin l → Adele K) →+ Fin k → Fin l → v.adicCompletion K :=
  ((at_ v).toAddMonoidHom.compLeft _).compLeft _

def put (v : Place K) : (Fin k → Fin l → v.adicCompletion K) →+ Fin k → Fin l → Adele K := ((embed v).compLeft _).compLeft _

@[fun_prop] theorem continuous_part : Continuous (part (k := k) (l := l) v) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_at v).comp (continuous_apply_apply i j)

@[fun_prop] theorem continuous_localEmbedding₆ : Continuous (put (k := k) (l := l) v) :=
  continuous_pi fun i => continuous_pi fun j => continuous_embed.comp (continuous_apply_apply i j)

variable {w : Fin k → Fin l → v.adicCompletion K}

@[simp] theorem component_localEmbedding_self₂ : part v (put v w) = w := funext₂ fun _ _ => at_embed _

theorem part_put_eq_zero_of_ne {v'} (ne : v' ≠ v) : part v' (put v w) = 0 := funext₂ fun _ _ => at_embed_ne ne _

theorem component_shear : component v (shear u) = shear (part v u) := map_shear _ _

theorem shear_put_eq_single : shear (put v w) = single v (shear w) := by
  refine ext_components (((map_shear _ _).trans shear_zero).trans (infinite_single _).symm) fun v' => ?_
  obtain rfl | ne := eq_or_ne v' v
  exacts [by simp [component_shear], by simp [component_shear, part_put_eq_zero_of_ne ne, component_single_ne ne]]

theorem shear_add_put_mul (one : component v y = 1) : shear (u + put v w) * y = shear u * y * single v (shear w) := by
  rw [shear_add, shear_put_eq_single, (commute_single one _).right_comm]

theorem integral_place (μ : Measure (Fin k → Fin l → v.adicCompletion K)) [μ.IsAddHaarMeasure] {H : _ → ℂ}
    (int : Integrable H (radicalMeasure K k l)) : (∫ u, H u ∂radicalMeasure K k l) * μ.real (Metric.closedBall 0 1) =
      ∫ u, (∫ w, H (u - put v (part v u) + put v w) ∂μ) * (Metric.closedBall 0 1).indicator 1 (-part v u)
        ∂radicalMeasure K k l := by
  have m₁ : MeasurePreserving (fun x : _ × _ => (x.1, -part v x.1 + x.2)) ((radicalMeasure K k l).prod μ) (.prod _ μ) :=
    (MeasurePreserving.id _).skew_product (g := fun u w => -part v u + w)
      ((continuous_part.measurable.comp measurable_fst).neg.add measurable_snd) (.of_forall fun _ => map_add_left_eq_self ..)
  have m₂ : MeasurePreserving (fun x : _ × _ => (x.1, put v x.1 + x.2)) (μ.prod (radicalMeasure K k l)) (μ.prod (radicalMeasure K k l)) :=
    (MeasurePreserving.id _).skew_product (g := fun w u => put v w + u)
      ((continuous_localEmbedding₆.measurable.comp measurable_fst).add measurable_snd) (.of_forall fun _ => map_add_left_eq_self ..)
  have keep := m₁.comp (Measure.measurePreserving_swap.comp (m₂.comp Measure.measurePreserving_swap))
  have int' := int.mul_prod ((integrableOn_const (μ := μ) (C := (1 : ℂ)) (s := Metric.closedBall 0 1)
    measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall)
  have h := (integral_map keep.aemeasurable (keep.map_eq.symm ▸ int'.1)).trans (integral_prod _ (keep.integrable_comp_of_integrable int'))
  rw [keep.map_eq, integral_prod_mul, integral_indicator_const _ measurableSet_closedBall, Complex.real_smul, mul_one] at h
  refine h.trans (integral_congr_ae (.of_forall fun u => ?_))
  dsimp only
  rw [← integral_mul_const, ← integral_add_left_eq_self _ (-part v u)]
  congr 1; ext w
  simp only [Function.comp_apply, Prod.swap_prod_mk, map_add, map_neg, component_localEmbedding_self₂]
  congr 2 <;> abel

variable (k l) in
def piece (N : ℕ) (e : Place K →₀ ℕ) : Set (Fin k → Fin l → Adele K) :=
  {u | ∀ v, (if Divides v N then 0 else grade (shear (part v u))) = e v}

theorem measurableSet_piece : MeasurableSet (piece k l N e) := by
  rw [piece, Set.setOf_forall]
  exact (isClosed_iInter fun v => isClosed_eq (continuous_const.if_const _
    ((continuous_of_fixed grade_mul_right).comp (continuous_shear.comp continuous_part))) continuous_const).measurableSet

theorem grade_shear_eq_zero : grade (shear w) = 0 ↔ shear w ∈ RamanujanSelberg.KO v (k + l) := by
  refine ⟨fun h => shear_mem_maximalCompact_iff.2 (by simpa [h] using (grade_shear_bound w 0).2), fun h => ?_⟩
  have p : HasLevi (shear w * (shear w)⁻¹) 1 := by rw [mul_inv_cancel]; exact hasLevi_one
  rw [p.grade_eq (inv_mem h), Prod.snd_one, order_one]

theorem mem_piece_zero : u ∈ piece k l N 0 ↔ shear u ∈ unitsOff K (k + l) N :=
  forall_congr' fun v => by simp [grade_shear_eq_zero, component_shear]

theorem exists_piece (N : ℕ) (u : Fin k → Fin l → Adele K) : ∃ e, ∀ e', u ∈ piece k l N e' ↔ e' = e := by
  refine ⟨.ofSupportFinite (fun v => if Divides v N then 0 else (grade (shear (part v u))).toNat)
    (eventually_cofinite.1 ((eventually_component_mem (shear u)).mono fun v h => ?_)), fun e' => ?_⟩
  · rw [component_shear, ← grade_shear_eq_zero] at h; simp [h]
  refine (forall_congr' fun v => ?_).trans Finsupp.ext_iff.symm
  have := (grade_shear_bound (part v u) 0).1
  rw [step_zero, mul_one] at this
  change _ ↔ e' v = if Divides v N then 0 else (grade (shear (part v u))).toNat
  split_ifs <;> omega

theorem piece_eq_empty (hv : Divides v N) (hd : d ≠ 0) : piece k l N (.single v d + e) = ∅ :=
  Set.eq_empty_of_forall_notMem fun u h => by have := h v; simp [hv] at this; omega

theorem add_put_mem_piece_iff (hv : ¬Divides v N) (he : e v = 0) (hu : part v u = 0) :
    u + put v w ∈ piece k l N (.single v d + e) ↔ grade (shear w) = d ∧ u ∈ piece k l N e := by
  refine ⟨fun h => ⟨by simpa [hv, hu, he] using h v, fun v' => ?_⟩, fun h v' => ?_⟩ <;> obtain rfl | ne := eq_or_ne v' v
  · rw [grade_shear_eq_zero.2 (by simp [hu]), he]; simp
  · simpa [part_put_eq_zero_of_ne ne, ne.symm] using h v'
  · simpa [hv, hu, he] using h.1
  · simpa [part_put_eq_zero_of_ne ne, ne.symm] using h.2 v'

variable (K l) in
structure IsLarge (N : ℕ) : Prop where
  le : 40 ≤ N
  unramified : ∀ v : Place K, ¬Divides v N → IsUnramified (localPsi v)
  degree_ge : ∀ g : G K l, Close N g → -1 ≤ degree g

variable (K l) in
theorem eventually_isLarge : ∀ᶠ N in divisible, IsLarge K l N := by
  filter_upwards [eventually_ge_nat 40, eventually_unramified K, eventually_close K l
    ((continuous_degree.tendsto' 1 0 degree_one).eventually_const_le neg_one_lt_zero)] with N a b c using ⟨a, b, c⟩

structure IsWeight (A : ℝ × ℝ → ℂ) : Prop where
  continuous : Continuous A
  compact : HasCompactSupport A

variable {A : ℝ × ℝ → ℂ} {β : Place K → Fin k → ℂ} {τ : Place K → Fin l → ℂ} {W₁ : G K k → ℂ} {W₂ : G K l → ℂ}

theorem IsWeight.shift (h : IsWeight A) (t) : IsWeight fun s => A (s + t) :=
  ⟨h.1.comp (continuous_add_const t), h.2.comp_homeomorph (.addRight t)⟩

theorem IsWeight.spread (h : IsWeight A) (X) (c : (Place K →₀ ℕ) → ℂ) (d) : IsWeight (spread X c d A) := by
  unfold Eisenstein.spread
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ IsWeight (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) ⟨continuous_const, .zero⟩
    fun e _ => ⟨(h.shift _).1.const_mul _, (h.shift _).2.mul_left⟩

theorem IsWeight.bounded (h : IsWeight A) (h₁ : ∃ M, ∀ g, ‖W₁ g‖ ≤ M) (h₂ : ∃ M, ∀ g, ‖W₂ g‖ ≤ M) :
    ∃ M, ∀ g, ‖sec N (product W₁ W₂ A) g‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((show Continuous (modulus k l) by unfold modulus; fun_prop).mul h.1).bounded_above_of_compact_support h.2.mul_left
  have le (m) : ‖product W₁ W₂ A m‖ ≤ M * (h₁.choose * h₂.choose) :=
    norm_mul_le_of_le (hM _) (norm_mul_le_of_le (h₁.choose_spec _) (h₂.choose_spec _))
  exact ⟨_, fun g => norm_sec_le ((norm_nonneg _).trans (le 1)) fun m _ => le m⟩

theorem integrable_of_support {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} {s : Set X} {M : ℝ} (hf : Measurable f)
    (le : ∀ x, ‖f x‖ ≤ M) (sub : ∀ x, f x ≠ 0 → x ∈ s) (fin : μ s ≠ ⊤) : Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset sub).1 (μ.integrableOn_of_bounded fin hf.aestronglyMeasurable (.of_forall le))

def integrand (N : ℕ) (F : G K k × G K l → ℂ) (y : G K (k + l)) (u : Fin k → Fin l → Adele K) : ℂ :=
  sec N F (shear u * y) * psi K (corner u)

def inverse (N : ℕ) (β : Place K → Fin k → ℂ) (τ : Place K → Fin l → ℂ) (e : Place K →₀ ℕ) : ℂ :=
  Real.exp (-logNorm e) * invCoefficient (tensor (off N τ) β⁻¹) e

open Polynomial in
theorem inverse_step (he : e v = 0) : inverse N β τ (.single v d + e) =
    (∏ i, ∏ j, (1 - C ((RamanujanSelberg.q v : ℂ)⁻¹ * (off N τ v j * (β v i)⁻¹)) * X)).coeff d * inverse N β τ e := by
  have const (c z : ℂ) : PowerSeries.rescale c (.C z) = .C z := by
    ext i; by_cases h : i = 0 <;> simp [PowerSeries.coeff_C, h]
  simp only [inverse, invCoefficient, Real.exp_neg, exp_logNorm_step]
  rw [prod_step (by simp) he, mul_inv, Complex.ofReal_mul, mul_mul_mul_comm]
  congr 1
  rw [← inv_pow, Complex.ofReal_pow, ← PowerSeries.coeff_rescale, ← coeff_coe, ← coeToPowerSeries.ringHom_apply,
    Fintype.prod_prod_type_right]
  simp only [map_prod, map_sub, map_one, map_mul, const, PowerSeries.rescale_X]
  congr! 4
  simp [tensor]; ring

section

variable (hN : IsLarge K l N) (hy : y ∈ near K (k + l) N) (one : ∀ v, component v y = 1)
include hN hy one

theorem exists_compact_piece (e : Place K →₀ ℕ) :
    ∃ T, IsCompact T ∧ ∀ u ∈ piece k l N e, ∀ m, Lies N (shear u * y) m → u ∈ T ∧ logNorm e ≤ degree m.2 + 1 := by
  induction e using ideal_induction with
  | zero =>
    refine ⟨_, isCompact_preimage_shear (isCompact_ball two_pos), fun u hu m h => ?_⟩
    obtain ⟨a, -, b⟩ := h.close (by linarith [hN.le]) hy (mem_piece_zero.1 hu)
    have : (40 : ℝ) ≤ N := mod_cast hN.le
    exact ⟨a.1.mem_ball (by nlinarith [a.2]) le_rfl, by rw [logNorm_zero]; linarith [hN.degree_ge _ b]⟩
  | step v d e he hd ih =>
    by_cases hv : Divides v N
    · exact ⟨∅, by simp [piece_eq_empty hv hd]⟩
    obtain ⟨T, compact, ih⟩ := ih
    refine ⟨_, compact.add ((isCompact_closedBall 0 (RamanujanSelberg.q v ^ d)).image (continuous_localEmbedding₆ (v := v))), fun u hu m h => ?_⟩
    obtain ⟨u, w, zero, rfl⟩ : ∃ u₀ w, part v u₀ = 0 ∧ u = u₀ + put v w := ⟨u - put v (part v u), part v u, by simp, by simp⟩
    obtain ⟨gr, hu⟩ := (add_put_mem_piece_iff hv he zero).1 hu
    rw [shear_add_put_mul (one v)] at h
    obtain ⟨_, h₀⟩ := h.of_mul_away (single_mem_away hv _)
    obtain ⟨m₀, h₀, -, -, all⟩ := h₀.exists_single hv (by simp [component_shear, zero, one])
    obtain ⟨mem, le⟩ := ih u hu m₀ h₀
    refine ⟨Set.add_mem_add mem ⟨w, by simpa [gr] using (grade_shear_bound w 0).2, rfl⟩, ?_⟩
    rw [show degree m.2 = _ from OfLevel₂.eq (F := fun m => degree m.2) ⟨fun _ _ _ _ _ => rfl, fun _ => ofLevel_degree⟩ (all _) h]
    simp only [degree_mul, degree_single, show order _ = _ from gr, logNorm_add, logNorm_single, Int.cast_natCast]
    linarith

theorem exists_compact_support (hA : IsWeight A) : ∃ T, IsCompact T ∧ ∀ u m, Lies N (shear u * y) m → A (degrees m) ≠ 0 → u ∈ T := by
  obtain ⟨D, hD⟩ := hA.2.bddAbove_image continuous_snd.continuousOn
  choose T compact hT using exists_compact_piece hN hy one
  refine ⟨_, (below K (D + 1)).isCompact_biUnion fun e _ => compact e, fun u m h ne => ?_⟩
  obtain ⟨e, he⟩ := exists_piece N u
  obtain ⟨mem, le⟩ := hT e u ((he e).2 rfl) m h
  exact Set.mem_biUnion (mem_below.2 (le.trans (add_le_add_left (hD ⟨_, subset_tsupport _ ne, rfl⟩) 1))) mem

variable (h₁ : IsModel N β W₁) (h₂ : IsModel N τ W₂)
include h₁ h₂

theorem integrable_integrand (hA : IsWeight A) : Integrable (integrand N (product W₁ W₂ A) y) (radicalMeasure K k l) := by
  obtain ⟨T, compact, sub⟩ := exists_compact_support hN hy one hA
  obtain ⟨M, hM⟩ := hA.bounded (N := N) h₁.bounded h₂.bounded
  refine integrable_of_support (((measurable_sec (by linarith [hN.le]) (ofLevel_product h₁.level h₂.level A)
    (continuous_product h₁.1 h₂.1 hA.1)).comp (continuous_shear.mul_const y).measurable).mul
    (continuous_psi.comp continuous_corner).measurable) (fun u => norm_mul_le_of_le (hM _) (norm_psi _).le) (fun u ne => ?_)
    compact.measure_ne_top
  obtain ⟨m, h, ne⟩ := exists_of_sec_ne_zero (left_ne_zero_of_mul ne)
  exact sub u m h (weight_ne_zero ne)

open Polynomial in
omit hy in
private theorem inner_integral (μ : Measure (Fin k → Fin l → v.adicCompletion K)) [μ.IsAddHaarMeasure] (hv : ¬Divides v N)
    (he : e v = 0) (zero : part v u = 0) (d : ℕ) (A) :
    ∫ w, (piece k l N (.single v d + e)).indicator (integrand N (product W₁ W₂ A) y) (u + put v w) ∂μ =
      (∏ i, ∏ j, (1 - C ((RamanujanSelberg.q v : ℂ)⁻¹ * (τ v j * (β v i)⁻¹)) * X)).coeff d * (μ.real (Metric.closedBall 0 1) *
        (piece k l N e).indicator (integrand N (product W₁ W₂ fun s => A (s + (d * Real.log (RamanujanSelberg.q v)) • (-1, 1))) y) u) := by
  simp only [Set.indicator_apply, add_put_mem_piece_iff hv he zero, integrand, shear_add_put_mul (one v)]
  by_cases hu : u ∈ piece k l N e
  swap; · simp [hu]
  by_cases h : ∃ m, Lies N (shear u * y) m
  swap
  · have (g : Local v (k + l)) : ¬∃ m, Lies N (shear u * y * single v g) m := fun ⟨_, e⟩ => h (e.of_mul_away (single_mem_away hv _))
    simp [sec_eq_zero h, sec_eq_zero (this _)]
  obtain ⟨m, h, o₁, o₂, all⟩ := h.choose_spec.exists_single hv (by simp [component_shear, zero, one])
  have level := ofLevel_product h₁.level h₂.level
  have J := congrArg (modulus k l (degrees m) * A (degrees m + (d * Real.log (RamanujanSelberg.q v)) • (-1, 1)) * psi K (corner u) * ·)
    (integral_slice μ (hN.unramified v hv) (h₁.local hv o₁).1 (h₂.local hv o₂).1 (h₁.local hv o₁).2 (h₂.local hv o₂).2 d)
  simp only [← integral_const_mul, map_one, mul_one, Units.val_mk0] at J
  simp only [hu, and_true, if_true, sec_eq (level _) h, sec_eq (level _) (all _)]
  refine (integral_congr_ae (.of_forall fun w => ?_)).trans (J.trans (by simp only [product]; ring))
  simp only [slice]
  split_ifs with gr
  swap; · simp
  have d₂ : order (leviPart (shear w)).2 = d := gr
  have d₁ : order (leviPart (shear w)).1 = -d := by
    obtain ⟨κ, hκ, p⟩ := leviPart_spec (shear w)
    have : order (shear w * κ) = order (leviPart (shear w)).1 + order (leviPart (shear w)).2 := by
      rw [order_eq_iff, p.det, norm_mul, Hecke.norm_det, Hecke.norm_det, neg_add, zpow_add₀ (q_pos v).ne']
    rw [order_mul, order_unipotent (shear_mem w), (mem_maximalCompact_iff_order_eq_zero.1 hκ).2] at this
    omega
  have deg : degrees (m.1 * single v (leviPart (shear w)).1, m.2 * single v (leviPart (shear w)).2) =
      degrees m + (d * Real.log (RamanujanSelberg.q v)) • (-1, 1) := by simp [degrees, degree_single, d₁, d₂]
  have mod : modulus k l (degrees m + (d * Real.log (RamanujanSelberg.q v)) • (-1, 1)) = modulus k l (degrees m) * localModulus (leviPart (shear w)) := by
    simp only [modulus, localModulus, root_eq_exp, d₁, d₂, Complex.ofReal_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; simp; ring
  have char : psi K (corner (put v w)) = localPsi v (corner w) := by rw [corner, shear_put_eq_single]; exact (single_unipotent (shear_mem w)).2
  simp only [product, deg, mod, corner_add, AddChar.map_add_eq_mul, char, induced]
  ring

theorem integral_piece (e : Place K →₀ ℕ) (hA : IsWeight A) :
    ∫ u in piece k l N e, integrand N (product W₁ W₂ A) y u ∂radicalMeasure K k l = inverse N β τ e *
      ∫ u in piece k l N 0, integrand N (product W₁ W₂ fun s => A (s + logNorm e • (-1, 1))) y u ∂radicalMeasure K k l := by
  induction e using ideal_induction generalizing A with
  | zero => simp only [logNorm_zero, zero_smul, add_zero]; simp [inverse, invCoefficient]
  | step v d e he hd ih =>
    rw [inverse_step he, off]
    split_ifs with hv
    · simp [piece_eq_empty hv hd, Polynomial.coeff_one, hd]
    have hA' := hA.shift ((d * Real.log (RamanujanSelberg.q v)) • (-1, 1))
    simp only [logNorm_add, logNorm_single, add_comm _ (logNorm e), add_smul, ← add_assoc]
    obtain ⟨μ, _⟩ : ∃ μ : Measure (Fin k → Fin l → v.adicCompletion K), μ.IsAddHaarMeasure := ⟨.addHaar, inferInstance⟩
    rw [mul_assoc, ← ih hA', ← integral_indicator measurableSet_piece, ← integral_indicator measurableSet_piece]
    refine mul_right_cancel₀ (b := (μ.real (Metric.closedBall 0 1) : ℂ)) (Complex.ofReal_ne_zero.2
      (ENNReal.toReal_pos (Metric.measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne).ne') ?_
    rw [mul_assoc, integral_place μ ((integrable_integrand hN hy one h₁ h₂ hA).indicator measurableSet_piece),
      integral_place μ ((integrable_integrand hN hy one h₁ h₂ hA').indicator measurableSet_piece), ← integral_const_mul]
    congr 1; ext u
    have h := inner_integral hN one h₁ h₂ μ (u := u - put v (part v u)) hv he (by simp)
    have h₀ := h 0
    simp only [Finsupp.single_zero, zero_add, Nat.cast_zero, zero_mul, zero_smul, add_zero, Polynomial.coeff_zero_prod,
      Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_mul_X_zero, sub_zero, Finset.prod_const_one, one_mul] at h₀
    rw [h, h₀, mul_assoc]

theorem integral_integrand (hA : IsWeight A) {X : ℝ} (hX : ∀ s, A s ≠ 0 → s.2 + 1 ≤ X) :
    ∫ u, integrand N (product W₁ W₂ A) y u ∂radicalMeasure K k l =
      ∫ u in piece k l N 0, integrand N (product W₁ W₂ (spread X (inverse N β τ) (-1, 1) A)) y u ∂radicalMeasure K k l := by
  have split (u) : integrand N (product W₁ W₂ A) y u = ∑ e ∈ below K X, (piece k l N e).indicator (integrand N (product W₁ W₂ A) y) u := by
    obtain ⟨e, he⟩ := exists_piece N u
    obtain ⟨_, -, hT⟩ := exists_compact_piece hN hy one e
    simp only [Set.indicator_apply, he, Finset.sum_ite_eq', left_eq_ite_iff]
    refine not_imp_comm.1 fun ne => ?_
    obtain ⟨m, h, ne⟩ := exists_of_sec_ne_zero (left_ne_zero_of_mul ne)
    exact mem_below.2 ((hT u ((he e).2 rfl) m h).2.trans (hX _ (weight_ne_zero ne)))
  rw [integral_congr_ae (.of_forall split),
    integral_finsetSum _ fun e _ => (integrable_integrand hN hy one h₁ h₂ hA).indicator measurableSet_piece]
  simp only [integral_indicator measurableSet_piece, integral_piece hN hy one h₁ h₂ _ hA, ← integral_const_mul]
  rw [← integral_finsetSum _ fun e _ => (integrable_integrand hN hy one h₁ h₂ (hA.shift _)).restrict.const_mul _]
  congr 1; ext u
  unfold integrand sec
  split_ifs
  · simp only [product, spread, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

end

end FontaineMazurTheory.Automorphy.Eisenstein
