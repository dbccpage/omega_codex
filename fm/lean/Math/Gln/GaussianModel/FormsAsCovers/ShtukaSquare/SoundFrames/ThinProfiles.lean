import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Volumes
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.ThinJets
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Cells

noncomputable section
namespace FormsAsCovers.Blur.Sound
open Grand Filter Topology MeasureTheory 𝔸 Matrix Set Grand.Chain ProbabilityTheory
open Maass (Profile)
open Curves (V)
open scoped Pointwise

variable {n : ℕ} {B U Q : Set (V n)} {δ ε : ℝ} {ν : Measure (V n)}

theorem exists_sub_box (c : IsCompact B) : ∃ r > 0, ∃ q ≠ 0, B ⊆ box r q := by
  obtain ⟨r, p, le⟩ := (c.image continuous_real).isBounded.exists_pos_norm_le
  have : ∀ᶠ N : ℕ in divisible, ∀ x ∈ B, finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ := by
    refine c.induction_on (by simp) (fun _ _ l h => h.mono fun _ h x m => h x (l m)) (fun _ _ a b => (a.and b).mono fun _ h x m => m.elim (h.1 x) (h.2 x)) fun x _ =>
      ⟨_, mem_nhdsWithin_of_mem_nhds ((continuous_sub_right x).tendsto' x 0 (sub_self x) (box_mem_nhds one_pos one_ne_zero)), ?_⟩
    filter_upwards [divisible_ne_zero, eventually_mem_lattice (finite x)] with N o a y b
    simpa using add_mem a (one_le_lattice o b.2)
  obtain ⟨N, o, mem⟩ := (divisible_ne_zero.and this).exists
  exact ⟨r, p, (N : ℚ)⁻¹, by simpa, fun x m => ⟨le _ ⟨x, m, rfl⟩, mem x m⟩⟩

theorem real_box {R : ℝ} (p : 0 < R) (q) : volume.real (box R q : Set (V n)) = R ^ n * volume.real (box 1 q : Set (V n)) := by
  have := integral_idele_smul (idele (.mk0 R p.ne') 1) ((box R q : Set (V n)).indicator (1 : V n → ℝ))
  have e (x : V n) : (box R q).indicator (1 : V n → ℝ) ((idele (.mk0 R p.ne') 1).1 • x) = (box 1 q).indicator 1 x := by
    classical
    rw [idele_smul]; simp [indicator_apply, box, norm_smul, abs_of_pos p, p]
  simp only [e, integral_indicator_one (isCompact_box ..).measurableSet] at this
  simp [this, inorm_idele, abs_of_pos p, p.ne']

theorem exists_far (c : IsCompact B) (p : 0 < δ) : ∃ ν, Curves.Far B δ ν := by
  obtain ⟨r, r₀, q, z, sub⟩ := exists_sub_box c
  obtain ⟨R, near, R₀⟩ := ((((tendsto_id.const_div_atTop r).add_const 1).pow n).eventually_le_const (u := 1 + δ) (by simpa) |>.and (eventually_gt_atTop 0)).exists
  have fin (R : ℝ) : volume (box R q : Set (V n)) ≠ ⊤ := (isCompact_box ..).measure_ne_top
  have pos : volume (box (r + R) q : Set (V n)) ≠ 0 := (Measure.measure_pos_of_mem_nhds _ (box_mem_nhds (by positivity) z)).ne'
  have mono : (box R q : Set (V n)) ⊆ box (r + R) q := fun x m => ⟨by linarith [m.1], m.2⟩
  have grow : volume.real (box (r + R) q : Set (V n)) ≤ (1 + δ) * volume.real (box R q : Set (V n)) := by
    grw [← near, real_box R₀, real_box (by positivity), ← mul_assoc, ← mul_pow, add_mul, id, div_mul_cancel₀ _ R₀.ne', one_mul]
  refine ⟨volume[|box (r + R) q], cond_isProbabilityMeasure_of_finite pos (fin _), fun {S} m u b => ?_⟩
  have val (S : Set (V n)) : (volume[|box (r + R) q]).real S = volume.real (box (r + R) q ∩ S) / volume.real (box (r + R) q : Set (V n)) := by
    simp [Measure.real, cond_apply (isCompact_box ..).measurableSet, div_eq_inv_mul]
  have P : 0 < volume.real (box (r + R) q : Set (V n)) := ENNReal.toReal_pos pos (fin _)
  rw [val, val, div_add' _ _ _ P.ne', div_le_div_iff_of_pos_right P]
  have inner : volume.real (box R q ∩ S) ≤ volume.real (box (r + R) q ∩ (· + u) ⁻¹' S) := by
    rw [Measure.real, ← measure_preimage_add_right _ u]
    refine measureReal_mono (fun x m => ⟨⟨?_, by simpa using sub_mem m.1.2 (sub b).2⟩, m.2⟩) (measure_ne_top_of_subset inter_subset_left (fin _))
    linarith [norm_le_add_norm_add (real x) (real u), map_add real x u ▸ m.1.1, (sub b).1]
  have := (measureReal_mono (μ := volume) (s₁ := box (r + R) q ∩ S) (s₂ := box R q ∩ S ∪ box (r + R) q \ box R q) (by grind)
    (measure_ne_top_of_subset (by grind) (fin (r + R)))).trans (measureReal_union_le ..)
  rw [measureReal_sdiff mono (isCompact_box ..).measurableSet (fin _)] at this
  nlinarith [measureReal_mono (μ := volume) mono (fin _)]

theorem exists_cells [IsProbabilityMeasure ν] {S : Set (V n)} (lt : ν.real Sᶜ < ε) (m : U ∈ 𝓝 0) : ∃ (ι : Type) (_ : Fintype ι) (cell : V n → ι) (pt : ι → V n) (ok : ι → Prop),
    (∀ i, MeasurableSet (cell ⁻¹' {i})) ∧ (∀ i, ok i → pt i ∈ S) ∧ (∀ x, ok (cell x) → x - pt (cell x) ∈ U) ∧ ν.real {x | ¬ok (cell x)} ≤ ε := by
  classical
  let O (a : S) := (· - a.1) ⁻¹' interior U
  have o (a) : IsOpen (O a) := isOpen_interior.preimage (by fun_prop)
  obtain ⟨K, sub, c, small⟩ := (isOpen_iUnion o).measurableSet.exists_isCompact_sdiff_lt (measure_ne_top ν _) (ENNReal.ofReal_pos.2 (sub_pos.2 lt)).ne'
  obtain ⟨F, cover⟩ := c.elim_finite_subcover O o sub
  refine ⟨Set F, inferInstance, fun x => {a | x ∈ O a}, fun s => if h : s.Nonempty then h.some.1 else 0, Set.Nonempty,
    fun s => measurable_set_iff.2 (fun a : F => (o a).measurableSet.mem) (measurableSet_singleton s), by simp +contextual,
    fun x h => by simpa only [h, dite_true] using interior_subset h.some_mem, ?_⟩
  refine (measureReal_mono (μ := ν) (s₁ := {x | ¬{a : F | x ∈ O a}.Nonempty}) (s₂ := Sᶜ ∪ (⋃ a, O a) \ K) fun x h => or_iff_not_imp_left.2 fun s => ⟨mem_iUnion.2 ⟨⟨x, not_not.1 s⟩, by simpa [O, mem_interior_iff_mem_nhds]⟩,
    fun k => let ⟨a, f, m⟩ := mem_iUnion₂.1 (cover k); h ⟨⟨a, f⟩, m⟩⟩).trans ((measureReal_union_le ..).trans ?_)
  exact le_sub_iff_add_le'.1 (ENNReal.toReal_lt_of_lt_ofReal small).le

variable [NeZero n]

theorem far_mono {B' δ'} (h : Curves.Far B δ ν) (s : B' ⊆ B) (l : δ ≤ δ') : Curves.Far B' δ' ν := ⟨h.prob, fun m u b => by linarith [h.le m u (s b)]⟩

theorem exists_apart (c : IsCompact Q) (p : 0 < ε) : ∃ B, IsCompact B ∧ ∀ ν, Curves.Far B (ε / 2) ν → ∀ {k} {i j : Fin k}, i ≠ j →
    (Measure.pi fun _ => ν).real {x : Fin k → V n | x j - x i ∈ Q} ≤ ε := by
  obtain ⟨B, b, large⟩ := Curves.exists_large n (volume.real Q / (ε / 2))
  refine ⟨B, b, fun ν far k i j ne => ENNReal.toReal_le_of_le_ofReal p.le ?_⟩
  have := far.prob
  have m : MeasurableSet {x : V n × V n | x.2 - x.1 ∈ Q} := (measurable_snd.sub measurable_fst) c.measurableSet
  have ind := ((iIndepFun_pi (μ := fun _ : Fin k => ν) fun _ => aemeasurable_id).indepFun ne).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  simp only [id, fun i => (measurePreserving_eval (fun _ : Fin k => ν) i).map_eq] at ind
  refine (Measure.map_apply (f := fun x : Fin k → V n => (x i, x j)) (by fun_prop) m).ge.trans ?_
  rw [ind, Measure.prod_apply m]
  refine lintegral_le_const (.of_forall fun w => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) p.le).2 ?_)
  have := Curves.TranslateVolumeLe.far (M := volume.real Q) (S := (· - w) ⁻¹' Q) (fun u => (measure_mono (t := (u - w + ·) ⁻¹' Q) fun a m => by simpa [sub_add_eq_add_sub] using m.2).trans
    (by rw [measure_preimage_add, ofReal_measureReal c.measure_ne_top])) far b (measurable_sub_const w c.measurableSet) measureReal_nonneg
  have P := large.trans_le' (show 0 ≤ _ by positivity)
  rw [div_lt_iff₀ (by positivity)] at large
  change ν.real ((· - w) ⁻¹' Q) ≤ ε; nlinarith

theorem exists_thin [HasField n] {α₀ : Profile (FarGroup n)} (pos : 0 < α₀.mass) {W : ℝ} (w : 0 < W) (m : U ∈ 𝓝 0) (p : 0 < ε) :
    ∃ α, Thin.Fits W α₀ α ∧ Equation.IsThin α₀ U α ∧ 0 < α.mass ∧ α.mass ≤ ε := by
  obtain ⟨r, r₀, q, z, sub⟩ := exists_sub_box (α₀.hasCompactSupport.comp_homeomorph shift)
  obtain ⟨R, R₀, N, o, small⟩ := exists_box_subset m
  have z' : N / q ≠ 0 := by positivity
  have lim := ((continuous_id.div_const |((N / q : ℚ) : ℝ)|).pow n |>.mul_const α₀.mass).tendsto' 0 0 (by simp [NeZero.ne n])
  obtain ⟨s, ⟨light, short⟩, (s₀ : 0 < s)⟩ := ((((lim.eventually_le_const (lt_min p (half_pos w))).and (eventually_le_nhds (div_pos R₀ r₀))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨g, det, act⟩ : ∃ g : GL (Fin n) 𝔸, absDet g = (s / |((N / q : ℚ) : ℝ)|) ^ n ∧ ∀ u, g.1 *ᵥ u = 𝔸.vec (s • real u) ((N / q : ℚ) • finite u) :=
    ⟨GeneralLinearGroup.scalar _ (idele (.mk0 s s₀.ne') (.mk0 _ z')), by simp [absDet_scalar, inorm_idele, abs_of_pos s₀], fun u =>
      .trans (by ext1; simp [mulVec_diagonal]) (idele_smul (.mk0 s s₀.ne') (.mk0 _ z') u)⟩
  obtain ⟨α, mass, e⟩ := Thin.exists_image α₀ g⁻¹
  rw [map_inv, inv_inv, det] at mass
  obtain ⟨a, b⟩ := le_min_iff.1 (mass.trans_le light)
  refine ⟨α, ⟨by linarith, _, e⟩, ⟨⟨𝔸.mulEquiv g⁻¹, e⟩, ?_⟩, by rw [mass]; positivity, a⟩
  refine (closure_minimal (t := (g⁻¹.1 *ᵥ ·) ⁻¹' tsupport (α₀ ∘ shift)) (fun u m => subset_tsupport _ ((e u).symm.trans_ne m))
    ((isClosed_tsupport _).preimage (𝔸.mulEquiv g⁻¹).continuous)).trans fun u m => small ?_
  rw [← one_mulVec u, ← g.mul_inv, ← mulVec_mulVec, act]
  refine ⟨?_, ?_⟩
  · grw [real_vec, norm_smul, (sub m).1, Real.norm_of_nonneg s₀.le, short, div_mul_cancel₀ _ r₀.ne']
  · rw [finite_vec, smul_mem_lattice_iff z']; convert (sub m).2; field_simp

end FormsAsCovers.Blur.Sound
