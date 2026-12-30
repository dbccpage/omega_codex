import Gln.GaussianModel.RankTwo.Lattices.RandomPointBoxes
import Gln.GaussianModel.RankTwo.Lattices.SpectralGap

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Function Filter Topology MeasureTheory ProbabilityTheory Set Metric
open scoped MatrixGroups ENNReal
variable {H : Subgroup G} {N : Ideal FldInt} {δ ε : ℝ} {g h : G} {V B B' : Set G} {y z : Plane} {μ : Measure G}

theorem exists_move (p : 0 ≤ ε) (l : ε ≤ 1 / 2) (n : Unimodular y) (h : ∀ v, markAt (z - y) v ≤ ε * markAt y v) (e : ∀ i, (z i).2 = (y i).2) :
    ∃ k ∈ IdentityComponent, k.1 *ᵥ y = z ∧ move k ≤ 12 * ε := by
  have a {x y x' y' : ℂ} (q : 0 < ‖x‖) (o : ‖y‖ ≤ ‖x‖) (c : ‖x' - x‖ ≤ ε * ‖x‖) (d : ‖y' - y‖ ≤ ε * ‖x‖) :
      ∃ t b : ℂ, t ≠ 0 ∧ t * x = x' ∧ t⁻¹ * y + b * x = y' ∧ ‖t - 1‖ ≤ 3 * ε ∧ ‖t⁻¹ - 1‖ ≤ 3 * ε ∧ ‖b‖ ≤ 3 * ε := by
    have n := norm_pos_iff.1 q
    rw [← div_le_iff₀ q, ← norm_div] at c d
    obtain ⟨t, u, v⟩ : ∃ t, t * x = x' ∧ ‖t - 1‖ ≤ ε := ⟨x' / x, by simp [n], by simpa [sub_div, n] using c⟩
    have r : 1 / 2 ≤ ‖t‖ := by linarith [norm_sub_norm_le 1 t, norm_sub_rev 1 t, norm_one (α := ℂ)]
    have z : t ≠ 0 := norm_pos_iff.1 (by linarith)
    have w : ‖t⁻¹ - 1‖ ≤ 2 * ε := by grw [show t⁻¹ - 1 = -(t - 1) / t by field_simp; ring, norm_div, norm_neg, v, ← r]; linarith
    refine ⟨t, (y' - y) / x - y / x * (t⁻¹ - 1), z, u, by field_simp; ring, by linarith, by linarith, ?_⟩
    grw [norm_sub_le (_ / _), d, norm_mul, w, norm_div, o, div_self q.ne']; linarith
  have re {t b x y x' y' : ℂ} (q : 0 < ‖x‖) (u : t * x = x') (w : t⁻¹ * y + b * x = y') (r : x.im = 0 ∧ y.im = 0 ∧ x'.im = 0 ∧ y'.im = 0) : t.im = 0 ∧ b.im = 0 := by
    have n := norm_pos_iff.1 q
    simp [eq_div_of_mul_eq n (eq_sub_of_add_eq' w), eq_div_of_mul_eq n u, Complex.div_im, r]
  have b v : ∃ k : SL(2, ℂ), (NumberField.InfinitePlace.IsReal v → ∀ i j, (k i j).im = 0) ∧
      (∀ i, k i 0 * (y 0).1 v + k i 1 * (y 1).1 v = (z i).1 v) ∧ ∀ i j, ‖k i j - ((1 : G) i j).1 v‖ ≤ 3 * ε := by
    have d i : ‖(z i).1 v - (y i).1 v‖ ≤ _ := (le_markAt _ i v).trans (h v)
    have q := (unimodular_iff.1 n).1 v
    obtain o | o := le_total ‖(y 1).1 v‖ ‖(y 0).1 v‖ <;> simp only [markAt, max_eq_left o, max_eq_right o] at d q
    · obtain ⟨t, b, n, u, w, x⟩ := a q o (d 0) (d 1)
      obtain ⟨k, e⟩ : ∃ k : SL(2, ℂ), k.1 = !![t, 0; b, t⁻¹] := ⟨⟨_, by simp [n]⟩, rfl⟩
      exact ⟨k, fun r => by simp [e, re q u w (by simp [ArchOf.im_eq_zero _ r])], by simp [e, u, ← w, add_comm], by simp [e, x, p]⟩
    · obtain ⟨t, b, n, u, w, x⟩ := a q o (d 1) (d 0)
      obtain ⟨k, e⟩ : ∃ k : SL(2, ℂ), k.1 = !![t⁻¹, b; 0, t] := ⟨⟨_, by simp [n]⟩, rfl⟩
      exact ⟨k, fun r => by simp [e, re q u w (by simp [ArchOf.im_eq_zero _ r])], by simp [e, u, w], by simp [e, x, p]⟩
  choose s r u w using b
  let k : SL(2, Arch) := ⟨.of fun i j => .of (s · i j) (r · · i j), (det_fin_two _).trans (ArchOf.ext fun v => det_eq (s v))⟩
  have c i j : ‖((ofParts k 1).1 - 1) i j‖ ≤ 3 * ε := norm_prod_le_iff.2 ⟨ArchOf.norm_le_iff.2 fun v => w v i j, by
    change ‖(1 : SL(2, ModN)) i j - atLevel 1 i j‖ ≤ _
    rw [map_one, sub_self, norm_zero]; positivity⟩
  refine ⟨ofParts k 1, rfl, funext fun i => ?_, by simp only [move, nrm, Fin.sum_univ_two]; linarith [c 0 0, c 0 1, c 1 0, c 1 1]⟩
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  refine Prod.ext (ArchOf.ext fun v => u v i) ?_
  change (1 : SL(2, ModN)) i 0 * _ + (1 : SL(2, ModN)) i 1 * _ = _
  fin_cases i <;> simp [e]

namespace Spread

theorem size_le_move (g : G) : size g ≤ move g + 2 := by grw [← size_one, move, size, size, ← nrm_add_le]; simp
theorem isCompact_move (δ : ℝ) : IsCompact {g | move g ≤ δ} :=
  (isCompact_size_le (δ + 2)).of_isClosed_subset (isClosed_le continuous_move continuous_const) fun g (h : move g ≤ δ) => show size g ≤ δ + 2 by grw [size_le_move, h]
theorem move_mul (o : δ ≤ 1) (a : move g ≤ δ) (b : move h ≤ δ) : move (g * h) ≤ 3 * δ := by nlinarith [move_mul_le g h, move_nonneg g, move_nonneg h]

theorem volume_move : ∃ c > 0, ∀ δ ∈ Ioc (0 : ℝ) 1, c * δ ^ (3 * fldDeg) ≤ volume.real {g | move g ≤ δ} := by
  obtain ⟨c, c0, _, -, vol⟩ := Adele.volume_closedBall
  obtain ⟨M, M1, mu⟩ : ∃ M ≥ 1, ∀ x, move (slide x) ≤ M * ‖x‖ := ⟨_, one_le_norm_mu, move_slide_le⟩
  refine ⟨c ^ 3 / (36 * M) ^ (3 * fldDeg), by positivity, fun δ ⟨p, o⟩ => ?_⟩
  have le : δ / (36 * M) ≤ δ / 36 := by grw [← M1.le, mul_one]
  replace vol (x : Adele) : volume (closedBall x (δ / (36 * M))) = .ofReal (c * (δ / (36 * M)) ^ fldDeg) := by
    rw [← ofReal_measureReal measure_closedBall_lt_top.ne, vol _ _ (by positivity), ite_eq_left (by linarith)]
  have m := (isCompact_move δ).measurableSet
  have k z (h : z ∈ closedBall (mark 1) (δ / (36 * M))) : ∃ k, mark k = z ∧ move k ≤ δ / 3 := by
    replace h := (mem_closedBall_iff_norm.1 h).trans le
    obtain ⟨k, -, e, l⟩ := exists_move (ε := δ / 36) (z := z) (by positivity) (by linarith) (mark_ne_zero 1)
      (fun v => ((markAt_le ..).trans h).trans (by simp [markAt, mark]))
      fun i => sub_eq_zero.1 (Adele.snd_eq_zero (((norm_le_pi_norm _ i).trans h).trans_lt (by linarith)))
    exact ⟨k, by rwa [← mark_mul, mul_one] at e, by linarith⟩
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (isCompact_move δ).measure_ne_top, ← preserving_horo.measure_preimage m.nullMeasurableSet,
    Measure.prod_apply (measurable_horo m)]
  refine le_trans ?_ ((setLIntegral_mono' (f := fun _ => .ofReal (c * (δ / (36 * M)) ^ fldDeg)) measurableSet_closedBall fun z h => ?_).trans
    (setLIntegral_le_lintegral (closedBall (mark 1) (δ / (36 * M))) _))
  · rw [setLIntegral_const, Measure.restrict_eq_self _ fun z h => (k z h).elim fun k e => e.1 ▸ mark_ne_zero k, volume_pi_closedBall _ (by positivity),
      Fin.prod_univ_two, vol, vol, ← pow_three, ← ENNReal.ofReal_pow (by positivity), div_pow]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · obtain ⟨k, rfl, l⟩ := k z h
    refine (vol (angle k)).ge.trans (measure_mono fun θ t => ?_)
    change move (horo (mark k) θ) ≤ δ
    grw [← add_sub_cancel (angle k) θ, horo_add, horo_mark, move_mul (by linarith) l (by grw [mu, mem_closedBall_iff_norm.1 t]; field_simp; norm_num)]; linarith

theorem eq_one_of_move (m : g ∈ Γm N) (l : move g < 1) : g = 1 := by
  obtain ⟨_, m, rfl⟩ := m
  obtain ⟨γ, _, rfl⟩ := IntMat.mem_even.1 (mem_gamma.1 m).1
  rw [ofInt_of] at l
  refine (congrArg ofSL (Matrix.SpecialLinearGroup.ext γ 1 fun i j => sub_eq_zero.1 ?_)).trans (map_one _)
  by_contra n
  refine l.not_ge ((one_le_norm_toAdele n).trans (le_of_eq_of_le ?_ (abs_le_nrm _ i j)))
  rw [map_sub, ← ofSL_apply 1, map_one]; rfl

theorem sum_ball [NeZero N] {ι : Type} [Fintype ι] {g : ι → G} {ρ} (p : 0 < ρ) (x : Expands g ρ) (k : Expands g⁻¹ ρ)
    (c : IsCompact V) (i : InjOn ((↑) : G → G ⧸ Γm N) V) {F : G ⧸ Γm N → ℝ} (m : Measurable F) (b : ∀ x, F x ∈ Icc 0 1)
    (inv : ∀ k x, F (ofParts 1 k • x) = F x) : ∑ j, |(∫ v in V, F (g j * v : G)) - volume.real V * ∫ x, F x| ≤ (covol (Γm N)).toReal * ρ := by
  have B x : |F x| ≤ 1 := (abs_of_nonneg (b x).1).trans_le (b x).2
  have a : MemLp F 2 := .of_bound m.aestronglyMeasurable 1 (.of_forall B)
  have s {F : G ⧸ Γm N → ℝ} (b : ∀ x, |F x| ≤ 1) : ∫ x, F x ^ 2 ≤ 1 := le_of_abs_le (abs_mean_le _ (.of_forall (by simpa using b)))
  have := x.gap (φ := fun x => F x - ∫ y, F y) p k (a.sub (memLp_const _))
    ((memLp_const 1).indicator (c.image QuotientGroup.continuous_mk).measurableSet)
    (by simp [integral_sub (a.integrable (by simp))]) (.inr (by simp [inv]))
  grw [s fun x => abs_sub_le_of_nonneg_of_le (b x).1 (b x).2 (integral_nonneg fun x => (b x).1) (le_of_abs_le (abs_mean_le _ (.of_forall B))),
    s fun x => (norm_indicator_le_norm_self (fun _ => (1 : ℝ)) x).trans_eq norm_one, Real.sqrt_one, mul_one, mul_one] at this
  grw [← this, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have q : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 c.measure_ne_top
  have w : IntegrableOn (fun v => F (g j * v : G)) V := Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => B _)
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub w (integrable_const _), ← integral_indicator c.measurableSet,
    ← (integral_fold (Γm N) (IntegrableOn.integrable_indicator (by exact w.sub (integrable_const _)) c.measurableSet)).2, smul_eq_mul, abs_mul, ENNReal.abs_toReal]
  refine le_of_eq (congrArg (_ * |integral volume ·|) (funext fun x => ?_))
  by_cases e : x ∈ (↑) '' V
  · rw [indicator_of_mem e]
    obtain ⟨v, o, rfl⟩ := e
    rw [fold_mk, tsum_eq_single 1 fun γ n => indicator_of_notMem (fun t => n (by simpa using i t o (by simp))) _]; simp [o]
  · rw [indicator_of_notMem e, mul_zero]
    exact (tsum_congr fun γ : Γm N => indicator_of_notMem (fun t => e ⟨_, t, by simp⟩) _).trans tsum_zero

theorem le_setIntegral {ι : Type} [Fintype ι] {u l : ι → G} {F : G → ℝ} {t : ℝ} (m : Measurable F) (b : ∀ x, F x ∈ Icc 0 1) (c : IsCompact V)
    (k : MeasurableSet B) (k' : MeasurableSet B') (f : volume B ≠ ⊤) (f' : volume B' ≠ ⊤) (s : ∀ g ∈ B', ∀ j, ∀ v ∈ V, u j * g * l j * v ∈ B)
    (h : ∀ g ∈ B', t ≤ ∑ j, ∫ v in V, F (u j * g * l j * v)) : t * volume.real B' ≤ Fintype.card ι * (volume.real V * ∫ g in B, F g) := by
  have := isFiniteMeasure_restrict.2 (c.measure_ne_top (μ := volume)); have := isFiniteMeasure_restrict.2 f; have := isFiniteMeasure_restrict.2 f'
  have i {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {φ : X → G} (a : Measurable φ) : Integrable (F <| φ ·) μ :=
    .of_mem_Icc 0 1 (by fun_prop) (.of_forall fun _ => b _)
  have w j := i ((volume.restrict B').prod (volume.restrict V)) (φ := fun z => u j * z.1 * l j * z.2) (by fun_prop)
  refine (setIntegral_ge_of_const_le_real k' f' h (integrable_finsetSum _ fun j _ => (w j).integral_prod_left)).trans ?_
  rw [integral_finsetSum _ fun j _ => (w j).integral_prod_left, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  rw [integral_integral_swap (w j), ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (w j).integral_prod_right (integrable_const _) c.measurableSet fun v o => ?_
  rw [← integral_indicator k, ← integral_indicator k', ← integral_mul_right_eq_self (B.indicator F) (l j * v), ← integral_mul_left_eq_self (B.indicator F <| · * _) (u j)]
  refine integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => (b _).1))
    (((IntegrableOn.integrable_indicator (i _ measurable_id) k).comp_mul_right _).comp_mul_left _) (.of_forall (indicator_le' ?_ fun _ _ => indicator_nonneg (fun _ _ => (b _).1) _))
  exact fun g a => by simp [← mul_assoc, s g a j v o]

end Spread

namespace Random
variable [IsLattice H]

theorem of_lower [IsProbabilityMeasure μ] (low : ∀ F : G ⧸ H → ℝ, Measurable F → (∀ x, F x ∈ Icc 0 1) → (∫ x, F x) - ε ≤ ∫ g, F g ∂μ) : Random H (2 * ε) μ := by
  refine ⟨‹_›, fun {F} f b => ?_⟩
  have i : Integrable F := .of_bound f.aestronglyMeasurable 1 (.of_forall b)
  have j : Integrable (fun g : G => F g) μ := .of_bound (f.comp measurable_mk).aestronglyMeasurable 1 (.of_forall fun _ => b _)
  have x (s : ℝ) (e : s = 1 ∨ s = -1) := low (fun x => (s * F x + 1) / 2) (by fun_prop) fun x => by
    have := abs_le.1 (b x); obtain rfl | rfl := e <;> constructor <;> linarith
  simp only [integral_div, integral_add (i.const_mul _) (integrable_const _), integral_add (j.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ] at x
  exact abs_le.2 ⟨by linarith [x 1 (.inl rfl)], by linarith [x (-1) (.inr rfl)]⟩

theorem of_share [IsProbabilityMeasure μ] {s : ℝ} (e : 0 ≤ ε) (d : 0 ≤ δ) (l : 1 - δ ≤ s)
    (low : ∀ F : G ⧸ H → ℝ, Measurable F → (∀ x, F x ∈ Icc 0 1) → s * ((∫ x, F x) - ε) ≤ ∫ g, F g ∂μ) : Random H (2 * (ε + δ)) μ := of_lower fun F f b => by
  have o := le_of_abs_le (abs_mean_le volume (.of_forall fun x => (abs_of_nonneg (b x).1).trans_le (b x).2))
  obtain k | k := le_total (∫ x, F x) ε
  · exact le_trans (by linarith) (integral_nonneg fun _ => (b _).1)
  · nlinarith [low F f b]

theorem of_sum [IsProbabilityMeasure μ] {ι : Type} [Fintype ι] {ν : ι → Measure G} {t : ℝ} (e : 0 ≤ ε) (d : 0 ≤ δ) (p : 0 ≤ t) (l : 1 - δ ≤ t * Fintype.card ι)
    (r : ∀ j, Random H ε (ν j)) (s : ENNReal.ofReal t • ∑ j, ν j ≤ μ) : Random H (2 * (ε + δ)) μ := of_share e d l fun F f b => by
  have i (μ : Measure G) (_ : IsProbabilityMeasure μ) : Integrable (fun g : G => F g) μ := .of_mem_Icc 0 1 (f.comp measurable_mk).aemeasurable (.of_forall fun _ => b _)
  refine le_trans ?_ (integral_mono_measure s (.of_forall fun _ => (b _).1) (i _ ‹_›))
  rw [integral_smul_measure, ENNReal.toReal_ofReal p, integral_finsetSum_measure fun j _ => i _ (r j).1, smul_eq_mul, mul_assoc, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.card_nsmul_le_sum _ _ _ fun j _ => by
    linarith [neg_le_of_abs_le ((r j).near f fun x => (abs_of_nonneg (b x).1).trans_le (b x).2)]) p

theorem exists_invariant [IsProbabilityMeasure μ] (inv : ∀ k, μ.map (ofParts 1 k * ·) = μ) {F : G ⧸ H → ℝ} (f : Measurable F) (b : ∀ x, F x ∈ Icc 0 1) :
    ∃ E : G ⧸ H → ℝ, Measurable E ∧ (∀ x, E x ∈ Icc 0 1) ∧ (∀ k x, E (ofParts 1 k • x) = E x) ∧ ∫ x, E x = ∫ x, F x ∧ ∫ g, E g ∂μ = ∫ g, F g ∂μ := by
  have := Fintype.ofFinite SL(2, ModN)
  have i {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (φ : X → G ⧸ H) (m : Measurable φ) {c}
      (e : ∀ k, ∫ x, F (ofParts 1 k • φ x) ∂μ = c) : ∫ x, (Finset.univ.expect fun k => F (ofParts 1 k • φ x)) ∂μ = c := by
    simp only [Finset.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ fun k _ => .of_mem_Icc 0 1 (by fun_prop) (.of_forall fun _ => b _)]; simp [e]
  refine ⟨fun x => Finset.univ.expect fun k => F (ofParts 1 k • x), by simp only [Finset.expect_eq_sum_div_card]; fun_prop,
    fun x => ⟨Finset.expect_nonneg fun _ _ => (b _).1, Finset.expect_le Finset.univ_nonempty fun _ _ => (b _).2⟩,
    fun k x => Fintype.expect_equiv (.mulRight k) _ _ fun l => ?_, i _ id measurable_id fun _ => integral_smul_eq_self F, i _ _ measurable_mk fun k => ?_⟩
  · rw [smul_smul]; congr 2; exact ext_parts (fun _ => by entries []) (by simp)
  · nth_rw 2 [← inv k]; exact (integral_map (φ := (ofParts 1 k * ·)) (by fun_prop) (f.comp measurable_mk).aestronglyMeasurable).symm

end Random
end RankTwoForms.Lattices
