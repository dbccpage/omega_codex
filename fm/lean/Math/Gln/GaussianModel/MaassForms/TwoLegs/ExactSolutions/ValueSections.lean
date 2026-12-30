import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.StepsAndCount

noncomputable section
namespace Maass.Legs.Exact
open GaussianFoundations Finset Filter Topology intervalIntegral
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (u : Dial L) (T : Polys 𝓜)
  {X : Marked F L} {s s' η D D' μ : ℝ} {a : F} {R : Set Site}

theorem mean_mem (X : Marked F L) : X.mean ∈ Set.Icc 0 1 := ⟨expect_nonneg (by simp), by
  obtain e | n := X.support.eq_empty_or_nonempty; exacts [by simp [Marked.mean, e], expect_le n fun _ _ => rk_le_one _]⟩

theorem count_sub (X : Marked F L) (D) (p : 0 < s) (l : s ≤ s') : count 𝓜 X s D - count 𝓜 X s' D ∈ Set.Icc 0 ((s' - s) * #X.support) := by
  have z : 0 ≤ (s' - s) * #X.support := mul_nonneg (by simpa) (by simp)
  obtain q | q := le_total D 0; simpa [count_of_nonpos q] using z
  obtain ⟨a, top⟩ := X.exists_top
  have i s D := (rk_step_mono (𝓜 := 𝓜) (X := X) (s := s) (a := a)).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := D)
  have n t := sub_nonneg.2 (rk_mono (step_anti (𝓜 := 𝓜) X a t l))
  have lo := integral_nonneg_of_forall (μ := MeasureTheory.volume) q n
  have hi := integral_mono_interval le_rfl q (le_max_left D (s' * #X.support)) (.of_forall n) ((i ..).sub (i ..))
  simp only [integral_sub (i ..) (i ..), integral_step _ top] at lo hi
  rw [count_eq (p.trans_le l) (le_max_right ..), count_eq p (le_max_of_le_right (by gcongr))] at hi
  exact ⟨lo, by nlinarith [(mean_mem X).1]⟩

theorem integral_step_mul (top : X a = ⊤) (x μ) : ∫ t in 0..x, rk (step 𝓜 X s a (t * μ)) = count 𝓜 X s (x * μ) / μ := by
  obtain rfl | n := eq_or_ne μ 0; simp [step_of_nonpos]
  rw [integral_comp_mul_right (fun t => rk (step 𝓜 X s a t)) n, zero_mul, integral_step _ top, smul_eq_mul, inv_mul_eq_div]

section
variable (o : ∀ b, On u.sitesᶜ (X b))
include o

variable (𝓜 s a) in
theorem hasIntegral_step {f : ℝ → ℝ} (m : Monotone f) : u.HasIntegral (fun t => step 𝓜 X s a (f t)) (u.integral fun t => step 𝓜 X s a (f t)) :=
  u.hasIntegral_of_monotone (step_mono.comp m) fun _ => u.on.off (on_step o)

variable (𝓜 a) in
theorem hasIntegral_value (p : 0 < s) : u.HasIntegral (fun t => step 𝓜 X s a (t * (s * #X.support))) (value 𝓜 u X s a) :=
  hasIntegral_step 𝓜 u s a o (monotone_id.mul_const (by positivity))

theorem on_value (p : 0 < s) (r : ∀ b, On R (X b)) : On (R ∪ u.sites) (value 𝓜 u X s a) :=
  (hasIntegral_value 𝓜 u a o p).mem (On.closed _) (fun _ => On.inr (u.on _)) fun _ => On.inl (on_step r)

theorem rk_value (p : 0 < s) (top : X a = ⊤) : rk (value 𝓜 u X s a) = X.mean := by
  rw [u.uniform.rk_eq (hasIntegral_value 𝓜 u a o p), integral_step_mul top, one_mul, count_eq p le_rfl]
  obtain e | n := X.support.eq_empty_or_nonempty; exacts [by simp [Marked.mean, e], by field]

theorem dist_value_log (p : 0 < s) (p' : 0 < s') (top : X a = ⊤) : dist (value 𝓜 u X s a) (value 𝓜 u X s' a) ≤ 2 * |Real.log s - Real.log s'| := by
  wlog l : s ≤ s' generalizing s s'
  · rw [dist_comm, abs_sub_comm]; exact this p' p (le_of_not_ge l)
  obtain e | n := X.support.eq_empty_or_nonempty; simp [value, e, step_of_nonpos]
  have h := hasIntegral_step 𝓜 u s a o (f := (· * (s' * #X.support))) (monotone_id.mul_const (by positivity))
  have r := u.uniform.rk_eq h
  rw [integral_step_mul top, one_mul, count_eq p (by gcongr), show (_ - _) / _ = 1 - s / s' * (1 - X.mean) by field] at r
  have k := Real.log_le_sub_one_of_pos (div_pos p p')
  rw [Real.log_div p.ne' p'.ne'] at k
  refine (dist_triangle_right _ _ _).trans ((congrArg₂ _ (dist_of_le (u.uniform.le (hasIntegral_value 𝓜 u a o p) h fun t m => step_mono (by gcongr; exact m.1.le)))
    (dist_of_le ((hasIntegral_value 𝓜 u a o p').le h fun _ => step_anti _ _ _ l))).trans_le ?_)
  rw [r, rk_value u o p top, rk_value u o p' top]
  nlinarith [(mean_mem X).1, (div_le_one p').2 l, neg_le_abs (Real.log s - Real.log s')]

end

variable (X s) in
def regular (D : ℝ) : L.Sub Unit :=
  T.sols X s ⊓ ⨅ (a) (_ : X a = ⊤) (η > 0), (T.cut a η).preimage (step 𝓜 X s a (D + 2 * #X.support * η))

variable (o : ∀ b, On T.sitesᶜ (X b)) (n : X.support.Nonempty) in
include o n in
theorem rk_regular (top : X a = ⊤) (q : 0 ≤ D) (w : D ≤ T.width) (l : D' < D) :
    T.unit * (count 𝓜 X s D + (T.width - D) * rk (step 𝓜 X s a D')) ≤ rk (regular T X s D) := by
  obtain ⟨m, z, small⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat (T.width - D)).const_mul (#X.support + 1 : ℝ)).const_add
    D').eventually_lt_const (u := D) (by simpa))).exists
  have e : m * ((T.width - D) / m) = T.width - D := by field
  have p : 0 ≤ (T.width - D) / m := div_nonneg (by simpa) (by simp)
  generalize (T.width - D) / m = η at *
  have base : T.sols X s ⊓ T.low D ≤ regular T X s D := le_inf inf_le_left <| le_iInf₂ fun b top => le_iInf₂ fun η p =>
    Lin.Map.image_le_iff.1 (jets_le_step T o top p.le q (by linarith [show 0 < #X.support * η by positivity]))
  suffices ∀ j ≤ m, T.unit * (count 𝓜 X s D + j * η * rk (step 𝓜 X s a D')) ≤ rk (regular T X s D ⊓ T.low (D + j * η)) from
    (e ▸ this m le_rfl).trans (rk_mono inf_le_left)
  intro j le
  induction j with
  | zero => simpa [rk_sols_low T o q w] using rk_mono (le_inf base inf_le_right)
  | succ j k =>
    have j0 : 0 ≤ j * η := by positivity
    have q := add_nonneg q j0
    have w' : D + j * η + η ≤ T.width := by nlinarith [show (j + 1 : ℝ) ≤ m from mod_cast le]
    have jets : step 𝓜 X s a D' ⊓ T.low η ≤ (T.cut a η).image (regular T X s D ⊓ T.low (D + j * η + η)) :=
      (step_le_jets T o top p small w).trans (Lin.Map.image_mono _ (le_inf base (inf_le_of_right_le (T.low_mono (by linarith)))))
    have shift : (T.shift a η).image (regular T X s D ⊓ T.low (D + j * η)) ≤ regular T X s D ⊓ T.low (D + j * η + η) ⊓ (T.cut a η).ker := by
      rw [inf_assoc, ← T.image_shift a q p w']
      refine le_inf (le_inf ?_ (le_iInf₂ fun b top => le_iInf₂ fun t pos => ?_)) (Lin.Map.image_mono _ inf_le_right) <;>
        refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_
      · exact (T.mem_sols o).2 ⟨T.low_le_whole _ (T.shift_spec a q p w' m.2).1, fun b => T.cut_shift_mem a q p w' m.2 (o b) (((T.mem_sols o).1 m.1.1).2 b)⟩
      have : regular T X s D ≤ _ := inf_le_of_right_le (iInf₂_le_of_le b top (iInf₂_le t pos))
      exact Lin.Map.mem_preimage.2 (T.cut_shift_mem a q p w' m.2 (on_step o) (Lin.Map.mem_preimage.1 (this m.1)))
    grw [Nat.cast_succ, add_one_mul, ← add_assoc, ← (T.cut a η).rk_exact (_ ⊓ _), ← jets, ← shift, T.rk_shift a q p w' inf_le_right, ← k (by omega),
      (On.indep_compl (T.on_low η) (on_step o)).symm.rk_inf, T.rk_low p (by linarith)]
    linarith

theorem integral_parts {g : ℝ → ℝ} (m : Monotone g) (w μ : ℝ) :
    ∫ t in 0..1, ((w - t * μ) * g t - μ * ∫ x in 0..t, g x) = (w - μ) * ∫ t in 0..1, g t := by
  have c := continuous_primitive (fun _ _ => m.intervalIntegrable (μ := MeasureTheory.volume)) 0
  rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun t => (w - t * μ) * ∫ x in 0..t, g x) _ m.countable_not_continuousAt (by fun_prop) (fun t h => ?_)
    ((m.intervalIntegrable.continuousOn_mul (by fun_prop)).sub ((c.const_mul μ).intervalIntegrable ..))]
  · simp
  exact (((hasDerivAt_mul_const μ).const_sub w).mul
    (integral_hasDerivAt_right m.intervalIntegrable m.measurable.stronglyMeasurable.stronglyMeasurableAtFilter (not_not.1 h.2))).congr_deriv (by ring)

theorem sections (p : 0 < s) (w : s * #X.support ≤ T.width) (r : ∀ b, On R (X b)) (d : Disjoint R u.sites) (d' : Disjoint (R ∪ u.sites) T.sites) :
    ∃ S, On (R ∪ u.sites ∪ T.sites) S ∧ S ≤ T.sols X s ∧
      T.unit * ((T.width - s * #X.support) * X.mean + 2 * ∫ t in 0..1, count 𝓜 X s (t * (s * #X.support))) ≤ rk S ∧
      ∀ a, X a = ⊤ → ∀ η ≥ 0, exc S (T.K (.single a η) ⊔ value 𝓜 u X s a) ≤ 8 * η / s * (T.unit * η) := by
  have := T.unit_pos
  obtain e | n := X.support.eq_empty_or_nonempty
  · exact ⟨⊥, Class.bot _, bot_le, by simp [Marked.mean, e, count_of_nonpos], fun _ _ _ _ => (excess_eq_zero₂.2 bot_le).trans_le (by positivity)⟩
  rw [Set.disjoint_union_left] at d'
  have o b := On.compl (r b) d'.1.symm
  have o' b := On.compl (r b) d.symm
  have off {Y : L.Sub Unit} (h : On (R ∪ T.sites) Y) : On u.sitesᶜ Y := On.compl h (d.symm.union_right d'.2)
  have const {Y} h := u.hasIntegral_on u.on (@off Y h)
  have on D : On (R ∪ T.sites) (regular T X s D) := Class.inf _ (on_sols T r) <| on_iInf fun _ => on_iInf fun _ => on_iInf fun _ => on_iInf fun _ =>
    Class.HasMap.preimage (On.inr (T.on_cut ..)) (On.inl (on_step r))
  have μ : 0 < s * #X.support := by positivity
  have mono : Monotone fun t => regular T X s (t * (s * #X.support)) := fun _ _ _ => by dsimp only [regular]; gcongr; exact step_mono (by gcongr)
  have h := u.hasIntegral_of_monotone mono fun _ => u.on.off (off (on _))
  have le := h.le (const (on_sols T r)) fun _ => inf_le_left
  refine ⟨_, h.mem (On.closed _) (fun _ => On.inl (On.inr (u.on _))) fun _ => On.mono (on _) (by gcongr; simp), le, ?_, fun a top η q => ?_⟩
  · obtain ⟨a, top⟩ := X.exists_top
    have m : Monotone fun t => rk (step 𝓜 X s a (t * (s * #X.support))) := rk_step_mono.comp (monotone_id.mul_const μ.le)
    have parts := integral_parts m T.width (s * #X.support)
    have c : Continuous fun t => count 𝓜 X s (t * (s * #X.support)) := by
      simp only [← integral_step _ top]; exact (continuous_primitive (fun _ _ => rk_step_mono.intervalIntegrable) 0).comp (by fun_prop)
    rw [← u.uniform.rk_eq (hasIntegral_value 𝓜 u a o' p), rk_value u o' p top] at parts
    simp only [integral_step_mul top, mul_div_cancel₀ _ μ.ne'] at parts
    have i := c.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have j := (m.intervalIntegrable.continuousOn_mul (g := fun t => T.width - t * (s * #X.support)) (by fun_prop)).sub i
    rw [← parts, ← integral_const_mul, ← integral_add j (i.const_mul 2), ← integral_const_mul, u.uniform.rk_eq h]
    refine integral_mono_ae_restrict zero_le_one ((j.add (i.const_mul 2)).const_mul _) (rk_strictMono.monotone.comp mono).intervalIntegrable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, m.countable_not_continuousAt.ae_notMem _] with t t01 k
    have := le_of_tendsto (((((not_not.1 k).continuousWithinAt (s := .Iio t)).tendsto.const_mul _).const_add _).const_mul _) <|
      eventually_nhdsWithin_of_forall fun x l => rk_regular T o n top (mul_nonneg t01.1 μ.le) (w.trans' (mul_le_of_le_one_left μ.le t01.2)) (mul_lt_mul_of_pos_right l μ)
    linarith
  obtain rfl | q := q.eq_or_lt
  · exact (excess_eq_zero₂.2 (le_sup_of_le_left (le.trans (inf_le_left.trans (by simp))))).trans_le (by simp)
  have k := hasIntegral_step 𝓜 u s a o' (f := (· * (s * #X.support) + 2 * #X.support * η)) ((monotone_id.mul_const μ.le).add_const _)
  have v := hasIntegral_value 𝓜 u a o' p
  have near := u.uniform.excess_le_of_shift_of_monotone (ε := 2 * η / s) k v (step_mono.comp (monotone_id.mul_const μ.le)) (by positivity) le_rfl fun t _ _ =>
    (excess_eq_zero₂.2 (step_mono (le_of_eq (by field)))).le
  have inside := h.le ((const (On.inr (T.on_K (.single a η)))).sup (k.inf (const (On.inr T.on_whole)))) fun t x m => by
    have : regular T X s (t * (s * #X.support)) ≤ _ := inf_le_of_right_le (iInf₂_le_of_le a top (iInf₂_le η q))
    exact Lin.Sub.mem_sup.2 ⟨_, T.sub_cut_mem (T.K_le_whole _ m.1.1) a η, _, ⟨Lin.Map.mem_preimage.1 (this m), T.cut_mem_whole ..⟩, sub_add_cancel ..⟩
  have ind {f : ℝ → ℝ} {V} (h : u.HasIntegral (fun t => step 𝓜 X s a (f t)) V) d : Indep V (T.K d) :=
    (On.indep_compl (T.on_K d) (h.mem (On.closed _) (fun _ => On.compl (u.on _) d'.2.symm) fun _ => on_step o)).symm
  have layer := exc_pow_sup_inf_pow (ind k 0) (ind k (.single a η)) (ind v _) (ind v _) (by simp [T.K_le_whole])
  simp only [Lin.Sub.pow_unit, T.K_zero] at layer
  refine (excess_mono₃ inside (sup_le_sup_left inf_le_left _)).trans (layer.trans_le (mul_le_mul (near.trans (by simp; gcongr; norm_num)) ?_
    (sub_nonneg.2 (rk_mono (T.K_le_whole _))) (by positivity)))
  grw [T.rk_whole, T.rk_K (Finsupp.single_nonneg.2 q.le), ← le_max_left]; simp [mul_sub]

end Maass.Legs.Exact
