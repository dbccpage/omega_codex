import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactorFiltrations

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {α : Type*} {s : Finset α} {F : Set ℕ} {N N' : G.Sub}
  {u f : α → RealFiltration G.Sub} {R V ρ : ℝ}

theorem integral_exp_mul_le_of_steps {v Φ : ℝ → ℝ} {C : ℝ} (anti : Antitone v)
    (int : IntegrableOn (fun T => exp T * v T) (Set.Iic R)) (nonneg : ∀ a, 0 ≤ v a)
    (start : ∀ a, exp a * v a ≤ Φ a) (step : ∀ a b, a ≤ b → Φ b + exp a * (v a - v b) ≤ Φ a)
    (le : ∀ a, Φ a ≤ C) : ∫ T in Set.Iic R, exp T * v T ≤ C := by
  have lim : Tendsto (fun h => exp h * C) (𝓝[>] 0) (𝓝 C) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun h (pos : 0 < h) => ?_)
  have ii : ∀ a b, IntervalIntegrable (fun T => exp T * v T) volume a b := fun a b =>
    anti.intervalIntegrable.continuousOn_mul (by fun_prop)
  have key : ∀ (n : ℕ) a, a + h + n * h = R → ∫ T in a + h..R, exp T * v T ≤ exp h * (Φ a - exp a * v a) := by
    intro n
    induction n with
    | zero => rintro a rfl; simpa [exp_pos] using start a
    | succ n ih =>
      intro a e
      have first : ∫ T in a + h..a + h + h, exp T * v T ≤ ∫ T in a + h..a + h + h, exp T * v (a + h) :=
        intervalIntegral.integral_mono_on (by linarith) (ii ..) (Continuous.intervalIntegrable (by fun_prop) ..)
          fun T hT => mul_le_mul_of_nonneg_left (anti hT.1) (exp_pos T).le
      have rest := ih (a + h) (by push_cast at e; linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + h + h) (ii ..) (ii ..)]
      rw [intervalIntegral.integral_mul_const, integral_exp] at first
      simp only [exp_add] at first rest
      linear_combination first + rest + exp h * step a (a + h) (by linarith)
  refine le_of_tendsto' (intervalIntegral_tendsto_integral_Iic (a := fun n : ℕ => R + n * -h) (l := atTop) R int
    (tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))))
    fun n => ?_
  have := key n (R + n * -h - h) (by ring)
  rw [sub_add_cancel] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos h).le)
  exact (sub_le_self _ (mul_nonneg (exp_pos _).le (nonneg _))).trans (le _)

theorem mul_integral_le_integral_relVal {A B C : Bundle Λ} (t : Tensor A B C) {u : α → ℝ → A.Sub}
    {f : α → ℝ → B.Sub} {W : ℝ → C.Sub} {N : B.Sub} (hu : ∀ i, Antitone (u i)) (hW : Antitone W)
    (int : Integrable fun T => exp T * val (W T)) (nonneg : 0 ≤ ρ)
    (le : ∀ i ∈ s, ∀ a b, t.left (u i a) ⊓ t.right (f i b) ≤ W (a + b))
    (hρ : ∀ i ∈ s, ρ ≤ ∫ T, exp T * relVal (f i T) N) (R : ℝ) :
    ρ * ∫ T in Set.Iic R, exp T * val (s.sup (u · T)) ≤ ∫ T, exp T * relVal (W T) (t.right N) := by
  set Φ : A.Sub → ℝ := fun X => ∫ T, exp T * relVal (W T ⊓ t.left X) (t.right N)
  have intΦ : ∀ X, Integrable fun T => exp T * relVal (W T ⊓ t.left X) (t.right N) := fun X =>
    integrable_exp_mul_relVal (integrable_exp_mul_val_inf int hW _) (hW.inf antitone_const) _
  have one : ∀ i ∈ s, ∀ a X, exp a * relVal (u i a) X * ρ ≤ Φ (u i a ⊔ X) - Φ X := fun i hi a X => by
    refine (mul_le_mul_of_nonneg_left (hρ i hi) (exp_mul_relVal_nonneg ..)).trans ?_
    rw [← integral_sub (intΦ _) (intΦ _), ← integral_const_mul, ← integral_sub_right_eq_self _ a]
    refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (exp_mul_relVal_nonneg ..)
      (exp_mul_relVal_nonneg ..)) ((intΦ _).sub (intΦ _)) (.of_forall fun T => ?_)
    dsimp only
    rw [mul_mul_mul_comm, ← exp_add, add_sub_cancel, ← mul_sub, ← t.relVal_inf_sup]
    gcongr
    rw [relVal_eq_val_sup_sub _ (t.right N), relVal_eq_val_sup_sub _ (t.right N), sub_sub_sub_cancel_right,
      ← relVal_of_ge (sup_le_sup_right (inf_le_inf_left _ (t.left_mono le_sup_right)) _)]
    exact relVal_mono (le_sup_of_le_left (le_inf (by simpa using le i hi a (T - a))
      (inf_le_left.trans (t.left_mono le_sup_left)))) (sup_le_sup_right inf_le_right _)
  have all : ∀ s' ⊆ s, ∀ a X,
      Φ X + exp a * (ρ * val (s'.sup (u · a) ⊔ X) - ρ * val X) ≤ Φ (s'.sup (u · a) ⊔ X) := fun s' sub a X => by
    induction s' using Finset.cons_induction with
    | empty => simp
    | cons i s' _ ih =>
      rw [Finset.cons_subset] at sub
      have := one i sub.1 a (s'.sup (u · a) ⊔ X)
      rw [relVal_eq_val_sup_sub] at this
      rw [Finset.sup_cons, sup_assoc]
      linarith [ih sub.2]
  have anti := antitone_finsetSup s hu
  rw [← integral_const_mul]
  simp only [mul_left_comm ρ]
  refine integral_exp_mul_le_of_steps (Φ := fun a => Φ (s.sup (u · a)))
    ((val_mono.comp_antitone anti).const_mul nonneg) ?_
    (fun _ => mul_nonneg nonneg (CompleteMetricLattice.val_nonneg _)) (fun a => ?_) (fun a b ab => ?_) fun a => ?_
  · exact ((integrableOn_exp_mul_val anti R).const_mul ρ).congr (.of_forall fun _ => mul_left_comm ..)
  · have := all s subset_rfl a ⊥
    have h₀ : 0 ≤ Φ ⊥ := integral_nonneg fun _ => exp_mul_relVal_nonneg ..
    rw [sup_bot_eq, Bundle.val_bot] at this
    linarith
  · have := all s subset_rfl a (s.sup (u · b))
    rwa [sup_of_le_left (anti ab)] at this
  · exact integral_mono (intΦ _) (integrable_exp_mul_relVal int hW _) fun T =>
      mul_le_mul_of_nonneg_left (relVal_mono inf_le_left le_rfl) (exp_pos T).le

theorem relVal_sup_tail_inf (hu : ∀ i ∈ s, G.FiltOn Fᶜ (u i)) (hN : G.IsSupportedOnFactors F N) (hN' : G.IsSupportedOnFactors F N') (R : ℝ) :
    relVal ((s.sup fun i => tail G R (u i)) ⊓ G.tensor.left N) (G.tensor.left N') =
      val (s.sup fun i => tail G R (u i)) * relVal N N' := by
  have anti := antitone_finsetSup s fun i => antitone_level (u i)
  rw [sup_tail_eq_stack, stack_inf_left anti, relVal_stack_left fun _ _ h => inf_le_inf_right N (anti h),
    val_stack anti, mul_assoc, ← integral_mul_const]
  congr 2 with T
  have on : G.IsSupportedOnFactors Fᶜ (s.sup fun i => level (u i) T) := .finsetSup fun i hi => hu i hi _
  have := (G.split F).relVal_inf_left N N' (s.sup fun i => level (u i) T)
  rw [hN.left, hN'.left, on.right] at this
  rw [inf_comm, this]
  ring

theorem le_relVal_sup_tail (hu : ∀ i ∈ s, G.FiltOn Fᶜ (u i)) (hf : ∀ i ∈ s, G.FiltOn F (f i)) (hN : G.IsSupportedOnFactors F N)
    (gu : ∀ i ∈ s, (u i).IsGaussian) (gf : ∀ i ∈ s, (f i).IsGaussian) (hV : ∀ i ∈ s, ‖u i ∔ f i‖ ^ 2 ≤ V)
    (hρ : ∀ i ∈ s, exp (-R) * ρ ≤ relVal (tail G R (f i)) (G.tensor.left N)) :
    ρ * val (s.sup fun i => tail G R (u i)) ≤
      relVal (s.sup fun i => tail G R (u i ∔ f i)) (G.tensor.left N) + s.card * (exp (-R) * exp (V - R)) := by
  rcases le_total ρ 0 with neg | nonneg
  · exact (mul_nonpos_of_nonpos_of_nonneg neg (CompleteMetricLattice.val_nonneg _)).trans
      (add_nonneg (relVal_nonneg ..) (by positivity))
  have gw : ∀ i ∈ s, (u i ∔ f i).IsGaussian := fun i hi => by
    rw [coneAdd_comm, ← (hf i hi).sum (hu i hi)]
    exact Tensor.isGaussian_sum _ (gf i hi) (gu i hi)
  have anti := antitone_finsetSup s fun i => antitone_level (u i ∔ f i)
  have sub : ∀ T, val (s.sup fun i => level (u i ∔ f i) T) ≤ ∑ i ∈ s, val (level (u i ∔ f i) T) := fun T => by
    simpa [relVal] using relVal_finset_sup_le_sum s (fun i => level (u i ∔ f i) T) ⊥
  have intSum := integrable_finsetSum s fun i hi => integrable_level (gw i hi)
  have int := integrable_exp_mul_val (ν := volume) (by simpa only [Finset.mul_sum] using intSum) anti sub
  have main := mul_integral_le_integral_relVal (s := s) (G.split F).swap (f := fun i => level (f i)) (N := N)
    (fun i => antitone_level (u i)) anti int nonneg (fun i hi a b => by
      refine Finset.le_sup_of_le hi ?_
      simp only [level, Tensor.swap_left, Tensor.swap_right, (hf i hi _).left, (hu i hi _).right]
      refine (RealFiltration.step_inf_step_le_step_coneAdd ..).trans_eq (congrArg _ ?_)
      rw [norm_coneAdd_sq, EuclideanCone.inner_comm, (hf i hi).inner_eq (hu i hi), (gf i hi).mean_eq]
      ring) (fun i hi => by
      have := hρ i hi
      rw [tail_eq_stack, relVal_stack_left (antitone_level _)] at this
      exact (le_of_mul_le_mul_left this (exp_pos _)).trans (setIntegral_le_integral
        (integrable_exp_mul_relVal (integrable_level (gf i hi)) (antitone_level _) N)
        (.of_forall fun _ => exp_mul_relVal_nonneg ..))) R
  have intN := integrable_exp_mul_relVal int anti N
  rw [Tensor.swap_right, hN.left,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R) intN.integrableOn intN.integrableOn] at main
  have high : ∫ T in Set.Ioi R, exp T * relVal (s.sup fun i => level (u i ∔ f i) T) N ≤ s.card * exp (V - R) := by
    refine (integral_mono intN.integrableOn intSum.integrableOn fun T => ?_).trans ?_
    · simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((relVal_le_val_left ..).trans (sub T)) (exp_pos T).le
    · rw [integral_finsetSum _ fun i hi => (integrable_level (gw i hi)).integrableOn, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (integral_Ioi_level_le (gw i hi) R).trans (exp_le_exp.2 (by linarith [hV i hi]))
  rw [sup_tail_eq_stack, sup_tail_eq_stack, val_stack (antitone_finsetSup s fun i => antitone_level (u i)),
    relVal_stack_left anti]
  linear_combination exp (-R) * main + exp (-R) * high

end FontaineMazurTheory.FirstCurve
