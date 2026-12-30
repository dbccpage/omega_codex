import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

variable {T U E : Type} [m : MeasurableSpace T] [MeasurableSpace U]

section
variable {L : Lin} [Sited L] {W : Label L T} {S S' : Set Site} {f : T → U}

@[instance_reducible] def events (W : Label L T) (S : Set Site) : MeasurableSpace T where
  MeasurableSet' V := MeasurableSet V ∧ On S (W V) ∧ On S (W Vᶜ)
  measurableSet_empty := by simp
  measurableSet_compl V h := ⟨h.1.compl, h.2.2, by simpa using h.2.1⟩
  measurableSet_iUnion V h := by
    have k n : MeasurableSet (accumulate V n) ∧ On S (W (accumulate V n)) ∧ On S (W (accumulate V n)ᶜ) := by
      induction n with
      | zero => simpa using h 0
      | succ n i =>
        obtain ⟨a, b, c⟩ := h (n + 1)
        rw [accumulate_succ, compl_union, W.union i.1 a, W.inter i.1.compl a.compl]
        exact ⟨i.1.union a, Class.sup _ i.2.1 b, Class.inf _ i.2.2 c⟩
    have u := MeasurableSet.iUnion fun n => (h n).1
    have e t : ∀ᶠ n in atTop, t ∈ accumulate V n ↔ t ∈ ⋃ n, V n := by
      by_cases x : t ∈ ⋃ n, V n
      · obtain ⟨a, y⟩ := mem_iUnion.1 x
        exact (eventually_ge_atTop a).mono fun n l => iff_of_true (mem_accumulate.2 ⟨a, l, y⟩) x
      · exact .of_forall fun n => iff_of_false (fun y => x (accumulate_subset_iUnion n y)) x
    exact ⟨u, On.of_tendsto (W.tendsto (fun n => (k n).1) u e) (.of_forall fun n => (k n).2.1),
      On.of_tendsto (W.tendsto_compl (fun n => (k n).1) u e) (.of_forall fun n => (k n).2.2)⟩

theorem events_le : events W S ≤ m := fun _ h => h.1

theorem events_mono (l : S ⊆ S') : events W S ≤ events W S' := fun _ h => ⟨h.1, On.mono h.2.1 l, On.mono h.2.2 l⟩

theorem measurable_events (k : Measurable f) : Measurable[events W S] f ↔ (W.map f k).In (On S) :=
  ⟨fun h => Label.in_of_measurable _ fun V v => by simpa [v] using (h v).2.1,
    fun h V v => ⟨k v, by simpa [v] using h V, by simpa [v] using h Vᶜ⟩⟩

theorem event_congr {V V' : Set T} (v : MeasurableSet V) (v' : MeasurableSet V') (e : V =ᵐ[W.law] V') : W V = W V' := by
  rw [← dist_eq_zero, W.dist_eq v v', Measure.real, measure_symmDiff_eq_zero_iff.2 e, ENNReal.toReal_zero]

theorem events_congr {V V' : Set T} (h : MeasurableSet[events W S] V) (v : MeasurableSet V') (e : V =ᵐ[W.law] V') : MeasurableSet[events W S] V' :=
  ⟨v, event_congr h.1 v e ▸ h.2.1, event_congr h.1.compl v.compl e.compl ▸ h.2.2⟩

variable [MetricSpace U] [BorelSpace U] [SecondCountableTopology U] {F : ℕ → T → U}

theorem measurable_limit (h : ∀ n, Measurable[events W S] (F n)) (k : Measurable f) (t : ∀ᵐ ω ∂W.law, Tendsto (F · ω) atTop (𝓝 (f ω))) :
    Measurable[events W S] f := by
  classical
  let A := {ω | Tendsto (F · ω) atTop (𝓝 (f ω))}
  have a : MeasurableSet[events W S] A :=
    events_congr .univ (measurableSet_tendsto_fun (fun n => (h n).mono events_le le_rfl) k) (t.mono fun _ x => (eq_true x).symm)
  have g : Measurable[events W S] (A.piecewise f (F 0)) :=
    @measurable_of_tendsto_metrizable T U (events W S) _ _ _ _ (fun n => A.piecewise (F n) (F 0)) _ (fun n => .piecewise a (h n) (h 0))
      (tendsto_pi_nhds.2 fun ω => by by_cases x : ω ∈ A <;> simp [x]; exact x)
  exact fun V v => events_congr (g v) (k v) (t.mono fun ω (x : ω ∈ A) => congrArg (· ∈ V) (piecewise_eq_of_mem _ _ _ x))

theorem measurable_limit_disjoint {R : ℕ → Set Site} (d : Pairwise fun a b => Disjoint (R a) (R b)) (h : ∀ n, Measurable[events W (S ∪ R n)] (F n))
    (k : Measurable f) (t : ∀ᵐ ω ∂W.law, Tendsto (F · ω) atTop (𝓝 (f ω))) : Measurable[events W S] f := by
  have g r : Measurable[events W (S ∪ ⋃ n, R (2 * n + r))] f :=
    measurable_limit (F := fun n => F (2 * n + r))
      (fun n => (h _).mono (events_mono (union_subset_union_right _ (subset_iUnion (fun n => R (2 * n + r)) n))) le_rfl) k
      (t.mono fun _ x => x.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id))
  have l : (S ∪ ⋃ n, R (2 * n + 0)) ∩ (S ∪ ⋃ n, R (2 * n + 1)) ⊆ S := by
    rw [← union_inter_distrib_left, (disjoint_iUnion_left.2 fun _ => disjoint_iUnion_right.2 fun _ => d (by omega)).inter_eq, union_empty]
  exact fun V v => ⟨k v, On.mono (On.inter (g 0 v).2.1 (g 1 v).2.1) l, On.mono (On.inter (g 0 v).2.2 (g 1 v).2.2) l⟩

end

def block (n : ℕ) : Finset ℕ := Finset.Ico (4 ^ n) (2 * 4 ^ n)

@[simp] theorem card_block (n) : (block n).card = 4 ^ n := by simp [block]; omega

theorem lt_of_mem_block {n v} (h : v ∈ block n) : n < v := (Nat.lt_pow_self (by simp)).trans_le (Finset.mem_Ico.1 h).1

theorem eq_of_mem_block {n k v} (h : v ∈ block n) (h' : v ∈ block k) : n = k :=
  have e {n} (h : v ∈ block n) : Nat.log 4 v = n := Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.1 h).1 (by have := Finset.mem_Ico.1 h; omega)
  (e h).symm.trans (e h')

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (x : ℕ → E) (n : ℕ) : E := (4 ^ n : ℝ)⁻¹ • ∑ v ∈ block n, x v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_avg {T : Type} {_ : MeasurableSpace T} {x : ℕ → T → E} {n} (h : ∀ v ∈ block n, Measurable (x v)) :
    Measurable fun ω => avg (x · ω) n := (Finset.measurable_sum _ h).const_smul (4 ^ n : ℝ)⁻¹

theorem ae_tendsto_avg (μ : Measure T) [IsProbabilityMeasure μ] {x : ℕ → T → E} (k : ∀ v, Measurable (x v)) {M c : ℝ} (b : ∀ v ω, ‖x v ω‖ ≤ M) {N : ℕ}
    (h : ∀ v > N, ∀ w > N, v ≠ w → ∫ ω, ⟪x v ω, x w ω⟫ ∂μ = c) : ∀ᵐ ω ∂μ, ∃ y, Tendsto (avg (x · ω)) atTop (𝓝 y) := by
  have bb v w ω : ‖⟪x v ω, x w ω⟫‖ ≤ M * M := (norm_inner_le_norm ..).trans (mul_le_mul (b ..) (b ..) (norm_nonneg _) ((norm_nonneg _).trans (b v ω)))
  have i v w : Integrable (fun ω => ⟪x v ω, x w ω⟫) μ := .of_bound ((k v).inner (k w)).aestronglyMeasurable _ (.of_forall (bb v w))
  have e n l ω : ⟪avg (x · ω) n, avg (x · ω) l⟫ = (4 ^ n : ℝ)⁻¹ * (4 ^ l : ℝ)⁻¹ * ∑ v ∈ block n, ∑ w ∈ block l, ⟪x v ω, x w ω⟫ := by
    rw [avg, avg, real_inner_smul_left, real_inner_smul_right, sum_inner, mul_assoc]; simp only [inner_sum]
  have j n l : Integrable (fun ω => ⟪avg (x · ω) n, avg (x · ω) l⟫) μ := by
    simp only [e]; exact (integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => i v w).const_mul _
  have I n l : ∫ ω, ⟪avg (x · ω) n, avg (x · ω) l⟫ ∂μ =
      c + (4 ^ n : ℝ)⁻¹ * (4 ^ l : ℝ)⁻¹ * ∑ v ∈ block n, ∑ w ∈ block l, (∫ ω, ⟪x v ω, x w ω⟫ ∂μ - c) := by
    simp only [e, integral_const_mul, integral_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => i v w, integral_finsetSum _ fun w _ => i _ w]
    simp; field_simp; ring
  have off n (l : N ≤ n) : ∫ ω, ⟪avg (x · ω) n, avg (x · ω) (n + 1)⟫ ∂μ = c := by
    rw [I, Finset.sum_eq_zero fun v a => Finset.sum_eq_zero fun w a' => sub_eq_zero.2 (h v (l.trans_lt (lt_of_mem_block a)) w
      (by have := lt_of_mem_block a'; omega) fun e => n.succ_ne_self (eq_of_mem_block a' (e ▸ a)))]; simp
  have diag n (l : N ≤ n) : ∫ ω, ⟪avg (x · ω) n, avg (x · ω) n⟫ ∂μ ≤ c + (M * M - c) / 4 ^ n := by
    have : ∑ v ∈ block n, ∑ w ∈ block n, (∫ ω, ⟪x v ω, x w ω⟫ ∂μ - c) ≤ ∑ v ∈ block n, (M * M - c) := Finset.sum_le_sum fun v a => by
      rw [Finset.sum_eq_single_of_mem v a fun w a' ne => sub_eq_zero.2 (h v (l.trans_lt (lt_of_mem_block a)) w (l.trans_lt (lt_of_mem_block a')) ne.symm)]
      exact sub_le_sub_right ((integral_mono (i v v) (integrable_const _) fun ω => (le_abs_self _).trans (bb v v ω)).trans (by simp)) _
    grw [I, this]; simp; field_simp; rfl
  let d n ω := avg (x · ω) (n + N) - avg (x · ω) (n + N + 1)
  have a n : Integrable (fun ω => avg (x · ω) n) μ :=
    (integrable_finsetSum _ fun v _ => .of_bound (k v).aestronglyMeasurable _ (.of_forall (b v))).smul (4 ^ n : ℝ)⁻¹
  have di n : Integrable (d n) μ := (a _).sub (a _)
  have s : Summable fun n => ∫ ω, ‖d n ω‖ ∂μ := by
    refine .of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_nat_add_iff N).2 (summable_geometric_two.mul_left (5 / 4 * (M * M - c) + 1)))
    simp only [d]; generalize_proofs; have l : N ≤ n + N := by simp
    generalize n + N = n at l
    have q ω : ‖avg (x · ω) n - avg (x · ω) (n + 1)‖ ≤ 2 ^ n * (⟪avg (x · ω) n, avg (x · ω) n⟫ - 2 * ⟪avg (x · ω) n, avg (x · ω) (n + 1)⟫ +
        ⟪avg (x · ω) (n + 1), avg (x · ω) (n + 1)⟫) + (2 ^ n)⁻¹ := by
      rw [← real_inner_sub_sub_self, real_inner_self_eq_norm_sq]
      generalize ‖avg (x · ω) n - avg (x · ω) (n + 1)‖ = r
      field_simp; nlinarith [sq_nonneg (r * 2 ^ n - 1), sq_nonneg (r * 2 ^ n)]
    have j₁ := j n n; have j₂ := (j n (n + 1)).const_mul 2; have j₃ := j (n + 1) (n + 1)
    refine (integral_mono ((a _).sub (a _)).norm ((((j₁.sub j₂).add j₃).const_mul _).add (integrable_const _)) q).trans ?_
    rw [integral_add' (((j₁.sub j₂).add j₃).const_mul _) (integrable_const _), integral_const_mul, integral_add' (j₁.sub j₂) j₃, integral_sub' j₁ j₂,
      integral_const_mul, off n l]
    grw [diag n l, diag (n + 1) (by omega)]
    simp [pow_succ, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; field_simp; linarith
  refine (summable_norm_of_tsum_eLpNorm_ne_top (μ := μ) (f := d) le_rfl (by
    simpa [eLpNorm_one_eq_lintegral_enorm, (di _).1, ← ofReal_integral_norm_eq_lintegral_enorm (di _)] using s.tsum_ofReal_ne_top)).mono fun ω s => ?_
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ((summable_nat_add_iff N).1 ?_))
  simpa [dist_eq_norm] using s

end GaussianFoundations.Nullstellensatz.Correction
