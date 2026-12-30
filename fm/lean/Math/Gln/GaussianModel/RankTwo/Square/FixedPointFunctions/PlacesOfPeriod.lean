import Gln.GaussianModel.RankTwo.Square.Crossings.Defs
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Lattices.Mertens

noncomputable section
namespace RankTwoForms.Square.Orbit
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  {x : PrimePlace L} {θ ε a : ℝ} {X Y : L.Sub ι}

theorem reductionRankModulo_add (u : 0 < Q.unit x) (p : 0 < θ) (X Y : L.Sub ι) : Q.reductionRankModulo x θ X Y + Q.reductionRankModulo x θ Y X = locDist x.2 (θ * Q.unit x) X Y := by
  have e (X Y : L.Sub ι) : Q.reductionRankModulo x θ X Y = locRk x.2 (θ * Q.unit x) X Y - rk Y := by
    simp only [Q.reductionRankModulo_eq_integral X Y u p, mul_comm (θ * _)]
    exact (intervalIntegral.integral_sub (integrable_sumRk ..) intervalIntegrable_const).trans (by simp [locRk])
  rw [e, e, locDist_eq, locRk_comm _ _ Y]; ring

theorem exists_half : ∃ c > 0, ∀ᶠ p : RayPrime in cofinite, ∃ μ : Measure L.Place, IsProbabilityMeasure μ ∧ (∀ᵐ v ∂μ, 0 < Q.unit (p, v)) ∧
    ∀ (X Y : L.Sub Unit), ∀ θ > 0, ∫ v, Q.reductionRankModulo (p, v) θ X Y + Q.reductionRankModulo (p, v) θ Y X ∂μ ≤ 2 * distAt ((c * θ * log p) • Θ.primes.div p) X Y := by
  obtain ⟨c, o, H⟩ := Crossings.comparable (Q := Q) 2⁻¹ (by simp)
  refine ⟨c⁻¹, by positivity, H.mono fun p H => ?_⟩
  have lp := log_prime_pos p
  let S := {v | Q.unit (p, v) / (log p * order (Θ.primes.div p) v) ∈ Icc c c⁻¹}
  have m : MeasurableSet S := ((Crossings.measurable_unit p).div ((measurable_order _).const_mul _)) measurableSet_Icc
  have big : 2⁻¹ ≤ placesOver Θ.primes p S := by
    rw [← compl_compl S, prob_compl_eq_one_sub m.compl]; exact ENNReal.one_sub_inv_two.ge.trans (tsub_le_tsub_left H _)
  have good v (s : v ∈ S) : 0 < Q.unit (p, v) ∧ Q.unit (p, v) ≤ c⁻¹ * (log p * order (Θ.primes.div p) v) := by
    obtain ⟨a, b⟩ := (div_pos_iff.1 (o.trans_le s.1)).resolve_right fun h => h.1.not_ge (Crossings.unit_nonneg _)
    exact ⟨a, (div_le_iff₀ b).1 s.2⟩
  refine ⟨ProbabilityTheory.cond _ S, ProbabilityTheory.cond_isProbabilityMeasure (big.trans_lt' (by simp)).ne',
    (ProbabilityTheory.ae_cond_mem m).mono fun v s => (good v s).1, fun X Y θ t => ?_⟩
  have n v := add_nonneg (Q.reductionRankModulo_nonneg (p, v) θ X Y) (Q.reductionRankModulo_nonneg (p, v) θ Y X)
  have i : Integrable (fun v => locDist v (c⁻¹ * θ * log p * order (Θ.primes.div p) v) X Y) (placesOver Θ.primes p) :=
    .of_bound (measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)).aestronglyMeasurable _
      (.of_forall fun v => (norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  refine mul_le_mul (ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using ENNReal.inv_le_iff_inv_le.1 big)) ?_ (integral_nonneg n) zero_le_two
  refine (integral_mono_of_nonneg (.of_forall n) i.restrict ((ae_restrict_mem m).mono fun v s => ?_)).trans
    ((setIntegral_le_integral i (.of_forall fun _ => locDist_nonneg ..)).trans_eq ?_)
  · exact (reductionRankModulo_add Q (good v s).1 t X Y).trans_le (monotone_locDist _ _ _ (by nlinarith [(good v s).2]))
  · rw [integral_placesOver, integral_locDist_mul _ _ (Θ.primes.div_nonneg p) (by positivity), Θ.primes.divisorDegree_div, one_mul]

theorem measurable_reductionRankModulo (p θ) (X Y : L.Sub ι) : Measurable fun v => Q.reductionRankModulo (p, v) θ X Y :=
  have m := (Crossings.measurable_unit (Q := Q) p).const_mul θ
  (measurable_excessUpToDepth measurable_id m).div m

theorem integrable_reductionRankModulo (p θ) (X Y : L.Sub ι) (μ : Measure L.Place) [IsFiniteMeasure μ] : Integrable (fun v => Q.reductionRankModulo (p, v) θ X Y) μ :=
  .of_mem_Icc _ _ (measurable_reductionRankModulo ..).aemeasurable (.of_forall fun _ => ⟨Q.reductionRankModulo_nonneg .., Q.reductionRankModulo_le_card ..⟩)

theorem frequently_reductionRankModulo : ∃ c > 0, ∀ (X Y : RayPrime → L.Sub Unit) (θ ε : ℝ), 0 < θ →
    (∀ᶠ p : RayPrime in cofinite, distAt ((c * θ * log p) • Θ.primes.div p) (X p) (Y p) ≤ ε) →
    ∃ᶠ x in Q.large, Q.reductionRankModulo x θ (X x.1) (Y x.1) + Q.reductionRankModulo x θ (Y x.1) (X x.1) ≤ 2 * ε := by
  refine (exists_half Q).imp fun c => .imp_right fun H X Y θ ε o k => frequently_inf_principal.2 (frequently_comap.2 (Eventually.frequently ?_))
  filter_upwards [H, k] with p ⟨μ, _, u, l⟩ k
  obtain ⟨v, u, le⟩ := exists_notMem_null_le_integral ((integrable_reductionRankModulo Q p θ (X p) (Y p) μ).fun_add (integrable_reductionRankModulo Q p θ (Y p) (X p) μ)) u
  exact ⟨(p, v), rfl, not_not.1 u, by linarith [l (X p) (Y p) θ o]⟩

def along (p : RayPrime) (θ : ℝ) (X Y : L.Sub ι) (s : Posn) (v : L.Place) : ℝ := Q.reductionRankModulo (p, v) (exp s.1 * θ) (Θ.tr s X) (Θ.tr s Y)

theorem along_mem (p s v) : along Q p θ X Y s v ∈ Icc 0 (Nat.card ι : ℝ) := ⟨Q.reductionRankModulo_nonneg .., Q.reductionRankModulo_le_card ..⟩

section
variable (p : RayPrime) (mx : Θ.field X) (my : Θ.field Y)
include mx my

theorem continuous_along (v) : Continuous (along Q p θ X Y · v) := by
  simp only [along, reductionRankModulo, mul_assoc]
  by_cases z : θ * Q.unit (p, v) = 0
  · simpa only [z, mul_zero, div_zero] using continuous_const
  · exact (continuous_excessUpToDepth (Θ.continuous_tr mx) (Θ.continuous_tr my) (by fun_prop) v).div (by fun_prop) fun _ => mul_ne_zero (exp_ne_zero _) z

theorem continuous_mean (μ : Measure L.Place) [IsFiniteMeasure μ] : Continuous fun s => ∫ v, along Q p θ X Y s v ∂μ :=
  continuous_of_dominated (fun _ => (measurable_reductionRankModulo ..).aestronglyMeasurable)
    (fun s => .of_forall fun v => (norm_of_nonneg (along_mem Q p s v).1).trans_le (along_mem Q p s v).2) (integrable_const _)
    (.of_forall (continuous_along Q p mx my))

theorem integrable_along (μ : Measure L.Place) [IsFiniteMeasure μ] (a b) : Integrable (along Q p θ X Y).uncurry ((volume.restrict (boxAt a b)).prod μ) :=
  .of_mem_Icc _ _ (measurable_uncurry_of_continuous_of_measurable (continuous_along Q p mx my) fun _ => measurable_reductionRankModulo ..).aemeasurable
    (.of_forall fun z => along_mem Q p z.1 z.2)

theorem integral_along_le [Q.OneOrbit] {v v'} (u : 0 < Q.unit (p, v)) (u' : 0 < Q.unit (p, v')) (o : 1 < a) (l : log p ≤ a) :
    ∫ s in boxAt 0 a, along Q p θ X Y s v' ≤ ∫ s in boxAt 0 (2 * a), along Q p θ X Y s v := by
  have lp := log_prime_pos p
  obtain ⟨t, e⟩ := OneOrbit.same u u'
  obtain ⟨n, m, -⟩ := existsUnique_add_zsmul_mem_Ico lp t.1 0
  replace e s : along Q p θ X Y s v' = along Q p θ X Y (s + (t + n • p.frob)) v := by
    refine (e _ (Θ.tr_mem s mx) (Θ.tr_mem s my)).trans (.trans ?_ (add_assoc s t _ ▸ (OneOrbit.periodic θ u mx my).zsmul n (s + t)).symm)
    simp only [Θ.tr_tr, mx, my, Prod.fst_add, exp_add, mul_assoc, mul_left_comm]
  simp only [e]
  rw [integral_boxAt_add (along Q p θ X Y · v)]
  refine setIntegral_mono_set (continuous_along Q p mx my v).integrableOn_boxAt (.of_forall fun s => (along_mem Q p s v).1) (LE.le.eventuallyLE ?_)
  rw [boxAt_eq o, boxAt_eq (by linarith)]
  refine fun s h => Ioo_subset_Ioo (α := ℝ) ?_ ?_ h <;> simp at m ⊢ <;> linarith

end

def periodic (p : RayPrime) : Measure L.Place := volume.withDensity fun v => .ofReal (Q.unit (p, v))

instance (p) : IsFiniteMeasure (periodic Q p) := isFiniteMeasure_withDensity_ofReal (Crossings.integrable_unit p).2

theorem integral_periodic (p) (f : L.Place → ℝ) : ∫ v, f v ∂periodic Q p = ∫ v, Q.unit (p, v) * f v := by
  simpa [Crossings.unit_nonneg, periodic] using
    integral_withDensity_eq_integral_toReal_smul (μ := volume) (Crossings.measurable_unit (Q := Q) p).ennreal_ofReal (by simp) f

variable [Q.OneOrbit]

theorem mean_le {p} (mx : Θ.field X) (my : Θ.field Y) {μ : Measure L.Place} [IsProbabilityMeasure μ] (u : ∀ᵐ v ∂μ, 0 < Q.unit (p, v)) (o : 1 < a) (big : log p ≤ a)
    (h : ∀ s, ∫ v, along Q p θ X Y s v ∂μ ≤ ε) : ∫ s in boxAt 0 a, ∫ v, along Q p θ X Y s v ∂periodic Q p ≤ log p * (2 * a * ε) := by
  have j := integrable_along Q (θ := θ) p mx my
  obtain ⟨v, u, le⟩ := exists_notMem_null_le_integral (j μ 0 (2 * a)).integral_prod_right u
  have k := integral_mono (j μ 0 (2 * a)).integral_prod_left (integrable_const ε) h
  simp only [Function.uncurry_apply_pair] at le k
  rw [integral_integral_swap (j μ _ _), integral_boxAt_const (by linarith)] at k
  have : 0 ≤ ε := (integral_nonneg fun v => (along_mem Q p 0 v).1).trans (h 0)
  grw [integral_integral_swap (j _ _ _), integral_periodic, ← Crossings.integral_unit_le (Q := Q), ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (Crossings.unit_nonneg _) (integral_nonneg fun s => (along_mem Q p s v).1))
    ((Crossings.integrable_unit p).mul_const _) (.of_forall fun v' => ?_)
  obtain z | z := (Crossings.unit_nonneg (Q := Q) (p, v')).eq_or_lt'
  · simp [z]
  · exact mul_le_mul_of_nonneg_left ((integral_along_le Q p mx my (not_not.1 u) z o big).trans (le.trans k)) z.le

theorem exists_scale : ∃ c > 0, ∃ G ∈ (cofinite : Filter RayPrime), ∀ {α : Type} (S : Finset α) (p : α → RayPrime) (X Y : α → L.Sub Unit) (θ : α → ℝ) (ε : ℝ),
    (∀ j ∈ S, p j ∈ G ∧ 0 < θ j ∧ Θ.field (X j) ∧ Θ.field (Y j) ∧
      ∀ s, distAt ((c * (exp s.1 * θ j) * log (p j)) • Θ.primes.div (p j)) (Θ.tr s (X j)) (Θ.tr s (Y j)) ≤ ε) →
    ∃ s, ∑ j ∈ S, ∫ v, excessUpToDepth (Θ.tr s (X j)) (Θ.tr s (Y j)) v (exp s.1 * θ j * Q.unit (p j, v)) ≤ exp s.1 * (4 * ε * ∑ j ∈ S, θ j * log (p j)) := by
  obtain ⟨c, o, H⟩ := exists_half Q
  refine ⟨c, o, _, H, fun S p X Y θ ε h => ?_⟩
  choose H o mx my h using h
  obtain ⟨a, a1, big⟩ := ((eventually_gt_atTop 1).and (S.eventually_all.2 fun j _ => eventually_ge_atTop (log (p j)))).exists
  have a0 := one_pos.trans a1
  let f j s := ∫ v, along Q (p j) (θ j) (X j) (Y j) s v ∂periodic Q (p j)
  have i j (m : j ∈ S) : IntegrableOn (fun s => θ j * f j s) (boxAt 0 a) := ((continuous_mean Q _ (mx j m) (my j m) _).const_mul _).integrableOn_boxAt
  have each j (m : j ∈ S) : ∫ s in boxAt 0 a, f j s ≤ log (p j) * (2 * a * (2 * ε)) := by
    obtain ⟨μ, _, u, l⟩ := H j m
    refine mean_le Q (mx j m) (my j m) u a1 (big j m) fun s => ?_
    specialize l (Θ.tr s (X j)) (Θ.tr s (Y j)) _ (mul_pos (exp_pos s.1) (o j m))
    grw [integral_add (integrable_reductionRankModulo ..) (integrable_reductionRankModulo ..), h j m s] at l
    exact (le_add_of_nonneg_right (integral_nonneg fun _ => Q.reductionRankModulo_nonneg ..)).trans l
  obtain ⟨s, -, l⟩ := exists_le_setAverage (by simpa) (by simp) (integrable_finsetSum S i)
  refine ⟨s, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (l.trans ?_) (exp_nonneg s.1))⟩
  · simp only [Finset.mul_sum, f, integral_periodic, ← integral_const_mul, along]
    exact Finset.sum_congr rfl fun j m => integral_congr_ae (.of_forall fun v => (Q.excTo_eq_reductionRankModulo (p j, v) ..).trans (by ring))
  · rw [setAverage_eq, integral_finsetSum _ i, real_boxAt a0.le, smul_eq_mul, inv_mul_le_iff₀ a0, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j m => by rw [integral_const_mul]; nlinarith [each j m, o j m]

end RankTwoForms.Square.Orbit
