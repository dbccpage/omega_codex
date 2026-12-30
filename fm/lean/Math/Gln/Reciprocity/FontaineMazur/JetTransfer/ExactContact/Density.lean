import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.LongIntervals

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {E W B : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

open DeRham
open scoped BigOperators

variable [Fintype K] {G : Ground Λ}

theorem inf_jets_eq_intervalStepFunction {i : Short G K} (h : IsPrecurve V i.d i.S) {a : ℝ} (ha : 0 ≤ a) (ν : ℝ) :
    Finset.univ.inf (i.jets ν · a) = i.S (base (intervalStepFunction a (log ν) (log ν + i.η))) := by
  classical
  simp only [Short.jets, max_eq_left ha]
  rw [← h.map_sum (fun κ _ => (isDivisor_sheet κ).smul ha) fun κ _ κ' _ ne x => by simp only [smul_cell_apply]; grind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Finset.sum_apply, smul_cell_apply]
  simp [intervalStepFunction, indicator_apply, ite_and]

theorem frequently_red_jets_le {p : ℕ} (hp : p.Prime) {δ : Λ} (le : δ ≤ P p) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), ∀ a > 0, ∀ b > 0, ∀ᶠ i in Short.filter G V Q,
      (Finset.univ.inf (i.jets r · (a + b))).red ((r * b) • δ) ≤ (Finset.univ.inf (i.jets 1 · a)).red ((r * b) • δ) := by
  have pos := hp.log_pos
  refine (tendsto_exp_atBot_nhdsGT.comp ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const pos)).frequently
    ((eventually_lt_atBot (0 : ℤ)).mono fun j neg a ha b hb => ?_).frequently
  refine Short.eventually_iff.2 (.of_forall fun η => .of_forall fun d S h => ?_)
  rw [inf_jets_eq_intervalStepFunction (i := ⟨η, d, S⟩) h.1 ha.le, inf_jets_eq_intervalStepFunction (i := ⟨η, d, S⟩) h.1 (by positivity)]
  simp only [Function.comp_apply, id, log_exp, log_one]
  refine Bundle.Sub.red_le_of_depth_le ?_ (smul_le_smul_of_nonneg_left le (by positivity))
  rw [← zero_add (intervalStepFunction a _ _), ← zero_add (intervalStepFunction (a + b) _ _)]
  refine h.fermat_base hp ⟨le_rfl, integrable_zero ..⟩ (isDivisor_intervalStepFunction (by positivity)) (isDivisor_intervalStepFunction ha.le) neg.ne
    (by positivity) fun u hu => ?_
  have mem := mem_of_indicator_ne_zero hu.ne'
  have : j * log p < 0 := mul_neg_of_neg_of_pos (Int.cast_lt_zero.2 neg) pos
  rw [intervalStepFunction, intervalStepFunction, indicator_of_mem mem, indicator_of_mem (by constructor <;> linarith [mem.1, mem.2]),
    add_le_add_iff_left, div_le_iff₀' (by positivity)]
  gcongr
  refine le_min ?_ ?_ <;> gcongr 1 <;> linarith [mem.1]

theorem step_neg_eq_top {y : RealFiltration W.Sub} {a : ℝ} (le : .const (-a) ≤ y) : y.step (-a) = ⊤ := by
  simpa [RealFiltration.step_const] using le (-a)

theorem IsTypical.isLoss {t : Tensor E G.toBundle B} (h : IsTypical V Q d S t) {p : ℕ} (hp : p.Prime) {𝔡 : ℝ} (nonneg : 0 ≤ 𝔡)
    {loss : (K → RealFiltration G.Sub) → ℝ}
    (density : ∀ (y : K → RealFiltration G.Sub) (a δ : ℝ), 0 ≤ a → (∀ κ, y κ ∈ Icc (.const (-a)) (.const 0)) → 2 * 𝔡 * a < δ →
      HasDensity V Q (δ • P p) y (size (P p) * (𝔡 / 2 * 𝔼 κ, ‖y κ‖ ^ 2 - loss y))) : IsLoss t S d (P p) 𝔡 loss := by
  intro y a u r δ ha mem r0 short room deep
  have two : log 2 ≤ log p := log_le_log two_pos (mod_cast hp.two_le)
  rw [h.eq_integral (smul_nonneg (deep.le.trans' (by positivity)) (P.nonneg p)) le_rfl ha (fun κ => step_neg_eq_top (mem κ).1) hp
    (by linarith) (by linarith [log_two_gt_d9]) (by simpa) fun w hw => density _ (a * exp w) δ (by positivity) (fun κ => ?_)
      (deep.trans_le' (by rw [← mul_assoc]; gcongr _ * exp ?_; exact hw.2.le)), ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [Pi.smul_apply, EuclideanCone.norm_smul, coe_toNNReal _ (exp_nonneg w), mul_pow, ← Finset.mul_expect]
    field_simp
  · constructor <;> intro s
    · simpa [RealFiltration.step_smul, RealFiltration.step_const, exp_pos, exp_nonneg, div_le_iff₀] using (mem κ).1 (s / exp w)
    · simpa [RealFiltration.step_smul, RealFiltration.step_const, exp_pos, exp_nonneg, div_le_iff₀] using (mem κ).2 (s / exp w)

end FontaineMazurTheory.Transfer
