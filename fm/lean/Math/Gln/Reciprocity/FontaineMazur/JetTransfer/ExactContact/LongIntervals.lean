import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.NullDivisorReduction

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {E W B : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

open DeRham Bundle

variable [Fintype K] {G : Ground Λ} {y : K → RealFiltration G.Sub} {t : Tensor E G.toBundle B} {a b u v x : ℝ} {δ : Λ} {p : ℕ}

variable (V Q) in
def HasDensity (δ : Λ) (y : K → RealFiltration G.Sub) (x : ℝ) : Prop :=
  Tendsto (fun i : Short G K => i.d / i.η * sheetContact G.tensor i.S δ (Ico 0 i.η) y) (Short.filter G V Q) (𝓝 x)

theorem HasDensity.sum {ι : Type} {s : Finset ι} {δ : ι → Λ} {x : ι → ℝ} (nonneg : ∀ i, 0 ≤ δ i)
    (apart : ∀ i j, i ≠ j → δ i ⊓ δ j = 0) (h : ∀ i ∈ s, HasDensity V Q (δ i) y (x i)) :
    HasDensity V Q (∑ i ∈ s, δ i) y (∑ i ∈ s, x i) := by
  have add (U : K → G.Sub) (s : Finset ι) : jointContact (∑ i ∈ s, δ i) U = ∑ i ∈ s, jointContact (δ i) U := by
    induction s using Finset.cons_induction with
    | empty => exact joint_zero
    | cons i s out ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      exact joint_add (Depth.inf_sum_eq_zero (nonneg i) fun j hj => apart i j (ne_of_mem_of_not_mem hj out).symm)
  exact (tendsto_finsetSum s h).congr fun i => by simp only [sheetContact, add, Finset.mul_sum]

variable (h : IsTypical V Q d S t) (hδ : 0 ≤ δ) (le : δ ≤ b • P p) (ha : 0 ≤ a) (top : ∀ κ, (y κ).step (-a) = ⊤)
include h hδ le ha top

theorem IsTypical.tendsto_div (density : HasDensity V Q δ ((exp v).toNNReal • y) x) :
    Tendsto (fun η => d * sheetContact t S δ (Ico v (v + η)) y / η) (𝓝[>] 0) (𝓝 (x / exp v)) := by
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε pos
  obtain ⟨θ, θ0, room⟩ := exists_pos_mul_lt h.pos a
  filter_upwards [Short.eventually_iff.1 (Metric.tendsto_nhds.1 (density.div_const (exp v)) ε pos), Ioo_mem_nhdsGT θ0]
    with η near ⟨η0, small⟩
  have iff (z : ℝ) : dist (z / η) (x / exp v) ≤ ε ↔ |z - η * (x / exp v)| ≤ ε * η := by
    rw [Real.dist_eq, div_sub' η0.ne', abs_div, abs_of_pos η0, div_le_iff₀ η0]
  refine (iff _).2 (h.abs_sub_le hδ le ha top (by linarith) (by nlinarith) ?_)
  filter_upwards [(tendsto_id.const_mul_atTop (exp_pos v)).eventually near] with d' near S' hS
  refine (iff _).1 (le_of_eq_of_le (congrArg (dist · _) ?_) (near _ (hS.rightTranslate (.central v))).le)
  simp only [sheetContact_rightTranslate, id]
  field_simp

theorem IsTypical.eq_integral (hp : p.Prime) {Φ : ℝ → ℝ} (uv : u ≤ v) (short : v - u ≤ log p) (room : a * (v - u) < d)
    (density : ∀ w ∈ Ioo u v, HasDensity V Q δ ((exp w).toNNReal • y) (Φ w)) :
    d * sheetContact t S δ (Ico u v) y = ∫ w in u..v, Φ w / exp w := by
  let f (w z : ℝ) := d * sheetContact t S δ (Ico w z) y
  have split {w z} (uw : u ≤ w) (wz : w ≤ z) (zv : z ≤ v) : f u z - f u w = f w z := by
    simp only [f]
    rw [sheetContact_split t h.toIsPrecurve ha top hp hδ le uw wz (by linarith) (by nlinarith)]
    ring
  have nonneg (w z) : 0 ≤ f w z := mul_nonneg h.pos.le joint_nonneg
  have bound {w z} (wz : w ≤ z) : f w z ≤ size δ * a * (z - w) := by
    have h1 := joint_le hδ fun κ => intervalStepFunction_le_condition (u := w) (v := z) t h.toIsPrecurve ha (top κ) κ
    have h2 := h.le_val (isDivisor_intervalStepFunction (u := w) (v := z) ha).base
    rw [t.dim_eq, t.val_left, h.dim_eq, G.dim_eq] at h1
    rw [deg_base, deg_intervalStepFunction wz] at h2
    exact (mul_le_mul_of_nonneg_left h1 h.pos.le).trans (by linarith [mul_le_mul_of_nonneg_left h2 (size_nonneg hδ)])
  have cont : ContinuousOn (f u) (Icc u v) := by
    refine (LipschitzOnWith.of_dist_le' (K := size δ * a) fun z hz w hw => ?_).continuousOn
    wlog wz : w ≤ z generalizing w z
    · simpa only [dist_comm] using this w hw z hz (le_of_not_ge wz)
    rw [Real.dist_eq, Real.dist_eq, split hw.1 wz hz.2, abs_of_nonneg (nonneg ..), abs_of_nonneg (sub_nonneg.2 wz)]
    exact bound wz
  have lim (w hw) := h.tendsto_div hδ le ha top (density w hw)
  have deriv (w) (hw : w ∈ Ioo u v) : HasDerivWithinAt (f u) (Φ w / exp w) (Ioi w) w := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have shift : Tendsto (· - w) (𝓝[>] w) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhdsWithin_of_tendsto_nhds (tendsto_sub_nhds_zero_iff.2 tendsto_id), eventually_nhdsWithin_of_forall fun _ h => by simpa using h⟩
    refine ((lim w hw).comp shift).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hw.2] with z hz
    rw [slope_def_field, split hw.1.le hz.1.le hz.2.le, Function.comp_apply, add_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le uv cont deriv ((intervalIntegrable_iff_integrableOn_Ioc_of_le uv).2
    (intervalIntegral.integrableOn_deriv_right_of_nonneg cont deriv fun w hw => ge_of_tendsto (lim w hw)
      (eventually_nhdsWithin_of_forall fun η pos => div_nonneg (nonneg ..) (le_of_lt pos)))), split le_rfl uv le_rfl]

end FontaineMazurTheory.Transfer
