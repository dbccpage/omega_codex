import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {α ι β : Type*} [MulAction 𝔖 β] {z : β} {l : Filter α} {f g : α → E} {a b : E} {s ε : ℝ}

variable (E) in
def Meas : Type := E

instance : Ring (Meas E) := inferInstanceAs (Ring E)
def toMeas : E ≃+* Meas E := .refl E

namespace Valued.Measure

@[irreducible] def size (a : E) : ℝ := ⨆ n : ℕ, rks n a / 2 ^ n

theorem rks_div_le (n : ℕ) (a : E) : rks n a / 2 ^ n ≤ rks n a := div_le_self (rks_nonneg ..) (one_le_pow₀ one_le_two)

theorem size_le : size a ≤ ε ↔ ∀ n : ℕ, rks n a / 2 ^ n ≤ ε := by
  rw [size]
  exact ciSup_le_iff ⟨1, forall_mem_range.2 fun n => (rks_div_le n a).trans (rks_le_one ..)⟩

theorem le_size (n : ℕ) (a : E) : rks n a / 2 ^ n ≤ size a := size_le.1 le_rfl n

variable (E) in
abbrev normed : NormedAddCommGroup (Meas E) := AddGroupNorm.toNormedAddCommGroup
  { toFun a := size (toMeas.symm a)
    map_zero' := by simp [size]
    neg' a := by simp [size]
    add_le' a b := size_le.2 fun n => by grw [map_add, rks_add_le, add_div, le_size, le_size]
    eq_zero_of_map_eq_zero' a h := toMeas.symm.map_eq_zero_iff.1 <| eq_zero_of_rks fun s =>
      le_antisymm ((rks_mono _ (Nat.le_ceil s)).trans (by simpa [div_le_iff₀] using size_le.1 h.le ⌈s⌉₊)) (rks_nonneg ..) }

theorem tendsto_of_bounds {u : α → ℝ} (p : ∀ i, 0 ≤ u i) (h : ∀ ε > 0, ∃ w : α → ℝ, Tendsto w l (𝓝 0) ∧ ∀ᶠ i in l, u i ≤ ε + w i) :
    Tendsto u l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun i => n.trans_le (p i), fun ε q => ?_⟩
  obtain ⟨w, t, k⟩ := h _ (half_pos q)
  filter_upwards [k, t.eventually_lt_const (half_pos q)] with i _ _ using by linarith

end Valued.Measure

open Valued.Measure

instance Meas.metric : MetricSpace (Meas E) := (normed E).toMetricSpace
instance Meas.uniformGroup : IsUniformAddGroup (Meas E) := letI := normed E; SeminormedAddCommGroup.to_isUniformAddGroup

def distInMeasureFromZero (a : E) : ℝ := dist (toMeas a) 0

theorem Valued.Measure.mnorm_eq (a : E) : distInMeasureFromZero a = size a := letI := normed E; dist_zero_right (toMeas a)

@[simp] theorem dist_toMeas (a b : E) : dist (toMeas a) (toMeas b) = distInMeasureFromZero (a - b) :=
  letI := normed E; (dist_eq_norm (toMeas a) (toMeas b)).trans (mnorm_eq (a - b)).symm

@[simp] theorem mnorm_nonneg (a : E) : 0 ≤ distInMeasureFromZero a := dist_nonneg
@[simp] theorem distInMeasureFromZero_eq_zero : distInMeasureFromZero a = 0 ↔ a = 0 := dist_eq_zero.trans toMeas.map_eq_zero_iff
@[simp] theorem distInMeasureFromZero_neg : distInMeasureFromZero (-a) = distInMeasureFromZero a := by simp [mnorm_eq, size]
@[simp] theorem distInMeasureFromZero_smul (g : 𝔖) : distInMeasureFromZero (g • a) = distInMeasureFromZero a := by simp [mnorm_eq, size]
@[simp] theorem ValuedFieldHom.distInMeasureFromZero_map (φ : E →ᵥ E') : distInMeasureFromZero (φ a) = distInMeasureFromZero a := by simp [mnorm_eq, size]

theorem distInMeasureFromZero_add_le (a b : E) : distInMeasureFromZero (a + b) ≤ distInMeasureFromZero a + distInMeasureFromZero b :=
  (dist_triangle _ (toMeas b) _).trans_eq (by rw [dist_toMeas, add_sub_cancel_right]; rfl)

theorem distInMeasureFromZero_le_rank (a : E) : distInMeasureFromZero a ≤ ‖a‖ := mnorm_eq a ▸ size_le.2 fun n => (rks_div_le n a).trans (rks_le_rank ..)

theorem distInMeasureFromZero_le_of_rks {b : E'} (h : ∀ s, 0 ≤ s → rks s a ≤ rks s b) : distInMeasureFromZero a ≤ distInMeasureFromZero b := by
  rw [mnorm_eq, mnorm_eq]
  exact size_le.2 fun n => by grw [h n n.cast_nonneg, le_size]

theorem rks_le_distInMeasureFromZero (n : ℕ) (a : E) : rks n a ≤ 2 ^ n * distInMeasureFromZero a := mnorm_eq a ▸ (div_le_iff₀' (by positivity)).1 (le_size n a)

theorem distInMeasureFromZero_le_rks (n : ℕ) (a : E) : distInMeasureFromZero a ≤ rks n a + 2⁻¹ ^ n := by
  refine mnorm_eq a ▸ size_le.2 fun m => ?_
  rcases le_total m n with h | h
  · exact le_add_of_le_of_nonneg ((rks_div_le m a).trans (by gcongr)) (by positivity)
  · refine le_add_of_nonneg_of_le (rks_nonneg ..) ?_
    rw [inv_pow, inv_eq_one_div]
    gcongr <;> simp

theorem tendstoM_iff_distInMeasureFromZero : TendstoM f l a ↔ Tendsto (fun i => distInMeasureFromZero (f i - a)) l (𝓝 0) := by
  refine ⟨fun h => tendsto_of_bounds (by simp) fun ε p => ?_, fun h s => ?_⟩
  · obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one p (two_inv_lt_one (α := ℝ))
    exact ⟨_, h n, .of_forall fun i => by linarith [distInMeasureFromZero_le_rks n (f i - a)]⟩
  · exact squeeze_zero (by simp) (fun i => (rks_mono _ (Nat.le_ceil s)).trans (rks_le_distInMeasureFromZero ..)) (by simpa using h.const_mul (2 ^ ⌈s⌉₊))

theorem tendstoM_iff : TendstoM f l a ↔ Tendsto (fun i => toMeas (f i)) l (𝓝 (toMeas a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_toMeas, tendstoM_iff_distInMeasureFromZero]

theorem tendstoM_sub_zero : TendstoM (fun i => f i - a) l 0 ↔ TendstoM f l a := by simp [TendstoM]
theorem tendstoM_const : TendstoM (fun _ => a) l a := tendstoM_iff.2 tendsto_const_nhds

theorem tendstoM_of_rank (h : Tendsto f l (𝓝 a)) : TendstoM f l a := fun _ =>
  squeeze_zero (by simp) (fun _ => rks_le_rank ..) (tendsto_iff_norm_sub_tendsto_zero.1 h)

theorem tendstoM_of_v (h : ∀ s : ℝ, ∀ᶠ i in l, s ≤ v (f i - a)) : TendstoM f l a := fun s =>
  tendsto_nhds_of_eventually_eq ((h (s + 1)).mono fun _ k => rks_eq_zero_of_le k (lt_add_one s))

@[fun_prop] theorem continuous_toMeas : Continuous (toMeas : E → Meas E) :=
  continuous_iff_continuousAt.2 fun _ => tendstoM_iff.1 (tendstoM_of_rank tendsto_id)

theorem Valued.Measure.tendstoM_symm (a : Meas E) : TendstoM toMeas.symm (𝓝 a) (toMeas.symm a) := tendstoM_iff.2 tendsto_id

theorem Meas.nhds_basis (a : E) : (𝓝 (toMeas a)).HasBasis (fun p : ℝ × ℝ => 0 < p.2) fun p => {b | rks p.1 (toMeas.symm b - a) < p.2} := by
  refine Metric.nhds_basis_ball.to_hasBasis' (fun ε p => ?_) fun p q => (tendstoM_symm (toMeas a) p.1).eventually_lt_const q
  obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one (half_pos p) (two_inv_lt_one (α := ℝ))
  refine ⟨(n, ε / 2), half_pos p, toMeas.surjective.forall.2 fun b (h : rks n (b - a) < ε / 2) => ?_⟩
  rw [Metric.mem_ball, dist_toMeas]
  linarith [distInMeasureFromZero_le_rks n (b - a)]

theorem tendstoM_mul_zero (t : ∀ ε > 0, ∃ s, ∀ᶠ i in l, rks s (f i) ≤ ε) (h : TendstoM g l 0) :
    TendstoM (fun i => f i * g i) l 0 ∧ TendstoM (fun i => g i * f i) l 0 := by
  constructor <;> refine fun s => tendsto_of_bounds (by simp) fun ε p => ?_ <;> obtain ⟨r, k⟩ := t ε p <;>
    refine ⟨_, h (s - r), k.mono fun i m => ?_⟩ <;> grw [← m]
  · simpa using rks_mul_le r (s - r) (f i) (g i)
  · simpa [add_comm] using rks_mul_le (s - r) r (g i) (f i)

theorem Valued.Measure.exists_rks_lt (a : E) (p : 0 < ε) : ∃ s, rks s a < ε := ((tendsto_rks_atBot a).eventually_lt_const p).exists

namespace TendstoM

theorem add (h : TendstoM f l a) (k : TendstoM g l b) : TendstoM (fun i => f i + g i) l (a + b) :=
  tendstoM_iff.2 ((tendstoM_iff.1 h).add (tendstoM_iff.1 k))

theorem sub (h : TendstoM f l a) (k : TendstoM g l b) : TendstoM (fun i => f i - g i) l (a - b) :=
  tendstoM_iff.2 ((tendstoM_iff.1 h).sub (tendstoM_iff.1 k))

theorem neg (h : TendstoM f l a) : TendstoM (fun i => -f i) l (-a) := tendstoM_iff.2 (tendstoM_iff.1 h).neg
theorem smul (h : TendstoM f l a) (g : 𝔖) : TendstoM (fun i => g • f i) l (g • a) := by simpa [TendstoM, ← smul_sub] using h

theorem sum {S : Finset ι} {f : ι → α → E} {a : ι → E} (h : ∀ j ∈ S, TendstoM (f j) l (a j)) :
    TendstoM (fun i => ∑ j ∈ S, f j i) l (∑ j ∈ S, a j) := by
  simp only [tendstoM_iff, map_sum] at h ⊢
  exact tendsto_finsetSum S h

theorem comp (h : TendstoM f l a) {m : Filter ι} {j : ι → α} (k : Tendsto j m l) : TendstoM (fun i => f (j i)) m a := fun s => (h s).comp k
theorem congr (h : TendstoM f l a) (e : ∀ᶠ i in l, f i = g i) : TendstoM g l a := fun s => (h s).congr' (e.mono fun _ e => by simp only [e])

theorem unique [l.NeBot] (h : TendstoM f l a) (k : TendstoM f l b) : a = b :=
  toMeas.injective (tendsto_nhds_unique (tendstoM_iff.1 h) (tendstoM_iff.1 k))

theorem map (h : TendstoM f l a) (φ : E →ᵥ E') : TendstoM (fun i => φ (f i)) l (φ a) := by simpa only [TendstoM, ← map_sub, φ.rks_map] using h

theorem rks (h : TendstoM f l a) (s : ℝ) : Tendsto (fun i => rks s (f i)) l (𝓝 (rks s a)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_rks_sub_le ..) (h s))

theorem mul (h : TendstoM f l a) (k : TendstoM g l b) : TendstoM (fun i => f i * g i) l (a * b) := by
  have x := tendstoM_mul_zero (fun _ p => (exists_rks_lt a p).imp fun s => (h.rks s).eventually_le_const) (tendstoM_sub_zero.2 k)
  have y := tendstoM_mul_zero (f := fun _ => b) (fun _ p => (exists_rks_lt b p).imp fun _ q => .of_forall fun _ => q.le) (tendstoM_sub_zero.2 h)
  exact tendstoM_sub_zero.1 (by simpa [mul_sub, sub_mul] using x.1.add y.2)

theorem pow (h : TendstoM f l a) (n : ℕ) : TendstoM (fun i => f i ^ n) l (a ^ n) := by
  induction n with
  | zero => simpa using tendstoM_const
  | succ n k => simpa only [pow_succ] using k.mul h

theorem inverse (h : TendstoM f l a) (u : IsUnit a) (k : ∀ᶠ i in l, IsUnit (f i)) : TendstoM (fun i => Ring.inverse (f i)) l (Ring.inverse a) := by
  have t (ε) (p : ε > 0) : ∃ s, ∀ᶠ i in l, QuaternionForms.rks s (Ring.inverse (f i)) ≤ ε := by
    obtain ⟨s, q⟩ := ((tendsto_rks_atTop a).eventually_const_lt (sub_lt_self _ p)).exists
    use -s - 1
    filter_upwards [k, (h.rks s).eventually_const_lt q] with i w q
    linarith [rks_add_rks_inverse_le (s := s) (r := -s - 1) (Ring.mul_inverse_cancel _ w) (by linarith), isUnit_iff_rank.1 u]
  have x := (tendstoM_mul_zero t (tendstoM_sub_zero.2 h)).1.mul (tendstoM_const (a := -Ring.inverse a))
  rw [zero_mul] at x
  exact tendstoM_sub_zero.1 (x.congr (k.mono fun i w => by simp [mul_sub, sub_mul, Ring.inverse_mul_cancel _ w, Ring.mul_inverse_cancel_right _ _ u]))

end TendstoM

@[simp] theorem ValuedFieldHom.tendstoM_map (φ : E →ᵥ E') : TendstoM (fun i => φ (f i)) l (φ a) ↔ TendstoM f l a := by
  simp only [TendstoM, ← map_sub, φ.rks_map]

instance Meas.topologicalRing : IsTopologicalRing (Meas E) where
  continuous_mul := continuous_iff_continuousAt.2 fun p =>
    (tendstoM_iff (E := E)).1 (((tendstoM_symm p.1).comp continuousAt_fst).mul ((tendstoM_symm p.2).comp continuousAt_snd))

theorem Valued.Measure.cauchy_toMeas [l.NeBot] :
    Cauchy (l.map fun i => toMeas (f i)) ↔ TendstoM (fun p : α × α => f p.1 - f p.2) (l ×ˢ l) 0 := by
  rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
  simp [tendstoM_iff_distInMeasureFromZero]

theorem vComplete_iff : VComplete E ↔ CompleteSpace (Meas E) := by
  refine ⟨fun h => Metric.complete_of_cauchySeq_tendsto fun u c => ?_, fun h => ⟨fun u c => ?_⟩⟩
  · obtain ⟨a, t⟩ := h.out (fun n => toMeas.symm (u n)) (by rw [← prod_atTop_atTop_eq]; exact cauchy_toMeas.1 c)
    exact ⟨toMeas a, (tendstoM_iff.1 t :)⟩
  · rw [← prod_atTop_atTop_eq] at c
    obtain ⟨a, t⟩ := h.complete (cauchy_toMeas.2 c)
    exact ⟨toMeas.symm a, tendstoM_iff.2 t⟩

instance Meas.complete [VComplete E] : CompleteSpace (Meas E) := vComplete_iff.1 ‹_›

theorem exists_tendstoM [VComplete E] [l.NeBot] (h : TendstoM (fun p : α × α => f p.1 - f p.2) (l ×ˢ l) 0) : ∃ a, TendstoM f l a :=
  let ⟨a, t⟩ := CompleteSpace.complete (cauchy_toMeas.2 h); ⟨toMeas.symm a, tendstoM_iff.2 t⟩

theorem exists_tendstoM_of_summable [VComplete E] {f : ℕ → E} (h : ∀ s, Summable fun n => rks s (f (n + 1) - f n)) : ∃ a, TendstoM f atTop a := by
  refine VComplete.out f fun s => squeeze_zero (by simp) ?_ (cauchySeq_iff_tendsto_dist_atTop_0.1 (h s).hasSum.tendsto_sum_nat.cauchySeq)
  rintro ⟨m, n⟩
  simp only [sub_zero]
  wlog k : n ≤ m
  · rw [rks_sub_comm, dist_comm]
    exact this h s n m (by omega)
  rw [← Finset.sum_Ico_sub f k, Real.dist_eq, ← Finset.sum_Ico_eq_sub _ k]
  exact (rks_sum_le ..).trans (le_abs_self _)

end QuaternionForms
