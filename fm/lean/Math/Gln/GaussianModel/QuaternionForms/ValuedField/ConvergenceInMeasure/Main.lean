import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Limit

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {α ι β : Type*} [MulAction 𝔖 β] {z : β} {l : Filter α} {f g : α → E} {a b : E} {s ε : ℝ}

open Valued.Measure

namespace 𝒪

instance metric : MetricSpace (𝒪 E) := .induced (fun a : 𝒪 E => toMeas (a : E)) (fun _ _ h => 𝒪.ext (toMeas.injective h)) inferInstance
theorem dist_eq (a b : 𝒪 E) : dist a b = distInMeasureFromZero ((a : E) - b) := dist_toMeas (a : E) b

end 𝒪

namespace Valued.Measure

variable (E) in
def incl : 𝒪 E →+* Meas E := toMeas.toRingHom.comp (𝒪.incl E).toRingHom

theorem isometry_incl : Isometry (incl E) := .of_dist_eq fun _ _ => rfl

end Valued.Measure

namespace 𝒪

instance uniformGroup : IsUniformAddGroup (𝒪 E) := isometry_incl.isUniformInducing.isUniformAddGroup (incl E)
instance topologicalRing : IsTopologicalRing (𝒪 E) where toContinuousMul := isometry_incl.isEmbedding.continuousMul (incl E)
instance isometricSMul : IsIsometricSMul 𝔖 (𝒪 E) := ⟨fun g => .of_dist_eq fun a b => by simp [dist_eq, ← smul_sub]⟩

theorem tendsto_iff {f : α → 𝒪 E} {a : 𝒪 E} : Tendsto f l (𝓝 a) ↔ TendstoM (fun i => (f i : E)) l a := by
  rw [tendstoM_iff]
  exact isometry_incl.tendsto_nhds_iff

instance complete [VComplete E] : CompleteSpace (𝒪 E) := by
  refine ⟨fun {l} c => ?_⟩
  have := c.1
  obtain ⟨a, t⟩ := exists_tendstoM ((cauchy_toMeas (f := fun a : 𝒪 E => (a : E))).1 (c.map isometry_incl.uniformContinuous))
  exact ⟨mk a (t.le_v (by simp)), tendsto_iff (f := id).2 t⟩

theorem _root_.QuaternionForms.Valued.Measure.tendstoM_coe (a : 𝒪 E) : TendstoM (fun b : 𝒪 E => (b : E)) (𝓝 a) a := tendsto_iff.1 tendsto_id

theorem _root_.QuaternionForms.Valued.Measure.summable_int [CompleteSpace (𝒪 E)] {f : ι → 𝒪 E} (h : ∀ s, Summable fun i => rks s (f i : E)) : Summable f := by
  refine summable_iff_vanishing.2 fun U m => ?_
  rw [isometry_incl.isEmbedding.nhds_eq_comap] at m
  obtain ⟨p, q, k⟩ := ((Meas.nhds_basis (0 : E)).comap (incl E)).mem_iff.1 m
  refine ((h p.1).vanishing (Iio_mem_nhds q)).imp fun S w T d => k ?_
  change rks p.1 (𝒪.incl E _ - 0) < p.2
  rw [sub_zero, map_sum]
  exact (rks_sum_le ..).trans_lt (w T d)

theorem _root_.QuaternionForms.vComplete_of_int (h : CompleteSpace (𝒪 E)) : VComplete E := by
  let _ := normed E
  refine vComplete_iff.2 (NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u k => ?_)
  obtain ⟨u, rfl⟩ := toMeas.surjective.comp_left u
  have k : Summable fun n => distInMeasureFromZero (u n) := k.congr fun n => (mnorm_eq (u n)).symm
  have m (s) : Summable fun n => rks s (u n) :=
    (k.mul_left _).of_nonneg_of_le (by simp) fun n => (rks_mono _ (Nat.le_ceil s)).trans (rks_le_distInMeasureFromZero ..)
  choose b p _ r using fun n => exists_le_v_rank 0 (u n)
  rw [EReal.coe_zero] at p
  obtain ⟨x, hx⟩ : Summable fun n => u n - b n := .of_norm (by simpa only [r] using m 0)
  obtain ⟨y, hy⟩ := summable_int (f := fun n => mk (b n) (p n)) fun s => ((m s).add (m 0)).of_nonneg_of_le (by simp) fun n => by
    grw [← r, ← rks_le_rank s, ← rks_sub_le, sub_sub_cancel, coe_mk]
  have t := (hx.map toMeas continuous_toMeas).add (hy.map (Valued.Measure.incl E) isometry_incl.continuous)
  exact ⟨_, (t.congr_fun fun n => by simp [Valued.Measure.incl]).tendsto_sum_nat⟩

@[fun_prop] theorem continuous_rks (s : ℝ) : Continuous fun a : 𝒪 E => rks s (a : E) := continuous_iff_continuousAt.2 fun a => (tendstoM_coe a).rks s

@[fun_prop] theorem continuous_lenTo (s : ℝ) : Continuous fun a : 𝒪 E => lenTo s (a : E) :=
  continuous_iff_continuousAt.2 fun a => (tendstoM_coe a).lenTo s

theorem lowerSemicontinuous_len : LowerSemicontinuous fun a : 𝒪 E => len (a : E) := lowerSemicontinuous_iff_le_liminf.2 fun a => (tendstoM_coe a).len_le

theorem isClosed_le_v (t : EReal) : IsClosed {a : 𝒪 E | t ≤ v (a : E)} :=
  IsSeqClosed.isClosed fun _ _ m k => (tendsto_iff.1 k).le_v (.of_forall m)

theorem isClosed_lies (S : Set Site) : IsClosed {a : 𝒪 E | Lies S a} :=
  IsSeqClosed.isClosed fun _ _ m k => lies_coe.1 ((tendsto_iff.1 k).lies (.of_forall fun n => lies_coe.2 (m n)))

theorem tendsto_zero_iff_lenTo {f : α → 𝒪 E} : Tendsto f l (𝓝 0) ↔ ∀ s, 0 < s → Tendsto (fun i => lenTo s (f i : E)) l (𝓝 s) := by
  refine tendsto_iff.trans ⟨fun h s p => by simpa [p.le] using h.lenTo s, fun h s => ?_⟩
  obtain ⟨r, p, q⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop s)).exists
  have t := ((h (r + 1) (by positivity)).sub (h r p)).const_sub 1
  rw [add_sub_cancel_left, sub_self] at t
  refine squeeze_zero (by simp) (fun i => ?_) t
  rw [coe_zero, sub_zero]
  linarith [lenTo_sub_le p.le (lt_add_one r).le (f i : E), rks_mono (f i : E) q]

theorem summable [VComplete E] {f : ι → 𝒪 E} (h : ∀ s, Summable fun i => rks s (f i : E)) : Summable f := summable_int h

theorem summable_of_v [VComplete E] {f : ι → 𝒪 E} (h : ∀ s : ℝ, ∀ᶠ i in cofinite, s ≤ v (f i : E)) : Summable f :=
  summable fun s => summable_of_hasFiniteSupport ((h (s + 1)).mono fun _ k => rks_eq_zero_of_le k (lt_add_one s))

theorem le_v_tsum {f : ι → 𝒪 E} {t : EReal} (h : ∀ i, t ≤ v (f i : E)) : t ≤ v ((∑' i, f i : 𝒪 E) : E) := by
  by_cases k : Summable f
  · refine (isClosed_le_v t).mem_of_tendsto k.hasSum (.of_forall fun S => ?_)
    change t ≤ v (𝒪.incl E _)
    rw [map_sum]
    exact le_v_sum fun i _ => h i
  · simp [tsum_eq_zero_of_not_summable k]

end 𝒪

theorem ValuedFieldHom.isometry_int (φ : E →ᵥ E') : Isometry φ.int := .of_dist_eq fun a b => by simp only [𝒪.dist_eq, coe_int, ← map_sub, distInMeasureFromZero_map]

theorem NHom.lipschitz_field (φ : K →ᵣ 𝒪 E) : LipschitzWith 1 φ := .mk_one fun a b => by
  grw [𝒪.dist_eq, distInMeasureFromZero_le_rank, ← 𝒪.coe_sub, ← map_sub, φ.rank_coe_map, dist_eq_norm]

end QuaternionForms
