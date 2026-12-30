import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Density

noncomputable section

open MeasureTheory Real Filter Topology Metric

namespace FontaineMazurTheory.BaseCurve

open Weil

variable {D D' M : ℝ → ℝ} {F F' : ℕ → ℝ → ℝ} {a δ h u v : ℝ} {p : ℕ} {j m : ℤ}

theorem ceil_div_eq_iff (pos : 0 < h) {k : ℤ} : ⌈u / h⌉ = k ↔ (k - 1) * h < u ∧ u ≤ k * h := by
  rw [Int.ceil_eq_iff, lt_div_iff₀ pos, div_le_iff₀ pos]

theorem dist_ceil_le (pos : 0 < h) (u : ℝ) : dist u (⌈u / h⌉ * h) ≤ h := by
  have := (ceil_div_eq_iff (u := u) pos).1 rfl
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

theorem ceil_add_period (pos : 0 < h) (hm : m * h = log p) (u : ℝ) (j : ℤ) :
    ⌈(u + j * log p) / h⌉ = ⌈u / h⌉ + j * m := by
  rw [← Int.ceil_add_intCast, ← hm]; congr 1; push_cast; field_simp

structure IsGridDivisor (h : ℝ) (D : ℝ → ℝ) : Prop where
  pos : 0 < h
  nonneg : 0 ≤ D
  hasCompactSupport : HasCompactSupport D
  eq : ∀ u v, ⌈u / h⌉ = ⌈v / h⌉ → D u = D v

namespace IsGridDivisor

theorem isStep (hD : IsGridDivisor h D) : IsStep D := .of_grid hD.pos hD.hasCompactSupport hD.eq

theorem regular (hD : IsGridDivisor h D) : Regular D := hD.isStep.regular

theorem compact (hD : IsGridDivisor h D) : IsCompactDivisor D := .of_isStep hD.isStep hD.nonneg

theorem isDivisor (hD : IsGridDivisor h D) : IsDivisor D := hD.compact.isDivisor

theorem add (hD : IsGridDivisor h D) (hD' : IsGridDivisor h D') : IsGridDivisor h (D + D') :=
  ⟨hD.1, add_nonneg hD.2 hD'.2, hD.3.add hD'.3, fun u v e => by simp [hD.eq u v e, hD'.eq u v e]⟩

theorem of_le (hD : IsGridDivisor h D) (nonneg : 0 ≤ D') (le : D' ≤ D)
    (eq : ∀ u v, ⌈u / h⌉ = ⌈v / h⌉ → D' u = D' v) : IsGridDivisor h D' :=
  ⟨hD.1, nonneg, hD.3.mono fun u ne zero => ne (le_antisymm (zero ▸ le u) (nonneg u)), eq⟩

theorem eq_shift (hD : IsGridDivisor h D) (hm : m * h = log p) (e : ⌈u / h⌉ = ⌈v / h⌉) (j : ℤ) :
    D (u + j * log p) = D (v + j * log p) :=
  hD.eq _ _ (by rw [ceil_add_period hD.pos hm, ceil_add_period hD.pos hm, e])

end IsGridDivisor

def mesh (p n : ℕ) : ℝ := log p / (n + 1)

theorem log_prime_pos (hp : p.Prime) : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)

theorem mesh_pos (hp : p.Prime) (n : ℕ) : 0 < mesh p n := div_pos (log_prime_pos hp) (by positivity)

theorem mul_mesh (p n : ℕ) : ((n + 1 : ℤ) : ℝ) * mesh p n = log p := by rw [mesh]; push_cast; field_simp

theorem tendsto_mesh (p : ℕ) : Tendsto (mesh p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem tendsto_ceil_mesh (hp : p.Prime) (u : ℝ) : Tendsto (fun n => ⌈u / mesh p n⌉ * mesh p n) atTop (𝓝 u) :=
  tendsto_const_nhds.congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => dist_ceil_le (mesh_pos hp n) u) (tendsto_mesh p)

structure GridLimit (p : ℕ) (M : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (D : ℝ → ℝ) : Prop where
  regular : Regular M
  limit : IsDivisor D
  grid : ∀ n, IsGridDivisor (mesh p n) (F n)
  le : ∀ n, F n ≤ M
  ae : ∀ᵐ u, Tendsto (F · u) atTop (𝓝 (D u))

theorem IsDivisor.exists_gridLimit (hD : IsDivisor D) (hp : p.Prime) (hM : Regular M) (le : D ≤ M) :
    ∃ F, GridLimit p M F D := by
  have pos := mesh_pos hp
  have M0 (u : ℝ) : 0 ≤ M u := (hD.1 u).trans (le u)
  let w (n : ℕ) (u : ℝ) : ℝ := ⌈u / mesh p n⌉ * mesh p n
  have mem (n : ℕ) (u : ℝ) : u ∈ closedBall (w n u) (mesh p n) := dist_ceil_le (pos n) u
  let low (n : ℕ) (u : ℝ) := sInf (M '' closedBall (w n u) (mesh p n))
  have low_le (n : ℕ) (u : ℝ) : low n u ≤ M u :=
    csInf_le ⟨0, Set.forall_mem_image.2 fun v _ => M0 v⟩ ⟨u, mem n u, rfl⟩
  have le_low {n u b} (h : ∀ v ∈ closedBall (w n u) (mesh p n), b ≤ M v) : b ≤ low n u :=
    le_csInf ⟨_, u, mem n u, rfl⟩ (Set.forall_mem_image.2 h)
  refine ⟨fun n u => if |w n u| ≤ n then min (⨍ v in closedBall (w n u) (mesh p n), D v) (low n u) else 0,
    hM, hD, fun n => ⟨pos n, fun u => ?_, ?_, fun u v e => by simp only [low, w, e]⟩, fun n u => ?_, ?_⟩
  · exact ite_nonneg (le_min (integral_nonneg hD.1) (le_low fun v _ => M0 v)) le_rfl
  · refine hasCompactSupport_of_eq_zero (R := n + mesh p n) fun u lt => if_neg ?_
    have := mem n u
    rw [mem_closedBall, Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub u (w n u)]
  · dsimp only
    split_ifs
    exacts [min_le_of_right_le (low_le n u), M0 u]
  · filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hD.2.locallyIntegrable 1,
      hM.ae_continuousAt] with u avg cont
    have first := avg (w · u) (mesh p) (tendsto_nhdsWithin_iff.2 ⟨tendsto_mesh p, .of_forall pos⟩)
      (.of_forall fun n => by simpa only [one_mul] using mem n u)
    have second : Tendsto (low · u) atTop (𝓝 (M u)) := by
      refine tendsto_order.2 ⟨fun b lt => ?_, fun b lt => .of_forall fun n => (low_le n u).trans_lt lt⟩
      obtain ⟨b', lt, lt'⟩ := exists_between lt
      obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 (cont.eventually_const_le lt')
      filter_upwards [(tendsto_mesh p).eventually_lt_const (half_pos hr)] with n small
      refine lt.trans_le (le_low fun v hv => near ?_)
      linarith [dist_triangle_right v u (w n u), mem_closedBall.1 hv, mem_closedBall.1 (mem n u)]
    rw [← min_eq_left (le u)]
    refine (first.min second).congr' ?_
    filter_upwards [(tendsto_ceil_mesh hp u).abs.eventually_le_const (lt_add_one _),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (|u| + 1)] with n h₁ h₂
    exact (if_pos (h₁.trans h₂)).symm

def lowered (a δ : ℝ) (r D D' : ℝ → ℝ) (u : ℝ) : ℝ :=
  min (D' u) (max 0 (D (u + a) - δ / min (exp (r u)) (exp (r u + a))))

theorem lowered_nonneg {r : ℝ → ℝ} (h : 0 ≤ D') : 0 ≤ lowered a δ r D D' := fun u => le_min (h u) (le_max_left ..)

theorem lowered_le {r : ℝ → ℝ} : lowered a δ r D D' ≤ D' := fun _ => min_le_left ..

theorem dominates_lowered {r : ℝ → ℝ} (hδ : 0 ≤ δ) (le : ∀ u, r u ≤ u) : Dominates a δ D (lowered a δ r D D') := by
  intro u
  have : δ / min (exp u) (exp (u + a)) ≤ δ / min (exp (r u)) (exp (r u + a)) := by gcongr <;> exact le u
  unfold lowered
  generalize δ / min (exp u) _ = x at *
  generalize δ / min (exp (r u)) _ = y at *
  grind

theorem Dominates.tendsto_lowered {r : ℕ → ℝ → ℝ} (dom : Dominates a δ D D') (hr : Tendsto (r · u) atTop (𝓝 u))
    (hF : Tendsto (F · (u + a)) atTop (𝓝 (D (u + a)))) (hF' : Tendsto (F' · u) atTop (𝓝 (D' u))) :
    Tendsto (fun n => lowered a δ (r n) (F n) (F' n) u) atTop (𝓝 (D' u)) := by
  have := hF'.min <| (tendsto_const_nhds (x := 0)).max <| hF.sub <|
    (tendsto_const_nhds (x := δ)).div (hr.rexp.min (hr.add_const a).rexp) (by positivity)
  rwa [min_eq_left (le_max_iff.2 ((le_or_gt _ _).imp id fun pos => le_sub_iff_add_le.2 (dom u pos)))] at this

theorem Apart.symm (h : Apart p D D') : Apart p D' D := fun u j => by
  simpa using (h (u + j * log p) (-j)).symm

namespace GridLimit

theorem mean (hF : GridLimit p M F D) : MeanLimit F D :=
  .of_ae (fun n => (hF.grid n).isDivisor) hF.limit hF.regular.integrable hF.le hF.ae

theorem ae_add (hF : GridLimit p M F D) (a : ℝ) : ∀ᵐ u, Tendsto (F · (u + a)) atTop (𝓝 (D (u + a))) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hF.ae

theorem exists_dominates (hF : GridLimit p M F D) (hF' : GridLimit p M F' D') (hp : p.Prime) (hδ : 0 ≤ δ)
    (dom : Dominates (j * log p) δ D D') :
    ∃ F'', GridLimit p M F'' D' ∧ ∀ n, Dominates (j * log p) δ (F n) (F'' n) := by
  refine ⟨fun n => lowered (j * log p) δ (fun u => (⌈u / mesh p n⌉ - 1) * mesh p n) (F n) (F' n),
    ⟨hF.regular, hF'.limit, fun n => ?_, fun n => lowered_le.trans (hF'.le n), ?_⟩,
    fun n => dominates_lowered hδ fun u => ((ceil_div_eq_iff (mesh_pos hp n)).1 rfl).1.le⟩
  · refine (hF'.grid n).of_le (lowered_nonneg (hF'.grid n).nonneg) lowered_le fun u v e => ?_
    simp only [lowered, e, (hF'.grid n).eq u v e, (hF.grid n).eq_shift (mul_mesh p n) e]
  · filter_upwards [hF.ae_add (j * log p), hF'.ae] with u h h'
    exact dom.tendsto_lowered (by simpa [sub_mul] using (tendsto_ceil_mesh hp u).sub (tendsto_mesh p)) h h'

theorem sub_fold (hF : GridLimit p M F D) (hF' : GridLimit p M F' D') (hp : p.Prime) (apart : Apart p D D') :
    GridLimit p M (fun n u => max 0 (F n u - fold p (F' n) u)) D := by
  have le (n : ℕ) (u : ℝ) : max 0 (F n u - fold p (F' n) u) ≤ F n u :=
    max_le ((hF.grid n).nonneg u) (sub_le_self _ (fold_nonneg (hF'.grid n).nonneg p u))
  refine ⟨hF.regular, hF.limit, fun n => (hF.grid n).of_le (fun _ => le_max_left ..) (le n) fun u v e => ?_,
    fun n u => (le n u).trans (hF.le n u), ?_⟩
  · simp only [fold, (hF.grid n).eq u v e, (hF'.grid n).eq_shift (mul_mesh p n) e]
  · filter_upwards [hF.ae, ae_all_iff.2 fun j : ℤ => hF'.ae_add (j * log p)] with u h h'
    have lim : Tendsto (fun n => fold p (F' n) u) atTop (𝓝 (fold p D' u)) :=
      tendsto_tsum_of_dominated_convergence (hF.regular.summable_fold hp.two_le u) h' <| .of_forall fun n j =>
        (Real.norm_of_nonneg ((hF'.grid n).isDivisor.apply_nonneg _)).trans_le (hF'.le n _)
    convert (tendsto_const_nhds (x := 0)).max (h.sub lim) using 2
    rcases forall_or_left.1 (apart u) with zero | zero
    · simp [zero, fold_nonneg hF'.limit.1]
    · simp [fold, zero, hF.limit.apply_nonneg]

theorem exists_apart (hF : GridLimit p M F D) (hF' : GridLimit p M F' D') (hp : p.Prime) (apart : Apart p D D') :
    ∃ G G', GridLimit p M G D ∧ GridLimit p M G' D' ∧ ∀ n, Apart p (G n) (G' n) := by
  refine ⟨_, _, hF.sub_fold hF' hp apart, hF'.sub_fold hF hp apart.symm, fun n u j => ?_⟩
  have h := le_fold (hF.grid n).regular (hF.grid n).nonneg hp.two_le u
  have h' := le_fold (hF'.grid n).regular (hF'.grid n).nonneg hp.two_le (u + j * log p)
  simp only [(periodic_fold p _).int_mul j u, max_eq_left_iff, sub_nonpos] at h' ⊢
  exact (le_total _ _).imp h.trans h'.trans

end GridLimit

end FontaineMazurTheory.BaseCurve
