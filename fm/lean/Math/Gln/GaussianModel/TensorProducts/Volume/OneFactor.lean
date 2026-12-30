import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.TensorProducts.FibreProduct.Lift
import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LatticeIntegrals

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Grand.Label Grand.Tube Set Filter Topology
open FormsAsCovers.Tube (points)
open FormsAsCovers.Graph (spanOf)
open Matrix hiding vec

variable {n M : ℕ} [NeZero M] {c : Chain n} {t t' : ℝ} {U : Chart n (.sym M)}

section
variable (s : c.z = 0) (leg : ¬c.leg ∣ M)
include s leg

theorem times_level : t ∈ c.times M ↔ t ∈ c.times 1 := by
  simpa [anomaly_of_sharp s (NeZero.ne M), c.fibreWeight_eq_zero leg] using c.mem_times_mul (t := t) 1 (NeZero.ne M)

theorem mem_points_level {u : Euc (Fin n)} : u ∈ points c t ↔ ∃ a, ((M : ℝ)⁻¹ • u, a) ∈ c.atoms (.sym M) t := by
  have o : (M : ℚ) ≠ 0 := NeZero.ne _
  have key (x) : (M : ℚ)⁻¹ • x ∈ c.group M t ↔ x ∈ c.group 1 t := by
    have div (x) : (M : ℚ) • x ∈ c.group M t ↔ x ∈ c.group M t :=
      ⟨fun m => by simpa [o] using c.inv_smul_mem_group M s leg m, fun m => Nat.cast_smul_eq_nsmul ℚ M x ▸ nsmul_mem m M⟩
    rw [← div, smul_inv_smul₀ o, ← div]
    simpa [anomaly_of_sharp s (NeZero.ne M), c.fibreWeight_eq_zero leg] using c.smul_mem_group_mul (t := t) (x := x) 1 (NeZero.ne M)
  refine Iff.trans ⟨?_, fun ⟨y, a, b⟩ => ?_⟩ (mem_reals_den (N := .sym M) (H := c.group M t) (v := (M : ℝ)⁻¹ • u.ofLp))
  · rintro ⟨x, a, rfl, b⟩
    refine ⟨_, (smul_mem_lattice (inv_ne_zero o)).2 b, ?_⟩
    simpa using (congrArg (· ∈ c.group M t) (smul_vec (M : ℚ)⁻¹ (real x) (finite x))).mp ((key x).2 a)
  · refine ⟨vec u ((M : ℚ) • y), (key _).1 ?_, by simp, (smul_mem_lattice (inv_ne_zero o)).1 (by simpa [o] using a)⟩
    rw [smul_vec _ u]; simpa [o] using b

end

theorem timesAt_chart (s : U.IsSharp c) (leg : ¬c.leg ∣ M) :
    (points c (U.enter c) : Set (Euc (Fin n))) = spanOf (U.g c) ∧ timesAt c (-Real.log |(U.g c).det|) = Ico (U.enter c) (U.leave c) := by
  have o : (M : ℝ) ≠ 0 := NeZero.ne _
  have mem {t u} := mem_points_level (t := t) (u := u) s.z_eq leg
  have first : (points c (U.enter c) : Set (Euc (Fin n))) = spanOf (U.g c) := Set.ext fun u =>
    mem.trans <| (mem_reals_den (v := (M : ℝ)⁻¹ • u.ofLp)).symm.trans <| (mem_reals_enter s).trans <| exists_congr fun v =>
      (smul_right_inj (inv_ne_zero o)).trans (WithLp.toLp_injective 2).eq_iff.symm
  have start := s.mem_Ico_iff.1 (left_mem_Ico.2 s.enter_lt)
  have sub : Ico (U.enter c) (U.leave c) ⊆ timesAt c (-Real.log |(U.g c).det|) := fun t m => have h := s.mem_Ico_iff.1 m
    ⟨s.z_eq, (times_level s.z_eq leg).1 h.1, U.g c, by rw [neg_neg, Real.exp_log (abs_pos.2 s.det_ne_zero)],
      first ▸ Set.ext fun _ => by simp only [SetLike.mem_coe, mem, h.2, start.2]⟩
  have le {t t'} (T : t' ∈ c.times M) (e : points c t = points c t') : c.atoms (.sym M) t' ≤ c.atoms (.sym M) t := by
    obtain l | l := le_total t' t; · exact c.atoms_mono _ l
    intro x m
    obtain ⟨a, k⟩ := (mem (u := (M : ℝ) • x.1)).1 (e.ge <| mem.2 ⟨x.2, by simpa [o]⟩)
    rw [inv_smul_smul₀ o] at k
    obtain ⟨j, e⟩ := c.exists_leg_pow_smul (.sym M) s.z_eq T (sub_mem m (c.atoms_mono _ l k)) (by simp)
    have unit : IsUnit ((c.leg ^ j : ℕ) : ZMod (M ^ 2)) := (ZMod.isUnit_iff_coprime ..).2 (.pow _ _ (c.leg_prime.coprime_iff_not_dvd.2 leg))
    rwa [← show x.2 = a from funext fun i => sub_eq_zero.1 (unit.mul_right_eq_zero.1 ((nsmul_eq_mul ..).symm.trans (congrArg (·.2 i) e)))] at k
  refine ⟨first, sub.antisymm' fun t m => ?_⟩
  have e := FormsAsCovers.Graph.GraphBandOrders.points_eq m (sub (left_mem_Ico.2 s.enter_lt))
  have T := (times_level s.z_eq leg).2 m.2.1
  exact s.mem_Ico_iff.2 ⟨T, start.2 ▸ (le T e.symm).antisymm (le start.1 e)⟩

variable [HasField n] (Q : Type) [Limit.Setting n Q]

theorem exists_single {V} (hV : V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) : ∃ M ≠ 0, ∃ (K : ℝ) (D x y : Q → ℝ), IsDivisor D ∧ IsDivisor x ∧ IsDivisor y ∧ 0 ≤ D ∧
    factorDegree (cl Limit.z * cl D * (cl x * cl y) ^ (frank n - 1)) ≠ 0 ∧ ∀ p, (Limit.chain p).z = 0 → ¬(Limit.chain p).leg ∣ M → D p ≠ 0 → x p < y p ∧ D p ≤ (y p - x p) * K ∧
      ∃ g ∈ V, (points (Limit.chain p) (x p) : Set (Euc (Fin n))) = spanOf g ∧ timesAt (Limit.chain p) (-Real.log |g.det|) = Ico (x p) (y p) := by
  obtain ⟨M, o, d, three⟩ : ∃ M ≠ 0, fieldLevel n ∣ M ∧ 3 ≤ M ^ 2 :=
    ⟨2 * fieldLevel n, by simp [fieldLevel_ne_zero], dvd_mul_left .., by nlinarith [Nat.pos_of_ne_zero (fieldLevel_ne_zero n)]⟩
  have : NeZero M := ⟨o⟩
  obtain ⟨p₀, i, exc, s, pos, shows⟩ := exists_exceptional (P := Q) (M := M) three d (one_mem _)
  generalize Chart.of (N := .sym M) three i = U at s pos shows
  have clean := shows.clean
  obtain ⟨A, unit, eA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℤ, IsUnit A.det ∧ U.g (Limit.chain p₀) * A.map Int.cast = 1 := by
    obtain ⟨δ, l, a, b, -⟩ := shows
    rw [one_mul] at a b
    have int {δ : GL (Fin n) ℚ} {l} (e : finiteGL (ratGL δ) = .map Zhat.subtype l) : ∃ A : Matrix (Fin n) (Fin n) ℤ, A.map Int.cast = (realGL (ratGL δ)).1 := by
      choose A h using fun i => FormsAsCovers.Tube.exists_diag (q := δ.1 i) fun j => by simpa [finiteGL_rationalGL] using show (finiteGL (ratGL δ)).1 i j ∈ Zhat from e ▸ (l.1 i j).2
      exact ⟨of A, Matrix.ext fun i j => congrArg (fun v => (v j).1) (h i)⟩
    obtain ⟨B, eB⟩ := int b
    obtain ⟨A, eA⟩ := @int δ⁻¹ l⁻¹ (by simp only [map_inv, b])
    have : U.g (Limit.chain p₀) * A.map Int.cast = 1 := by rw [eA, ← a, map_inv, map_inv, Units.mul_inv]
    refine ⟨A, .of_mul_eq_one_right B.det (Int.cast_injective (α := ℝ) ?_), this⟩
    simpa [← a, ← eB, Int.cast_det] using congrArg Matrix.det this
  obtain ⟨r, r0, near⟩ := Metric.eventually_nhds_iff.1 (((Coord.continuous_g.matrix_mul (continuous_const (y := A.map Int.cast))).tendsto'
    (U.point (Limit.chain p₀)) 1 (by simpa [Chart.point])).eventually hV)
  let ψ : ContDiffBump (U.point (Limit.chain p₀)) := ⟨r / 2, r, half_pos r0, half_lt_self r0⟩
  have sup := supports_labelled (P := Q) (U := U) ψ.contDiff
  have nonneg (p) : 0 ≤ labelled Q U ψ p := mul_nonneg ψ.nonneg (Chart.time_nonneg ..)
  have ne := exc.degree_ne_zero d clean s pos ψ.eventuallyEq_one (C := 1) sup (by simpa using nonneg) fun p _ (e : ψ _ = 1) => by simp [labelled, e]
  have dx : IsDivisor (first Q U) := let ⟨_, a, _, b⟩ := nefOn_first Q U; (b.isDivisor.sub a.isDivisor).congr (by simp)
  have dy : IsDivisor (last Q U) := (convex_last Q U).isDivisor.neg.congr (by simp)
  have dz := (isConvex_z (P := Q)).isDivisor
  obtain ⟨C, bound⟩ : ∃ C, ∀ (u : Q → ℝ) ε, SizeLE u ε → ‖degree U u‖ ≤ C * ε := by
    have mem {u : Q → ℝ} : IsDivisor u → cls u ∈ Subring.closure (nef Q : Set (Class Q)) := fun ⟨H, d⟩ => by
      simpa [cls_add d.convex.tame d.tame] using sub_mem (Subring.subset_closure d.1.mem_nef) (Subring.subset_closure d.convex.mem_nef)
    have := Subring.mem_closure_iff.1 (mul_mem (mem dz) (pow_mem (mul_mem (mem dx) (mem dy)) (frank n - 1)))
    simp only [degree, mul_comm (cls Limit.z) (cls _), mul_assoc]
    generalize cls (Limit.z (P := Q)) * _ = x at this
    induction this using AddSubgroup.closure_induction with
    | mem x m => exact ⟨‖num (x * cls (majorant (P := Q)))‖, fun u ε l => by
        simpa only [mul_comm, abs_of_nonneg l.nonneg] using (LivesOn.univ x).norm_num_le ((nef Q).toSubmonoid.closure_eq.le m) isConvex_majorant.tame fun p _ => l.abs_le p⟩
    | zero => exact ⟨0, by simp⟩
    | neg x _ h => simpa using h
    | add x y _ _ a b => exact let ⟨C, a⟩ := a; let ⟨D, b⟩ := b; ⟨C + D, fun u ε l => by rw [mul_add, map_add, add_mul]; exact norm_add_le_of_le (a u ε l) (b u ε l)⟩
  obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt (norm_pos_iff.2 ne) (C * 2)
  obtain ⟨v, dv, close⟩ : ∃ v, IsDivisor v ∧ SizeLE (fun p => labelled Q U ψ p - v p) ε := by
    obtain ⟨K, h⟩ := sup.tame .id 1
    obtain ⟨v, ⟨-, H, -, dom⟩, l⟩ := h (max 1 (K / ε)) (le_max_left ..)
    exact ⟨v, ⟨H, dom⟩, l.mono (by rw [pow_one, div_le_comm₀ (by positivity) e0]; exact le_max_right ..)⟩
  have dD : IsDivisor fun p => max (v p - ε * majorant p) 0 := by fun_prop
  have le (p) : max (v p - ε * majorant p) 0 ≤ labelled Q U ψ p := max_le (by linarith [close.neg_le p]) (nonneg p)
  obtain ⟨K, top⟩ := U.box.smooth.continuous.bddAbove_range_of_hasCompactSupport (.intro (isCompact_closedBall U.box.center _) fun _ => not_imp_comm.1 fun h =>
    mem_closedBall_iff_norm.2 (U.box.support h))
  refine ⟨M, o, K, _, _, _, dD, dx, dy, fun _ => le_max_right .., fun zero => small.not_ge ?_, fun p z leg ne => ?_⟩
  · simp only [factorDegree_apply, map_mul, map_pow, toClass_cl dD, toClass_cl dx, toClass_cl dy, toClass_cl dz] at zero
    have := bound (fun p => labelled Q U ψ p - max (v p - ε * majorant p) 0) (2 * ε) fun p => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (le p))]; linarith [close.le p, le_max_left (v p - ε * majorant p) 0]
    rwa [degree, cls_sub sup.tame (tame_of_divisor dD), mul_sub, sub_mul, map_sub, zero, sub_zero, ← mul_assoc] at this
  have ne : labelled Q U ψ p ≠ 0 := (((le_max_right ..).lt_of_ne' ne).trans_le (le p)).ne'
  have s := Chart.isSharp_of_ne sup ne z
  rw [first_eq clean p s, last_eq p s]
  refine ⟨s.enter_lt, (le p).trans ?_, U.g (Limit.chain p) * A.map Int.cast, ?_, ?_⟩
  · exact (mul_le_of_le_one_left (Chart.time_nonneg ..) ψ.le_one).trans (s.time_eq ▸ mul_le_mul_of_nonneg_left (top ⟨_, rfl⟩) (sub_pos.2 s.enter_lt).le)
  · change V _; simpa [Chart.point] using near (ψ.support_eq ▸ left_ne_zero_of_mul ne : U.point (Limit.chain p) ∈ Metric.ball _ ψ.rOut)
  rw [FormsAsCovers.Graph.GraphBandOrders.spanOf_unit unit, det_mul, abs_mul, ← Int.cast_det, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 unit, Int.cast_one, mul_one]
  exact timesAt_chart s leg

end GaussianTensorProducts.Volume
