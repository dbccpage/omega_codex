import Gln.GaussianModel.Foundations.Integers.FaithfulCodes
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.Group

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology Galois Places Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Theta L} {Z Z' : Flow}

theorem Absolute.exists_near_classes {D : PrimeDivisors L Nat.Primes} (θ : Classes D Z) (i : Z' →ₜ* Z) (pos : ∀ u, Z.pos (i u) = Z'.pos u)
    (h : ∀ ε > 0, ∀ᶠ x in most D, ∃ u, dist (i u) (θ.cls x) < ε) :
    ∃ θ' : Classes D Z', θ'.given = θ.given ∧ ∀ ε > 0, ∀ᶠ x in most D, dist (i (θ'.cls x)) (θ.cls x) < ε := by
  classical
  obtain ⟨k, dense⟩ := TopologicalSpace.exists_dense_seq Z'
  let f u (x : PrimePlace L) : Z' := Z'.real (Real.log x.1 - Z'.pos u) * u
  let d n x := dist (i (f (k n) x)) (θ.cls x)
  have ml : Measurable fun x : PrimePlace L => Real.log x.1 := (Measurable.of_discrete (f := fun p : Nat.Primes => Real.log p)).comp measurable_fst
  have mf n : Measurable (f (k n)) := (Z'.continuous_real.measurable.comp (ml.sub_const _)).mul_const _
  have md n : Measurable (d n) := (i.continuous.measurable.comp (mf n)).dist θ.measurable
  have ex x : ∃ n, d n x < (⨅ n, d n x) + (Real.log x.1)⁻¹ := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (inv_pos.2 (log_prime_pos _)))
  refine ⟨⟨θ.given, fun x => f (k (Nat.find (ex x))) x, θ.measurableSet,
    .find mf (fun n => measurableSet_lt (md n) ((Measurable.iInf md).add ml.inv)) ex, by simp [f], θ.length, θ.heavy⟩, rfl, fun ε e => ?_⟩
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, d0, small⟩ := Metric.continuous_iff.1 ((map_continuous i).comp Z'.continuous_real) 0 _ e3
  filter_upwards [h _ (lt_min d0 e3), most_le_likely ((tendsto_log_prime.comp tendsto_fst_likely).inv_tendsto_atTop.eventually_lt_const e3)]
    with x ⟨u, l⟩ (far : (Real.log x.1)⁻¹ < _)
  rw [lt_min_iff] at l
  have s := small (Real.log x.1 - Z'.pos u) (by simpa [pos, θ.pos_cls, abs_sub_comm] using (Z.abs_pos_sub_le ..).trans_lt l.1)
  obtain ⟨n, (m : d n x < _)⟩ := dense.exists_mem_open (s := {u | dist (i (f u x)) (θ.cls x) < ε / 3 + ε / 3}) (isOpen_lt (by fun_prop) continuous_const)
    ⟨u, by simpa [f] using (Z.dist_mul_mul_le ..).trans_lt (add_lt_add s l.2)⟩
  exact (Nat.find_spec (ex x)).trans (by linarith [ciInf_le (f := (d · x)) ⟨0, forall_mem_range.2 fun _ => dist_nonneg⟩ n])

variable [HasCopies L] [Theory] [ThetaPeriods] [HasFrobenius] [PrimeNumbers] [CodeSymmetries] [LowTwists] [Rigidity] [Interpolation] [RationalDivisors]
  [FinitenessCriterion]

theorem Cover.eq_top_of_periods (N : Cover Θ Z) {S : Subgroup Z} (closed : IsClosed (S : Set Z)) (onto : ∀ t, ∃ u ∈ S, Z.pos u = t)
    (h : ∀ ε > 0, HoldsForMostPlaces Θ.primes fun x => ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ ∃ z ∈ S, dist z u ≤ ε) : S = ⊤ := by
  obtain ⟨Z', i, inj, pos, range⟩ := Symmetry.exists_subflow S closed onto
  obtain ⟨A, a, fin, prim⟩ := N.exists_primitive
  obtain ⟨θ, given, code⟩ := N.exists_classes a prim
  have full : θ.Full := most_iff.2 (by simp [given])
  have near ε (e : 0 < ε) : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → dist u (θ.cls x) < ε := by
    filter_upwards [N.asymptotic a prim most_le_likely (θ := θ.cls) (by simpa [a] using (code a fin).tendsto_full full) (Metric.ball_mem_nhds _ e)]
      with x h u per p
    simpa [← dist_mul_left (θ.cls x) _ 1] using h u per (p.trans (θ.pos_cls x).symm)
  obtain ⟨θ', given', moved⟩ := Absolute.exists_near_classes θ i pos fun ε e => by
    filter_upwards [most_iff.1 (h _ (half_pos e)), near _ (half_pos e)] with x ⟨u, per, p, z, m, l⟩ near
    obtain ⟨z, rfl⟩ := range.ge m
    exact ⟨z, by linarith [near u per p, dist_triangle (i z) u (θ.cls x)]⟩
  have cross := N.crosses { θ' with cls x := i (θ'.cls x), measurable := i.continuous.measurable.comp θ'.measurable, pos_cls := by simp [pos, θ'.pos_cls] }
    a fun V n => by
      obtain ⟨ε, e, sub⟩ := Metric.mem_nhds_iff.1 n
      filter_upwards [most_le_likely N.exists_period, near _ (half_pos e), moved _ (half_pos e)] with x ⟨u, per, p⟩ near l
      refine ⟨u, per, p, sub ?_⟩
      rw [Metric.mem_ball, ← dist_mul_left (i (θ'.cls x)), mul_inv_cancel_left, mul_one]
      linarith [near u per p, dist_triangle_right u (i (θ'.cls x)) (θ.cls x)]
  have exp u : Z.exp (i u) = Z'.exp u := congrArg _ (pos u)
  have code : θ'.IsCode fun u => N.act (i u) A := ⟨(N.act.comp i).uniformContinuous a, FiniteHeight.auxCondition_of_finiteHeight (fin.imp fun _ h u => exp u ▸ h (i u)),
    fun ε e => (cross ε e).imp fun _ => .imp_right fun h u => by simpa [exp] using h (i u)⟩
  obtain ⟨_, j, M, -, -, -, e, act, -⟩ := code.exists_cover
    ⟨1, fun n => by simpa using congrArg Z.pos (@prim (Z.real 1) 1 (by simpa [a] using N.act.const (Z.real 1) n))⟩
    (show HoldsForMostPlaces _ (· ∈ θ'.given) from given' ▸ full) fun g _ h => inj (prim (by simpa using h 1))
  have le : M.field ≤ N.field := e.le.trans (fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ a⟩)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨u, m, p⟩ := onto (-Z.pos z)
  obtain ⟨g, k⟩ := M.galExt.conjugate ((N.act 1).restrict le) ((N.act (z * u)).restrict le) fun _ _ _ => N.apply_eq N.toAbove (by simp [p])
  replace k := k (e.ge (fieldOf_self _ 1))
  rw [M.galExt_apply, act] at k
  exact (S.mul_mem_cancel_right m).1 (range.le ⟨j g, prim (by simpa [a] using k.symm)⟩)

end GaussianFoundations.Integers
