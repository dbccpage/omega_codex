import Gln.GaussianModel.Foundations.Integers.Periods
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Orbits.Primes
import Gln.GaussianModel.Foundations.Zeros.Defs
import Gln.GaussianModel.Foundations.CodesAndCurves.Points

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Subgroup

class CurveTheory : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) :
    ∃ (_ : MovingDivisors c) (_ : Graphs c) (_ : GraphBoxes c), Fibres c ∧ HasZeros c ∧ RegularDivisors L ∧ PurePlaces c

variable {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {ι : Type} [Finite ι]

section
variable [PrimeNumbers] (φ : Ext L L') {c : Curve L' .line} (e : ∀ t, c.A t = φ (Θ.A (Flow.line.pos t)))
include e

theorem Theta.lipschitz_curve : Orbits.Lipschitz (π := ratPrimes) (φ.weak.primes Θ.primes) c.A := funext e ▸ (Θ.map φ.weak).lipschitz.family

theorem Theta.likely_period [CurveTheory] : ∀ᶠ x in likely (φ.weak.primes Θ.primes), Flow.line.real (Real.log x.1) ∈ c.stab x.2 := by
  obtain ⟨_, -, -, _, -⟩ := CurveTheory.out c
  exact likely_iff.2 (tendsto_nhds_bot_mono' ((Θ.lipschitz_curve φ e).tendsto_periodic Flow.line.lie 0) fun p =>
    measure_mono fun v => mt fun ⟨_, h⟩ => h.2.2)
end

instance [PrimeNumbers] [ThetaIsCurve] [CurveTheory] : ThetaPeriods := by
  have alg {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {φ : Ext L L'} {c : Curve L' .line}
      (e : ∀ t, c.A t = φ (Θ.A (Flow.line.pos t))) (k : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)) :
      Θ.field ≤ .preimage φ.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ :=
    fieldOf_le.2 ⟨fun _ _ _ n => c.alg_of_const (k _ _ n), fun t => by have := c.alg_code (Flow.line.real t); rwa [e] at this⟩
  refine ⟨fun Θ ι _ X Y x y => ?_, fun {L _ _ _ _ Θ Z} N => ?_⟩ <;> obtain ⟨L', _, _, _, φ, c, -, -, e, k⟩ := ThetaIsCurve.out Θ HasCopies.swaps
  · refine (tendsto_ext_iff φ.weak).1 (tendsto_order.2 ⟨fun δ l => likely_iff.2 ?_, fun δ l => .of_forall fun _ => ((val _).dist_le ..).trans_lt (by simpa)⟩)
    simp only [not_lt]
    exact (Θ.lipschitz_curve φ e).tendsto_dist (alg e k x) (alg e k y) (by simpa)
  refine likely_iff.2 (tendsto_nhds_bot_mono' (likely_iff.1 (Θ.likely_period φ e)) fun p => ?_)
  have := (N.act.restrict Θ.constants_le N.le fun _ _ u _ => N.apply_mem u).placesOver_periods_le φ.weak Θ.primes p
    (isCompact_singleton (x := Z.real (Real.log p)))
  simp only [mem_singleton_iff, exists_eq_left] at this
  refine this.trans (measure_mono fun v => mt fun h ι _ B m => .trans (congrArg _ ?_) (h _ (alg e k m)))
  let T (u) : PartialFieldEmb ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ L' := ⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩
  refine fieldOf_ext (φ.toFieldEmbedding.compPartialFieldEmb (N.act _)) ((T _).comp (φ.toFieldEmbedding.toPartialFieldEmb Θ.field) (alg e k)) N.le le_rfl
    (fun n => (congrArg (φ ·) (N.act.const _ n)).trans (c.tr_const (k _ _ n)).symm) (fun t => show _ = c.tr _ (φ _) from ?_) m
  simpa [e, N.act_theta] using (c.tr_code (Flow.line.real (Real.log p)) (Flow.line.real t)).symm

theorem eventually_prime {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ p : ℕ in atTop, ∀ h : p.Prime, Q ⟨p, h⟩ :=
  ((eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_ne_atTop p.1).mono fun _ k _ => by_contra fun n => k _ n rfl

namespace Realisation
variable [HasCopies L] [Theory] {N : Cover Θ Z} (R : Realisation N L')

theorem exists_mem_stab {v : L'.Place} {t : ℝ} (h : Flow.line.real t ∈ R.base.stab v) : ∃ u ∈ R.curve.stab v, Z.pos u = t := by
  let K : SubField L' := ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩
  let T (u : Z) : PartialFieldEmb R.field L' := ⟨R.curve.tr u, fun _ _ _ => R.curve.tr_perm ..⟩
  have le : K ≤ R.field := Constants.algebraic_mono fun _ => R.alg_theta _
  have base {ι : Type} [Finite ι] {X : L'.Sub ι} (u) (m : K X) : R.curve.tr u X = R.base.tr (Flow.line.real (Z.pos u)) X :=
    R.base.alg_ext ((R.curve.tr u).restrict le) _ (fun X n => (R.curve.tr_const n).trans (R.base.tr_const n).symm)
      (fun g z => by rw [R.base.tr_perm, R.base.tr_code]; change R.curve.tr _ _ = _; simp [R.tr_theta]) m
  obtain ⟨H, E, closed, act⟩ := (Theory.out L).compositum (fun _ : Unit => N.galExt) (fun _ => R.ext.toFieldEmbedding.toPartialFieldEmb _) K (fun _ => Integers.rich Θ.constants_le)
    fun _ => (fieldOf_le (F := K.preimage R.ext.toFieldEmbedding)).2 ⟨fun _ _ _ n => R.base.alg_of_const (R.const n), R.base.alg_code⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have same (g : H) : R.field ≤ agree (E g) (T (g.1 ())) := by
    obtain ⟨A, a, e⟩ := R.code
    refine R.curve.alg_le (agree _ _).closed (fun _ _ X n => ?_) fun π z => (agree _ _).perm_mem π ?_
    · obtain ⟨m, e⟩ := E.fixed_iff.1 (R.base.alg_of_const n)
      exact ⟨⟨m, R.curve.alg_of_const n⟩, (e g).trans (R.curve.tr_const n).symm⟩
    · have m := N.act.mem z a
      rw [e]; exact ⟨⟨SubField.sup_right (SubField.mem_iSup () ⟨_, m, rfl⟩), R.alg m⟩, (act g () m).trans (R.tr_ext m _).symm⟩
  have sub : K ⊔ ⨆ _ : Unit, (R.ext.toFieldEmbedding.toPartialFieldEmb N.field).range ≤ R.field := sup_le le (iSup_le fun _ => by rintro _ _ _ ⟨X, m, rfl⟩; exact R.alg m)
  obtain ⟨g, e⟩ := E.conjugate_point ((SitedFieldEmbedding.id L').toPartialFieldEmb _) ((T (Z.real t)).restrict sub) (point v) (point v)
    fun _ _ X m => (congrArg (val v ·) ((base _ m).trans (by rw [Z.pos_real]))).trans (h X m)
  refine ⟨(g.1 ()).1⁻¹ * Z.real t, fun _ _ B m => ?_, by simp [Z.mem_ker.1 (g.1 ()).2]⟩
  obtain ⟨⟨m, -⟩, k⟩ := same g (R.curve.alg_tr (g.1 ()).1⁻¹ m)
  have : val v (R.curve.tr _ _) = val v (R.curve.tr _ _) := (e m).trans (congrArg (val v ·) k)
  rwa [Curve.tr_tr, Curve.tr_tr, inv_mul_cancel, Curve.tr_one] at this

variable [Sheaves L] [Places L] [PrimeNumbers] [ThetaIsCurve] [CurveTheory] (lie : Z.Lie)

theorem tendsto_dist_val {X Y : L.Sub ι} (x : N.field X) (y : N.field Y) :
    Tendsto (fun x : PrimePlace L' => dist (val x.2 (R.ext X)) (val x.2 (R.ext Y))) (likely (R.ext.weak.primes Θ.primes)) (𝓝 (dist X Y)) :=
  (tendsto_ext_iff R.ext.weak).2 (N.unramified x y)

include lie

theorem likely_cyclic : ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), ∃ (v : R.curve.Periodic) (k : ℕ), v.place = x.2 ∧ Real.log x.1 = k * Z.pos v.period := by
  obtain ⟨r, r0, small⟩ := Orbits.exists_small lie
  obtain ⟨A, a, e⟩ := R.code
  have s := (Z.isCompact_setOf_pos_mem_Icc (-(2 * r)) (2 * r)).diff (Metric.isOpen_ball (x := 1) (ε := r))
  obtain ⟨δ, d, far⟩ := s.exists_forall_le' (R.curve.continuous.dist (continuous_const (y := R.curve.A 1))).continuousOn
    fun g m => dist_pos.2 (R.curve.injective.ne fun e => m.2 (by simpa [e]))
  filter_upwards [Θ.likely_period R.ext (c := R.base) fun _ => rfl, eventually_forall_dist s R.curve.continuous (Y := R.curve.A 1)
    (fun u => by simpa only [e, Emb.dist_eq] using R.tendsto_dist_val (N.act.mem u a) (N.act.mem 1 a)) d] with x per h
  obtain ⟨u, m, pos⟩ := R.exists_mem_stab per
  have p := log_prime_pos x.1
  obtain ⟨τ, l, k⟩ := Orbits.exists_period (H := R.curve.stab x.2) (by positivity) (Orbits.no_short small le_rfl fun u m l => by_contra fun n => by
    have := h u ⟨abs_le.1 l, n⟩
    rw [← R.curve.mem_stab.1 m _ (R.curve.alg_code 1)] at this
    exact (far u ⟨abs_le.1 l, n⟩).not_gt (by simpa using this)) fun b => by rw [b, Subgroup.mem_bot] at m; simp [← pos, m] at p
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (k ▸ m)
  rw [Z.pos_zpow] at pos
  have t : 0 < Z.pos τ := by linarith
  lift n to ℕ using (Int.cast_pos.1 (pos_of_mul_pos_left (pos ▸ p) t.le)).le
  exact ⟨⟨x.2, τ, t, k⟩, n, rfl, pos.symm⟩

theorem eventually_hasLength : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (v : L'.Place) (ℓ : ℝ) (k : ℕ), Z.HasLength (R.curve.stab v) ℓ ∧ Real.log p = k * ℓ := by
  refine (eventually_prime (exists_of_likely (R.likely_cyclic lie))).mono fun p h prime => ?_
  obtain ⟨_, v, k, -, e⟩ := h prime
  exact ⟨v.place, _, k, v.stab_eq ▸ Z.hasLength_zpowers v.pos, e⟩

variable [MovingDivisors R.curve] [Graphs R.curve] [GraphBoxes R.curve] (zeros : R.curve.Zeros)
include zeros

theorem likely_periodic : ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), ∃ v : R.curve.Periodic, v.place = x.2 ∧ Z.pos v.period = Real.log x.1 := by
  filter_upwards [R.likely_cyclic lie] with x ⟨v, k, e, l⟩
  obtain ⟨q, prime, h⟩ := zeros.prime (R.curve.place v.place) (show Z.HasLength (R.curve.stab _) _ from v.stab_eq ▸ Z.hasLength_zpowers v.pos)
  have : (x.1.1 : ℝ) = q ^ k := Real.log_injOn_pos (prime_pos x.1) (mem_Ioi.2 (pow_pos (Nat.cast_pos.2 prime.pos) k)) (by rw [l, h, Real.log_pow])
  replace : x.1.1 = q ^ k := mod_cast this
  exact ⟨v, e, by simp [l, (this ▸ x.1.2 : (q ^ k).Prime).eq_one_of_pow]⟩

theorem exists_frobenius : ∃ (p₀ : ℕ) (Fr : ℕ → Z), (∀ p, Z.pos (Fr p) = Real.log p) ∧
    (∀ p : ℕ, p.Prime → p₀ ≤ p → ∃ v : R.curve.Periodic, v.period = Fr p ∧ ∀ v' : R.curve.Periodic, Z.pos v'.period = Real.log p → v' ≈ v) ∧
    (∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) ∧ Zeros.EulerProducts p₀ Fr := by
  obtain ⟨p₀, h⟩ := eventually_atTop.1 (eventually_prime (exists_of_likely (R.likely_periodic lie zeros)))
  have ex (p : ℕ) : ∃ u, Z.pos u = Real.log p ∧ ((∃ v : R.curve.Periodic, Z.pos v.period = Real.log p) → ∃ v : R.curve.Periodic, v.period = u) := by
    by_cases h : ∃ v : R.curve.Periodic, Z.pos v.period = Real.log p
    exacts [h.elim fun v e => ⟨_, e, fun _ => ⟨v, rfl⟩⟩, ⟨_, Z.pos_real _, h.elim⟩]
  choose Fr pos ex using ex
  replace h (p : ℕ) (prime : p.Prime) (l : p₀ ≤ p) := ex p (let ⟨_, v, _, e⟩ := h p l prime; ⟨v, e⟩)
  refine ⟨p₀, Fr, pos, fun p prime l => (h p prime l).imp fun v e => ⟨e, fun v' k => zeros.orbit _ _ (by rw [k, e, pos])⟩, ?_,
    zeros.euler fun p prime l => ⟨pos p, (h p prime l).elim fun v e => ⟨_, e ▸ v.stab_eq⟩⟩⟩
  refine likely_iff.2 (tendsto_nhds_bot_mono' (likely_iff.1 (R.likely_periodic lie zeros)) fun p => ?_)
  refine le_trans (measure_mono fun v => mt fun ⟨u, c, m⟩ => ⟨u, m, isConj_iff.2 (c.elim fun g e => ⟨g, e⟩)⟩) ((N.act.placesOver_periods_le R.ext.weak Θ.primes p
    (isCompact_range (f := fun g : Z.ker => g.1 * Fr p * g.1⁻¹) (by fun_prop))).trans (measure_mono fun _ => mt ?_))
  rintro ⟨v, rfl, e⟩
  obtain ⟨w, k⟩ := ex p ⟨v, e⟩
  obtain ⟨z, s⟩ := zeros.orbit w v (by rw [k, e, pos])
  refine ⟨z⁻¹ * w.period * z, ⟨⟨_, Z.pos_phase z⁻¹⟩, ?_⟩, fun _ _ B m => ?_⟩
  · simp only [Flow.phase_apply, k, mul_assoc]; rw [Z.real_comm]; group
  · rw [Ext.weak_apply, ← R.tr_ext m]
    exact Curve.conj_mem_stab s (w.stab_eq ▸ mem_zpowers _) _ (R.alg m)

end Realisation
end GaussianFoundations.Integers
