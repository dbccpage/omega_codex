import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.EulerProducts
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.Periods
import Gln.GaussianModel.MaassForms.Reduction.Primes.PointExtension
import Gln.GaussianModel.Foundations.Motives.Crossings.LocalBounds
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory GaussianFoundations.Crossings
open GaussianFoundations.Cross (classes)
open GaussianFoundations.Motives.Conductors (slice)

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {Z : Flow} {p : ℕ} {z : Z}

section
variable {c : GaussianFoundations.Curve L Z} [Arith c] (x : c.Valued Ω) (hp : p.Prime) (l : Z.HasLength (c.periods x) (Real.log p))
include l

include hp in
theorem ae_classes (j : ℕ) (n : 0 < j) : ∀ᵐ z ∂slice c.κTotal p j, z ∈ classes (c.periods x) (j * Real.log p) := by
  have P := l.pos; have pos : 0 < j * Real.log p := by positivity
  have m := (Cross.isCompact_classes (c.isClosed_periods x) (j * Real.log p)).measurableSet
  have le := (Cross.orbits_point x l).le_measure c.crosses_total P.le pos (fun _ => l.multiple j) (Cross.weight_one (binomial c _ _) pos.le)
  rw [Motives.Conductors.slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => Cross.pos_of_classes)
    ((total_level c ⟨p, hp⟩ n.ne').trans_le (by simpa [Set.iUnion_const] using! le)) m.nullMeasurableSet (c.crosses_total.radon.level pos.ne'))]
  exact ae_restrict_mem m

theorem mem_support_slice (m : z ∈ c.periods x) (e : Z.pos z = Real.log p) : z ∈ (slice c.κTotal p 1).support := by
  have pos : 0 < Z.pos z := e ▸ l.pos
  rw [Motives.Conductors.slice, Nat.cast_one, one_mul, ← e]
  exact mem_support (Cross.orbits_point x l) c.crosses_total m (Cross.weight_one (binomial c _ _) pos.le) l.pos pos.ne'

end

variable [Integers.Large L] {Θ : Integers.Theta L} (N : Cover Θ Z)

theorem exists_crossings : ∃ κ, Setting N κ ∧ ∀ {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω) {p : ℕ} {z}, Z.HasLength x.periods (Real.log p) →
    z ∈ x.periods → Z.pos z = Real.log p → z ∈ (slice κ p 1).support := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := arith (Motives.GaloisCurveConstruction.arithmetic R)
  have same {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω) : R.curve.periods (R.extend x) = x.periods := Subgroup.ext fun _ => R.mem_periods_extend x
  have key {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω) {p : ℕ} {z} (l : Z.HasLength x.periods (Real.log p)) (m : z ∈ x.periods) :=
    mem_support_slice (p := p) (z := z) (R.extend x) (by rwa [same]) (by rwa [same])
  obtain ⟨S, s⟩ := Arith.solved (c := R.curve)
  refine ⟨_, ⟨⟨_, S, s.crosses, s.gives, s.integral⟩, s.full, fun V n => ?_⟩, key⟩
  filter_upwards [eventually_prime (eventually_inertia R.curve n)] with p h hp
  obtain ⟨v, l, small⟩ := h hp
  have fills := ae_classes (R.curve.place v) hp l
  refine ⟨_, ⟨fills, fun w moves z m e => ?_⟩, small⟩
  obtain ⟨t, no⟩ := not_forall.1 moves
  obtain ⟨ℓ, k⟩ := exists_hasLength (CoverPoint.place N w).isClosed_periods m (e ▸ hp.log_pos.ne') fun u m e => no ⟨u, m, e⟩
  obtain ⟨q, hq, rfl⟩ := (Motives.GaloisCurveConstruction.arithmetic R).zeros.prime (R.extend (CoverPoint.place N w)) (ℓ := ℓ) (by rwa [same])
  obtain ⟨n, e'⟩ := k.dvd z m
  obtain rfl : p = q := congrArg Subtype.val (prime_eq (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) (n := n) one_ne_zero (by simpa [e] using e'))
  exact Measure.support_subset_of_isClosed (Cross.isCompact_classes (R.curve.isClosed_periods _) _).isClosed
    (by simpa only [Nat.cast_one, one_mul] using! fills 1 one_pos) (key _ k m e)

theorem exists_setting : ∃ κ, Setting N κ := (exists_crossings N).imp fun _ h => h.1

instance : SplitFrobenius where
  out {_ _ _ _ _ _ _ _ _ _ _ _ N _ _} A x _ two hp := fun ⟨_, _, ne, a, b⟩ l m e =>
    have := Zeros.riemann (Join.weilBound ℚ).zeta
    let ⟨_, s, h⟩ := exists_crossings N
    s.of_support (g := 1) A two hp ne a b (by simpa using h x l m e)

end Maass.Legs.Frobenius
