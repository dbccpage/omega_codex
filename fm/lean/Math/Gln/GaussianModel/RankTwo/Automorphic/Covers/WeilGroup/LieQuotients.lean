import Gln.GaussianModel.RankTwo.BaseField.RayClass.FixedPointCount
import Gln.GaussianModel.Foundations.Motives.Conductors.Main
import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

namespace Automorphic.Tower
open GaussianFoundations GaussianFoundations.Cross Crossings Integers Motives.Conductors Motives.GaloisCurveConstruction Filter Topology Set MeasureTheory
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Y Z : Flow}

theorem ae_classes {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c] {p j : ℕ} {v} (l : Z.HasLength (c.stab v) (Real.log p))
    (hp : p.Prime) (pos : 0 < j) : ∀ᵐ z ∂slice c.κTotal p j, z ∈ classes (c.stab v) (j * Real.log p) := by
  obtain ⟨S, s⟩ := Arith.solved (c := c)
  have := l.pos
  have big := (orbits_point (c.place v) l).le_measure s.crosses l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full hp pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (c.isClosed_periods (c.place v)) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_mem m

theorem isClosed_isConj (z : Z) : IsClosed {u | IsConj z u} := by
  convert (Z.isCompact_ker.image (f := fun g => g * z * g⁻¹) (by fun_prop)).isClosed
  refine Set.ext fun u => isConj_iff.trans ⟨fun ⟨g, e⟩ => ⟨g * Z.real (-Z.pos g), by simp, ?_⟩, fun ⟨g, _, e⟩ => ⟨g, e⟩⟩
  beta_reduce; rw [← e, mul_assoc g, Z.real_comm]; group

variable [HasCopies L] {Θ : Integers.Theta L} {K : Cover Θ Y} (R : Realisation K L')

theorem exists_frobenius (π : Y.Hom Z) (lie : Z.Lie) : ∃ Fr : ℕ → Z,
    (∀ᶠ x in likely Θ.primes, ∀ u ∈ K.act.periods x.2, Y.pos u = Real.log x.1 → IsConj (Fr x.1) (π u)) ∧
      ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice R.curve.κTotal p j, IsConj (Fr p ^ j) (π z) := by
  have := Zeros.riemann Main.riemann
  have A := Crossings.arith (arithmetic R)
  obtain ⟨M, mem, act⟩ := K.exists_quotient π
  have r : Maass.Legs.Restricts K M π.1 := ⟨fun _ _ _ m => (mem.1 m).1, π.surjective', π.pos_map, act⟩
  obtain ⟨-, Fr, pos, conj, -⟩ := HasFrobenius.out M lie
  have all : ∀ᶠ x in likely Θ.primes, ∀ u ∈ K.act.periods x.2, Y.pos u = Real.log x.1 → IsConj (Fr x.1) (π u) := by
    filter_upwards [conj, RayClassTheory.period_unique M lie] with x ⟨w, m, c⟩ unique u per p
    rwa [unique (π u) (r.periods per) w m (by simp [RayClassTheory.pos_of_isConj c, pos, p])]
  refine ⟨Fr, all, ?_⟩
  obtain ⟨V, n, small⟩ := lie
  have half := ENNReal.half_pos one_ne_zero
  filter_upwards [eventually_inertia R.curve ((map_continuous π).tendsto' 1 1 (map_one π) n), (likely_iff.1 all).eventually_lt_const half,
    (likely_iff.1 (likely_hasLength R)).eventually_lt_const half] with p ⟨v, l, near⟩ a b
  obtain ⟨θ, t, pos⟩ := l.mem
  have frob j (q : 0 < j) : ∀ᵐ z ∂slice R.curve.κTotal p j, IsConj (π θ ^ j) (π z) := (ae_classes l p.2 q).mono <| by
    rintro _ ⟨g, w, m, e, rfl⟩
    have : π w = π (θ ^ j) := (π : Y →* Z).eq_iff.2 ((Subgroup.map_eq_bot_iff _).1 (small ((R.curve.stab v ⊓ Y.ker).map (π : Y →* Z))
      (image_subset_iff.2 fun z m => near z m.1 m.2)) (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (pow_mem t j)) m, by simp [pos, e]⟩))
    exact isConj_iff.2 ⟨π g, by simp [this]⟩
  suffices IsConj (Fr p) (π θ) from fun j q => (frob j q).mono fun _ => (this.pow j).trans
  have : (ae (slice R.curve.κTotal p 1)).NeBot :=
    ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [slice_univ A.solved.choose_spec.full p.2 one_pos, p.2.log_pos]))
  have c := (measure_periods_le R Θ.primes p ((Y.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).inter_right
    ((isClosed_isConj (π θ)).preimage (map_continuous π)))).trans_lt <| b.trans_le' <| measure_mono fun v => mt fun l => by
      obtain ⟨_, ⟨g, u, m, pos, rfl⟩, e⟩ := ((ae_classes l p.2 one_pos).and (frob 1 one_pos)).exists
      exact ⟨u, ⟨by simpa using pos, (pow_one (π θ) ▸ e).trans (isConj_iff.2 ⟨(π g)⁻¹, by simp [mul_assoc]⟩)⟩, m⟩
  by_contra no
  refine ((measure_union_le _ _).trans_lt (ENNReal.add_lt_add a c)).ne ?_
  rw [ENNReal.add_halves, ← measure_univ (μ := placesOver Θ.primes p)]
  exact congrArg _ (eq_univ_of_forall fun v => not_and_or.1 fun ⟨h, u, ⟨pos, k⟩, m⟩ => no ((h u m pos).trans (IsConj.symm k)))

end Automorphic.Tower
