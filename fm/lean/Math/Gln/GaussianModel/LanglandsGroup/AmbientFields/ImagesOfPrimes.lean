import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Codes.PrimeCongruences

namespace LanglandsGroupTheory.HostFields
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter MeasureTheory Set SteinbergRankThree.Constants SteinbergRankThree.Constants.Images
open GaussianFoundations.Flow (line)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow}

theorem exists_small {p q : Nat.Primes} (ne : p ≠ q) : ∃ j k : ℤ, |k * Real.log p - j * Real.log q| ≤ 1 ∧ k * Real.log p ≠ j * Real.log q := by
  have P := log_prime_pos p
  have Q := log_prime_pos q
  obtain ⟨j, k, pos, -, l⟩ := Real.exists_int_int_abs_mul_sub_le (Real.log p / Real.log q) (Nat.ceil_pos.2 Q)
  replace l := l.trans (one_div_le_one_div_of_le Q ((Nat.le_ceil _).trans (by simp)))
  rw [← mul_div_assoc, div_sub' Q.ne', abs_div, abs_of_pos Q, div_le_div_iff_of_pos_right Q] at l
  refine ⟨j, k, by simpa [mul_comm] using l, fun e => ne (Subtype.ext ?_)⟩
  have : (0 : ℝ) < j := pos_of_mul_pos_left (e ▸ mul_pos (mod_cast pos) P) Q.le
  lift j to ℕ using mod_cast this.le
  lift k to ℕ using pos.le
  simp only [Int.cast_natCast, ← Real.log_pow] at e
  replace e : p.1 ^ k = q.1 ^ j := mod_cast Real.log_injOn_pos (pow_pos (Nat.cast_pos (α := ℝ).2 p.2.pos) k) (pow_pos (Nat.cast_pos (α := ℝ).2 q.2.pos) j) e
  exact Nat.prime_eq_prime_of_dvd_pow p.2 q.2 (e ▸ dvd_pow_self _ (by omega))

theorem exists_images [Sheaves L] [Places L] [HasCopies L] (N : Cover Θ Z) : ∃ J : Nat.Primes → L.Place → ℝ,
    (Pairwise fun p q => ∀ᵐ v, J p v = 0 ∨ J q v = 0) ∧ ∀ᶠ p in cofinite, IsImage N.field (Θ.primes.div p) (J p) := by
  let A (y : line) := Θ.A (line.pos y)
  obtain ⟨B, low⟩ := Θ.ht_le
  have m y : N.field (A y) := N.le (Θ.mem _)
  have b y : Bdl (A y) := (low _).1
  have c : Continuous A := Θ.uniformContinuous.continuous.comp line.continuous_pos
  have act w : ∃ z, ∀ y, N.act z (A y) = A (y * w) := ⟨Z.real (line.pos w), by simp [A, N.act_theta]⟩
  have inj u (h : A u = A 1) : u = 1 := line.ext (N.injective_theta h)
  let P (p : Nat.Primes) := {v | line.real (Real.log p) ∈ periods A v}
  let T p := P p \ ⋃ q : {q // p ≠ q}, P q
  have s p : MeasurableSet[sets N.field] (T p) := have h := sets_periods m c b; (h _).diff (.iUnion fun _ => h _)
  have divisible p : Divisible N.field (T p) := fun ε e =>
    let ⟨K, a, b, c, d, h⟩ := divisible_periods (C := B) (u := line.real (Real.log p)) m b (fun _ => (low _).2) act
      (fun h => (log_prime_pos p).ne' (congrArg line.pos (inj _ h))) ε e
    ⟨K, a, b, c, d, h.mono fun _ h k => h k.1⟩
  have most : ∀ᶠ x in likely Θ.primes, x.2 ∈ T x.1 := by
    filter_upwards [N.exists_period, likely_discrete m line.lie c inj] with x ⟨u, per, pos⟩ h
    have a : x.2 ∈ P x.1 := fun y => by simpa [A, N.act_theta, pos] using per _ _ (m y)
    refine ⟨a, fun k => ?_⟩
    obtain ⟨q, b⟩ := mem_iUnion.1 k
    obtain ⟨j, k, small, ne⟩ := exists_small q.2
    exact ne (by simpa [sub_eq_zero] using congrArg line.pos (h _ (div_mem (zpow_mem a k) (zpow_mem b j)) (by simpa using small)))
  have half : ∀ᶠ p in cofinite, 1 / 2 ≤ ∫ v in T p, order (Θ.primes.div p) v := by
    filter_upwards [(likely_iff.1 most).eventually_le_const (ENNReal.ofReal_pos.2 one_half_pos)] with p bad
    have e := integral_placesOver Θ.primes p ((T p).indicator 1)
    simp only [← indicator_mul_right, Pi.one_apply, mul_one] at e
    rw [integral_indicator_one (s p).1, integral_indicator (s p).1] at e
    have : (placesOver Θ.primes p).real (T p)ᶜ ≤ 1 / 2 := ENNReal.toReal_le_of_le_ofReal one_half_pos.le bad
    rw [probReal_compl_eq_one_sub (s p).1] at this; linarith
  have zero p : Nonempty {J : L.Place → ℝ // ∀ v ∉ T p, J v = 0} := ⟨0, by simp⟩
  obtain ⟨J, image⟩ := (Filter.skolem (α := fun p => {J : L.Place → ℝ // ∀ v ∉ T p, J v = 0})
    (P := fun p J => IsImage N.field (Θ.primes.div p) J.1)).1 <| half.mono fun p h =>
      let ⟨J, z, i⟩ := (divisible p).exists_image (s p) (Θ.primes.div_nonneg p) h; ⟨⟨J, z⟩, i⟩
  refine ⟨fun p => J p, fun p q ne => .of_forall fun v => ?_, image⟩
  exact (not_and_or.1 fun h : v ∈ T p ∧ v ∈ T q => h.1.2 (mem_iUnion.2 ⟨⟨q, ne⟩, h.2.1⟩)).imp ((J p).2 v) ((J q).2 v)

theorem exists_theta {M : SubField L} {j : PartialFieldEmb M L'} {D : PrimeDivisors L' Nat.Primes} (keeps : KeepsHeights j) (m : ∀ t, M (Θ.A t))
    (h : ∀ᶠ p in cofinite, Carries j (Θ.primes.div p) (D.div p)) : ∃ Θ' : Integers.Theta L', ∀ t, Θ'.A t = j (Θ.A t) := by
  obtain ⟨B, b⟩ := Θ.ht_le
  obtain ⟨C, c⟩ := Θ.congruent
  refine ⟨⟨D, fun t => j (Θ.A t), ?_, ⟨B, fun t => (keeps (m t) (b t).1).imp_right (·.trans_le (b t).2)⟩, ⟨4 * C, fun s pos => ?_⟩, ?_⟩, fun _ => rfl⟩
  · simpa only [Metric.uniformContinuous_iff, j.dist_eq (m _) (m _)] using Θ.uniformContinuous
  · filter_upwards [c (2 * s) (by positivity), h] with p c k t n l
    have := log_prime_pos p
    refine (k.distAt_le (Θ.primes.divisorDegree_div p) (D.divisorDegree_div p) (m _) (m _) (b _).1 (b _).1 (by positivity)).trans ?_
    simp only [← mul_assoc]; linarith [c t n l]
  · simpa only [Ne, j.eq_iff (m _) (m _)] using Θ.exists_ne

end LanglandsGroupTheory.HostFields
