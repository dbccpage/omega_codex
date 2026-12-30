import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Formula
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.FactorLogarithms
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places

noncomputable section
namespace AutomorphicGLn.Input
open Complex ComplexConjugate NumberField Statement Finset
open GaussianFoundations.Zeros.LFun (loc)
open Weights.Field (resDegree resDegree_pos)

variable {k : Type} [Field k] [NumberField k] {M M' : Power k → ℂ} {p : ℕ} {d : ℝ}

theorem prime_below (v : Place k) : (below v).Prime := Weights.Field.below_prime v

theorem placeNorm_eq_pow (v : Place k) : ResidueFieldSize v = below v ^ resDegree v := Weights.Field.placeNorm_eq_below_pow v

theorem size_eq_iff (hp : p.Prime) {n : Power k} {j : ℕ} : size n = p ^ j ↔ below n.1 = p ∧ resDegree n.1 * n.2 = j := by
  rw [size, placeNorm_eq_pow, ← pow_mul]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain rfl : below n.1 = p := Nat.prime_eq_prime_of_dvd_pow (prime_below _) hp
    (h ▸ dvd_pow_self _ (Nat.mul_pos (resDegree_pos _) n.2.pos).ne')
  exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

variable (k) in
def placesOver (p : ℕ) : Finset (Place k) := (Weights.Field.finite_below k p).toFinset

@[simp] theorem mem_placesOver {v : Place k} : v ∈ placesOver k p ↔ below v = p := Set.Finite.mem_toFinset _

theorem hasSum_induced (hp : p.Prime) (j : ℕ) :
    HasSum (fun n : {n : Power k | size n = p ^ j} => j / (n.1.2 : ℕ) * M n) (induced M p j) ∧ induced M p j =
      ∑ v ∈ placesOver k p, if resDegree v ∣ j ∧ 0 < j then resDegree v * M (v, (j / resDegree v).toPNat') else 0 := by
  classical
  have div (v : Place k) (i : ℕ+) : (resDegree v * i / resDegree v).toPNat' = i := by
    rw [Nat.mul_div_cancel_left _ (resDegree_pos v), PNat.coe_toPNat']
  have ex (v : Place k) : resDegree v ∣ j ∧ 0 < j ↔ ∃ i : ℕ+, resDegree v * i = j :=
    ⟨fun ⟨⟨i, h⟩, hj⟩ => ⟨⟨i, Nat.pos_of_mul_pos_left (h ▸ hj)⟩, h.symm⟩,
      fun ⟨i, h⟩ => h ▸ ⟨dvd_mul_right .., Nat.mul_pos (resDegree_pos v) i.pos⟩⟩
  have e : {n : Power k | size n = p ^ j} = ↑(((placesOver k p).filter fun v => resDegree v ∣ j ∧ 0 < j).image
      fun v => (v, (j / resDegree v).toPNat')) := by
    ext ⟨v, i⟩
    simp only [Set.mem_ofPred_eq, size_eq_iff hp, mem_coe, mem_image, mem_filter, mem_placesOver, ex, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨v, ⟨h, i, rfl⟩, rfl, div v i⟩
    · rintro ⟨v, ⟨h, i, rfl⟩, rfl, rfl⟩; exact ⟨h, by rw [div]⟩
  rw [show induced M p j = ∑ᶠ n ∈ {n : Power k | size n = p ^ j}, j / (n.2 : ℕ) * M n from rfl, e, finsum_mem_coe_finset]
  refine ⟨Finset.hasSum _ fun n : Power k => j / (n.2 : ℕ) * M n, ?_⟩
  rw [sum_image fun _ _ _ _ h => congrArg Prod.fst h, ← sum_filter]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨i, rfl⟩ := (ex v).1 (mem_filter.1 hv).2
  simp only [div]; simp

theorem induced_eq_sum (hp : p.Prime) (j : ℕ) : induced M p j =
    ∑ v ∈ placesOver k p, if resDegree v ∣ j ∧ 0 < j then resDegree v * M (v, (j / resDegree v).toPNat') else 0 :=
  (hasSum_induced hp j).2

theorem induced_congr (hp : p.Prime) (h : ∀ n, below n.1 = p → M n = M' n) (j : ℕ) : induced M p j = induced M' p j :=
  finsum_congr fun n => finsum_congr fun hn => by rw [h n ((size_eq_iff hp).1 hn).1]

theorem induced_baseChange {S : Finset ℕ} {t : ℕ → Multiset ℂ} (hp : p.Prime) (hS : p ∉ S) (j : ℕ) :
    induced (baseChange S t * M) p j = ((t p).map (· ^ j)).sum * induced M p j := by
  simp only [induced, mul_finsum, finsum_eq_if, mul_ite, mul_zero]
  refine finsum_congr fun n => ite_congr rfl (fun hn => ?_) fun _ => rfl
  simp only [Pi.mul_apply, baseChange, ((size_eq_iff hp).1 hn).1, hS, hn, Nat.log_pow hp.one_lt, ↓reduceIte]
  ring

theorem summable_euler (hM : ∀ n, ‖M n‖ ≤ d) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : Power k => M n / ((n.2 : ℕ) * (size n : ℂ) ^ s) := by
  have h2 : Summable fun i : ℕ+ => (1 / 2 : ℝ) ^ i.natPred := summable_geometric_two.comp_injective PNat.natPred_injective
  refine (((Weights.Field.summable_Nm_rpow_neg k hs).mul_of_nonneg h2 (fun _ => by positivity) fun _ => by positivity).mul_left
    d).of_norm_bounded fun ⟨v, i⟩ => ?_
  have two : (2 : ℝ) ≤ ResidueFieldSize v := mod_cast Weights.Field.two_le_norm_place v
  have le : (ResidueFieldSize v : ℝ) ^ (-s.re) ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs.le)).trans (by rw [Real.rpow_neg_one, one_div]; gcongr)
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← cpow_neg]
  refine norm_mul_le_of_le ((norm_mul_le_of_le (hM _) (by simpa using Nat.cast_inv_le_one _)).trans (mul_one d).le) ?_
  rw [norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith), size, Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
  dsimp only
  rw [← i.natPred_add_one, pow_succ', neg_re]
  gcongr

theorem euler_eq (hM : ∀ n, ‖M n‖ ≤ d) {s : ℂ} (hs : 1 < s.re) :
    euler M s = exp (∑' p : Nat.Primes, loc (induced M p) p s) := by
  let g (n : Power k) : Nat.Primes × ℕ+ :=
    (⟨below n.1, prime_below _⟩, ⟨resDegree n.1 * n.2, Nat.mul_pos (resDegree_pos _) n.2.pos⟩)
  have h := (summable_euler hM hs).hasSum.tsum_fiberwise g
  rw [euler, ← h.tsum_eq, h.summable.tsum_prod]
  refine congrArg exp (tsum_congr fun p => tsum_congr fun j => ?_)
  have e : g ⁻¹' {(p, j)} = {n : Power k | size n = (p : ℕ) ^ (j : ℕ)} := Set.ext fun n =>
    (Prod.ext_iff.trans (and_congr Subtype.ext_iff Subtype.ext_iff)).trans (size_eq_iff p.2).symm
  rw [e, ← (hasSum_induced p.2 j).1.tsum_eq, ← tsum_div_const, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [show size n.1 = _ from n.2, neg_mul, cpow_neg, natCast_cpow_natCast_mul, Nat.cast_pow]
  field_simp

theorem liesOver_below (v : Place k) : v.asIdeal.LiesOver (.span {(below v : ℤ)}) :=
  (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.1 (prime_below v))).2
    (by rw [map_natCast]; exact Weights.Field.below_mem v)

theorem resDegree_eq_inertiaDeg (v : Place k) : resDegree v = v.asIdeal.inertiaDeg ℤ :=
  have := liesOver_below v
  Nat.pow_right_injective (prime_below v).two_le ((placeNorm_eq_pow v).symm.trans (Ideal.pow_inertiaDeg _ _).symm)

variable (k) in
theorem sum_placesOver (hp : p.Prime) :
    ∑ v ∈ placesOver k p, v.asIdeal.ramificationIdx ℤ * resDegree v = Module.finrank ℚ k := by
  have := Fact.mk hp
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (.span {(p : ℤ)})]
  refine sum_bij (fun v hv => ⟨v.asIdeal, v.isPrime, mem_placesOver.1 hv ▸ liesOver_below v⟩) (by simp)
    (fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)) (fun ⟨P, hP, h⟩ _ => ?_)
    fun v _ => by rw [resDegree_eq_inertiaDeg]
  have m : (p : 𝓞 k) ∈ P := by simpa using h.1.le (Ideal.mem_span_singleton_self _)
  exact ⟨_, mem_placesOver.2 (Weights.Field.below_placeOf (.id _) P hp m), rfl⟩

section
variable [IsImaginaryQuadratic k]

theorem norm_induced_le (hM : ∀ n, ‖M n‖ ≤ d) (hp : p.Prime) (j : ℕ) : ‖induced M p j‖ ≤ 2 * d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (hM (Classical.arbitrary _))
  have le : ∑ v ∈ placesOver k p, resDegree v ≤ 2 := by
    rw [← IsImaginaryQuadratic.degree (k := k), ← sum_placesOver k hp]
    exact sum_le_sum fun v _ => Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
  rw [induced_eq_sum hp]
  refine (norm_sum_le_of_le _ (n := fun v => resDegree v * d) fun v _ => ?_).trans ?_
  · split_ifs
    exacts [norm_mul_le_of_le (by simp) (hM _), by rw [norm_zero]; positivity]
  · rw [← sum_mul]; gcongr; exact mod_cast le

open Classical in
theorem inert_or_split (v : Place k) (h : ¬below v ∣ (discr k).natAbs) :
    placesOver k (below v) = {v, bar v} ∧ resDegree (bar v) = resDegree v ∧ resDegree v = if bar v = v then 2 else 1 := by
  have hp := prime_below v
  have hv : v ∈ placesOver k (below v) := by simp
  have two : ∑ w ∈ placesOver k (below v), resDegree w = 2 := by
    rw [← IsImaginaryQuadratic.degree (k := k), ← sum_placesOver k hp]
    refine sum_congr rfl fun w hw => ?_
    have := (not_dvd_discr_iff_forall_liesOver k (𝓞 k) (Nat.prime_iff_prime_int.1 hp)).1 (mt Int.natCast_dvd.1 h) _
      w.isMaximal (mem_placesOver.1 hw ▸ liesOver_below w)
    rw [Ideal.ramificationIdx_eq_one, one_mul]
  have mem {w : Place k} (e : ResidueFieldSize w = ResidueFieldSize v) : w ∈ placesOver k (below v) := by simp [below, e]
  have := resDegree_pos v
  by_cases o : ∃ w ∈ placesOver k (below v), w ≠ v
  · obtain ⟨w, hw, ne⟩ := o
    rw [← add_sum_erase _ _ hv, ← add_sum_erase _ _ (mem_erase.2 ⟨ne, hw⟩)] at two
    have := resDegree_pos w
    obtain ⟨a, b, c⟩ : resDegree v = 1 ∧ resDegree w = 1 ∧
      ∑ u ∈ ((placesOver k (below v)).erase v).erase w, resDegree u = 0 := by omega
    have all (u) (hu : u ∈ placesOver k (below v)) (n : u ≠ v) : u = w := by
      by_contra n'
      exact (resDegree_pos u).ne' (sum_eq_zero_iff.1 c u (mem_erase.2 ⟨n', mem_erase.2 ⟨n, hu⟩⟩))
    have ex : ∃ w : Place k, w ≠ v ∧ ResidueFieldSize w = ResidueFieldSize v := ⟨w, ne, by rw [placeNorm_eq_pow, placeNorm_eq_pow, a, b, mem_placesOver.1 hw]⟩
    have e : bar v = w := by simpa only [bar, ex, ↓reduceDIte] using all _ (mem ex.choose_spec.2) ex.choose_spec.1
    refine e ▸ ⟨?_, by omega, by simp [ne, a]⟩
    ext u; have := all u; simp only [mem_insert, mem_singleton]; grind
  · have e : bar v = v := dite_eq_right_iff.2 fun ⟨w, ne, e⟩ => (o ⟨w, mem e, ne⟩).elim
    have s : placesOver k (below v) = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => not_not.1 fun n => o ⟨w, hw, n⟩⟩
    simpa [e, s] using two

theorem induced_below (v : Place k) (h : ¬below v ∣ (discr k).natAbs) (j : ℕ) : induced M (below v) j =
    if resDegree v ∣ j ∧ 0 < j then M (v, (j / resDegree v).toPNat') + M (bar v, (j / resDegree v).toPNat') else 0 := by
  classical
  obtain ⟨a, b, c⟩ := inert_or_split v h
  rw [induced_eq_sum (prime_below v), a]
  split_ifs at c with e
  · simp [e, c, two_mul]
  · rw [sum_pair (Ne.symm e), b]; split_ifs <;> simp [c]

theorem induced_mul_conj (hp : p.Prime) (h : ¬p ∣ (discr k).natAbs) (hM : ∀ v i, M (bar v, i) = conj (M (v, i))) (j : ℕ) :
    induced M p j * conj (induced M p j) = induced (M * star M) p j + induced (M * M) p j := by
  obtain ⟨v, rfl⟩ : ∃ v : Place k, below v = p := Weights.Field.exists_below k hp
  simp only [induced_below v h]
  split_ifs <;> simp [hM]
  ring

end

omit [NumberField k]
variable {α β : Place k → Multiset ℂ}

theorem powerSums_tensor : powerSums (fun v => tensor (α v) (β v)) = powerSums α * powerSums β := by
  ext n
  simp only [powerSums, Pi.mul_apply, tensor]
  induction α n.1 using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih]
    simp [mul_pow, Multiset.sum_map_mul_left, add_mul]

theorem powerSums_conj : powerSums (fun v => (α v).map conj) = star (powerSums α) := by
  ext n; simp [powerSums, map_multiset_sum]

theorem norm_powerSums_le {N : ℕ} (hc : ∀ v, (α v).card = N) (h : ∀ v, ∀ z ∈ α v, ‖z‖ ≤ 1) (n : Power k) :
    ‖powerSums α n‖ ≤ N := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp [hc]))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  exact fun z hz => pow_le_one₀ (norm_nonneg z) (h _ z hz)

end AutomorphicGLn.Input
