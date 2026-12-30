import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.SplitQuadraticFields
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.RankinSelbergPoles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open AutomorphicGLn.Statement AutomorphicGLn.Input Polynomial Filter
open Weights.Field (resDegree)
open scoped Classical

def eulerPoly (t : Multiset ℂ) (x : ℂ) : ℂ := (t.map fun z => 1 - z * x).prod

variable {t u : Multiset ℂ}

theorem eulerPoly_add (x : ℂ) : eulerPoly (t + u) x = eulerPoly t x * eulerPoly u x := by simp [eulerPoly]

theorem eulerPoly_filter (t : Multiset ℂ) : eulerPoly (t.filter (· ≠ 0)) = eulerPoly t := by
  ext x
  induction t using Multiset.induction with
  | empty => rfl
  | cons z t h => by_cases e : z = 0 <;> simp_all [eulerPoly]

theorem eulerPoly_of_powerSum (h : ∀ j : ℕ+, powerSum t j = powerSum u j) : eulerPoly t = eulerPoly u := by
  rw [← eulerPoly_filter t, ← eulerPoly_filter u]
  refine congrArg _ (Multiset.ext' fun z => ?_)
  simp only [Multiset.count_filter]
  refine ite_congr rfl (fun hz => ?_) fun _ => rfl
  have all (P : ℂ[X]) : (t.map fun w => P.eval w * w).sum = (u.map fun w => P.eval w * w).sum := by
    induction P using Polynomial.induction_on' with
    | add P P' a b => simp only [eval_add, add_mul, Multiset.sum_map_add, a, b]
    | monomial j a =>
      simp only [eval_monomial, mul_assoc, ← pow_succ, Multiset.sum_map_mul_left]
      exact congrArg _ (h j.succPNat)
  let P := Lagrange.interpolate (t + u).toFinset id fun w => if w = z then z⁻¹ else 0
  have count (s : Multiset ℂ) (hs : s ≤ t + u) : (s.map fun w => P.eval w * w).sum = s.count z := by
    rw [Multiset.map_congr rfl (g := fun w => if w = z then 1 else 0) fun w hw => ?_,
      Multiset.sum_map_eq_nsmul_single z (by simp +contextual)]
    · simp
    rw [show P.eval w = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (Multiset.mem_toFinset.2 (Multiset.mem_of_le hs hw))]
    split_ifs with e <;> simp [e, hz]
  have := all P
  rwa [count t (Multiset.le_add_right ..), count u (Multiset.le_add_left ..), Nat.cast_inj] at this

theorem filter_of_eulerPoly {p : ℕ} (hp : p.Prime) (h : ∀ s : ℂ, eulerPoly t (p ^ (-s)) = eulerPoly u (p ^ (-s))) :
    t.filter (· ≠ 0) = u.filter (· ≠ 0) := by
  have key : ((Multiset.replicate u.card 0 + t).map (X - C ·)).prod = ((Multiset.replicate t.card 0 + u).map (X - C ·)).prod := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y (hy : y ≠ 0) => ?_)
    have e (t : Multiset ℂ) : (t.map (X - C ·)).prod.eval y = y ^ t.card * eulerPoly t y⁻¹ := by
      induction t using Multiset.induction with
      | empty => simp [eulerPoly]
      | cons z t h => simp [h, eulerPoly]; field_simp; ring
    have ne : Complex.log p ≠ 0 := by
      rw [← Complex.natCast_log]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (mod_cast hp.one_lt)).ne'
    have := h (Complex.log y / Complex.log p)
    rw [Complex.cpow_neg, Complex.cpow_def_of_ne_zero (mod_cast hp.ne_zero), mul_div_cancel₀ _ ne, Complex.exp_log hy] at this
    simp [e, this, mul_left_comm]
  have := congrArg (fun P : ℂ[X] => P.roots.filter (· ≠ 0)) key
  have zero (n : ℕ) : (Multiset.replicate n (0 : ℂ)).filter (· ≠ 0) = 0 := by simp [Multiset.mem_replicate]
  simpa only [roots_multiset_prod_X_sub_C, Multiset.filter_add, zero, zero_add] using this

theorem eventually_not_dvd {n : ℕ} (h : 0 < n) : ∀ᶠ p : ℕ in atTop, ¬p ∣ n :=
  (eventually_gt_atTop n).mono fun _ => Nat.not_dvd_of_pos_of_lt h

theorem eventually_notMem (S : Finset ℕ) : ∀ᶠ p : ℕ in atTop, p ∉ S := Nat.cofinite_eq_atTop ▸ S.eventually_cofinite_notMem

variable {Q : RationalCuspForms} {k : Type} [Field k] [NumberField k] {F : Forms k}

variable (k) in
theorem eventually_unramified : ∀ᶠ p : ℕ in atTop, ¬p ∣ (NumberField.discr k).natAbs :=
  eventually_not_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))

theorem eventually_zero_notMem (H : Q.RationalCuspFormHypotheses) (l : Multiset Q.Form) : ∀ᶠ p : ℕ in atTop, p.Prime → 0 ∉ Q.params l p := by
  filter_upwards [l.finite_toSet.eventually_all.2 fun π _ => eventually_not_dvd (H.cond_pos π)] with p h hp mem
  obtain ⟨π, a, b⟩ := Multiset.mem_bind.1 mem
  exact h π a ((H.ramified π p hp).1 b)

theorem exists_induced (B : Q.BaseChange F) (l : Multiset F.Form) :
    ∃ (Θ : Multiset Q.Form) (S : Finset ℕ), ∀ p : ℕ, p.Prime → quadChar k p = 1 ∨ p ∉ S → ∀ s : ℂ,
      eulerPoly (Q.params Θ p) (p ^ (-s)) = ∏ v ∈ placesOver k p, eulerPoly (l.bind (F.α · v)) (ResidueFieldSize v ^ (-s)) := by
  induction l using Multiset.induction with
  | empty => exact ⟨0, ∅, by simp [eulerPoly]⟩
  | cons σ l h =>
    obtain ⟨Θ, S, h⟩ := h
    obtain ⟨Θ', S', h'⟩ := B.induction σ
    refine ⟨Θ' + Θ, S' ∪ S, fun p hp o s => ?_⟩
    simp only [params_add, Multiset.cons_bind, eulerPoly_add, Finset.prod_mul_distrib, h p hp (by grind)]
    exact congrArg (· * _) ((h' p hp (by grind) s).trans (finprod_cond_eq_prod_of_cond_iff _ fun _ => mem_placesOver.symm))

variable [IsImaginaryQuadratic k]

theorem prod_eulerPoly {p : ℕ} (hp : p.Prime) (h : ¬p ∣ (NumberField.discr k).natAbs) (t : Multiset ℂ) (x : ℂ) :
    ∏ v ∈ placesOver k p, eulerPoly (t.map (· ^ resDegree v)) (x ^ resDegree v) = eulerPoly (t + t.map (quadChar k p * ·)) x := by
  obtain ⟨a, b, c⟩ | ⟨a, b, c⟩ := quadChar_cases hp h
  all_goals rw [Finset.prod_congr rfl fun v hv => by rw [c v hv], Finset.prod_const, a, b, eulerPoly_add]
  · simp only [eulerPoly, pow_one, Multiset.map_map, ← Multiset.prod_map_mul, Function.comp]
    congr 2; ext; ring
  · simp [sq]

variable (Q k) in
structure IsDouble (d : ℕ) (S : Finset ℕ) (t : ℕ → Multiset ℂ) (Θ : Multiset Q.Form) : Prop where
  rank : (Θ.map Q.rank).sum = d + d
  large : ∀ᶠ p : ℕ in atTop, p.Prime → Q.params Θ p = t p + (t p).map (quadChar k p * ·)
  split (p : ℕ) : p.Prime → p ∉ S → ¬p ∣ (NumberField.discr k).natAbs → quadChar k p = 1 → Q.params Θ p = t p + t p

theorem quadChar_mul_self {p : ℕ} (hp : p.Prime) (h : ¬p ∣ (NumberField.discr k).natAbs) : quadChar k p * quadChar k p = 1 := by
  obtain ⟨a, -⟩ | ⟨a, -⟩ := quadChar_cases hp h <;> simp [a]

theorem quadChar_ne_zero {p : ℕ} (hp : p.Prime) (h : ¬p ∣ (NumberField.discr k).natAbs) : quadChar k p ≠ 0 :=
  left_ne_zero_of_mul_eq_one (quadChar_mul_self hp h)

theorem exists_double (H : Q.RationalCuspFormHypotheses) (B : Q.BaseChange F) (T : F.ConverseTheorem) {d : ℕ} {S : Finset ℕ} {t : ℕ → Multiset ℂ}
    (ht : ∀ p : ℕ, p.Prime → p ∉ S → (t p).card = d ∧ ∀ z ∈ t p, ‖z‖ = 1)
    (nice : F.IsNice (baseChange S t) (S ∪ (NumberField.discr k).natAbs.primeFactors)) : ∃ Θ, IsDouble Q k d S t Θ := by
  obtain ⟨l, hl⟩ := T _ _ ⟨d, fun n => by
    unfold baseChange; split_ifs with h
    · simp
    obtain ⟨a, b⟩ := ht _ (prime_below _) h
    exact (norm_powerSum_le (fun z hz => (b z hz).le) _).trans (by simp [a])⟩ nice
  obtain ⟨Θ, S', hΘ⟩ := exists_induced B l
  have key (p : ℕ) (hp : p.Prime) (hS : p ∉ S) (h : ¬p ∣ (NumberField.discr k).natAbs) (o : quadChar k p = 1 ∨ p ∉ S') :
      (Q.params Θ p).filter (· ≠ 0) = t p + (t p).map (quadChar k p * ·) := by
    refine (filter_of_eulerPoly hp fun s => ?_).trans (Multiset.filter_eq_self.2 ?_)
    · rw [hΘ p hp o, ← prod_eulerPoly hp h]
      refine Finset.prod_congr rfl fun v hv => ?_
      obtain rfl := mem_placesOver.1 hv
      refine congr (eulerPoly_of_powerSum fun j => ?_) ?_
      · have := hl (v, j) (by simp [hS, h]) (mt Int.natCast_dvd.1 h)
        rw [baseChange, size, placeNorm_eq_pow, ← pow_mul, Nat.log_pow hp.one_lt] at this
        simpa [hS, powerSum, pow_mul, Multiset.map_bind, Forms.seq, powerSums] using this.symm
      · rw [placeNorm_eq_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    · have : 0 ∉ t p := fun m => by simpa using (ht p hp hS).2 0 m
      rintro z hz rfl
      simp [this, quadChar_ne_zero hp h] at hz
  have large : ∀ᶠ p : ℕ in atTop, p.Prime → Q.params Θ p = t p + (t p).map (quadChar k p * ·) := by
    filter_upwards [eventually_notMem S, eventually_notMem S', eventually_unramified k, eventually_zero_notMem H Θ] with p a b c e hp
    rw [← key p hp a c (.inr b), Multiset.filter_eq_self.2 fun z hz => ne_of_mem_of_not_mem hz (e hp)]
  have rank : (Θ.map Q.rank).sum = d + d := by
    obtain ⟨p, hp, a, b⟩ := ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually (large.and (eventually_notMem S))).exists
    simp [← card_params H Θ hp, a hp, (ht p hp b).1]
  refine ⟨Θ, rank, large, fun p hp a b c => Eq.symm (Multiset.eq_of_le_of_card_le ?_ ?_)⟩
  · simpa [c] using (key p hp a b (.inl c)).ge.trans (Multiset.filter_le ..)
  · simp [card_params H Θ hp, rank, (ht p hp a).1]

end AutomorphicGLn.Converse.Rational
