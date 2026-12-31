import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
section
open NumberField
noncomputable section
namespace WeightedShifting
namespace NormCongruence
variable {F : Type} [Field F] [NumberField F]
theorem norm_cong (p k : ℕ) (d : ℤ) (c : 𝓞 F) :
    ((Algebra.norm ℤ ((d : 𝓞 F) + (p : 𝓞 F) ^ k * c) : ℤ) : ZMod (p ^ k)) =
      (d : ZMod (p ^ k)) ^ Module.finrank ℚ F := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  rw [Algebra.norm_eq_matrix_det b,
    ← eq_intCast (Int.castRingHom (ZMod (p ^ k))) ((Algebra.leftMulMatrix b _).det), RingHom.map_det]
  have h0 : ((p : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (Module.Free.ChooseBasisIndex ℤ (𝓞 F))
      (ZMod (p ^ k))) ^ k) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (Matrix.scalar (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) : ZMod (p ^ k) →+* _),
      ZMod.natCast_self, map_zero]
  have hM : (Int.castRingHom (ZMod (p ^ k))).mapMatrix
      (Algebra.leftMulMatrix b ((d : 𝓞 F) + (p : 𝓞 F) ^ k * c)) =
      ((d : ℤ) : Matrix _ _ (ZMod (p ^ k))) := by
    rw [map_add, map_mul, map_pow, map_intCast, map_natCast, map_add, map_mul, map_pow, map_intCast,
      map_natCast, h0, zero_mul, add_zero]
  rw [hM, ← Matrix.diagonal_intCast', Matrix.det_diagonal]
  simp only [Pi.intCast_apply]
  rw [Finset.prod_const, Finset.card_univ,
    ← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
end NormCongruence
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace SatakeDoubleSumReindex

theorem dblSum (f : ℕ → ℕ → ℂ) (n k : ℕ) (hf : ∀ a b, a + b = k → (n < a ∨ n < b) → f a b = 0) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), (if a + b = k then f a b else 0) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, f x.1 x.2 := by
  have inner : ∀ a, ∑ b ∈ Finset.range (n + 1), (if a + b = k then f a b else 0) =
      if a + (k - a) = k then f a (k - a) else 0 := by
    intro a
    rw [Finset.sum_eq_single (k - a)]
    · intro b _ hb
      rw [if_neg]; omega
    · intro hm
      split_ifs with h
      · exact hf a (k - a) h (Or.inr (by simp at hm; omega))
      · rfl
  simp_rw [inner]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e2 : ∑ a ∈ Finset.range (k + 1), f a (k - a) =
      ∑ a ∈ Finset.range (k + 1), (if a + (k - a) = k then f a (k - a) else 0) :=
    Finset.sum_congr rfl fun a ha => by simp at ha; rw [if_pos (by omega)]
  rw [e2, Finset.sum_subset (Finset.range_subset_range.2 (show n + 1 ≤ n + k + 1 by omega)),
    Finset.sum_subset (Finset.range_subset_range.2 (show k + 1 ≤ n + k + 1 by omega))]
  · intro a _ ha
    simp at ha
    rw [if_neg (by omega)]
  · intro a _ ha
    simp at ha
    split_ifs with h
    · exact hf a (k - a) h (Or.inl (by omega))
    · rfl

theorem keyPow (q : ℂ) (hq : q ≠ 0) (n a b : ℕ) (j : ℤ) (ha : a ≤ n) (hb : b ≤ n) :
    q ^ (a * (n - b)) * (q ^ (j * (a : ℤ)) * (q ^ (((a * (n - a) : ℕ) : ℂ) / 2))) *
      (q ^ (-(j * (b : ℤ))) * (q ^ (((b * (n - b) : ℕ) : ℂ) / 2))) =
    q ^ ((((a + b) * (2 * n - (a + b)) : ℕ) : ℂ) / 2) * (q ^ ((n : ℂ) / 2 + j)) ^ a *
      (q ^ (-((n : ℂ) / 2 + j))) ^ b := by
  simp only [← Complex.cpow_nat_mul]
  simp only [← Complex.cpow_natCast, ← Complex.cpow_intCast]
  simp only [← Complex.cpow_add _ _ hq]
  congr 1
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub (show a + b ≤ 2 * n by omega)]
  ring

end SatakeDoubleSumReindex
end WeightedShifting
end
end
section
open Filter
noncomputable section
namespace WeightedShifting
namespace EigenvalueNormLowerBound

theorem real_key {ℓ a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 1 ≤ R) (h1 : 1 < ℓ * a * b * R)
    (h2 : ℓ < a * b * R) : ℓ * (a * R) ≠ b⁻¹ * R⁻¹ ∧ ℓ * (b⁻¹ * R⁻¹) ≠ a * R := by
  have hR0 : 0 < R := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hR1 : R ≠ 0 := hR0.ne'
  constructor
  · intro h
    have e : ℓ * a * b * R * R = 1 := by
      calc ℓ * a * b * R * R = ℓ * (a * R) * (b * R) := by ring
        _ = b⁻¹ * R⁻¹ * (b * R) := by rw [h]
        _ = 1 := by field_simp
    have : ℓ * a * b * R * 1 ≤ ℓ * a * b * R * R := mul_le_mul_of_nonneg_left hR (by linarith)
    linarith
  · intro h
    have e : ℓ = a * b * R * R := by
      calc ℓ = ℓ * (b⁻¹ * R⁻¹) * (b * R) := by field_simp
        _ = a * R * (b * R) := by rw [h]
        _ = a * b * R * R := by ring
    have hab : 0 < a * b * R := by positivity
    have : a * b * R * 1 ≤ a * b * R * R := mul_le_mul_of_nonneg_left hR hab.le
    linarith

theorem mem_norm {s s' : Multiset ℂ} {a b : ℝ} (hs : ∀ z ∈ s, ‖z‖ = a) (hs' : ∀ z ∈ s', ‖z‖ = b) (c : ℂ) {x : ℂ}
    (hx : x ∈ s.map (· * c) + (s'.map (·⁻¹)).map (· * c⁻¹)) : ‖x‖ = a * ‖c‖ ∨ ‖x‖ = b⁻¹ * ‖c‖⁻¹ := by
  rcases Multiset.mem_add.1 hx with h | h
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
    exact Or.inl (by rw [norm_mul, hs z hz])
  · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hu
    exact Or.inr (by rw [norm_mul, norm_inv, norm_inv, hs' z hz])

theorem sep {s s' : Multiset ℂ} {a b : ℝ} (ℓ : ℕ) (hℓ : 1 < ℓ) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ z ∈ s, ‖z‖ = a) (hs' : ∀ z ∈ s', ‖z‖ = b) (c : ℂ) (hR : 1 ≤ ‖c‖)
    (h1 : 1 < (ℓ : ℝ) * a * b * ‖c‖) (h2 : (ℓ : ℝ) < a * b * ‖c‖) :
    ∀ x ∈ s.map (· * c) + (s'.map (·⁻¹)).map (· * c⁻¹), ∀ y ∈ s.map (· * c) + (s'.map (·⁻¹)).map (· * c⁻¹),
      (ℓ : ℂ) * x ≠ y := by
  intro x hx y hy hxy
  have hn : (ℓ : ℝ) * ‖x‖ = ‖y‖ := by rw [← hxy, norm_mul, Complex.norm_natCast]
  have hℓ' : (1 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hc0 : 0 < ‖c‖ := by linarith
  obtain ⟨k1, k2⟩ := real_key (ℓ := (ℓ : ℝ)) ha hb hR h1 h2
  have pa : 0 < a * ‖c‖ := by positivity
  have pb : 0 < b⁻¹ * ‖c‖⁻¹ := by positivity
  rcases mem_norm hs hs' c hx with ex | ex <;> rcases mem_norm hs hs' c hy with ey | ey <;> rw [ex, ey] at hn
  · nlinarith
  · exact k1 hn
  · exact k2 hn
  · nlinarith

theorem ev_big (q : ℝ) (hq : 1 < q) (n : ℕ) (K : ℝ) : ∀ᶠ j : ℤ in atTop, K < q ^ ((n : ℝ) / 2 + (j : ℝ)) := by
  have hL : 0 < Real.log q := Real.log_pos hq
  refine eventually_atTop.2 ⟨max 0 ⌈K / Real.log q⌉, fun j hj => ?_⟩
  have hj0 : (0 : ℤ) ≤ j := le_trans (le_max_left _ _) hj
  have hj1 : K / Real.log q ≤ (j : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hj)
  have hx : K / Real.log q ≤ (n : ℝ) / 2 + (j : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  have hK : K ≤ Real.log q * ((n : ℝ) / 2 + (j : ℝ)) := by
    rw [div_le_iff₀ hL] at hx; linarith
  rw [Real.rpow_def_of_pos (by linarith)]
  linarith [Real.add_one_le_exp (Real.log q * ((n : ℝ) / 2 + (j : ℝ)))]

theorem norm_c (q : ℝ) (hq : 0 < q) (n : ℕ) (j : ℤ) :
    ‖(q : ℂ) ^ ((n : ℂ) / 2 + (j : ℂ))‖ = q ^ ((n : ℝ) / 2 + (j : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq]
  congr 1
  simp

end EigenvalueNormLowerBound
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IntegralSmallLattice
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
theorem val_coe (w : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) : w.valuation K (r : K) = w.intValuation r :=
  HeightOneSpectrum.valuation_of_algebraMap w r
def Lam (m : HeightOneSpectrum (𝓞 K) → ℕ) : Ideal (𝓞 K) :=
  ⨅ (w : HeightOneSpectrum (𝓞 K)) (_ : (p : 𝓞 K) ∈ w.asIdeal), w.asIdeal ^ m w
theorem mem_lam (m : HeightOneSpectrum (𝓞 K) → ℕ) (r : 𝓞 K) : r ∈ Lam p m ↔
    ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K (r : K) ≤ WithZero.exp (-(m w : ℤ)) := by
  simp only [Lam, Submodule.mem_iInf]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  rw [val_coe,
    HeightOneSpectrum.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
theorem val_int_le (w : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) : w.valuation K (r : K) ≤ 1 := by
  rw [val_coe]
  exact HeightOneSpectrum.intValuation_le_one w r
theorem val_nat_le (w : HeightOneSpectrum (𝓞 K)) (t : ℕ) : w.valuation K (t : K) ≤ 1 := by
  have := val_int_le w (t : 𝓞 K); simpa using this
theorem val_p_eq (w : HeightOneSpectrum (𝓞 K)) (h : (p : 𝓞 K) ∉ w.asIdeal) : w.valuation K (p : K) = 1 := by
  have h1 := val_int_le w (p : 𝓞 K)
  have h2 : ¬ w.valuation K ((p : 𝓞 K) : K) < 1 := by
    rw [val_coe,
      HeightOneSpectrum.intValuation_lt_one_iff_mem]; exact h
  simpa using le_antisymm h1 (not_lt.1 h2)
theorem exp_neg_le_one (n : ℕ) : WithZero.exp (-(n : ℤ)) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
theorem clear_den (m : HeightOneSpectrum (𝓞 K) → ℕ) (x : K)
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ WithZero.exp (-(m w : ℤ))) :
    ∃ t : ℕ, t.Coprime p ∧ ∃ r ∈ Lam p m, (r : K) = t * x := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  obtain ⟨j, t, hpt, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).one_lt.ne'
  have ht : t.Coprime p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpt)
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((t : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul' (val_nat_le w t) ((hx w hw).trans (exp_neg_le_one _))
        _ = 1 := one_mul 1
    · have hp := val_p_eq p w hw
      have e1 : w.valuation K (((p ^ j * t : ℕ) : K) * x) ≤ 1 := by rw [ha]; exact val_int_le w a
      have hp' : w.valuation K (p : K) = 1 := by simpa using hp
      simpa [map_mul, map_pow, hp'] using e1
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hint
  refine ⟨t, ht, r, (mem_lam p m r).2 fun w hw => ?_, hr⟩
  rw [show (r : K) = (t : K) * x from hr, map_mul]
  calc _ ≤ 1 * WithZero.exp (-(m w : ℤ)) := mul_le_mul' (val_nat_le w t) (hx w hw)
    _ = _ := one_mul _
theorem absNorm_span_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp [Int.natAbs_pow]
theorem val_p_ge (w : HeightOneSpectrum (𝓞 K)) :
    WithZero.exp (-(Module.finrank ℚ K : ℤ)) ≤ w.valuation K (p : K) := by
  have hp : p.Prime := Fact.out
  set d := Module.finrank ℚ K
  have hne : w.valuation K (p : K) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact_mod_cast hp.ne_zero
  rw [← WithZero.exp_log hne, WithZero.exp_le_exp]
  by_contra hlt
  have h : w.valuation K ((p : 𝓞 K) : K) ≤ WithZero.exp (-((d + 1 : ℕ) : ℤ)) := by
    have : w.valuation K ((p : 𝓞 K) : K) = w.valuation K (p : K) := by simp
    rw [this, ← WithZero.exp_log hne, WithZero.exp_le_exp]; push_cast; omega
  rw [val_coe, HeightOneSpectrum.intValuation_le_pow_iff_dvd] at h
  have h1 : Ideal.absNorm (w.asIdeal ^ (d + 1)) ∣ p ^ d :=
    absNorm_span_p p (K := K) ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)
  rw [map_pow] at h1
  have h2 : Ideal.absNorm w.asIdeal ∣ p ^ d := (dvd_pow_self _ (Nat.succ_ne_zero d)).trans h1
  obtain ⟨i, -, he⟩ := (Nat.dvd_prime_pow hp).1 h2
  have h3 := NumberField.HeightOneSpectrum.one_lt_absNorm w
  have hi : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [he, h0] at h3; simp at h3
    · exact h0
  rw [he, ← pow_mul] at h1
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
  nlinarith
theorem lam_ne_bot (m : HeightOneSpectrum (𝓞 K) → ℕ) : Lam p m ≠ ⊥ := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hfin := Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simpa using hp0)
  set N := ∑ w ∈ hfin.toFinset, m w
  intro hb
  have hmem : (p : 𝓞 K) ^ N ∈ Lam p m := by
    simp only [Lam, Submodule.mem_iInf]
    intro w hw
    have hle : m w ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 hw))
    exact Ideal.pow_le_pow_right hle (Ideal.pow_mem_pow hw N)
  rw [hb, Ideal.mem_bot] at hmem
  exact pow_ne_zero N hp0 hmem
theorem div_small (k : ℕ) (m : HeightOneSpectrum (𝓞 K) → ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hm : k * Module.finrank ℚ K ≤ m w) (z : K) (hz : w.valuation K z ≤ WithZero.exp (-((2 * m w : ℕ) : ℤ))) :
    w.valuation K (z / (p : K) ^ k) ≤ WithZero.exp (-(m w : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hne : w.valuation K (p : K) ^ k ≠ 0 := by
    apply pow_ne_zero; rw [Valuation.ne_zero_iff]; exact_mod_cast hp.ne_zero
  rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.2 hne)]
  have h1 : WithZero.exp (-(m w : ℤ)) ≤ WithZero.exp (-(Module.finrank ℚ K : ℤ)) ^ k := by
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp]; simp only [smul_neg, nsmul_eq_mul]
    exact_mod_cast (neg_le_neg (α := ℤ) (by exact_mod_cast hm))
  calc w.valuation K z ≤ WithZero.exp (-((2 * m w : ℕ) : ℤ)) := hz
    _ = WithZero.exp (-(m w : ℤ)) * WithZero.exp (-(m w : ℤ)) := by
      rw [← WithZero.exp_add]; congr 1; push_cast; ring
    _ ≤ WithZero.exp (-(m w : ℤ)) * w.valuation K (p : K) ^ k :=
      mul_le_mul' le_rfl (h1.trans (pow_le_pow_left₀ zero_le (val_p_ge p w) k))
end IntegralSmallLattice
end WeightedShifting
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LatticeCoordReductionModPrimePower
variable (p k : ℕ) [Fact p.Prime]
def red (q : ℚ) : ZMod (p ^ k) := (q.num : ZMod (p ^ k)) * ((q.den : ZMod (p ^ k))⁻¹)
def Good (q : ℚ) : Prop := ∃ t : ℕ, t.Coprime p ∧ ∃ z : ℤ, (t : ℚ) * q = z
theorem unit_mul {t : ℕ} (ht : t.Coprime p) : (t : ZMod (p ^ k)) * (t : ZMod (p ^ k))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one t (Nat.Coprime.pow_right k ht)
theorem cancel {t : ℕ} (ht : t.Coprime p) {a b : ZMod (p ^ k)} (h : a * t = b * t) : a = b := by
  have := congrArg (· * (t : ZMod (p ^ k))⁻¹) h
  simpa [mul_assoc, unit_mul p k ht] using this
theorem red_mul {q : ℚ} {t : ℕ} (ht : t.Coprime p) {z : ℤ} (h : (t : ℚ) * q = z) :
    red p k q * t = z := by
  have ht0 : (t : ℚ) ≠ 0 := by
    intro h0
    have h00 : t = 0 := by exact_mod_cast h0
    subst h00; rw [Nat.coprime_zero_left] at ht; exact (Fact.out : p.Prime).ne_one ht
  have hq : q = Rat.divInt z t := by rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff ht0, mul_comm]; exact_mod_cast h
  have hd : (q.den : ℤ) ∣ (t : ℤ) := hq ▸ Rat.den_dvd z t
  have hdc : q.den.Coprime p := Nat.Coprime.coprime_dvd_left (Int.natCast_dvd_natCast.1 hd) ht
  have key : q.num * t = z * q.den := by
    have h1 : (q.num : ℚ) = q * q.den := by rw [Rat.mul_den_eq_num]
    have h2 : ((q.num * t : ℤ) : ℚ) = ((z * q.den : ℤ) : ℚ) := by
      push_cast; rw [h1, ← h]; ring
    exact_mod_cast h2
  have key' : (q.num : ZMod (p ^ k)) * t = z * q.den := by exact_mod_cast congrArg (Int.cast (R := ZMod (p ^ k))) key
  unfold red
  calc (q.num : ZMod (p ^ k)) * (q.den : ZMod (p ^ k))⁻¹ * t
      = ((q.num : ZMod (p ^ k)) * t) * (q.den : ZMod (p ^ k))⁻¹ := by ring
    _ = z * ((q.den : ZMod (p ^ k)) * (q.den : ZMod (p ^ k))⁻¹) := by rw [key']; ring
    _ = z := by rw [unit_mul p k hdc, mul_one]
theorem red_int (z : ℤ) : red p k z = z := by
  have := red_mul p k (Nat.coprime_one_left p) (q := z) (z := z) (by simp)
  simpa using this
theorem red_add {q q' : ℚ} (h : Good p q) (h' : Good p q') : red p k (q + q') = red p k q + red p k q' := by
  obtain ⟨t, ht, z, hz⟩ := h
  obtain ⟨t', ht', z', hz'⟩ := h'
  have htt : (t * t').Coprime p := Nat.Coprime.mul_left ht ht'
  have hs : ((t * t' : ℕ) : ℚ) * (q + q') = ((z * t' + z' * t : ℤ) : ℚ) := by
    push_cast; rw [← hz, ← hz']; ring
  apply cancel p k htt
  rw [red_mul p k htt hs, add_mul]
  have e1 := red_mul p k ht hz
  have e2 := red_mul p k ht' hz'
  push_cast
  calc (z : ZMod (p ^ k)) * t' + z' * t = red p k q * t * t' + red p k q' * t' * t := by rw [e1, e2]
    _ = _ := by ring
theorem red_ppow {q : ℚ} (h : Good p q) : red p k ((p : ℚ) ^ k * q) = 0 := by
  obtain ⟨t, ht, z, hz⟩ := h
  have hs : (t : ℚ) * ((p : ℚ) ^ k * q) = ((p ^ k * z : ℤ) : ℚ) := by push_cast; rw [← hz]; ring
  apply cancel p k ht
  rw [red_mul p k ht hs, zero_mul]
  have h0 : ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢; rw [h0, zero_mul]
theorem good_int (z : ℤ) : Good p z := ⟨1, Nat.coprime_one_left p, z, by simp⟩
theorem good_add {q q' : ℚ} (h : Good p q) (h' : Good p q') : Good p (q + q') := by
  obtain ⟨t, ht, z, hz⟩ := h
  obtain ⟨t', ht', z', hz'⟩ := h'
  exact ⟨t * t', Nat.Coprime.mul_left ht ht', z * t' + z' * t, by push_cast; rw [← hz, ← hz']; ring⟩
end LatticeCoordReductionModPrimePower
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LatticeCoordinateIndex
open IntegralSmallLattice LatticeCoordReductionModPrimePower
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (m : HeightOneSpectrum (𝓞 K) → ℕ)
def LatticeFractionalIdealUnit : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
  Units.mk0 ((Lam p m : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (FractionalIdeal.coeIdeal_ne_zero.2 (lam_ne_bot p m))
theorem card_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥((LatticeFractionalIdealUnit p m : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K)) =
    Module.finrank ℚ K :=
  (Module.finrank_eq_card_basis (basisOfFractionalIdeal K (LatticeFractionalIdealUnit p m))).symm
def bq : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K :=
  (basisOfFractionalIdeal K (LatticeFractionalIdealUnit p m)).reindex (Fintype.equivFinOfCardEq (card_idx p m))
theorem mem_latticeFractionalIdealUnit (x : K) : x ∈ ((LatticeFractionalIdealUnit p m : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) ↔
    ∃ r ∈ Lam p m, (r : K) = x :=
  FractionalIdeal.mem_coeIdeal _
theorem repr_int (r : 𝓞 K) (hr : r ∈ Lam p m) (i : Fin (Module.finrank ℚ K)) :
    ∃ z : ℤ, (bq p m).repr (r : K) i = z := by
  have h1 : (r : K) ∈ Submodule.span ℤ (Set.range (basisOfFractionalIdeal K (LatticeFractionalIdealUnit p m))) :=
    (mem_span_basisOfFractionalIdeal K).2 ((mem_latticeFractionalIdealUnit p m _).2 ⟨r, hr, rfl⟩)
  rw [Module.Basis.mem_span_iff_repr_mem] at h1
  obtain ⟨z, hz⟩ := h1 ((Fintype.equivFinOfCardEq (card_idx p m)).symm i)
  exact ⟨z, by rw [bq, Module.Basis.repr_reindex_apply, ← hz]; rfl⟩
theorem latticeBasis_mem_ideal (i : Fin (Module.finrank ℚ K)) : ∃ r ∈ Lam p m, (r : K) = bq p m i := by
  rw [← mem_latticeFractionalIdealUnit, bq, Module.Basis.reindex_apply, basisOfFractionalIdeal_apply]
  exact (fractionalIdealBasis K _ _).2
def SmallAtPlacesAboveP (x : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ WithZero.exp (-(m w : ℤ))
theorem coord_good (x : K) (hx : SmallAtPlacesAboveP p m x) (i : Fin (Module.finrank ℚ K)) : Good p ((bq p m).repr x i) := by
  obtain ⟨t, ht, r, hr, hrx⟩ := clear_den p m x hx
  obtain ⟨z, hz⟩ := repr_int p m r hr i
  refine ⟨t, ht, z, ?_⟩
  rw [← hz, hrx, show (t : K) * x = (t : ℚ) • x by rw [Rat.smul_def]; simp, map_smul]
  simp
def cs (k : ℕ) (x : K) (i : Fin (Module.finrank ℚ K)) : ZMod (p ^ k) := red p k ((bq p m).repr x i)
theorem cs_add (k : ℕ) (hm : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → k * Module.finrank ℚ K ≤ m w)
    (x x' z : K) (hx : SmallAtPlacesAboveP p m x) (hx' : SmallAtPlacesAboveP p m x')
    (hz : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K z ≤ WithZero.exp (-((2 * m w : ℕ) : ℤ))) :
    cs p m k (x + x' + z) = cs p m k x + cs p m k x' := by
  have hz' : SmallAtPlacesAboveP p m (z / (p : K) ^ k) := fun w hw => div_small p k m w (hm w hw) z (hz w hw)
  have hp : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hze : z = ((p : ℚ) ^ k) • (z / (p : K) ^ k) := by
    rw [Rat.smul_def]; push_cast; field_simp
  funext i
  simp only [cs, Pi.add_apply, map_add, Finsupp.add_apply]
  rw [hze, map_smul, Finsupp.smul_apply, smul_eq_mul,
    red_add p k (good_add p (coord_good p m x hx i) (coord_good p m x' hx' i))
      (by obtain ⟨t, ht, w, hw⟩ := coord_good p m _ hz' i
          exact ⟨t, ht, p ^ k * w, by push_cast; rw [← hw]; ring⟩),
    red_ppow p k (coord_good p m _ hz' i), add_zero,
    red_add p k (coord_good p m x hx i) (coord_good p m x' hx' i)]
theorem cs_lam (k : ℕ) (r : 𝓞 K) (hr : r ∈ Lam p m) (i : Fin (Module.finrank ℚ K)) :
    ∃ z : ℤ, (bq p m).repr (r : K) i = z ∧ cs p m k r i = z := by
  obtain ⟨z, hz⟩ := repr_int p m r hr i
  exact ⟨z, hz, by rw [cs, hz, red_int]⟩
end LatticeCoordinateIndex
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace RationalLatticeCoordinates
open IntegralSmallLattice LatticeCoordReductionModPrimePower LatticeCoordinateIndex
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (m : HeightOneSpectrum (𝓞 K) → ℕ) {a b : ℕ}
def finTripleProdEquiv (a b d : ℕ) : Fin (a * b * d) ≃ (Fin a × Fin b) × Fin d :=
  ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).symm
def matrixRatCoords (X : Matrix (Fin a) (Fin b) K) (u : Fin (a * b * Module.finrank ℚ K)) : ℚ :=
  (bq p m).repr (X (finTripleProdEquiv a b _ u).1.1 (finTripleProdEquiv a b _ u).1.2) (finTripleProdEquiv a b _ u).2
theorem matrixRatCoords_add (X Y : Matrix (Fin a) (Fin b) K) : matrixRatCoords p m (X + Y) = matrixRatCoords p m X + matrixRatCoords p m Y := by
  funext u; simp [matrixRatCoords]
theorem matrixRatCoords_zsmul (z : ℤ) (X : Matrix (Fin a) (Fin b) K) : matrixRatCoords p m (z • X) = z • matrixRatCoords p m X := by
  funext u; simp only [matrixRatCoords, Matrix.smul_apply, Pi.smul_apply]
  rw [show z • X (finTripleProdEquiv a b _ u).1.1 (finTripleProdEquiv a b _ u).1.2 = (z : ℚ) • X (finTripleProdEquiv a b _ u).1.1 (finTripleProdEquiv a b _ u).1.2 by
    rw [Int.cast_smul_eq_zsmul], map_smul]
  simp
theorem eq_of_matrixRatCoords_eq {X Y : Matrix (Fin a) (Fin b) K} (h : matrixRatCoords p m X = matrixRatCoords p m Y) : X = Y := by
  funext i j
  apply (bq p m).repr.injective
  ext l
  have := congrFun h ((finTripleProdEquiv a b _).symm ((i, j), l))
  simpa [matrixRatCoords] using this
def matrixUnitBasisVector (u : Fin (a * b * Module.finrank ℚ K)) : Matrix (Fin a) (Fin b) K :=
  Matrix.single (finTripleProdEquiv a b _ u).1.1 (finTripleProdEquiv a b _ u).1.2 (bq p m (finTripleProdEquiv a b _ u).2)
theorem matrixRatCoords_matrixUnitBasisVector (u : Fin (a * b * Module.finrank ℚ K)) : matrixRatCoords p m (matrixUnitBasisVector p m u) = Pi.single u 1 := by
  funext v
  simp only [matrixRatCoords, matrixUnitBasisVector, Matrix.single_apply]
  by_cases h : v = u
  · subst h; simp
  · have h' : finTripleProdEquiv a b _ v ≠ finTripleProdEquiv a b _ u := fun e => h ((finTripleProdEquiv a b _).injective e)
    rw [Pi.single_eq_of_ne h]
    split_ifs with hij
    · have hl : (finTripleProdEquiv a b _ v).2 ≠ (finTripleProdEquiv a b _ u).2 := by
        intro hl; apply h'; ext <;> simp_all
      rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg (Ne.symm hl)]
    · simp
def IsIntegralSmallAtP (X : Matrix (Fin a) (Fin b) K) : Prop :=
  ∀ i j, (∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (X i j) ≤ 1) ∧ SmallAtPlacesAboveP p m (X i j)
theorem isIntegralSmallAtP_lam {X : Matrix (Fin a) (Fin b) K} (h : IsIntegralSmallAtP p m X) (i : Fin a) (j : Fin b) :
    ∃ r ∈ Lam p m, (r : K) = X i j := by
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ (h i j).1
  refine ⟨r, (mem_lam p m r).2 fun w hw => ?_, hr⟩
  rw [show (r : K) = X i j from hr]; exact (h i j).2 w hw
theorem exists_int_eq_matrixRatCoords {X : Matrix (Fin a) (Fin b) K} (h : IsIntegralSmallAtP p m X) (u : Fin (a * b * Module.finrank ℚ K)) :
    ∃ z : ℤ, matrixRatCoords p m X u = z := by
  obtain ⟨r, hr, hrx⟩ := isIntegralSmallAtP_lam p m h (finTripleProdEquiv a b _ u).1.1 (finTripleProdEquiv a b _ u).1.2
  obtain ⟨z, hz⟩ := repr_int p m r hr (finTripleProdEquiv a b _ u).2
  exact ⟨z, by rw [matrixRatCoords, ← hrx, hz]⟩
theorem isIntegralSmallAtP_matrixUnitBasisVector (u : Fin (a * b * Module.finrank ℚ K)) : IsIntegralSmallAtP p m (matrixUnitBasisVector p m u) := by
  obtain ⟨r, hr, hrx⟩ := latticeBasis_mem_ideal p m (finTripleProdEquiv a b _ u).2
  intro i j
  simp only [matrixUnitBasisVector, Matrix.single_apply]
  split_ifs
  · rw [← hrx]; exact ⟨fun w => val_int_le w r, (mem_lam p m r).1 hr⟩
  · refine ⟨fun w => by simp, fun w _ => by simp⟩
end RationalLatticeCoordinates
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IntegralLatticeRank
open IntegralSmallLattice LatticeCoordReductionModPrimePower LatticeCoordinateIndex RationalLatticeCoordinates
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (m : HeightOneSpectrum (𝓞 K) → ℕ) {a b : ℕ}
  (L : AddSubgroup (Matrix (Fin a) (Fin b) K)) (hL : ∀ X ∈ L, IsIntegralSmallAtP p m X)
theorem num_eq {q : ℚ} (h : ∃ z : ℤ, q = z) : (q.num : ℚ) = q := by
  obtain ⟨z, rfl⟩ := h; simp
def latticeIntCoords : L →+ (Fin (a * b * Module.finrank ℚ K) → ℤ) where
  toFun X u := (matrixRatCoords p m X.1 u).num
  map_zero' := by funext u; simp [matrixRatCoords]
  map_add' X Y := by
    funext u
    apply Int.cast_injective (α := ℚ)
    simp only [Pi.add_apply, Int.cast_add]
    rw [num_eq (exists_int_eq_matrixRatCoords p m (hL _ (X + Y).2) u), num_eq (exists_int_eq_matrixRatCoords p m (hL _ X.2) u),
      num_eq (exists_int_eq_matrixRatCoords p m (hL _ Y.2) u), AddSubgroup.coe_add, matrixRatCoords_add, Pi.add_apply]
theorem cast_latticeIntCoords (X : L) (u : Fin (a * b * Module.finrank ℚ K)) : ((latticeIntCoords p m L hL X u : ℤ) : ℚ) = matrixRatCoords p m X.1 u :=
  num_eq (exists_int_eq_matrixRatCoords p m (hL _ X.2) u)
theorem latticeIntCoords_injective : Function.Injective (latticeIntCoords p m L hL) := by
  intro X Y h
  apply Subtype.ext
  apply eq_of_matrixRatCoords_eq p m
  funext u
  rw [← cast_latticeIntCoords p m L hL X u, ← cast_latticeIntCoords p m L hL Y u, h]
variable (s : ℕ) (hsL : ∀ X, IsIntegralSmallAtP p m X → s • X ∈ L)
def scaledMatrixUnit₂ (u : Fin (a * b * Module.finrank ℚ K)) : L := ⟨s • matrixUnitBasisVector p m u, hsL _ (isIntegralSmallAtP_matrixUnitBasisVector p m u)⟩
theorem latticeIntCoords_scaledMatrixUnit (u : Fin (a * b * Module.finrank ℚ K)) :
    latticeIntCoords p m L hL (scaledMatrixUnit₂ p m L s hsL u) = (s : ℤ) • Pi.single u 1 := by
  funext v
  apply Int.cast_injective (α := ℚ)
  rw [cast_latticeIntCoords]
  change matrixRatCoords p m (s • matrixUnitBasisVector p m u) v = _
  rw [show s • matrixUnitBasisVector p m u = (s : ℤ) • matrixUnitBasisVector p m u from (Nat.cast_smul_eq_nsmul ℤ s _).symm,
    matrixRatCoords_zsmul, matrixRatCoords_matrixUnitBasisVector]
  simp [Pi.single_apply]
def bLz : (r : ℕ) × Module.Basis (Fin r) ℤ L :=
  let bP := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (a * b * Module.finrank ℚ K)))
    (LinearMap.range (latticeIntCoords p m L hL).toIntLinearMap)
  ⟨bP.1, bP.2.map (LinearEquiv.ofInjective _ (latticeIntCoords_injective p m L hL)).symm⟩
theorem latticeIntCoords_linearCombination (v : Fin (a * b * Module.finrank ℚ K) → ℤ) :
    latticeIntCoords p m L hL (Fintype.linearCombination ℤ (scaledMatrixUnit₂ p m L s hsL) v) = (s : ℤ) • v := by
  rw [Fintype.linearCombination_apply, map_sum]
  funext w
  simp [map_zsmul, latticeIntCoords_scaledMatrixUnit, Finset.sum_apply, Pi.single_apply, mul_comm]
include hsL in
theorem rank_eq (hs0 : s ≠ 0) : (bLz p m L hL).1 = a * b * Module.finrank ℚ K := by
  have : Module.Finite ℤ L := Module.Finite.of_basis (bLz p m L hL).2
  have h1 : Module.finrank ℤ L = (bLz p m L hL).1 := by
    rw [Module.finrank_eq_card_basis (bLz p m L hL).2, Fintype.card_fin]
  have hle : Module.finrank ℤ L ≤ a * b * Module.finrank ℚ K := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (latticeIntCoords p m L hL).toIntLinearMap) (latticeIntCoords_injective p m L hL)
    rwa [Module.finrank_fin_fun] at this
  have hge : a * b * Module.finrank ℚ K ≤ Module.finrank ℤ L := by
    have hinj : Function.Injective (Fintype.linearCombination ℤ (scaledMatrixUnit₂ p m L s hsL)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have := latticeIntCoords_linearCombination p m L hL s hsL v
      rw [hv, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast hs0)
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fin_fun] at this
  omega
end IntegralLatticeRank
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MatrixLatticeBasis
open IntegralSmallLattice LatticeCoordReductionModPrimePower LatticeCoordinateIndex RationalLatticeCoordinates IntegralLatticeRank
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (m : HeightOneSpectrum (𝓞 K) → ℕ) {a b : ℕ}
def cM (k : ℕ) (X : Matrix (Fin a) (Fin b) K) (u : Fin (a * b * Module.finrank ℚ K)) : ZMod (p ^ k) :=
  red p k (matrixRatCoords p m X u)
theorem cM_L (k : ℕ) (L : AddSubgroup (Matrix (Fin a) (Fin b) K)) (hL : ∀ X ∈ L, IsIntegralSmallAtP p m X) (X : L) :
    cM p m k X.1 = fun u => ((latticeIntCoords p m L hL X u : ℤ) : ZMod (p ^ k)) := by
  funext u; rw [cM, ← cast_latticeIntCoords p m L hL X u, red_int]
theorem lattice_basis (k : ℕ) (L : AddSubgroup (Matrix (Fin a) (Fin b) K)) (s : ℕ) (hs : s.Coprime p)
    (hL : ∀ X ∈ L, IsIntegralSmallAtP p m X) (hsL : ∀ X, IsIntegralSmallAtP p m X → s • X ∈ L) :
    ∃ (e : (Fin (a * b * Module.finrank ℚ K) → ℤ) ≃+ L)
      (B : Module.Basis (Fin (a * b * Module.finrank ℚ K)) (ZMod (p ^ k)) (Fin (a * b * Module.finrank ℚ K) → ZMod (p ^ k))),
      ∀ i, B i = cM p m k (e (Pi.single i 1)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_left] at hs; exact (Fact.out : p.Prime).ne_one hs
  set n := a * b * Module.finrank ℚ K
  set bL := (bLz p m L hL).2.reindex (finCongr (rank_eq p m L hL s hsL hs0))
  set e : (Fin n → ℤ) ≃+ L := bL.equivFun.symm.toAddEquiv
  have he : ∀ i, e (Pi.single i 1) = bL i := fun i => by
    simp [e, Module.Basis.equivFun_symm_apply, Pi.single_apply]
  set V : Fin n → Fin n → ZMod (p ^ k) := fun i => cM p m k (bL i).1
  set T := (Pi.basisFun (ZMod (p ^ k)) (Fin n)).constr (ZMod (p ^ k)) V
  have hT : ∀ w : Fin n → ℤ, T (fun i => (w i : ZMod (p ^ k))) = cM p m k (e w).1 := by
    intro w
    rw [Module.Basis.constr_apply_fintype, cM_L p m k L hL]
    simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, V, cM_L p m k L hL]
    funext u
    change _ = (((latticeIntCoords p m L hL (bL.equivFun.symm w) u : ℤ)) : ZMod (p ^ k))
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    simp [Finset.sum_apply, map_zsmul]
    rfl
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun (ZMod (p ^ k)) (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨((s : ZMod (p ^ k))⁻¹) • fun i => ((e.symm (scaledMatrixUnit₂ p m L s hsL j) i : ℤ) : ZMod (p ^ k)), ?_⟩
    rw [map_smul, hT, AddEquiv.apply_symm_apply, cM_L p m k L hL, latticeIntCoords_scaledMatrixUnit]
    funext u
    simp only [Pi.smul_apply, Pi.basisFun_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, ← mul_assoc, mul_comm _ (s : ZMod (p ^ k)), unit_mul p k hs, one_mul]
    simp [Pi.single_apply]
  have hinj : Function.Injective T := OrzechProperty.injective_of_surjective_endomorphism T hsurj
  refine ⟨e, (Pi.basisFun (ZMod (p ^ k)) (Fin n)).map (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩), fun i => ?_⟩
  rw [Module.Basis.map_apply]
  change T ((Pi.basisFun (ZMod (p ^ k)) (Fin n)) i) = _
  rw [Module.Basis.constr_basis, he]
end MatrixLatticeBasis
end WeightedShifting
end
end
section
open MvPolynomial
noncomputable section
namespace WeightedShifting
namespace ProductHeckeAlgebra
variable {S 𝒢₁ 𝒢₂ ι₁ ι₂ : Type} [CommRing S] [Group 𝒢₁] [Group 𝒢₂]
abbrev il : MonoidAlgebra S 𝒢₁ →ₐ[S] MonoidAlgebra S (𝒢₁ × 𝒢₂) := MonoidAlgebra.mapDomainAlgHom S S (MonoidHom.inl 𝒢₁ 𝒢₂)
abbrev ir : MonoidAlgebra S 𝒢₂ →ₐ[S] MonoidAlgebra S (𝒢₁ × 𝒢₂) := MonoidAlgebra.mapDomainAlgHom S S (MonoidHom.inr 𝒢₁ 𝒢₂)
theorem monoidAlgebraInl_apply (x : MonoidAlgebra S 𝒢₁) : (il x : MonoidAlgebra S (𝒢₁ × 𝒢₂)) = MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢₁ 𝒢₂) x := rfl
theorem ir_eq_mapDomain_inr (x : MonoidAlgebra S 𝒢₂) : (ir x : MonoidAlgebra S (𝒢₁ × 𝒢₂)) = MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢₁ 𝒢₂) x := rfl
theorem comm (x : MonoidAlgebra S 𝒢₁) (y : MonoidAlgebra S 𝒢₂) : il x * ir y = ir y * (il x : MonoidAlgebra S (𝒢₁ × 𝒢₂)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
    | single h d =>
      rw [monoidAlgebraInl_apply, ir_eq_mapDomain_inr, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_comm c d]
      congr 1; ext <;> simp
theorem monoidAlgebraInl_mul_inr_mul_mul (a a' : MonoidAlgebra S 𝒢₁) (b b' : MonoidAlgebra S 𝒢₂) :
    il a * ir b * (il a' * ir b') = il (a * a') * (ir (b * b') : MonoidAlgebra S (𝒢₁ × 𝒢₂)) := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (ir b) (il a'), ← comm]; simp only [mul_assoc]
variable (K₁ : Subgroup 𝒢₁) (K₂ : Subgroup 𝒢₂)
theorem chi_triv {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (k : (ArithmeticGroupCohomology.Level.triv S K).K) : (ArithmeticGroupCohomology.Level.triv S K).χ k = 1 := rfl
theorem gen_mem {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} {k : 𝒢} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : S) - 1 ∈ (ArithmeticGroupCohomology.Level.triv S K).ideal := by
  refine Ideal.subset_span ⟨⟨k, hk⟩, ?_⟩
  show _ - MonoidAlgebra.single 1 (((ArithmeticGroupCohomology.Level.triv S K).χ ⟨k, hk⟩ : Sˣ) : S) = _
  rw [chi_triv, Units.val_one, MonoidAlgebra.one_def]
theorem il_mem_prod_ideal {x : MonoidAlgebra S 𝒢₁} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv S K₁).ideal) :
    il x ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := gen_mem (S := S) (Subgroup.mem_prod.2 ⟨k.2, K₂.one_mem⟩ : ((k.1, 1) : 𝒢₁ × 𝒢₂) ∈ K₁.prod K₂)
    convert this using 1
    show il (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 (((ArithmeticGroupCohomology.Level.triv S K₁).χ k) : S)) = _
    rw [chi_triv, Units.val_one, map_sub, monoidAlgebraInl_apply, monoidAlgebraInl_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
    simp [MonoidAlgebra.one_def]; rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem ir_mem_prod_ideal {x : MonoidAlgebra S 𝒢₂} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv S K₂).ideal) :
    ir x ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := gen_mem (S := S) (Subgroup.mem_prod.2 ⟨K₁.one_mem, k.2⟩ : ((1, k.1) : 𝒢₁ × 𝒢₂) ∈ K₁.prod K₂)
    convert this using 1
    show ir (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 (((ArithmeticGroupCohomology.Level.triv S K₂).χ k) : S)) = _
    rw [chi_triv, Units.val_one, map_sub, ir_eq_mapDomain_inr, ir_eq_mapDomain_inr, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
    simp [MonoidAlgebra.one_def]; rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
variable {K₁ K₂}
theorem prod_sub_mem {a a' : MonoidAlgebra S 𝒢₁} {b b' : MonoidAlgebra S 𝒢₂}
    (ha : a - a' ∈ (ArithmeticGroupCohomology.Level.triv S K₁).ideal) (hb : b - b' ∈ (ArithmeticGroupCohomology.Level.triv S K₂).ideal) :
    il a * ir b - il a' * ir b' ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  have e : il a * ir b - il a' * ir b' = ir b * il (a - a') + il a' * (ir (b - b') : MonoidAlgebra S (𝒢₁ × 𝒢₂)) := by
    rw [← comm, map_sub, map_sub]; noncomm_ring
  rw [e]
  exact add_mem (Ideal.mul_mem_left _ _ (il_mem_prod_ideal K₁ K₂ ha)) (Ideal.mul_mem_left _ _ (ir_mem_prod_ideal K₁ K₂ hb))
theorem prod_hecke {h₁ : MonoidAlgebra S 𝒢₁} {h₂ : MonoidAlgebra S 𝒢₂}
    (H₁ : h₁ ∈ (ArithmeticGroupCohomology.Level.triv S K₁).hecke) (H₂ : h₂ ∈ (ArithmeticGroupCohomology.Level.triv S K₂).hecke) :
    il h₁ * ir h₂ ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have k1 := (Subgroup.mem_prod.1 k.2).1
    have k2 := (Subgroup.mem_prod.1 k.2).2
    have e : (MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 (((ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).χ k) : S)) *
        (il h₁ * ir h₂) = il (MonoidAlgebra.single k.1.1 1 * h₁) * ir (MonoidAlgebra.single k.1.2 1 * h₂) - il h₁ * ir h₂ := by
      rw [← monoidAlgebraInl_mul_inr_mul_mul]
      simp [ArithmeticGroupCohomology.Level.triv, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, sub_mul]
      erw [MonoidHom.one_apply, Units.val_one, ← MonoidAlgebra.one_def, one_mul]
    rw [e]
    refine prod_sub_mem ?_ ?_
    · rw [← sub_one_mul]; exact H₁ _ (gen_mem k1)
    · rw [← sub_one_mul]; exact H₂ _ (gen_mem k2)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
end ProductHeckeAlgebra
end WeightedShifting
end
end
section
open MvPolynomial WeightedShifting.ProductHeckeAlgebra
noncomputable section
namespace WeightedShifting
namespace ProductHeckeAction
variable {S 𝒢₁ 𝒢₂ ι₁ ι₂ : Type} [CommRing S] [Group 𝒢₁] [Group 𝒢₂] {K₁ : Subgroup 𝒢₁} {K₂ : Subgroup 𝒢₂}
theorem act_smul {𝒢 T : Type} [Group 𝒢] [CommRing T] [Algebra S T] {L : ArithmeticGroupCohomology.Level S 𝒢} (A : L.Act T) (c : S) (t : T) :
    A.op (c • t) - c • A.op t ∈ L.ideal := by
  have h1 := A.mul (algebraMap S T c) t
  have h2 := A.mem t _ (A.alg c)
  rw [Algebra.smul_def, Algebra.smul_def]
  convert add_mem h1 h2 using 1; noncomm_ring
def cl (d : ι₁ ⊕ ι₂ →₀ ℕ) : ι₁ →₀ ℕ := Finsupp.comapDomain Sum.inl d Sum.inl_injective.injOn
def cr (d : ι₁ ⊕ ι₂ →₀ ℕ) : ι₂ →₀ ℕ := Finsupp.comapDomain Sum.inr d Sum.inr_injective.injOn
theorem cl_add (d e : ι₁ ⊕ ι₂ →₀ ℕ) : cl (d + e) = cl d + cl e := by ext; simp [cl]
theorem satakeExponent_add (d e : ι₁ ⊕ ι₂ →₀ ℕ) : cr (d + e) = cr d + cr e := by ext; simp [cr]
theorem cl_zero : cl (0 : ι₁ ⊕ ι₂ →₀ ℕ) = 0 := by ext; simp [cl]
theorem satakeExponent_zero : cr (0 : ι₁ ⊕ ι₂ →₀ ℕ) = 0 := by ext; simp [cr]
theorem cl_inl (d : ι₁ →₀ ℕ) : cl (d.mapDomain Sum.inl : ι₁ ⊕ ι₂ →₀ ℕ) = d := by
  ext x; simp [cl, Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
theorem cr_mapDomain_inl (d : ι₁ →₀ ℕ) : cr (d.mapDomain Sum.inl : ι₁ ⊕ ι₂ →₀ ℕ) = 0 := by
  ext x; simp [cr, Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range]
theorem cl_inr (d : ι₂ →₀ ℕ) : cl (d.mapDomain Sum.inr : ι₁ ⊕ ι₂ →₀ ℕ) = 0 := by
  ext x; simp [cl, Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range]
theorem cr_mapDomain_inr (d : ι₂ →₀ ℕ) : cr (d.mapDomain Sum.inr : ι₁ ⊕ ι₂ →₀ ℕ) = d := by
  ext x; simp [cr, Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
variable (A₁ : (ArithmeticGroupCohomology.Level.triv S K₁).Act (MvPolynomial ι₁ S)) (A₂ : (ArithmeticGroupCohomology.Level.triv S K₂).Act (MvPolynomial ι₂ S))
def ee (d : ι₁ ⊕ ι₂ →₀ ℕ) : MonoidAlgebra S (𝒢₁ × 𝒢₂) := il (A₁.op (monomial (cl d) 1)) * ir (A₂.op (monomial (cr d) 1))
def opL : MvPolynomial (ι₁ ⊕ ι₂) S →ₗ[S] MonoidAlgebra S (𝒢₁ × 𝒢₂) := (basisMonomials (ι₁ ⊕ ι₂) S).constr S (ee A₁ A₂)
theorem productHeckeOperator_monomial (d : ι₁ ⊕ ι₂ →₀ ℕ) (c : S) : opL A₁ A₂ (monomial d c) = c • ee A₁ A₂ d := by
  have e : monomial d c = c • monomial d (1 : S) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]; congr 1
  have := (basisMonomials (ι₁ ⊕ ι₂) S).constr_basis S (ee A₁ A₂) d
  simpa [coe_basisMonomials, opL] using this
theorem ee_mem_hecke_prod (d : ι₁ ⊕ ι₂ →₀ ℕ) : ee A₁ A₂ d ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).hecke :=
  prod_hecke (A₁.mem _) (A₂.mem _)
theorem productHeckeOperator_mem_hecke (t : MvPolynomial (ι₁ ⊕ ι₂) S) : opL A₁ A₂ t ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).hecke := by
  induction t using MvPolynomial.induction_on' with
  | monomial u a => rw [productHeckeOperator_monomial]; exact Subalgebra.smul_mem _ (ee_mem_hecke_prod A₁ A₂ u) a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
theorem monomialOperator_add_sub_mul_mem_ideal (d e : ι₁ ⊕ ι₂ →₀ ℕ) : ee A₁ A₂ (d + e) - ee A₁ A₂ d * ee A₁ A₂ e ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  have e1 : monomial (cl (d + e)) (1 : S) = monomial (cl d) 1 * monomial (cl e) 1 := by rw [monomial_mul, mul_one, cl_add]
  have e2 : monomial (cr (d + e)) (1 : S) = monomial (cr d) 1 * monomial (cr e) 1 := by rw [monomial_mul, mul_one, satakeExponent_add]
  unfold ee
  rw [monoidAlgebraInl_mul_inr_mul_mul, e1, e2]
  exact prod_sub_mem (A₁.mul _ _) (A₂.mul _ _)
theorem smul_ideal {𝒢 : Type} [Group 𝒢] {L : ArithmeticGroupCohomology.Level S 𝒢} (c : S) {x : MonoidAlgebra S 𝒢} (hx : x ∈ L.ideal) : c • x ∈ L.ideal := by
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
theorem productHeckeOperator_mul_sub_mem_ideal (s t : MvPolynomial (ι₁ ⊕ ι₂) S) :
    opL A₁ A₂ (s * t) - opL A₁ A₂ s * opL A₁ A₂ t ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq => convert add_mem hp hq using 1; rw [add_mul, map_add, map_add, add_mul]; abel
  | monomial u a =>
    induction t using MvPolynomial.induction_on' with
    | add p q hp hq => convert add_mem hp hq using 1; rw [mul_add, map_add, map_add, mul_add]; abel
    | monomial v b =>
      rw [monomial_mul, productHeckeOperator_monomial, productHeckeOperator_monomial, productHeckeOperator_monomial, smul_mul_smul_comm, ← smul_sub]
      exact smul_ideal _ (monomialOperator_add_sub_mul_mem_ideal A₁ A₂ u v)
theorem productHeckeOperator_algebraMap_sub_mem_ideal (c : S) : opL A₁ A₂ (algebraMap S _ c) - algebraMap S _ c ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  rw [MvPolynomial.algebraMap_eq, C_apply, productHeckeOperator_monomial, Algebra.algebraMap_eq_smul_one, ← smul_sub]
  refine smul_ideal _ ?_
  have h1 := A₁.alg 1
  have h2 := A₂.alg 1
  rw [map_one, map_one] at h1 h2
  have := prod_sub_mem h1 h2
  rw [map_one, map_one, one_mul] at this
  simpa [ee, cl_zero, satakeExponent_zero] using this
def prodAct : (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).Act (MvPolynomial (ι₁ ⊕ ι₂) S) :=
  ⟨opL A₁ A₂, productHeckeOperator_mem_hecke A₁ A₂, fun s t => by rw [map_add, sub_self]; exact zero_mem _, productHeckeOperator_mul_sub_mem_ideal A₁ A₂, productHeckeOperator_algebraMap_sub_mem_ideal A₁ A₂⟩
theorem prodAct_inl (t : MvPolynomial ι₁ S) :
    (prodAct A₁ A₂).op (rename Sum.inl t) - il (A₁.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  show opL A₁ A₂ _ - _ ∈ _
  induction t using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have h3 := il_mem_prod_ideal K₁ K₂ (A₁.add p q)
    convert sub_mem (add_mem hp hq) h3 using 1
    rw [map_add, map_add, map_sub, map_add]; abel
  | monomial d c =>
    rw [rename_monomial, productHeckeOperator_monomial]
    unfold ee
    rw [cl_inl, cr_mapDomain_inl, ← C_apply, C_1]
    have h1 : c • A₁.op (monomial d 1) - A₁.op (monomial d c) ∈ (ArithmeticGroupCohomology.Level.triv S K₁).ideal := by
      have := act_smul A₁ c (monomial d 1)
      rw [smul_monomial, smul_eq_mul, mul_one] at this
      rw [← neg_sub]; exact neg_mem this
    have h2 := A₂.alg 1
    rw [map_one, map_one] at h2
    have := prod_sub_mem h1 h2
    rw [map_one (ir : MonoidAlgebra S 𝒢₂ →ₐ[S] MonoidAlgebra S (𝒢₁ × 𝒢₂)), mul_one, map_smul, smul_mul_assoc] at this
    exact this
theorem prodAct_inr (t : MvPolynomial ι₂ S) :
    (prodAct A₁ A₂).op (rename Sum.inr t) - ir (A₂.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K₁.prod K₂)).ideal := by
  show opL A₁ A₂ _ - _ ∈ _
  induction t using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have h3 := ir_mem_prod_ideal K₁ K₂ (A₂.add p q)
    convert sub_mem (add_mem hp hq) h3 using 1
    rw [map_add, map_add, map_sub, map_add]; abel
  | monomial d c =>
    rw [rename_monomial, productHeckeOperator_monomial]
    unfold ee
    rw [cl_inr, cr_mapDomain_inr, ← C_apply, C_1]
    have h2 : c • A₂.op (monomial d 1) - A₂.op (monomial d c) ∈ (ArithmeticGroupCohomology.Level.triv S K₂).ideal := by
      have := act_smul A₂ c (monomial d 1)
      rw [smul_monomial, smul_eq_mul, mul_one] at this
      rw [← neg_sub]; exact neg_mem this
    have h1 := A₁.alg 1
    rw [map_one, map_one] at h1
    have := prod_sub_mem h1 h2
    rw [map_one (il : MonoidAlgebra S 𝒢₁ →ₐ[S] MonoidAlgebra S (𝒢₁ × 𝒢₂)), one_mul, map_smul, mul_smul_comm] at this
    exact this
end ProductHeckeAction
end WeightedShifting
end
end
