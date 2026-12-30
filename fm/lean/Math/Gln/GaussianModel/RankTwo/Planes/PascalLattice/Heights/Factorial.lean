import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Defs
import Gln.GaussianModel.RankTwo.Planes.BalancedDenominators
import Gln.GaussianModel.RankTwo.Lattices.Mertens

noncomputable section
namespace RankTwoForms.Planes.Pascal.Reduce
open Finset NumberField Real
open GaussianFoundations.Motives (Qbar)
open scoped Nat

def factIdeal (i : ℕ) : Ideal FldInt := ∏ p ∈ SplitPrime.upTo i, p.ideal.asIdeal ^ (i / p.1)

theorem factIdeal_dvd (i : ℕ) : factIdeal i ∣ .span {(i ! : FldInt)} := by
  refine prod_dvd_of_coprime (fun p _ q _ n => (p.ideal.isCoprime_of_ne q.ideal (SplitPrime.ideal_injective.ne n)).pow) fun p _ => ?_
  have d : p.1 ^ (i / p.1) ∣ i ! := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le i p.1))
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]; omega
  rwa [Ideal.dvd_span_singleton, p.mem_ideal_pow, map_natCast, ZMod.natCast_eq_zero_iff]

theorem le_factIdeal : ∃ C > 0, ∀ i : ℕ, 0 < i → log i ! - C * i ≤ log (factIdeal i).absNorm := by
  obtain ⟨⟨A, a, h⟩, B, b, k⟩ := And.intro SplitPrime.chebyshev SplitPrime.mertens
  refine ⟨A + B, by positivity, fun i z => ?_⟩
  have l : log i ! ≤ i * log i := by rw [← log_pow]; exact log_le_log (by positivity) (mod_cast i.factorial_le_pow)
  have m := mul_le_mul_of_nonneg_left (abs_le.1 (k i (mod_cast z))).1 i.cast_nonneg
  suffices i * ∑ p ∈ SplitPrime.upTo i, log p.1 / p.1 - ∑ p ∈ SplitPrime.upTo i, log p.1 ≤ log (factIdeal i).absNorm by
    linarith [h i i.cast_nonneg]
  simp only [factIdeal, map_prod, map_pow, SplitPrime.absNorm_ideal, Nat.cast_prod, Nat.cast_pow]
  rw [log_prod fun p _ => by have := p.2.pos; positivity, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  have := (Nat.sub_one_lt_floor (i / p.1 : ℝ)).le
  rw [Nat.floor_div_eq_div] at this
  grw [log_pow, ← this]; exact le_of_eq (by ring)

theorem exists_cofactor : ∃ C > 0, ∀ i : ℕ, ∃ a : FldInt, a ≠ 0 ∧ (∀ 𝔭 ∉ Set.range SplitPrime.ideal, ∃ d ∉ 𝔭.asIdeal, (i ! : FldInt) ∣ d * a) ∧
    ∀ v : InfinitePlace Fld, v a ≤ exp (log i ! + (C * i - log i !) / fldDeg) := by
  obtain ⟨⟨A, a, h⟩, B, k⟩ := And.intro le_factIdeal (exists_small_mem Fld)
  refine ⟨A + |B|, by positivity, fun i => ?_⟩
  obtain rfl | z := i.eq_zero_or_pos
  · exact ⟨1, one_ne_zero, fun 𝔭 _ => ⟨1, 𝔭.asIdeal.primeCompl.one_mem, by simp⟩, by simp⟩
  obtain ⟨J, e⟩ := factIdeal_dvd i
  have N : (i ! : ℝ) ^ fldDeg = (factIdeal i).absNorm * J.absNorm := by
    norm_cast; rw [← map_mul, ← e]; exact (intNorm_natCast _).symm
  obtain ⟨u, v⟩ := mul_ne_zero_iff.1 (N.symm.trans_ne (by positivity))
  obtain ⟨x, m, n, l⟩ := k J (fun _ => log i ! + ((A + |B|) * i - log i !) / fldDeg) (fun e => v (by simp [e])) <| by
    have := congrArg log N
    rw [log_pow, log_mul u v] at this
    rw [← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_add, mul_div_cancel₀ _ (mod_cast fldDeg_pos.ne')]
    linarith [h i z, le_abs_self B, le_mul_of_one_le_right (abs_nonneg B) (Nat.one_le_cast.2 z)]
  refine ⟨x, n, fun 𝔭 o => ?_, l⟩
  obtain ⟨d, b, c⟩ := Set.not_subset.1 fun l : factIdeal i ≤ 𝔭.asIdeal => by
    obtain ⟨p, -, l⟩ := 𝔭.isPrime.prod_le.1 l
    exact o ⟨p, IsDedekindDomain.HeightOneSpectrum.ext (p.ideal.isMaximal.eq_of_le 𝔭.isPrime.ne_top (𝔭.isPrime.le_of_pow_le l))⟩
  exact ⟨d, c, Ideal.mem_span_singleton.1 (e.ge (Ideal.mul_mem_mul b m))⟩

def factConst : ℝ := exists_cofactor.choose
theorem factConst_pos : 0 < factConst := exists_cofactor.choose_spec.1

def cofactor (i : ℕ) : FldInt := (exists_cofactor.choose_spec.2 i).choose

theorem dvd_cofactor (i : ℕ) : ∀ 𝔭 ∉ Set.range SplitPrime.ideal, ∃ d ∉ 𝔭.asIdeal, (i ! : FldInt) ∣ d * cofactor i :=
  (exists_cofactor.choose_spec.2 i).choose_spec.2.1

def invFact (i : ℕ) : Qbar := intEmb (cofactor i) / i !

theorem invFact_ne_zero (i : ℕ) : invFact i ≠ 0 := by
  have : cofactor i ≠ 0 := (exists_cofactor.choose_spec.2 i).choose_spec.1
  simpa [invFact, intEmb, Nat.factorial_ne_zero]

theorem norm_invFact_le (σ : Qbar →+* ℂ) {i : ℕ} {S : ℝ} (s : 0 < S) (l : i ≤ S) :
    ‖σ (invFact i)‖ * (fldRoot S ^ 2) ^ i ≤ exp ((factConst + 1) * S) := by
  have h : ‖σ (intEmb (cofactor i))‖ ≤ exp (log i ! + (factConst * i - log i !) / fldDeg) :=
    (exists_cofactor.choose_spec.2 i).choose_spec.2.2 (.mk (σ.comp datum.emb))
  have k := log_le_log (by positivity) (pow_div_factorial_le_exp S s.le i)
  rw [log_exp, log_div (by positivity) (by positivity), log_pow] at k
  rw [exp_add, exp_log (by positivity), ← div_le_iff₀' (by positivity)] at h
  have c := factConst_pos
  grw [invFact, map_div₀, map_natCast, norm_div, Complex.norm_natCast, h, fldRoot, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  calc _ = (factConst * i + (i * log S - log i !)) / fldDeg := by push_cast; ring
    _ ≤ (factConst + 1) * S / fldDeg := by grw [k, l, add_one_mul]
    _ ≤ _ := div_le_self (by positivity) (mod_cast fldDeg_pos)

end RankTwoForms.Planes.Pascal.Reduce
