import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MonomialCohomologyMap
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IdempotentIteration
variable {K : Type} [Field K] [NumberField K]

def sq3 (e0 : 𝓞 K) : ℕ → 𝓞 K
  | 0 => e0
  | n + 1 => 3 * sq3 e0 n ^ 2 - 2 * sq3 e0 n ^ 3

theorem idempotentIter_succ (e0 : 𝓞 K) (n : ℕ) : sq3 e0 (n + 1) = 3 * sq3 e0 n ^ 2 - 2 * sq3 e0 n ^ 3 := rfl

theorem pow_dvd_idempotentIter_sq_sub {q e0 : 𝓞 K} (h : q ∣ e0 ^ 2 - e0) (n : ℕ) : q ^ (2 ^ n) ∣ sq3 e0 n ^ 2 - sq3 e0 n := by
  induction n with
  | zero => simpa [sq3] using h
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c ^ 2 * (4 * sq3 e0 n ^ 2 - 4 * sq3 e0 n - 3), ?_⟩
    rw [idempotentIter_succ, pow_succ 2 n, pow_mul]
    linear_combination ((4 * sq3 e0 n ^ 2 - 4 * sq3 e0 n - 3) * ((sq3 e0 n ^ 2 - sq3 e0 n) + q ^ 2 ^ n * c)) * hc

theorem pow_dvd_idempotentIter_succ_sub {q e0 : 𝓞 K} (h : q ∣ e0 ^ 2 - e0) (n : ℕ) : q ^ (2 ^ n) ∣ sq3 e0 (n + 1) - sq3 e0 n := by
  obtain ⟨c, hc⟩ := pow_dvd_idempotentIter_sq_sub h n
  refine ⟨c * (1 - 2 * sq3 e0 n), ?_⟩
  rw [idempotentIter_succ]
  linear_combination (1 - 2 * sq3 e0 n) * hc

theorem pow_succ_dvd_idempotentIter_sq_sub {q e0 : 𝓞 K} (h : q ∣ e0 ^ 2 - e0) (n : ℕ) : q ^ (n + 1) ∣ sq3 e0 n ^ 2 - sq3 e0 n :=
  (pow_dvd_pow q (Nat.lt_two_pow_self (n := n))).trans (pow_dvd_idempotentIter_sq_sub h n)

theorem pow_succ_dvd_idempotentIter_sub {q e0 : 𝓞 K} (h : q ∣ e0 ^ 2 - e0) {n m : ℕ} (hnm : n ≤ m) : q ^ (n + 1) ∣ sq3 e0 m - sq3 e0 n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : q ^ (n + 1) ∣ sq3 e0 (m + 1) - sq3 e0 m :=
      (pow_dvd_pow q ((Nat.succ_le_succ hm).trans (Nat.lt_two_pow_self (n := m)))).trans (pow_dvd_idempotentIter_succ_sub h m)
    have : sq3 e0 (m + 1) - sq3 e0 n = (sq3 e0 (m + 1) - sq3 e0 m) + (sq3 e0 m - sq3 e0 n) := by ring
    rw [this]; exact dvd_add h1 ih

theorem dvd_idempotentIter_sub_initial {q e0 : 𝓞 K} (h : q ∣ e0 ^ 2 - e0) (n : ℕ) : q ∣ sq3 e0 n - e0 := by
  simpa [sq3] using pow_succ_dvd_idempotentIter_sub h (Nat.zero_le n)

variable (w : HeightOneSpectrum (𝓞 K))

theorem val_le_of_dvd {x y : 𝓞 K} (h : y ∣ x) : w.valuation K (x : K) ≤ w.valuation K (y : K) := by
  obtain ⟨c, rfl⟩ := h
  rw [show ((y * c : 𝓞 K) : K) = (y : K) * (c : K) from rfl, map_mul]
  exact mul_le_of_le_one_right' (WeightedShifting.IntegralSmallLattice.val_int_le w c)

theorem val_eq_one {x : 𝓞 K} (h : x ∉ w.asIdeal) : w.valuation K (x : K) = 1 := by
  refine le_antisymm (WeightedShifting.IntegralSmallLattice.val_int_le w x) (not_lt.1 fun h' => h ?_)
  rwa [WeightedShifting.IntegralSmallLattice.val_coe, HeightOneSpectrum.intValuation_lt_one_iff_mem] at h'

theorem val_le_exp {x : 𝓞 K} {n : ℕ} (h : x ∈ w.asIdeal ^ n) : w.valuation K (x : K) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [WeightedShifting.IntegralSmallLattice.val_coe, HeightOneSpectrum.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
  exact h

variable {w}

theorem dvd_of_val {x y : 𝓞 K} (hy : y ≠ 0)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (x : K) ≤ w.valuation K (y : K)) : y ∣ x := by
  have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K ((x : K) / (y : K)) fun w => by
    have h0 : w.valuation K (y : K) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hy'
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h0)]
    exact h w
  refine ⟨c, RingOfIntegers.ext ?_⟩
  have hc' : (c : K) = (x : K) / (y : K) := hc
  rw [show ((y * c : 𝓞 K) : K) = (y : K) * (c : K) from rfl, hc']
  field_simp

end IdempotentIteration
end NonPolarizableAndCovers.J
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IdempotentChineseRemainder
open IdempotentIteration
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

theorem prime_pow_dvd_of_valuation_le (k : ℕ) {x : 𝓞 K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K (x : K) ≤ w.valuation K (p : K) ^ k) :
    (p : 𝓞 K) ^ k ∣ x := by
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine dvd_of_val (pow_ne_zero k hp0) fun w => ?_
  have e : (((p : 𝓞 K) ^ k : 𝓞 K) : K) = (p : K) ^ k := by simp
  rw [e, map_pow]
  by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
  · exact h w hw
  · rw [WeightedShifting.IntegralSmallLattice.val_p_eq p w hw, one_pow]; exact WeightedShifting.IntegralSmallLattice.val_int_le w x

theorem p_dvd {x : 𝓞 K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → x ∈ w.asIdeal ^ Module.finrank ℚ K) :
    (p : 𝓞 K) ∣ x := by
  have := prime_pow_dvd_of_valuation_le p 1 (x := x) fun w hw => by
    rw [pow_one]; exact (val_le_exp w (h w hw)).trans (WeightedShifting.IntegralSmallLattice.val_p_ge p w)
  simpa using this

theorem exists_chineseRemainder_two_primes (d : ℕ) (a b : HeightOneSpectrum (𝓞 K)) :
    ∃ e0 : 𝓞 K, e0 - 1 ∈ a.asIdeal ^ d ∧ e0 - 1 ∈ b.asIdeal ^ d ∧
      ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w ≠ a → w ≠ b → e0 ∈ w.asIdeal ^ d := by
  classical
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hfin := Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simpa using hp0)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert a (insert b hfin.toFinset))
    (fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal) (fun _ => d) (fun i _ => i.prime)
    (fun i _ j _ hij e => hij (HeightOneSpectrum.ext e)) (fun i => if i.1 = a ∨ i.1 = b then 1 else 0)
  refine ⟨y, ?_, ?_, fun w hw hwa hwb => ?_⟩
  · simpa using hy a (Finset.mem_insert_self _ _)
  · simpa using hy b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · have hws : w ∈ insert a (insert b hfin.toFinset) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 hw)))
    simpa [hwa, hwb] using hy w hws

theorem e0_dvd {e0 : 𝓞 K} {a b : HeightOneSpectrum (𝓞 K)} (ha : e0 - 1 ∈ a.asIdeal ^ Module.finrank ℚ K)
    (hb : e0 - 1 ∈ b.asIdeal ^ Module.finrank ℚ K)
    (hw : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w ≠ a → w ≠ b → e0 ∈ w.asIdeal ^ Module.finrank ℚ K) :
    (p : 𝓞 K) ∣ e0 ^ 2 - e0 := by
  apply p_dvd p
  intro w hwp
  rw [show e0 ^ 2 - e0 = e0 * (e0 - 1) by ring]
  by_cases h1 : w = a
  · subst h1; exact Ideal.mul_mem_left _ _ ha
  by_cases h2 : w = b
  · subst h2; exact Ideal.mul_mem_left _ _ hb
  exact Ideal.mul_mem_right _ _ (hw w hwp h1 h2)

end IdempotentChineseRemainder
end NonPolarizableAndCovers.J
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace AdicLimitDivisibility
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_dvd {x : ℤ_[p]} {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ x) : ‖x‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)

theorem dvd_of_norm_le {x : ℤ_[p]} {n : ℕ} (h : ‖x‖ ≤ ((p : ℝ) ^ n)⁻¹) : (p : ℤ_[p]) ^ n ∣ x := by
  have := (PadicInt.norm_le_pow_iff_mem_span_pow x n).1 (by rw [zpow_neg, zpow_natCast]; exact h)
  exact Ideal.mem_span_singleton.1 this

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem small {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, ((p : ℝ) ^ n)⁻¹ < r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r⁻¹ (one_lt_p (p := p))
  exact ⟨n, by rw [inv_lt_comm₀ (pow_pos (zero_lt_one.trans one_lt_p) n) hr]; exact hn⟩

theorem eq_zero_of_dvd {x : ℤ_[p]} (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := small (p := p) (norm_pos_iff.2 hx)
  exact absurd (norm_le_of_dvd (h n)) (not_le.2 hn)

theorem lim_ex (u : ℕ → ℤ_[p]) (hu : ∀ n m, n ≤ m → (p : ℤ_[p]) ^ n ∣ u m - u n) :
    ∃ L : ℤ_[p], ∀ n, (p : ℤ_[p]) ^ n ∣ L - u n := by
  have hb : Filter.Tendsto (fun n : ℕ => ((p : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_p (p := p)))
  have hc : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun n => ((p : ℝ) ^ n)⁻¹) (fun n m N hn hm => ?_) hb
    rw [dist_eq_norm]
    have h1 := norm_le_of_dvd (hu N n hn)
    have h2 := norm_le_of_dvd (hu N m hm)
    calc ‖u n - u m‖ = ‖(u n - u N) + -(u m - u N)‖ := by congr 1; abel
      _ ≤ max ‖u n - u N‖ ‖-(u m - u N)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := by rw [norm_neg]; exact max_le h1 h2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun n => dvd_of_norm_le ?_⟩
  have ht : Filter.Tendsto (fun m => ‖u m - u n‖) Filter.atTop (nhds ‖L - u n‖) :=
    (hL.sub tendsto_const_nhds).norm
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, fun m hm => norm_le_of_dvd (hu n m hm)⟩)

def EntriesDivisibleByPow {ι κ : Type} (n : ℕ) (A : Matrix ι κ ℤ_[p]) : Prop := ∀ i j, (p : ℤ_[p]) ^ n ∣ A i j

variable {ι κ μ : Type}

theorem entriesDivisibleByPow_add {n : ℕ} {A B : Matrix ι κ ℤ_[p]} (hA : EntriesDivisibleByPow n A) (hB : EntriesDivisibleByPow n B) : EntriesDivisibleByPow n (A + B) :=
  fun i j => dvd_add (hA i j) (hB i j)

theorem entriesDivisibleByPow_sub {n : ℕ} {A B : Matrix ι κ ℤ_[p]} (hA : EntriesDivisibleByPow n A) (hB : EntriesDivisibleByPow n B) : EntriesDivisibleByPow n (A - B) :=
  fun i j => dvd_sub (hA i j) (hB i j)

theorem entriesDivisibleByPow_mul_left [Fintype μ] {n : ℕ} (A : Matrix ι μ ℤ_[p]) {B : Matrix μ κ ℤ_[p]} (hB : EntriesDivisibleByPow n B) : EntriesDivisibleByPow n (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hB k j) _

theorem entriesDivisibleByPow_mul_right [Fintype μ] {n : ℕ} {A : Matrix ι μ ℤ_[p]} (B : Matrix μ κ ℤ_[p]) (hA : EntriesDivisibleByPow n A) : EntriesDivisibleByPow n (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) _

theorem entriesDivisibleByPow_mono {n m : ℕ} (h : m ≤ n) {A : Matrix ι κ ℤ_[p]} (hA : EntriesDivisibleByPow n A) : EntriesDivisibleByPow m A :=
  fun i j => (pow_dvd_pow _ h).trans (hA i j)

theorem eq_zero_of_forall_entriesDivisibleByPow {A : Matrix ι κ ℤ_[p]} (h : ∀ n, EntriesDivisibleByPow n A) : A = 0 :=
  Matrix.ext fun i j => eq_zero_of_dvd fun n => h n i j

theorem eq_of_forall_entriesDivisibleByPow_sub {A B : Matrix ι κ ℤ_[p]} (h : ∀ n, EntriesDivisibleByPow n (A - B)) : A = B :=
  sub_eq_zero.1 (eq_zero_of_forall_entriesDivisibleByPow h)

theorem exists_eq_pow_smul_of_entriesDivisibleByPow {n : ℕ} {A : Matrix ι κ ℤ_[p]} (h : EntriesDivisibleByPow n A) : ∃ Z : Matrix ι κ ℤ_[p], A = ((p : ℤ_[p]) ^ n) • Z := by
  choose Z hZ using h
  refine ⟨Matrix.of fun i j => Z i j, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact hZ i j

theorem exists_padic_matrix_limit (M : ℕ → Matrix ι κ ℤ_[p]) (h : ∀ n m, n ≤ m → EntriesDivisibleByPow n (M m - M n)) :
    ∃ E : Matrix ι κ ℤ_[p], ∀ n, EntriesDivisibleByPow n (E - M n) := by
  choose L hL using fun i j => lim_ex (fun n => M n i j) fun n m hnm => h n m hnm i j
  exact ⟨fun i j => L i j, fun n i j => hL i j n⟩

end AdicLimitDivisibility
end NonPolarizableAndCovers.J
end
end
section
open NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IdempotentExistence
open IntegerRingLatticeBasis IdempotentIteration AdicLimitDivisibility
variable (K : Type) [Field K] [NumberField K]

def bO : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (card_cbi K))

def muZ : 𝓞 K →ₐ[ℤ] Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ :=
  Algebra.leftMulMatrix (bO K)

variable {K}

theorem bZ_eq_coe_bO (i : Fin (Module.finrank ℚ K)) : bZ K i = (bO K i : K) := by
  simp only [bZ, bO, Module.Basis.reindex_apply]
  exact integralBasis_apply K _

theorem repr_eq (x : 𝓞 K) (i : Fin (Module.finrank ℚ K)) : (bZ K).repr (x : K) i = ((bO K).repr x i : ℚ) := by
  simp only [bZ, bO]
  rw [Module.Basis.repr_reindex_apply, Module.Basis.repr_reindex_apply,
    show (x : K) = algebraMap (𝓞 K) K x from rfl, integralBasis_repr_apply]
  simp

theorem mu_eq (y : 𝓞 K) : mu K (y : K) = (muZ K y).map (fun z : ℤ => (z : ℚ)) := by
  ext i j
  simp only [mu, muZ, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, bZ_eq_coe_bO]
  rw [show (y : K) * (bO K j : K) = ((y * bO K j : 𝓞 K) : K) from rfl, repr_eq]

variable (K) (p : ℕ) [Fact p.Prime]

def phi : 𝓞 K →+* Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ_[p] :=
  (Int.castRingHom ℤ_[p]).mapMatrix.comp (muZ K).toRingHom

variable {K p}

theorem phi_apply (y : 𝓞 K) (i j : Fin (Module.finrank ℚ K)) : phi K p y i j = ((muZ K y i j : ℤ) : ℤ_[p]) := rfl

theorem entriesDivisibleByPow_phi_of_pow_dvd {n : ℕ} {x : 𝓞 K} (h : (p : 𝓞 K) ^ n ∣ x) : EntriesDivisibleByPow n (phi K p x) := by
  obtain ⟨c, rfl⟩ := h
  intro i j
  rw [map_mul, show ((p : 𝓞 K) ^ n) = ((p ^ n : ℕ) : 𝓞 K) by push_cast; rfl, map_natCast, ← nsmul_eq_mul,
    Matrix.smul_apply, nsmul_eq_mul]
  push_cast
  exact dvd_mul_right _ _

theorem idem_ex {e0 : 𝓞 K} (h : (p : 𝓞 K) ∣ e0 ^ 2 - e0) :
    ∃ E : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ_[p],
      (∀ n, EntriesDivisibleByPow n (E - phi K p (sq3 e0 n))) ∧ E * E = E ∧ ∀ y : 𝓞 K, E * phi K p y = phi K p y * E := by
  obtain ⟨E, hE⟩ := exists_padic_matrix_limit (fun n => phi K p (sq3 e0 n)) fun n m hnm => by
    rw [← map_sub]; exact entriesDivisibleByPow_mono (Nat.le_succ n) (entriesDivisibleByPow_phi_of_pow_dvd (pow_succ_dvd_idempotentIter_sub h hnm))
  refine ⟨E, hE, eq_of_forall_entriesDivisibleByPow_sub fun n => ?_, fun y => eq_of_forall_entriesDivisibleByPow_sub fun n => ?_⟩
  · set M := phi K p (sq3 e0 n)
    have h1 : E * E - E = (E - M) * E + M * (E - M) + (M * M - M) - (E - M) := by noncomm_ring
    have h2 : EntriesDivisibleByPow n (M * M - M) := by
      rw [← map_mul, ← map_sub, ← pow_two]; exact entriesDivisibleByPow_mono (Nat.le_succ n) (entriesDivisibleByPow_phi_of_pow_dvd (pow_succ_dvd_idempotentIter_sq_sub h n))
    rw [h1]
    exact entriesDivisibleByPow_sub (entriesDivisibleByPow_add (entriesDivisibleByPow_add (entriesDivisibleByPow_mul_right _ (hE n)) (entriesDivisibleByPow_mul_left _ (hE n))) h2) (hE n)
  · set M := phi K p (sq3 e0 n)
    have hc : M * phi K p y = phi K p y * M := by rw [← map_mul, ← map_mul, mul_comm]
    have h1 : E * phi K p y - phi K p y * E = (E - M) * phi K p y - phi K p y * (E - M) +
        (M * phi K p y - phi K p y * M) := by noncomm_ring
    rw [h1, hc, sub_self, add_zero]
    exact entriesDivisibleByPow_sub (entriesDivisibleByPow_mul_right _ (hE n)) (entriesDivisibleByPow_mul_left _ (hE n))

end IdempotentExistence
end NonPolarizableAndCovers.J
end
end
section
open NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace PadicRegularRepresentation
open IntegerRingLatticeBasis IdempotentExistence
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable (K p) in
def psi : K →+* Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ_[p] :=
  (Rat.castHom ℚ_[p]).mapMatrix.comp (mu K).toRingHom

variable (p) in
def padicIntMatrixCoe {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℤ_[p] →+* Matrix n n ℚ_[p] :=
  (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).mapMatrix

theorem psi_def (x : K) : (mu K x).map (fun q : ℚ => (q : ℚ_[p])) = psi K p x := rfl

theorem map_coe_eq_qz {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ_[p]) :
    A.map (fun x : ℤ_[p] => (x : ℚ_[p])) = padicIntMatrixCoe p A := rfl

theorem psi_int (y : 𝓞 K) : psi K p (y : K) = padicIntMatrixCoe p (phi K p y) := by
  rw [← psi_def, mu_eq]
  ext i j
  simp [padicIntMatrixCoe, phi_apply]

theorem comm_Q (E : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ_[p])
    (hE : ∀ y : 𝓞 K, E * phi K p y = phi K p y * E) (α : K) :
    padicIntMatrixCoe p E * psi K p α = psi K p α * padicIntMatrixCoe p E := by
  have hint : ∀ y : 𝓞 K, padicIntMatrixCoe p E * psi K p (y : K) = psi K p (y : K) * padicIntMatrixCoe p E := fun y => by
    rw [psi_int, ← map_mul, ← map_mul, hE]
  obtain ⟨y, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) α
  have hz0 : algebraMap (𝓞 K) K z ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (nonZeroDivisors.ne_zero hz)
  set Q := padicIntMatrixCoe p E
  have cY : Q * psi K p (algebraMap (𝓞 K) K y) = psi K p (algebraMap (𝓞 K) K y) * Q := hint y
  have cZ : Q * psi K p (algebraMap (𝓞 K) K z) = psi K p (algebraMap (𝓞 K) K z) * Q := hint z
  set Y := psi K p (algebraMap (𝓞 K) K y)
  set Zm := psi K p (algebraMap (𝓞 K) K z)
  set Zi := psi K p (algebraMap (𝓞 K) K z)⁻¹
  have hZ1 : Zi * Zm = 1 := by rw [← map_mul, inv_mul_cancel₀ hz0, map_one]
  have hZ2 : Zm * Zi = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
  have cZi : Q * Zi = Zi * Q := by
    calc Q * Zi = (Zi * Zm) * (Q * Zi) := by rw [hZ1, one_mul]
      _ = Zi * (Zm * Q) * Zi := by simp only [mul_assoc]
      _ = Zi * (Q * Zm) * Zi := by rw [cZ]
      _ = Zi * Q * (Zm * Zi) := by simp only [mul_assoc]
      _ = Zi * Q := by rw [hZ2, mul_one]
  rw [div_eq_mul_inv, map_mul]
  calc Q * (Y * Zi) = (Q * Y) * Zi := by rw [mul_assoc]
    _ = Y * (Q * Zi) := by rw [cY, mul_assoc]
    _ = Y * Zi * Q := by rw [cZi, mul_assoc]

end PadicRegularRepresentation
end NonPolarizableAndCovers.J
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IdempotentUnitDivision
open IntegerRingLatticeBasis IdempotentIteration IdempotentChineseRemainder AdicLimitDivisibility IdempotentExistence PadicRegularRepresentation
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem valuation_coe_mul (w : HeightOneSpectrum (𝓞 K)) (x y : 𝓞 K) :
    w.valuation K ((x * y : 𝓞 K) : K) = w.valuation K (x : K) * w.valuation K (y : K) := by
  rw [show ((x * y : 𝓞 K) : K) = (x : K) * (y : K) from rfl, map_mul]

theorem not_mem_of_sub {w : HeightOneSpectrum (𝓞 K)} {s : 𝓞 K} (h : s - 1 ∈ w.asIdeal) : s ∉ w.asIdeal := fun hs =>
  w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using w.asIdeal.sub_mem hs h))

theorem key_dvd (k : ℕ) {e0 r : 𝓞 K} {a b : HeightOneSpectrum (𝓞 K)} (hd : 0 < Module.finrank ℚ K)
    (h : (p : 𝓞 K) ∣ e0 ^ 2 - e0)
    (ha : e0 - 1 ∈ a.asIdeal ^ Module.finrank ℚ K) (hb : e0 - 1 ∈ b.asIdeal ^ Module.finrank ℚ K)
    (hr : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w ≠ a → w ≠ b →
      w.valuation K (r : K) ≤ WithZero.exp (-((k * Module.finrank ℚ K : ℕ) : ℤ))) :
    (p : 𝓞 K) ^ k ∣ (1 - sq3 e0 k) * r := by
  apply prime_pow_dvd_of_valuation_le p k
  intro w hwp
  have hs0 : sq3 e0 k - e0 ∈ w.asIdeal := by
    obtain ⟨c, hc⟩ := dvd_idempotentIter_sub_initial h k; rw [hc]; exact Ideal.mul_mem_right _ _ hwp
  have hvp : w.valuation K (p : K) ≤ 1 := by simpa using WeightedShifting.IntegralSmallLattice.val_int_le w (p : 𝓞 K)
  rw [valuation_coe_mul]
  by_cases hab : w = a ∨ w = b
  · have he : e0 - 1 ∈ w.asIdeal := by
      rcases hab with rfl | rfl
      · exact Ideal.pow_le_self hd.ne' ha
      · exact Ideal.pow_le_self hd.ne' hb
    have hs1 : sq3 e0 k - 1 ∈ w.asIdeal := by
      have := w.asIdeal.add_mem hs0 he; rwa [sub_add_sub_cancel] at this
    have hv1 := val_eq_one w (not_mem_of_sub hs1)
    have h2 : w.valuation K (((sq3 e0 k) * (sq3 e0 k - 1) : 𝓞 K) : K) ≤
        w.valuation K (((p : 𝓞 K) ^ (k + 1) : 𝓞 K) : K) :=
      val_le_of_dvd w (by rw [show sq3 e0 k * (sq3 e0 k - 1) = sq3 e0 k ^ 2 - sq3 e0 k by ring]; exact pow_succ_dvd_idempotentIter_sq_sub h k)
    rw [valuation_coe_mul, hv1, one_mul] at h2
    have e1 : w.valuation K ((1 - sq3 e0 k : 𝓞 K) : K) = w.valuation K ((sq3 e0 k - 1 : 𝓞 K) : K) := by
      rw [show ((1 - sq3 e0 k : 𝓞 K) : K) = -((sq3 e0 k - 1 : 𝓞 K) : K) by push_cast; ring, Valuation.map_neg]
    have e2 : w.valuation K (((p : 𝓞 K) ^ (k + 1) : 𝓞 K) : K) = w.valuation K (p : K) ^ (k + 1) := by simp
    calc _ ≤ w.valuation K ((1 - sq3 e0 k : 𝓞 K) : K) * 1 := mul_le_mul' le_rfl (WeightedShifting.IntegralSmallLattice.val_int_le w r)
      _ ≤ w.valuation K (p : K) ^ (k + 1) := by rw [mul_one, e1, ← e2]; exact h2
      _ ≤ _ := pow_le_pow_right_of_le_one' hvp (Nat.le_succ k)
  · rw [not_or] at hab
    have hv : w.valuation K (r : K) ≤ w.valuation K (p : K) ^ k := by
      refine (hr w hwp hab.1 hab.2).trans ?_
      calc WithZero.exp (-((k * Module.finrank ℚ K : ℕ) : ℤ)) = WithZero.exp (-(Module.finrank ℚ K : ℤ)) ^ k := by
            rw [← WithZero.exp_nsmul]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ zero_le (WeightedShifting.IntegralSmallLattice.val_p_ge p w) k
    calc _ ≤ 1 * w.valuation K (r : K) := mul_le_mul' (WeightedShifting.IntegralSmallLattice.val_int_le w _) le_rfl
      _ ≤ _ := by rw [one_mul]; exact hv

theorem unit_div {t : ℕ} (ht : t.Coprime p) (x : ℤ_[p]) : ∃ y : ℤ_[p], (y : ℚ_[p]) = (t : ℚ_[p])⁻¹ * x := by
  have hu : IsUnit (t : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
    have h1 := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (t : ℤ)).1 (by exact_mod_cast hlt)
    have h2 : p ∣ t := by exact_mod_cast h1
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 ht.symm h2
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ : ℤ_[p]) * x, ?_⟩
  have h1 := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) u.inv_mul
  simp only [PadicInt.coe_mul, PadicInt.coe_one, hu, PadicInt.coe_natCast] at h1
  rw [PadicInt.coe_mul, eq_inv_of_mul_eq_one_left h1]

theorem exists_one_sub_mul_psi_eq_pow_smul {e0 : 𝓞 K} {a b : HeightOneSpectrum (𝓞 K)} (hd : 0 < Module.finrank ℚ K)
    (h : (p : 𝓞 K) ∣ e0 ^ 2 - e0)
    (ha : e0 - 1 ∈ a.asIdeal ^ Module.finrank ℚ K) (hb : e0 - 1 ∈ b.asIdeal ^ Module.finrank ℚ K)
    (E : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ_[p])
    (hE : ∀ n, EntriesDivisibleByPow n (E - phi K p (sq3 e0 n))) (k : ℕ) (z : K)
    (hz0 : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K z ≤ 1)
    (hzk : ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w ≠ a → w ≠ b →
      w.valuation K z ≤ WithZero.exp (-((k * Module.finrank ℚ K : ℕ) : ℤ))) :
    ∃ Z : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ_[p],
      padicIntMatrixCoe p (1 - E) * psi K p z = padicIntMatrixCoe p (((p : ℤ_[p]) ^ k) • Z) := by
  classical
  obtain ⟨t, ht, r, hrL, hr⟩ := WeightedShifting.IntegralSmallLattice.clear_den p
    (fun w => if w = a ∨ w = b then 0 else k * Module.finrank ℚ K) z (fun w hw => by
      split_ifs with hab
      · simpa using hz0 w hw
      · rw [not_or] at hab; exact hzk w hw hab.1 hab.2)
  have hrv := (WeightedShifting.IntegralSmallLattice.mem_lam p _ r).1 hrL
  have hdv := key_dvd (p := p) k hd h ha hb (r := r) fun w hw h1 h2 => by
    have := hrv w hw; rwa [if_neg (by tauto)] at this
  have hX : EntriesDivisibleByPow k ((1 - E) * phi K p r) := by
    have e : (1 - E) * phi K p r = phi K p ((1 - sq3 e0 k) * r) - (E - phi K p (sq3 e0 k)) * phi K p r := by
      rw [map_mul, map_sub, map_one]; noncomm_ring
    rw [e]; exact entriesDivisibleByPow_sub (entriesDivisibleByPow_phi_of_pow_dvd hdv) (entriesDivisibleByPow_mul_right _ (hE k))
  obtain ⟨Z0, hZ0⟩ := exists_eq_pow_smul_of_entriesDivisibleByPow hX
  choose Z hZ using fun i j => unit_div (p := p) ht (Z0 i j)
  refine ⟨Matrix.of fun i j => Z i j, ?_⟩
  have ht0 : t ≠ 0 := by
    rintro rfl; exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left _ |>.1 ht)
  have hz : z = ((t : ℚ)⁻¹) • (r : K) := by
    rw [hr, Rat.smul_def]; push_cast; field_simp
  have hpz : psi K p z = ((t : ℚ_[p])⁻¹) • psi K p (r : K) := by
    rw [hz]; ext i j
    simp [psi, Matrix.smul_apply]
  rw [hpz, Matrix.mul_smul, psi_int, ← map_mul, hZ0]
  ext i j
  simp [padicIntMatrixCoe, Matrix.smul_apply]
  simp only [show ∀ x : ℤ_[p], PadicInt.Coe.ringHom x = (x : ℚ_[p]) from fun _ => rfl, hZ]
  ring

end IdempotentUnitDivision
end NonPolarizableAndCovers.J
end
end
section
open NumberField
open AutomorphyLiftingStatement (Ql)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IdempotentPadicNorm
open IntegerRingLatticeBasis IdempotentIteration AdicLimitDivisibility IdempotentExistence
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem norm_prime_padicAlgCl₂ : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_algebraMap_padicInt₅ (x : ℤ_[p]) : ‖algebraMap ℚ_[p] (Ql p) (x : ℚ_[p])‖ = ‖x‖ := by
  rw [PadicAlgCl.norm_extends]; rfl

theorem sum_M (σ : K →+* Ql p) (x : 𝓞 K) (r : Fin (Module.finrank ℚ K)) :
    ∑ s, σ (bZ K s) * algebraMap ℚ_[p] (Ql p) (phi K p x s r : ℚ_[p]) = σ (x : K) * σ (bZ K r) := by
  have h1 : x * bO K r = ∑ s, (muZ K x s r) • bO K s := by
    simp only [muZ, Algebra.leftMulMatrix_eq_repr_mul]; exact ((bO K).sum_repr _).symm
  have h2 := congrArg (σ.comp (algebraMap (𝓞 K) K)) h1
  simp only [map_mul, map_sum, zsmul_eq_mul, RingHom.comp_apply] at h2
  simp only [bZ_eq_coe_bO, phi_apply]
  rw [show (x : K) = algebraMap (𝓞 K) K x from rfl, show ((bO K r : 𝓞 K) : K) = algebraMap (𝓞 K) K (bO K r) from rfl, h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]
  congr 1
  simp

theorem ultra_sub (x y : Ql p) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem idem_near {u c : Ql p} (hu : ‖u‖ ≤ 1) (hc : (c = 1 ∧ ‖u - 1‖ < 1) ∨ (c = 0 ∧ ‖u‖ < 1)) :
    ‖u - c‖ ≤ ‖u ^ 2 - u‖ := by
  have e : u ^ 2 - u = u * (u - 1) := by ring
  have h1 : ‖(1 : Ql p)‖ = 1 := norm_one
  have h2 : ‖(1 : Ql p)‖ ≤ max ‖u‖ ‖u - 1‖ := by
    have := ultra_sub u (u - 1); rwa [sub_sub_cancel] at this
  rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · have hu1 : ‖u‖ = 1 := le_antisymm hu (not_lt.1 fun h => by
      have := h2.trans_lt (max_lt h hc); rw [h1] at this; exact lt_irrefl _ this)
    rw [e, norm_mul, hu1, one_mul]
  · have hu1 : ‖u - 1‖ = 1 := by
      refine le_antisymm ((ultra_sub u 1).trans (max_le hu h1.le)) (not_lt.1 fun h => ?_)
      have := h2.trans_lt (max_lt hc h); rw [h1] at this; exact lt_irrefl _ this
    rw [e, norm_mul, hu1, mul_one, sub_zero]

theorem norm_embedding_le_of_pow_dvd (σ : K →+* Ql p) {x : 𝓞 K} {n : ℕ} (h : (p : 𝓞 K) ^ n ∣ x) : ‖σ (x : K)‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
  obtain ⟨c, rfl⟩ := h
  rw [show (((p : 𝓞 K) ^ n * c : 𝓞 K) : K) = (p : K) ^ n * (c : K) by simp, map_mul, map_pow, map_natCast,
    norm_mul, norm_pow, norm_prime_padicAlgCl₂, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (DefiniteUnitaryGroup.int_norm σ c)

theorem sum_embedding_basis_mul_entry_eq {e0 : 𝓞 K} (h : (p : 𝓞 K) ∣ e0 ^ 2 - e0)
    (E : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ_[p])
    (hE : ∀ n, EntriesDivisibleByPow n (E - phi K p (sq3 e0 n))) (σ : K →+* Ql p) (c : Ql p)
    (hc : (c = 1 ∧ ‖σ (e0 : K) - 1‖ < 1) ∨ (c = 0 ∧ ‖σ (e0 : K)‖ < 1)) (r : Fin (Module.finrank ℚ K)) :
    ∑ s, σ (bZ K s) * algebraMap ℚ_[p] (Ql p) (E s r : ℚ_[p]) = c * σ (bZ K r) := by
  rw [← sub_eq_zero]
  by_contra hX
  obtain ⟨n, hn⟩ := small (p := p) (norm_pos_iff.2 hX)
  refine absurd ?_ (not_le.2 hn)
  have hB : 0 ≤ ((p : ℝ) ^ n)⁻¹ := by positivity
  have hbr : ‖σ (bZ K r)‖ ≤ 1 := by rw [bZ_eq_coe_bO]; exact DefiniteUnitaryGroup.int_norm σ _
  have hD : ‖∑ s, σ (bZ K s) * algebraMap ℚ_[p] (Ql p) (E s r : ℚ_[p]) - σ (sq3 e0 n : K) * σ (bZ K r)‖ ≤
      ((p : ℝ) ^ n)⁻¹ := by
    rw [← sum_M σ (sq3 e0 n) r, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun s _ => ?_
    rw [← mul_sub, ← map_sub, ← PadicInt.coe_sub, norm_mul, norm_algebraMap_padicInt₅]
    have h1 : ‖σ (bZ K s)‖ ≤ 1 := by rw [bZ_eq_coe_bO]; exact DefiniteUnitaryGroup.int_norm σ _
    calc _ ≤ 1 * ((p : ℝ) ^ n)⁻¹ := mul_le_mul h1 (norm_le_of_dvd (hE n s r)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hu : ‖σ (sq3 e0 n : K) - c‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
    have hu1 : ‖σ (sq3 e0 n : K)‖ ≤ 1 := DefiniteUnitaryGroup.int_norm σ _
    have hsq : ‖σ (sq3 e0 n : K) ^ 2 - σ (sq3 e0 n : K)‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
      have := norm_embedding_le_of_pow_dvd σ (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (pow_succ_dvd_idempotentIter_sq_sub h n))
      rwa [show ((sq3 e0 n ^ 2 - sq3 e0 n : 𝓞 K) : K) = (sq3 e0 n : K) ^ 2 - (sq3 e0 n : K) by push_cast; ring,
        map_sub, map_pow] at this
    have hd : ‖σ (sq3 e0 n : K) - σ (e0 : K)‖ < 1 := by
      have := norm_embedding_le_of_pow_dvd σ (n := 1) (by simpa using dvd_idempotentIter_sub_initial h n)
      rw [show ((sq3 e0 n - e0 : 𝓞 K) : K) = (sq3 e0 n : K) - (e0 : K) by push_cast; ring, map_sub] at this
      refine this.trans_lt ?_
      rw [pow_one]; exact inv_lt_one_of_one_lt₀ one_lt_p
    refine (idem_near hu1 ?_).trans hsq
    rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · refine Or.inl ⟨hc1, ?_⟩
      have := IsUltrametricDist.norm_add_le_max (σ (sq3 e0 n : K) - σ (e0 : K)) (σ (e0 : K) - 1)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt hd hc2)
    · refine Or.inr ⟨hc1, ?_⟩
      have := IsUltrametricDist.norm_add_le_max (σ (sq3 e0 n : K) - σ (e0 : K)) (σ (e0 : K))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt hd hc2)
  have e : ∑ s, σ (bZ K s) * algebraMap ℚ_[p] (Ql p) (E s r : ℚ_[p]) - c * σ (bZ K r) =
      (∑ s, σ (bZ K s) * algebraMap ℚ_[p] (Ql p) (E s r : ℚ_[p]) - σ (sq3 e0 n : K) * σ (bZ K r)) +
        (σ (sq3 e0 n : K) - c) * σ (bZ K r) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hD ?_)
  rw [norm_mul]
  calc _ ≤ ((p : ℝ) ^ n)⁻¹ * 1 := mul_le_mul hu hbr (norm_nonneg _) hB
    _ = _ := mul_one _

end IdempotentPadicNorm
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
open IntegerRingLatticeBasis

theorem idempotent_existence_holds : IntegerRingLatticeBasis.ConjugatePairIdempotentExists := by
  intro F _ _ p _ ι a ha hca
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨e0, h1, h2, h3⟩ := IdempotentChineseRemainder.exists_chineseRemainder_two_primes p (Module.finrank ℚ F) a (cP a)
  have h := IdempotentChineseRemainder.e0_dvd p h1 h2 h3
  obtain ⟨E, hE, hEE, hEc⟩ := IdempotentExistence.idem_ex (K := F) (p := p) h
  refine ⟨E, hEE, fun α => PadicRegularRepresentation.comm_Q E hEc α, fun k z hz0 hzk => ?_, fun τ r => ?_⟩
  · refine IdempotentUnitDivision.exists_one_sub_mul_psi_eq_pow_smul hd h h1 h2 E hE k z (fun w hw => ?_) (fun w hw hwa hwb => ?_)
    · have := (WeightedShifting.NormValuationInequality.norm_ev_le_iff w 0 z).1 (hz0 w hw)
      simpa using this
    · exact (WeightedShifting.NormValuationInequality.norm_ev_le_iff w _ z).1 (hzk w hw hwa hwb)
  · refine IdempotentPadicNorm.sum_embedding_basis_mul_entry_eq h E hE (tp ι τ) _ ?_ r
    by_cases hO : OvB ι a τ
    · refine Or.inl ⟨if_pos hO, ?_⟩
      have e : tp ι τ (e0 : F) - 1 = ι.symm (τ ((e0 - 1 : 𝓞 F) : F)) := by simp [tp]
      rw [e]
      rcases hO with hO | hO
      · exact (hO (e0 - 1)).1 (Ideal.pow_le_self hd.ne' h1)
      · exact (hO (e0 - 1)).1 (Ideal.pow_le_self hd.ne' h2)
    · refine Or.inr ⟨if_neg hO, ?_⟩
      set w := DefiniteUnitaryGroup.placeOfEmbedding₄ (tp ι τ)
      have hT : OvT ι τ w := fun x => DefiniteUnitaryGroup.mem_embeddingIdeal_iff
      have hwp : (p : 𝓞 F) ∈ w.asIdeal := DefiniteUnitaryGroup.prime_mem_embeddingIdeal (tp ι τ)
      have hwa : w ≠ a := fun e => hO (Or.inl (e ▸ hT))
      have hwb : w ≠ cP a := fun e => hO (Or.inr (e ▸ hT))
      exact DefiniteUnitaryGroup.mem_embeddingIdeal_iff.1 (Ideal.pow_le_self hd.ne' (h3 w hwp hwa hwb))

end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace NonPolarizableAndCovers.J
namespace PrescribedValuation
theorem norm_eq_of_val {F : Fld} [NumberField F] (w : Pl F) (e : ℕ) (x : F)
    (h : w.valuation F x = WithZero.exp (-(e : ℤ))) :
    ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖ = (SymplecticTransfer.qv w)⁻¹ ^ e := by
  have h1 : AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x) = (x : w.adicCompletion F) := rfl
  rw [h1, FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', h]
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have h3 : ∀ (h : WithZero.exp (-(e : ℤ)) ≠ 0), WithZero.unzero h = Multiplicative.ofAdd (-(e : ℤ)) :=
    fun h => WithZero.unzero_coe (x := Multiplicative.ofAdd (-(e : ℤ))) h
  rw [h3]; simp [SymplecticTransfer.qv]
theorem exists_val {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (e : Pl F → ℕ) :
    ∃ y : 𝓞 F, ∀ w ∈ UnitaryTraceFormula.ovP F p, w.valuation F (y : F) = WithZero.exp (-(e w : ℤ)) := by
  have hfin : (UnitaryTraceFormula.ovP F p).Finite := UnitarySimilitudeShimura.E.finite_over p Fact.out
  have hπ : ∀ w : Pl F, ∃ π : 𝓞 F, w.intValuation π = WithZero.exp (-1 : ℤ) :=
    fun w => w.intValuation_exists_uniformizer
  choose π hπ using hπ
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := hfin.toFinset) (fun w : Pl F => w.asIdeal)
    (fun w => e w + 1) (fun w _ => Ideal.prime_of_isPrime w.ne_bot w.isPrime)
    (fun w _ v _ hne h => hne (HeightOneSpectrum.ext h)) (fun w => π w.1 ^ e w.1)
  refine ⟨y, fun w hw => ?_⟩
  have hws : w ∈ hfin.toFinset := hfin.mem_toFinset.2 hw
  have hd := (w.intValuation_le_pow_iff_mem _ _).2 (hy w hws)
  have hp : w.intValuation (π w ^ e w) = WithZero.exp (-(e w : ℤ)) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul]; congr 1; simp
  have hsplit : y = (y - π w ^ e w) + π w ^ e w := by ring
  rw [HeightOneSpectrum.valuation_of_algebraMap, hsplit, Valuation.map_add_eq_of_lt_right, hp]
  rw [hp]
  refine lt_of_le_of_lt hd ?_
  rw [WithZero.exp_lt_exp]; push_cast; omega
theorem exists_elem {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a : Pl F) (ha : a ∈ UnitaryTraceFormula.ovP F p)
    (e : Pl F → ℕ) : ∃ x : F, x ≠ 0 ∧ (∀ w, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 x) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F p, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖ = (SymplecticTransfer.qv w)⁻¹ ^ e w := by
  obtain ⟨y, hy⟩ := exists_val p e
  refine ⟨y, fun h0 => ?_, fun w => ?_, fun w hw => norm_eq_of_val w _ _ (hy w hw)⟩
  · have h1 := hy a ha
    rw [h0, map_zero] at h1
    exact WithZero.exp_ne_zero h1.symm
  · exact (WeightedShifting.NormValuationInequality.norm_ev_le_iff w 0 _).2 (by simpa using w.valuation_le_one (K := F) y)
end PrescribedValuation
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace UnipotentCoordinateMap
open ParabolicBlockLatticeData IntegerRingLatticeBasis
theorem l0_norm {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} {b c : ℕ} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ}
    {m : Pl F → ℕ} {X : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) (i : Fin b) (j : Fin c) (w : Pl F)
    (hw : w ∈ UnitaryTraceFormula.ovP F p) : WeightedShifting.UnipotentCoordinateStatements.Sm w (req a o m w i j) (X i j) := by
  unfold req
  split_ifs with h1 h2
  · exact (hX.2 i j).2 w h1 h2
  · exact hX.1 i j w
  · exact (hX.2 i j).1 w hw
theorem valuationBound_div {F : Fld} [NumberField F] (w : Pl F) (e : ℕ) (x y : F)
    (hy : ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) y)‖ = (SymplecticTransfer.qv w)⁻¹ ^ e) (hx : WeightedShifting.UnipotentCoordinateStatements.Sm w e x) :
    WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (x / y) := by
  have hq : 0 < SymplecticTransfer.qv w := by
    unfold SymplecticTransfer.qv; exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
  have hpos : 0 < ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) y)‖ := by rw [hy]; positivity
  unfold WeightedShifting.UnipotentCoordinateStatements.Sm at hx ⊢
  have hc : ∀ z : F, AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) z) = ((AutomorphicRepresentationsGL.ev w).comp (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) z :=
    fun _ => rfl
  rw [pow_zero, hc (x / y), map_div₀, norm_div, ← hc, ← hc]
  exact (div_le_one hpos).2 (by rw [hy]; exact hx)
theorem good_coord {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (x : F)
    (hx : ∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 x) (r : Fin (Module.finrank ℚ F)) :
    WeightedShifting.LatticeCoordReductionModPrimePower.Good p ((bZ F).repr x r) := by
  obtain ⟨t, ht, y, -, hy⟩ := WeightedShifting.IntegralSmallLattice.clear_den p (fun _ => 0) x fun w hw =>
    (WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp w 0 x).1 (hx w hw)
  refine ⟨t, ht, (RingOfIntegers.basis F).repr y ((Fintype.equivFinOfCardEq (card_cbi F)).symm r), ?_⟩
  have h1 : (t : ℚ) * (bZ F).repr x r = (bZ F).repr ((t : ℚ) • x) r := by simp
  rw [h1, show (t : ℚ) • x = (y : F) by rw [hy, Rat.smul_def]; simp]
  unfold bZ
  rw [Module.Basis.repr_reindex_apply]
  exact integralBasis_repr_apply F y _
theorem good_L0 {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ} {a : Pl F}
    {o : Pl F → Fin (b + c) → ℕ} {m : Pl F → ℕ} {θ : Fin b → Fin c → F} (hθ : HasPrescribedNorms p a o m θ)
    {X : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) (i : Fin b) (j : Fin c) (r : Fin (Module.finrank ℚ F)) :
    WeightedShifting.LatticeCoordReductionModPrimePower.Good p ((bZ F).repr (X i j / θ i j) r) :=
  good_coord p _ (fun w hw => valuationBound_div w _ _ _ ((hθ i j).2.2 w hw) (l0_norm hX i j w hw)) r
def coordL {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) {b c : ℕ} {a : Pl F}
    {o : Pl F → Fin (b + c) → ℕ} {m : Pl F → ℕ} {θ : Fin b → Fin c → F} (hθ : HasPrescribedNorms p a o m θ)
    (L : AddSubgroup (Matrix (Fin b) (Fin c) F)) (hL : ∀ X ∈ L, L0 p a o m X) :
    L →+ (Fin (b * c * Module.finrank ℚ F) → ZMod (p ^ k)) where
  toFun X := ccW p k θ X.1
  map_zero' := by funext u; simp [ccW, WeightedShifting.LatticeCoordReductionModPrimePower.red]
  map_add' X Y := by
    funext u
    simp only [ccW, AddSubgroup.coe_add, Matrix.add_apply, add_div, map_add, Finsupp.add_apply, Pi.add_apply]
    exact WeightedShifting.LatticeCoordReductionModPrimePower.red_add p k (good_L0 hθ (hL _ X.2) _ _ _) (good_L0 hθ (hL _ Y.2) _ _ _)
theorem valuationBound_mul {F : Fld} [NumberField F] (w : Pl F) {e₁ e₂ : ℕ} {x y : F} (hx : WeightedShifting.UnipotentCoordinateStatements.Sm w e₁ x)
    (hy : WeightedShifting.UnipotentCoordinateStatements.Sm w e₂ y) : WeightedShifting.UnipotentCoordinateStatements.Sm w (e₁ + e₂) (x * y) := by
  rw [WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp] at hx hy ⊢
  rw [map_mul]
  calc _ ≤ WithZero.exp (-(e₁ : ℤ)) * WithZero.exp (-(e₂ : ℤ)) := mul_le_mul' hx hy
    _ = _ := by rw [← WithZero.exp_add]; congr 1; push_cast; ring
theorem valuationBound_zero_natCast {F : Fld} [NumberField F] (p : ℕ) (w : Pl F) : WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (p : F) := by
  rw [WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp]; simpa using WeightedShifting.IntegralSmallLattice.val_nat_le w p
theorem valuationBound_one_natCast_of_over {F : Fld} [NumberField F] (p : ℕ) (w : Pl F) (hw : w ∈ UnitaryTraceFormula.ovP F p) : WeightedShifting.UnipotentCoordinateStatements.Sm w 1 (p : F) := by
  rw [WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp]
  have h := (w.intValuation_le_pow_iff_mem (p : 𝓞 F) 1).2 (by rw [pow_one]; exact hw)
  rw [← WeightedShifting.IntegralSmallLattice.val_coe] at h
  simpa using h
theorem l0_psmul {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} {b c : ℕ} {a : Pl F}
    {o : Pl F → Fin (b + c) → ℕ} {m : Pl F → ℕ} (ha : a ∈ UnitaryTraceFormula.ovP F p) {X : Matrix (Fin b) (Fin c) F}
    (hX : WeightedShifting.UnipotentCoordinateStatements.InIntegralDivisibleLattice p m X) : L0 p a o m (p • X) := by
  have he : ∀ i j, (p • X) i j = (p : F) * X i j := fun i j => by simp [nsmul_eq_mul]
  refine ⟨fun i j w => ?_, fun i j => ⟨fun w hw => ?_, fun w hw _ => ?_⟩⟩
  · rw [he]; simpa using valuationBound_mul w (valuationBound_zero_natCast p w) ((hX i j).1 w)
  · rw [he]; simpa using valuationBound_mul w (valuationBound_zero_natCast p w) ((hX i j).2 w hw)
  · rw [he]
    have hw' : w ∈ UnitaryTraceFormula.ovP F p := by
      rcases hw with rfl | rfl
      · exact ha
      · exact (UnitarySimilitudeShimura.E.nat_mem_cPl a p).2 ha
    simpa using valuationBound_mul w (valuationBound_one_natCast_of_over p w hw') ((hX i j).1 w)
end UnipotentCoordinateMap
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace MatrixUnitCoordinates
open ParabolicBlockLatticeData IntegerRingLatticeBasis UnipotentCoordinateMap
def scaledMatrixUnit {F : Fld} [NumberField F] {b c : ℕ} (θ : Fin b → Fin c → F) (u : Fin (b * c * Module.finrank ℚ F)) :
    Matrix (Fin b) (Fin c) F :=
  Matrix.of fun i j => if (i, j) = (idx b c _ u).1 then bZ F (idx b c _ u).2 * θ i j else 0
theorem valuationBound_zero {F : Fld} [NumberField F] (w : Pl F) (e : ℕ) : WeightedShifting.UnipotentCoordinateStatements.Sm w e 0 := by
  rw [WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp, map_zero]; exact bot_le
theorem valuationBound_mono {F : Fld} [NumberField F] (w : Pl F) {e e' : ℕ} {x : F} (h : WeightedShifting.UnipotentCoordinateStatements.Sm w e x) (he : e' ≤ e) :
    WeightedShifting.UnipotentCoordinateStatements.Sm w e' x := by
  rw [WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp] at h ⊢
  exact le_trans h (WithZero.exp_le_exp.2 (by omega))
theorem valuationBound_integralBasis {F : Fld} [NumberField F] (w : Pl F) (r : Fin (Module.finrank ℚ F)) : WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (bZ F r) := by
  rw [WeightedShifting.LatticeMembershipCriterion.small_iff_valuation_le_exp]
  unfold bZ
  rw [Module.Basis.reindex_apply, integralBasis_apply]
  simpa using WeightedShifting.IntegralSmallLattice.val_int_le w _
theorem scaledMatrixUnit_mem_lattice {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ} {a : Pl F}
    {o : Pl F → Fin (b + c) → ℕ} {m : Pl F → ℕ} {θ : Fin b → Fin c → F} (hθ : HasPrescribedNorms p a o m θ)
    (ha : a ∈ UnitaryTraceFormula.ovP F p) (hma : m a = 0) (hmc : m (cP a) = 0) (u : Fin (b * c * Module.finrank ℚ F)) :
    L0 p a o m (scaledMatrixUnit θ u) := by
  have hr : ∀ i j w, w ∈ UnitaryTraceFormula.ovP F p → WeightedShifting.UnipotentCoordinateStatements.Sm w (req a o m w i j) (θ i j) :=
    fun i j w hw => le_of_eq ((hθ i j).2.2 w hw)
  have hent : ∀ (i : Fin b) (j : Fin c) (w : Pl F) (e : ℕ), (w ∈ UnitaryTraceFormula.ovP F p → e ≤ req a o m w i j) →
      (e = 0 ∨ w ∈ UnitaryTraceFormula.ovP F p) → WeightedShifting.UnipotentCoordinateStatements.Sm w e (scaledMatrixUnit θ u i j) := by
    intro i j w e hle h0
    simp only [scaledMatrixUnit, Matrix.of_apply]
    split_ifs
    · rcases h0 with rfl | hw
      · simpa using valuationBound_mul w (valuationBound_integralBasis w _) ((hθ i j).2.1 w)
      · exact valuationBound_mono w (by simpa using valuationBound_mul w (valuationBound_integralBasis w _) (hr i j w hw)) (hle hw)
    · exact valuationBound_zero w e
  have hac : ∀ w, (w = a ∨ w = cP a) → w ∈ UnitaryTraceFormula.ovP F p := by
    rintro w (rfl | rfl)
    · exact ha
    · exact (UnitarySimilitudeShimura.E.nat_mem_cPl a p).2 ha
  refine ⟨fun i j w => hent i j w 0 (fun _ => Nat.zero_le _) (Or.inl rfl), fun i j => ⟨fun w hw => ?_, fun w hw ho => ?_⟩⟩
  · refine hent i j w _ (fun _ => ?_) (Or.inr hw)
    unfold req
    split_ifs with h1 h2 <;> first | exact Nat.le_refl _ | (rcases h1 with rfl | rfl <;> simp [hma, hmc])
  · refine hent i j w _ (fun _ => ?_) (Or.inr (hac w hw))
    unfold req
    rw [if_pos hw, if_pos ho]
theorem coord_nsmul_scaledMatrixUnit {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (k : ℕ) {b c : ℕ} {θ : Fin b → Fin c → F}
    (h0 : ∀ i j, θ i j ≠ 0) (s : ℕ) (u : Fin (b * c * Module.finrank ℚ F)) :
    ccW p k θ (s • scaledMatrixUnit θ u) = (s : ZMod (p ^ k)) • Pi.single u 1 := by
  funext u'
  have hval : (s • scaledMatrixUnit θ u) (idx b c _ u').1.1 (idx b c _ u').1.2 / θ (idx b c _ u').1.1 (idx b c _ u').1.2 =
      if (idx b c _ u').1 = (idx b c _ u).1 then (s : ℚ) • bZ F (idx b c _ u).2 else 0 := by
    simp only [scaledMatrixUnit, Matrix.smul_apply, Matrix.of_apply]
    split_ifs with h1
    · rw [nsmul_eq_mul, Rat.smul_def, ← mul_assoc, mul_div_assoc, div_self (h0 _ _), mul_one]; simp
    · simp
  have hs : WeightedShifting.LatticeCoordReductionModPrimePower.red p k (s : ℚ) = (s : ZMod (p ^ k)) := by
    have := WeightedShifting.LatticeCoordReductionModPrimePower.red_int p k (s : ℤ); push_cast at this; exact this
  simp only [ccW]
  rw [hval]
  by_cases h : u' = u
  · subst h
    simp [map_smul, hs]
  · have hne : idx b c _ u' ≠ idx b c _ u := fun e => h ((idx b c _).injective e)
    rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
    split_ifs with h1
    · have hr : (idx b c _ u).2 ≠ (idx b c _ u').2 := fun e => hne (Prod.ext h1 e.symm)
      simp [map_smul, hr, WeightedShifting.LatticeCoordReductionModPrimePower.red]
    · simp [WeightedShifting.LatticeCoordReductionModPrimePower.red]
end MatrixUnitCoordinates
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
theorem thEx_holds : IntegerRingLatticeBasis.ThEx := by
  intro F _ _ p _ a b c o ha hc
  choose θ hθ0 hθs hθn using fun (i : Fin b) (j : Fin c) =>
    PrescribedValuation.exists_elem p a ha (fun w => IntegerRingLatticeBasis.req a o (fun _ => 0) w i j)
  refine ⟨θ, fun i j => ⟨hθ0 i j, hθs i j, hθn i j⟩, fun m hma hmc => ?_⟩
  obtain ⟨t, ht0, hts, htn⟩ := PrescribedValuation.exists_elem p a ha (fun w => if w = a ∨ w = cP a then 0 else m w)
  refine ⟨t, fun i j => ⟨mul_ne_zero ht0 (hθ0 i j), fun w => ?_, fun w hw => ?_⟩⟩
  · simpa using UnipotentCoordinateMap.valuationBound_mul w (hts w) (hθs i j w)
  · have hc' : ∀ z : F, AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) z) = ((AutomorphicRepresentationsGL.ev w).comp (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) z :=
      fun _ => rfl
    rw [hc' (t * θ i j), map_mul, norm_mul, ← hc', ← hc', htn w hw, hθn i j w hw, ← pow_add]
    congr 1
    unfold IntegerRingLatticeBasis.req
    by_cases h : w = a ∨ w = cP a
    · rw [if_pos h, if_pos h, if_pos h, zero_add]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
theorem latC_holds : IntegerRingLatticeBasis.IntermediateLatticeBasisImage := by
  intro F _ _ p _ a b c k o m θ ha hk hθ hma hmc L s hs hL hsL
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_left] at hs; exact (Fact.out : p.Prime).ne_one hs
  have hLz : ∀ X ∈ L, WeightedShifting.RationalLatticeCoordinates.IsIntegralSmallAtP p m X := fun X hX =>
    (WeightedShifting.LatticeMembershipCriterion.mem_lattice_iff_isIntegralSmallAtP p m X).1 (fun i j => ⟨(hL X hX).1 i j, ((hL X hX).2 i j).1⟩)
  have hsLz : ∀ X, WeightedShifting.RationalLatticeCoordinates.IsIntegralSmallAtP p m X → (s * p) • X ∈ L := fun X hX => by
    rw [mul_smul]; exact hsL _ (UnipotentCoordinateMap.l0_psmul ha ((WeightedShifting.LatticeMembershipCriterion.mem_lattice_iff_isIntegralSmallAtP p m X).2 hX))
  have hsp0 : s * p ≠ 0 := mul_ne_zero hs0 (Fact.out : p.Prime).ne_zero
  set n := b * c * Module.finrank ℚ F
  set bL := (WeightedShifting.IntegralLatticeRank.bLz p m L hLz).2.reindex (finCongr (WeightedShifting.IntegralLatticeRank.rank_eq p m L hLz (s * p) hsLz hsp0))
  set e : (Fin n → ℤ) ≃+ L := bL.equivFun.symm.toAddEquiv
  have he : ∀ i, e (Pi.single i 1) = bL i := fun i => by
    simp [e, Module.Basis.equivFun_symm_apply, Pi.single_apply]
  set C := UnipotentCoordinateMap.coordL p k hθ L hL
  set V : Fin n → Fin n → ZMod (p ^ k) := fun i => C (bL i)
  set T := (Pi.basisFun (ZMod (p ^ k)) (Fin n)).constr (ZMod (p ^ k)) V
  have hT : ∀ w : Fin n → ℤ, T (fun i => (w i : ZMod (p ^ k))) = C (e w) := by
    intro w
    rw [Module.Basis.constr_apply_fintype]
    simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, V]
    change _ = C (bL.equivFun.symm w)
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun (ZMod (p ^ k)) (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    set X : L := ⟨s • MatrixUnitCoordinates.scaledMatrixUnit θ j, hsL _ (MatrixUnitCoordinates.scaledMatrixUnit_mem_lattice hθ ha hma hmc j)⟩
    refine ⟨((s : ZMod (p ^ k))⁻¹) • fun i => ((e.symm X i : ℤ) : ZMod (p ^ k)), ?_⟩
    rw [map_smul, hT, AddEquiv.apply_symm_apply]
    change (s : ZMod (p ^ k))⁻¹ • IntegerRingLatticeBasis.ccW p k θ (s • MatrixUnitCoordinates.scaledMatrixUnit θ j) = _
    rw [MatrixUnitCoordinates.coord_nsmul_scaledMatrixUnit p k (fun i j => (hθ i j).1), smul_smul]
    have hu : (s : ZMod (p ^ k))⁻¹ * (s : ZMod (p ^ k)) = 1 := by
      rw [mul_comm]; exact WeightedShifting.LatticeCoordReductionModPrimePower.unit_mul p k hs
    rw [hu, one_smul]
    funext u
    simp [Pi.single_apply]
  have hinj : Function.Injective T := OrzechProperty.injective_of_surjective_endomorphism T hsurj
  refine ⟨e, (Pi.basisFun (ZMod (p ^ k)) (Fin n)).map (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩), fun i => ?_⟩
  rw [Module.Basis.map_apply]
  change T ((Pi.basisFun (ZMod (p ^ k)) (Fin n)) i) = _
  rw [Module.Basis.constr_basis, he]
  rfl
end NonPolarizableAndCovers.J
end
end
