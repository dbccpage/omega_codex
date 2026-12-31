import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField

noncomputable section

open NumberField IsDedekindDomain Filter Real Finset

namespace FontaineMazurTheory.Automorphy.Poles

variable {K : Type} [Field K] [NumberField K] {v : Place K} {N M p : ℕ} {ι κ : Type}

def under (v : Place K) : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

theorem divides_iff : Divides v N ↔ under v ∣ N := by
  rw [under, ← ringChar.spec, Divides, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

theorem exists_q_eq (v : Place K) : ∃ f > 0, (under v).Prime ∧ RamanujanSelberg.q v = (under v : ℝ) ^ f := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨f, prime, eq⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))
  refine ⟨f, f.2, prime, ?_⟩
  rw [RamanujanSelberg.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, eq, Nat.cast_pow]; rfl

def inertia (v : Place K) : ℕ := (exists_q_eq v).choose

theorem inertia_pos (v : Place K) : 0 < inertia v := (exists_q_eq v).choose_spec.1

theorem under_prime (v : Place K) : (under v).Prime := (exists_q_eq v).choose_spec.2.1

theorem q_eq (v : Place K) : RamanujanSelberg.q v = (under v : ℝ) ^ inertia v := (exists_q_eq v).choose_spec.2.2

theorem two_le_q (v : Place K) : 2 ≤ RamanujanSelberg.q v := by
  rw [q_eq]; exact_mod_cast (under_prime v).two_le.trans (Nat.le_self_pow (inertia_pos v).ne' _)

theorem q_pos (v : Place K) : 0 < RamanujanSelberg.q v := two_pos.trans_le (two_le_q v)

theorem half_le_log {x : ℝ} (h : 2 ≤ x) : 1 / 2 ≤ log x := by linarith [log_le_log two_pos h, log_two_gt_d9]

theorem log_q_pos (v : Place K) : 0 < log (RamanujanSelberg.q v) := one_half_pos.trans_le (half_le_log (two_le_q v))

theorem q_rpow (v : Place K) (s : ℝ) : RamanujanSelberg.q v ^ s = exp (s * log (RamanujanSelberg.q v)) := by
  rw [rpow_def_of_pos (q_pos v), mul_comm]

theorem summable_q {σ : ℝ} (h : 1 < σ) : Summable fun v : Place K => RamanujanSelberg.q v ^ (-σ) := SymplecticTransfer.summable_residueCard_rpow_neg₂ h

instance : Countable (Place K) := Set.countable_univ_iff.1 <|
  (summable_q one_lt_two).countable_support.mono fun v _ => (rpow_pos_of_pos (q_pos v) _).ne'

theorem divides_mul : Divides v (N * M) ↔ Divides v N ∨ Divides v M := by
  simp only [divides_iff, (under_prime v).dvd_mul]

theorem divides_pow {e : ℕ} (he : 0 < e) : Divides v (N ^ e) ↔ Divides v N := by
  simp only [divides_iff, (under_prime v).prime.dvd_pow_iff_dvd he.ne']

theorem finite_divides (h : 0 < N) : {v : Place K | Divides v N}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 K)}) (by simp [h.ne'])).subset fun _ => Ideal.dvd_span_singleton.2

variable (K) in
def above (N : ℕ) : Finset (Place K) := if h : 0 < N then (finite_divides h).toFinset else ∅

theorem mem_above (h : 0 < N) : v ∈ above K N ↔ Divides v N := by simp [above, h]

theorem mem_above_prime (hp : p.Prime) : v ∈ above K p ↔ under v = p := by
  rw [mem_above hp.pos, divides_iff, Nat.prime_dvd_prime_iff_eq (under_prime v) hp]

theorem mem_above_under (v : Place K) : v ∈ above K (under v) := (mem_above_prime (under_prime v)).2 rfl

theorem log_q_eq (hp : p.Prime) (h : v ∈ above K p) : log (RamanujanSelberg.q v) = inertia v * log p := by
  rw [q_eq, (mem_above_prime hp).1 h, log_pow]

theorem not_divides (hp : p.Prime) (hN : ¬p ∣ N) (h : v ∈ above K p) : ¬Divides v N := by
  rwa [divides_iff, (mem_above_prime hp).1 h]

theorem absNorm_span (N : ℕ) : Ideal.absNorm (Ideal.span {(N : 𝓞 K)}) = N ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

variable (K) in
theorem above_nonempty (hp : p.Prime) : (above K p).Nonempty := by
  obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) fun h => by
    simpa [h, hp.ne_one, Module.finrank_pos.ne'] using (absNorm_span (K := K) p).symm
  have mem := le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, max.isPrime, fun h => by simp [h, hp.ne_zero] at mem⟩, (mem_above hp.pos).2 mem⟩

variable (K) in
theorem sum_log_above (h : 0 < N) : ∑ v ∈ above K N, log (RamanujanSelberg.q v) ≤ Module.finrank ℚ K * log N := by
  have dvd : ∏ v ∈ above K N, v.asIdeal ∣ Ideal.span {(N : 𝓞 K)} := prod_dvd_of_coprime
    (fun v _ w _ ne => Ideal.isCoprime_of_isMaximal (mt HeightOneSpectrum.ext ne))
    fun v hv => Ideal.dvd_span_singleton.2 ((mem_above h).1 hv)
  have := map_dvd Ideal.absNorm dvd
  rw [absNorm_span, map_prod] at this
  rw [← log_prod fun v _ => (q_pos v).ne', ← log_pow]
  exact log_le_log (prod_pos fun v _ => q_pos v) (by unfold RamanujanSelberg.q; exact_mod_cast Nat.le_of_dvd (by positivity) this)

variable (K) in
theorem card_above (h : 0 < N) : #(above K N) ≤ 2 * (Module.finrank ℚ K * log N) := by
  have := (card_nsmul_le_sum _ _ _ fun v _ => half_le_log (two_le_q v)).trans (sum_log_above K h)
  rw [nsmul_eq_mul] at this; linarith

variable (K) in
theorem card_above_prime (hp : p.Prime) : #(above K p) ≤ Module.finrank ℚ K := by
  have pos : 0 < log p := log_pos (mod_cast hp.one_lt)
  have := (card_nsmul_le_sum _ _ (log p) fun v hv => by
    rw [log_q_eq hp hv]; exact le_mul_of_one_le_left pos.le (mod_cast inertia_pos v)).trans (sum_log_above K hp.pos)
  rw [nsmul_eq_mul] at this
  exact_mod_cast le_of_mul_le_mul_right this pos

theorem tendsto_under : Tendsto (under (K := K)) cofinite atTop := tendsto_atTop.2 fun n =>
  (finite_divides n.factorial_pos).subset fun v hv => divides_iff.2 (Nat.dvd_factorial (under_prime v).pos (le_of_not_ge hv))

instance : Infinite (Place K) := ⟨fun _ => Nat.infinite_setOf_prime ((Set.finite_range (under (K := K))).subset
  fun _ hp => (above_nonempty K hp).imp fun _ => (mem_above_prime hp).1)⟩

theorem eventually_of_cofinite {P : Place K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ N in divisible, ∀ v, ¬Divides v N → P v :=
  ((eventually_all_finite h).2 fun v _ => eventually_dvd (under_prime v).pos).mono fun _ k v =>
    not_imp_comm.1 fun hv => divides_iff.2 (k v hv)

theorem tensor_off (a : Place K → ι → ℂ) (b : Place K → κ → ℂ) : tensor (off N a) b = off N (tensor a b) := by
  ext v i; by_cases h : Divides v N <;> simp [tensor, off, h]

theorem off_mul (a : Place K → ι → ℂ) : off (N * M) a = off M (off N a) := by
  ext v i; by_cases h : Divides v N <;> by_cases k : Divides v M <;> simp [off, divides_mul, h, k]

theorem off_pow {e : ℕ} (he : 0 < e) (a : Place K → ι → ℂ) : off (N ^ e) a = off N a := by
  ext v i; by_cases h : Divides v N <;> simp [off, divides_pow he, h]

theorem off_pow_mul {e : ℕ} (he : 0 < e) (a : Place K → ι → ℂ) : off (N ^ e * M) a = off (N * M) a := by
  rw [off_mul, off_mul, off_pow he]

end FontaineMazurTheory.Automorphy.Poles
