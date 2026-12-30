import Gln.Motives.AbelianVarieties.Shtukas.Galois.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.PrimeIntervalSum
import Gln.Motives.AbelianVarieties.Comparison.Chebotarev.Defs

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Galois
open MeasureTheory Real Finset
open AbelianMotives (logPrime pWeight)

section Finite
variable {G : Type} [Group G] [Fintype G]

theorem haar_preimage {r : GalQ →* G} (surj : Function.Surjective r) (o : IsOpen (r.ker : Set GalQ)) (B : Finset G) :
    haar.real (r ⁻¹' B) = B.card / Fintype.card G := by
  have e (g : GalQ) : r ⁻¹' {r g} = (g⁻¹ * ·) ⁻¹' r.ker := by ext k; simp [inv_mul_eq_one, eq_comm (a := r g)]
  rw [← sum_measureReal_preimage_singleton B (surj.forall.2 fun g _ => by
    rw [e]; exact measurable_const_mul _ o.measurableSet), div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl (surj.forall.2 fun g _ => ?_)
  rw [e, Measure.real, measure_preimage_mul, ← Measure.real, haar_subgroup o, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 surj, Subgroup.card_top, Nat.card_eq_fintype_card]

theorem sum_class [DecidableEq G] {w : G → ℝ} {F : G} (one : ∑ τ, w τ = 1) (supp : ∀ τ, w τ ≠ 0 → IsConj F τ)
    (inv : ∀ τ τ', IsConj τ τ' → w τ = w τ') (A : Finset G) :
    ∑ τ ∈ A, w τ = #{g | g * F * g⁻¹ ∈ A} / Fintype.card G := by
  rw [eq_div_iff (by positivity)]
  calc _ = ∑ g : G, ∑ τ, w τ * if g * τ * g⁻¹ ∈ A then 1 else 0 := by
        rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
        refine sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_equiv (MulAut.conj g).toEquiv _ (fun τ => w τ * if τ ∈ A then 1 else 0)
          fun τ => by rw [inv τ _ (isConj_iff.2 ⟨g, rfl⟩)]; rfl]
        simp
    _ = ∑ τ, w τ * #{g | g * F * g⁻¹ ∈ A} := by
        rw [sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        by_cases z : w τ = 0
        · simp [z]
        obtain ⟨k, rfl⟩ := isConj_iff.1 (supp τ z)
        rw [← mul_sum, ← sum_boole]
        exact congrArg _ (Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => by simp [mul_assoc])
    _ = _ := by rw [← sum_mul, one, one_mul]

end Finite

theorem log_index_normalCore {Γ : Type} [Group Γ] (H : Subgroup Γ) [H.FiniteIndex] :
    log H.normalCore.index ≤ (H.index : ℝ) ^ 2 := by
  have : H.normalCore.index ≤ H.index ^ H.index := by
    rw [H.normalCore_eq_ker, Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le_pow _))
  refine (log_le_log (y := (H.index : ℝ) ^ H.index) (Nat.cast_pos.2 (Nat.pos_of_ne_zero
    Subgroup.FiniteIndex.index_ne_zero)) (mod_cast this)).trans ?_
  rw [log_pow, sq]
  gcongr
  exact log_le_self (by positivity)

def primes (S : Finset ℕ) : Finset Nat.Primes := S.subtype Nat.Prime

theorem mem_primes {S : Finset ℕ} {p : Nat.Primes} : p ∈ primes S ↔ p.val ∈ S := mem_subtype

theorem sum_primes_le (S : Finset ℕ) : ∑ p ∈ primes S, logPrime p ≤ logSum S :=
  (sum_subtype_eq_sum_filter fun p : ℕ => log p).trans_le
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => log_natCast_nonneg _)

theorem sum_window (S : Finset ℕ) (x : ℝ) (f : ℕ → ℝ) : ∑ p ∈ window S x, f p = ∑ p ∈ primes (window S x), f p.val :=
  (sum_subtype_of_mem f fun _ h => (mem_window.1 h).1).symm

theorem mem_primes_window {S : Finset ℕ} {a : ℝ} {p : Nat.Primes} :
    p ∈ primes (window S (exp a)) ↔ p ∉ primes S ∧ a ≤ logPrime p ∧ logPrime p ≤ a + 1 / 2 := by
  have : (0 : ℝ) < p.val := Nat.cast_pos.2 p.2.pos
  rw [mem_primes, mem_primes, mem_window, and_iff_right p.2, logPrime, le_log_iff_exp_le this,
    log_le_iff_le_exp this, exp_add, mul_comm]

theorem chebotarev_of (sq : AbelianMotives.ModelBaseHypothesis.WindowBounds) : Chebotarev := by
  classical
  obtain ⟨C₁, -, sq⟩ := sq
  obtain ⟨C₂, C0, pnt⟩ := sum_pWeight
  have := abs_nonneg C₁
  refine ⟨(C₂ + 61) * (2 * (|C₁| + 1)), by nlinarith, fun H S A ε x o unr inv ε0 ε1 hx => ?_⟩
  have := finiteIndex_of_isOpen o
  have m1 : (1 : ℝ) ≤ H.index := Nat.one_le_cast.2 (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have S0 := logSum_nonneg S
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (|C₁| + 1) * (H.index : ℝ) ^ 2 * (1 + logSum S) := ⟨_, rfl⟩
  have m2 : 1 ≤ (H.index : ℝ) ^ 2 := one_le_pow₀ m1
  have RL : 1 + logSum S ≤ L := by rw [hL]; exact le_mul_of_one_le_left (by linarith) (by nlinarith)
  have L1 : 1 ≤ L := by linarith
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, (C₂ + 61) * (L * δ) = ε := ⟨ε / ((C₂ + 61) * L), by positivity, by field_simp⟩
  have δL : δ ≤ L * δ := le_mul_of_one_le_left δ0.le L1
  have δ1 : δ ≤ 1 / 4 := by nlinarith
  have big : (H.index : ℝ) ^ 2 ≤ δ ^ 5 * x := by
    have e : (C₂ + 61) * (2 * (|C₁| + 1)) * H.index * (1 + logSum S) / ε * H.index * δ = 1 := by
      rw [← hδ, hL]; field_simp
    have l : 1 * H.index * 1 / 1 ≤ (C₂ + 61) * (2 * (|C₁| + 1)) * H.index * (1 + logSum S) / ε := by
      gcongr <;> nlinarith
    generalize (C₂ + 61) * (2 * (|C₁| + 1)) * H.index * (1 + logSum S) / ε = y at *
    simp only [one_mul, mul_one, div_one] at l
    have y1 := m1.trans l
    calc _ = (y * H.index * δ) ^ 5 * H.index * H.index := by rw [e]; ring
      _ ≤ (y * y * δ) ^ 5 * y * y := by gcongr
      _ = δ ^ 5 * y ^ 12 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨a, rfl⟩ : ∃ a, exp a = x := ⟨_, exp_log (lt_of_lt_of_le (by positivity) hx)⟩
  clear hx
  have small : exp (-a / 5) ≤ δ := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) δ0.le (le_of_mul_le_mul_right ?_ (exp_pos a))
    rw [← exp_nat_mul, ← exp_add, show (5 : ℕ) * (-a / 5) + a = 0 by ring, exp_zero]
    exact m2.trans big
  have x32 : 32 ≤ exp a := by
    have : δ ^ 5 * exp a ≤ (1 / 2) ^ 5 * exp a := by gcongr; linarith
    linarith
  have a0 : 0 ≤ a := one_le_exp_iff.1 (by linarith)
  set T := primes (window S (exp a)) with hT
  have total := abs_le.1 (pnt a (a + 1 / 2) T (primes S) a0 (by linarith) (by linarith)
    (fun p hp => (mem_primes_window.1 hp).2) fun p hp l r => mem_primes_window.2 ⟨hp, l.le, r.le⟩)
  have err : (∑ p ∈ primes S, logPrime p) * exp (-a) ≤ L * δ :=
    mul_le_mul (by linarith [sum_primes_le S]) ((exp_le_exp.2 (by linarith)).trans small) (exp_pos _).le (by linarith)
  obtain ⟨G, _, _, r, w, surj, ker, sum, supp, conj, up⟩ := sq S H.normalCore (isOpen_normalCore o) fun p hp pr σ hσ => by
      obtain ⟨v, e, h⟩ := (AlgebraicPrime.isInertia_iff pr).1 hσ
      exact unr.normalCore v (e ▸ hp) σ h
  have ok : IsOpen (r.ker : Set GalQ) := ker ▸ isOpen_normalCore o
  have good (p) (hp : p ∈ T) : p.val ∉ S := mt mem_primes.2 (mem_primes_window.1 hp).1
  replace up := up L L1 (by
    have l0 := log_natCast_nonneg H.normalCore.index
    calc C₁ * (1 + log H.normalCore.index + logSum S) ≤ (|C₁| + 1) * (2 * (H.index : ℝ) ^ 2 * (1 + logSum S)) :=
          mul_le_mul (by linarith [le_abs_self C₁])
            (by nlinarith only [log_index_normalCore H, m2, S0]) (by positivity) (by positivity)
      _ = _ := by rw [hL]; ring)
  have down {A : Set GalQ} (inv : ∀ g ∈ A, ∀ k ∈ H, g * k ∈ A) : ∃ B : Finset G, ∀ g, r g ∈ B ↔ g ∈ A := by
    refine ⟨univ.filter fun τ => ∃ g ∈ A, r g = τ, fun g => (mem_filter_univ _).trans ⟨?_, fun h => ⟨g, h, rfl⟩⟩⟩
    rintro ⟨k, hk, e⟩
    simpa using inv k hk (k⁻¹ * g) (H.normalCore_le (ker.le (by simp [e])))
  have meas {A : Set GalQ} {B : Finset G} (h : ∀ g, r g ∈ B ↔ g ∈ A) : haar.real A = B.card / Fintype.card G := by
    rw [← haar_preimage surj ok]; exact congrArg _ (Set.ext fun g => (h g).symm)
  obtain ⟨B, hB⟩ := down inv
  obtain ⟨D, hD⟩ := down (A := H) fun _ a _ b => H.mul_mem a b
  have BD : ∀ τ σ, σ ∈ D → (τ * σ ∈ B ↔ τ ∈ B) := surj.forall₂.2 fun g k h => by
    rw [← map_mul, hB, hB, mul_mem_eq inv g k ((hD k).1 h)]
  have upper (B : Finset G) (h : ∀ τ ∈ B, ∀ σ ∈ D, τ * σ ∈ B) :
      ∑ p ∈ T, pWeight p * ∑ τ ∈ B, w p τ ≤ B.card / Fintype.card G / 2 + 60 * (L * δ) := by
    have half (u) (hu : a ≤ u) : ∀ s : Finset Nat.Primes, (∀ p ∈ s, p.val ∉ S ∧ u ≤ logPrime p ∧ logPrime p ≤ u + 1 / 4) →
        ∑ p ∈ s, pWeight p * ∑ τ ∈ B, w p τ ≤ B.card / Fintype.card G / 4 + 30 * (L * δ) := up B D h u δ δ0 δ1 (by
      rw [← meas hD, haar_subgroup o, inv_pow, mul_assoc, one_le_inv_mul₀ (by linarith)]
      exact big.trans (by gcongr))
    have h1 := half a le_rfl {p ∈ T | logPrime p ≤ a + 1 / 4} fun p hp => by
      rw [mem_filter] at hp
      exact ⟨good p hp.1, (mem_primes_window.1 hp.1).2.1, hp.2⟩
    have h2 := half (a + 1 / 4) (by linarith) {p ∈ T | ¬ logPrime p ≤ a + 1 / 4} fun p hp => by
      rw [mem_filter] at hp
      exact ⟨good p hp.1, (not_le.1 hp.2).le, by linarith [(mem_primes_window.1 hp.1).2.2]⟩
    rw [← sum_filter_add_sum_filter_not T fun p => logPrime p ≤ a + 1 / 4]
    linarith
  have u1 := upper B fun τ a σ b => (BD τ σ b).2 a
  have u2 := upper Bᶜ fun τ a σ b => by rwa [mem_compl, BD τ σ b, ← mem_compl]
  have add : ∑ p ∈ T, pWeight p * ∑ τ ∈ B, w p τ + ∑ p ∈ T, pWeight p * ∑ τ ∈ Bᶜ, w p τ = ∑ p ∈ T, pWeight p := by
    simp only [← sum_add_distrib, ← mul_add, sum_add_sum_compl, sum, mul_one]
  have one : (B.card / Fintype.card G + Bᶜ.card / Fintype.card G : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, card_add_card_compl, div_self (by positivity)]
  have eq : ∑ p ∈ window S (exp a), log p / p * frobShare A p = ∑ p ∈ T, pWeight p * ∑ τ ∈ B, w p τ := by
    rw [sum_window]
    refine sum_congr rfl fun p hp => congrArg (pWeight p * ·) ?_
    have out := good p hp
    obtain ⟨v, e⟩ : ∃ v : AlgebraicPrime, v.p = p.val := ⟨_, AlgebraicPrime.base_p (.inr p.2)⟩
    have F := AlgebraicPrime.isFrob_frob (v := v) (e ▸ p.2)
    rw [sum_class (sum p) (fun τ => supp p out _ τ (e ▸ F.isFrobenius)) (conj p out), frobShare, ← e,
      Measure.real, unr.volume_frob o inv (e ▸ out) F]
    exact meas fun g => by simp [← hB]
  have := mul_le_mul_of_nonneg_left (small.trans δL) C0.le
  have := mul_nonneg C0.le (δ0.le.trans δL)
  rw [eq, meas hB, abs_le]
  constructor <;> linarith

end ShtukaTheory.Galois
