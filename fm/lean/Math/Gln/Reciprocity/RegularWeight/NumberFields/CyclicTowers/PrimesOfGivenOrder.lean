import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Nth
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
section

open Polynomial

namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicPrimeOrder

theorem cyc_root {K e p : ℕ} [Fact e.Prime] (h : (e : ℤ) ∣ (cyclotomic K ℤ).eval (p : ℤ)) :
    (cyclotomic K (ZMod e)).IsRoot (p : ZMod e) := by
  have h0 : (((cyclotomic K ℤ).eval (p : ℤ) : ℤ) : ZMod e) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  rw [IsRoot.def, ← map_cyclotomic_int K (ZMod e), eval_map]
  have hp : (p : ZMod e) = Int.castRingHom (ZMod e) (p : ℤ) := by simp
  rw [hp, eval₂_hom]
  simpa using h0

theorem ord_cyc {p D t : ℕ} (hp : p.Prime) (hD : 0 < D) (ht : t.Prime) (hlt : p ^ D < t) :
    ∃ e : ℕ, e.Prime ∧ orderOf (p : ZMod e) = t * D := by
  have hK : 1 < t * D := lt_of_lt_of_le ht.one_lt (Nat.le_mul_of_pos_right t hD)
  have hv := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hK (q := p) hp.one_lt.ne'
  have h1 : 1 ≤ (p - 1) ^ Nat.totient (t * D) := Nat.one_le_pow _ _ (by have := hp.two_le; omega)
  set v := ((cyclotomic (t * D) ℤ).eval (p : ℤ)).natAbs with hvdef
  have hv1 : v ≠ 1 := by omega
  set e := v.minFac
  have he : e.Prime := Nat.minFac_prime hv1
  haveI := Fact.mk he
  have hdvd : (e : ℤ) ∣ (cyclotomic (t * D) ℤ).eval (p : ℤ) := Int.natCast_dvd.2 (Nat.minFac_dvd v)
  have hroot := cyc_root hdvd
  obtain ⟨a, m, hm, hKm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : t * D ≠ 0) e he.ne_one
  haveI : NeZero (m : ZMod e) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  rw [hKm] at hroot
  have hprim := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have hord : orderOf (p : ZMod e) = m := hprim.eq_orderOf.symm
  have m0 : m ≠ 0 := by rintro rfl; simp at hKm; omega
  have hp0 : (p : ZMod e) ≠ 0 := fun h => by
    rw [h] at hprim
    exact m0 (by simpa using hprim.eq_orderOf)
  have hme : m ∣ e - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have hDt : D < t := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) hlt.le
  refine ⟨e, he, ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [hord, hKm]; simp
  exfalso
  have me : m ≤ e - 1 := Nat.le_of_dvd (by have := he.two_le; omega) hme
  by_cases het : e = t
  ·
    have hmD : m ∣ D := by
      have : t * D = t * (t ^ (a - 1) * m) := by
        rw [hKm, het, ← mul_assoc, ← pow_succ']; congr 2; omega
      exact Dvd.intro_left _ (Nat.eq_of_mul_eq_mul_left ht.pos this).symm
    have hpow : (p : ZMod e) ^ D = 1 := orderOf_dvd_iff_pow_eq_one.1 (hord ▸ hmD)
    have hpd : 1 ≤ p ^ D := Nat.one_le_pow _ _ hp.pos
    have : ((p ^ D - 1 : ℕ) : ZMod e) = 0 := by
      rw [Nat.cast_sub hpd]; push_cast; rw [hpow, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at this
    have hpD2 : 2 ≤ p ^ D := le_trans hp.two_le (Nat.le_self_pow hD.ne' p)
    have := Nat.le_of_dvd (by omega) this
    omega
  · have heD : e ∣ D := by
      have : e ∣ t * D := hKm ▸ Dvd.dvd.mul_right (dvd_pow_self e ha.ne') m
      rcases (Nat.Prime.dvd_mul he).1 this with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq he ht).1 h) het
      · exact h
    have htm : t ∣ m := by
      have : t ∣ e ^ a * m := hKm ▸ Dvd.intro D rfl
      rcases (Nat.Prime.dvd_mul ht).1 this with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq ht he).1 (ht.dvd_of_dvd_pow h)).symm het
      · exact h
    have := Nat.le_of_dvd hD heD
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) htm
    omega

theorem tseq (n W : ℕ) (hn : n ≠ 0) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ s, (t s).Prime ∧ W < t s ∧ t s ≡ 1 [MOD n] := by
  set S : Set ℕ := {q | q.Prime ∧ W < q ∧ q ≡ 1 [MOD n]}
  have hS : S.Infinite := Set.infinite_of_forall_exists_gt fun a => by
    obtain ⟨q, hq, hlt, hm⟩ := Nat.exists_prime_gt_modEq_one (max a W) hn
    exact ⟨q, ⟨hq, lt_of_le_of_lt (le_max_right _ _) hlt, hm⟩, lt_of_le_of_lt (le_max_left _ _) hlt⟩
  exact ⟨Nat.nth S, Nat.nth_strictMono hS, fun s => Nat.nth_mem_of_infinite hS s⟩

end DeRhamReciprocity.MonodromyResidualImage.CyclotomicPrimeOrder
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.SquarefreePrimeProduct

variable {P : Finset ℕ}

theorem dvd_prod_self_of_mem {q : ℕ} (hq : q ∈ P) : q ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem (fun r => r) hq

theorem primeDvd (hP : ∀ q ∈ P, q.Prime) {e : ℕ} (he : e.Prime) (h : e ∣ ∏ r ∈ P, r) : e ∈ P := by
  obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff he.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq he (hP q hq)).1 hd]

theorem N_ne (hP : ∀ q ∈ P, q.Prime) : ∏ r ∈ P, r ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hP q hq).ne_zero

theorem lgP (hP : ∀ q ∈ P, q.Prime) (x y : ZMod (∏ r ∈ P, r))
    (h : ∀ q (hq : q ∈ P), ZMod.castHom (dvd_prod_self_of_mem hq) (ZMod q) x = ZMod.castHom (dvd_prod_self_of_mem hq) (ZMod q) y) : x = y := by
  haveI : NeZero (∏ r ∈ P, r) := ⟨N_ne hP⟩
  rw [← sub_eq_zero]
  have hz : ∀ q ∈ P, q ∣ (x - y).val := fun q hq => by
    have := h q hq
    rw [← sub_eq_zero, ← map_sub, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at this
    exact this
  have : ∏ r ∈ P, r ∣ (x - y).val := Finset.prod_primes_dvd _ (fun q hq => (hP q hq).prime) hz
  rw [← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt _)

theorem isUnit_zmod_prod_primes_of_cast_ne_zero (hP : ∀ q ∈ P, q.Prime) (x : ZMod (∏ r ∈ P, r))
    (h : ∀ q (hq : q ∈ P), ZMod.castHom (dvd_prod_self_of_mem hq) (ZMod q) x ≠ 0) : IsUnit x := by
  haveI : NeZero (∏ r ∈ P, r) := ⟨N_ne hP⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.prod_right fun q hq => ?_
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hP q hq)).2 fun hd => h q hq ?_)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact hd

theorem squarefree_prod_of_prime (hP : ∀ q ∈ P, q.Prime) : Squarefree (∏ r ∈ P, r) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun q hq r hr hqr => ?_) fun q hq => (hP q hq).squarefree
  simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hP q hq) (hP r hr)).2 hqr

theorem odd_prod_primes_of_ne_two (hP : ∀ q ∈ P, q.Prime) (h2 : ∀ q ∈ P, q ≠ 2) : Odd (∏ r ∈ P, r) :=
  Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun q hq => (hP q hq).odd_of_ne_two (h2 q hq)

theorem coprime_prod_primes_of_not_dvd (hP : ∀ q ∈ P, q.Prime) {m : ℕ} (h : ∀ q ∈ P, ¬ q ∣ m) : Nat.Coprime m (∏ r ∈ P, r) :=
  Nat.Coprime.prod_right fun q hq => ((Nat.Prime.coprime_iff_not_dvd (hP q hq)).2 (h q hq)).symm

variable {N : ℕ}
theorem dvd_of_eq_prod_of_mem (hN : N = ∏ r ∈ P, r) {q : ℕ} (hq : q ∈ P) : q ∣ N := hN ▸ dvd_prod_self_of_mem hq
theorem primeDvd' (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) {e : ℕ} (he : e.Prime) (h : e ∣ N) : e ∈ P :=
  primeDvd hP he (hN ▸ h)
theorem N_ne' (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) : N ≠ 0 := hN ▸ N_ne hP
theorem zmod_ext_of_eq_prod_primes (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) (x y : ZMod N)
    (h : ∀ q (hq : q ∈ P), ZMod.castHom (dvd_of_eq_prod_of_mem hN hq) (ZMod q) x = ZMod.castHom (dvd_of_eq_prod_of_mem hN hq) (ZMod q) y) : x = y := by
  subst hN; exact lgP hP x y h
theorem isUnit_zmod_of_eq_prod_primes (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) (x : ZMod N)
    (h : ∀ q (hq : q ∈ P), ZMod.castHom (dvd_of_eq_prod_of_mem hN hq) (ZMod q) x ≠ 0) : IsUnit x := by
  subst hN; exact isUnit_zmod_prod_primes_of_cast_ne_zero hP x h
theorem squarefree_of_eq_prod_primes (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) : Squarefree N := hN ▸ squarefree_prod_of_prime hP
theorem odd_of_eq_prod_primes (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) (h2 : ∀ q ∈ P, q ≠ 2) : Odd N := hN ▸ odd_prod_primes_of_ne_two hP h2
theorem coprime_of_eq_prod_primes (hN : N = ∏ r ∈ P, r) (hP : ∀ q ∈ P, q.Prime) {m : ℕ} (h : ∀ q ∈ P, ¬ q ∣ m) : Nat.Coprime m N :=
  hN ▸ coprime_prod_primes_of_not_dvd hP h

theorem orderOf_dvd_two_mul_of_pow_eq_neg_one {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) {x : ZMod q} {y : ℕ} (h : x ^ y = -1) :
    orderOf x ∣ 2 * y ∧ ¬ orderOf x ∣ y := by
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)⟩
  refine ⟨orderOf_dvd_of_pow_eq_one (by rw [pow_mul', h]; simp), fun hd => ?_⟩
  have := orderOf_dvd_iff_pow_eq_one.1 hd
  rw [h] at this
  exact ZMod.neg_one_ne_one this

end DeRhamReciprocity.MonodromyResidualImage.SquarefreePrimeProduct
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.PrimeOrderIndexing

def DivisorIndexFinset (n : ℕ) : Finset ℕ := insert 0 (insert 1 (n.divisors.erase 1))
def PrescribedOrderFactor (n φ s : ℕ) : ℕ := if s = 0 then n else if s = 1 then n * φ else s
def CongruenceExponent (n φ : ℕ) (t : ℕ → ℕ) (s : ℕ) : ℕ := if s = 0 then 2 * t s else if s = 1 then t s * φ else t s

theorem mem_divisorIndexFinset_iff {n s : ℕ} (hn : n ≠ 0) : s ∈ DivisorIndexFinset n ↔ s = 0 ∨ s = 1 ∨ (s ∣ n ∧ s ≠ 1) := by
  by_cases h1 : s = 1
  · subst h1; simp [DivisorIndexFinset]
  · simp [DivisorIndexFinset, Nat.mem_divisors, hn, h1]

theorem Dd_pos_and_le_mul {n φ s : ℕ} (hn : 3 ≤ n) (hφ : 0 < φ) (hs : s ∈ DivisorIndexFinset n) : 0 < PrescribedOrderFactor n φ s ∧ PrescribedOrderFactor n φ s ≤ n * φ := by
  rcases (mem_divisorIndexFinset_iff (by omega)).1 hs with rfl | rfl | ⟨hd, h1⟩
  · simp only [PrescribedOrderFactor, if_true]; exact ⟨by omega, Nat.le_mul_of_pos_right n hφ⟩
  · simp only [PrescribedOrderFactor, one_ne_zero, if_false, if_true]; exact ⟨Nat.mul_pos (by omega) hφ, le_rfl⟩
  · have h0 : s ≠ 0 := by rintro rfl; simp at hd; omega
    simp only [PrescribedOrderFactor, h0, h1, if_false]
    exact ⟨Nat.pos_of_ne_zero h0, (Nat.le_of_dvd (by omega) hd).trans (Nat.le_mul_of_pos_right n hφ)⟩

theorem K_dvd {n φ s : ℕ} (t : ℕ → ℕ) (hn : 3 ≤ n) (hs : s ∈ DivisorIndexFinset n) : t s * PrescribedOrderFactor n φ s ∣ CongruenceExponent n φ t s * n := by
  rcases (mem_divisorIndexFinset_iff (by omega)).1 hs with rfl | rfl | ⟨hd, h1⟩
  · simp only [PrescribedOrderFactor, CongruenceExponent, if_true]; exact ⟨2, by ring⟩
  · simp only [PrescribedOrderFactor, CongruenceExponent, one_ne_zero, if_false, if_true]; exact ⟨1, by ring⟩
  · have h0 : s ≠ 0 := by rintro rfl; simp at hd; omega
    simp only [PrescribedOrderFactor, CongruenceExponent, h0, h1, if_false]
    exact Nat.mul_dvd_mul_left _ hd

theorem not_mul_dvd_of_mem_index {n φ s : ℕ} (t : ℕ → ℕ) (hn : 3 ≤ n) (hφ : 0 < φ) (ht : 0 < t s) (hs : s ∈ DivisorIndexFinset n) : ¬ t s * PrescribedOrderFactor n φ s ∣ CongruenceExponent n φ t s := by
  rcases (mem_divisorIndexFinset_iff (by omega)).1 hs with rfl | rfl | ⟨hd, h1⟩
  · simp only [PrescribedOrderFactor, CongruenceExponent, if_true]
    intro h
    rw [mul_comm 2] at h
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left ht h)
    omega
  · simp only [PrescribedOrderFactor, CongruenceExponent, one_ne_zero, if_false, if_true]
    intro h
    have h2 := Nat.dvd_of_mul_dvd_mul_left ht h
    have := Nat.le_of_dvd hφ h2
    have : n * φ ≥ 3 * φ := Nat.mul_le_mul_right _ hn
    omega
  · have h0 : s ≠ 0 := by rintro rfl; simp at hd; omega
    simp only [PrescribedOrderFactor, CongruenceExponent, h0, h1, if_false]
    intro h
    have := Nat.dvd_of_mul_dvd_mul_left ht (by simpa using h : t s * s ∣ t s * 1)
    exact h1 (Nat.dvd_one.1 this)

theorem prime_coprime_ite_even_modulus {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hpty : p = 2 ↔ Odd n) :
    Nat.Coprime p (if Even n then 4 * n ^ 2 * (p - 1) else n) := by
  split_ifs with hev
  · have p2 : p ≠ 2 := fun h => (Nat.not_odd_iff_even.2 hev) (hpty.1 h)
    have c4 : Nat.Coprime p 4 := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
      have : p ∣ 2 ^ 2 := by simpa using h
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))
    have cn : Nat.Coprime p (n ^ 2) := Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
    have cp : Nat.Coprime p (p - 1) := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
      have := Nat.le_of_dvd (by have := hp.two_le; omega) h
      have := hp.two_le
      omega
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c4 cn) cp
  · exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpn

theorem M_pos {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) : 0 < (if Even n then 4 * n ^ 2 * (p - 1) else n) := by
  split_ifs
  · have := hp.two_le
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  · omega

theorem n_dvd_M {n p : ℕ} : n ∣ (if Even n then 4 * n ^ 2 * (p - 1) else n) := by
  split_ifs
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self n two_ne_zero) 4) _
  · exact dvd_rfl

theorem e_gt {p e K : ℕ} [Fact e.Prime] (hK : 0 < K) (h : orderOf (p : ZMod e) = K) : K < e := by
  have hp0 : (p : ZMod e) ≠ 0 := fun h0 => by
    have := pow_orderOf_eq_one (p : ZMod e)
    rw [h, h0, zero_pow hK.ne'] at this
    exact zero_ne_one this
  have := h ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have := Nat.le_of_dvd (by have := (Fact.out : e.Prime).two_le; omega) this
  omega

end DeRhamReciprocity.MonodromyResidualImage.PrimeOrderIndexing
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.JordanLemma

theorem jordan {Γ : Type} [Group Γ] [Finite Γ] (H : Subgroup Γ) (h : ∀ g : Γ, ∃ x : Γ, x * g * x⁻¹ ∈ H) :
    H = ⊤ := by
  classical
  have := Fintype.ofFinite Γ
  by_contra hne
  let t : Γ ⧸ H → Γ := fun q => q.out
  let U : Finset Γ := {1} ∪ Finset.univ.biUnion fun q : Γ ⧸ H =>
    ((Finset.univ.filter fun y : Γ => y ∈ H ∧ y ≠ 1).image fun y => t q * y * (t q)⁻¹)
  have hU : ∀ g : Γ, g ∈ U := fun g => by
    by_cases g1 : g = 1
    · simp [U, g1]
    obtain ⟨x, hx⟩ := h g
    let q : Γ ⧸ H := QuotientGroup.mk x⁻¹
    obtain ⟨u, hu, e⟩ : ∃ u ∈ H, x⁻¹ = t q * u := by
      have : (QuotientGroup.mk (t q) : Γ ⧸ H) = QuotientGroup.mk x⁻¹ := QuotientGroup.out_eq' _
      exact ⟨(t q)⁻¹ * x⁻¹, QuotientGroup.eq.1 this, by group⟩
    have hx' : x = u⁻¹ * (t q)⁻¹ := by
      rw [← inv_inv x, e]; group
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_image.2
      ⟨u * (x * g * x⁻¹) * u⁻¹, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        H.mul_mem (H.mul_mem hu hx) (H.inv_mem hu), ?_⟩, ?_⟩⟩)
    · intro e1
      apply g1
      have : x * g * x⁻¹ = 1 := by
        have := congrArg (fun z => u⁻¹ * z * u) e1
        simpa [mul_assoc] using this
      calc g = x⁻¹ * (x * g * x⁻¹) * x := by group
        _ = 1 := by rw [this]; group
    · rw [hx']; group
  have c1 : Fintype.card Γ ≤ U.card := by
    rw [← Finset.card_univ]; exact Finset.card_le_card fun g _ => hU g
  have c2 : U.card ≤ 1 + Fintype.card (Γ ⧸ H) * (Fintype.card H - 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    refine Nat.add_le_add_left ((Finset.card_biUnion_le).trans ?_) 1
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card H - 1) fun q _ => Finset.card_image_le.trans ?_).trans
      (by rw [Finset.card_univ, smul_eq_mul])
    have : (Finset.univ.filter fun y : Γ => y ∈ H ∧ y ≠ 1) = (Finset.univ.filter fun y : Γ => y ∈ H).erase 1 := by
      ext y; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [H.one_mem])]
    apply Nat.sub_le_sub_right
    rw [← Fintype.card_subtype]
  have c3 : Fintype.card Γ = Fintype.card (Γ ⧸ H) * Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup H)
  have c4 : 2 ≤ Fintype.card (Γ ⧸ H) := by
    by_contra! c
    apply hne
    have : Subsingleton (Γ ⧸ H) := by
      have h0 : 0 < Fintype.card (Γ ⧸ H) := Fintype.card_pos
      exact Fintype.card_le_one_iff_subsingleton.1 (by omega)
    exact eq_top_iff.2 fun x _ => by
      have := QuotientGroup.eq.1 (Subsingleton.elim (QuotientGroup.mk (s := H) 1) (QuotientGroup.mk x))
      simpa using this
  have c5 : 1 ≤ Fintype.card H := Fintype.card_pos
  have : Fintype.card (Γ ⧸ H) * (Fintype.card H - 1) + Fintype.card (Γ ⧸ H) =
      Fintype.card (Γ ⧸ H) * Fintype.card H := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

end DeRhamReciprocity.MonodromyResidualImage.JordanLemma
end
section

open Matrix
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.RootSubgroupEntries
variable {K : Type} [Field K] {n : ℕ}

def StQ (q : ℕ) (W : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) K, (∀ i j, A i j ^ q = A i j) → A.det = 1 → ∀ X ∈ W, A * X * A⁻¹ ∈ W

theorem single_eq_smul (i j : Fin n) (c : K) : single i j c = c • single i j (1 : K) := by
  rw [smul_single, smul_eq_mul, mul_one]

theorem transvection_conj_eq (i j : Fin n) (h : i ≠ j) (c : K) (X : Matrix (Fin n) (Fin n) K) :
    transvection i j c * X * (transvection i j c)⁻¹ =
      X + single i j c * X - X * single i j c - single i j (c * X j i * c) := by
  have hinv : (transvection i j c)⁻¹ = transvection i j (-c) := by
    apply Matrix.inv_eq_right_inv
    rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero]
  rw [hinv]
  simp only [transvection, add_mul, mul_add, one_mul, mul_one, single_mul_mul_single]
  rw [single_eq_smul i j (-c), single_eq_smul i j (c * X j i * -c), single_eq_smul i j c,
    single_eq_smul i j (c * X j i * c)]
  simp only [smul_mul_assoc, mul_smul_comm]
  have : c * X j i * -c = -(c * X j i * c) := by ring
  rw [this]
  module

theorem transvection_entry_pow_eq_self (q : ℕ) (hq : q ≠ 0) (i j : Fin n) (h : i ≠ j) (c : K) (hc : c ^ q = c) :
    ∀ a b, transvection i j c a b ^ q = transvection i j c a b := by
  intro a b
  simp only [transvection, Matrix.add_apply, one_apply, single, of_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬ (i = a ∧ j = a) := fun hh => h (hh.1.trans hh.2.symm)
    simp [this]
  · by_cases h2 : i = a ∧ j = b
    · simp [hab, h2, hc]
    · simp [hab, h2, zero_pow hq]

theorem transvection_conj_expansion_mem {q : ℕ} (hq : q ≠ 0) {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : StQ q W)
    {i j : Fin n} (h : i ≠ j) {c : K} (hc : c ^ q = c) {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ W) :
    X + single i j c * X - X * single i j c - single i j (c * X j i * c) ∈ W := by
  rw [← transvection_conj_eq i j h c X]
  exact hW _ (transvection_entry_pow_eq_self q hq i j h c hc) (det_transvection_of_ne i j h c) X hX

theorem root_of_ent {q : ℕ} {t : K} (ht : t ^ q = t) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : StQ q W)
    {i j : Fin n} (h : i ≠ j) {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ W) (hne : X j i ≠ 0) :
    single i j (1 : K) ∈ W := by
  have hq : q ≠ 0 := by rintro rfl; exact ht1 (by simpa using ht.symm)
  have h1 := transvection_conj_expansion_mem hq hW h (one_pow q) hX
  have h2 := transvection_conj_expansion_mem hq hW h ht hX
  have h3 : t • (X + single i j 1 * X - X * single i j 1 - single i j (1 * X j i * 1) - X) -
      (X + single i j t * X - X * single i j t - single i j (t * X j i * t) - X) ∈ W :=
    W.sub_mem (W.smul_mem t (W.sub_mem h1 hX)) (W.sub_mem h2 hX)
  have e : t • (X + single i j 1 * X - X * single i j 1 - single i j (1 * X j i * 1) - X) -
      (X + single i j t * X - X * single i j t - single i j (t * X j i * t) - X) =
      ((t * t - t) * X j i) • single i j (1 : K) := by
    rw [single_eq_smul i j t, single_eq_smul i j (1 * X j i * 1), single_eq_smul i j (t * X j i * t)]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  rw [e] at h3
  have hc : (t * t - t) * X j i ≠ 0 := by
    refine mul_ne_zero ?_ hne
    have : t * t - t = t * (t - 1) := by ring
    rw [this]; exact mul_ne_zero ht0 (sub_ne_zero.2 ht1)
  have := W.smul_mem ((t * t - t) * X j i)⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

end DeRhamReciprocity.MonodromyResidualImage.RootSubgroupEntries
end
end
section

open Matrix
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.RootElementRules
open DeRhamReciprocity.MonodromyResidualImage.RootSubgroupEntries
variable {K : Type} [Field K] {n : ℕ}

section
variable {q : ℕ} (hq : q ≠ 0) {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : StQ q W)
include hq hW

theorem rule_row {i j k : Fin n} (hE : single i j (1 : K) ∈ W) (hki : k ≠ i) (hkj : k ≠ j) :
    single i k (1 : K) ∈ W := by
  have hjk : j ≠ k := fun h => hkj h.symm
  have h := transvection_conj_expansion_mem hq hW hjk (one_pow q) hE
  have e1 : single j k (1 : K) * single i j 1 = 0 := by
    simp [hki, hki.symm]
  have e2 : single i j (1 : K) * single j k 1 = single i k 1 := by rw [single_mul_single_same, mul_one]
  have e3 : single i j (1 : K) k j = 0 := by simp [single, hki.symm]
  rw [e1, e2, e3] at h
  have := W.sub_mem hE h
  simpa [single_zero] using this

theorem rule_col {i j k : Fin n} (hE : single i j (1 : K) ∈ W) (hki : k ≠ i) (hkj : k ≠ j) :
    single k j (1 : K) ∈ W := by
  have h := transvection_conj_expansion_mem hq hW hki (one_pow q) hE
  have e1 : single k i (1 : K) * single i j 1 = single k j 1 := by rw [single_mul_single_same, mul_one]
  have e2 : single i j (1 : K) * single k i 1 = 0 := by
    simp [hkj, hkj.symm]
  have e3 : single i j (1 : K) i k = 0 := by simp [single, hkj.symm]
  rw [e1, e2, e3] at h
  have := W.sub_mem h hE
  simpa [single_zero] using this

theorem diag_mem {c d : Fin n} (hcd : c ≠ d) (h1 : single c d (1 : K) ∈ W) (h2 : single d c (1 : K) ∈ W) :
    single d d (1 : K) - single c c 1 ∈ W := by
  have h := transvection_conj_expansion_mem hq hW hcd.symm (one_pow q) h1
  have e1 : single d c (1 : K) * single c d 1 = single d d 1 := by rw [single_mul_single_same, mul_one]
  have e2 : single c d (1 : K) * single d c 1 = single c c 1 := by rw [single_mul_single_same, mul_one]
  have e3 : single c d (1 : K) c d = 1 := by simp [single]
  rw [e1, e2, e3] at h
  have := W.add_mem (W.sub_mem h h1) h2
  have e : single c d 1 + single d d 1 - single c c 1 - single d c (1 * 1 * 1) - single c d 1 + single d c 1
      = single d d (1 : K) - single c c 1 := by simp only [mul_one]; abel
  rwa [e] at this

end

end DeRhamReciprocity.MonodromyResidualImage.RootElementRules
end
end
section

open Matrix
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.AllRootElements
open DeRhamReciprocity.MonodromyResidualImage.RootSubgroupEntries DeRhamReciprocity.MonodromyResidualImage.RootElementRules
variable {K : Type} [Field K] {n : ℕ}

section
variable {q : ℕ} {t : K} (ht : t ^ q = t) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
  {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : StQ q W)
include ht ht0 ht1 hW

theorem q_ne : q ≠ 0 := by rintro rfl; exact ht1 (by simpa using ht.symm)

theorem all_roots {a b : Fin n} (hab : a ≠ b) (hE : single a b (1 : K) ∈ W) :
    ∀ c d : Fin n, c ≠ d → single c d (1 : K) ∈ W := by
  have hq := q_ne ht ht0 ht1 hW
  intro c d hcd
  by_cases hda : d = a
  · subst hda
    have hba : single b d (1 : K) ∈ W := root_of_ent ht ht0 ht1 hW hab.symm hE (by simp [single])
    by_cases hcb : c = b
    · rw [hcb]; exact hba
    · exact rule_col hq hW hba hcb hcd
  · have had : single a d (1 : K) ∈ W := by
      by_cases hdb : d = b
      · rw [hdb]; exact hE
      · exact rule_row hq hW hE hda hdb
    by_cases hca : c = a
    · rw [hca]; exact had
    · exact rule_col hq hW had hca hcd

end

theorem span_mem {W : Submodule K (Matrix (Fin n) (Fin n) K)} (o : Fin n)
    (hoff : ∀ c d : Fin n, c ≠ d → single c d (1 : K) ∈ W)
    (hdg : ∀ c : Fin n, single c c (1 : K) - single o o 1 ∈ W)
    (X : Matrix (Fin n) (Fin n) K) (hX : X.trace = 0) : X ∈ W := by
  have htr : ∑ c, X c c = 0 := by simpa [Matrix.trace] using hX
  have hsplit : X = (∑ c, X c c • (single c c (1 : K) - single o o 1)) +
      ∑ c, ∑ d ∈ Finset.univ.erase c, X c d • single c d (1 : K) := by
    have hd : ∑ c, X c c • (single c c (1 : K) - single o o 1) = ∑ c, single c c (X c c) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, htr, zero_smul, sub_zero]
      exact Finset.sum_congr rfl fun c _ => (single_eq_smul c c (X c c)).symm
    have ho : ∀ c, ∑ d ∈ Finset.univ.erase c, X c d • single c d (1 : K) =
        ∑ d ∈ Finset.univ.erase c, single c d (X c d) :=
      fun c => Finset.sum_congr rfl fun d _ => (single_eq_smul c d (X c d)).symm
    rw [hd, Finset.sum_congr rfl fun c _ => ho c, ← Finset.sum_add_distrib]
    conv_lhs => rw [matrix_eq_sum_single X]
    exact Finset.sum_congr rfl fun c _ => (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
  rw [hsplit]
  refine W.add_mem (W.sum_mem fun c _ => W.smul_mem _ (hdg c)) (W.sum_mem fun c _ => W.sum_mem fun d hd => ?_)
  exact W.smul_mem _ (hoff c d (Finset.ne_of_mem_erase hd).symm)

end DeRhamReciprocity.MonodromyResidualImage.AllRootElements

namespace DeRhamReciprocity.MonodromyResidualImage.AllRootElements
open DeRhamReciprocity.MonodromyResidualImage.RootSubgroupEntries DeRhamReciprocity.MonodromyResidualImage.RootElementRules
variable {K : Type} [Field K] {n : ℕ}

section
variable {q : ℕ} {t : K} (ht : t ^ q = t) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
  {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : StQ q W)
include ht ht0 ht1 hW

theorem root_exists (hn : 0 < n) (hnK : (n : K) ≠ 0) {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ W)
    (hX0 : X ≠ 0) (htr : X.trace = 0) : ∃ a b : Fin n, a ≠ b ∧ single a b (1 : K) ∈ W := by
  have hq := q_ne ht ht0 ht1 hW
  by_cases hoff : ∃ i j : Fin n, i ≠ j ∧ X j i ≠ 0
  · obtain ⟨i, j, hij, hne⟩ := hoff
    exact ⟨i, j, hij, root_of_ent ht ht0 ht1 hW hij hX hne⟩
  push_neg at hoff
  by_cases hd : ∃ k l : Fin n, X k k ≠ X l l
  · obtain ⟨k, l, hkl⟩ := hd
    have hkl' : k ≠ l := by rintro rfl; exact hkl rfl
    have hZ := transvection_conj_expansion_mem hq hW hkl' (one_pow q) hX
    refine ⟨l, k, hkl'.symm, root_of_ent ht ht0 ht1 hW hkl'.symm hZ ?_⟩
    have e1 : (single k l (1 : K) * X) k l = X l l := by simp
    have e2 : (X * single k l (1 : K)) k l = X k k := by simp
    have e3 : X k l = 0 := hoff l k hkl'.symm
    have e4 : X l k = 0 := hoff k l hkl'
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, e1, e2, e3, single_apply_same, e4]
    have : X l l - X k k ≠ 0 := sub_ne_zero.2 (Ne.symm hkl)
    simpa using this
  · push_neg at hd
    exfalso; apply hX0
    obtain ⟨o⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsc : X = X o o • (1 : Matrix (Fin n) (Fin n) K) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [hd a o]
      · simp [hab, hoff b a (Ne.symm hab)]
    have h0 : X o o = 0 := by
      have h := htr
      rw [hsc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hnK
    rw [hsc, h0, zero_smul]

theorem core (hn : 0 < n) (hnK : (n : K) ≠ 0) (htrW : ∀ X ∈ W, X.trace = 0) :
    W = ⊥ ∨ ∀ X : Matrix (Fin n) (Fin n) K, X.trace = 0 → X ∈ W := by
  have hq := q_ne ht ht0 ht1 hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff W).1 hb
  obtain ⟨a, b, hab, hE⟩ := root_exists ht ht0 ht1 hW hn hnK hX hX0 (htrW X hX)
  have hoff := all_roots ht ht0 ht1 hW hab hE
  obtain ⟨o⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine span_mem o hoff (fun c => ?_)
  by_cases hc : c = o
  · subst hc; simp
  · exact diag_mem hq hW (Ne.symm hc) (hoff o c (Ne.symm hc)) (hoff c o hc)

end

end DeRhamReciprocity.MonodromyResidualImage.AllRootElements
end
end
section

open Matrix

namespace DeRhamReciprocity.MonodromyResidualImage.SpecialLinearLieSimple
variable {K : Type} [Field K] {n : ℕ}

abbrev eU (i j : Fin n) : Matrix (Fin n) (Fin n) K := Matrix.single i j 1

def IsBracketStable (W : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ Y : Matrix (Fin n) (Fin n) K, Y.trace = 0 → ∀ X ∈ W, Y * X - X * Y ∈ W

theorem trace_eU_eq_zero {i j : Fin n} (h : i ≠ j) : (eU i j : Matrix (Fin n) (Fin n) K).trace = 0 :=
  trace_single_eq_of_ne _ _ _ h

theorem double_commutator_matrixUnit {i j : Fin n} (h : i ≠ j) (X : Matrix (Fin n) (Fin n) K) :
    eU i j * (eU i j * X - X * eU i j) - (eU i j * X - X * eU i j) * eU i j = (-2 * X j i) • eU i j := by
  have h0 : (eU i j : Matrix (Fin n) (Fin n) K) * eU i j = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  have h1 : (eU i j : Matrix (Fin n) (Fin n) K) * X * eU i j = X j i • eU i j := by
    rw [single_mul_mul_single]; simp [smul_single]
  have e : (eU i j : Matrix (Fin n) (Fin n) K) * (eU i j * X - X * eU i j) - (eU i j * X - X * eU i j) * eU i j
      = eU i j * eU i j * X - (2 : K) • (eU i j * X * eU i j) + X * (eU i j * eU i j) := by
    rw [two_smul]; noncomm_ring
  rw [e, h0, h1, smul_smul]; simp

theorem elementary_mem_of_offDiagonal_ne_zero [CharZero K] {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : IsBracketStable W) {i j : Fin n} (h : i ≠ j)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ W) (hx : X j i ≠ 0) : eU i j ∈ W := by
  have m := hW _ (trace_eU_eq_zero h) _ (hW _ (trace_eU_eq_zero h) _ hX)
  rw [double_commutator_matrixUnit h] at m
  exact (W.smul_mem_iff (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hx)).mp m

theorem commutator_matrixUnit_of_diagonal {X : Matrix (Fin n) (Fin n) K} (hd : ∀ a b, a ≠ b → X a b = 0) (a b : Fin n) :
    eU a b * X - X * eU a b = (X b b - X a a) • eU a b := by
  ext c d
  by_cases hc : c = a <;> by_cases hd' : d = b
  · subst hc hd'; simp
  · subst hc; simp [mul_single_apply_of_ne (hbj := hd'), Ne.symm hd', hd b d (Ne.symm hd')]
  · subst hd'; simp [single_mul_apply_of_ne (h := hc), Ne.symm hc, hd c a hc]
  · simp [single_mul_apply_of_ne (h := hc), mul_single_apply_of_ne (hbj := hd'), Ne.symm hc]

section
variable {W : Submodule K (Matrix (Fin n) (Fin n) K)} (hW : IsBracketStable W)
include hW

theorem exists_off [CharZero K] {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ W) (h0 : X ≠ 0) (ht : X.trace = 0) :
    ∃ i j : Fin n, i ≠ j ∧ eU i j ∈ W := by
  by_cases h : ∃ a b, a ≠ b ∧ X a b ≠ 0
  · obtain ⟨a, b, hab, hx⟩ := h
    exact ⟨b, a, Ne.symm hab, elementary_mem_of_offDiagonal_ne_zero hW (Ne.symm hab) hX hx⟩
  push Not at h
  have hd : ∀ a b, a ≠ b → X a b = 0 := h
  obtain ⟨a, c, hac⟩ : ∃ a c, X a c ≠ 0 := by
    by_contra hh; push Not at hh; exact h0 (Matrix.ext hh)
  have hca : a = c := by by_contra hne; exact hac (hd a c hne)
  subst hca
  by_cases hall : ∀ b, X b b = X a a
  · exfalso
    have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (fun e => by subst e; exact a.elim0)).ne'
    have : X.trace = n * X a a := by
      simp [Matrix.trace, hall]
    rw [this] at ht
    exact mul_ne_zero hn hac ht
  push Not at hall
  obtain ⟨b, hb⟩ := hall
  have hab : a ≠ b := fun e => hb (e ▸ rfl)
  refine ⟨a, b, hab, ?_⟩
  have m := hW _ (trace_eU_eq_zero hab) _ hX
  rw [commutator_matrixUnit_of_diagonal hd] at m
  exact (W.smul_mem_iff (sub_ne_zero.mpr hb)).mp m

theorem lft {i j k : Fin n} (hij : eU i j ∈ W) (hki : k ≠ i) (hkj : k ≠ j) : eU k j ∈ W := by
  have m := hW _ (trace_eU_eq_zero hki) _ hij
  rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ (Ne.symm hkj), sub_zero, one_mul] at m

theorem rgt {i j k : Fin n} (hij : eU i j ∈ W) (hki : k ≠ i) (hkj : k ≠ j) : eU i k ∈ W := by
  have m := hW _ (trace_eU_eq_zero (Ne.symm hkj)) _ hij
  rw [single_mul_single_of_ne _ _ _ _ hki, single_mul_single_same, zero_sub, one_mul] at m
  exact W.neg_mem_iff.mp m

theorem swp [CharZero K] {i j : Fin n} (h : i ≠ j) (hij : eU i j ∈ W) : eU j i ∈ W :=
  elementary_mem_of_offDiagonal_ne_zero hW (Ne.symm h) hij (by simp)

theorem all_off [CharZero K] {i j : Fin n} (h : i ≠ j) (hij : eU i j ∈ W) {a b : Fin n} (hab : a ≠ b) : eU a b ∈ W := by
  have lf : ∀ {i' j' : Fin n}, eU i' j' ∈ W → ∀ a', a' ≠ j' → eU a' j' ∈ W := by
    intro i' j' hm a' ha
    by_cases e : a' = i'
    · subst e; exact hm
    · exact lft hW hm e ha
  by_cases hb : b = i
  · subst hb; exact lf (swp hW h hij) a hab
  · have : eU i b ∈ W := by
      by_cases e : b = j
      · subst e; exact hij
      · exact rgt hW hij hb e
    exact lf this a hab

theorem dg {a b : Fin n} (hab : a ≠ b) (hm : ∀ a b : Fin n, a ≠ b → eU a b ∈ W) : eU a a - eU b b ∈ W := by
  have m := hW _ (trace_eU_eq_zero hab) _ (hm b a (Ne.symm hab))
  simpa using m

theorem simple [CharZero K] (htr : ∀ X ∈ W, X.trace = 0) : W = ⊥ ∨ ∀ X : Matrix (Fin n) (Fin n) K, X.trace = 0 → X ∈ W := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨X, hX, h0⟩ := (Submodule.ne_bot_iff W).mp hb
  obtain ⟨i, j, hij, hm⟩ := exists_off hW hX h0 (htr X hX)
  have hall : ∀ a b : Fin n, a ≠ b → eU a b ∈ W := fun a b hab => all_off hW hij hm hab
  intro Y hY
  have hs : Y = ∑ a, ∑ b, ((Y a b • eU a b : Matrix (Fin n) (Fin n) K) - if a = b then Y a a • eU i i else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, show ∑ a, Y a a = Y.trace from rfl, hY, zero_smul, sub_zero]
    simp only [eU, smul_single, smul_eq_mul, mul_one]
    exact matrix_eq_sum_single Y
  rw [hs]
  refine W.sum_mem fun a _ => W.sum_mem fun b _ => ?_
  by_cases e : a = b
  · subst e
    simp only [if_true, ← smul_sub]
    refine W.smul_mem _ ?_
    by_cases e2 : a = i
    · subst e2; simp
    · exact dg hW e2 hall
  · simp only [e, if_false, sub_zero]
    exact W.smul_mem _ (hall a b e)

end

end DeRhamReciprocity.MonodromyResidualImage.SpecialLinearLieSimple
end
section

open Matrix

namespace DeRhamReciprocity.MonodromyResidualImage.AdjointUnipotentIrreducible
variable {K : Type} [Field K] {n : ℕ}

theorem ad_exp (N X : Matrix (Fin n) (Fin n) K) (k : K) :
    (1 + k • N) * X * (1 - k • N) = X + k • (N * X - X * N) - (k * k) • (N * X * N) := by
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    mul_assoc]
  module

theorem inv_uni {N : Matrix (Fin n) (Fin n) K} (h : N * N = 0) (k : K) : (1 + k • N)⁻¹ = 1 - k • N := by
  apply inv_eq_right_inv
  rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, h, smul_zero, sub_zero, sub_add_cancel]

theorem pow_uni {Γ : Type} [Group Γ] (σ : Γ →* GL (Fin n) K) (δ : Γ) (h : ((σ δ).val - 1) * ((σ δ).val - 1) = 0)
    (k : ℕ) : (σ (δ ^ k)).val = 1 + (k : K) • ((σ δ).val - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, Units.val_mul, ih]
    set N := (σ δ).val - 1
    have hA : (σ δ).val = 1 + N := by simp [N]
    rw [hA, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, add_zero]
    push_cast; rw [add_smul, one_smul]; abel

theorem commutator_sub_one_mem_of_stable {Γ : Type} [Group Γ] (σ : Γ →* GL (Fin n) K) [CharZero K] (Γ' : Subgroup Γ) [Γ'.Normal]
    (hfi : Γ'.index ≠ 0) (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hst : ∀ g ∈ Γ', ∀ X ∈ W, (σ g).val * X * (σ g).val⁻¹ ∈ W) (δ : Γ)
    (h : ((σ δ).val - 1) * ((σ δ).val - 1) = 0) (X : Matrix (Fin n) (Fin n) K) (hX : X ∈ W) :
    ((σ δ).val - 1) * X - X * ((σ δ).val - 1) ∈ W := by
  set N := (σ δ).val - 1
  set e := Γ'.index
  have h1 : δ ^ e ∈ Γ' := Γ'.pow_index_mem δ
  have h2 : δ ^ (2 * e) ∈ Γ' := by rw [mul_comm, pow_mul]; exact Γ'.pow_mem h1 2
  have m1 := hst _ h1 X hX
  have m2 := hst _ h2 X hX
  rw [pow_uni σ δ h, inv_uni h, ad_exp] at m1 m2
  have key : ((2 : K) * e) • (N * X - X * N) =
      (4 : K) • (X + (e : K) • (N * X - X * N) - ((e : K) * e) • (N * X * N))
      - (X + ((2 * e : ℕ) : K) • (N * X - X * N) - (((2 * e : ℕ) : K) * ((2 * e : ℕ) : K)) • (N * X * N))
      - (3 : K) • X := by
    push_cast; module
  have hm : ((2 : K) * e) • (N * X - X * N) ∈ W := by
    rw [key]; exact W.sub_mem (W.sub_mem (W.smul_mem _ m1) m2) (W.smul_mem _ hX)
  have hne : (2 : K) * e ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hfi)
  exact (W.smul_mem_iff hne).mp hm

def cz (W : Submodule K (Matrix (Fin n) (Fin n) K)) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {Y | ∀ X ∈ W, Y * X - X * Y ∈ W}
  add_mem' {a b} ha hb X hX := by
    have e : (a + b) * X - X * (a + b) = (a * X - X * a) + (b * X - X * b) := by
      rw [add_mul, mul_add]; abel
    rw [e]; exact W.add_mem (ha X hX) (hb X hX)
  zero_mem' X _ := by simp
  smul_mem' c a ha X hX := by
    have e : (c • a) * X - X * (c • a) = c • (a * X - X * a) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    show (c • a) * X - X * (c • a) ∈ W
    rw [e]; exact W.smul_mem c (ha X hX)

theorem conj_eq {Γ : Type} [Group Γ] (σ : Γ →* GL (Fin n) K) (g γ : Γ) :
    (σ (g * γ * g⁻¹)).val - 1 = (σ g).val * ((σ γ).val - 1) * (σ g⁻¹).val := by
  have hS : (σ g).val * (σ g⁻¹).val = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, hS]

theorem conj_sq {Γ : Type} [Group Γ] (σ : Γ →* GL (Fin n) K) (g γ : Γ)
    (h : ((σ γ).val - 1) * ((σ γ).val - 1) = 0) :
    ((σ (g * γ * g⁻¹)).val - 1) * ((σ (g * γ * g⁻¹)).val - 1) = 0 := by
  have hS : (σ g⁻¹).val * (σ g).val = 1 := by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [conj_eq]
  calc (σ g).val * ((σ γ).val - 1) * (σ g⁻¹).val * ((σ g).val * ((σ γ).val - 1) * (σ g⁻¹).val)
      = (σ g).val * (((σ γ).val - 1) * ((σ g⁻¹).val * (σ g).val) * ((σ γ).val - 1)) * (σ g⁻¹).val := by
        simp only [mul_assoc]
    _ = 0 := by rw [hS, mul_one, h, mul_zero, zero_mul]

theorem inv_val {Γ : Type} [Group Γ] (σ : Γ →* GL (Fin n) K) (g : Γ) : (σ g).val⁻¹ = (σ g⁻¹).val := by
  apply inv_eq_right_inv
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

theorem conj_stable_submodule_eq_bot_or_trace_zero_mem [CharZero K] {Γ : Type} [Group Γ] (σ : Γ →* GL (Fin n) K) (Γ' : Subgroup Γ) [Γ'.Normal]
    (hfi : Γ'.index ≠ 0) (γ : Γ) (hne : σ γ ≠ 1) (hsq : ((σ γ).val - 1) ^ 2 = 0)
    (hirr : ∀ U : Submodule K (Matrix (Fin n) (Fin n) K), (∀ X ∈ U, X.trace = 0) →
      (∀ g, ∀ X ∈ U, (σ g).val * X * (σ g).val⁻¹ ∈ U) → U = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ U)
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) (htr : ∀ X ∈ W, X.trace = 0)
    (hst : ∀ g ∈ Γ', ∀ X ∈ W, (σ g).val * X * (σ g).val⁻¹ ∈ W) :
    W = ⊥ ∨ ∀ X : Matrix (Fin n) (Fin n) K, X.trace = 0 → X ∈ W := by
  rw [sq] at hsq
  set N := (σ γ).val - 1 with hN
  let U := Submodule.span K (Set.range fun g : Γ => (σ g).val * N * (σ g⁻¹).val)
  have hU : U ≤ cz W := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩ X hX
    have := commutator_sub_one_mem_of_stable σ Γ' hfi W hst (g * γ * g⁻¹) (conj_sq σ g γ hsq) X hX
    rwa [conj_eq] at this
  have htN : N.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [sq]; exact hsq⟩).eq_zero
  have hUt : ∀ X ∈ U, X.trace = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [Matrix.trace_mul_cycle, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul, htN]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.trace_smul, hx, smul_zero]
  have hUs : ∀ g, ∀ X ∈ U, (σ g).val * X * (σ g).val⁻¹ ∈ U := by
    intro g X hX
    rw [inv_val]
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      refine Submodule.subset_span ⟨g * h, ?_⟩
      simp only [_root_.mul_inv_rev, map_mul, Units.val_mul, mul_assoc]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact U.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact U.smul_mem c hx
  have hN0 : N ≠ 0 := by
    intro h0; apply hne; ext1; rw [Units.val_one]; exact sub_eq_zero.mp h0
  have hNU : N ∈ U := Submodule.subset_span ⟨1, by simp⟩
  rcases hirr U hUt hUs with hb | hall
  · exact absurd ((Submodule.mem_bot K).mp (hb ▸ hNU)) hN0
  · exact SpecialLinearLieSimple.simple (fun Y hY X hX => hU (hall Y hY) X hX) htr

end DeRhamReciprocity.MonodromyResidualImage.AdjointUnipotentIrreducible
end
section

open Matrix

namespace DeRhamReciprocity.MonodromyResidualImage.ReductionIndependence
variable {K : Type} [Field K] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem exists_top {ι : Type} [Fintype ι] (g : ι → K) (hg : ∃ i, g i ≠ 0) :
    ∃ i₀, g i₀ ≠ 0 ∧ ∀ i, v (g i / g i₀) ≤ 1 := by
  obtain ⟨j, hj⟩ := hg
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (g i)) ⟨j, Finset.mem_univ j⟩
  have h0 : g i₀ ≠ 0 := by
    intro h
    have := hmax j (Finset.mem_univ j)
    rw [h, map_zero] at this
    exact hj ((v.zero_iff).mp (le_antisymm this zero_le))
  refine ⟨i₀, h0, fun i => ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hmax i (Finset.mem_univ i)) zero_le

noncomputable abbrev rdM (n : ℕ) : Matrix (Fin n) (Fin n) v.valuationSubring →+*
    Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField v.valuationSubring) :=
  (IsLocalRing.residue v.valuationSubring).mapMatrix

noncomputable abbrev valuationSubringMatrixInclusion (n : ℕ) : Matrix (Fin n) (Fin n) v.valuationSubring →+* Matrix (Fin n) (Fin n) K :=
  (algebraMap v.valuationSubring K).mapMatrix

theorem valuationSubringMatrixInclusion_injective (n : ℕ) : Function.Injective (valuationSubringMatrixInclusion v n) := by
  intro X Y h
  ext a b
  have := congrFun (congrFun h a) b
  exact this

theorem rdM_smul_eq_residue_smul {n : ℕ} (a : v.valuationSubring) (X : Matrix (Fin n) (Fin n) v.valuationSubring) :
    rdM v n (a • X) = IsLocalRing.residue v.valuationSubring a • rdM v n X := by
  ext i j; simp

theorem valuationSubringMatrixInclusion_smul {n : ℕ} (a : v.valuationSubring) (X : Matrix (Fin n) (Fin n) v.valuationSubring) :
    valuationSubringMatrixInclusion v n (a • X) = (a : K) • valuationSubringMatrixInclusion v n X := by
  ext i j; simp

theorem indep {ι : Type} [Fintype ι] {n : ℕ} (f : ι → Matrix (Fin n) (Fin n) v.valuationSubring)
    (h : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring) (fun i => rdM v n (f i))) :
    LinearIndependent K (fun i => valuationSubringMatrixInclusion v n (f i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i₀, h0, hle⟩ := exists_top v g hne
  let d : ι → v.valuationSubring := fun i => ⟨g i / g i₀, hle i⟩
  have hsum : valuationSubringMatrixInclusion v n (∑ i, d i • f i) = 0 := by
    rw [map_sum]
    simp_rw [valuationSubringMatrixInclusion_smul]
    have e : ∑ i, ((d i : v.valuationSubring) : K) • valuationSubringMatrixInclusion v n (f i) = (g i₀)⁻¹ • ∑ i, g i • valuationSubringMatrixInclusion v n (f i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [d, smul_smul, div_eq_inv_mul]
    rw [e, hg, smul_zero]
  have hz : ∑ i, d i • f i = 0 := valuationSubringMatrixInclusion_injective v n (by rw [hsum, map_zero])
  have h1 := h (fun i => IsLocalRing.residue v.valuationSubring (d i)) (by
    simp_rw [← rdM_smul_eq_residue_smul]; rw [← map_sum, hz, map_zero]) i₀
  have hd : d i₀ = 1 := Subtype.ext (by simp [d, div_self h0])
  rw [hd, map_one] at h1
  exact one_ne_zero h1

noncomputable def wr {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Submodule (IsLocalRing.ResidueField v.valuationSubring)
      (Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) where
  carrier := {Y | ∃ X, valuationSubringMatrixInclusion v n X ∈ W ∧ rdM v n X = Y}
  add_mem' := by
    rintro _ _ ⟨X1, h1, rfl⟩ ⟨X2, h2, rfl⟩
    exact ⟨X1 + X2, by rw [map_add]; exact W.add_mem h1 h2, map_add _ _ _⟩
  zero_mem' := ⟨0, by rw [map_zero]; exact W.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨X, h, rfl⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨a • X, by rw [valuationSubringMatrixInclusion_smul]; exact W.smul_mem _ h, rdM_smul_eq_residue_smul v a X⟩

end DeRhamReciprocity.MonodromyResidualImage.ReductionIndependence
end
section

open Matrix Module

namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleLifting
open ReductionIndependence
variable {K : Type} [Field K] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem tr_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    (f.mapMatrix X).trace = f X.trace := by
  simp [Matrix.trace, map_sum]

theorem inv_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (A : GL (Fin n) R) :
    (f.mapMatrix A.val)⁻¹ = f.mapMatrix (A⁻¹).val := by
  apply inv_eq_right_inv
  rw [← map_mul, Units.mul_inv, map_one]

theorem fr_sl (F : Type) [Field F] {n : ℕ} (hn : 0 < n) :
    finrank F (LinearMap.ker (traceLinearMap (Fin n) F F)) = n * n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (traceLinearMap (Fin n) F F)
  have hr : LinearMap.range (traceLinearMap (Fin n) F F) = ⊤ :=
    LinearMap.range_eq_top.mpr fun c => ⟨single ⟨0, hn⟩ ⟨0, hn⟩ c, by simp⟩
  rw [hr, finrank_top, Module.finrank_matrix, Fintype.card_fin] at h
  simp only [Module.finrank_self, mul_one] at h
  omega

theorem trace_eq_zero_of_mem_wr {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) (htr : ∀ X ∈ W, X.trace = 0) :
    ∀ Y ∈ wr v W, Y.trace = 0 := by
  rintro _ ⟨X, hX, rfl⟩
  have h := htr _ hX
  rw [tr_map] at h ⊢
  have : X.trace = 0 := Subtype.ext h
  rw [this, map_zero]

theorem wr_stable_under_conj {n : ℕ} (P : Set (GL (Fin n) v.valuationSubring)) (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hst : ∀ A ∈ P, ∀ X ∈ W, valuationSubringMatrixInclusion v n A.val * X * (valuationSubringMatrixInclusion v n A.val)⁻¹ ∈ W) :
    ∀ A ∈ P, ∀ Y ∈ wr v W, rdM v n A.val * Y * (rdM v n A.val)⁻¹ ∈ wr v W := by
  rintro A hA _ ⟨X, hX, rfl⟩
  refine ⟨A.val * X * (A⁻¹).val, ?_, ?_⟩
  · have := hst A hA _ hX
    rwa [inv_map, ← map_mul, ← map_mul] at this
  · rw [inv_map, map_mul, map_mul]

theorem bot_of {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) (hb : wr v W = ⊥) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Z hZ
  by_contra hz
  have hg : ∃ p : Fin n × Fin n, Z p.1 p.2 ≠ 0 := by
    by_contra hh; push Not at hh; exact hz (Matrix.ext fun a b => hh (a, b))
  obtain ⟨⟨a0, b0⟩, h0, hle⟩ := exists_top v (fun p : Fin n × Fin n => Z p.1 p.2) hg
  let X : Matrix (Fin n) (Fin n) v.valuationSubring := Matrix.of fun a b => ⟨Z a b / Z a0 b0, hle (a, b)⟩
  have hX : valuationSubringMatrixInclusion v n X = (Z a0 b0)⁻¹ • Z := by
    ext a b; simp [X, div_eq_inv_mul]
  have hm : rdM v n X ∈ wr v W := ⟨X, by rw [hX]; exact W.smul_mem _ hZ, rfl⟩
  rw [hb, Submodule.mem_bot] at hm
  have e := congrFun (congrFun hm a0) b0
  have h1 : X a0 b0 = 1 := Subtype.ext (by simp [X, div_self h0])
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, h1, map_one, Matrix.zero_apply] at e
  exact one_ne_zero e

theorem fr_le {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    finrank (IsLocalRing.ResidueField v.valuationSubring) (wr v W) ≤ finrank K W := by
  let b := Module.finBasis (IsLocalRing.ResidueField v.valuationSubring) (wr v W)
  have hmem : ∀ i, ∃ X, valuationSubringMatrixInclusion v n X ∈ W ∧ rdM v n X = (b i : Matrix (Fin n) (Fin n) _) := fun i => (b i).2
  choose f hfW hfr using hmem
  have hli : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring) (fun i => rdM v n (f i)) := by
    have := b.linearIndependent.map' (wr v W).subtype (Submodule.ker_subtype _)
    have e : (fun i => rdM v n (f i)) = (wr v W).subtype ∘ b := funext fun i => by simp [hfr]
    rw [e]; exact this
  have hK := indep v f hli
  let g : Fin _ → W := fun i => ⟨valuationSubringMatrixInclusion v n (f i), hfW i⟩
  have hg : LinearIndependent K g := LinearIndependent.of_comp W.subtype hK
  simpa using hg.fintype_card_le_finrank

theorem integral_conj_stable_eq_bot_or_trace_zero_mem {n : ℕ} (P : Set (GL (Fin n) v.valuationSubring))
    (hirr : ∀ U : Submodule (IsLocalRing.ResidueField v.valuationSubring)
      (Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField v.valuationSubring)), (∀ X ∈ U, X.trace = 0) →
      (∀ A ∈ P, ∀ X ∈ U, rdM v n A.val * X * (rdM v n A.val)⁻¹ ∈ U) → U = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ U)
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) (htr : ∀ X ∈ W, X.trace = 0)
    (hst : ∀ A ∈ P, ∀ X ∈ W, valuationSubringMatrixInclusion v n A.val * X * (valuationSubringMatrixInclusion v n A.val)⁻¹ ∈ W) :
    W = ⊥ ∨ ∀ X : Matrix (Fin n) (Fin n) K, X.trace = 0 → X ∈ W := by
  rcases hirr (wr v W) (trace_eq_zero_of_mem_wr v W htr) (wr_stable_under_conj v P W hst) with hb | hall
  · exact Or.inl (bot_of v W hb)
  right
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; intro X _
    have : X = 0 := Matrix.ext fun a => a.elim0
    rw [this]; exact W.zero_mem
  have hle : W ≤ LinearMap.ker (traceLinearMap (Fin n) K K) := fun X hX => by
    simpa using htr X hX
  have hwr : wr v W = LinearMap.ker (traceLinearMap (Fin n) (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField v.valuationSubring)) := by
    ext Y; constructor
    · intro hY; simpa using trace_eq_zero_of_mem_wr v W htr Y hY
    · intro hY; exact hall Y (by simpa using hY)
  have hfr := fr_le v W
  rw [hwr, fr_sl _ hn] at hfr
  have heq : W = LinearMap.ker (traceLinearMap (Fin n) K K) :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [fr_sl _ hn]; exact hfr)
  intro X hX
  rw [heq]; simpa using hX

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleLifting
end
