import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Transport
open Polynomial HahnSeries
open scoped LaurentSeries

variable {O A R S k : Type} [CommRing O] [CommRing A] [CommRing R] [CommRing S] [Field k] [Algebra O A]

def lmap (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun z := z.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem coeff_lmap (ρ : R →+* S) (z : R⸨X⸩) (n : ℤ) : (lmap ρ z).coeff n = ρ (z.coeff n) := rfl

theorem lmap_single (ρ : R →+* S) (n : ℤ) (a : R) : lmap ρ (single n a) = single n (ρ a) := by
  ext m; by_cases h : m = n <;> simp [h]

def Ord (K : ℕ) (z : R⸨X⸩) : Prop := ∀ n : ℤ, n < -K → z.coeff n = 0

variable {K K' : ℕ} {z w : R⸨X⸩}

theorem exists_ord (z : R⸨X⸩) : ∃ K, Ord K z :=
  ⟨z.order.natAbs, fun n h => coeff_eq_zero_of_lt_order (by omega)⟩

theorem Ord.mono (h : Ord K z) (le : K ≤ K') : Ord K' z := fun n hn => h n (by omega)

theorem Ord.eq (h : Ord K z) : z = single (-K : ℤ) 1 * ofPowerSeries ℤ R (.mk fun m => z.coeff (m - K)) := by
  ext n
  rw [coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with c
  · exact h n (by omega)
  · rw [PowerSeries.coeff_mk]; congr 1; omega

theorem Ord.mul (h : Ord K z) (h' : Ord K' w) : Ord (K + K') (z * w) := fun n hn => by
  rw [h.eq, h'.eq, mul_mul_mul_comm, single_mul_single, ← map_mul, coeff_single_mul, PowerSeries.coeff_coe,
    ite_eq_left (by omega), mul_zero]

theorem Ord.pow (h : Ord K z) (j : ℕ) : Ord (j * K) (z ^ j) := by
  induction j with
  | zero => intro n hn; simp at hn; simp [hn.ne]
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

theorem Ord.isUnit (h : Ord K z) (u : IsUnit (z.coeff (-K))) : IsUnit z := by
  rw [h.eq]
  exact .mul (.of_mul_eq_one (single (K : ℤ) 1) (by simp [single_mul_single]))
    (.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using u)))

theorem isUnit_add_one (h : ∀ n, IsNilpotent (z.coeff n)) : IsUnit (z + 1) := by
  obtain ⟨K, hK⟩ := exists_ord z
  induction K generalizing z with
  | zero =>
    refine Ord.isUnit (K := 0) (fun n hn => ?_) (by simpa using (h 0).isUnit_add_one)
    simp [hK n hn, show n ≠ 0 by omega]
  | succ K ih =>
    have nil (n : ℤ) : IsNilpotent (single n (z.coeff n)) := (h n).imp fun m e => by rw [single_pow, e, map_zero]
    have := ih (z := z - single (-K - 1 : ℤ) (z.coeff (-K - 1))) (fun n => by
      by_cases e : n = -K - 1 <;> simp [e, h]) fun n hn => by
        by_cases e : n = -K - 1
        · simp [e]
        · simp [e, hK n (by omega)]
    convert (nil (-K - 1)).isUnit_add_left_of_commute this (.all _ _) using 1
    ring

structure IsExp (t : A) (ρ : O →+* R) (α : A →+* R⸨X⸩) : Prop where
  const (c) : α (algebraMap O A c) = single 0 (ρ c)
  var : α t = single (-1) 1

variable {t : A} {ρ : O →+* R} {α : A →+* R⸨X⸩}

theorem IsExp.map (h : IsExp t ρ α) (π : R →+* S) : IsExp t (π.comp ρ) ((lmap π).comp α) :=
  ⟨fun c => by simp [h.const, lmap_single], by simp [h.var, lmap_single]⟩

theorem IsExp.monomial (h : IsExp t ρ α) (c : O) (m : ℕ) : α (algebraMap O A c * t ^ m) = single (-m : ℤ) (ρ c) := by
  simp [h.const, h.var, single_mul_single]

theorem IsExp.coeff (h : IsExp t ρ α) (Q : O[X]) (m : ℕ) : (α (aeval t Q)).coeff (-m) = ρ (Q.coeff m) := by
  induction Q using Polynomial.induction_on' with
  | add p q a b => simp [a, b]
  | monomial n c =>
    rw [aeval_monomial, h.monomial, coeff_monomial]
    by_cases e : n = m
    · simp [e]
    · simp [e, Ne.symm e]

theorem IsExp.ord (h : IsExp t ρ α) (Q : O[X]) : Ord Q.natDegree (α (aeval t Q)) := fun n hn => by
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (a := n) (by omega)
  rw [h.coeff, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem IsExp.isUnit (h : IsExp t ρ α) {Q : O[X]} (m : Q.Monic) : IsUnit (α (aeval t Q)) :=
  (h.ord Q).isUnit (by rw [h.coeff, m.coeff_natDegree]; simp)

variable (O) in
structure Poles (t : A) (D : ℕ) where
  b : Fin D → A →+* O⸨X⸩
  isExp (i) : IsExp t (.id O) (b i)
  k : ℕ
  u : Fin D → A
  ord (i i') : Ord k (b i' (u i))
  lead (i i') : (b i' (u i)).coeff (-k) = if i' = i then 1 else 0
  rel (f : Option (Fin D) → A) : ∃ Q : _ → O[X], (∃ l m, (Q l).coeff m = 1) ∧ ∑ l, aeval t (Q l) * f l = 0

namespace Poles
variable {D : ℕ} (P : Poles O t D)

theorem exists_eq {ρ : O →+* k} {α : A →+* k⸨X⸩} (h : IsExp t ρ α) : ∃ i, (lmap ρ).comp (P.b i) = α := by
  by_contra! ne
  let γ (i : Option (Fin D)) : A →+* k⸨X⸩ := i.elim α fun i => (lmap ρ).comp (P.b i)
  have exp : ∀ i, IsExp t ρ (γ i) := Option.rec h fun i => (P.isExp i).map ρ
  have inj : Function.Injective γ := by
    refine Option.injective_iff.2 ⟨fun i i' e => ?_, fun ⟨i, e⟩ => ne i e⟩
    have : ρ ((P.b i (P.u i')).coeff (-P.k)) = ρ ((P.b i' (P.u i')).coeff (-P.k)) := congr(($e (P.u i')).coeff (-P.k))
    by_contra c
    simp [P.lead, c] at this
  have li : LinearIndependent k⸨X⸩ fun i => (γ i : A → k⸨X⸩) :=
    (linearIndependent_monoidHom A k⸨X⸩).comp (fun i => (γ i : A →* k⸨X⸩)) (RingHom.coe_monoidHom_injective.comp inj)
  obtain ⟨κ, a, -, sp, li'⟩ := exists_linearIndependent' k⸨X⸩ (flip fun i => (γ i : A → k⸨X⸩))
  let e := (Pi.basisFun k⸨X⸩ (Option (Fin D))).indexEquiv
    (.mk li' (sp.trans (span_flip_eq_top_iff_linearIndependent.2 li)).ge)
  obtain ⟨Q, ⟨l, m, one⟩, rel⟩ := P.rel fun l => a (e l)
  have same (i : Option (Fin D)) (Q : O[X]) : α (aeval t Q) = γ i (aeval t Q) := by
    induction Q using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b]
    | monomial n c => rw [aeval_monomial, h.monomial, (exp i).monomial]
  have := Fintype.linearIndependent_iff.1 (li'.comp e e.injective) (fun l => α (aeval t (Q l))) (funext fun i => by
    simpa [same i, flip] using congrArg (γ i) rel) l
  have c := h.coeff (Q l) m
  simp [this, one] at c

theorem lower (ϖ : O) (hK : P.k ≤ K) {f : A} (h : ∀ i, ∀ n : ℤ, n < -K → ϖ ∣ (P.b i f).coeff n) :
    ∃ g, ∀ i, Ord K (P.b i (f - algebraMap O A ϖ * g)) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, Ord (K + m) (P.b i f) := by
    choose m hm using fun i => exists_ord (P.b i f)
    exact ⟨Finset.univ.sup m, fun i => (hm i).mono (le_add_left (Finset.le_sup (Finset.mem_univ i)))⟩
  induction m generalizing f with
  | zero => exact ⟨0, by simpa using hm⟩
  | succ m ih =>
    choose c hc using fun i => h i (-K - m - 1) (by omega)
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = K + m + 1 - P.k := ⟨K + m + 1 - P.k, by omega⟩
    let g := ∑ i, algebraMap O A (c i) * t ^ s * P.u i
    have e (i : Fin D) (n : ℤ) : (P.b i (f - algebraMap O A ϖ * g)).coeff n =
        (P.b i f).coeff n - ϖ * ∑ l, c l * (P.b i (P.u l)).coeff (n + s) := by
      rw [map_sub, map_mul, (P.isExp i).const, HahnSeries.coeff_sub, coeff_single_mul, map_sum, HahnSeries.coeff_sum]
      congr 3 with l
      rw [map_mul, (P.isExp i).monomial, coeff_single_mul]
      simp
    obtain ⟨g', hg⟩ := ih (f := f - algebraMap O A ϖ * g)
      (fun i n hn => e i n ▸ dvd_sub (h i n hn) (dvd_mul_right _ _)) fun i n hn => by
        rw [e]
        by_cases top : n = -K - m - 1
        · rw [show n + s = -P.k by omega]
          simp [P.lead, top, hc]
        · simp [hm i n (by omega), P.ord _ i (n + s) (by omega)]
    exact ⟨g + g', by rwa [mul_add, ← sub_sub]⟩

end Poles
end ShtukaTheory.Abelian.Transport
