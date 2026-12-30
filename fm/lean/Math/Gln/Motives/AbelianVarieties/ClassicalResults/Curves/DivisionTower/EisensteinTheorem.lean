import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial Filter

namespace Eisenstein
variable {K : Type} [Field K]

theorem exists_simple {A B : Type} [CommRing A] [IsDomain A] [CharZero A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Injective φ) (f : B) (P : A[X]) (h0 : P ≠ 0) (h : P.eval₂ φ f = 0) :
    ∃ Q : A[X], Q.eval₂ φ f = 0 ∧ (derivative Q).eval₂ φ f ≠ 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases d : (derivative P).eval₂ φ f = 0
    · have pos : P.natDegree ≠ 0 := fun z => by
        rw [eq_C_of_natDegree_eq_zero z, eval₂_C, map_eq_zero_iff φ hφ] at h
        exact h0 (by rw [eq_C_of_natDegree_eq_zero z, h, C_0])
      exact ih _ (hn ▸ natDegree_derivative_lt pos) (derivative P)
        (fun z => pos (derivative_eq_zero.1 z)) d rfl
    · exact ⟨P, h, d⟩

def series (R : Subring K) : Subring (PowerSeries K) where
  carrier := {f | ∀ n, f.coeff n ∈ R}
  mul_mem' a b n := by rw [PowerSeries.coeff_mul]; exact sum_mem fun i _ => mul_mem (a _) (b _)
  one_mem' n := by rw [PowerSeries.coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  add_mem' a b n := by rw [map_add]; exact add_mem (a n) (b n)
  zero_mem' n := by rw [map_zero]; exact zero_mem _
  neg_mem' a n := by rw [map_neg]; exact neg_mem (a n)

theorem coeff_mem (R : Subring K) (P : (PowerSeries K)[X]) (f e : PowerSeries K) (m : ℕ) (h : P.eval f = 0)
    (d : (derivative P).eval f = PowerSeries.X ^ m * e) (e0 : e.constantCoeff ≠ 0) (hP : ∀ i, P.coeff i ∈ series R)
    (he : e.constantCoeff⁻¹ ∈ R) (hf : ∀ n ≤ m, f.coeff n ∈ R) (n : ℕ) : f.coeff n ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n m with l | l
    · exact hf n l
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt l
    set n := m + s + 1 with hn
    set w : PowerSeries K := PowerSeries.mk fun i => f.coeff (i + n) with hw
    have split : f + -(PowerSeries.X ^ n * w) = (f.trunc n : PowerSeries K) := by
      have := PowerSeries.eq_X_pow_mul_shift_add_trunc n f
      rw [← hw] at this
      linear_combination this
    have hu : (f.trunc n : PowerSeries K) ∈ series R := fun i => by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with c
      exacts [ih i c, zero_mem _]
    have mem : P.eval (f.trunc n : PowerSeries K) ∈ series R := by
      rw [eval_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hu i)
    obtain ⟨k, hk⟩ := P.binomExpansion f (-(PowerSeries.X ^ n * w))
    rw [split, h, d] at hk
    have eq : P.eval (f.trunc n : PowerSeries K) =
        PowerSeries.X ^ (m + n) * (PowerSeries.X * (PowerSeries.X ^ s * k * w ^ 2) - e * w) := by
      rw [hk, hn]; ring
    have := mem (0 + (m + n))
    rw [eq, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, zero_sub, neg_mem_iff] at this
    have w0 : w.constantCoeff = f.coeff n := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, PowerSeries.coeff_mk, zero_add]
    simpa [w0, e0] using mul_mem he this

theorem eventually_le (a : Qbar) : ∀ᶠ p : ℕ in atTop, ∀ v, IsPrimeOver p v → v a ≤ 1 := by
  filter_upwards [ShtukaTheory.Abelian.eventually_integral a] with p h v hv
  obtain ⟨w, e, rfl⟩ := hv.exists_algebraicPrime
  exact h w e

theorem eventually_coeff {A : Type} [Semiring A] (Q : A[X]) {s : A → ℕ → Prop} (h : ∀ a, ∀ᶠ p : ℕ in atTop, s a p) :
    ∀ᶠ p : ℕ in atTop, ∀ i, s (Q.coeff i) p := by
  filter_upwards [h 0, (eventually_all_finset Q.support).2 fun i _ => h (Q.coeff i)] with p z a i
  by_cases hi : i ∈ Q.support
  · exact a i hi
  · rwa [notMem_support_iff.1 hi]

end Eisenstein
open Eisenstein

theorem lEisenstein : LEisenstein := by
  rintro f ⟨P, hP, h⟩
  obtain ⟨Q, h, d⟩ := exists_simple _ (Polynomial.coe_injective Qbar) f P hP.ne_zero h
  set D := (derivative Q).eval₂ (Polynomial.coeToPowerSeries.ringHom (R := Qbar)) f with hD
  filter_upwards [eventually_coeff Q fun a => eventually_coeff a eventually_le,
    eventually_le D.divXPowOrder.constantCoeff⁻¹,
    (eventually_all_finset (Finset.Iic D.order.toNat)).2 fun i _ => eventually_le (f.coeff i)] with p a b c v n hv
  rw [← mem_integers hv.ultra]
  refine coeff_mem _ (Q.map Polynomial.coeToPowerSeries.ringHom) f D.divXPowOrder D.order.toNat ?_ ?_ ?_ ?_ ?_ ?_ n
  · rwa [eval_map]
  · rw [derivative_map, eval_map, PowerSeries.X_pow_order_mul_divXPowOrder]
  · exact fun z => d (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 z)
  · intro i j
    rw [coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, mem_integers hv.ultra]
    exact a i j v hv
  · exact (mem_integers hv.ultra).2 (b v hv)
  · exact fun i hi => (mem_integers hv.ultra).2 (c i (Finset.mem_Iic.2 hi) v hv)

end AbelianMotives.ClassicalResults₂.Curves
