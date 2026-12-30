import Gln.GaussianModel.Foundations.Motives.Arithmetic.Basis
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

noncomputable section
namespace GaussianFoundations.Motives.Arithmetic
open Polynomial
open scoped Pointwise Classical
variable {K : Type*} [Field K] {u v : ℕ → K} {P Q : K[X]} {m n : ℕ}

def next : Module.End K (ℕ → K) := .funLeft K K (· + 1)

def sols (P : K[X]) : Submodule K (ℕ → K) := (aeval (next (K := K)) P).ker

theorem next_pow (k n : ℕ) : (next ^ k : Module.End K _) u n = u (n + k) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact ih

theorem mem_sols_map {χ : ℤ[X]} : u ∈ sols (χ.map (algebraMap ℤ K)) ↔ ∀ n, ∑ k ∈ .range (χ.natDegree + 1), χ.coeff k * u (n + k) = 0 := by
  rw [sols, aeval_map_algebraMap, aeval_eq_sum_range]; simp [funext_iff, next_pow]

theorem mem_sols_mul : u ∈ sols (P * Q) ↔ aeval (next (K := K)) Q u ∈ sols P := by simp [sols]

theorem sols_mono (h : P ∣ Q) : sols P ≤ sols Q := fun u (m : _ = _) => by
  obtain ⟨R, rfl⟩ := h
  rw [mul_comm, mem_sols_mul, m]; exact zero_mem _

theorem mul_mem_sols {a b : K} (h : u ∈ sols ((X - C a) ^ m)) (k : v ∈ sols ((X - C b) ^ n)) : u * v ∈ sols ((X - C (a * b)) ^ (m + n)) := by
  induction m generalizing n u v with
  | zero => simp [show u = 0 by simpa [sols] using h]
  | succ m hm =>
    induction n generalizing v with
    | zero => simp [show v = 0 by simpa [sols] using k]
    | succ n hn =>
      have k' := mem_sols_mul.1 (pow_succ (X - C b) n ▸ k)
      have A := hm (mem_sols_mul.1 (pow_succ (X - C a) m ▸ h)) (add_mem (sols_mono (pow_dvd_pow _ n.le_succ) k') (Submodule.smul_mem _ b k))
      rw [← add_assoc, pow_succ, mem_sols_mul]
      rw [Nat.succ_eq_add_one, ← add_assoc, add_right_comm] at A
      convert add_mem A (Submodule.smul_mem _ a (hn k')) using 1
      ext t; simp [next]; ring

def nodal (Z : Finset K) : K[X] := ∏ a ∈ Z, (X - C a)

theorem sols_nodal (Z : Finset K) : sols (nodal Z ^ n) = ⨆ a ∈ Z, sols ((X - C a) ^ n) := by
  induction Z using Finset.induction with
  | empty => simp [nodal, sols, Module.End.one_eq_id]
  | insert a Z h ih =>
    rw [Finset.iSup_insert, ← ih, nodal, Finset.prod_insert h, mul_pow]
    exact (sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ (IsCoprime.prod_right fun b m =>
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem m h).symm).isUnit).pow).symm

theorem sols_mul_le (Z Z' : Finset K) : sols (nodal Z ^ m) * sols (nodal Z' ^ n) ≤ sols (nodal (Z * Z') ^ (m + n)) := by
  simp only [sols_nodal, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  exact fun b k a h => le_iSup₂_of_le _ (Finset.mul_mem_mul h k) (Submodule.mul_le.2 fun _ h _ k => mul_mem_sols h k)

variable (K) in
def products (χ : ℤ[X]) (i : ℕ) : Finset K := (χ.aroots K).toFinset ^ i

variable [IsAlgClosed K] {χ : ℤ[X]}

theorem pow_mem_sols (o : χ.Monic) (h : u ∈ sols (χ.map (algebraMap ℤ K))) (i : ℕ) : u ^ i ∈ sols (nodal (products K χ i) ^ (χ.natDegree * i + 1)) := by
  have d : χ.map (algebraMap ℤ K) ∣ nodal (χ.aroots K).toFinset ^ χ.natDegree := by
    rw [← o.natDegree_map (algebraMap ℤ K), (IsAlgClosed.splits _).natDegree_eq_card_roots, ← Multiset.prod_replicate, ← Multiset.map_const']
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (o.map _)).dvd.trans
      (Multiset.prod_dvd_prod_of_dvd _ _ fun a m => Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.2 m))
  induction i with
  | zero => simp [products, nodal, ← Finset.singleton_one, sols, next, funext_iff]
  | succ i ih =>
    rw [mul_add_one, add_right_comm, products, pow_succ _ i, pow_succ u]
    exact sols_mul_le _ _ (Submodule.mul_mem_mul ih (sols_mono d h))

theorem map_nodal {K' : Type*} [Field K'] (φ : K →+* K') (χ : ℤ[X]) (i : ℕ) : (nodal (products K χ i)).map φ = nodal (products K' χ i) := by
  have : χ.aroots K' = (χ.aroots K).map φ := by rw [← (IsAlgClosed.splits _).roots_map, map_map, RingHom.ext_int (φ.comp _) (algebraMap ℤ K')]
  rw [products, products, this, Multiset.toFinset_map, ← Finset.image_pow, nodal, nodal, Finset.prod_image φ.injective.injOn]
  simp [Polynomial.map_prod]

theorem exists_nodal (o : χ.Monic) (i : ℕ) : ∃ ψ : ℤ[X], ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    ψ.map (algebraMap ℤ K) = nodal (products K χ i) := by
  have : nodal (products Qbar χ i) ∈ liftsRing (integralClosure ℤ Qbar).val.toRingHom := prod_mem fun a m => by
    obtain ⟨w, rfl⟩ := Finset.mem_pow.1 m
    rw [List.prod_ofFn]
    exact ⟨X - C ⟨∏ a, w a, prod_mem fun a _ => ⟨χ, o, (mem_aroots.1 (Multiset.mem_toFinset.1 (w a).2)).2⟩⟩, by simp⟩
  obtain ⟨ψ, e⟩ := (mem_lifts (f := algebraMap ℤ Qbar) (nodal (products Qbar χ i))).1 <| (lifts_iff_coeff_lifts _).2 fun n =>
    exists_int_of_fixed (by obtain ⟨P, e⟩ := this; simpa [← e] using (mem_integralClosure_iff ..).1 (P.coeff n).2)
      fun g => (coeff_map (g : Qbar →+* Qbar) n).symm.trans (by rw [map_nodal])
  refine ⟨ψ, fun K _ _ _ => ?_⟩
  rw [← map_nodal (IsAlgClosed.lift : Qbar →ₐ[ℚ] K).toRingHom, ← e, map_map]
  congr 1; exact RingHom.ext_int ..

end GaussianFoundations.Motives.Arithmetic
