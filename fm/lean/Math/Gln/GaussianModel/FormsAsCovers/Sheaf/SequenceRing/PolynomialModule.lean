import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.HallLemma
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open QuaternionForms Submodule Function Polynomial
open Finsupp (single)
open scoped ENNReal

variable {A Λ M : Type} [Ring A] [Ring Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M] {P Q : ℕ} {V W : Submodule Λ M}
  {u v : ℕ →₀ M} {p : A[X]} {θ : A}

variable (Λ M) in
def times : A[X] →+* Module.End Λ (ℕ →₀ M) :=
  eval₂RingHom' (Module.toModuleEnd Λ _) (Finsupp.lmapDomain M Λ (· + 1)) fun _ => Finsupp.lhom_ext fun _ _ => by simp

@[simp] theorem times_monomial (k j) (a : A) (m : M) : times Λ M (monomial k a) (single j m) = single (j + k) (a • m) := by
  have : (Finsupp.lmapDomain M Λ (· + 1) ^ k) (single j m) = single (j + k) m := by induction k <;> simp [pow_succ', add_assoc, *]
  simp [times, eval₂RingHom', this]

theorem times_single (j) (m : M) : times Λ M p (single j m) = ∑ k ∈ p.support, single (j + k) (p.coeff k • m) := by
  conv_lhs => rw [p.as_sum_support]
  simp

@[simp] theorem times_C (a : A) : times Λ M (C a) u = a • u := by simp [times, eval₂RingHom']
theorem times_zero (θ : A) : times Λ M (X - C θ) u 0 = -(θ • u 0) := by rw [map_sub]; simp [times, eval₂RingHom', Finsupp.mapDomain, Finsupp.sum]

theorem times_succ (θ : A) (j) : times Λ M (X - C θ) u (j + 1) = u j - θ • u (j + 1) := by
  rw [map_sub]; simp +contextual [times, eval₂RingHom', Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply]

theorem injective_times (θ : A) : Injective (times Λ M (X - C θ)) := (injective_iff_map_eq_zero _).2 fun u z => by
  by_contra n
  obtain ⟨j, m, top⟩ := u.support.exists_max_image id (by simpa)
  have e : u (j + 1) = 0 := by simpa using top (j + 1)
  have := times_succ (Λ := Λ) (u := u) θ j
  rw [z, e] at this
  exact Finsupp.mem_support_iff.1 m (by simpa using this.symm)

variable (Λ M) in
def value (θ : A) : (ℕ →₀ M) →ₗ[Λ] M := Finsupp.lsum ℕ fun j => act Λ M (θ ^ j)

@[simp] theorem value_single (j) (m : M) : value Λ M θ (single j m) = θ ^ j • m := by simp [value]

theorem value_times (h : ∀ k, Commute θ (p.coeff k)) (u) : value Λ M θ (times Λ M p u) = p.eval θ • value Λ M θ u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v a b => simp [a, b]
  | single j m =>
    simp only [times_single, map_sum, value_single, eval_eq_sum, Polynomial.sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by simp only [← mul_smul]; rw [((h k).pow_left _).eq, add_comm, pow_add, mul_assoc]

theorem value_nat (z : ℕ) (u) : value Λ M (z : A) (times Λ M p u) = p.eval (z : A) • value Λ M (z : A) u := value_times (fun _ => Nat.cast_commute ..) u

def polys (P : ℕ) (V : Submodule Λ M) : Submodule Λ (ℕ →₀ M) where
  carrier := {u | (∀ j, u j ∈ V) ∧ ∀ j, P ≤ j → u j = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun j => add_mem (a.1 j) (b.1 j), by simp +contextual [a.2, b.2]⟩
  smul_mem' c _ a := ⟨fun j => V.smul_mem c (a.1 j), by simp +contextual [a.2]⟩

theorem polys_mono (l : P ≤ Q) (k : V ≤ W) : polys P V ≤ polys Q W := fun _ m => ⟨fun j => k (m.1 j), fun j h => m.2 j (l.trans h)⟩

theorem single_mem {j m} (l : j < P) (h : m ∈ V) : single j m ∈ polys P V :=
  ⟨fun k => by by_cases e : j = k <;> simp [e, h], fun k _ => Finsupp.single_eq_of_ne (by omega)⟩

theorem polys_le {Y} (h : ∀ j < P, ∀ m ∈ V, single j m ∈ Y) : polys P V ≤ Y := fun u m =>
  u.sum_single ▸ sum_mem fun j k => h j (not_le.1 (mt (m.2 j) (by simpa using k))) _ (m.1 j)

@[simp] theorem polys_zero : polys 0 V = ⊥ := eq_bot_iff.2 (polys_le (by simp))

theorem times_mem (m : u ∈ polys P V) (l : P + p.natDegree ≤ Q) (h : ∀ k, ∀ m ∈ V, p.coeff k • m ∈ W) : times Λ M p u ∈ polys Q W :=
  polys_le (Y := (polys Q W).comap (times Λ M p)) (fun j _ m k => by
    rw [mem_comap, times_single]; exact sum_mem fun i s => single_mem (by have := le_natDegree_of_mem_supp i s; omega) (h i m k)) m

theorem value_mem (h : ∀ m ∈ V, θ • m ∈ V) (m : u ∈ polys P V) : value Λ M θ u ∈ V :=
  polys_le (Y := V.comap (value Λ M θ)) (fun j l m k => by clear l; induction j <;> simp_all [pow_succ', mul_smul]) m

theorem exists_quotient (h : ∀ m ∈ V, θ • m ∈ V) (m : u ∈ polys (P + 1) V) (z : value Λ M θ u = 0) : ∃ v ∈ polys P V, times Λ M (X - C θ) v = u := by
  suffices polys (P + 1) V ≤ ((polys P V).map (times Λ M (X - C θ))).comap (LinearMap.id - Finsupp.lsingle 0 ∘ₗ value Λ M θ) by simpa [z] using this m
  refine polys_le fun j => ?_
  induction j with
  | zero => intros; rw [mem_comap]; convert zero_mem ((polys P V).map (times Λ M (X - C θ))); simp
  | succ j ih =>
    intro l m k
    rw [mem_comap]
    convert add_mem (mem_map_of_mem (f := times Λ M (X - C θ)) (single_mem (P := P) (j := j) (by omega) k)) (mem_comap.1 (ih (by omega) _ (h m k))) using 1
    simp [← monomial_one_one_eq_X, pow_succ, mul_smul]

theorem quotient_mem (h : ∀ m, θ • m ∈ V → m ∈ V) (m : ∀ j, times Λ M (X - C θ) v j ∈ V) (j) : v j ∈ V := by
  induction j with
  | zero => exact h _ (neg_mem_iff.1 (times_zero (Λ := Λ) (u := v) θ ▸ m 0))
  | succ j ih => exact h _ ((V.sub_mem_iff_right ih).1 (times_succ (Λ := Λ) (u := v) θ j ▸ m _))

theorem nat_mem (A : Type) [Ring A] [Module A M] (z : ℕ) : ∀ m ∈ V, (z : A) • m ∈ V := fun _ h => by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem h z

theorem eq_zero_of_values (unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) (m : u ∈ polys P V) (h : ∀ z < P, value Λ M (z : A) u = 0) : u = 0 := by
  induction P generalizing u with
  | zero => simpa using m
  | succ P ih =>
    obtain ⟨v, k, rfl⟩ := exists_quotient (nat_mem A P) m (h P (by omega))
    rw [ih k fun z l => ?_, map_zero]
    have := h z (by omega)
    rwa [value_nat, eval_sub, eval_X, eval_C, ← neg_sub, ← Nat.cast_sub l.le, (unit _ (by omega)).neg.smul_eq_zero] at this

variable (G : Gauge Λ)

theorem gauge_ker_times (p : A[X]) (z P : ℕ) : G (polys P V ⊓ LinearMap.ker (times Λ M p)) ⊥ ≤ P * G (V ⊓ (act Λ M (p.eval (z : A))).ker) ⊥ := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [← G.map_add_ker (value Λ M (z : A)), Nat.cast_succ, add_one_mul, add_comm]
    refine add_le_add (le_trans (G.mono_left fun u m => ?_) ((gauge_map_le G (times Λ M (X - C (z : A))) _).trans ih)) (G.mono_left ?_)
    · obtain ⟨v, k, rfl⟩ := exists_quotient (nat_mem A z) m.1.1 m.2
      refine ⟨v, ⟨k, injective_times (Λ := Λ) (z : A) ?_⟩, rfl⟩
      rw [map_zero, ← Module.End.mul_apply, ← map_mul, ((commute_X p).sub_left (by simpa using Nat.cast_commute z p)).eq, map_mul]; exact m.1.2
    · rintro _ ⟨u, m, rfl⟩
      exact ⟨value_mem (nat_mem A z) m.1, (value_nat z u).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩

theorem gauge_polys (P : ℕ) (V : Submodule Λ M) : G (polys P V) ⊥ = P * G V ⊥ := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [← G.map_add_ker (Finsupp.lapply P), Nat.cast_succ, add_one_mul, add_comm, ← ih]
    congr 2
    · exact le_antisymm (fun u m => ⟨m.1.1, fun j l => l.eq_or_lt.elim (· ▸ m.2) (m.1.2 j)⟩) fun u m => ⟨polys_mono (by omega) le_rfl m, m.2 P le_rfl⟩
    · exact le_antisymm (map_le_iff_le_comap.2 fun _ m => m.1 P) fun m k => ⟨_, single_mem P.lt_succ_self k, by simp⟩

end FormsAsCovers.Sheaf.Ring
