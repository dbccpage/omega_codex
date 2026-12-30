import Gln.Results.AllFields.Kunneth.PerfectPairings
import Mathlib.Algebra.DirectSum.Module

set_option autoImplicit false

noncomputable section

open TensorProduct DirectSum

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Grade

variable {F : Type} (K : Type) [Field F] [Field K] [Algebra F K] (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
  {N : ℕ → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module F (N i)]

def deg (n : ℤ) : Submodule K (K ⊗[F] ⨁ i, M i) := ⨆ (i : ℕ) (_ : i = n), LinearMap.range ((lof F ℕ M i).baseChange K)

theorem deg_nat (i : ℕ) : deg K M i = LinearMap.range ((lof F ℕ M i).baseChange K) := by simp [deg]

variable {K M}

theorem mem {i : ℕ} {n : ℤ} (e : i = n) (a : K) (x : M i) : a ⊗ₜ[F] lof F ℕ M i x ∈ deg K M n := by
  rw [← e, deg_nat]
  exact ⟨a ⊗ₜ x, rfl⟩

theorem deg_le {n : ℤ} {S : Submodule K (K ⊗[F] ⨁ i, M i)} (h : ∀ (i : ℕ) a x, i = n → a ⊗ₜ lof F ℕ M i x ∈ S) : deg K M n ≤ S := by
  refine iSup₂_le fun i e => ?_
  rintro _ ⟨x, rfl⟩
  induction x with
  | add _ _ p q => exact map_add ((lof F ℕ M i).baseChange K) _ _ ▸ S.add_mem p q
  | tmul a x => exact h i a x e

theorem deg_bot {n : ℤ} (h : ∀ i : ℕ, i = n → Subsingleton (M i)) : deg (F := F) K M n = ⊥ :=
  le_bot_iff.1 (deg_le fun i a x e => by simp [(h i e).elim x 0])

theorem internal : IsInternal (deg (F := F) K M) := by
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) (top_le_iff.1 fun x _ => ?_)
  · let p := (lof F ℕ M n.toNat ∘ₗ component F ℕ M n.toNat).baseChange K
    have one : deg K M n ≤ LinearMap.eqLocus p .id := deg_le fun i a x e => by
      subst e
      exact congrArg (fun y => a ⊗ₜ[F] lof F ℕ M i y) (component.lof_self F i x)
    rcases lt_or_ge n 0 with c | c
    · rw [deg_bot fun i e => by omega]
      exact disjoint_bot_left
    have zero : ⨆ j, ⨆ (_ : j ≠ n), deg K M j ≤ LinearMap.ker p := iSup₂_le fun j ne => deg_le fun i a x e => by
      simp [p, component.of, show i ≠ n.toNat by omega]
    exact Submodule.disjoint_def.2 fun x h h' => (one h).symm.trans (zero h')
  · induction x with
    | add _ _ p q => exact add_mem (p trivial) (q trivial)
    | tmul a x => induction x using DirectSum.induction_on with
      | zero => simp
      | of i x => exact Submodule.mem_iSup_of_mem (i : ℤ) (mem rfl a x)
      | add x y p q => exact tmul_add (R := F) a x y ▸ add_mem (p trivial) (q trivial)

theorem map_mem {u : (⨁ i, M i) →ₗ[F] ⨁ i, N i} {s : ℤ} (h : ∀ i x, u (lof F ℕ M i x) = 0 ∨ ∃ (j : ℕ) (y : _), j = i + s ∧ u (lof F ℕ M i x) = lof F ℕ N j y) (n : ℤ) :
    ∀ x ∈ deg K M n, u.baseChange K x ∈ deg K N (n + s) := by
  refine deg_le (S := (deg K N (n + s)).comap (u.baseChange K)) fun i a x e => ?_
  rw [Submodule.mem_comap, LinearMap.baseChange_tmul]
  obtain z | ⟨j, y, t, z⟩ := h i x
  · simp [z]
  · exact z ▸ mem (e ▸ t) a y

theorem fn_zero {t : (⨁ i, M i) →ₗ[F] F} {n : ℤ} (h : ∀ (i : ℕ) x, i = n → t (lof F ℕ M i x) = 0) : ∀ x ∈ deg K M n, Base.fn K t x = 0 :=
  deg_le (S := LinearMap.ker (Base.fn K t)) fun i a x e => by simp [h i x e]

variable {m : LinearMap.BilinMap F (⨁ i, M i) (⨁ i, M i)}

theorem mul_mem (h : ∀ i j x y, ∃ z, m (lof F ℕ M i x) (lof F ℕ M j y) = lof F ℕ M (i + j) z) (i j : ℤ) :
    ∀ x ∈ deg K M i, ∀ y ∈ deg K M j, m.baseChange K x y ∈ deg K M (i + j) := fun _ hx y hy => by
  refine deg_le (S := (deg K M (i + j)).comap ((m.baseChange K).flip y)) (fun i' a x e => ?_) hx
  refine deg_le (S := (deg K M (i + j)).comap (m.baseChange K (a ⊗ₜ lof F ℕ M i' x))) (fun j' b y e' => ?_) hy
  obtain ⟨z, t⟩ := h i' j' x y
  rw [Submodule.mem_comap, LinearMap.BilinMap.baseChange_tmul, t]
  exact mem (by omega) _ z

theorem comm (h : ∀ i j x y, m (lof F ℕ M i x) (lof F ℕ M j y) = (-1 : F) ^ (i * j) • m (lof F ℕ M j y) (lof F ℕ M i x)) (i j : ℕ) :
    ∀ x ∈ deg K M i, ∀ y ∈ deg K M j, m.baseChange K x y = (-1) ^ (i * j) • m.baseChange K y x := fun _ hx y hy => by
  refine deg_le (S := LinearMap.eqLocus ((m.baseChange K).flip y) ((-1) ^ (i * j) • m.baseChange K y)) (fun i' a x e => ?_) hx
  refine deg_le (S := LinearMap.eqLocus (m.baseChange K (a ⊗ₜ lof F ℕ M i' x)) ((-1) ^ (i * j) • (m.baseChange K).flip (a ⊗ₜ lof F ℕ M i' x))) (fun j' b y e' => ?_) hy
  obtain rfl := Int.natCast_inj.1 e
  obtain rfl := Int.natCast_inj.1 e'
  rcases Nat.even_or_odd (i' * j') with c | c <;> simp [h i' j', c.neg_one_pow, mul_comm a, tmul_neg]

end MainClauses.ArithmeticGeometry.Chow.Tensor.Grade
