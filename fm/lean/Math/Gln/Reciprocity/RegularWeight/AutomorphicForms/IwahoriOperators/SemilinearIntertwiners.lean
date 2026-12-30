import Mathlib
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Fin
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
section

noncomputable section
namespace FramedDeformation.SemilinearIntertwinerPolynomial
open Polynomial

section transfer
variable {A B : Type*} [Field A] [Field B] {τ : A →+* B} {X Z : Type*} [AddCommGroup X] [Module A X]
  [AddCommGroup Z] [Module B Z]

theorem pow_inter (φ : X →ₛₗ[τ] Z) {T : Module.End A X} {T' : Module.End B Z}
    (h : ∀ x, φ (T x) = T' (φ x)) (n : ℕ) (x : X) : φ ((T ^ n) x) = (T' ^ n) (φ x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, Module.End.mul_apply]

theorem aeval_inter (φ : X →ₛₗ[τ] Z) {T : Module.End A X} {T' : Module.End B Z}
    (h : ∀ x, φ (T x) = T' (φ x)) (p : A[X]) (x : X) :
    φ (aeval T p x) = aeval T' (p.map τ) (φ x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, LinearMap.map_smulₛₗ, pow_inter φ h]

theorem aeval_eig {T : Module.End B Z} {μ : B} {f : Z} (h : T f = μ • f) (p : B[X]) :
    aeval T p f = p.eval μ • f := by
  have hn : ∀ n : ℕ, (T ^ n) f = μ ^ n • f := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n c =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hn, eval_monomial, smul_smul]

end transfer

theorem comm_aeval {A R : Type*} [Field A] [Ring R] [Algebra A R] {x y : R} (h : Commute x y) (p : A[X]) :
    Commute (aeval x p) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_left c y).mul_left (h.pow_left n)

theorem last_ne {A V : Type*} [Field A] [AddCommGroup V] [Module A V] {S : Module.End A V} {x : V}
    (x0 : x ≠ 0) {N : ℕ} (h : (S ^ N) x = 0) : ∃ r, (S ^ r) x ≠ 0 ∧ S ((S ^ r) x) = 0 := by
  by_contra hn
  push Not at hn
  have : ∀ r, (S ^ r) x ≠ 0 := fun r => by
    induction r with
    | zero => simpa using x0
    | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact hn r ih
  exact this N h

theorem common_eig {A V : Type*} [Field A] [AddCommGroup V] [Module A V] (s : Finset ℕ)
    (T : ℕ → Module.End A V) (a : ℕ → A) (hc : ∀ i j, Commute (T i) (T j)) {z : V} (z0 : z ≠ 0)
    (hz : ∀ j ∈ s, ∃ N : ℕ, ((T j - algebraMap A _ (a j)) ^ N) z = 0) :
    ∃ z' : V, z' ≠ 0 ∧ ∀ j ∈ s, T j z' = a j • z' := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Module.End A V, ∀ j, S j = T j - algebraMap A _ (a j) := ⟨_, fun _ => rfl⟩
  have cS : ∀ i j, Commute (T i) (S j) := fun i j => by
    rw [hS]; exact (hc i j).sub_right (Algebra.commute_algebraMap_right _ _)
  have cSS : ∀ i j, Commute (S i) (S j) := fun i j => by
    rw [hS i]; exact (cS i j).sub_left (Algebra.commute_algebraMap_left _ _)
  have key : ∀ t : Finset ℕ, ∃ z' : V, z' ≠ 0 ∧ (∀ j ∈ t ∩ s, T j z' = a j • z') ∧
      ∀ j ∈ s, ∃ N : ℕ, (S j ^ N) z' = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨z, z0, by simp, fun j hj => by rw [hS]; exact hz j hj⟩
    | insert j t hj ih =>
      obtain ⟨z', z'0, e', g'⟩ := ih
      by_cases hjs : j ∈ s
      · obtain ⟨N, hN⟩ := g' j hjs
        obtain ⟨r, r0, hr⟩ := last_ne z'0 hN
        refine ⟨(S j ^ r) z', r0, fun i hi => ?_, fun i hi => ?_⟩
        · rcases Finset.mem_insert.1 (Finset.mem_inter.1 hi).1 with rfl | hit
          · generalize (S i ^ r) z' = u at hr ⊢
            rw [hS, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hr; exact hr
          · rw [← Module.End.mul_apply, ((cS i j).pow_right r).eq, Module.End.mul_apply,
              e' i (Finset.mem_inter.2 ⟨hit, (Finset.mem_inter.1 hi).2⟩), map_smul]
        · obtain ⟨M, hM⟩ := g' i hi
          exact ⟨M, by rw [← Module.End.mul_apply, ((cSS i j).pow_pow M r).eq, Module.End.mul_apply, hM,
            map_zero]⟩
      · refine ⟨z', z'0, fun i hi => e' i ?_, g'⟩
        rcases Finset.mem_insert.1 (Finset.mem_inter.1 hi).1 with rfl | hit
        · exact absurd (Finset.mem_inter.1 hi).2 hjs
        · exact Finset.mem_inter.2 ⟨hit, (Finset.mem_inter.1 hi).2⟩
  obtain ⟨z', h0, h1, -⟩ := key s
  exact ⟨z', h0, fun j hj => h1 j (Finset.mem_inter.2 ⟨hj, hj⟩)⟩

theorem aeval_lin {A V : Type*} [Field A] [AddCommGroup V] [Module A V] (T : Module.End A V) (c : A) (e : ℕ)
    (q : A[X]) : (T - algebraMap A _ c) ^ e * aeval T q = aeval T ((X - C c) ^ e * q) := by
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem pull_alg {A B : Type*} [Field A] [Field B] (τ : A →+* B) {V Z : Type*} [AddCommGroup V] [Module A V]
    [FiniteDimensional A V] [AddCommGroup Z] [Module B Z] (s : Finset ℕ) (T : ℕ → Module.End A V)
    (T' : ℕ → Module.End B Z) (hc : ∀ i j, Commute (T i) (T j)) {k : ℕ} (φ : Fin k → V →ₛₗ[τ] Z)
    (hφ : ∀ i, ∀ j ∈ s, ∀ x, φ i (T j x) = T' j (φ i x)) (y : Fin k → V) {f : Z} (f0 : f ≠ 0)
    (hf : ∑ i, φ i (y i) = f) (a : ℕ → A) (hl : ∀ j ∈ s, T' j f = τ (a j) • f) :
    ∃ z : V, z ≠ 0 ∧ ∀ j ∈ s, T j z = a j • z := by
  classical
  have key : ∀ t : Finset ℕ, ∃ y : Fin k → V, ∃ c : B, c ≠ 0 ∧ ∑ i, φ i (y i) = c • f ∧
      ∀ j ∈ t ∩ s, ∀ i, ∃ N : ℕ, ((T j - algebraMap A _ (a j)) ^ N) (y i) = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨y, 1, one_ne_zero, by rw [hf, one_smul], by simp⟩
    | insert j t hj ih =>
      obtain ⟨y, c, c0, hs, hg⟩ := ih
      by_cases hjs : j ∈ s
      · have hp : minpoly A (T j) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (T j))
        obtain ⟨q, hpq, hnd⟩ := (minpoly A (T j)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (a j)
        have hq0 : q.eval (a j) ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
        refine ⟨fun i => aeval (T j) q (y i), c * τ (q.eval (a j)),
          mul_ne_zero c0 ((map_ne_zero τ).2 hq0), ?_, fun j' hj' i => ?_⟩
        · rw [Finset.sum_congr rfl fun i _ => aeval_inter (φ i) (hφ i j hjs) q (y i), ← map_sum, hs,
            map_smul, aeval_eig (hl j hjs), eval_map, eval₂_hom, smul_smul]
        · rcases Finset.mem_insert.1 (Finset.mem_inter.1 hj').1 with h | hit
          · subst h
            exact ⟨rootMultiplicity (a j') (minpoly A (T j')), by
              rw [← Module.End.mul_apply, aeval_lin, ← hpq, minpoly.aeval, LinearMap.zero_apply]⟩
          · obtain ⟨N, hN⟩ := hg j' (Finset.mem_inter.2 ⟨hit, (Finset.mem_inter.1 hj').2⟩) i
            refine ⟨N, ?_⟩
            rw [← Module.End.mul_apply, ← ((comm_aeval (((hc j j').sub_right
              (Algebra.commute_algebraMap_right _ _)).pow_right N) q).eq), Module.End.mul_apply, hN, map_zero]
      · refine ⟨y, c, c0, hs, fun j' hj' => hg j' ?_⟩
        rcases Finset.mem_insert.1 (Finset.mem_inter.1 hj').1 with h | hit
        · exact absurd (h ▸ (Finset.mem_inter.1 hj').2) hjs
        · exact Finset.mem_inter.2 ⟨hit, (Finset.mem_inter.1 hj').2⟩
  obtain ⟨y', c, c0, hs, hg⟩ := key s
  obtain ⟨i0, hi0⟩ : ∃ i, y' i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact smul_ne_zero c0 f0 (by rw [← hs]; simp [hn])
  exact common_eig s T a hc hi0 fun j hj => hg j (Finset.mem_inter.2 ⟨hj, hj⟩) i0

end FramedDeformation.SemilinearIntertwinerPolynomial
end
end
section

noncomputable section
namespace FramedDeformation.CommutingFamilyCommonEigenvector
variable {K : Type} [Field K] {M : Type} [AddCommGroup M] [Module K M]

theorem exists_common_eigenvector_of_commute [IsAlgClosed K] (U : ℕ → Module.End K M) : ∀ (N : ℕ) (V : Submodule K M), FiniteDimensional K V →
    V ≠ ⊥ → (∀ j < N, ∀ v ∈ V, U j v ∈ V) → (∀ j < N, ∀ j' < N, ∀ v ∈ V, U j (U j' v) = U j' (U j v)) →
    ∃ v ∈ V, v ≠ 0 ∧ ∀ j < N, ∃ c : K, U j v = c • v := by
  intro N
  induction N with
  | zero =>
    intro V _ hV _ _
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    exact ⟨v, hv, h0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ N ih =>
    intro V hfd hV hs hc
    have hN : ∀ v ∈ V, U N v ∈ V := hs N (Nat.lt_succ_self N)
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hV
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue ((U N).restrict hN)
    obtain ⟨x, hx⟩ := hc'.exists_hasEigenvector
    let V' : Submodule K M := V ⊓ LinearMap.ker (U N - c • (1 : Module.End K M))
    have mem' : ∀ v, v ∈ V' ↔ v ∈ V ∧ U N v = c • v := by
      intro v
      simp [V', sub_eq_zero]
    have hx0 : (x : M) ≠ 0 := fun h => hx.2 (Subtype.ext h)
    have hxV : (x : M) ∈ V' := by
      refine (mem' _).2 ⟨x.2, ?_⟩
      have := hx.apply_eq_smul
      have h2 := congrArg Subtype.val this
      simpa [LinearMap.restrict_apply] using h2
    have hV' : V' ≠ ⊥ := fun h => hx0 (by rw [h] at hxV; simpa using hxV)
    have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le (inf_le_left : V' ≤ V)
    obtain ⟨v, hv, hv0, he⟩ := ih V' inferInstance hV'
      (fun j hj v hv => by
        obtain ⟨h1, h2⟩ := (mem' v).1 hv
        refine (mem' _).2 ⟨hs j (Nat.lt_succ_of_lt hj) v h1, ?_⟩
        rw [hc N (Nat.lt_succ_self N) j (Nat.lt_succ_of_lt hj) v h1, h2, map_smul])
      (fun j hj j' hj' v hv => hc j (Nat.lt_succ_of_lt hj) j' (Nat.lt_succ_of_lt hj') v ((mem' v).1 hv).1)
    refine ⟨v, ((mem' v).1 hv).1, hv0, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact he j h
    · subst h; exact ⟨c, ((mem' v).1 hv).2⟩

end FramedDeformation.CommutingFamilyCommonEigenvector
end
end
section

open Polynomial
noncomputable section
namespace FramedDeformation.StableSubspaceRestriction
variable {K : Type} [Field K] {M : Type} [AddCommGroup M] [Module K M]

theorem adj {s : ℕ} (U : ℕ → Module.End K M) (W : Submodule K M) (Y : Fin s → Submodule K M)
    (hW : ∀ j, ∀ f ∈ W, U j f ∈ W) (hY : ∀ k j, ∀ y ∈ Y k, U j y ∈ Y k)
    (hc : ∀ k j j', ∀ y ∈ Y k, U j (U j' y) = U j' (U j y)) (T : Module.End K M)
    (hT : T ∈ Algebra.adjoin K (Set.range U)) :
    (∀ k, ∀ y ∈ Y k, T y ∈ Y k ∧ ∀ j, T (U j y) = U j (T y)) ∧ ∀ f ∈ W, T f ∈ W := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨fun k y hy => ⟨hY k i y hy, fun j => hc k i j y hy⟩, hW i⟩
  | algebraMap r =>
    refine ⟨fun k y hy => ⟨?_, fun j => ?_⟩, fun f hf => ?_⟩
    · rw [Module.algebraMap_end_apply]; exact (Y k).smul_mem r hy
    · rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
    · rw [Module.algebraMap_end_apply]; exact W.smul_mem r hf
  | add x y _ _ hx hy =>
    refine ⟨fun k v hv => ⟨?_, fun j => ?_⟩, fun f hf => ?_⟩
    · rw [LinearMap.add_apply]; exact (Y k).add_mem ((hx.1 k v hv).1) ((hy.1 k v hv).1)
    · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, (hx.1 k v hv).2 j, (hy.1 k v hv).2 j]
    · rw [LinearMap.add_apply]; exact W.add_mem (hx.2 f hf) (hy.2 f hf)
  | mul x y _ _ hx hy =>
    refine ⟨fun k v hv => ⟨?_, fun j => ?_⟩, fun f hf => ?_⟩
    · rw [Module.End.mul_apply]; exact (hx.1 k _ (hy.1 k v hv).1).1
    · rw [Module.End.mul_apply, Module.End.mul_apply, (hy.1 k v hv).2 j, (hx.1 k _ (hy.1 k v hv).1).2 j]
    · rw [Module.End.mul_apply]; exact hx.2 _ (hy.2 f hf)

theorem commute_on_iSup {s : ℕ} (Y : Fin s → Submodule K M) (A B : Module.End K M)
    (h : ∀ k, ∀ y ∈ Y k, A (B y) = B (A y)) : ∀ f ∈ ⨆ k, Y k, A (B f) = B (A f) := by
  intro f hf
  refine Submodule.iSup_induction Y (motive := fun f => A (B f) = B (A f)) hf (fun k y hy => h k y hy) (by simp) ?_
  intro x y hx hy
  simp only [map_add, hx, hy]

theorem pow_res (Y : Submodule K M) (T : Module.End K M) (h : ∀ y ∈ Y, T y ∈ Y) (y : M) (hy : y ∈ Y) :
    ∀ n : ℕ, (((T.restrict h) ^ n) ⟨y, hy⟩ : M) = (T ^ n) y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.coe_restrict_apply, ih]

theorem aeval_res (Y : Submodule K M) (T : Module.End K M) (h : ∀ y ∈ Y, T y ∈ Y) (p : K[X])
    (y : M) (hy : y ∈ Y) : aeval T p y = ((aeval (T.restrict h) p ⟨y, hy⟩ : Y) : M) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp [pow_res]

end FramedDeformation.StableSubspaceRestriction
end
end
section

open Polynomial
noncomputable section
namespace FramedDeformation.NilpotentOnPieces
open FramedDeformation.CommutingFamilyCommonEigenvector FramedDeformation.StableSubspaceRestriction
variable {K : Type} [Field K] {M : Type} [AddCommGroup M] [Module K M]

theorem piece (Y : Submodule K M) [FiniteDimensional K Y] (e : ℕ) (he : Module.finrank K Y ≤ e)
    (T : Module.End K M) (h : ∀ y ∈ Y, T y ∈ Y) :
    ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ y ∈ Y, aeval T (X ^ e * q) y = 0 := by
  set p := (T.restrict h).charpoly with hp
  have hp0 : p ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hq hnd
  refine ⟨q, fun h0 => hnd (Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero])), ?_⟩
  set a := p.rootMultiplicity 0
  have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
  have ha : a ≤ e := by
    have h1 : p.natDegree = a + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0, Polynomial.natDegree_X_pow]
    have h2 : p.natDegree = Module.finrank K Y := LinearMap.charpoly_natDegree _
    omega
  intro y hy
  have hx : X ^ e * q = X ^ (e - a) * p := by
    rw [hq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  rw [hx, map_mul, Module.End.mul_apply, aeval_res Y T h p y hy, hp, LinearMap.aeval_self_charpoly]
  simp

theorem nil_lin [IsAlgClosed K] (m e s : ℕ) (U : ℕ → Module.End K M) (W : Submodule K M)
    (Y : Fin s → Submodule K M) (hWY : W ≤ ⨆ k, Y k) (hW : ∀ j, ∀ f ∈ W, U j f ∈ W)
    (hd : ∀ k, FiniteDimensional K (Y k) ∧ Module.finrank K (Y k) ≤ e)
    (hY : ∀ k j, ∀ y ∈ Y k, U j y ∈ Y k) (hc : ∀ k j j', ∀ y ∈ Y k, U j (U j' y) = U j' (U j y))
    (T : Module.End K M) (hT : T ∈ Algebra.adjoin K (Set.range U))
    (h0 : ∀ f ∈ W, ∀ lam : ℕ → K, (∀ j ≤ m, U j f = lam j • f) → T f = 0) :
    ∀ f ∈ W, (T ^ e) f = 0 := by
  have : ∀ k, FiniteDimensional K (Y k) := fun k => (hd k).1
  have hTp := adj U W Y hW hY hc T hT
  have hpc : ∀ k, ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ y ∈ Y k, aeval T (X ^ e * q) y = 0 :=
    fun k => piece (Y k) e (hd k).2 T (fun y hy => (hTp.1 k y hy).1)
  choose q hq0 hq using hpc
  set Q : K[X] := ∏ k, q k with hQ
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hQ, Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hq0 k
  have hS : ∀ y ∈ ⨆ k, Y k, aeval T (X ^ e * Q) y = 0 := by
    intro y hy
    refine Submodule.iSup_induction Y (motive := fun y => aeval T (X ^ e * Q) y = 0) hy ?_ (by simp) ?_
    · intro k y hy
      have : X ^ e * Q = (∏ k' ∈ Finset.univ.erase k, q k') * (X ^ e * q k) := by
        rw [hQ, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ k)]; ring
      rw [this, map_mul, Module.End.mul_apply, hq k y hy, map_zero]
    · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  set P := aeval T Q
  have hPa : P ∈ Algebra.adjoin K (Set.range U) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hT) (Polynomial.aeval_mem_adjoin_singleton K T)
  have hPp := adj U W Y hW hY hc P hPa
  have hTe : T ^ e ∈ Algebra.adjoin K (Set.range U) := Subalgebra.pow_mem _ hT e
  intro f hf
  by_contra hg
  set g := (T ^ e) f
  have hgW : g ∈ W := (adj U W Y hW hY hc _ hTe).2 f hf
  have hPg : P g = 0 := by
    have : P g = aeval T (X ^ e * Q) f := by
      rw [mul_comm (X ^ e) Q, map_mul, Polynomial.aeval_X_pow, Module.End.mul_apply]
    rw [this]; exact hS f (hWY hf)
  let V : Submodule K M := W ⊓ LinearMap.ker P
  have hVS : V ≤ ⨆ k, Y k := le_trans inf_le_left hWY
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le hVS
  have hV : V ≠ ⊥ := fun h => hg (by
    have : g ∈ V := ⟨hgW, hPg⟩
    rw [h] at this; simpa using this)
  obtain ⟨v, hv, hv0, he⟩ := exists_common_eigenvector_of_commute U (m + 1) V this hV
    (fun j _ v hv => ⟨hW j v hv.1, by
      show P (U j v) = 0
      rw [commute_on_iSup Y P (U j) (fun k y hy => (hPp.1 k y hy).2 j) v (hVS hv)]
      rw [show P v = 0 from hv.2, map_zero]⟩)
    (fun j _ j' _ v hv => commute_on_iSup Y (U j) (U j') (fun k y hy => hc k j j' y hy) v (hVS hv))
  choose c hc' using he
  have hTv : T v = 0 := h0 v hv.1 (fun j => if h : j < m + 1 then c j h else 0) (fun j hj => by
    have h' : j < m + 1 := Nat.lt_succ_of_le hj
    rw [dif_pos h']; exact hc' j h')
  have hev : Module.End.HasEigenvector T 0 v :=
    ⟨Module.End.mem_eigenspace_iff.2 (by rw [hTv, zero_smul]), hv0⟩
  have hPv : P v = Q.eval 0 • v := Module.End.aeval_apply_of_hasEigenvector hev
  have : P v = 0 := hv.2
  rw [hPv] at this
  exact hQ0 ((smul_eq_zero.1 this).resolve_right hv0)

end FramedDeformation.NilpotentOnPieces
end
end
section

noncomputable section
open Classical
namespace FramedDeformation.StableSpanRepresentation

variable {K K' G M Y : Type} [Field K] [Field K'] [Group G] [AddCommGroup M] [Module K M]
  [AddCommGroup Y] [Module K' Y]

def IsStab (σ : Representation K G M) (W : Submodule K M) : Prop := ∀ g, ∀ x ∈ W, σ g x ∈ W

theorem smul_sym {e : K' ≃+* K} (φ : Y →ₛₗ[e.toRingHom] M) (c : K) (y : Y) :
    φ (e.symm c • y) = c • φ y := by
  rw [φ.map_smulₛₗ]; simp

def sumOfImages₂ (e : K' ≃+* K) {s : ℕ} (ψ : Fin s → Y →ₛₗ[e.toRingHom] M) (J : Finset (Fin s)) :
    Submodule K M where
  carrier := {x | ∃ z : Fin s → Y, x = ∑ j ∈ J, ψ j (z j)}
  add_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
    refine ⟨z + z', ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => ((ψ x).map_add _ _).symm)
  zero_mem' := ⟨0, (Finset.sum_eq_zero (fun x _ => (ψ x).map_zero)).symm⟩
  smul_mem' := by
    rintro c _ ⟨z, rfl⟩
    refine ⟨fun j => e.symm c • z j, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun x _ => (smul_sym (ψ x) c (z x)).symm)

theorem isStab_sumOfImages {e : K' ≃+* K} {σ : Representation K G M} {ρ : Representation K' G Y} {s : ℕ}
    {ψ : Fin s → Y →ₛₗ[e.toRingHom] M} (hE : ∀ k g y, ψ k (ρ g y) = σ g (ψ k y)) (J : Finset (Fin s)) :
    IsStab σ (sumOfImages₂ e ψ J) := by
  rintro g _ ⟨z, rfl⟩
  refine ⟨fun j => ρ g (z j), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun x _ => (hE x g (z x)).symm)

theorem stab_sup {σ : Representation K G M} {A B : Submodule K M} (hA : IsStab σ A) (hB : IsStab σ B) :
    IsStab σ (A ⊔ B) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)

theorem irr_comap {e : K' ≃+* K} {σ : Representation K G M} {ρ : Representation K' G Y}
    (hirr : ∀ W : Submodule K' Y, (∀ g, ∀ y ∈ W, ρ g y ∈ W) → W = ⊥ ∨ W = ⊤)
    (φ : Y →ₛₗ[e.toRingHom] M) (hφ : ∀ g y, φ (ρ g y) = σ g (φ y)) (W : Submodule K M)
    (hW : IsStab σ W) : W.comap φ = ⊥ ∨ W.comap φ = ⊤ :=
  hirr _ (fun g y hy => by
    simp only [Submodule.mem_comap] at hy ⊢
    rw [hφ]; exact hW g _ hy)

def IsRep (e : K' ≃+* K) (σ : Representation K G M) (ρ : Representation K' G Y)
    (P : (Y →ₛₗ[e.toRingHom] M) → Prop) (f : M) : Prop :=
  ∃ (s : ℕ) (ψ : Fin s → Y →ₛₗ[e.toRingHom] M) (y : Fin s → Y), (∀ k, P (ψ k)) ∧
    (∀ k g y', ψ k (ρ g y') = σ g (ψ k y')) ∧ f = ∑ k, ψ k (y k)

section rep
variable {e : K' ≃+* K} {σ : Representation K G M} {ρ : Representation K' G Y}
  {P : (Y →ₛₗ[e.toRingHom] M) → Prop}

theorem isRep_zero : IsRep e σ ρ P 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by rw [Finset.univ_eq_empty, Finset.sum_empty]⟩

theorem isRep_add {f f' : M} (h : IsRep e σ ρ P f) (h' : IsRep e σ ρ P f') : IsRep e σ ρ P (f + f') := by
  obtain ⟨s, ψ, y, hP, hE, rfl⟩ := h
  obtain ⟨s', ψ', y', hP', hE', rfl⟩ := h'
  refine ⟨s + s', Fin.append ψ ψ', Fin.append y y', ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hP i
    · rw [Fin.append_right]; exact hP' i
  · intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hE i
    · rw [Fin.append_right]; exact hE' i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem isRep_smul (c : K) {f : M} (h : IsRep e σ ρ P f) : IsRep e σ ρ P (c • f) := by
  obtain ⟨s, ψ, y, hP, hE, rfl⟩ := h
  refine ⟨s, ψ, fun k => e.symm c • y k, hP, hE, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun x _ => (smul_sym (ψ x) c (y x)).symm)

theorem isRep_of_span {f : M}
    (hf : f ∈ Submodule.span K {f | ∃ ψ : Y →ₛₗ[e.toRingHom] M, P ψ ∧ (∀ g y, ψ (ρ g y) = σ g (ψ y)) ∧
      ∃ y, f = ψ y}) : IsRep e σ ρ P f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ψ, hP, hE, y, rfl⟩ := hx
    exact ⟨1, fun _ => ψ, fun _ => y, fun _ => hP, fun _ => hE, by simp⟩
  | zero => exact isRep_zero
  | add x y _ _ hx hy => exact isRep_add hx hy
  | smul c x _ hx => exact isRep_smul c hx

end rep

end FramedDeformation.StableSpanRepresentation

end
end
section

noncomputable section
open Classical
namespace FramedDeformation.EquivariantImageSumRefinement
open FramedDeformation.StableSpanRepresentation

variable {K K' G M Y : Type} [Field K] [Field K'] [Group G] [AddCommGroup M] [Module K M]
  [AddCommGroup Y] [Module K' Y] {e : K' ≃+* K} {σ : Representation K G M} {ρ : Representation K' G Y}

theorem disj_empty {s : ℕ} (ψ : Fin s → Y →ₛₗ[e.toRingHom] M) (V' : Submodule K M) :
    Disjoint V' (sumOfImages₂ e ψ ∅) := by
  rw [Submodule.disjoint_def]
  rintro x - ⟨z, rfl⟩
  exact Finset.sum_empty

theorem mem_single {s : ℕ} (ψ : Fin s → Y →ₛₗ[e.toRingHom] M) {J : Finset (Fin s)} {i : Fin s} (hi : i ∈ J)
    (y : Y) : ψ i y ∈ sumOfImages₂ e ψ J := by
  refine ⟨Pi.single i y, ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
    (fun h => absurd hi h), Pi.single_eq_same]

theorem all_mem (hirr : ∀ W : Submodule K' Y, (∀ g, ∀ y ∈ W, ρ g y ∈ W) → W = ⊥ ∨ W = ⊤)
    (V' : Submodule K M) (hV' : IsStab σ V') {s : ℕ} (ψ : Fin s → Y →ₛₗ[e.toRingHom] M)
    (hE : ∀ k g y', ψ k (ρ g y') = σ g (ψ k y')) (J : Finset (Fin s)) (hJd : Disjoint V' (sumOfImages₂ e ψ J))
    (hmax : ∀ J' : Finset (Fin s), Disjoint V' (sumOfImages₂ e ψ J') → J'.card ≤ J.card) :
    ∀ i y', ψ i y' ∈ V' ⊔ sumOfImages₂ e ψ J := by
  intro i y'
  by_cases hi : i ∈ J
  · exact Submodule.mem_sup_right (mem_single ψ hi y')
  rcases irr_comap hirr (ψ i) (hE i) _ (stab_sup hV' (isStab_sumOfImages hE J)) with h0 | h1
  · exfalso
    have hd : Disjoint V' (sumOfImages₂ e ψ (insert i J)) := by
      rw [Submodule.disjoint_def]
      rintro x hx ⟨z, rfl⟩
      rw [Finset.sum_insert hi] at hx ⊢
      have hz : z i ∈ (V' ⊔ sumOfImages₂ e ψ J).comap (ψ i) := by
        rw [Submodule.mem_comap]
        have h3 : ψ i (z i) = (ψ i (z i) + ∑ j ∈ J, ψ j (z j)) + (-(∑ j ∈ J, ψ j (z j))) := by abel
        rw [h3]
        exact Submodule.add_mem_sup hx (Submodule.neg_mem _ ⟨z, rfl⟩)
      rw [h0, Submodule.mem_bot] at hz
      rw [hz, map_zero, zero_add] at hx ⊢
      exact Submodule.disjoint_def.1 hJd _ hx ⟨z, rfl⟩
    have h4 := hmax _ hd
    rw [Finset.card_insert_of_notMem hi] at h4
    omega
  · have h5 : y' ∈ (V' ⊔ sumOfImages₂ e ψ J).comap (ψ i) := by rw [h1]; trivial
    exact h5

theorem isRep_into (hirr : ∀ W : Submodule K' Y, (∀ g, ∀ y ∈ W, ρ g y ∈ W) → W = ⊥ ∨ W = ⊤)
    (V' : Submodule K M) (hV' : IsStab σ V') {P : (Y →ₛₗ[e.toRingHom] M) → Prop} {f : M} (hf : f ∈ V')
    (h : IsRep e σ ρ P f) : IsRep e σ ρ (fun φ => ∀ y, φ y ∈ V') f := by
  obtain ⟨s, ψ, y, -, hE, rfl⟩ := h
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin s))).filter (fun J => Disjoint V' (sumOfImages₂ e ψ J))) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, disj_empty ψ V'⟩⟩
  have hJd : Disjoint V' (sumOfImages₂ e ψ J) := (Finset.mem_filter.1 hJ).2
  have hall := all_mem hirr V' hV' ψ hE J hJd
    (fun J' hJ' => hmax J' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ'⟩))
  obtain ⟨C, hSC, hC⟩ := hJd.symm.exists_isCompl
  have hC' : IsCompl (LinearMap.range V'.subtype) C := by
    rw [Submodule.range_subtype]; exact hC.symm
  set p := LinearMap.linearProjOfIsCompl C V'.subtype V'.injective_subtype hC'
  have hp : ∀ v ∈ V', ∀ c ∈ C, V'.subtype (p (v + c)) = v := by
    intro v hv c hc
    rw [map_add, LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ hc, add_zero]
    have h6 := LinearMap.linearProjOfIsCompl_apply_left C V'.subtype V'.injective_subtype hC' ⟨v, hv⟩
    have h7 : V'.subtype ⟨v, hv⟩ = v := rfl
    rw [h7] at h6
    rw [h6]; rfl
  refine ⟨s, fun k => (V'.subtype ∘ₗ p).comp (ψ k), y, ?_, ?_, ?_⟩
  · intro k y'
    exact Submodule.coe_mem _
  · intro k g y'
    obtain ⟨v, hv, c, hc, hvc⟩ := Submodule.mem_sup.1 (hall k y')
    have h8 : ψ k (ρ g y') = σ g v + σ g c := by rw [hE, ← hvc, map_add]
    show V'.subtype (p (ψ k (ρ g y'))) = σ g (V'.subtype (p (ψ k y')))
    rw [h8, ← hvc, hp v hv c (hSC hc), hp _ (hV' g v hv) _ (hSC (isStab_sumOfImages hE J g c hc))]
  · have h9 := hp _ hf 0 C.zero_mem
    rw [add_zero, map_sum, map_sum] at h9
    exact h9.symm

theorem isRep_inv (hirr : ∀ W : Submodule K' Y, (∀ g, ∀ y ∈ W, ρ g y ∈ W) → W = ⊥ ∨ W = ⊤)
    {P : (Y →ₛₗ[e.toRingHom] M) → Prop} {f : M} (h : IsRep e σ ρ P f) (H : Subgroup G)
    (hf : ∀ h ∈ H, σ h f = f) :
    ∃ (s : ℕ) (ψ : Fin s → Y →ₛₗ[e.toRingHom] M) (y : Fin s → Y), (∀ k, P (ψ k)) ∧
      (∀ k g y', ψ k (ρ g y') = σ g (ψ k y')) ∧ (∀ k, ∀ h ∈ H, ρ h (y k) = y k) ∧ f = ∑ k, ψ k (y k) := by
  obtain ⟨s, ψ, y, hP, hE, hfy⟩ := h
  obtain ⟨J, hJ, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset (Fin s))).filter (fun J => f ∈ sumOfImages₂ e ψ J)) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hfy⟩⟩
  obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hJ).2
  have hkey : ∀ j ∈ J, (sumOfImages₂ e ψ (J.erase j)).comap (ψ j) = ⊥ := by
    intro j hj
    rcases irr_comap hirr (ψ j) (hE j) _ (isStab_sumOfImages hE (J.erase j)) with h0 | h1
    · exact h0
    exfalso
    have h2 : z j ∈ (sumOfImages₂ e ψ (J.erase j)).comap (ψ j) := by rw [h1]; trivial
    obtain ⟨w, hw⟩ := h2
    have hmem : f ∈ sumOfImages₂ e ψ (J.erase j) := by
      refine ⟨z + w, ?_⟩
      show f = ∑ i ∈ J.erase j, ψ i (z i + w i)
      have e1 := Finset.add_sum_erase J (fun i => ψ i (z i)) hj
      have e2 := Finset.sum_add_distrib (s := J.erase j) (f := fun i => ψ i (z i)) (g := fun i => ψ i (w i))
      rw [hz, ← e1, hw, Finset.sum_congr rfl (fun x _ => (ψ x).map_add (z x) (w x)), e2]
      abel
    have h3 := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
    rw [Finset.card_erase_of_mem hj] at h3
    have h4 : 0 < J.card := Finset.card_pos.2 ⟨j, hj⟩
    omega
  have hinv : ∀ j ∈ J, ∀ h ∈ H, ρ h (z j) = z j := by
    intro j hj h hh
    have e0 : ∑ i ∈ J, ψ i (ρ h (z i) - z i) = 0 := by
      have h5 := hf h hh
      rw [hz, map_sum] at h5
      rw [Finset.sum_congr rfl (fun x _ => (ψ x).map_sub (ρ h (z x)) (z x)), Finset.sum_sub_distrib,
        sub_eq_zero, ← h5]
      exact Finset.sum_congr rfl (fun x _ => hE x h (z x))
    have e1 := Finset.add_sum_erase J (fun i => ψ i (ρ h (z i) - z i)) hj
    rw [← e1] at e0
    have hd : ρ h (z j) - z j ∈ (sumOfImages₂ e ψ (J.erase j)).comap (ψ j) := by
      rw [Submodule.mem_comap, eq_neg_of_add_eq_zero_left e0]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => mem_single ψ hi _))
    rw [hkey j hj, Submodule.mem_bot, sub_eq_zero] at hd
    exact hd
  refine ⟨J.card, fun k => ψ (J.equivFin.symm k), fun k => z (J.equivFin.symm k), fun k => hP _,
    fun k => hE _, fun k h hh => hinv _ (J.equivFin.symm k).2 h hh, ?_⟩
  rw [hz, ← Finset.sum_coe_sort J]
  exact (Equiv.sum_comp J.equivFin.symm (fun i : J => ψ i (z i))).symm

end FramedDeformation.EquivariantImageSumRefinement

end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.HeckeOperatorCosetSum
variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

def term (τ : Γ → Matrix ι ι A) (g : Γ) (f : Γ → ι → A) (x y : Γ) : ι → A := τ y *ᵥ f (x * y * g)

theorem term_cap {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι A} {g : Γ} {f : Γ → ι → A}
    (hrep : TameTaylorWilesSystems.RepOn V τ) (hc : ∀ u ∈ V, g⁻¹ * u * g ∈ V → τ (g⁻¹ * u * g) = τ u)
    (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ) (x : Γ) (y k : V) (hk : k ∈ TameTaylorWilesSystems.cap V V g) :
    term τ g f x ((y * k : V) : Γ) = term τ g f x y := by
  obtain ⟨k', hk'V, hk'⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hk)
  have hkk : (k : Γ) = g * k' * g⁻¹ := by rw [← hk']; rfl
  have hk'e : k' = g⁻¹ * (k : Γ) * g := by rw [hkk]; group
  have hτ : τ k' = τ k := by rw [hk'e]; exact hc k k.2 (hk'e ▸ hk'V)
  unfold term
  rw [Subgroup.coe_mul, hrep.2 _ y.2 _ k.2, ← Matrix.mulVec_mulVec, ← hτ]
  have : x * (↑y * ↑k) * g = x * y * g * k' := by rw [hkk]; group
  rw [this, hf.2 k' hk'V]

omit [DecidableEq ι] in
theorem heckeOperator_apply_eq_sum {V : Subgroup Γ} (τ : Γ → Matrix ι ι A) (g : Γ) [Fintype (V ⧸ TameTaylorWilesSystems.cap V V g)]
    (f : Γ → ι → A) (x : Γ) :
    TameTaylorWilesSystems.hk V V τ g f x = ∑ c : V ⧸ TameTaylorWilesSystems.cap V V g, term τ g f x ((c.out : V) : Γ) := by
  unfold TameTaylorWilesSystems.hk
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem hk_mem {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι A} {g : Γ} (hrep : TameTaylorWilesSystems.RepOn V τ)
    (hc : ∀ u ∈ V, g⁻¹ * u * g ∈ V → τ (g⁻¹ * u * g) = τ u) [Finite (V ⧸ TameTaylorWilesSystems.cap V V g)]
    {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ) : TameTaylorWilesSystems.hk V V τ g f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ := by
  have := Fintype.ofFinite (V ⧸ TameTaylorWilesSystems.cap V V g)
  refine ⟨fun δ hδ x => ?_, fun v hv x => ?_⟩
  · rw [heckeOperator_apply_eq_sum, heckeOperator_apply_eq_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold term
    have : δ * x * ((c.out : V) : Γ) * g = δ * (x * ((c.out : V) : Γ) * g) := by group
    rw [this, hf.1 δ hδ]
  · rw [heckeOperator_apply_eq_sum, heckeOperator_apply_eq_sum, Matrix.mulVec_sum]
    let v' : V := ⟨v, hv⟩
    refine Fintype.sum_equiv (MulAction.toPerm v') _ _ fun c => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap V V g) (v' * c.out)
    have hsm : (MulAction.toPerm v' c : V ⧸ TameTaylorWilesSystems.cap V V g) = QuotientGroup.mk (v' * c.out) := by
      rw [MulAction.toPerm_apply]
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [hsm, hh, term_cap hrep hc hf x _ _ h.2]
    unfold term
    rw [Matrix.mulVec_mulVec, ← hrep.2 v hv _ (c.out).2, Subgroup.coe_mul]
    have : x * v * ((c.out : V) : Γ) * g = x * ((v' : Γ) * ((c.out : V) : Γ)) * g := by
      simp only [v', mul_assoc]
    rw [this]
end FramedDeformation.HeckeOperatorCosetSum
end
end
