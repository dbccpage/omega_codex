import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.OrdinaryFrobenius

noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Polynomial Module
open Speed (biTrace)

variable {R O O' : Type} [CommRing R] [Ring O] [Algebra R O] [Ring O'] [Algebra R O']

namespace Types

variable (R O) in
def biForm : LinearMap.BilinForm R O :=
  ((LinearMap.mul R (End R O)).compl₁₂ (LinearMap.mul R O) (LinearMap.mul R O).flip).compr₂ (LinearMap.trace R O)

theorem biTrace_eq (b b' : O) : biTrace R b b' = biForm R O b b' := rfl

theorem biTrace_map (e : O ≃ₐ[R] O') (b b' : O) : biTrace R (e b) (e b') = biTrace R b b' := by
  rw [biTrace, biTrace, ← LinearMap.trace_conj' _ e.toLinearEquiv]
  congr 1
  ext z
  simp [LinearEquiv.conj_apply]

theorem biTrace_one [Free R O] [Module.Finite R O] : biTrace R (1 : O) 1 = finrank R O := by
  simp [biTrace, ← End.one_eq_id]

theorem biTrace_matrix {n : Type} [Fintype n] [DecidableEq n] (b b' : Matrix n n R) :
    biTrace R b b' = b.trace * b'.trace := by
  rw [biTrace, LinearMap.trace_eq_matrix_trace R (Matrix.stdBasis R n n)]
  simp only [Matrix.trace, Finset.sum_mul_sum, Fintype.sum_prod_type, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Matrix.stdBasis_eq_single]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have (A : Matrix n n R) : (Matrix.stdBasis R n n).repr A (i, j) = A i j := by simp [Matrix.stdBasis]
  simp [this, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem biTrace_comm [IsDomain R] [Free R O] [Module.Finite R O] (tr : O →ₗ[R] R) (comm : ∀ x y, tr (x * y) = tr (y * x))
    (nd : ∀ x, (∀ y, tr (x * y) = 0) → x = 0) (b b' : O) : biTrace R b b' = biTrace R b' b := by
  let B : LinearMap.BilinForm R O := (LinearMap.mul R O).compr₂ tr
  let e := finBasis R O
  have det : (B.toMatrix e).det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).1
    ⟨nd, fun x h => nd x fun y => (comm x y).trans (h y)⟩
  have : B.compLeft (LinearMap.mulLeft R b * LinearMap.mulRight R b') =
      B.compRight (LinearMap.mulLeft R b' * LinearMap.mulRight R b) := by
    ext x y
    simpa [B, mul_assoc] using comm b (x * b' * y)
  have := congrArg (fun C : LinearMap.BilinForm R O => (C.toMatrix e * (B.toMatrix e).adjugate).trace) this
  simp only [LinearMap.BilinForm.toMatrix_compLeft, LinearMap.BilinForm.toMatrix_compRight] at this
  rw [mul_assoc, Matrix.mul_adjugate, Matrix.trace_mul_cycle, Matrix.adjugate_mul] at this
  simpa [biTrace, LinearMap.trace_eq_matrix_trace R e, det] using this

variable {K ι : Type} [Field K] {s : Finset ι} {r : ι → K}

theorem exists_idempotents {A : Type} [Ring A] [Algebra K A] (x : A) (inj : r.Injective)
    (kill : ∀ f : K[X], (∀ a ∈ s, f.eval (r a) = 0) → aeval x f = 0) :
    ∃ E : ι → K[X], (∀ a ∈ s, IsIdempotentElem (aeval x (E a))) ∧ ∀ i : ℕ, x ^ i = ∑ a ∈ s, r a ^ i • aeval x (E a) := by
  classical
  have val (a) {b} (hb : b ∈ s) : (Lagrange.basis s r a).eval (r b) = if a = b then 1 else 0 := by
    split_ifs with h
    exacts [by rw [h, Lagrange.eval_basis_self inj.injOn hb], Lagrange.eval_basis_of_ne h hb]
  refine ⟨Lagrange.basis s r, fun a _ => ?_, fun i => ?_⟩
  · have := kill (Lagrange.basis s r a * Lagrange.basis s r a - Lagrange.basis s r a) fun b hb => by
      rw [eval_sub, eval_mul, val a hb]; split_ifs <;> simp
    rwa [map_sub, map_mul, sub_eq_zero] at this
  · have := kill (X ^ i - ∑ a ∈ s, r a ^ i • Lagrange.basis s r a) fun b hb => by simp [eval_finsetSum, val _ hb, hb]
    simpa [sub_eq_zero] using this

theorem exists_pairs {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {A B : End K V} (c : Commute A B)
    (inj : r.Injective) (hA : ∀ f : K[X], (∀ a ∈ s, f.eval (r a) = 0) → aeval A f = 0)
    (hB : ∀ f : K[X], (∀ a ∈ s, f.eval (r a) = 0) → aeval B f = 0) :
    ∃ M : Multiset (ι × ι), (∀ x ∈ M, x.1 ∈ s ∧ x.2 ∈ s) ∧
      ∀ i j : ℕ, LinearMap.trace K V (A ^ i * B ^ j) = (M.map fun x => r x.1 ^ i * r x.2 ^ j).sum := by
  obtain ⟨E, hE, eA⟩ := exists_idempotents A inj hA
  obtain ⟨G, hG, eB⟩ := exists_idempotents B inj hB
  have (a) (ha : a ∈ s) (b) (hb : b ∈ s) : ∃ m : ℕ, LinearMap.trace K V (aeval A (E a) * aeval B (G b)) = m := by
    have c' : Commute (aeval A (E a)) (aeval B (G b)) :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton K B)
        (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton K A) c.symm).symm
    exact ⟨_, (LinearMap.IsIdempotentElem.isProj_range _ ((hE a ha).mul_of_commute c' (hG b hb))).trace⟩
  choose! m hm using this
  refine ⟨s.1.bind fun a => s.1.bind fun b => .replicate (m a b) (a, b), ?_, fun i j => ?_⟩
  · simp only [Multiset.mem_bind, Multiset.mem_replicate]
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact ⟨ha, hb⟩
  · simp only [eA, eB, Finset.sum_mul_sum, map_sum, Multiset.map_bind, Multiset.sum_bind, Finset.sum_map_val]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    simp [hm a ha b hb]
    ring

end Types

variable {C C' q t : ℕ} {F F' : O}

theorem type_mono (h : Speed.Ordinary R C q F F' t) (le : C ≤ C') : Speed.Ordinary R C' q F F' t := by
  obtain ⟨f, m, d, b, k⟩ := h.poly
  exact { h with
    poly := ⟨f, m, d.trans le, fun i => (b i).trans (pow_le_pow_right₀ (by exact_mod_cast h.prime.pos) le), k⟩ }

theorem type_map (h : Speed.Ordinary R C q F F' t) (e : O ≃ₐ[R] O') : Speed.Ordinary R C q (e F) (e F') t := by
  have ev (x : O) (p : ℤ[X]) : aeval (e x) p = e (aeval x p) := aeval_algHom_apply (e : O →+* O').toIntAlgHom x p
  refine ⟨h.prime, by simpa using congrArg e h.mul, by simpa using congrArg e h.mul', ?_, ?_,
    e.toLinearEquiv.finrank_eq ▸ h.type_le, ?_⟩
  · simpa only [ev, EmbeddingLike.map_eq_zero_iff] using h.semisimple
  · simpa only [← map_pow, Types.biTrace_map] using h.rational
  · simpa only [← map_add, ev, ← map_mul, Types.biTrace_map, EmbeddingLike.map_eq_zero_iff] using h.poly

theorem type_conj (h : Speed.Ordinary R C q F F' t) {u w : O} (uw : u * w = 1) (wu : w * u = 1) :
    Speed.Ordinary R C q (u * F * w) (u * F' * w) t :=
  type_map h (MulSemiringAction.toAlgEquiv R O (ConjAct.toConjAct (⟨u, w, uw, wu⟩ : Oˣ)))

end ShtukaTheory.Abelian.Reference
