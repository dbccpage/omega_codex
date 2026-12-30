import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity.Capelli Finset Polynomial

variable {n k : ℕ} {A B V : Type*} [Ring A] [Ring B]

def cas (L : Matrix (Fin n) (Fin n) A) : A := ∑ i, ∑ j, L i j * L j i

theorem commute_casimir_of_isGL {L : Matrix (Fin n) (Fin n) A} (g : HasGLCommutators L) (a b) : Commute (L a b) (cas L) := by
  have this (a b c d) : br (L a b) (L c d) = _ := g a b c d
  simp [← commutator_eq_zero_iff_commute, cas, commutator_sum_right, bracket_mul₃, this, sub_mul, mul_sub, sum_add_distrib]

theorem map_block {F} [FunLike F A B] [RingHomClass F A B] (f : F) (r : Matrix (Fin (k + 2)) (Fin (k + 2)) A) (t) : f (block r t) = block (r.map f) (f t) := by simp [block]

variable [Algebra ℂ A] [Algebra ℂ B] [AddCommGroup V] [Module ℂ V] {l r : Matrix (Fin (k + 2)) (Fin (k + 2)) A} {t : A}

theorem block_mem {S : Subalgebra ℂ A} (h : ∀ i j, r i j ∈ S) (m : t ∈ S) (q : ℂ[X]) : aeval (block r t) q ∈ S :=
  Algebra.adjoin_le (s := {block r t}) (Set.singleton_subset_iff.2 (sub_mem (mul_mem (sub_mem (h ..) m) (sub_mem (sub_mem (h ..) (one_mem _)) m)) (mul_mem (h ..) (h ..))))
    (aeval_mem_adjoin_singleton ℂ _)

theorem block_pair {S : Subalgebra ℂ (A × B)} {r' : Matrix _ _ B} {t'} (h : ∀ i j, (r i j, r' i j) ∈ S) (m : (t, t') ∈ S) (q : ℂ[X]) :
    (aeval (block r t) q, aeval (block r' t') q) ∈ S := aeval_prod_apply (block r t, block r' t') q ▸ block_mem (r := .of fun i j => (r i j, r' i j)) h m q

variable (l r) in
inductive Relation : A → Prop
  | row (j : Fin (k + 1)) : Relation (l 0 j.succ)
  | column (i : Fin k) : Relation (l i.succ.succ 1)
  | first (i : Fin k) : Relation (r i.succ.succ 0)
  | second (i : Fin k) : Relation (r i.succ.succ 1)
  | middle (i j : Fin k) : Relation (l i.succ.succ j.succ.succ - r j.succ.succ i.succ.succ - if i = j then 1 else 0)

theorem map_casimir_sub_casimir (gl : HasGLCommutators l) (gr : HasGLCommutators r) (comm : ∀ a b c d, r a b * l c d = l c d * r a b) (tl : ∑ i, l i i = 0) (tr : ∑ i, r i i = 0) (φ : A →ₗ[ℂ] V)
    (h : ∀ x, Relation l r x → φ x = 0 ∧ ∀ a b, φ (x * l a b) = 0 ∧ φ (x * r a b) = 0) :
    φ (cas l - cas r) = (2 : ℂ) • φ (block r (l 0 0 + algebraMap ℂ A k)) := by
  have flip {L : Matrix _ _ A} (g : HasGLCommutators L) {a b : Fin (k + 2)} (z : φ (L a b * L b a) = 0) : φ (L a b * L b a) = 0 ∧ φ (L b a * L a b) = φ (L a a) - φ (L b b) :=
    ⟨z, by simpa [z] using congrArg φ (g b a a b)⟩
  have a j := flip gl ((h _ (.row j)).2 ..).1
  have b j := flip gl ((h _ (.column j)).2 ..).1
  have c j := flip gr ((h _ (.first j)).2 ..).2
  have d j := flip gr ((h _ (.second j)).2 ..).2
  have m (i j : Fin k) : φ (l i.succ.succ j.succ.succ * l j.succ.succ i.succ.succ) =
      φ (r i.succ.succ j.succ.succ * r j.succ.succ i.succ.succ) + if i = j then (2 : ℂ) • φ (r i.succ.succ i.succ.succ) + φ 1 else 0 := by
    have x := ((h _ (.middle i j)).2 j.succ.succ i.succ.succ).1
    have y := ((h _ (.middle j i)).2 j.succ.succ i.succ.succ).2
    have z := (h _ (.middle i j)).1
    obtain rfl | e := eq_or_ne i j
    · simp only [ite_true, sub_mul, one_mul, map_sub, comm] at x y z ⊢; linear_combination (norm := module) x + y + z
    · simp only [e, e.symm, ite_false, sub_zero, sub_mul, map_sub, comm] at x y ⊢; linear_combination (norm := module) x + y
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, ← add_assoc, add_eq_zero_iff_neg_eq] at tl tr
  have s (y) (z : ∀ x, Relation l r x → φ (x * y) = 0) : φ ((l 0 0 + l 1 1 - r 0 0 - r 1 1 + (k : ℂ) • 1) * y) = 0 := by
    have := sum_eq_zero (s := univ) fun i _ => z _ (.middle i i)
    simp only [ite_true, ← map_sum, ← sum_mul, sum_sub_distrib, ← tl, ← tr, sum_const, card_fin] at this
    rw [← neg_eq_zero, ← this, ← map_neg, ← neg_mul]; congr 2; module
  replace s := s (l 1 1 - l 0 0 + r 0 0 + r 1 1 - (2 * k + 1 : ℂ) • 1) fun x m => by simp [mul_add, mul_sub, h x m]
  have a₀ := a 0; have e := congrArg φ (gr 1 0 0 1); have f := congrArg φ (gr 0 0 1 1); have g := congrArg φ (gl 0 0 1 1)
  replace tl := congrArg φ tl; replace tr := congrArg φ tr
  simp only [map_sum, Fin.succ_zero_eq_one] at tl tr a₀
  simp only [cas, map_sub, map_sum, Fin.sum_univ_succ, Fin.succ_zero_eq_one, map_add, a, a₀, b, c, d, m, sum_add_distrib, sum_sub_distrib, sum_const, card_fin,
    sum_ite_eq, mem_univ, ite_true, ← Finset.smul_sum, ← tl, ← tr]
  simp only [block, Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, comm, map_add, map_sub, map_neg,
    map_smul, ite_true, Fin.zero_ne_one, Fin.zero_ne_one.symm, ite_false, map_zero] at s e f g ⊢
  linear_combination (norm := module) s - e - f - g

theorem tower (M : ℕ → A) (a : ℂ) (hr : ∀ j b c, r b c * M j = M j * r b c) (ht : ∀ j, t * M j = M j * t + (2⁻¹ : ℂ) • (a • M j - M (j + 1))) (Q : ℂ[X][X])
    (Z : Submodule ℂ A) (h : ∀ j c, M j * aeval (block r (t + algebraMap ℂ A ((a - c) / 2))) (Q.eval (C c)) ∈ Z) :
    (Q.sum fun j q => aeval (block r t) q * M j) ∈ Z := by
  let Θ : A[X] →ₗ[ℂ] A := lsum fun j => .mulLeft ℂ (M j)
  have val (j x) : Θ (monomial j x) = M j * x := by simp [Θ]
  let S : Subalgebra ℂ (A × A[X]) :=
    { carrier := {x | ∀ G, Θ (x.2 * G) = x.1 * Θ G}
      mul_mem' := fun a b G => by rw [Prod.snd_mul, mul_assoc, a, b, ← mul_assoc]; rfl
      add_mem' := fun a b G => by simp only [Prod.snd_add, Prod.fst_add, add_mul, map_add, a G, b G]
      algebraMap_mem' := fun c G => by simp only [Prod.algebraMap_apply, ← Algebra.smul_def, map_smul] }
  have key := block_pair (S := S) (r := r) (r' := r.map C) (t := t) (t' := C t + (2⁻¹ : ℂ) • (a • 1 - X))
    (fun b c G => G.induction_on' (fun _ _ x y => by simp only [mul_add, map_add, x, y]) fun j x => by simp [val, ← mul_assoc, hr])
    fun G => G.induction_on' (fun _ _ x y => by simp only [mul_add, map_add, x, y]) fun j x => by
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, C_mul_monomial, X_mul_monomial, map_add, map_sub, map_smul, val, ← mul_assoc, ht]
  obtain ⟨G, eG⟩ : ∃ G, G = Q.sum fun j q => aeval (block (r.map C) (C t + (2⁻¹ : ℂ) • (a • 1 - X))) q * X ^ j := ⟨_, rfl⟩
  have ev (c : ℂ) : (G.sum fun i x => c ^ i • x) = aeval (block r (t + algebraMap ℂ A ((a - c) / 2))) (Q.eval (C c)) := by
    let f : A[X] →ₐ[ℂ] A := eval₂AlgHom (.id ℂ A) (algebraMap ℂ A c) fun x => (Algebra.commutes c x).symm
    have fC x : f (C x) = x := eval₂_C ..
    have fX : f X = algebraMap ℂ A c := eval₂_X ..
    refine Eq.trans (b := f G) (.symm <| eval₂_eq_sum.trans (by simp only [← map_pow, ← Algebra.commutes, Algebra.smul_def]; rfl)) ?_
    simp only [eG, eval_eq_sum, sum_def, map_sum, map_mul, ← aeval_algHom_apply, map_block, map_pow, fX, aeval_C, Matrix.map_map, Function.comp_def, fC, map_add, map_smul,
      map_sub f, map_one, Matrix.map_id']
    congr! 6; simp only [Algebra.algebraMap_eq_smul_one]; module
  have : (Q.sum fun j q => aeval (block r t) q * M j) = Θ G := by 
    simp only [eG, sum_def, map_sum]; exact sum_congr rfl fun _ _ => ((key _ _).trans (by simp [X_pow_eq_monomial, val])).symm
  refine this ▸ sum_mem fun j _ => by_contra fun no => ?_
  obtain ⟨f, ne, z⟩ := Z.exists_le_ker_of_notMem no
  have : (G.sum fun i x => monomial i (f (M j * x))) = 0 := Polynomial.funext fun c => by
    simpa [← ev, sum_def, eval_finsetSum, mul_sum, mul_comm] using z (h j c)
  exact ne (by simpa [sum_def, coeff_monomial, mem_support_iff.1 ‹j ∈ _›] using congrArg (coeff · j) this)

end FormsAsCovers.Summit.Tempered.Leaf
