import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open scoped Matrix Kronecker

namespace GrothendieckKatz

variable {S T : Type} [CommRing S] [CommRing T] {n : ℕ}

section Matrices

variable {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι ι S) (A' B' : Matrix κ κ S)

private theorem neg_transpose_commutator : -(A * B - B * A)ᵀ = -Aᵀ * -Bᵀ - -Bᵀ * -Aᵀ := by
  simp

private theorem fromBlocks_commutator :
    Matrix.fromBlocks (A * B - B * A) 0 0 (A' * B' - B' * A') =
      Matrix.fromBlocks A 0 0 A' * Matrix.fromBlocks B 0 0 B' -
        Matrix.fromBlocks B 0 0 B' * Matrix.fromBlocks A 0 0 A' := by
  simp [eq_sub_iff_add_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

private theorem kroneckerSum_commutator [DecidableEq ι] [DecidableEq κ] :
    ((A * B - B * A) ⊗ₖ 1 + 1 ⊗ₖ (A' * B' - B' * A') : Matrix (ι × κ) (ι × κ) S) =
      (A ⊗ₖ (1 : Matrix κ κ S) + 1 ⊗ₖ A') * (B ⊗ₖ (1 : Matrix κ κ S) + 1 ⊗ₖ B') -
        (B ⊗ₖ (1 : Matrix κ κ S) + 1 ⊗ₖ B') * (A ⊗ₖ (1 : Matrix κ κ S) + 1 ⊗ₖ A') := by
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

private theorem tensorPowerLie_cons [DecidableEq ι] {m : ℕ} (i j : ι) (s t : Fin m → ι) :
    tensorPowerLie (m + 1) A (Fin.cons i s) (Fin.cons j t) =
      (if s = t then A i j else 0) + if i = j then tensorPowerLie m A s t else 0 := by
  simp only [tensorPowerLie, Matrix.of_apply, Fin.sum_univ_succ, Fin.update_cons_zero,
    ← Fin.cons_update, Fin.cons_inj, Fin.cons_zero, Fin.cons_succ]
  simp [ite_and, @eq_comm _ s t, @eq_comm _ i j]

end Matrices

theorem Construction.lieAct_add (c : Construction) (N N' : Matrix (Fin n) (Fin n) S) :
    c.lieAct (N + N') = c.lieAct N + c.lieAct N' := by
  induction c with
  | unit => exact (add_zero _).symm
  | self => rfl
  | dual c ih => simp only [lieAct, ih, Matrix.transpose_add, neg_add]
  | sum c c' ih ih' => simp [lieAct, ih, ih', Matrix.fromBlocks_add]
  | tensor c c' ih ih' =>
    simp only [lieAct, ih, ih', Matrix.add_kronecker, Matrix.kronecker_add]
    exact add_add_add_comm _ _ _ _

private theorem Construction.lieAct_sub (c : Construction) (N N' : Matrix (Fin n) (Fin n) S) :
    c.lieAct (N - N') = c.lieAct N - c.lieAct N' := by
  rw [eq_sub_iff_add_eq, ← c.lieAct_add, sub_add_cancel]

theorem Construction.lieAct_smul (c : Construction) (a : S) (N : Matrix (Fin n) (Fin n) S) :
    c.lieAct (a • N) = a • c.lieAct N := by
  induction c with
  | unit => simp [lieAct]
  | self => rfl
  | dual c ih => simp [lieAct, ih]
  | sum c c' ih ih' => simp [lieAct, ih, ih', Matrix.fromBlocks_smul]
  | tensor c c' ih ih' => simp [lieAct, ih, ih', Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem Construction.lieAct_map {F : Type} [FunLike F S T] [AddMonoidHomClass F S T]
    (c : Construction) (f : F) (N : Matrix (Fin n) (Fin n) S) :
    c.lieAct (N.map f) = (c.lieAct N).map f := by
  induction c with
  | unit => simp [lieAct]
  | self => rfl
  | dual c ih =>
    ext i j
    simp [lieAct, ih]
  | sum c c' ih ih' => simp [lieAct, ih, ih', Matrix.fromBlocks_map]
  | tensor c c' ih ih' =>
    ext i j
    simp [lieAct, ih, ih', Matrix.one_apply, apply_ite f]

private theorem Construction.lieAct_commutator (c : Construction)
    (N N' : Matrix (Fin n) (Fin n) S) :
    c.lieAct (N * N' - N' * N) = c.lieAct N * c.lieAct N' - c.lieAct N' * c.lieAct N := by
  induction c with
  | unit => exact (sub_self _).symm
  | self => rfl
  | dual c ih =>
    rw [lieAct, ih]
    exact neg_transpose_commutator (c.lieAct N) (c.lieAct N')
  | sum c c' ih ih' =>
    rw [lieAct, ih, ih']
    exact fromBlocks_commutator (c.lieAct N) (c.lieAct N') (c'.lieAct N) (c'.lieAct N')
  | tensor c c' ih ih' =>
    rw [lieAct, ih, ih']
    exact kroneckerSum_commutator (c.lieAct N) (c.lieAct N') (c'.lieAct N) (c'.lieAct N')

theorem IsConnection.lieAct {k : Type} [Field k] [Algebra k S]
    {A : Derivation k S S → Matrix (Fin n) (Fin n) S} (hA : IsConnection A) (c : Construction) :
    IsConnection fun D => c.lieAct (A D) where
  add D D' := by rw [hA.add, c.lieAct_add]
  smul a D := by rw [hA.smul, c.lieAct_smul]
  lie D D' := by
    rw [hA.lie, c.lieAct_add, c.lieAct_commutator, c.lieAct_sub, c.lieAct_map D, c.lieAct_map D']

theorem Construction.exists_tensorPower (c : Construction) (n m : ℕ) :
    ∃ (c' : Construction) (e : c'.Index n ≃ (Fin m → c.Index n)),
      ∀ (S : Type) [CommRing S] (N : Matrix (Fin n) (Fin n) S),
        c'.lieAct N = (tensorPowerLie m (c.lieAct N)).submatrix e e := by
  induction m with
  | zero =>
    refine ⟨unit, Equiv.ofUnique Unit _, fun S _ N => ?_⟩
    ext i j
    simp [lieAct, tensorPowerLie]
  | succ m ih =>
    obtain ⟨c', e, he⟩ := ih
    refine ⟨tensor c c', ((Equiv.refl _).prodCongr e).trans (Fin.consEquiv fun _ => c.Index n),
      fun S _ N => ?_⟩
    ext ⟨i, s⟩ ⟨j, t⟩
    refine Eq.trans ?_ (tensorPowerLie_cons (c.lieAct N) i j (e s) (e t)).symm
    simp [lieAct, he, Matrix.one_apply]

end GrothendieckKatz
