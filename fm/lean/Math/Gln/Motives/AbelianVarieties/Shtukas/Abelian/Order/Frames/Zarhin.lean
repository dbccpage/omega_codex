import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.PolarisationCriterion
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Casimir

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Polynomial Filter Finset
open scoped Kronecker

theorem exists_four (m : ℕ) : ∃ a : Matrix (Fin 4) (Fin 4) ℤ,
    aᵀ * a = (m : ℤ) • 1 ∧ a * aᵀ = (m : ℤ) • 1 ∧ ∀ k l, |a k l| ≤ m := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares m
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], ?_, ?_, fun k l => ?_⟩
  · ext k l
    rw [Matrix.smul_apply]
    fin_cases k <;> fin_cases l <;> simp [mul_apply, Fin.sum_univ_four] <;> ring
  · ext k l
    rw [Matrix.smul_apply]
    fin_cases k <;> fin_cases l <;> simp [mul_apply, Fin.sum_univ_four] <;> ring
  have (x : ℕ) : (x : ℤ) ≤ x ^ 2 := Int.le_self_sq _
  fin_cases k <;> fin_cases l <;> simp <;> linarith [this a, this b, this c, this d]

def four (m : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := (exists_four m.natAbs).choose

variable {h g : ℕ} {c₀ : ℝ} {w : Weil h c₀} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {I : Index}

set_option linter.unusedSectionVars false

theorem modM_kronecker {A : I → Matrix ι ι ℤ} {B : I → Matrix κ κ ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) :
    HasModerateEntries fun i => A i ⊗ₖ B i := fun x y => (moderateIntegerSequences I).mul_mem (a x.1 y.1) (b x.2 y.2)

theorem Rel.transpose {F V : Matrix ι ι ℤ} (r : Rel w F V) : Rel w Fᵀ Vᵀ :=
  r.op.map (transposeRingEquiv ι ℤ).symm.toRingHom

theorem Pos.reindex {F ψ : Matrix ι ι ℤ} (pos : Pos w F ψ) (e : ι ≃ κ) : Pos w (reindex e e F) (reindex e e ψ) :=
  fun z hz t ne eq => by
    convert pos z hz (t ∘ e) (fun k => ne (e.surjective.injective_comp_right k)) (funext fun a => by
      simpa [act_apply, ← e.sum_comp] using congrFun eq (e a)) using 2
    simp [form_eq, ← e.sum_comp]

theorem Pos.kronecker {F ψ : Matrix ι ι ℤ} (pos : Pos w F ψ) (det : ψ.det ≠ 0) :
    Pos w (F ⊗ₖ (1 : Matrix κ κ ℤ)) (ψ ⊗ₖ 1) := by
  refine pos.pull (fun k : κ => .of fun a b => if b.2 = k then if a = b.1 then 1 else 0 else 0) (fun k => ?_) one_pos ?_
    (by simp [det_kronecker, det])
  · ext a ⟨b, l⟩
    simp [mul_apply, one_apply, Fintype.sum_prod_type]
  · ext ⟨a, k⟩ ⟨b, l⟩
    simp [mul_apply, one_apply, Matrix.sum_apply]

abbrev Eight (ι : Type) := (ι × Fin 4) ⊕ (ι × Fin 4)

def zarhinDiagonal (A B : Matrix ι ι ℤ) : Matrix (Eight ι) (Eight ι) ℤ := fromBlocks (A ⊗ₖ 1) 0 0 (B ⊗ₖ 1)

def zarhinPolarisation (ψ ψ' : Matrix ι ι ℤ) (a : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Eight ι) (Eight ι) ℤ :=
  fromBlocks (-(ψ' ⊗ₖ 1)) (-(1 ⊗ₖ aᵀ)) (1 ⊗ₖ a) (ψ ⊗ₖ 1)

theorem neg_kron (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp

theorem kron_transpose (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

section
variable {ψ ψ' F V : Matrix ι ι ℤ} {a : Matrix (Fin 4) (Fin 4) ℤ} {m : ℤ}

theorem zarhinPolarisation_mul (e : ψ * ψ' = m • 1) (e' : ψ' * ψ = m • 1) (s : aᵀ * a = (m - 1) • 1) (s' : a * aᵀ = (m - 1) • 1) :
    zarhinPolarisation ψ ψ' a * zarhinPolarisation ψ' ψ a = 1 := by
  simp only [zarhinPolarisation, fromBlocks_multiply, neg_mul, mul_neg, ← mul_kronecker_mul, one_mul, mul_one, e, e', s, s',
    smul_kronecker, kronecker_smul, one_kronecker_one, ← fromBlocks_one]
  congr 1 <;> module

theorem Pos.zarhinPolarisation_pos (pos : Pos w F ψ) (det : ψ.det ≠ 0) (hm : 0 < m) (e : ψ * ψ' = m • 1) (e' : ψ' * ψ = m • 1)
    (s : aᵀ * a = (m - 1) • 1) (s' : a * aᵀ = (m - 1) • 1) (alt : ψ'ᵀ = -ψ') (c : F * ψ' = ψ' * Vᵀ) :
    Pos w (zarhinDiagonal Vᵀ F) (zarhinPolarisation ψ ψ' a) := by
  refine (pos.kronecker (κ := Fin 4) det).pull ![fromCols (ψ' ⊗ₖ 1) 0, fromCols (ψ' ⊗ₖ a) (m • 1)] ?_ (mul_pos hm hm) ?_
    (det_ne_zero_of_right_inverse (zarhinPolarisation_mul e e' s s'))
  · simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one, zarhinDiagonal, mul_fromCols, fromCols_mul_fromBlocks,
      ← mul_kronecker_mul, c, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, smul_mul_assoc, mul_smul_comm,
      and_self]
  · simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, WeilPolynomialFrames.zarhinPolarisation, transpose_fromCols, fromRows_mul,
      kron_transpose, transpose_smul, transpose_one, transpose_zero, mul_fromCols, fromRows_fromCols_eq_fromBlocks,
      fromCols_fromRows_eq_fromBlocks,
      fromBlocks_add, fromBlocks_smul, ← mul_kronecker_mul, alt, neg_mul, mul_one, one_mul, mul_zero, zero_mul,
      smul_mul_assoc, mul_smul_comm, e, e', s, smul_kronecker, kronecker_smul, neg_kron, mul_neg]
    congr 1 <;> simp only [smul_neg, smul_smul, zero_add] <;> module

end

variable (e : Eight ι ≃ HomologyBasisIndex g)

def blkHom : Matrix ι ι ℤ × Matrix ι ι ℤ →+* Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ := (reindexAlgEquiv ℤ ℤ e).toRingHom.comp
  { toFun A := zarhinDiagonal A.1 A.2
    map_one' := by simp [zarhinDiagonal]
    map_mul' _ _ := by simp [zarhinDiagonal, fromBlocks_multiply, ← mul_kronecker_mul]
    map_zero' := by simp [zarhinDiagonal]
    map_add' _ _ := by simp [zarhinDiagonal, fromBlocks_add, add_kronecker] }

theorem blkHom_apply (A B : Matrix ι ι ℤ) : blkHom e (A, B) = reindex e e (zarhinDiagonal A B) := rfl

theorem blk_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : blk A B = blkHom (eight n) (A, B) := by
  rw [blkHom_apply, zarhinDiagonal, kronecker_one, kronecker_one, blk]

theorem modM_blocks {A B C D : I → Matrix (ι × Fin 4) (ι × Fin 4) ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) (c : HasModerateEntries C) (d : HasModerateEntries D) :
    HasModerateEntries fun i => reindex e e (fromBlocks (A i) (B i) (C i) (D i)) := fun x y => by
  simp only [reindex_apply, submatrix_apply]
  rcases e.symm x with x | x <;> rcases e.symm y with y | y
  exacts [a x y, b x y, c x y, d x y]

theorem modM_blk {A B : I → Matrix ι ι ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) : HasModerateEntries fun i => blkHom e (A i, B i) :=
  modM_blocks e (modM_kronecker a (modM_const _)) (modM_const _) (modM_const _) (modM_kronecker b (modM_const _))

def zarhinMatrix (ψ : Matrix ι ι ℤ) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ :=
  reindex e e (zarhinPolarisation ψ (ψ.det • ψ.adjugate) (four (ψ.det * ψ.det - 1)))

theorem modM_zarhinMatrix {ψ : I → Matrix ι ι ℤ} (m : HasModerateEntries ψ) : HasModerateEntries fun i => zarhinMatrix e (ψ i) := by
  have d := mod_det m
  have a : HasModerateEntries fun i => four ((ψ i).det * (ψ i).det - 1) := fun k l =>
    (Index.Moderate.abs (sub_mem (mul_mem d d) (one_mem _) : _ ∈ moderateIntegerSequences I)).of_le (.of_forall fun i => by
      have := (exists_four ((ψ i).det * (ψ i).det - 1).natAbs).choose_spec.2.2 k l
      exact_mod_cast this.trans_eq (Int.natCast_natAbs _))
  exact modM_blocks e (modM_neg (modM_kronecker (modM_smul d (modM_adjugate m)) (modM_const _)))
    (modM_neg (modM_kronecker (modM_const _) (modM_transpose a))) (modM_kronecker (modM_const _) a)
    (modM_kronecker m (modM_const _))

theorem adj_adjugate {ψ A B : Matrix ι ι ℤ} (a : Aᵀ * ψ = ψ * B) : B * ψ.det • ψ.adjugate = ψ.det • ψ.adjugate * Aᵀ := by
  have : ψ.adjugate * ψ * B * ψ.adjugate = ψ.adjugate * Aᵀ * (ψ * ψ.adjugate) := by
    rw [mul_assoc _ ψ, ← a]; simp only [mul_assoc]
  simpa only [adjugate_mul, mul_adjugate, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] using this

theorem adj_symm {ψ A B : Matrix ι ι ℤ} (alt : ψᵀ = -ψ) (a : Aᵀ * ψ = ψ * B) : Bᵀ * ψ = ψ * A := by
  simpa [alt] using (congrArg transpose a).symm

theorem zarhinMatrix_adj {ψ A B : Matrix ι ι ℤ} (a : Aᵀ * ψ = ψ * B) :
    (blkHom e (Bᵀ, A))ᵀ * zarhinMatrix e ψ = zarhinMatrix e ψ * blkHom e (Aᵀ, B) := by
  simp only [blkHom_apply, zarhinMatrix, reindex_apply, transpose_submatrix, submatrix_mul_equiv, zarhinDiagonal, zarhinPolarisation,
    fromBlocks_transpose, fromBlocks_multiply, kron_transpose, transpose_transpose, transpose_one, transpose_zero,
    neg_mul, mul_neg, ← mul_kronecker_mul, one_mul, mul_one, zero_mul, mul_zero, a, adj_adjugate a, neg_zero,
    add_zero, zero_add]

variable (w) in
structure Pol (F V ψ : Matrix ι ι ℤ) : Prop where
  rel : Rel w F V
  alt : ψᵀ = -ψ
  adj : Fᵀ * ψ = ψ * V
  pos : Pos w F ψ

theorem Rel.prod {S S' : Type} [Ring S] [Ring S'] {F V : S} {F' V' : S'} (r : Rel w F V) (s : Rel w F' V') :
    Rel w (F, F') (V, V') := by
  have a := map_rel w (RingHom.fst S S') (F, F') (V, V')
  have b := map_rel w (RingHom.snd S S') (F, F') (V, V')
  simp only [RingHom.coe_fst, RingHom.coe_snd, r.rel, s.rel] at a b
  exact ⟨by simp [Prod.ext_iff, r.mul, s.mul], by simp [Prod.ext_iff, r.mul', s.mul'], Prod.ext a b⟩

theorem Rel.blk {F V : Matrix ι ι ℤ} (r : Rel w F V) : Rel w (blkHom e (Vᵀ, F)) (blkHom e (Fᵀ, V)) :=
  (r.symm.transpose.prod r).map _

theorem Pol.deligne {F V ψ : Matrix ι ι ℤ} (P : Pol w F V ψ) :
    ∃ D : DeligneModule g w.p w.P w.j, D.F = blkHom e (Vᵀ, F) ∧ D.ψ = zarhinMatrix e ψ := by
  have det := P.pos.det_ne_zero P.rel.root (sim_of_adj P.adj P.rel.mul')
  have hm := mul_self_pos.2 det
  obtain ⟨s, s', -⟩ := (exists_four (ψ.det * ψ.det - 1).natAbs).choose_spec
  have c := congrArg (· • (1 : Matrix (Fin 4) (Fin 4) ℤ)) (Int.natAbs_of_nonneg (a := ψ.det * ψ.det - 1) (by omega))
  replace s := s.trans c
  replace s' := s'.trans c
  have i : ψ * ψ.det • ψ.adjugate = (ψ.det * ψ.det) • 1 := by rw [mul_smul_comm, mul_adjugate, smul_smul]
  have i' : ψ.det • ψ.adjugate * ψ = (ψ.det * ψ.det) • 1 := by rw [smul_mul_assoc, adjugate_mul, smul_smul]
  have alt' : (ψ.det • ψ.adjugate)ᵀ = -(ψ.det • ψ.adjugate) := by
    have := congrArg (fun A => ψ.adjugate * Aᵀ) (adjugate_mul ψ)
    rw [transpose_mul] at this
    simp only [ P.alt, ← mul_assoc, mul_neg, neg_mul, adjugate_mul, transpose_smul, transpose_one,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at this
    rw [transpose_smul, ← this, neg_neg]
  have alt : (zarhinMatrix e ψ)ᵀ = -zarhinMatrix e ψ := by
    simp only [zarhinMatrix, transpose_reindex, zarhinPolarisation, fromBlocks_transpose, transpose_neg, kron_transpose, alt', P.alt,
      transpose_one, transpose_transpose, neg_kron]
    change _ = reindex e e (-fromBlocks _ _ _ _)
    simp only [fromBlocks_neg, neg_neg]
  have r := P.rel.blk e
  have sim := sim_of_adj (zarhinMatrix_adj e P.adj) r.mul'
  refine ⟨⟨_, _, r.root, alt, ?_, sim, ((P.pos.zarhinPolarisation_pos det hm i i' s s' alt'
    (adj_adjugate (adj_symm P.alt P.adj))).reindex e).real r.root sim⟩, rfl, rfl⟩
  refine Int.eq_one_of_dvd_one (det_alt_nonneg alt) ?_
  rw [zarhinMatrix, det_reindex_self]
  exact (isUnit_det_of_right_inverse (zarhinPolarisation_mul i i' s s')).dvd

end ShtukaTheory.Abelian.Order.WeilPolynomialFrames
