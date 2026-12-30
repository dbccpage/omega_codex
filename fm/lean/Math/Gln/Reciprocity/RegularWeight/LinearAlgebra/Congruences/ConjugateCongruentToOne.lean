import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugateCongruentToOne
variable {l : ℕ} [Fact l.Prime]
def Triv (p b : ℕ) [Fact p.Prime] {d : ℕ} (X : Matrix (Fin d) (Fin d) (Ol p)) : Prop :=
  ∀ i j, (X - 1) i j ∈ Ideal.span {(p : Ol p) ^ b}
theorem ent_mem {α β γ δ' : Type} [Fintype β] [Fintype γ] (I : Ideal (Ol l))
    (A : Matrix α β (Ol l)) (M : Matrix β γ (Ol l)) (A' : Matrix γ δ' (Ol l)) (hM : ∀ x y, M x y ∈ I) (i : α) (j : δ') :
    (A * M * A') i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun c' _ => Ideal.mul_mem_left _ _ (hM _ _))
theorem cancel (b N K : ℕ) (hK : b + 2 * N ≤ K) (y c : Ol l) (hc : c ∈ Ideal.span {(l : Ol l) ^ K})
    (hy : (l : Ql l) ^ (2 * N) * (y : Ql l) = (c : Ql l)) : y ∈ Ideal.span {(l : Ol l) ^ b} := by
  obtain ⟨o, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  refine Ideal.mem_span_singleton'.2 ⟨(l : Ol l) ^ (K - b - 2 * N) * o, Subtype.ext ?_⟩
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (2 * N) hl)
  rw [hy]
  have hK' : K = (K - b - 2 * N) + b + 2 * N := by omega
  push_cast
  conv_rhs => rw [hK']
  ring
theorem cong_one {δ : Type} [Fintype δ] [DecidableEq δ] {d : ℕ} (b N K : ℕ) (hK : b + 2 * N ≤ K)
    (Wo : Matrix (Fin d) (Fin d) (Ol l)) (Bq : Matrix (Fin d) δ (Ql l)) (B'q : Matrix δ (Fin d) (Ql l))
    (Z : Matrix δ δ (Ol l)) (hB : ∀ i a, (l : Ql l) ^ N * Bq i a ∈ Ol l) (hB' : ∀ a i, (l : Ql l) ^ N * B'q a i ∈ Ol l)
    (hBB : Bq * B'q = 1) (hW : Wo.map (Ol l).subtype = Bq * Z.map (Ol l).subtype * B'q)
    (hZ : ∀ x y, (Z - 1) x y ∈ Ideal.span {(l : Ol l) ^ K}) (i j : Fin d) :
    (Wo - 1) i j ∈ Ideal.span {(l : Ol l) ^ b} := by
  let Bo : Matrix (Fin d) δ (Ol l) := fun i a => ⟨_, hB i a⟩
  let B'o : Matrix δ (Fin d) (Ol l) := fun a i => ⟨_, hB' a i⟩
  refine cancel b N K hK _ _ (ent_mem _ Bo (Z - 1) B'o hZ i j) ?_
  have hBo : Bo.map (Ol l).subtype = ((l : Ql l) ^ N) • Bq := by ext; rfl
  have hB'o : B'o.map (Ol l).subtype = ((l : Ql l) ^ N) • B'q := by ext; rfl
  have hsub : ∀ M : Matrix δ δ (Ol l), (M - 1).map (Ol l).subtype = M.map (Ol l).subtype - 1 := fun M => by
    have := map_sub ((Ol l).subtype.mapMatrix) M 1
    rw [map_one] at this; exact this
  have hsub' : ∀ M : Matrix (Fin d) (Fin d) (Ol l), (M - 1).map (Ol l).subtype = M.map (Ol l).subtype - 1 := fun M => by
    have := map_sub ((Ol l).subtype.mapMatrix) M 1
    rw [map_one] at this; exact this
  have hW1 : (Wo - 1).map (Ol l).subtype = Bq * ((Z - 1).map (Ol l).subtype) * B'q := by
    rw [hsub, hsub', hW, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBB]
  have e1 : (Bo * (Z - 1) * B'o).map (Ol l).subtype = ((l : Ql l) ^ (2 * N)) • ((Wo - 1).map (Ol l).subtype) := by
    rw [Matrix.map_mul, Matrix.map_mul, hBo, hB'o, hW1, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← pow_add, two_mul]
  have := congrFun (congrFun e1 i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact this.symm
end ConjugateCongruentToOne
end WeightedShifting
