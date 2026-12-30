import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Cube
import Gln.GaussianModel.MaassForms.AdicConstants.Calculus

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open GaussianFoundations Maass Maass.Adic Matrix
open scoped Kronecker

variable {σ : Scale} {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {ι : σ → Type} [∀ i, Fintype (ι i)] {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {T : Fin 3 → Frame K G P} {α : Fin 3 → σ → Type}

def triple (J : ∀ j i, Matrix (α j i) (ι i) F) (i : σ) : Matrix (∀ j, α j i) (Fin 3 → ι i) F := .of fun p k => ∏ j, J j i (p j) (k j)

def split (β : Fin 3 → Type) : (∀ j, β j) ≃ (β 0 × β 1) × β 2 where
  toFun k := ((k 0, k 1), k 2)
  invFun | p, 0 => p.1.1 | p, 1 => p.1.2 | p, 2 => p.2
  left_inv k := by ext j; fin_cases j <;> rfl

omit [IsUltrametricDist F] [∀ i, Fintype (ι i)] in
theorem triple_eq (J : ∀ j i, Matrix (α j i) (ι i) F) : triple J = fun i => (J 0 i ⊗ₖ J 1 i ⊗ₖ J 2 i).submatrix (split (α · i)) (split fun _ => ι i) := by
  ext i p k; exact Fin.prod_univ_three fun j => J j i (p j) (k j)

omit [IsUltrametricDist F] [∀ i, Fintype (ι i)] in
theorem bounded_triple {J : ∀ j i, Matrix (α j i) (ι i) F} (b : ∀ j, Bounded (J j)) : Bounded (triple J) :=
  triple_eq J ▸ (((b 0).kronecker (b 1)).kronecker (b 2)).submatrix _ _

theorem exists_chart {R : Fin 3 → Chart ι} (a : Apart T) (s : ∀ j, (T j).sites = (R j).sites) {α : Divisor G P → σ → Type}
    {J : ∀ B i, Matrix (α B i) (ι i) F} (b : ∀ B, Bounded (J B)) (h : ∀ j B, (T j).K B = 𝒜.ker (R j) (Kills (J B))) (z : ∀ x, Kills (J 0) x) :
    ∃ S : Chart fun i => Fin 3 → ι i, S.sites = support T ∧ 𝒜.top S = cell T 0 ∧ ∀ B, box T B = 𝒜.ker S (Kills (triple fun j => J (B j))) := by
  simp only [Apart, s, Finset.disjoint_coe] at a
  have d : Disjoint ((R 0).tens (R 1) a.1).sites (R 2).sites := Finset.disjoint_union_left.2 a.2
  let S := Chart.tens _ _ d
  let e (i) := (split fun _ => ι i).toEmbedding
  have t : 𝒜.top (S.comap e) = 𝒜.top S := (top_comap ..).trans <| ker_eq_top _ _ fun _ _ _ => .of_forall fun _ u => (u.2 (Equiv.surjective _ _)).elim
  have z (j) : (T j).K 0 = 𝒜.top (R j) := (h j 0).trans (ker_eq_top _ _ fun x _ => z x)
  refine ⟨S.comap e, by simp [S, support, s, Set.union_assoc], by rw [t]; simp [S, top_tens, cell, z], fun B => ?_⟩
  rw [ker_comap _ _ _ (isCond_kills (bounded_triple fun _ => b _)), t, inf_eq_right.2 (ker_le_top ..)]
  trans 𝒜.ker S (Kills fun i => J (B 0) i ⊗ₖ J (B 1) i ⊗ₖ J (B 2) i)
  · rw [ker_kronecker _ _ _ _ ((b _).kronecker (b _)) (b _), ker_kronecker _ _ _ _ (b _) (b _), top_tens]
    simp only [box, cell, cons_val, z, ← h]
    have := on_top 𝒜 (R 0); have := on_top 𝒜 (R 1); have := on_top 𝒜 (R 2)
    simp only [← Finset.disjoint_coe] at a; obtain ⟨_, _, _⟩ := a
    rw [Indep.sup_inf (by sites [s 0 ▸ (T 0).on_K (B 0)]) (by sites [s 1 ▸ (T 1).on_K (B 1)])]
  · refine ker_congr _ _ fun x _ => forall_congr' fun C => Filter.eventually_congr (.of_forall fun i => ?_)
    rw [← (split fun j => α (B j) i).forall_congr_right]
    simp only [triple_eq, submatrix_mulVec_equiv, Function.comp_def, e, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

end SteinbergRankThree.Coordinates.Cube
