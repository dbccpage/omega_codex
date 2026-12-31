import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.FunctionField

namespace RankTwoForms.Surf.SlopeBound
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Descent.Product

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B A' B' : (Fun k).Sub Unit} {μ μ' : ℝ} {R : Set Site}

theorem mul (h : S.SlopeBound (1, 0) A B μ) (h' : S.SlopeBound (1, 0) A' B' μ') (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) (a' : S.V.Subsheaf A')
    (b' : S.V.Subsheaf B') (l : A ≤ B) (l' : A' ≤ B') (o : On R A ∧ On R B) (o' : On Rᶜ A' ∧ On Rᶜ B') :
    S.SlopeBound (1, 0) (A ⊔ A') (A ⊔ A' ⊔ B ⊓ B') (μ + μ') := fun Y y lo hi => by
  have e := Chern.sup a a' (by obtain ⟨o, -⟩ := o; obtain ⟨o', -⟩ := o'; indep)
  have left : Y ≤ B ⊔ A' := by order
  have right : Y ≤ B' ⊔ A := by order
  obtain ⟨A, rfl⟩ := S.V.field.exists_incl a.1
  obtain ⟨B, rfl⟩ := S.V.field.exists_incl b.1
  obtain ⟨A', rfl⟩ := S.V.field.exists_incl a'.1
  obtain ⟨B', rfl⟩ := S.V.field.exists_incl b'.1
  obtain ⟨Y, rfl⟩ := S.V.field.exists_incl y.1
  rw [e, dot_add_right, dot_smul_right, dot_smul_right, dot_chern y]
  simp only [SitedFieldEmbedding.on_iff, ← Hom.map_sup, Emb.le_iff, Emb.rk_eq] at o o' lo left right ⊢
  obtain ⟨x, x', s⟩ := exists_shade (Flag.factors_on (S := R) disjoint_compl_right) Y
  choose u u' f f' c using fun i => s.hasHeight i (y.2 i)
  have p := s.slopeBound f h a o.1 o'.1 o.2 lo left
  have q := s.symm.slopeBound f' h' a' o'.1 o.1 o'.2 (sup_comm A A' ▸ lo) right
  simp only [Fin.sum_univ_two, sup_comm A'] at p q ⊢; linarith [c 0, c 1]

theorem sup (h : S.SlopeBound (1, 0) A ⊤ μ) (h' : S.SlopeBound (1, 0) A' ⊤ μ') (a : S.V.Subsheaf A) (a' : S.V.Subsheaf A') (o : On R A) (o' : On Rᶜ A') :
    S.SlopeBound (1, 0) (A ⊔ A') ⊤ (μ + μ') := by
  simpa using h.mul h' a (Class.top _) a' (Class.top _) le_top le_top ⟨o, Class.top _⟩ ⟨o', Class.top _⟩

end RankTwoForms.Surf.SlopeBound
