import Gln.GaussianModel.RankTwo.Points.Grid.LengthComparison
import Gln.GaussianModel.RankTwo.Points.Values.Products
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α β : Type} {Θ : ℝ} {s : Finset β}

theorem lenAt_eq_mul_excess (p : 0 < Θ) (X) (E : β → K.Sub Unit) : Points.Grid.lenAt s Θ (lat X) E = Θ * exc (redMod Θ X) (s.inf fun j => redMod Θ (E j)) := by
  have : fibMod Θ (s.inf fun j => ball Θ ⊔ sub (E j)) = s.inf fun j => redMod Θ (E j) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ h => rw [inf_cons, inf_cons, fibMod_inf le_sup_left, h, sup_comm, fibMod_sup_ball, fibMod_sub]
  rw [← this, ← fibMod_sub, excess_fibMod, mul_div_cancel₀ _ p.ne', sup_eq_left.2 (Points.Grid.ball_le_inf ..)]; rfl

theorem lenAt_le_add (p : 0 < Θ) (X) {E E' : β → K.Sub Unit} {ε} (h : ∀ j, dist (E j) (E' j) ≤ ε) :
    Points.Grid.lenAt s Θ (lat X) E' ≤ Points.Grid.lenAt s Θ (lat X) E + Θ * (#s * ε) := by
  rw [lenAt_eq_mul_excess p, lenAt_eq_mul_excess p, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((excess_triangle₄ _ (s.inf fun j => redMod Θ (E j)) _).trans (add_le_add le_rfl ?_)) p.le
  refine (exc_finsetInf_le_sum₂ ..).trans (nsmul_eq_mul #s ε ▸ sum_le_card_nsmul _ _ _ fun j _ => ?_)
  grw [← excMod_eq_excess _ _ p, reducedExcess_le_excess _ _ p, excess_le_dist₂, h]

theorem lenAt_perm (p : 0 < Θ) (g X) (E : β → K.Sub Unit) : Points.Grid.lenAt s Θ (lat (perm g X)) (perm g <| E ·) = Points.Grid.lenAt s Θ (lat X) E := by
  rw [lenAt_eq_mul_excess p, lenAt_eq_mul_excess p, ← (perm g).excess_hom_eq (redMod Θ X)]; simp

theorem redMod_sup (p : 0 < Θ) {X Y : K.Sub Unit} (h : red (X ⊔ Y) = red X ⊔ red Y) : redMod Θ (X ⊔ Y) = redMod Θ X ⊔ redMod Θ Y :=
  .symm <| eq_of_le_of_rk_le (sup_le (Lax.mono _ le_sup_left) (Lax.mono _ le_sup_right)) <| by
    simpa [excMod_eq_excess _ _ p, exc, ← h] using red_le_excMod X Y p

theorem excess_comap_eq_map {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : exc X (Y.comap f) = exc (X.map f) Y := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (show ker f ≤ Y.comap f from comap_mono f bot_le)] at this
  linarith [excess_eq_rank_sub_rank_inf₂ X (Y.comap f), excess_eq_rank_sub_rank_inf₂ (X.map f) Y, rk_exact f X]

theorem exists_length_eq_sub_tests (α β : Type) [Fintype α] [Fintype β] : ∃ f g : Mat ((Σ _ : β, (Σ _ : α, Unit) ⊕ Unit) ⊕ Unit) (Σ _ : β, Unit),
    ∀ {K : Lin} [Tensor K] [ValuedField K] {Θ} (X) (E : β → K.Sub Unit) (A : β → α → K.Sub Unit), 0 < Θ → (∀ j, Indep (E j) (univ.sup (A j))) →
      (∀ j, Pairwise fun a b => Indep (A j a) (A j b)) → letI Z := (Lin.Sub.sigma fun j => (Lin.Sub.sigma (A j)).prod (E j)).prod X
        Points.Grid.lenAt univ Θ (lat X) (fun j => E j ⊔ univ.sup (A j)) = Θ * (test Θ f Z - test Θ g Z) := by
  let u : Mat (Σ _ : β, (Σ _ : α, Unit) ⊕ Unit) (Σ _ : β, Unit) := .sigma fun _ => .comp (.fst + .snd) ((Points.Stable.sumMat α).prod 1)
  let d : Mat Unit (Σ _ : β, Unit) := .pull fun _ => ()
  have sum {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : Mat ι μ) (g : Mat κ μ) (X : L.Sub ι) (Y) :
      (X.prod Y).map (.comp (.fst + .snd) (f.prod g)) = X.map f ⊔ Y.map g := by rw [Lin.Sub.sup_eq_map, Lin.Sub.prod_map, Lin.Sub.map_map]
  refine ⟨.comp (.fst + .snd) (u.prod d), .comp (.fst + .snd) (u.prod 0), fun {K _ _ Θ} X E A p i k => ?_⟩
  have : (univ.inf fun j => redMod Θ (E j ⊔ univ.sup (A j))) = (Lin.Sub.sigma fun j => (univ.sup fun a => redMod Θ (A j a)) ⊔ redMod Θ (E j)).comap d := by
    have (j) (s : Finset α) : redMod Θ (s.sup (A j)) = s.sup fun a => redMod Θ (A j a) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s n h => rw [sup_cons, sup_cons, ← h, redMod_sup p (by rw [← sup_cons n, red.map_finsetSup (k j), red.map_finsetSup (k j), sup_cons])]
    simp only [redMod_sup p (red.map_sup_of_indep (i _)), this, sup_comm (redMod Θ (E _))]
    ext; simp [d]
  rw [lenAt_eq_mul_excess p, this, excess_comap_eq_map, test_eq_rk, test_eq_rk]
  simp [sum, u, ← sigma_map, ← Points.Stable.sup_eq_map_sum, exc, sup_comm]

end RankTwoForms.Integers.Dense.Columns
