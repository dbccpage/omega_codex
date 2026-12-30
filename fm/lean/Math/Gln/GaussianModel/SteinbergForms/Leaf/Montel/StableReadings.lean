import Mathlib.Data.Matrix.ColumnRowPartitioned
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.BipolarTheorem

noncomputable section
namespace SteinbergForms.Leaf.Montel
open GaussianFoundations Maass RankTwoForms ValuedField MulOpposite Matrix
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap toMap_apply Deep)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {N α ι J J' : Type} [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N] [Fintype ι] [Fintype J] [Fintype J']

theorem act_fromCols (a : Matrix ι J (Bop K)) (b : Matrix ι J' (Bop K)) :
    (toMap (fromCols a b)).act (ball 0) = (toMap a).act (ball 0) ⊔ (toMap b).act (ball 0) := by
  rw [Lin.Sub.sup_eq_map, ← act_prod, ball_prod, ← act_ofMat, ← act_comp]
  congr 1; ext; simp [toMap_apply]

theorem exists_solution (a : Matrix ι J (Bop K)) (b : Matrix ι Unit (Bop K)) (θ) : ∃ x y, (∀ j, ‖y j‖ ≤ 1) ∧ (∀ i, Deep θ (b i () * x - (a *ᵥ y) i)) ∧
    Shrinks x (len ((toMap (fromCols b a)).act (ball 0)) (ball θ) - len ((toMap a).act (ball 0)) (ball θ)) := by
  classical
  have u := Bop.act_toMap_within a; have v := Bop.act_toMap_within b
  obtain ⟨x, s, l⟩ := Shrinks.exists_le (a := toMap b) (Z := (toMap a).act (ball 0) ⊔ ball θ) le_rfl (by within)
  have d : toMap (diagonal fun _ : ι => (Bop.power K θ).1) = scalarMap θ := by
    rw [← Filling.FilledFibreForms.diag_scalarMap]; ext x i; rw [toMap_apply, Fintype.sum_eq_single i fun j h => by simp [h.symm]]; simp [Reduction.ValuationRanks.Valuations.diag_apply]
  obtain ⟨y, o, e⟩ := Setting.exists_mulVec_eq (a := fromCols a (diagonal fun _ => (Bop.power K θ).1)) (x := (b · () * x)) <| by
    rw [act_fromCols, d, show of (fun j _ => b j () * x) = b * of fun _ _ : Unit => x by ext; simp [mul_apply]]
    simpa [Bop.toMap_mul, act_comp, Bop.lattice] using l
  refine ⟨x, y ∘ .inl, fun _ => o _, fun i => ?_, by rwa [act_fromCols, len_sup_eq _ _ _, add_sub_cancel_right]⟩
  simpa [← congrFun e i, fromCols_mulVec, mulVec_diagonal] using (Deep.power θ).mul (Bop.deep_zero_iff.2 (o (.inr i))) (add_zero θ).ge

theorem exists_stable [Nonempty α] (r : ι → N →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (P : α → Set N) {t} (h : ∀ a, ∀ φ ∈ P a, ∀ i, Deep t (r i φ)) (θ) {ε : ℝ} (p : 0 < ε) :
    ∃ a, ∀ b, P b ⊆ P a → ∃ (J : Type) (_ : Fintype J) (S : J → N), (∀ j, S j ∈ P b) ∧ ∀ φ ∈ P a, ∃ (x : Bop K) (y : J → Bop K),
      Shrinks x ε ∧ (∀ j, ‖y j‖ ≤ 1) ∧ ∀ i, Deep θ (r i (op x • φ - ∑ j, op (y j) • S j)) := by
  let Λ (a) := {l | ∃ (J : Type) (_ : Fintype J) (S : J → N), (∀ j, S j ∈ P a) ∧ len ((toMap (of fun i j => r i (S j))).act (ball 0)) (ball θ) = l}
  have B (a) : BddAbove (Λ a) := ⟨len (ball t : K.Mod ι) (ball θ), by
    rintro _ ⟨J, _, S, m, rfl⟩; exact len_mono_left (Bop.act_toMap_le fun i j => h a _ (m j) i) _⟩
  obtain ⟨a, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ a, sSup (Λ a)) p)
  refine ⟨a, fun b s => ?_⟩
  grw [ciInf_le (f := fun a => sSup (Λ a)) ⟨0, Set.forall_mem_range.2 fun a => Real.sSup_nonneg (by rintro _ ⟨_, _, _, -, rfl⟩; exact len_nonneg ..)⟩ b] at l
  obtain ⟨_, ⟨J, _, S, m, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := Λ b) ⟨_, Empty, inferInstance, 0, nofun, rfl⟩ (sub_lt_iff_lt_add.2 l)
  refine ⟨J, inferInstance, S, m, fun φ k => ?_⟩
  obtain ⟨x, y, o, d, e⟩ := exists_solution (of fun i j => r i (S j)) (of fun i _ => r i φ) θ
  refine ⟨x, y, e.mono ?_, o, by simpa [mulVec, dotProduct] using d⟩
  grw [← (sub_lt_comm.1 l).le, sub_le_sub_iff_right]
  exact le_csSup (B a) ⟨Unit ⊕ J, inferInstance, Sum.elim (fun _ => φ) S, Sum.rec (fun _ => k) fun j => s (m j), by congr 3; ext i (_ | _) : 1 <;> rfl⟩

end SteinbergForms.Leaf.Montel
