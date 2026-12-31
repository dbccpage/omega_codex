import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.JointLaw
namespace SteinbergRankThree.Isogeny.Sheaf.Chain
open GaussianFoundations Lin.Sub Finset MeasureTheory
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν} {C C' : Chain K V}

theorem sum_rk_inf_gr_le (h : C ≤ C') (X Y) : ∑ i, (rk (C.gr i X ⊓ C.gr i Y) - rk (C.bot i)) ≤ ∑ i, (rk (C'.gr i X ⊓ C'.gr i Y) - rk (C'.bot i)) := by
  refine sum_le_of_le h (fun A B => rk ((X ⊓ B ⊔ A) ⊓ (Y ⊓ B ⊔ A)) - rk A) (by simp) fun A B _ _ S ⟨_, a, b⟩ => ?_
  have e {A B} (l : A ≤ B) : rk ((X ⊓ B ⊔ A) ⊓ (Y ⊓ B ⊔ A)) = rk (X ⊓ B) - rk (X ⊓ A) + (rk (Y ⊓ B) - rk (Y ⊓ A)) + 2 * rk A - rk (X ⊓ B ⊔ Y ⊓ B ⊔ A) := by
    rw [sup_sup_distrib_right]; linarith [rk_inf_sup_sub l X, rk_inf_sup_sub l Y, rk_sup_add_inf (X ⊓ B ⊔ A) (Y ⊓ B ⊔ A)]
  have m := rk_sup_add_inf (X ⊓ B ⊔ Y ⊓ B ⊔ A) S; rw [sup_assoc _ A, sup_eq_right.2 a] at m
  have : X ⊓ S ⊔ Y ⊓ S ⊔ A ≤ (X ⊓ B ⊔ Y ⊓ B ⊔ A) ⊓ S := le_inf (by gcongr) (by simp [a])
  linarith [e a, e b, e (a.trans b), rk_mono this]

theorem mixing_le_joint (h : C ≤ C') (a b) (x y : Fin C'.n → ℝ) : C.mixing a b ≤
    C'.joint a (fun i _ => max (x i + y i) 0) + C'.joint a (fun i u => max (u - x i) 0) + C'.joint b fun i u => max (u - y i) 0 := by
  let F (a : ι → ℝ) (p q : Fin C'.n → ℝ → ℝ) (i) (u : ℝ) := ∑ w ∈ univ.image a with u ∈ Set.Icc (p i w) (q i w), C'.part i a w
  have k (a p q) : Integrable (fun u => ∑ i, F a p q i u) ∧ (∫ u, ∑ i, F a p q i u) / Fintype.card ι = C'.joint a fun i w => max (q i w - p i w) 0 := by
    have e (i u) : F a p q i u = ∑ w ∈ univ.image a, (Set.Icc (p i w) (q i w)).indicator (fun _ => C'.part i a w) u := by
      simp only [F, sum_filter, Set.indicator_apply]
    have m (i w) : Integrable ((Set.Icc (p i w) (q i w)).indicator fun _ => C'.part i a w) :=
      continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have n (i) := integrable_finsetSum (univ.image a) fun w _ => m i w
    simp only [e]; refine ⟨integrable_finsetSum _ fun i _ => n i, ?_⟩
    simp [integral_finsetSum _ fun i _ => n i, integral_finsetSum _ fun w _ => m _ w, joint, mul_comm]
  obtain ⟨i₁, e₁⟩ := k a (fun i _ => -y i) fun i _ => x i
  obtain ⟨i₂, e₂⟩ := k a (fun i _ => x i) fun _ w => w
  obtain ⟨i₃, e₃⟩ := k b (fun _ w => -w) fun i _ => -y i
  simp only [sub_neg_eq_add, neg_add_eq_sub] at e₁ e₃
  rw [← e₁, ← e₂, ← e₃, ← add_div, ← add_div, ← integral_add' i₁ i₂, ← integral_add' (i₁.add i₂) i₃]
  refine div_le_div_of_nonneg_right (integral_mono_of_nonneg (ae_of_all _ fun u => ?_) ((i₁.add i₂).add i₃)
    (ae_of_all _ fun u => (sum_rk_inf_gr_le h ..).trans ?_)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun i _ => sub_nonneg.2 (rk_mono (le_inf (C.bot_le_gr ..) (C.bot_le_gr ..)))
  simp only [Pi.add_apply, ← sum_add_distrib]; refine sum_le_sum fun i _ => ?_
  have n (a p q) : 0 ≤ F a p q i u := sum_nonneg fun w _ => C'.part_nonneg i a w
  rcases lt_or_ge u (-y i) with s | s
  · refine le_add_of_nonneg_of_le (add_nonneg (n a (fun i _ => -y i) fun i _ => x i) (n a (fun i _ => x i) fun _ w => w)) ?_
    simp only [F, Set.mem_Icc, s.le, and_true, neg_le (b := u), sum_part_ge]; gcongr; exact inf_le_right
  refine le_add_of_le_of_nonneg ?_ (n b (fun _ w => -w) fun i _ => -y i)
  rcases le_total u (x i) with t | t
  · refine le_add_of_le_of_nonneg ?_ (n a (fun i _ => x i) fun _ w => w)
    simp only [F, Set.mem_Icc, s, t, and_true, filter_true, sum_part, size]; gcongr; exact inf_le_left.trans (C'.gr_le_top ..)
  · refine le_add_of_nonneg_of_le (n a (fun i _ => -y i) fun i _ => x i) ?_
    simp only [F, Set.mem_Icc, t, true_and, sum_part_ge]; gcongr; exact inf_le_left

theorem mixing_le [Nonempty ι] (h : C ≤ C') (Z Z' : Cls ν) :
    C.mixing (fun j => (V j).cls.deg Z) (fun j => (V j).cls.deg Z') ≤ √(C'.g.form (Z + Z') (Z + Z')) + C'.gap Z + C'.gap Z' := by
  have m (x : ℝ) : max x 0 ^ 2 ≤ x ^ 2 := by cases le_total x 0 <;> simp [*, sq_nonneg]
  refine (mixing_le_joint h _ _ (fun i => (C'.slope i).deg Z) fun i => (C'.slope i).deg Z').trans (add_le_add_three ?_ ?_ ?_)
  · rw [Law.form, ← C'.joint_left fun j => (V j).cls.deg Z]; exact C'.joint_le_sqrt _ fun i _ => (m _).trans_eq (by rw [Cls.deg_add, sq])
  all_goals exact C'.joint_le_sqrt _ fun i u => (m _).trans_eq (sub_sq_comm ..)
