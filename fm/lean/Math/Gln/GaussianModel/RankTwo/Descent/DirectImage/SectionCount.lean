import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {L : Lin} [Tensor L] {k : SubField L} {R T : Set Site} {U N A P B I K J F Z C : L.Sub Unit} {Λ H : ℝ}

theorem rankModulo_inf_sup_of_indep (l : Z ≤ F) (f : Indep F B) (a : Indep A B) : exc Z (F ⊓ A ⊔ B) = exc Z (A ⊔ B) := by
  have := inf_sup_pow f a
  rw [pow_unit] at this
  rw [this, excess_inf_right_of_le₂ (le_sup_of_le_left l)]

theorem rankModulo_sup_eq_mul_corank (n : Indep N B) (a : Indep A B) : exc N (A ⊔ B) = exc N A * (1 - rk B) := by
  simpa [excess_sup_eq_add₅, excess_eq_zero₂.2] using excess_sup_pow₂ n a

theorem rankModulo_inf_eq_mul_rk (n : Indep N U) (a : Indep A U) : exc (N ⊓ U) A = exc N A * rk U := by
  rw [← excess_inf_right_of_le₂ inf_le_right, inf_comm U]
  simpa using excess_inf_pow₃ n a

theorem rankModulo_inf_inf_eq_rk_mul (n : Indep N U) (a : Indep A U) : exc (U ⊓ N) (U ⊓ A) = rk U * exc N A := by
  rw [excess_inf_right_of_le₂ inf_le_left, inf_comm, rankModulo_inf_eq_mul_rk n a, mul_comm]

theorem inf_sup_miss (d : F ⊓ C = ⊥) (l : A ≤ F) : F ⊓ (A ⊔ C) = A := by
  rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm, d, sup_bot_eq]

variable [Complete L]

theorem mul_rank_le (r : k.Rich) (l : 0 ≤ Λ) (ku : k U) (kn : k N) (kk : k K) (u : On Rᶜ U) (n : On R N) (a : On R A) :
    Λ * exc (U ⊓ N) (A ⊔ K) ≤ exc (U ⊓ N) K + rk U * (Λ * exc N A - rawHull k Λ N A) := by
  have h := mul_exc_sub_unnormalisedHull_anti (k.inf kn ku) l (le_sup_left : A ≤ A ⊔ K)
  have g := rawHull_le (N := N ⊓ U) (A := A ⊔ K) l kk
  rw [excess_eq_zero₂.2 (le_sup_right : K ≤ A ⊔ K)] at g
  rw [unnormalisedHull_inf_const r l kn ku n a u, excess_inf_eq_mul_rk₂ n a u] at h
  rw [inf_comm]; linarith

theorem count (r : k.Rich) (l : 0 ≤ Λ) (ku : k U) (kn : k N) (kp : k P) (ki : k I) (kk : k K) (kj : k J) (li : I ≤ U ⊓ N) (lk : K ≤ U ⊓ N)
    (u : On T U) (n : On T N) (a : On T A) (i : On T I) (o : On T K) (p : On Tᶜ P) (b : On Tᶜ B) (un : Indep N U) (ua : Indep A U) (uj : Indep J U)
    (h : H ≤ rawHull k Λ P B) :
    exc (I ⊓ P) (U ⊓ J ⊔ K ⊓ P) ≤ H * exc I (A ⊔ K) + rk U * (exc (N ⊓ P) J + 2 * Λ * exc J (A ⊔ B) - H * exc N A) := by
  have low {X Y W : L.Sub Unit} (kx : k X) (kw : k W) (x : On T X) (y : On T Y) (w : W ≤ Y) :
      H * exc X (A ⊔ Y) ≤ exc (X ⊓ P) (U ⊓ J ⊔ W) + Λ * (exc J (A ⊔ B) * rk U) := by
    have := le_unnormalisedHull_inf_sup (S := Tᶜ) (B := A ⊔ Y) r l kp kx p b (by sites) (by sites)
    refine ((mul_le_mul_of_nonneg_right h (exc_nonneg ..)).trans this).trans ((rawHull_le l (k.sup (k.inf ku kj) kw)).trans ?_)
    rw [inf_comm P, ← rankModulo_inf_eq_mul_rk uj (by sites), excess_sup_eq_add₅, excess_eq_zero₂.2 (by order : W ≤ B ⊔ (A ⊔ Y)), zero_add, inf_comm J]
    gcongr _ + _ * exc _ ?_
    order
  have e₁ := low (Y := ⊥) (W := ⊥) kk k.bot o (by sites) le_rfl
  have e₂ := low (Y := K ⊔ I) (k.inf ku kn) (k.sup (k.inf kk kp) (k.inf ki kp)) (by sites) (by sites) (sup_le_sup inf_le_left inf_le_left)
  rw [← sup_assoc, ← sup_assoc, exc_sup_eq_sub_of_le li, exc_sup_eq_sub_of_le lk, exc_sup_eq_sub_of_le (inf_le_inf_right P li), exc_sup_eq_sub_of_le (inf_le_inf_right P lk), inf_assoc,
    rankModulo_inf_inf_eq_rk_mul (by sites) uj, inf_comm U N, rankModulo_inf_eq_mul_rk un ua] at e₂
  simp only [sup_bot_eq] at e₁
  linarith

end RankTwoForms.Descent.Image
