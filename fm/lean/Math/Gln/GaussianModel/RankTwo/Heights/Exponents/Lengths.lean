import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.BalancedLattices

namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {N X J Γ R P Z Z' A B : K.Sub Unit} {I I' : K.Mod Unit} {S T T' : Set Site} {c m μ : ℝ}

theorem len_scalar (w : I ≲ I' := by within) (h : Apart (sub Z) (I.prod I') := by sites) : len I (I' ⊔ sub Z) = (1 - rk Z) * len I I' := by
  simpa [fibreRank_sup_sub (ball 0) Z, exc] using len_mul_target (ball 0) Z I I' ⊥

theorem len_lat_mul_le (N) (w : I ≲ I' := by within) (h : Apart (sub N) (I.prod I') := by sites) : len (lat N * I) (lat N * I') ≤ len I I' := by
  rw [len_mul_right _ _ _, fibreRank_lat]; exact mul_le_of_le_one_left (len_nonneg ..) (rk_le_one N)

theorem len_solution_le (d : Disjoint S T) (d' : Disjoint (S ∪ T) T') (n : On S N) (p : On T P) (z : On T Z) (z' : On T' Z') (h : 0 ≤ c) (r : R ≤ N)
    (l : lat Γ ≤ lat R ⊔ lat (N ⊓ P)) :
    len (lat Γ) (twist c (lat N) ⊔ sub (B ⊔ (Z ⊔ Z'))) ≤ c * exc R (B ⊔ (Z ⊔ Z')) + (1 - rk Z') * len (lat P) (sub Z ⊔ ball c) := by
  have := lat_mono r; have := lat_mono (inf_le_left (a := N) (b := P))
  grw [len_mono_left l _, len_sup_le _ _ _]
  refine add_le_add (by simpa using len_le_of_sub_le (Y := lat R) (C := B ⊔ (Z ⊔ Z')) h (le_sup_of_le_left (Lax.mono _ (lat_mono r))) le_sup_right) ?_
  have : 0 ≤ 1 - rk Z' := by linarith [rk_le_one Z']
  grw [← len_lat_mul_le N (I := lat P), lat_mul_lat, mul_sup_eq, mul_sub_eq, mul_ball_eq, ← len_scalar]
  exact len_mono_right _ (by simp only [Hom.map_sup, Hom.map_inf]; order)

theorem len_solutions_le (d : Disjoint S T) (d' : Disjoint (S ∪ T) T') (n : On S N) (x : On S X) (o : On S J) (p : On T P) (z : On T Z) (z' : On T' Z')
    (h : 0 ≤ c) (g : Γ ≤ X) (l : X ≤ N) (j : J ≤ N) :
    len (lat X) (lat Γ ⊔ (twist c (lat X) ⊔ sub (Z ⊔ Z'))) ≤ len (lat X ⊓ (lat (N ⊓ P) ⊔ sub (J ⊔ N ⊓ Z))) (lat Γ ⊔ sub Z' ⊔ ball c) +
      (1 - rk Z') * ((1 - rk Z) * len (lat X) (twist c (lat N) ⊔ sub J) + len (ball c) (lat P ⊔ sub Z ⊔ ball (c + c))) := by
  have _ := lat_mono l
  have small := twist_le (lat X) h
  have a : len (lat X) (twist c (lat N) ⊔ sub (J ⊔ N ⊓ Z)) = (1 - rk Z) * len (lat X) (twist c (lat N) ⊔ sub J) := by
    rw [← len_scalar, Hom.map_sup, ← sup_assoc, Hom.map_inf, inf_comm, ← sup_inf_assoc_of_le _ (by simpa), len_inf_of_le (by simpa)]
  have b : len (lat X ⊓ (twist c (lat N) ⊔ sub (J ⊔ N ⊓ Z))) (lat (N ⊓ P) ⊔ sub (J ⊔ N ⊓ Z) ⊔ twist c (lat X)) ≤
      len (ball c) (lat P ⊔ sub Z ⊔ ball (c + c)) := by
    refine (len_mono_right _ (sup_le_sup_left (Lax.mono _ inf_le_left) _) ⟨c, le_sup_right⟩).trans ((len_sup_twist_mono inf_le_right le_rfl h).trans ?_)
    grw [← len_lat_mul_le N (I := ball c), mul_sup_eq, mul_sup_eq, lat_mul_lat, len_sup_of_le (le_sup_of_le_left le_sup_right)]
    simp only [mul_ball_eq, mul_sub_eq, span_lat]
    exact len_mono_right _ (by simp only [Hom.map_sup, twist_twist]; order)
  have t := (len_mono_right (lat X) inf_le_right).trans_eq
    (len_inf_eq (lat X) (twist c (lat N) ⊔ sub (J ⊔ N ⊓ Z)) (lat (N ⊓ P) ⊔ sub (J ⊔ N ⊓ Z) ⊔ twist c (lat X)))
  have : 0 ≤ 1 - rk Z' := by linarith [rk_le_one Z']
  have : Lies (S ∪ T) (lat (N ⊓ P) ⊔ sub (J ⊔ N ⊓ Z)) := by sites
  grw [← a, ← b, ← t]
  generalize lat (N ⊓ P) ⊔ sub (J ⊔ N ⊓ Z) = D at this ⊢
  rw [← len_inf (lat X) (D ⊔ _), ← inf_sup_assoc_of_le _ small, ← len_scalar, add_comm]
  refine (len_triangle _ (lat X ⊓ D ⊔ twist c (lat X) ⊔ sub Z') _ (by within) (by rw [Hom.map_sup]; within)).trans (add_le_add le_rfl ?_)
  rw [Hom.map_sup, len_sup_of_le (by order), len_sup_of_le (by order), ← len_inf_of_le (W := sub X) (Z := _ ⊔ ball c) (inf_le_of_left_le (by simp)),
    sup_assoc, sup_inf_assoc_of_le _ (by simpa), inf_comm _ (sub X), ← lat_mul, mul_sup_eq, mul_ball_eq, mul_sub_eq]
  exact len_mono_right _ (by simp only [Hom.map_inf]; order)

theorem len_quotient_le (g : Γ ≤ X) (l : X ≤ N) (k : A ≤ B) (h : 0 ≤ m) :
    len (lat Γ) (twist m (lat X) ⊔ sub A) ≤ len (lat Γ) (twist c (lat N) ⊔ sub B) +
      (m * exc X A - len (lat X) (twist c (lat N) ⊔ sub B) + len (lat X) (twist (c - m) (lat N) ⊔ sub B)) := by
  have g := lat_mono g; have l := lat_mono l; have k := sub_le_sub_iff_le.2 k
  have t := len_target (lat X) A h
  have s := len_twist_left m (lat X) (twist c (lat N) ⊔ sub B)
  rw [Hom.map_sup, twist_twist, twist_sub, neg_add_eq_sub] at s; rw [span_lat] at t
  have w : lat X ≲ twist c (lat N) ⊔ sub B := by within
  replace k : sub A ≤ twist c (lat N) ⊔ sub B := by order
  generalize twist c (lat N) ⊔ sub B = V at *
  have a := (len_mono_right (lat Γ) inf_le_right).trans_eq (len_inf_eq (lat Γ) V (twist m (lat X) ⊔ sub A))
  linarith [len_mono_left (inf_le_inf_right V g) (twist m (lat X) ⊔ sub A), len_eq_of_le_left (inf_le_left (a := lat X) (b := V)) (twist m (lat X) ⊔ sub A),
    len_mono_right (lat X) (show lat X ⊓ V ⊔ (twist m (lat X) ⊔ sub A) ≤ twist m (lat X) ⊔ V by order), len_eq_of_le_left (twist_le (lat X) h) V]

theorem hullAt_le {P : Type} (w : Weight P) (B : P → K.Sub Unit) (l : X ≤ N) (J) (h : 0 < c) (p : 0 ≤ μ) :
    c * w.hullAt c μ (lat N) B ≤ len (lat N) (lat X ⊔ (twist c (lat N) ⊔ sub J)) +
      μ * ((w fun z => len (lat X) (twist c (lat N) ⊔ sub (B z))) + c * w.share B J) := by
  have l := lat_mono l
  have le := sup_le l (twist_le (lat N) h.le)
  rw [Weight.hullAt, mul_div_cancel₀ _ h.ne', ← len_inf', ← sup_assoc, sup_inf_assoc_of_le _ le]
  refine (w.lenHull_le μ _ (sup_le le (inf_le_right (a := sub J)))).trans ?_
  gcongr
  grw [w.lenShare_sup_le _ _ _, w.lenShare_sup_of_le (by simp), w.lenShare_vanish_le inf_le_right B fun _ => le_refl c]
  exact add_le_add le_rfl (by gcongr; simp [span_le_iff])

end RankTwoForms.Heights.Exponents
