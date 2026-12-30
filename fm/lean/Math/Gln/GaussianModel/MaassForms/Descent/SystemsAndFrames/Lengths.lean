import Gln.GaussianModel.MaassForms.Descent.Vanishing
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace Maass.Descent.Compare
open GaussianFoundations Lin.Sub Sheaf Places MeasureTheory

variable {Ω : Lin} [World Ω] {A B B' U X Y Y' : Ω.Sub Unit}

theorem excess_sup_indep (i : Indep A B) (i' : Indep A B') : exc (A ⊔ B) (A ⊔ B') = (1 - rk A) * exc B B' := by
  simpa [sup_comm, mul_comm] using excess_sup_pow₂ i.symm i'.symm

theorem excess_indep₃ (i : Indep A X) : exc X A = (1 - rk A) * rk X := by rw [excess_eq_rank_sub_rank_inf₂, i.symm.rk_inf]; ring

theorem excess_sup_eq_mul₂ (l : A ≤ X) (i : Indep X B) (i' : Indep A B) : exc X (A ⊔ B) = (rk X - rk A) * (1 - rk B) := by
  rw [exc, ← sup_assoc, sup_eq_left.2 l, i.rk_sup, i'.rk_sup]; ring

theorem h0_sup_le (b : Bdl A) (s : IsSubbundlePair Y' Y) (i' : Indep A Y') (i : Indep A Y) (w t : ℝ) :
    h0 (A ⊔ Y') (A ⊔ Y) (-(w + t)) ≤ (1 - rk A) * h0 Y' Y (-t) + h0 A ⊤ (-w) := by
  have := (adds_sup_pow s b (by sites)).symm.h0_le_add w (-(w + t))
  rw [show w + -(w + t) = -t by ring, pow_unit, sup_comm Y, sup_comm Y', rk_top, Nat.card_unique, Nat.cast_one] at this
  nlinarith [h0_nonneg (isSubbundlePair_top b) (-w), rk_le_one Y, rk_nonneg Y']

variable [Sheaves Ω]

theorem sheaf_sup_indep (i : Indep A B) (a : Bdl A) (b : Bdl B) : sheaf (A ⊔ B) = sheaf A ⊔ sheaf B := by
  have e : sat (sheaf A ⊔ sheaf B) = A ⊔ B := by rw [Hom.map_sup, sat_sheaf a, sat_sheaf b]
  rw [← e, sheaf_sat_eq_iff, e, height_sheaf_sup a b, i.ht_inf a b, i.ht_sup a b]; linarith

variable [Places Ω] {J : Ω.Place → ℝ} (h : IsIdeal J)
include h

theorem lenMod_sheaf_sup {I : Ω.Sheaf Unit} (a : Bdl A) (p : Sheaf.Apart I (sheaf A)) :
    lenMod J (sheaf A ⊔ I) = lenMod J (sheaf A) + (1 - rk A) * lenMod J I := by
  rw [← sub_eq_iff_eq_add', lenMod_sub h.1, lenMod, ← integral_const_mul]
  congr with v
  simp only [lenTo]
  rw [← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), ← integral_const_mul]
  congr with x
  have := tail_sup_pow p v x
  rw [pow_unit] at this
  rw [this, tail_sheaf, sheafCorank_sheaf a, Nat.card_unique]; ring

theorem van_indep (a : Bdl A) (b : Bdl B) (i : Indep A U) (i' : Indep A B) : van J U (A ⊔ B) = (1 - rk A) * van J U B := by
  rw [van, van, sheaf_sup_indep i' a b, sup_left_comm, lenMod_sheaf_sup h a (apart_sheaf i'.symm),
    lenMod_sheaf_sup h a ((apart_sheaf i.symm).sup_left (apart_sheaf i'.symm))]
  ring

theorem van_sup_indep (a : Bdl A) (u : Bdl U) (b : Bdl B) (i : Indep A U) (i' : Indep A B) :
    van J (A ⊔ U) (A ⊔ B) = (1 - rk A) * van J U B := by
  rw [← van_indep h a b i i', van, van, sheaf_sup_indep i a u, sheaf_sup_indep i' a b]; congr 2; ac_rfl

theorem van_trans (a : Bdl A) (b : Bdl B) (b' : Bdl B') (i : Indep A B) (i' : Indep A B') (X) :
    van J X (A ⊔ B') ≤ van J X (A ⊔ B) + (1 - rk A) * van J B B' := van_sup_indep h a b b' i i' ▸ van_triangle h ..

theorem van_neutral (x : Neutral X) (y : Neutral Y) : van J X Y = exc X Y * ∫ v, J v := by
  rw [van_eq h y.1, ← sheaf_sup x y, lenMod_sheaf h.2 (Bdl.sup x.1 y.1), exc]; ring

theorem van_inf_le (a : Bdl A) (y : Neutral Y) (y' : Neutral Y') (i : Indep A Y) (i' : Indep A Y') (X) :
    van J X (A ⊔ Y ⊓ Y') ≤ van J X (A ⊔ Y) + van J X (A ⊔ Y') := by
  have e : van J (A ⊔ Y) (A ⊔ Y') = exc (A ⊔ Y) (A ⊔ Y') * ∫ v, J v := by
    rw [van_sup_indep h a y.1 y'.1 i i', van_neutral h y y', excess_sup_indep i i', mul_assoc]
  rw [show A ⊔ Y ⊓ Y' = (A ⊔ Y) ⊓ (A ⊔ Y') by simpa [sup_comm] using inf_sup_pow i.symm i'.symm]
  have p := Bdl.sup a y.1; have q := Bdl.sup a y'.1
  generalize A ⊔ Y = P at *; generalize A ⊔ Y' = Q at *
  rw [van_eq h q, excess_eq_rank_sub_rank_inf₂] at e
  rw [van_eq h p, van_eq h q, van_eq h (Bdl.inf p q), sheaf_inf p q]
  linarith [lenMod_sup_add_inf h.1 (sheaf X ⊔ sheaf P) (sheaf X ⊔ sheaf Q), lenMod_mono h.1 (sup_inf_le (a := sheaf X) (b := sheaf P) (c := sheaf Q)),
    lenMod_mono h.1 (sup_le_sup (le_sup_right : sheaf P ≤ sheaf X ⊔ _) (le_sup_right : sheaf Q ≤ sheaf X ⊔ _))]

theorem van_le_of_le (a : Bdl A) (u : Bdl U) (b : Bdl B) (i : Indep A U) (i' : Indep A B) (l : X ≤ U) :
    van J X A ≤ van J X (A ⊔ B) + (1 - rk A) * (rk U * (∫ v, J v) - van J U B) := by
  have e := van_indep h a Bdl.bot i .bot_right
  rw [sup_bot_eq, van_bot_right h u] at e
  have := lenMod_sup_sub_le h.1 (sup_le_sup_right (sheaf_mono u l) (sheaf A)) (sheaf B)
  rw [mul_sub, ← e, ← van_indep h a b i i']
  simp only [van, sheaf_sup_indep i' a b, ← sup_assoc]; linarith

theorem zero_estimate_layer (n : Neutral X) (s : IsSubbundlePair Y' Y) {t : ℝ} (p : 0 ≤ t) (M : ℝ) :
    ((∫ v, J v) - t) * exc X Y' ≤ van J X Y' + h0 Y' Y (-t) + M * exc X Y + h0 Y ⊤ (-M) := by
  obtain ⟨b', b, l⟩ := id s
  have f := Bdl.sup n.1 b'
  have h₁ := le_h0 s (Bdl.inf f b) (le_inf le_sup_right l) inf_le_right (-t)
  have h₂ := le_h0 (isSubbundlePair_top b) (Bdl.sup n.1 b) le_sup_right le_top (-M)
  have h₃ := ht_sup_add_inf f b
  rw [sup_assoc, sup_eq_right.2 l] at h₃
  have h₄ := liouville h n.1 b'
  simp only [exc] at h₄ ⊢
  linarith [n.2, ht_nonneg (Bdl.inf n.1 b'), mul_le_mul_of_nonneg_left (rk_mono (inf_le_left : (X ⊔ Y') ⊓ Y ≤ _)) p]

end Maass.Descent.Compare
