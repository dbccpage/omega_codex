import Gln.GaussianModel.MaassForms.Descent.Basic
import Gln.GaussianModel.Foundations.Places.Basic

namespace Maass.Descent
open GaussianFoundations Lin.Sub Sheaf Places MeasureTheory Filter Topology Set

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {ι : Type} [Finite ι] {α : Type*} {J J' : Ω.Place → ℝ} {K K' A A' : Ω.Sub ι}

namespace IsIdeal
theorem zero : IsIdeal (0 : Ω.Place → ℝ) := ⟨integrable_zero .., .of_forall fun _ => le_rfl⟩
theorem add (h : IsIdeal J) (h' : IsIdeal J') : IsIdeal (J + J') :=
  ⟨h.1.add h'.1, by filter_upwards [h.2, h'.2] with v a b using add_nonneg a b⟩
theorem mul (h : IsIdeal J) {c : ℝ} (p : 0 ≤ c) : IsIdeal fun v => c * J v :=
  ⟨h.1.const_mul c, by filter_upwards [h.2] with v a using mul_nonneg p a⟩
theorem congr (h : IsIdeal J) (e : J =ᵐ[volume] J') : IsIdeal J' := ⟨h.1.congr e, h.2.trans_eq e⟩
theorem sum {s : Finset α} {J : α → Ω.Place → ℝ} (h : ∀ a ∈ s, IsIdeal (J a)) : IsIdeal (∑ a ∈ s, J a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
theorem integral_nonneg (h : IsIdeal J) : 0 ≤ ∫ v, J v := integral_nonneg_of_ae h.2
end IsIdeal

theorem van_congr (e : J =ᵐ[volume] J') (K A : Ω.Sub ι) : van J K A = van J' K A := by simp only [van, lenMod_congr e]

@[simp] theorem van_zero (K A : Ω.Sub ι) : van 0 K A = 0 := by simp [van]

@[simp] theorem van_bot (J : Ω.Place → ℝ) (A : Ω.Sub ι) : van J ⊥ A = 0 := by simp [van]

theorem van_of_le (b : Bdl A) (l : K ≤ A) : van J K A = 0 := by simp [van, sup_eq_right.2 (sheaf_mono b l)]

@[simp] theorem van_perm (g) (J : Ω.Place → ℝ) (K A : Ω.Sub ι) : van J (perm g K) (perm g A) = van J K A := by
  simp only [van, ← move_sheaf, ← Hom.map_sup, lenMod_move]

theorem van_eq (h : IsIdeal J) (b : Bdl A) (K) : van J K A = lenMod J (sheaf K ⊔ sheaf A) - rk A * ∫ v, J v := by
  rw [van, lenMod_sheaf h.2 b]

theorem van_bot_right (h : IsIdeal J) (b : Bdl K) : van J K ⊥ = rk K * ∫ v, J v := by simp [van, lenMod_sheaf h.2 b]

theorem van_nonneg (h : IsIdeal J) (K A : Ω.Sub ι) : 0 ≤ van J K A := sub_nonneg.2 (lenMod_mono h.1 le_sup_right)

theorem van_triangle (h : IsIdeal J) (K B A : Ω.Sub ι) : van J K A ≤ van J K B + van J B A := by
  have := lenMod_sup_sub_le h.1 (le_sup_right : sheaf B ≤ sheaf K ⊔ sheaf B) (sheaf A)
  have := lenMod_mono h.1 (sup_le_sup_right (le_sup_left : sheaf K ≤ sheaf K ⊔ sheaf B) (sheaf A))
  unfold van; linarith

theorem van_mono (h : IsIdeal J) (b : Bdl K') (l : K ≤ K') (A) : van J K A ≤ van J K' A := by
  simpa [van_of_le b l] using van_triangle h K K' A

theorem van_anti (h : IsIdeal J) (b : Bdl A') (l : A ≤ A') (K) : van J K A' ≤ van J K A := by
  simpa [van_of_le b l] using van_triangle h K A A'

theorem van_swap (h : IsIdeal J) (b : Bdl K) (b' : Bdl A) : van J A K = van J K A + (rk A - rk K) * ∫ v, J v := by
  rw [van_eq h b, van_eq h b', sup_comm]; ring

theorem van_le_excess_mul_integral (h : IsIdeal J) (b : Bdl K) (b' : Bdl A) : van J K A ≤ exc K A * ∫ v, J v := by
  have := lenMod_le_rk h.1 h.2 (sheaf K ⊔ sheaf A)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf b'] at this
  rw [van_eq h b', exc]; linarith

theorem van_sup_le (h : IsIdeal J) (n : Neutral K) (n' : Neutral K') (A) : van J (K ⊔ K') A ≤ van J K A + van J K' A := by
  have := lenMod_sup_sub_le h.1 (le_sup_right : sheaf A ≤ sheaf K ⊔ sheaf A) (sheaf K')
  rw [sup_right_comm, sup_comm (sheaf A)] at this
  simp only [van, sheaf_sup n n']; linarith

theorem lenMod_add (h : Integrable J) (h' : Integrable J') (d : ∀ᵐ v, J v = 0 ∨ J' v = 0) (F : Ω.Sheaf ι) :
    lenMod (J + J') F = lenMod J F + lenMod J' F := by
  unfold lenMod
  rw [← integral_add (integrable_lenTo F h) (integrable_lenTo F h')]
  refine integral_congr_ae ?_
  filter_upwards [d] with v e
  rcases e with e | e <;> simp [e]

theorem van_add (h : IsIdeal J) (h' : IsIdeal J') (d : ∀ᵐ v, J v = 0 ∨ J' v = 0) (K A : Ω.Sub ι) :
    van (J + J') K A = van J K A + van J' K A := by
  simp only [van, lenMod_add h.1 h'.1 d]; ring

theorem van_sum {s : Finset α} {J : α → Ω.Place → ℝ} (h : ∀ a ∈ s, IsIdeal (J a))
    (d : (s : Set α).Pairwise fun a b => ∀ᵐ v, J a v = 0 ∨ J b v = 0) (K A : Ω.Sub ι) :
    van (∑ a ∈ s, J a) K A = ∑ a ∈ s, van (J a) K A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    have hs : ∀ b ∈ s, IsIdeal (J b) := fun b m => h b (by simp [m])
    rw [Finset.sum_cons, Finset.sum_cons, van_add (h a (by simp)) (.sum hs), ih hs (d.mono (by simp))]
    have : ∀ᵐ v, ∀ b ∈ s, J a v = 0 ∨ J b v = 0 :=
      (eventually_all_finset s).2 fun b m => d (by simp) (by simp [m]) (by rintro rfl; exact n m)
    filter_upwards [this] with v e
    exact or_iff_not_imp_left.2 fun z => by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun b m => (e b m).resolve_left z

theorem lenTo_image_bounds (b : Bdl K) (b' : Bdl A) (v : Ω.Place) {x y : ℝ} (p : 0 ≤ x) (l : x ≤ y) :
    lenTo (sheaf K ⊔ sheaf A) v y - lenTo (sheaf A) v y - (lenTo (sheaf K ⊔ sheaf A) v x - lenTo (sheaf A) v x) ∈ Icc 0 (exc K A * (y - x)) := by
  have h₁ := lenTo_sub_le_rk (sheaf K ⊔ sheaf A) v l
  have h₂ := le_lenTo_sub (sheaf K ⊔ sheaf A) v p l
  have h₃ := tail_anti (le_sup_right : sheaf A ≤ sheaf K ⊔ sheaf A) v x
  rw [tail_sheaf, sheafCorank, sat_sheaf b'] at h₃
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf b'] at h₁
  rw [lenTo_sheaf b' v p, lenTo_sheaf b' v (p.trans l), exc]
  constructor <;> nlinarith

theorem van_le_add (h : IsIdeal J) (h' : IsIdeal J') (b : Bdl K) (b' : Bdl A) :
    van J' K A ≤ van J K A + exc K A * ∫ v, max (J' v - J v) 0 := by
  have i {J : Ω.Place → ℝ} (h : IsIdeal J) : Integrable fun v => lenTo (sheaf K ⊔ sheaf A) v (J v) - lenTo (sheaf A) v (J v) :=
    (integrable_lenTo _ h.1).sub (integrable_lenTo _ h.1)
  have j : Integrable fun v => exc K A * max (J' v - J v) 0 := ((h'.1.sub h.1).pos_part).const_mul _
  rw [van, van, lenMod_sub h.1, lenMod_sub h'.1, ← integral_const_mul, ← integral_add (i h) j]
  refine integral_mono_ae (i h') ((i h).add j) ?_
  filter_upwards [h.2, h'.2] with v p p'
  rcases le_total (J v) (J' v) with l | l
  · rw [max_eq_left (by linarith)]; linarith [(lenTo_image_bounds b b' v p l).2]
  · rw [max_eq_right (by linarith)]; linarith [(lenTo_image_bounds b b' v p' l).1]

theorem van_mono_ideal (h : IsIdeal J) (h' : IsIdeal J') (l : J' ≤ᵐ[volume] J) (b : Bdl K) (b' : Bdl A) : van J' K A ≤ van J K A := by
  have : ∫ v, max (J' v - J v) 0 = 0 := integral_eq_zero_of_ae (by filter_upwards [l] with v e; simpa using e)
  simpa [this] using van_le_add h h' b b'

theorem liouville (h : IsIdeal J) (b : Bdl K) (b' : Bdl A) :
    exc K A * (∫ v, J v) + ht (K ⊔ A) + ht (K ⊓ A) ≤ ht K + ht A + van J K A := by
  have := ht_add_le_height h.1 (sheaf K ⊔ sheaf A)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf b', height_sheaf_sup b b'] at this
  rw [van_eq h b', exc]; linarith

theorem excess_mul_integral_le (h : IsIdeal J) (n : Neutral K) (b : Bdl A) : exc K A * (∫ v, J v) ≤ ht A + van J K A := by
  linarith [liouville h n.1 b, n.2, ht_nonneg (Bdl.sup n.1 b), ht_nonneg (Bdl.inf n.1 b)]

theorem zero_estimate (h : IsIdeal J) (n : Neutral K) (b : Bdl A) (t : ℝ) : ((∫ v, J v) - t) * exc K A ≤ van J K A + h0 A ⊤ (-t) := by
  have s : IsSubbundlePair A ⊤ := by constructor <;> first | assumption | exact Bdl.top | exact le_top
  have := le_h0 s (Bdl.sup n.1 b) le_sup_right le_top (-t)
  have := liouville h n.1 b
  rw [exc] at *; linarith [n.2, ht_nonneg (Bdl.inf n.1 b)]

end Maass.Descent
