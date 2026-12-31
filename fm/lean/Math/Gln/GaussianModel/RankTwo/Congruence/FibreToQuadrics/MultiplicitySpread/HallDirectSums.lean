import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site} {t m m' c c' : ℝ}

theorem len_inl_add_snd (Y Z : K.Mod (ι ⊕ κ)) (v : Y ≲ Z) : len (Y.comap .inl) (Z.comap .inl) + len (Y.map .snd) (Z.map .snd) ≤ len Y Z := by
  have e : (⊤ : K.Mod ι).map .inl = Lin.Sub.ker (.snd : Mat (ι ⊕ κ) κ) := by
    ext x; simpa using ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨fun i => x (.inl i), h ▸ Sum.elim_comp_inl_inr x⟩⟩
  rw [← len_inf Y Z, ← len_exact .snd inf_le_left (by within), len_comap_comap _ Y Z, e, inf_comm]
  exact add_le_add (len_congr_right (by order)).le (by gcongr; exact inf_le_right)

namespace HallConditionAtDepths
variable {M : K.Mod ι} {J : K.Sub ι} {M' : K.Mod κ} {J' : K.Sub κ} (p : 0 < t)
include p

theorem of_act {g : K.Map ι κ} (h : HallConditionAtDepths R (g.act M) J' t m c) (o : On Rᶜ g.graph) : HallConditionAtDepths R M (g.preimage J') t m c := fun H H0 F le ge f => by
  have : M ≲ F := ⟨_, ge⟩
  grw [h H H0 (g.act F) (by gcongr) (by grw [← ge, act_twist]) (Lies.act f o), len_act_le g M F, ← len_act_le g F (twist H M ⊔ _), act_sup, act_twist, act_sub]
  gcongr _ + ?_ / _
  exact len_mono_right _ (sup_le_sup_left (sub.mono (g.image_le_iff.2 le_rfl)) _) (by within [act_mono g le])

theorem prod (h : HallConditionAtDepths R M J t m c) (h' : HallConditionAtDepths R M' J' t m' c') : HallConditionAtDepths R (M.prod M') (J.prod J') t (m + m') (c + c') := fun H H0 F le ge f => by
  have a := len_inl_add_snd _ F ⟨_, ge⟩
  have b := len_inl_add_snd F (twist H (M.prod M') ⊔ sub (J.prod J')) (by within)
  simp only [Lax.map_prod, ← prod_sup, map_snd_prod, comap_inl_prod] at a b ge ⊢
  linear_combination a + b / t + h H H0 (F.comap .inl) (by grw [le]; simp) (by grw [← ge]; simp) (Class.comap _ f) +
    h' H H0 (F.map .snd) (by grw [le]; simp) (by grw [← ge]; simp) (Class.map _ f)

theorem pow {M : K.Mod Unit} {J} (h : HallConditionAtDepths R M J t m c) (n : ℕ) : HallConditionAtDepths R (M.pow (Fin n)) (J.pow _) t (n * m) (n * c) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ => by simpa using add_nonneg (len_nonneg ..) (div_nonneg (len_nonneg ..) p.le)
  | succ n ih =>
    let e : Fin (n + 1) ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp)
    have re {L : Lin} (X : L.Sub Unit) : (X.pow _).reindex e = (X.pow _).prod X := by
      conv_rhs => arg 2; rw [← pow_unit X]
      rw [← pow_sum]; ext; simp [-Sum.forall, e.surjective.forall]
    intro H H0 F le ge f
    have k := ih.prod p h H H0 (F.reindex e)
    simp only [← re] at k
    have : twist H ((M.pow _).reindex e) ⊔ sub ((J.pow _).reindex e) = (twist H (M.pow _) ⊔ sub (J.pow _)).reindex e := by simp [reindex_sup]
    rw [this, len_reindex e _ F ⟨_, ge⟩, len_reindex e F _] at k
    push_cast
    linear_combination k (by gcongr) (by grw [← ge]; simp) (Class.comap _ f)

end HallConditionAtDepths
end RankTwoForms.Congruence.Spread
