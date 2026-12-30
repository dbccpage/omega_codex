import Gln.GaussianModel.RankTwo.Descent.DirectImageModel
import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField
import Gln.GaussianModel.MaassForms.RichFields.HallStatement
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Hall
open scoped BigOperators
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] {S : GenericSurface Ω} (f : SitedFieldEmbedding S.const.lin k) {T : Set Site} {N N' B : Ω.Sub Unit}
  {C : k.Sub Unit} {c m : ℝ}

theorem surplus_le (t : T.Countable) (h : ∀ C, S.const C → On T C → rk (C ⊓ B) - c * rk C ≤ m) (o : On T C) : rk (Fun.const k C ⊓ fn S f B) - c * rk C ≤ m := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨y, _, q⟩ := exists_ultralimit_eq (S.toFun B)
  have mem : S.surf.fieldOver (.id _) (ulim _ y) := SubField.sup_right ⟨ulim _ y, ⟨B, trivial, q.symm⟩, by simp⟩
  obtain ⟨n, s, p⟩ := ((S.surf.eventually_samples mem (half_pos e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨z, s⟩ := s.exists
  have : Nonempty (Fin n) := ⟨⟨0, p⟩⟩
  obtain ⟨U, u, v⟩ := Site.exists_large (eventually_all.2 fun a => eventually_on (y (z a)))
  obtain ⟨Q, r, -, w⟩ := (rich_top (Ω := S.const.lin)).packings.exists_uniform (Fin n) (u.union t)
  have a := (abs_le.1 (s f C)).1
  have b := (abs_le.1 (Fun.Samples.self s (crowd Tᶜ c (Q.mix fun a => y (z a))))).2
  have off : On T (crowd Tᶜ c (Q.mix fun a => y (z a))) := by simpa using crowd_off (S := Tᶜ) (c := c) (K := Q.mix fun a => y (z a))
  have l := le_surplus (S := Tᶜ) (by simpa using o : On Tᶜᶜ C) c (f (Q.mix fun a => y (z a)))
  rw [surplus, crowd_map, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, Q.rk_mix_inf (fun a => w.off_compl (On.inl (v a))) (w.off_compl (On.inr off))] at l
  have w' : (Q.image f.toEmb).In (On (U ∪ T)ᶜ) := fun a => f.on (w a)
  rw [show f (Q.mix fun a => y (z a)) = _ from Q.map_mix f.toEmb _,
    Partition.rk_mix_inf _ (fun a => w'.off_compl (On.inl (f.on (v a)))) (w'.off_compl (On.inr o))] at l
  have g := h _ (S.const.incl_mem _) (S.const.incl.on off)
  rw [← S.toFun.rk_eq, Hom.map_inf, S.toFun_incl, Emb.rk_eq] at g
  simp only [Partition.image_apply, Emb.rk_eq, r, ← Finset.mul_sum, inf_comm _ C, inf_comm (y _)] at l
  simp only [q, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul (∑ _, _)] at a b
  linarith

theorem le_share_map (t : T.Countable) (kn : S.const N) (n : On T N) (n' : On Tᶜ N')
    (h : ∀ C, S.const C → On T C → C ≤ N → m ≤ c * (rk N - rk C) + exc (C ⊓ N') B) (o : On T C) (l : Fun.const k C ≤ fn S f N) :
    m ≤ c * (rk N - rk C) + exc (Fun.const k C ⊓ fn S f N') (fn S f B) := by
  have i : Indep (Fun.const k C) (fn S f N') := On.indep_compl (S := T) (by simpa) (by simpa)
  obtain p | p := le_total c (rk N')
  · have := surplus_le f (B := N ⊓ (N' ⊓ B)) (c := rk N' - c) (m := c * rk N - m) t (fun C x o => by
      have := h _ (S.const.inf x kn) (Class.inf _ o n) inf_le_right
      rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl (Class.inf _ o n) n').rk_inf, inf_assoc, inf_assoc] at this
      nlinarith [rk_mono (inf_le_left : C ⊓ N ≤ C)]) o
    simp only [fn, Hom.map_inf, ← inf_assoc, inf_eq_left.2 l] at this
    rw [excess_eq_rank_sub_rank_inf₂, i.rk_inf]
    simp only [fn, Emb.rk_eq]
    linarith
  have a := h N kn n le_rfl
  have b := excess_triangle₄ (fn S f N ⊓ fn S f N') (Fun.const k C ⊓ fn S f N') (fn S f B)
  have r := rk_mono l
  rw [isProduct_inf.excess_tensor_eq (On.indep_compl (S := T) (by simpa) (by simpa)) i, excess_of_ge₂ l] at b
  simp only [fn, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq] at b r ⊢
  nlinarith

end RankTwoForms.Descent.Twist
