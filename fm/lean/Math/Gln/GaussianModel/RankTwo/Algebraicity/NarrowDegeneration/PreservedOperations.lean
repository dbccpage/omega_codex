import Gln.GaussianModel.RankTwo.BaseChange.Values.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.OnePosition
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored Displacement HardSubspace₂ Lin.Sub Finset Filter

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] {ι J : Type} [Finite ι] [Fintype J] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {R T : Set Site}

theorem rk_graded {W : Maass.Partition k J} {G : J → k.Sub Unit} (l : ∀ j, G j ≤ W j) (s : Finset J) : rk (s.sup G) = ∑ j ∈ s, rk (G j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n h =>
    have d := W.disjoint_sup (disjoint_singleton_left.2 n)
    rw [sup_singleton] at d
    rw [sup_cons, sum_cons, ← h, ← rk_sup_add_inf, (d.mono (l j) (sup_mono_fun fun j _ => l j)).eq_bot, rk_bot, add_zero]

structure Degenerates (δ : PSpec (On Rᶜ : Class k) k') (f : SitedFieldEmbedding E k) (f' : SitedFieldEmbedding E k') : Prop where
  «on» {ι : Type} [Finite ι] {Y : k.Sub ι} {S} : On Rᶜ Y → On S Y → On (S ∪ R) (δ Y)
  base {ι : Type} [Finite ι] {X : E.Sub ι} : On Rᶜ X → δ (f X) = f' X

namespace Degenerates
variable {δ : PSpec (On Rᶜ : Class k) k'} (h : Degenerates δ f f') {W : Maass.Partition E J} {X : k.Sub Unit} {A : E.Sub Unit} {G : J → k.Sub Unit}
include h

theorem exists_fun [Complete E] [Complete k] : ∃ d : PSpec (On Rᶜ : Class (Fun k)) (Fun k'), Degenerates d (Fun.map f) (Fun.map f') ∧
    ∀ (ι : Type) [Finite ι] (Y : ℕ → k.Sub ι), (∀ n, On Rᶜ (Y n)) → d (ulim _ Y) = ulim _ fun n => δ (Y n) := by
  have (ι : Type) [Finite ι] (X : (Fun k).Sub ι) : ∃ Z : (Fun k').Sub ι, ∀ Y : ℕ → _, (∀ n, On Rᶜ (Y n)) → ulim _ Y = X → Z = ulim _ fun n => δ (Y n) := by
    by_cases e : ∃ Y : ℕ → k.Sub ι, (∀ n, On Rᶜ (Y n)) ∧ ulim _ Y = X
    · obtain ⟨X, x, rfl⟩ := e
      exact ⟨ulim _ fun n => δ (X n), fun Y y e => ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => δ.dist_le (x n) (y n)) (ultralimit_eq_iff.1 e.symm))⟩
    · exact ⟨⊥, fun Y y p => (e ⟨Y, y, p⟩).elim⟩
  choose d e using this
  have e ι [Finite ι] Y y := e ι _ Y y rfl
  refine ⟨⟨fun X => d _ X, fun p => ?_, fun {_ _ _ _ m _ _} p q l => ?_⟩, ⟨fun p q => ?_, fun p => ?_⟩, e⟩
  · obtain ⟨X, -, x, rfl⟩ := exists_ultralimit_on p
    rw [e _ X x]
    exact rk_ultralimit_eq (by simpa only [δ.rk_eq (x _)] using tendsto_rk_ultralimit _ X)
  · obtain ⟨X, -, x, rfl⟩ := exists_ultralimit_on p
    obtain ⟨Y, -, y, rfl⟩ := exists_ultralimit_on q
    rw [e _ X x, e _ Y y]
    rw [← ultralimit_comap, ultralimit_le_iff] at l ⊢
    exact squeeze_zero (fun _ => exc_nonneg ..) (fun n => (excess_mono₃ le_rfl (δ.comap_le m (y n))).trans (δ.exc_value_le₂ (x n) (Class.comap _ (y n)))) l
  · obtain ⟨X, -, x, rfl⟩ := exists_ultralimit_on (On.inter p q)
    have r n := On.mono (x n) Set.inter_subset_left
    dsimp only; rw [e _ X r]
    exact on_ultralimit (.of_forall fun n => h.on (r n) (On.mono (x n) Set.inter_subset_right))
  · obtain ⟨X, -, x, rfl⟩ := exists_ultralimit_on p
    simpa [h.base (x _)] using e _ _ fun n => f.on (x n)

theorem off {X : k.Sub ι} (d : Disjoint T R) (r : On Rᶜ X) (x : On Tᶜ X) : On Tᶜ (δ X) := On.mono (h.on r x) (Set.union_subset le_rfl d.subset_compl_left)

theorem le_base (x : On Rᶜ X) (a : On Rᶜ A) (l : X ≤ f A) : δ X ≤ f' A := h.base a ▸ δ.mono x (f.on a) l

theorem map_graded (w : W.In (On Rᶜ)) (g : ∀ j, On Rᶜ (G j)) (l : ∀ j, G j ≤ f (W j)) : δ (univ.sup G) = univ.sup fun j => δ (G j) :=
  δ.eq_of_ge (Class.finsetSup _ fun j _ => g j) (δ.finsetSup_le fun j _ => g j) <| by
    rw [rk_graded (W := W.image f.toEmb) l, rk_graded (W := W.image f'.toEmb) fun j => h.le_base (g j) (w j) (l j)]
    simp only [δ.rk_eq (g _), le_rfl]

theorem map_inf (d : Disjoint T R) (r : On Rᶜ X) (x : On Tᶜ X) (a : On T A) : δ (X ⊓ f A) = δ X ⊓ f' A := by
  have o := On.compl a d.symm
  rw [← h.base o]
  refine δ.map_inf_of_rk r (f.on o) ?_
  simp [h.base o, (On.indep_compl (f.on a) x).symm.rk_inf, (On.indep_compl (f'.on a) (h.off d r x)).symm.rk_inf, δ.rk_eq r]

theorem map_sup (d : Disjoint T R) (r : On Rᶜ X) (x : On Tᶜ X) (a : On T A) : δ (X ⊔ f A) = δ X ⊔ f' A := by
  have o := On.compl a d.symm
  rw [← h.base o, ← δ.map_inf_iff r (f.on o), h.base o, h.map_inf d r x a]

theorem map_mix (d : Disjoint T R) (w : W.In (On T)) (r : ∀ j, On Rᶜ (G j)) (g : ∀ j, On Tᶜ (G j)) :
    δ ((W.image f.toEmb).mix G) = (W.image f'.toEmb).mix fun j => δ (G j) := by
  have o := w.subset d.subset_compl_right
  simp only [Partition.mix_unit, Partition.image_apply]
  rw [h.map_graded o (fun j => Class.inf _ (r j) (f.on (o j))) fun _ => inf_le_right]
  simp only [h.map_inf d (r _) (g _) (w _)]

theorem map_turn {Θ : Graph E} (p : IsPacking Θ) (o : On Rᶜ Θ) (x : On Rᶜ X) : δ (turn (f Θ) X) = turn (f' Θ) (δ X) := by
  have a := rk_turn (p.hom f.toHom) X; have b := rk_turn (p.hom f'.toHom) (δ X)
  obtain ⟨θ, -, rfl⟩ := Laurent.Op.exists_unit p
  simp only [turn_eq_relImage] at a b ⊢
  rw [← h.base o]
  refine δ.map_relImage_of_rk (f.on o) x ?_ ?_ (by rw [h.base o, a, b, δ.rk_eq x])
  · rw [← Laurent.Op.graph_map, Laurent.Op.graph_fst]; exact le_top
  · rw [h.base o, ← Laurent.Op.graph_map, Laurent.Op.graph_inr, rk_bot]; exact rk_nonneg _

theorem sum_le {m : ℕ} {ε : ℝ} {Φ Φ' : Fin m → Graph k} (c : CloseTables f ε (fun _ : Unit => Φ) fun _ => Φ') (r : R.Countable) (o : ∀ a, On Rᶜ (Φ a))
    (o' : ∀ a, On Rᶜ (Φ' a)) (x : On Rᶜ X) (C : k'.Sub Unit) :
    ∑ a, rk (δ (turn (Φ a) X) ⊓ C) ≤ ∑ a, (rk (δ (turn (Φ' a) X) ⊓ C) + ε) := by
  obtain ⟨U, u, oC, oX, oΦ, oΦ'⟩ := Site.exists_large ((eventually_on C).and ((eventually_on X).and
    ((eventually_all.2 fun a => eventually_on (Φ a)).and (eventually_all.2 fun a => eventually_on (Φ' a)))))
  obtain ⟨Q, Θ, q, oQ, p, oΘ, near⟩ := c (U ∪ R) (u.union r)
  have d : Disjoint (U ∪ R)ᶜ R := disjoint_compl_left.mono_right Set.subset_union_right
  have rΘ := On.compl oΘ d.symm
  have mean {Φ : Fin m → Graph k} (o : ∀ a, On Rᶜ (Φ a)) (u : ∀ a, On U (Φ a)) :
      rk (δ (((Q.image f.toEmb).mix Φ).relImage X) ⊓ C) = (m : ℝ)⁻¹ * ∑ a, rk (δ (turn (Φ a) X) ⊓ C) := by
    have z := (oQ.emb f).off_compl (On.inl oX)
    conv_lhs => rw [← (Q.image f.toEmb).mix_const z, ← Partition.mix_relImage _ (fun a => (oQ.emb f).off_compl (On.inl (u a))) fun _ => z]
    rw [h.map_mix d oQ (fun a => Class.relImage _ (o a) x) fun a => by rw [compl_compl]; exact On.inl (Class.relImage _ (u a) oX),
      Partition.rk_mix_inf _ (fun a => (oQ.emb f').off_compl (h.on (Class.relImage _ (o a) x) (Class.relImage _ (u a) oX))) ((oQ.emb f').off_compl (On.inl oC))]
    simp only [Partition.image_apply, Emb.rk_eq, q, mul_sum, turn_eq_relImage]
  have m₁ := Class.relImage _ (((oQ.subset d.subset_compl_right).emb f).mix o) x
  have m₂ := Class.relImage _ (((oQ.subset d.subset_compl_right).emb f).mix o') x
  have fix {L : Lin} [Tensor L] (f : SitedFieldEmbedding E L) {Z : L.Sub Unit} (z : On U Z) :=
    Displacement.turn_of_indep (p.hom f.toHom) (On.indep_compl (On.inl z) (f.on oΘ)).symm
  obtain ⟨τ, e⟩ := exists_emb (p.hom f.toHom)
  obtain ⟨τ', e'⟩ := exists_emb (p.hom f'.toHom)
  have a : exc (turn (f Θ) (((Q.image f.toEmb).mix Φ).relImage X)) (((Q.image f.toEmb).mix Φ').relImage X) ≤ ε := by
    rw [← e, Hom.map_relImage, e, e, fix f oX, relImage, relImage, inf_comm, inf_comm (X.comap _)]
    exact (excess_map_le₃ ..).trans ((excess_inf_right_le ..).trans ((excess_le_dist₂ ..).trans (near ())))
  have a := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl ((excess_inf_right_le _ _ C).trans ((δ.exc_value_le₂ (turn_mem _ (f.on rΘ) m₁) m₂).trans a)))
  have b Z : rk (turn (f' Θ) Z ⊓ C) = rk (Z ⊓ C) := by rw [← τ'.rk_eq (Z ⊓ C), Hom.map_inf, e', e', fix f' oC]
  rw [h.map_turn p rΘ m₁, b, mean o oΦ, mean o' oΦ'] at a
  have : (0 : ℝ) < m := mod_cast Q.exists_ne_bot.choose.pos
  rw [inv_mul_le_iff₀ this, mul_add, mul_inv_cancel_left₀ this.ne'] at a
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using a

end Degenerates
end RankTwoForms.Algebraicity₂.Narrow
