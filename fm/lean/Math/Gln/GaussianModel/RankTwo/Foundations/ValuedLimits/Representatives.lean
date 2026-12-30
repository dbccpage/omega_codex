import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace RankTwoForms.ValuedLimit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {I ι κ α : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)}
  (V : ValuedLimit 𝒰 F t) {S T : Set Site} {Y : V.K.Sub ι} {A B : ∀ i, (F i).Sub ι} [HasLim A] [HasLim B]

theorem point_sup {X Z : (FieldUltraproduct 𝒰 F).Sub ι} (h : Disjoint (V.point X) (V.point Z)) : V.point (X ⊔ Z) = V.point X ⊔ V.point Z :=
  V.point.map_sup_of_rk <| by
    have := rk_sup_add_inf (V.point X) (V.point Z)
    rw [h.eq_bot, V.point.rk_eq, V.point.rk_eq, rk_bot] at this
    linarith [rk_sup_add_inf X Z, rk_nonneg (X ⊓ Z)]

theorem point_inf {X Z : (FieldUltraproduct 𝒰 F).Sub ι} (h : Codisjoint (V.point X) (V.point Z)) : V.point (X ⊓ Z) = V.point X ⊓ V.point Z :=
  V.point.map_inf_iff.2 (le_antisymm (h.eq_top ▸ le_top) (V.point.sup_le ..))

theorem exists_point_le {Z : (FieldUltraproduct 𝒰 F).Sub ι} (l : Y ≤ V.point Z) : ∃ X ≤ Z, V.point X = Y := by
  obtain ⟨D, -, c⟩ := rich_top.exists_isCompl (X := V.point Z) auxiliaryOperator_top
  obtain ⟨D, rfl⟩ := V.surjective D
  obtain ⟨Y, rfl⟩ := V.surjective Y
  have e := V.point_sup (c.disjoint.mono_left l)
  refine ⟨(Y ⊔ D) ⊓ Z, inf_le_right, ?_⟩
  rw [V.point_inf (e ▸ c.symm.codisjoint.mono_left le_sup_right), e, sup_inf_assoc_of_le _ l, c.symm.inf_eq_bot, sup_bot_eq]

theorem exists_point_between {X Z : (FieldUltraproduct 𝒰 F).Sub ι} (h : X ≤ Z) (lo : V.point X ≤ Y) (hi : Y ≤ V.point Z) :
    ∃ W, X ≤ W ∧ W ≤ Z ∧ V.point W = Y := by
  obtain ⟨D, -, c⟩ := rich_top.exists_isCompl (X := V.point X) auxiliaryOperator_top
  obtain ⟨W, l, e⟩ := V.exists_point_le (Y := D ⊓ Y) (inf_le_right.trans hi)
  refine ⟨X ⊔ W, le_sup_left, sup_le h l, ?_⟩
  rw [V.point_sup (e ▸ c.disjoint.mono_right inf_le_left), e, ← sup_inf_assoc_of_le _ lo, c.sup_eq_top, top_inf_eq]

theorem exists_lim_between (l : ∀ i, A i ≤ B i) (lo : V.lim A ≤ Y) (hi : Y ≤ V.lim B) :
    ∃ X, HasLim X ∧ (∀ i, A i ≤ X i) ∧ (∀ i, X i ≤ B i) ∧ V.lim X = Y := by
  obtain ⟨W, p, q, rfl⟩ := V.exists_point_between (ultralimit_mono₄ (.of_forall l)) lo hi
  obtain ⟨X, h, a, b, rfl⟩ := exists_ultralimit_between l p q
  exact ⟨X, h, a, b, rfl⟩

theorem exists_lim_le (h : Y ≤ V.lim B) : ∃ X, HasLim X ∧ (∀ i, X i ≤ B i) ∧ V.lim X = Y := by
  simpa using V.exists_lim_between (A := fun _ => ⊥) (fun _ => bot_le) (by simp) h

theorem exists_lim_ge (h : V.lim A ≤ Y) : ∃ X, HasLim X ∧ (∀ i, A i ≤ X i) ∧ V.lim X = Y := by
  simpa using V.exists_lim_between (B := fun _ => ⊤) (fun _ => le_top) h (by simp)

theorem _root_.RankTwoForms.exists_perm_fresh_families [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (s : S.Countable) (c : T.Countable)
    (X : ∀ a i, (F i).Sub (ι a)) [∀ a, HasLim (X a)] : ∃ (g : Equiv.Perm Site) (U : Set Site), (∀ s ∈ S, g s = s) ∧ U.Countable ∧
      Disjoint S U ∧ Disjoint T U ∧ ∀ a i, On (S ∪ U) (perm g (X a i)) := by
  choose W w o using fun a => HasLim.exists_on (X a)
  have u := (Set.countable_iUnion w).mono (Set.sdiff_subset (t := S))
  obtain ⟨g, f, h⟩ := exists_copy s u (s.union c) Set.disjoint_sdiff_right
  have d : Disjoint (S ∪ T) (g '' ((⋃ a, W a) \ S)) := by grind
  exact ⟨g, _, f, u.image g, d.mono_left Set.subset_union_left, d.mono_left Set.subset_union_right,
    fun a i => On.mono (On.image (o a i) g) (by rintro _ ⟨x, m, rfl⟩; have := Set.mem_iUnion_of_mem a m; grind)⟩

theorem exists_lim_between_fresh (s : S.Countable) (c : T.Countable) (y : On S Y) (a : ∀ i, On S (A i)) (b : ∀ i, On S (B i))
    (l : ∀ i, A i ≤ B i) (lo : V.lim A ≤ Y) (hi : Y ≤ V.lim B) : ∃ (X : ∀ i, (F i).Sub ι) (U : Set Site), HasLim X ∧ U.Countable ∧
      Disjoint S U ∧ Disjoint T U ∧ (∀ i, On (S ∪ U) (X i)) ∧ (∀ i, A i ≤ X i) ∧ (∀ i, X i ≤ B i) ∧ V.lim X = Y := by
  obtain ⟨X, _, p, q, rfl⟩ := V.exists_lim_between l lo hi
  obtain ⟨g, U, f, u, d, d', o⟩ := exists_perm_fresh_families s c fun _ : Unit => X
  exact ⟨fun i => perm g (X i), U, inferInstance, u, d, d', o (), fun i => On.fixed (a i) f ▸ (perm g).mono (p i),
    fun i => On.fixed (b i) f ▸ (perm g).mono (q i), by rw [lim_perm, On.fixed y f]⟩

theorem exists_lim_fresh (s : S.Countable) (c : T.Countable) (y : On S Y) : ∃ (X : ∀ i, (F i).Sub ι) (U : Set Site), HasLim X ∧
    U.Countable ∧ Disjoint S U ∧ Disjoint T U ∧ (∀ i, On (S ∪ U) (X i)) ∧ V.lim X = Y := by
  simpa using V.exists_lim_between_fresh (A := fun _ => ⊥) (B := fun _ => ⊤) s c y (by simp) (by simp) (by simp) (by simp) (by simp)

theorem exists_lim_between_off (c : T.Countable) (y : On Tᶜ Y) (a : ∀ i, On Tᶜ (A i)) (b : ∀ i, On Tᶜ (B i)) (l : ∀ i, A i ≤ B i)
    (lo : V.lim A ≤ Y) (hi : Y ≤ V.lim B) : ∃ X, HasLim X ∧ (∀ i, On Tᶜ (X i)) ∧ (∀ i, A i ≤ X i) ∧ (∀ i, X i ≤ B i) ∧ V.lim X = Y := by
  obtain ⟨S, s, o⟩ := exists_on Y
  obtain ⟨S₁, s₁, o₁⟩ := HasLim.exists_on A
  obtain ⟨S₂, s₂, o₂⟩ := HasLim.exists_on B
  obtain ⟨X, U, h, -, -, d, x, r⟩ := V.exists_lim_between_fresh (S := (S ∪ S₁ ∪ S₂) ∩ Tᶜ) (((s.union s₁).union s₂).mono Set.inter_subset_left) c
    (On.inter (by sites) y) (fun i => On.inter (by sites) (a i)) (fun i => On.inter (by sites) (b i)) l lo hi
  exact ⟨X, h, fun i => On.mono (x i) (Set.union_subset Set.inter_subset_right d.subset_compl_left), r⟩

theorem exists_lim_off (c : T.Countable) (y : On Tᶜ Y) : ∃ X, HasLim X ∧ (∀ i, On Tᶜ (X i)) ∧ V.lim X = Y := by
  simpa using V.exists_lim_between_off (A := fun _ => ⊥) (B := fun _ => ⊤) c y (by simp) (by simp) (by simp) (by simp) (by simp)

theorem exists_red_lim (W : V.K.Res.Sub ι) : ∃ X : ∀ i, (F i).Sub ι, HasLim X ∧ ValuedField.red (V.lim X) = W := by
  obtain ⟨Y, rfl⟩ := ValuedField.red_surjective W; obtain ⟨X, h, rfl⟩ := V.exists_lim Y; exact ⟨X, h, rfl⟩

variable [∀ i, Complete (F i)] [∀ i, IsRich (F i)]

theorem exists_lim_map (b : V.K.Map ι κ) :
    ∃ a : ∀ i, (F i).Map ι κ, (HasLim fun i => (a i).graph) ∧ V.lim (fun i => (a i).graph) = b.graph := by
  obtain ⟨R, e⟩ := V.surjective b.graph
  have p : R.map .fst = ⊤ := eq_of_le_of_rk_le le_top (by simpa [e, V.point.rk_eq] using rk_mono (V.point.map_le R .fst))
  have q : R.comap .inr = ⊥ := rk_eq_zero.1 (le_antisymm (by simpa [e, V.point.rk_eq] using rk_mono (V.point.comap_le R .inr)) (rk_nonneg _))
  obtain ⟨a, h, -, r⟩ := exists_ultralimitMap (F := fun _ => ⊤) (fun _ => rich_top) (φ := .ofGraph R p q) (by simp)
  exact ⟨a, h, by simpa [lim, r]⟩

end RankTwoForms.ValuedLimit
