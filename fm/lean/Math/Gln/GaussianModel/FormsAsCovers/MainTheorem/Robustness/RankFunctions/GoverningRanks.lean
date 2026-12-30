import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OddSubquotients

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open QuaternionForms GaussianFoundations.Laurent Tests.Filtration MulOpposite
open GenericFibreTheory.Rational (Spaces)
open Robustness.Unique (cls)
open Grand.Variety (ev exists_move_on Rk_image_le)
open Robustness.Covers (pullRing)
open Diagonal.PartialClassEmbedding (groundMap)
open Products.Rough (IsNear hom_act)

section
open Limits
variable {C : Type*} [Category C] [Abelian C] {a b c a' b' : Unique.Cls C}

def Within (a b : Unique.Cls C) : Prop := ∃ z x y, Unique.IsExt z b x ∧ Unique.IsExt y z a

theorem within_iff {U V : C} : Within (cls U) (cls V) ↔ ∃ (T : C) (f : T ⟶ V) (p : T ⟶ U), Mono f ∧ Epi p := by
  refine ⟨?_, fun ⟨_, f, p, _, _⟩ => ⟨_, _, _, Unique.isExt_mono f, Unique.isExt_epi p⟩⟩
  rintro ⟨_, _, _, ⟨S, s, rfl, x, -⟩, T, t, -, y, z⟩
  have := s.mono_f; have := t.epi_g
  exact ⟨_, (Unique.cls_eq.1 y).some.hom ≫ S.f ≫ (Unique.cls_eq.1 x).some.hom, T.g ≫ (Unique.cls_eq.1 z).some.hom, inferInstance, inferInstance⟩

theorem Within.add : Within a b → Within a' b' → Within (a + a') (b + b') | ⟨_, _, _, x, y⟩, ⟨_, _, _, u, v⟩ => ⟨_, _, _, x.add u, y.add v⟩

theorem within_add : ∀ a b : Unique.Cls C, Within a (a + b) := Unique.cls_surjective.forall₂.2 fun U V => (within_iff (V := U ⊞ V)).2 ⟨U, biprod.inl, 𝟙 U, inferInstance, inferInstance⟩

theorem Within.sum {κ : Type} {f : κ → Unique.Cls C} (s : Finset κ) (k : ∀ i ∈ s, Within (f i) b) : Within (∑ i ∈ s, f i) (s.card • b) := by
  induction s using Finset.cons_induction with
  | empty => simpa using within_add (C := C) 0 0
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons, succ_nsmul']; exact (k i (by simp)).add (ih fun j m => k j (by simp [m]))

theorem Within.trans (x : Within a b) (y : Within b c) : Within a c := by
  obtain ⟨⟨U, rfl⟩, ⟨V, rfl⟩, W, rfl⟩ := And.intro (Unique.cls_surjective a) (And.intro (Unique.cls_surjective b) (Unique.cls_surjective c))
  obtain ⟨⟨_, f, p, _, _⟩, _, g, q, _, _⟩ := And.intro (within_iff.1 x) (within_iff.1 y)
  exact within_iff.2 ⟨_, pullback.snd f q ≫ g, pullback.fst f q ≫ p, inferInstance, inferInstance⟩

end

section
variable {H : (convex P).Convex} {R : Type} [OpField R] {x : Y.all.Alg H} {a b : Unique.Cls (GrMod (Y.all.deg H) (Spaces Rᵐᵒᵖ))}

open Limits ZeroObject in
variable (R x) in
def killed : AddSubmonoid (Unique.Cls (GrMod (Y.all.deg H) (Spaces Rᵐᵒᵖ))) where
  carrier := cls '' {U | ∀ a b, U.act a b x = 0}
  zero_mem' := ⟨0, fun a _ => ((GrMod.eval _ _ a).map_isZero (isZero_zero _)).eq_of_src .., Unique.cls_zero (isZero_zero _)⟩
  add_mem' := by
    rintro _ _ ⟨U, u, rfl⟩ ⟨V, v, rfl⟩
    refine ⟨U ⊞ V, fun a b => ?_, rfl⟩
    rw [← Category.comp_id ((U ⊞ V).act a b x), ← GrMod.id_app, ← biprod.total, GrMod.add_app, Preadditive.comp_add]
    simp only [GrMod.comp_app, reassoc_of% GrMod.Hom.comm, u a b, v a b, zero_comp, comp_zero, add_zero]

open Limits in
theorem Within.kills {U} (w : Within (cls U) b) (k : b ∈ killed R x) (a c) : U.act a c x = 0 := by
  obtain ⟨V, k, rfl⟩ := k
  obtain ⟨T, f, p, _, _⟩ := within_iff.1 w
  exact zero_of_epi_comp (p.app a) (by rw [← p.comm, Limits.zero_of_comp_mono (f.app c) (show T.act a c x ≫ _ = 0 from (by rw [f.comm, k, comp_zero])), zero_comp])

end

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (X.self.all.rich (H i)) (h i)}

theorem isRank_toGround {σ} (r : Ranks.IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) N σ) (γ) :
    Ranks.IsRank 𝒰 (L := fun i => own (Y := (𝕋 i).base) (h := h i) (am i) (kind _ (H i) ∅)) N fun M => σ (toGround γ <| M ·) :=
  isRank_res (Y₀ := fun _ => X.self) (Y := (𝕋 · |>.base)) (fun i => groundMap (𝕋 i).base (H i)) ((renumber X γ).isRank r fun _ => rfl) fun _ => rfl

set_option maxHeartbeats 1600000 in
theorem exists_same (d N : ℕ) [NeZero d] : ∃ (K : ℕ) (x : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self}
    {h : ∀ i, Deg (H i)} {am D t c c' σ τ σ' τ' δ} {J J' : Site ↪ Site} {γ} {E : ∀ i, (𝕋 i).base.Mod (H i)} [∀ i, HasLengths (E i)] {Z : ∀ i, Products.GradedSubmodules (E i)} {F : ∀ i, (𝕋 i).base.Mod (H i)} [∀ i, HasLengths (F i)],
    Governs (𝕋 := 𝕋) (h := h) N 𝒰 am D t c σ τ → Governs (𝕋 := 𝕋) N 𝒰 am D t c' σ' τ' → Disjoint (range J) (range J') → 0 < δ →
    (∀ k, ∃ B, ∀ᶠ i in 𝒰, IsOddFreeCover K J γ (h i) B (Products.power (F i) (Fin k))) →
    (∀ᶠ i in 𝒰, 0 ≤ (h i).1 ∧ (∀ z ∈ D i, 0 ≤ z ∧ Summit.Model.Over.Kills (E i) z) ∧ 
      (Products.Rough.IsSheaf ((E i).twist (h i)) ∧ IsNear (Products.GradedSubmodules.mod (Products.Rough.twist (Z i) (h i))) (h i) ((· • h i) '' Iic K) δ) ∧
      ∀ j ≤ K, Within (Unique.own ((E i).twist (j • h i))) (Unique.own (F i))) →
    letI M i := toGround γ ((onSites _ (H i) J).res (spaces (Products.GradedSubmodules.quot (Z i)))); |σ M - σ' M| ≤ x * δ := by
  obtain ⟨n, shape, long, n0⟩ := ((eventually_shape d N).and ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).exists
  obtain ⟨K, x, x0, main⟩ := Unique.exists_rank_agreement_positive_rows d n
  refine ⟨n + K, 30 * (2 * N + n) * x, fun {P ι _ X 𝒰 H 𝕋 h am D t c c' σ τ σ' τ' δ J J' γ E _ Z F _} g g' apart pos beds good => ?_⟩
  choose 𝔹 same ray axis using fun i => exists_image (Diagonal.PartialClassEmbedding.isProper_ground (𝕋 i).base (H i)) (am i).axes (am i)
  replace ray i : (𝔹 i).h = h i := ray i
  let R i := gradedRestrictionFunctor (C := Spaces (𝕋 i).base.Cᵐᵒᵖ) (onSites (𝕋 i).base (H i) J)
  have parted i : Unique.Parted (𝔹 i) (R i) (𝔹 i) := Unique.parted_restrict _ J' (fun _ => (lies_onSites _).mono apart.subset_compl_right) rfl fun U _ =>
    (defect_res_eq (onSites _ (H i) J) rfl (fun k => (alg_fixed rfl onSites_central _ k).symm) U).le
  have _ i := (parted i).additive
  choose S sum using fun i => Unique.cls_surjective (∑ j ∈ Finset.Iic K, Unique.own ((E i).twist (j • h i)))
  have move {i a b} : Within a b → Within (Unique.Cls.map (R i) a) (Unique.Cls.map (R i) b) := by
    rintro ⟨_, _, _, ⟨S, s, rfl, rfl, -⟩, T, t, -, e, rfl⟩
    exact ⟨_, _, _, ⟨_, (parted i).exact s, rfl, rfl, rfl⟩, _, (parted i).exact t, rfl, congrArg (Unique.Cls.map (R i)) e, rfl⟩
  have free (y : ℝ) : ∃ B, ∀ᶠ i in 𝒰, ∀ {U η} {k : ℕ}, k ≤ y → Within (cls U) (k • cls ((R i).obj (S i))) → (Unique.setting (𝔹 i) n ((R i).obj (S i))).flaw (cls U) ≤ η →
      IsFree n η (D i) (h i) B (toGround γ U) := (beds (⌊y⌋₊ * (K + 1))).imp fun B bed => by
    filter_upwards [bed, good] with i ⟨M, j, Γ, u, a, b, bdd, odd⟩ ⟨_, kills, _, within⟩ U η k le w reg
    replace w : Within (cls U) (Unique.Cls.map (R i) (⌊y⌋₊ • cls (S i))) := by
      rw [map_nsmul, ← Nat.add_sub_cancel' (Nat.le_floor le), add_nsmul]; exact w.trans (within_add ..)
    have all : Within (⌊y⌋₊ • cls (S i)) (Unique.own (Products.power (F i) (Fin (⌊y⌋₊ * (K + 1))))) := by
      simpa [Unique.moduleClass_power, mul_smul, sum] using Within.sum (Finset.range ⌊y⌋₊) fun _ _ => Within.sum (Finset.Iic K) fun j m => within j (le_add_left (Finset.mem_Iic.1 m))
    obtain ⟨T, f, p, _, _⟩ := within_iff.1 (w.trans (move all))
    obtain ⟨v, null⟩ := exists_null (Products.power (F i) (Fin (⌊y⌋₊ * (K + 1))))
    refine isFree_toGround (am i) (IsOddFreeCover.hasBed (J := J) ⟨M, j, Γ, u, a, b, fun x m => bdd x ⟨m.1, m.2.trans (Nat.cast_le.2 le_self_add)⟩, odd⟩ v null f p) (ray i) (axis i)
      (Unique.defect_cls_eq_sum.ge.trans reg) fun z m => ⟨(kills _ m).1, w.kills ?_⟩
    obtain ⟨V, k, e⟩ : ⌊y⌋₊ • cls (S i) ∈ killed _ ((𝕋 i).base.all.of z 1) := nsmul_mem (sum i ▸ sum_mem fun j _ => ⟨_, fun _ _ => kills_spaces (M := (E i).twist (j • h i)) (act_of_kills (kills _ m).2 ..), rfl⟩) _
    exact e ▸ ⟨_, kills_res (onSites _ (H i) J) (kills _ m).1 k, rfl⟩
  have cancel {c σ τ} (g : Governs (𝕋 := 𝕋) N 𝒰 am D t c σ τ) : Unique.Cancel (L := fun i => own (Y := (𝕋 i).base) (h := h i) (am i) (kind _ (H i) ∅)) 𝒰 𝔹 n (fun i => (R i).obj (S i)) (2 * N)
      (fun M => σ (toGround γ <| M ·)) fun M => τ (toGround γ <| M ·) := ⟨isRank_toGround (g.mono long).1 γ, isRank_toGround (g.mono long).2 γ, fun M y η p q k =>
    (g.cancel (η := y * η + y * η) (by positivity) (((free y).choose_spec.and k).mono fun i ⟨f, a, z, u, ⟨⟨_, le, _, s⟩, v⟩, e⟩ =>
      (f le ⟨_, _, _, s, e⟩ (e.koszulHomologyLength_of_isExt.1.trans (add_le_add v u.2))).mono long)).trans_eq (by ring)⟩
  rw [mul_assoc]
  refine main (Y := (𝕋 · |>.base)) (L := fun i => own (Y := (𝕋 i).base) (h := h i) (am i) (kind _ (H i) ∅)) (F := S) (T := fun i => shortOf (Z i)) parted (⟨ray ·, rfl⟩) (cancel g) (cancel g') ?_ (fun ε p => ?_) pos ?_
  · obtain ⟨B, f⟩ := free 1
    refine ⟨(Finset.Icc 1 n).card • B, (f.and good).mono fun i ⟨f, k⟩ => ?_⟩
    exact (f (U := (R i).obj (S i)) (k := 1) (by simp) (by simpa using within_add (cls ((R i).obj (S i))) 0) le_rfl).bed.size_le (am i) k.1 (ray i)
  · obtain ⟨η, z, lt⟩ := exists_pos_mul_lt p ((c + c') * (n * x))
    obtain ⟨B, f⟩ := free x
    refine ⟨η, z, fun M k => ?_⟩
    replace f {y} (l : x * η ≤ y) : ∀ᶠ i in 𝒰, IsFree n y (D i) (h i) B (toGround γ (M i)) := (f.and k).mono fun i ⟨f, ⟨_, le, _, s⟩, v⟩ => f le ⟨_, _, _, s, .refl _⟩ (v.trans l)
    have weak := (f (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0))).mono fun _ f => f.mono long
    obtain ⟨i, u, v, f, k⟩ := ((g.shape (by positivity) weak).and ((g'.shape (by positivity) weak).and ((f le_rfl).and good))).exists
    obtain ⟨q, s⟩ := shape (am i) k.1 (by positivity) f
    exact (abs_sub_le _ (t i q) _).trans (by linarith only [u s, (abs_sub_comm ..).trans_le (v s), lt])
  filter_upwards [good] with i ⟨_, _, ⟨s, near⟩, _⟩
  have under j (l : j ≤ K) : Unique.Under (S i) 1 (Unique.own ((E i).twist (j • (𝔹 i).h))) := by
    obtain ⟨V, e⟩ := Unique.cls_surjective (∑ k ∈ (Finset.Iic K).erase j, Unique.own ((E i).twist (k • h i)))
    rw [Unique.Under, one_nsmul, sum, ← Finset.add_sum_erase _ _ (Finset.mem_Iic.2 l), ← e, ray]
    exact ⟨_, Unique.isExt_mono (Limits.biprod.inl : spaces ((E i).twist (j • h i)) ⟶ _ ⊞ V)⟩
  refine ⟨same i, (ray i).symm ▸ am i, shortOf_exact _, List.forall_mem_cons.2 ⟨⟨(E i), inferInstance, Z i, rfl, (ray i).symm ▸ s, under, (ray i).symm ▸ near.mono (image_mono (Iic_subset_Iic.2 le_add_self))⟩,
    List.forall_mem_singleton.2 ⟨(E i), inferInstance, ⊤, Unique.moduleClass_eq_of_bijective (Products.GradedSubmodules.incl _) fun _ => ⟨Subtype.val_injective, fun v => ⟨⟨v, trivial⟩, rfl⟩⟩, (ray i).symm ▸ s, under,
      (ray i).symm ▸ (s.isPair (am i) (forall_mem_image.2 fun k _ => convex_nsmul (am i).nef k)).right.mono le_rfl pos.le⟩⟩⟩

end FormsAsCovers.Summit.Robustness.Values
