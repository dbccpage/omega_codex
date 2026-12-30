import Gln.GaussianModel.Foundations.Lines.LatticeModel.Free.Coordinates
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Span.MainResults
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Defs

noncomputable section
namespace GaussianFoundations.Lines.Model
open Galois Function Coords ENNReal NNReal
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {Λ J : Type} {I : Λ → Type} {R S T : Set Λ} [Finite Λ] [Nonempty Λ]

variable (Λ) in
def blocks : Λ × Site ≃ Site := (Cardinal.eq.1 (by
  simpa using Cardinal.mul_eq_right (Cardinal.aleph0_le_mk Site) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)) (Cardinal.mk_ne_zero Λ))).some

def sitesOf (S : Set Λ) : Set Site := {s | ((blocks Λ).symm s).1 ∈ S}

theorem sitesOf_mono (l : S ⊆ T) : sitesOf S ⊆ sitesOf T := fun _ m => l m
theorem disjoint_sitesOf (d : Disjoint S T) : Disjoint (sitesOf S) (sitesOf T) := d.preimage fun s => ((blocks Λ).symm s).1

theorem sitesOf_eq_empty (c : (sitesOf S).Countable) : sitesOf S = ∅ := Set.eq_empty_of_forall_notMem fun s m =>
  Set.not_countable_univ ((c.preimage ((blocks Λ).injective.comp (Prod.mk_right_injective ((blocks Λ).symm s).1))).mono
    fun t _ => by simpa [sitesOf] using m)

variable [∀ i, Nonempty (I i)] {X K : Ind Ω (∀ i, I i)}

abbrev freeData : LegData Λ (Ind Ω (∀ i, I i)) where
  Free i X := X.SupportedOnSites₂ (sitesOf {i}ᶜ) ∧ Flat {i}ᶜ X
  excess S X Y := (X.pull (fill S)).excess (Y.pull (fill S))

section
attribute [local instance] freeData

theorem Coords.lies_iff_flat : Lies S X ↔ X.SupportedOnSites₂ (sitesOf S) ∧ Flat S X := by
  refine ⟨fun h => ?_, fun h i n => have l := Set.subset_compl_singleton_iff.2 n; ⟨h.1.mono (sitesOf_mono l), h.2.mono l⟩⟩
  rw [← compl_compl S]
  refine Set.Finite.induction_on_subset (motive := fun U _ => X.SupportedOnSites₂ (sitesOf Uᶜ) ∧ Flat Uᶜ X) Sᶜ (Set.toFinite _) ?_ fun {i U} m _ _ k => ?_
  · rw [Set.compl_empty]; exact ⟨X.on_univ, flat_univ⟩
  · rw [Set.insert_eq, Set.compl_union]; exact ⟨(h i m).1.inter k.1, (h i m).2.inter k.2⟩

theorem Coords.lies_lift (c : Coords I S J) {Y : Ind Ω J} : Lies S (c.lift Y) ↔ Y.SupportedOnSites₂ (sitesOf S) := by
  rw [lies_iff_flat]
  refine ⟨fun h => ?_, fun h => ⟨(h.cross Ind.on_top).pull _, c.flat_iff.2 ⟨Y, rfl⟩⟩⟩
  rw [← c.pull_lift Y (s := fun a => fill S fun i => surjInv c.surjective a i) (fun _ => Classical.arbitrary _)
    (fun a => .trans (c.eq_iff.2 fun i m => by simp [fill, m]) (surjInv_eq c.surjective a)) fun _ _ n => by simp [fill, n]]
  exact h.1.pull _

theorem Coords.exists_lift (c : Coords I S J) (h : Lies S X) : ∃ Y : Ind Ω J, Y.SupportedOnSites₂ (sitesOf S) ∧ c.lift Y = X := by
  obtain ⟨Y, rfl⟩ := c.flat_iff.1 (lies_iff_flat.1 h).2
  exact ⟨Y, c.lies_lift.1 h, rfl⟩

theorem Coords.exists_image (c : Coords I S J) {s : Set (Ind Ω (∀ i, I i))} (h : ∀ X ∈ s, Lies S X) :
    ∃ t : Set (Ind Ω J), (∀ Y ∈ t, Y.SupportedOnSites₂ (sitesOf S)) ∧ c.lift '' t = s :=
  ⟨c.lift ⁻¹' s, fun _ m => c.lies_lift.1 (h _ m), Set.image_preimage_eq_of_subset fun X m => (c.exists_lift (h X m)).imp fun _ => And.right⟩

theorem Coords.excess_lift (c : Coords I S J) (X Y : Ind Ω J) : excess S (c.lift X) (c.lift Y) = X.excess Y := by
  obtain ⟨f, s, e⟩ := c.exists_rename (std I S)
  simp only [LegData.excess, ← c.lift_pull _ _ rfl e, pull_fill, Ind.excess_pull s]

theorem Coords.free_iff_lies {i} : Free i X ↔ Lies {i}ᶜ X := (lies_iff_flat (S := {i}ᶜ)).symm

theorem Coords.le_of_spaces {Y} (h : Lies S X) (l : ∀ W ≤ X, Lies S W → excess S W ⊥ ≠ ∞ → W ≤ Y) : X ≤ Y := by
  obtain ⟨X, o, rfl⟩ := (std I S).exists_lift h
  rw [← X.iSup_of, lift_iSup]
  refine iSup_le fun F => l _ ((lift_le_lift _).2 (Ind.of_le_iff.2 le_rfl)) ((lies_lift _).2 (Ind.on_of (o F) _)) ?_
  rw [← (std I S).lift_bot, excess_lift, Ind.excess_of]; exact ofReal_ne_top

theorem Coords.exists_span (j : SitedFieldEmbedding Ω Ω') (d : Disjoint R S) (hX : Lies (R ∪ S) X) (hK : Lies S K) : ∃ W, Lies R W ∧ X ≤ W ⊔ K ∧
    ∀ W₀ ≤ W, ∀ B, Lies R W₀ → Lies R B → excess R W₀ B ≠ ∞ → ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0, ∀ {T} {V V' Z : Ind Ω' (∀ i, I i)},
      Disjoint (R ∪ S) T → Lies T V → Lies T V' → Lies (R ∪ T) Z → B.map j.toEmb ≤ Z → V' ≤ Z → excess (R ∪ T) (W₀.map j.toEmb ⊓ V) Z ≤
        η * excess T V V' + C * excess (R ∪ S ∪ T) (X.map j.toEmb ⊓ V) (Z ⊔ K.map j.toEmb) := by
  have r := std I R; have s := std I S
  obtain ⟨X, oX, rfl⟩ := (r.prod s d).exists_lift hX
  obtain ⟨K, oK, rfl⟩ := s.exists_lift hK
  obtain ⟨W, oW, l, H⟩ := Ind.exists_span j (disjoint_sitesOf d) sitesOf_eq_empty oX oK
  refine ⟨r.lift W, r.lies_lift.2 oW, by rwa [← r.lift_cross_sup s W d, lift_le_lift], fun W₀ l B hW hB f η p => ?_⟩
  obtain ⟨W₀, o, rfl⟩ := r.exists_lift hW
  obtain ⟨B, oB, rfl⟩ := r.exists_lift hB
  obtain ⟨C, H⟩ := H W₀ (r.lift_le_lift.1 l) B o oB (by rwa [excess_lift] at f) η p
  refine ⟨C, fun {T V V' Z} e hV hV' hZ lB lV => ?_⟩
  have t := std I T
  have ⟨a, b⟩ := Set.disjoint_union_left.1 e
  have b : Disjoint (R ∪ T) S := d.union_left b.symm
  obtain ⟨V, oV, rfl⟩ := t.exists_lift hV
  obtain ⟨V', oV', rfl⟩ := t.exists_lift hV'
  obtain ⟨Z, oZ, rfl⟩ := (r.prod t a).exists_lift hZ
  rw [map_lift, ← r.lift_cross_top t _ a, lift_le_lift] at lB
  rw [← r.lift_top_cross t a, lift_le_lift] at lV
  rw [map_lift, map_lift, map_lift, ← r.lift_cross t _ a, ← lift_cross _ t _ e, ← lift_cross_sup _ s _ b,
    ← ((r.prod t a).prod s b).lift_pull ((r.prod s d).prod t e) _ (Set.union_right_comm ..) (f := fun p => ((p.1.1, p.2), p.1.2)) fun _ => rfl]
  simp only [excess_lift]
  have v := sitesOf_mono e.subset_compl_left
  exact H (oV.mono v) (oV'.mono v) (oZ.mono (sitesOf_mono b.subset_compl_right)) lB lV

private theorem map_id (X : Ind Ω J) : X.map (SitedFieldEmbedding.id Ω).toEmb = X := X.map_id

instance freeLegs : Legs Λ (Ind Ω (∀ i, I i)) where
  toLegData := freeData
  finite := ‹_›
  elements := Ind.elements ..
  inf_sSup X d := by rw [sSup_eq_iSup', Ind.inf_iSup d.directed_val, iSup_subtype']
  free_sSup {i s} h := by
    obtain ⟨t, o, rfl⟩ := (std I {i}ᶜ).exists_image fun X m => free_iff_lies.1 (h X m)
    rw [free_iff_lies, ← lift_sSup, lies_lift, sSup_eq_iSup']; exact .iSup fun Y => o _ Y.2
  free_sInf {i s} h := by
    obtain ⟨t, o, rfl⟩ := (std I {i}ᶜ).exists_image fun X m => free_iff_lies.1 (h X m)
    rw [free_iff_lies, ← lift_sInf, lies_lift, sInf_eq_iInf']; exact .iInf fun Y => o _ Y.2
  union i := top_unique (le_of_spaces (S := {i}) ((std I {i}).lift_top (Ω := Ω) ▸ (lies_lift _).2 Ind.on_top) fun _ _ h f => le_sSup ⟨h, f⟩)
  excess_empty := by
    let c : Coords I ∅ Unit := ⟨fun _ => (), fun _ => ⟨Classical.arbitrary _, rfl⟩, by simp⟩
    rw [← c.lift_top, ← c.lift_bot, excess_lift, ← Ind.of_top surjective_id, Ind.excess_of, Ind.part_bot injective_id]; simp
  excess_eq_zero {S X Y} h k := by
    obtain ⟨⟨X, -, rfl⟩, Y, -, rfl⟩ := And.intro ((std I S).exists_lift h) ((std I S).exists_lift k)
    rw [excess_lift, lift_le_lift, Ind.isExcess.eq_zero]
  excess_sup {S X Y} h k := by
    obtain ⟨⟨X, -, rfl⟩, Y, -, rfl⟩ := And.intro ((std I S).exists_lift h) ((std I S).exists_lift k)
    rw [← lift_sup, excess_lift, excess_lift, Ind.isExcess.sup_left]
  excess_inf _ _ := by simp only [LegData.excess, Ind.pull_inf, Ind.isExcess.inf_right]
  excess_add _ _ _ l l' := Ind.isExcess.add (Ind.pull_mono _ l) (Ind.pull_mono _ l')
  excess_sSup {S s Y} h k d := by
    obtain ⟨⟨t, -, rfl⟩, Y, -, rfl⟩ := And.intro ((std I S).exists_image h) ((std I S).exists_lift k)
    simp only [← lift_sSup, iSup_image, excess_lift]
    exact Ind.isExcess.sSup Y ((directedOn_image.1 d).mono fun _ _ => (lift_le_lift _).1)
  excess_sInf {S s X} k h d := by
    obtain ⟨⟨t, -, rfl⟩, X, -, rfl⟩ := And.intro ((std I S).exists_image h) ((std I S).exists_lift k)
    simp only [← lift_sInf, iSup_image, excess_lift]
    exact Ind.isExcess.sInf X ((directedOn_image.1 d).mono fun _ _ => (lift_le_lift _).1)
  excess_mul {S T X Y X' Y'} d h k h' k' := by
    obtain ⟨⟨X, a, rfl⟩, Y, b, rfl⟩ := And.intro ((std I S).exists_lift h) ((std I S).exists_lift k)
    obtain ⟨⟨X', a', rfl⟩, Y', b', rfl⟩ := And.intro ((std I T).exists_lift h') ((std I T).exists_lift k')
    rw [← lift_cross _ _ _ d, ← lift_cross_sup _ _ _ d]; simp only [excess_lift]
    exact Ind.excess_cross a b a' b' (disjoint_sitesOf d)
  exists_span d h k := by
    have z {S} : Lies S (⊥ : Ind Ω (∀ i, I i)) := (std I S).lift_bot (Ω := Ω) ▸ (lies_lift _).2 Ind.on_bot
    obtain ⟨W, o, l, H⟩ := exists_span (.id Ω) d h k
    simp only [map_id] at H
    exact ⟨W, o, l, fun W₀ l o f η p => (H W₀ l ⊥ o z f η p).imp fun C H _ _ _ d v k => H d v z k bot_le bot_le⟩

end

instance : StrongSpans (Ind Ω (∀ i, I i)) := ⟨fun d h k => by simpa only [map_id] using exists_span (.id Ω) d h k⟩

theorem Coords.lies_map (j : SitedFieldEmbedding Ω Ω') : Lies S (X.map j.toEmb) ↔ Lies S X := by
  refine lies_iff_flat.trans (.trans (and_congr (Ind.on_map j) ⟨fun ⟨Y, e⟩ => ⟨X.pull (fill S), ?_⟩, ?_⟩) lies_iff_flat.symm)
  · rintro ⟨Y, rfl⟩; exact ⟨_, (map_lift ..).symm⟩
  · rw [← Ind.map_inj j.toEmb, map_lift, Ind.map_pull, ← e, pull_fill]

theorem Coords.map_span (j : SitedFieldEmbedding Ω Ω') (X) (k : Lies S K) : (span S K X).map j.toEmb = span S (K.map j.toEmb) (X.map j.toEmb) := by
  have u {L} [LegData Λ L] {X : L} : Lies (Sᶜ ∪ S) X := fun _ h => by simp at h
  obtain ⟨W, o, l, H⟩ := exists_span (X := X) j disjoint_compl_left u k
  have z {Ω} [Tensor Ω] [Complete Ω] {S} : Lies S (⊥ : Ind Ω (∀ i, I i)) := (std I S).lift_bot (Ω := Ω) ▸ (lies_lift _).2 Ind.on_bot
  have least {Z} (h : Lies Sᶜ Z) (l : X.map j.toEmb ≤ Z ⊔ K.map j.toEmb) : W.map j.toEmb ≤ Z := by
    suffices W ≤ ⨆ (Y : Ind Ω (∀ i, I i)) (_ : Y.map j.toEmb ≤ Z), Y by grw [this]; simp
    refine le_of_spaces o fun W₀ m o f => le_iSup₂_of_le W₀ ?_ le_rfl
    refine (Legs.excess_eq_zero ((lies_map j).2 o) h).1 (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η p _ => ?_))
    obtain ⟨C, H⟩ := H W₀ m ⊥ o z f η p
    have : excess (Sᶜ ∪ ∅) (W₀.map j.toEmb ⊓ ⊤) Z ≤ η * excess ∅ (⊤ : Ind Ω' (∀ i, I i)) ⊥ +
        C * excess (Sᶜ ∪ S ∪ ∅) (X.map j.toEmb ⊓ ⊤) (Z ⊔ K.map j.toEmb) :=
      H (Set.disjoint_empty _) ((std I ∅).lift_top (Ω := Ω') ▸ (lies_lift _).2 Ind.on_top) z (by rwa [Set.union_empty]) (by simp) bot_le
    rw [Set.union_empty, Set.union_empty, inf_top_eq, inf_top_eq, Legs.excess_empty, (Legs.excess_eq_zero u u).2 l] at this
    simpa using this
  have a : span S K X = W := IsLeast.csInf_eq ⟨⟨o, l⟩, fun Z h =>
    (Ind.map_le_map _).1 (least ((lies_map j).2 h.1) (by rw [← Ind.map_sup]; exact Ind.map_mono _ h.2))⟩
  rw [a]
  exact le_antisymm (le_sInf fun Z h => least h.1 h.2) (sInf_le ⟨(lies_map j).2 o, by rw [← Ind.map_sup]; exact Ind.map_mono _ l⟩)

variable (I) in
theorem exists_freeExt (j : SitedFieldEmbedding Ω Ω') : ∃ f : Legs.Ext (Ind Ω (∀ i, I i)) (Ind Ω' (∀ i, I i)), ∀ X, f X = X.map j.toEmb := by
  refine ⟨⟨⟨⟨Ind.map j.toEmb, fun s => ?_⟩, fun s => ?_⟩, lies_map j, fun {S X Y} h k => ?_, map_span j⟩, fun _ => rfl⟩
  · rw [sInf_image, sInf_eq_iInf]; simp only [Ind.map_iInf]
  · rw [sSup_image, sSup_eq_iSup]; simp only [Ind.map_iSup]
  · change ((X.map j.toEmb).pull (fill S)).excess ((Y.map j.toEmb).pull (fill S)) = (X.pull (fill S)).excess (Y.pull (fill S))
    simp only [← Ind.map_pull, Ind.excess_map]

end GaussianFoundations.Lines.Model
