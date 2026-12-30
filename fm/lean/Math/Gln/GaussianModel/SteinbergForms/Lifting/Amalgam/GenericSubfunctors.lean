import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.Sections
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Limits.Comma

noncomputable section

namespace SteinbergForms.Lifting.Amalgam
open CategoryTheory Limits RamanujanBound ZeroObject

variable {C : Type} [SmallCategory C] [Abelian C] {D E : LenCat ℚ}

theorem exact_of_short (F : C ⥤ D) [F.Additive] (h : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := (F.exact_tfae.out 1 4).1 h

abbrev ofRanks (F : D ⥤ E) [F.Additive] (h : SameRanks F (𝟭 D)) : LenFunctor ℚ D E 1 :=
  have e := exact_of_short F fun _ s => h.shortExact (s.map_of_exact _)
  ⟨F, ‹_›, inferInstance, e.1, e.2, ⟨fun X => by simpa using h.len_obj X⟩⟩

variable (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H]

abbrev Diagram := Comma (𝟭 D) H

instance instPreservesFiniteLimitsCommaCarrierRatIdFst : PreservesFiniteLimits (Comma.fst (𝟭 D) H) := ⟨fun _ _ _ => ⟨preservesLimit_of_preserves_limit_cone
  (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)⟩⟩
instance instPreservesFiniteLimitsCommaCarrierRatIdSnd : PreservesFiniteLimits (Comma.snd (𝟭 D) H) := ⟨fun _ _ _ => ⟨preservesLimit_of_preserves_limit_cone
  (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)⟩⟩
instance instPreservesFiniteColimitsCommaCarrierRatIdFst : PreservesFiniteColimits (Comma.fst (𝟭 D) H) := ⟨fun _ _ _ => inferInstance⟩
instance instPreservesFiniteColimitsCommaCarrierRatIdSnd : PreservesFiniteColimits (Comma.snd (𝟭 D) H) := ⟨fun _ _ _ => inferInstance⟩

instance : Abelian (Diagram H) :=
  haveI {X Y : Diagram H} (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    have a : IsIso (Abelian.coimageImageComparison f).left := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Abelian.PreservesCoimageImageComparison.iso (Comma.fst _ _) f)).2 (inferInstanceAs (IsIso _))
    have b : IsIso (Abelian.coimageImageComparison f).right := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Abelian.PreservesCoimageImageComparison.iso (Comma.snd _ _) f)).2 (inferInstanceAs (IsIso _))
    exact (Comma.isoMk (@asIso _ _ _ _ _ a) (@asIso _ _ _ _ _ b) (Abelian.coimageImageComparison f).w).isIso_hom
  .ofCoimageImageComparisonIsIso

instance [Linear ℚ C] : Linear ℚ (Diagram H) where
  homModule X Y :=
    letI : SMul ℚ (X ⟶ Y) := ⟨fun c f => ⟨c • f.left, c • f.right, by have := f.w; simp_all⟩⟩
    Function.Injective.module ℚ (((Comma.fst (𝟭 D) H).mapAddHom).prod (Comma.snd (𝟭 D) H).mapAddHom)
      (fun _ _ e => Comma.hom_ext _ _ congr($e.1) congr($e.2)) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Comma.hom_ext _ _ (Linear.smul_comp ..) (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Comma.hom_ext _ _ (Linear.comp_smul ..) (Linear.comp_smul ..)

instance {X Y : Diagram H} (i : X ⟶ Y) [Mono i] : Mono i.left := (Comma.fst _ _).map_mono i
instance {X Y : Diagram H} (i : X ⟶ Y) [Mono i] : Mono i.right := (Comma.snd _ _).map_mono i

abbrev old : D ⥤ Diagram H where
  obj B := ⟨B, 0, 0⟩
  map f := ⟨f, 𝟙 _, by simp⟩

instance : (old H).Additive := ⟨Comma.hom_ext _ _ rfl ((isZero_zero C).eq_of_src ..)⟩

abbrev graph : C ⥤ Diagram H where
  obj A := ⟨H.obj A, A, 𝟙 _⟩
  map f := ⟨H.map f, f, by simp⟩

variable [Linear ℚ C]

theorem exists_generic [PreservesFiniteColimits H] {e : C → ℝ} (add : IsAdditive e) (pos : ∀ A, 0 ≤ e A) (le : ∀ A, e A ≤ len (H.obj A)) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1) (Γ : C ⥤ E) (ι : Γ ⟶ H ⋙ T.toFunctor), (∀ A, len (Γ.obj A) = e A) ∧
      ∀ {G : C ⥤ D} [G.PreservesMonomorphisms] (π : H ⟶ G), (∀ A, Epi (π.app A)) → ∀ A c,
        (∀ A' (i : A' ⟶ A), Mono i → e A' ≤ len (G.obj A') + c) → e A - c ≤ rank (ι.app A ≫ T.map (π.app A)) := by
  let ν (X : Diagram H) := len X.left - len (H.obj X.right) + e X.right
  have bound {X Y : Diagram H} (i : X ⟶ Y) (_ : Mono i) : ν X ≤ len Y.left := by linarith [le X.right, len_le_of_mono i.left]
  have h : IsEuler ν := ⟨fun S s => by
    have a := len_add _ (s.map_of_exact (Comma.fst _ _))
    have b := isAdditive_len.comp H _ (s.map_of_exact (Comma.snd _ _))
    have c := add _ (s.map_of_exact (Comma.snd _ _))
    dsimp at a b c; linarith, fun X => ⟨_, fun _ => bound⟩⟩
  have key {X Y : Diagram H} (u : X ⟶ Y) (c) (b : ∀ A (i : A ⟶ X), Mono i → i.left ≫ u.left = 0 → ν A ≤ c) :
      len (h.sections.obj X) - c ≤ rank (h.sections.map u) := by
    rw [h.rank_sections, h.len_sections, sub_le_sub_iff_left]
    exact nuPlus_le fun A i _ => b A (i ≫ kernel.ι u) inferInstance congr($(show (i ≫ kernel.ι u) ≫ u = 0 by simp).left)
  have l (B) : len (h.sections.obj ((old H).obj B)) = len B := (h.len_sections _).trans <| (nuPlus_le fun _ => bound).antisymm <| by
    simpa [ν, add.of_isZero (isZero_zero C), len_of_isZero (H.map_isZero (isZero_zero C))] using h.le_plus (𝟙 ((old H).obj B))
  have m {X : Diagram H} {A} (i : X ⟶ (graph H).obj A) : X.hom ≫ H.map i.right = i.left := by simpa using i.w.symm
  have g (A) : len (h.sections.obj ((graph H).obj A)) = e A := by
    refine (h.len_sections _).trans (le_antisymm (nuPlus_le fun X i _ => ?_) (by simpa [ν] using h.le_plus (𝟙 ((graph H).obj A))))
    have := mono_of_mono_fac (m i)
    have : len X.left ≤ _ := len_le_of_mono X.hom
    linarith [add.of_mono i.right, pos (cokernel i.right)]
  refine ⟨.of h.Sections, ofRanks (E := .of h.Sections) (old H ⋙ h.sections) fun B B' f => le_antisymm ?_ ?_, graph H ⋙ h.sections,
    Functor.whiskerRight (G := graph H) (H := H ⋙ old H) ⟨fun A => ⟨𝟙 _, 0, by simp⟩, fun _ _ _ => by ext <;> simp⟩ h.sections, g, fun {G} _ π p A c b => ?_⟩
  · conv_lhs => rw [← image.fac f, Functor.map_comp]
    exact (rank_comp_le_mid ..).trans (l _).le
  · refine le_trans (by simp [l]) (key ((old H).map f) (len B - rank f) fun X i _ z => ?_)
    linarith [le X.right, rank_add_rank_le z, rank_of_mono i.left]
  refine g A ▸ (key _ c fun X i _ z => ?_).trans (congrArg rank (h.sections.map_comp _ _)).le
  have := mono_of_mono_fac (m i)
  have w : X.hom ≫ π.app X.right = 0 := zero_of_comp_mono (G.map i.right) (by rw [Category.assoc, ← π.naturality, reassoc_of% m i]; simpa using z)
  have : rank X.hom = len X.left := rank_of_mono _
  linarith [b _ i.right inferInstance, rank_add_rank_le w, rank_of_epi (π.app X.right)]

theorem exists_section [PreservesFiniteColimits H] {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.PreservesMonomorphisms] (p : H ⟶ F) (q : H ⟶ G) (hp : ∀ A, Epi (p.app A)) (hq : ∀ A, Epi (q.app A)) (l : ∀ A, len (F.obj A) = len (G.obj A)) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1) (Γ : C ⥤ E) (ι : Γ ⟶ H ⋙ T.toFunctor),
      IsIso (ι ≫ Functor.whiskerRight p T.toFunctor) ∧ IsIso (ι ≫ Functor.whiskerRight q T.toFunctor) := by
  obtain ⟨E, T, Γ, ι, e, h⟩ := exists_generic H (isAdditive_len.comp F) (by simp) fun A => len_le_of_epi (p.app A)
  have {G : C ⥤ D} [G.PreservesMonomorphisms] (q : H ⟶ G) (hq : ∀ A, Epi (q.app A)) (l : ∀ A, len (F.obj A) = len (G.obj A)) :
      IsIso (ι ≫ Functor.whiskerRight q T.toFunctor) := (NatTrans.isIso_iff_isIso_app _).2 fun A => by
    have := (rank_le_src _).antisymm (le_trans (by simp [e]) (h q hq A 0 (by simp [l])))
    exact (isIso_iff_rank _).2 ⟨this, this.trans (by simp [e, l, len_obj T.toFunctor])⟩
  exact ⟨E, T, Γ, ι, this p hp fun _ => rfl, this q hq l⟩

end SteinbergForms.Lifting.Amalgam
