import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.GenericSubfunctors
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty
import Mathlib.CategoryTheory.Retract

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Amalgam ZeroObject

variable {C D D' : LenCat ℚ} {c c' : ℝ}

theorem exists_common (C D : LenCat ℚ) : ∃ E : LenCat ℚ, Nonempty (LenFunctor ℚ C E 1) ∧ Nonempty (LenFunctor ℚ D E 1) := by
  have (A : Bool → LenCat ℚ) (b) : Nonempty (LenFunctor ℚ (A b) (LenCat.of (K := ℚ) (∀ b, A b)) 1) := by
    obtain ⟨G, g, h⟩ : ∃ G : ∀ a, A b ⥤ A a, G b = 𝟭 _ ∧ G (!b) = (Functor.const _).obj 0 :=
      ⟨Function.update (fun _ => (Functor.const _).obj 0) b (𝟭 _), by simp⟩
    have _ a : (G a).Additive := by
      obtain rfl | rfl := a.eq_or_eq_not b
      exacts [g ▸ inferInstance, h ▸ ⟨(isZero_zero _).eq_of_src ..⟩]
    refine ⟨ofRanks (E := .of (∀ b, A b)) (Functor.pi' G) fun X Y f => (PiCat.rank_eq _).trans ((Fintype.sum_eq_single b fun a n => ?_).trans ?_)⟩
    · obtain rfl := Bool.eq_not_iff.2 n
      exact (rank_eq_zero_iff (f := (G _).map f)).2 (h ▸ (isZero_zero _).eq_of_src ..)
    · exact congr(rank ($(g).map f))
  exact ⟨_, this (cond · C D) true, this (cond · C D) false⟩

namespace Amalgam
variable {A : Type} [SmallCategory A] [Abelian A] (F G : A ⥤ D) [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

abbrev sum : A ⥤ D where
  obj X := F.obj X ⊞ G.obj X
  map f := biprod.map (F.map f) (G.map f)

instance : (sum F G).Additive where

theorem exact_sum : PreservesFiniteLimits (sum F G) ∧ PreservesFiniteColimits (sum F G) := exact_of_short _ fun S s => by
  have := s.mono_f; have := s.epi_g
  refine .mk' (exact_of_len_le ?_) (inferInstanceAs (Mono (biprod.map ..))) (inferInstanceAs (Epi (biprod.map ..)))
  have a := len_of_exact (s.map_of_exact F).exact
  have b := len_of_exact (s.map_of_exact G).exact
  exact ((len_biprod ..).trans ((congr($a + $b).trans (add_add_add_comm ..)).trans congr($(rank_biprod_map ..) + $(rank_biprod_map ..)).symm)).le

instance : PreservesFiniteLimits (sum F G) := (exact_sum F G).1
instance : PreservesFiniteColimits (sum F G) := (exact_sum F G).2

abbrev fst : sum F G ⟶ F := ⟨fun _ => biprod.fst, by simp⟩
abbrev snd : sum F G ⟶ G := ⟨fun _ => biprod.snd, by simp⟩

theorem exists_iso_of_len [Linear ℚ A] (l : ∀ X, len (F.obj X) = len (G.obj X)) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1), Nonempty (F ⋙ T.toFunctor ≅ G ⋙ T.toFunctor) :=
  let ⟨E, T, _, _, a, b⟩ := exists_section _ (fst F G) (snd F G) (fun _ => inferInstance) (fun _ => inferInstance) l
  ⟨E, T, ⟨(@asIso _ _ _ _ _ a).symm ≪≫ @asIso _ _ _ _ _ b⟩⟩

end Amalgam

theorem exists_iso (F G : LenFunctor ℚ C D c) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1), Nonempty (F.toFunctor ⋙ T.toFunctor ≅ G.toFunctor ⋙ T.toFunctor) :=
  exists_iso_of_len _ _ fun X => (len_obj F.toFunctor X).trans (len_obj G.toFunctor X).symm

theorem exists_retract (F : LenFunctor ℚ C D c) (G : LenFunctor ℚ C D c') (h : c ≤ c') :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1), Nonempty (Retract (F.toFunctor ⋙ T.toFunctor) (G.toFunctor ⋙ T.toFunctor)) := by
  obtain ⟨E, T, Γ, ι, e, k⟩ := exists_generic (sum F.toFunctor G.toFunctor) (isAdditive_len.comp G.toFunctor) (by simp) (by simp)
  have : IsIso (ι ≫ Functor.whiskerRight (snd ..) T.toFunctor) := (NatTrans.isIso_iff_isIso_app _).2 fun A => by
    have := (rank_le_src _).antisymm (le_trans (by simp [e]) (k (snd ..) (fun _ => inferInstance) A 0 (by simp)))
    exact (isIso_iff_rank _).2 ⟨this, this.trans (by simp [e, len_obj T.toFunctor])⟩
  have _e A : Epi ((ι ≫ Functor.whiskerRight (fst ..) T.toFunctor).app A) := by
    refine (epi_iff_rank _).2 ((rank_le_tgt _).antisymm (le_trans ?_ (k (fst ..) (fun _ => inferInstance) A ((c' - c) * len A) fun _ i _ => ?_))) <;>
      simp only [Functor.comp_obj, len_obj T.toFunctor, len_obj F.toFunctor, len_obj G.toFunctor]
    exacts [by linarith, by nlinarith [len_le_of_mono i]]
  obtain ⟨p, e⟩ : ∃ p : (G.trans T).toFunctor ⟶ (F.trans T).toFunctor, ∀ A, Epi (p.app A) :=
    ⟨inv (ι ≫ Functor.whiskerRight (snd ..) T.toFunctor) ≫ ι ≫ Functor.whiskerRight (fst ..) T.toFunctor, fun A => @epi_comp _ _ _ _ _ _ _ _ (_e A)⟩
  have := (G.trans T).leftExact; have := (G.trans T).rightExact; have := (F.trans T).leftExact; have := (F.trans T).rightExact
  obtain ⟨E', T', _, s, _, -⟩ := exists_section _ p p e e fun _ => rfl
  exact ⟨E', T.trans T', ⟨inv (s ≫ Functor.whiskerRight p _) ≫ s, Functor.whiskerRight p T'.toFunctor, (Category.assoc ..).trans (IsIso.inv_hom_id _)⟩⟩

theorem exists_mono (F : LenFunctor ℚ C D c) (G : LenFunctor ℚ C D c') (h : c ≤ c') :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1) (τ : F.toFunctor ⋙ T.toFunctor ⟶ G.toFunctor ⋙ T.toFunctor), ∀ A, Mono (τ.app A) :=
  let ⟨E, T, ⟨r⟩⟩ := exists_retract F G h; ⟨E, T, r.i, fun _ => inferInstance⟩

theorem exists_amalgam (F : LenFunctor ℚ C D c) (G : LenFunctor ℚ C D' c) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1) (T' : LenFunctor ℚ D' E 1), Nonempty (F.toFunctor ⋙ T.toFunctor ≅ G.toFunctor ⋙ T'.toFunctor) :=
  let ⟨_, ⟨I⟩, ⟨J⟩⟩ := exists_common D D'; let ⟨E, T, e⟩ := exists_iso (F.trans I) (G.trans J); ⟨E, I.trans T, J.trans T, e⟩

variable {P : Type} [SmallCategory P] [Preadditive P] [HasFiniteBiproducts P]

theorem len_lift_congr {F : P ⥤ D} {G : P ⥤ D'} [F.Additive] [G.Additive] (h : SameRanks F G) (A) :
    len ((Formula.lift F).obj A) = len ((Formula.lift G).obj A) := by
  have k {D : LenCat ℚ} (F : P ⥤ D) [F.Additive] {X Y} (f : X ⟶ Y) {A} (e : A ≅ kernel ((Formula.of P).map f)) :
      len ((Formula.lift F).obj A) = len (F.obj X) - rank (F.map f) := by
    rw [len_congr ((Formula.lift F).mapIso e ≪≫ PreservesKernel.iso ..), len_kernel]
    exact congr($(len_congr ((Formula.liftIso F).app X)) - $(rank_congr ((Formula.liftIso F).app X) ((Formula.liftIso F).app Y)
      ((Formula.liftIso F).hom.naturality f).symm))
  have e {A : Formula P} : A.IsKernel → len ((Formula.lift F).obj A) = len ((Formula.lift G).obj A) := fun ⟨_, _, f, ⟨e⟩⟩ => by
    rw [k F f e, k G f e, h f, h.len_obj]
  obtain ⟨K₂, K₁, K₀, i, d, p, _, _, a, b, c, _, s, t, _⟩ := A.exists_resolution
  have r {D : LenCat ℚ} (F : P ⥤ D) [F.Additive] :
      len ((Formula.lift F).obj A) = len ((Formula.lift F).obj K₀) - len ((Formula.lift F).obj K₁) + len ((Formula.lift F).obj K₂) := by
    have u : len ((Formula.lift F).obj K₁) = rank ((Formula.lift F).map i) + rank ((Formula.lift F).map d) := len_of_exact (s.map (Formula.lift F))
    have v : len ((Formula.lift F).obj K₀) = rank ((Formula.lift F).map d) + rank ((Formula.lift F).map p) := len_of_exact (t.map (Formula.lift F))
    linarith [rank_of_mono ((Formula.lift F).map i), rank_of_epi ((Formula.lift F).map p)]
  rw [r, r, e a, e b, e c]

variable [Linear ℚ P]

theorem exists_iso_of_sameRanks {F G : P ⥤ D} [F.Additive] [G.Additive] (h : SameRanks F G) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1), Nonempty (F ⋙ T.toFunctor ≅ G ⋙ T.toFunctor) :=
  let ⟨E, T, ⟨e⟩⟩ := exists_iso_of_len _ _ (len_lift_congr h)
  ⟨E, T, ⟨Functor.isoWhiskerRight (Formula.liftIso F).symm _ ≪≫ (Formula.of P).isoWhiskerLeft e ≪≫ Functor.isoWhiskerRight (Formula.liftIso G) _⟩⟩

theorem exists_amalgam_of_sameRanks {F : P ⥤ D} {G : P ⥤ D'} [F.Additive] [G.Additive] (h : SameRanks F G) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1) (T' : LenFunctor ℚ D' E 1), Nonempty (F ⋙ T.toFunctor ≅ G ⋙ T'.toFunctor) :=
  let ⟨_, ⟨I⟩, ⟨J⟩⟩ := exists_common D D'
  let ⟨E, T, e⟩ := exists_iso_of_sameRanks (F := F ⋙ I.toFunctor) (G := G ⋙ J.toFunctor) fun _ _ f =>
    (rank_map I.toFunctor _).trans (h f ▸ (rank_map J.toFunctor _).symm)
  ⟨E, I.trans T, J.trans T, e⟩

end SteinbergForms.Lifting
