import Gln.GaussianModel.SteinbergForms.Lifting.Basic.MatrixRanks
import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.Main

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Degrees Filter ZeroObject
open scoped RamanujanBound.Freyd

variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C D : LenCat ℚ} {c : ℝ}

namespace Degrees

structure Cat (A : Degrees B J) where of :: deg : J

instance : SmallCategory A.Cat where
  Hom a b := A.hom a.deg b.deg
  id _ := ⟨1, A.one_mem _⟩
  comp f g := ⟨g * f, A.mul_mem g.2 f.2⟩
  assoc _ _ _ := Subtype.ext (mul_assoc ..).symm

instance : Preadditive A.Cat where
  homGroup a b := inferInstanceAs (AddCommGroup (A.hom a.deg b.deg))
  add_comp _ _ _ _ _ _ := Subtype.ext (mul_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (add_mul ..)

instance : Linear ℚ A.Cat where
  homModule a b := inferInstanceAs (Module ℚ (A.hom a.deg b.deg))
  smul_comp _ _ _ c f g := Subtype.ext (mul_smul_comm c g.1 f.1)
  comp_smul _ _ _ f c g := Subtype.ext (smul_mul_assoc c g.1 f.1)

namespace Mod

abbrev functor (N : A.Mod C) : A.Cat ⥤ C where
  obj a := N.obj a.deg
  map f := N.act _ _ f.1
  map_id _ := N.act_one _
  map_comp f g := N.act_mul g.2 f.2

instance (N : A.Mod C) : N.functor.Additive := ⟨fun {_ _ f g} => N.act_add f.2 g.2⟩

theorem exists_iso_of_ranks {M N : A.Mod C} (h : M.ranks = N.ranks) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ C E 1), Nonempty (M.map T.toFunctor ≅ N.map T.toFunctor) := by
  obtain ⟨Q, _, _, _, _, I, _, _⟩ := exists_hull A.Cat
  obtain ⟨E, T, ⟨e⟩⟩ := exists_iso_of_sameRanks (F := I ⋙ Freyd.matLift M.functor) (G := I ⋙ Freyd.matLift N.functor)
    fun _ _ f => congrFun h ⟨_, _, _, fun i j => (I.map f i j).2⟩
  let k (N : A.Mod C) := matLiftIso N.functor
  let e : M.functor ⋙ T.toFunctor ≅ N.functor ⋙ T.toFunctor := Functor.isoWhiskerRight (k M).symm _ ≪≫ Functor.isoWhiskerLeft (Mat_.embedding _)
    (((Functor.whiskeringLeft _ _ E).obj I).preimageIso (X := Freyd.matLift M.functor ⋙ T.toFunctor) (Y := Freyd.matLift N.functor ⋙ T.toFunctor) e) ≪≫
    Functor.isoWhiskerRight (k N) T.toFunctor
  exact ⟨E, T, ⟨isoMk (fun a => e.app ⟨a⟩) fun {a b s} m => e.hom.naturality (X := ⟨a⟩) (Y := ⟨b⟩) ⟨s, m⟩⟩⟩

theorem exists_mono_of_ranks {M N : A.Mod C} (h : M.ranks = c • N.ranks) (l : c ≤ 1) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ C E 1) (u : M.map T.toFunctor ⟶ N.map T.toFunctor), Mono u := by
  obtain p | p := le_or_gt c 0
  · exact ⟨C, .id ℚ C, 0, mono_of_app _ fun a => (isZero_of_len (le_antisymm ((len_of_ranks h a).trans_le
      (mul_nonpos_of_nonpos_of_nonneg p (len_nonneg _))) (len_nonneg _))).mono _⟩
  obtain ⟨D, ⟨I⟩, ⟨G⟩⟩ := exists_common C (C.rescale c p)
  replace G := (C.toRescale c p).trans G
  obtain ⟨E, T, τ, m⟩ := exists_mono G I l
  obtain ⟨F, U, ⟨e⟩⟩ := exists_iso_of_ranks (M := M.map (I.trans T).toFunctor) (N := N.map (G.trans T).toFunctor)
    (show ((M.map I.toFunctor).map T.toFunctor).ranks = ((N.map G.toFunctor).map T.toFunctor).ranks by
      rw [ranks_map _ T.toFunctor, ranks_map _ T.toFunctor, M.ranks_map, N.ranks_map, h, one_smul])
  have := mono_of_app (N.mapNat τ) fun _ => m _
  have := (mapFunctor A U.toFunctor).map_mono (N.mapNat τ)
  exact ⟨F, (I.trans T).trans U, _, @mono_comp _ _ _ _ _ e.hom inferInstance _ this⟩

end Degrees.Mod

structure Stage where
  cat : LenCat ℚ
  emb (C : LenCat ℚ) : C ⥤ cat
  additive (C : LenCat ℚ) : (emb C).Additive

namespace Stage
attribute [instance] additive

class Has (x : Stage) (C : LenCat ℚ) : Prop where
  rank_map {X Y : C} (f : X ⟶ Y) : rank ((x.emb C).map f) = rank f

variable {x y : Stage}

abbrev functor (x : Stage) (C : LenCat ℚ) [x.Has C] : LenFunctor ℚ C x.cat 1 := Amalgam.ofRanks (x.emb C) fun _ _ => Has.rank_map

instance [x.Has C] : PreservesFiniteLimits (x.emb C) := (x.functor C).leftExact

instance [x.Has C] : PreservesFiniteColimits (x.emb C) := (x.functor C).rightExact

instance [x.Has C] : Scales (x.emb C) 1 := (x.functor C).scales

def Below (x y : Stage) : Prop := ∃ T : LenFunctor ℚ x.cat y.cat 1, ∀ C, x.Has C → y.emb C = x.emb C ⋙ T.toFunctor

theorem Below.has (h : x.Below y) (k : x.Has C) : y.Has C :=
  let ⟨T, e⟩ := h; ⟨fun f => by rw [e C k, Functor.comp_map, rank_map T.toFunctor, k.rank_map, one_mul]⟩

theorem Below.refl (x : Stage) : x.Below x := ⟨.id _ _, fun _ _ => rfl⟩

theorem Below.trans {z} (h : x.Below y) (k : y.Below z) : x.Below z :=
  let ⟨T, e⟩ := h; let ⟨U, f⟩ := k; ⟨T.trans U, fun C m => by rw [f C (h.has m), e C m]; rfl⟩

def late : Filter Stage where
  sets := {s | ∀ x : Stage, ∃ y, x.Below y ∧ ∀ z, y.Below z → z ∈ s}
  univ_sets x := ⟨x, .refl x, by simp⟩
  sets_of_superset h l x := (h x).imp fun _ k => ⟨k.1, fun z m => l (k.2 z m)⟩
  inter_sets h k x := let ⟨y, a, b⟩ := h x; let ⟨z, c, d⟩ := k y; ⟨z, a.trans c, fun w m => ⟨b w (c.trans m), d w m⟩⟩

instance instNonempty : Nonempty Stage := by
  obtain ⟨Q, _, _, _, _, -⟩ := exists_hull (⟨fun _ _ => ⊤, by simp, by simp⟩ : Degrees ℚ Empty).Cat
  let : SemiLength (Formula Q) := ⟨0, by simp, by simp⟩
  exact ⟨.of (NullSerreQuotient (Formula Q)), fun _ => (Functor.const _).obj 0, fun _ => ⟨(isZero_zero _).eq_of_src ..⟩⟩

instance : late.NeBot := ⟨fun h => let ⟨y, _, k⟩ := empty_mem_iff_bot.2 h (Classical.arbitrary _); k y (.refl y)⟩

theorem has (C) : ∀ᶠ x in late, x.Has C := fun x => by
  classical
  by_cases h : x.Has C; · exact ⟨x, .refl x, fun _ l => l.has h⟩
  obtain ⟨E, ⟨T⟩, ⟨I⟩⟩ := exists_common x.cat C
  refine ⟨⟨E, Function.update (x.emb · ⋙ T.toFunctor) C I.toFunctor, fun D => ?_⟩, ⟨T, fun D k => by dsimp only; rw [Function.update_of_ne fun e : D = C => h (e ▸ k)]⟩,
    fun _ l => l.has ⟨fun f => by dsimp only; rw [Function.update_self, rank_map I.toFunctor, one_mul]⟩⟩
  obtain rfl | e := eq_or_ne D C
  exacts [by rw [Function.update_self]; infer_instance, by rw [Function.update_of_ne e]; infer_instance]

theorem mono {M : A.Mod C} {N : A.Mod D} (h : M.ranks = c • N.ranks) (l : c ≤ 1) : ∀ᶠ x in late, ∃ u : M.map (x.emb C) ⟶ N.map (x.emb D), Mono u := by
  intro w
  obtain ⟨x, a, b⟩ := ((has C).and (has D)) w
  obtain ⟨p, q⟩ := b x (.refl x)
  obtain ⟨E, T, u, _⟩ := Mod.exists_mono_of_ranks (M := M.map (x.emb C)) (N := N.map (x.emb D)) (by rwa [M.ranks_map, N.ranks_map, one_smul, one_smul]) l
  have k : x.Below ⟨E, (x.emb · ⋙ T.toFunctor), inferInstance⟩ := ⟨T, fun _ _ => rfl⟩
  refine ⟨_, a.trans k, fun z ⟨U, e⟩ => ?_⟩
  have (F : C ⥤ z.cat) (G : D ⥤ z.cat) [F.Additive] [G.Additive] (f : F = (x.emb C ⋙ T.toFunctor) ⋙ U.toFunctor)
      (g : G = (x.emb D ⋙ T.toFunctor) ⋙ U.toFunctor) : ∃ u : M.map F ⟶ N.map G, Mono u := by
    subst f g; exact ⟨_, (Mod.mapFunctor A U.toFunctor).map_mono u⟩
  exact this _ _ (e C (k.has p)) (e D (k.has q))

end SteinbergForms.Lifting.Stage
