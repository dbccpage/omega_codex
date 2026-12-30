import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction

namespace SteinbergRankThree.Constants.Twists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub GaussianFoundations.Sheaf
variable {L K : Lin} [World L] [World K] {M : SubField L} {j : PartialFieldEmb M K} {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι}

theorem on_image {S} (x : M X) : On S X → On S (j X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← j.map_perm g x, e g h]⟩

variable [Sheaves L] [Sheaves K] {F G : L.Sheaf ι} {F' G' : K.Sheaf ι}

def Same (_ : KeepsHeights j) (F : L.Sheaf ι) (F' : K.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), M X ∧ Bdl X ∧ (sheaf X).map f = F ∧ (sheaf (j X)).map f = F'

theorem fibre_product {α β : Type} [Finite α] [Finite β] {X : L.Sub α} {Y : L.Sub β} (x : Bdl X) (y : Bdl Y) (f : Mat α ι) (f' : Mat β κ) (g : Mat ι κ) :
    (sheaf (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst))).map (f.comp .fst) = (sheaf X).map f ⊓ ((sheaf Y).map f').comap g := by
  rw [sheaf_inf (by in_class) (by in_class), sheaf_prod x y, sheaf_ker]
  ext x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

theorem exists_same (k : KeepsHeights j) : images M.toClass F → ∃ F', Same k F F' := fun ⟨_, _, X, f, m, b, e⟩ => ⟨_, _, _, X, f, m, b, e, rfl⟩

namespace Same
variable {k : KeepsHeights j}

protected theorem sheaf (m : M X) (b : Bdl X) : Same k (sheaf X) (sheaf (j X)) := ⟨ι, ‹_›, X, 1, m, b, by simp, by simp⟩

protected theorem top : Same k (⊤ : L.Sheaf ι) ⊤ := by simpa using Same.sheaf (k := k) (ι := ι) M.top Bdl.top

protected theorem map (g : Mat ι κ) : Same k F F' → Same k (F.map g) (F'.map g) :=
  fun ⟨_, _, X, f, m, b, e, e'⟩ => ⟨_, _, X, g.comp f, m, b, by rw [← e, Lin.Sub.map_map], by rw [← e', Lin.Sub.map_map]⟩

theorem fibre (g : Mat ι κ) {G G'} : Same k F F' → Same k G G' → Same k (F ⊓ comap g G) (F' ⊓ comap g G') := by
  rintro ⟨_, _, X, f, m, x, rfl, rfl⟩ ⟨_, _, Y, f', n, y, rfl, rfl⟩
  refine ⟨_, inferInstance, _, _, ?_, ?_, fibre_product x y f f' g, .trans ?_ (fibre_product (k m x).1 (k n y).1 f f' g)⟩
  · in_class
  · in_class
  rw [j.map_inf (by in_class) (by in_class), j.map_prod m n, j.map_comap _ M.bot, j.map_bot]

protected theorem inf (h : Same k F F') (h' : Same k G G') : Same k (F ⊓ G) (F' ⊓ G') := by simpa using h.fibre 1 h'

protected theorem comap (g : Mat κ ι) (h : Same k F F') : Same k (F.comap g) (F'.comap g) := by simpa using Same.top.fibre g h

protected theorem sup (h : Same k F F') (h' : Same k G G') : Same k (F ⊔ G) (F' ⊔ G') := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (h'.comap _)).map _

protected theorem box {I : ι → L.Sheaf Unit} {I'  : ι → K.Sheaf Unit} (h : ∀ i, Same k (I i) (I' i)) : Same k (box I) (box I') := by
  unfold box inter
  induction @Finset.univ ι (.ofFinite ι) using Finset.cons_induction with
  | empty => exact .top
  | cons i s _ r => simpa only [Finset.inf_cons] using ((h i).comap _).inf r

theorem height_eq : Same k F F' → height F' = height F := by
  rintro ⟨_, _, X, f, m, x, rfl, rfl⟩
  rw [height_map_sheaf f x, height_map_sheaf f (k m x).1, (k m x).2, ← (k (X := X ⊓ ker f) (by in_class) (by in_class)).2,
    j.map_inf m (by in_class), j.map_comap _ M.bot, j.map_bot]

theorem sat_eq : Same k F F' → sat F' = j (sat F) := by
  rintro ⟨_, _, X, f, m, x, rfl, rfl⟩
  rw [Hom.map_map, Hom.map_map, sat_sheaf x, sat_sheaf (k m x).1, j.map_map f m]

theorem full (h : Same k F F') (s : sat F = ⊤) : sat F' = ⊤ := by rw [h.sat_eq, s, j.map_top]

protected theorem move (g) : Same k F F' → Same k (move g F) (move g F') := by
  rintro ⟨_, _, X, f, m, x, rfl, rfl⟩
  exact ⟨_, _, perm g X, f, M.perm_mem g m, Invariant.bdl_perm g x, by rw [Hom.map_map, move_sheaf], by rw [Hom.map_map, move_sheaf, j.map_perm g m]⟩

theorem exists_mul {I H : L.Sheaf Unit} {I' H'} : Same k I I' → Same k H H' →
    ∃ g, Sheaf.Apart I (move g H) ∧ Sheaf.Apart I' (move g H') ∧ Same k (I * move g H) (I' * move g H') := by
  rintro ⟨_, _, X, f, m, x, rfl, rfl⟩ ⟨_, _, Y, f', n, y, rfl, rfl⟩
  obtain ⟨g, i⟩ := exists_indep X Y
  have n' : M (perm g Y) := M.perm_mem g n
  have y' := Invariant.bdl_perm g y
  have i' : Indep (j X) (j (perm g Y)) := i.imp fun _ => And.imp (on_image m) (on_image n')
  have a := apart_sheaf i
  have a' := apart_sheaf i'
  use g
  rw [Hom.map_map, Hom.map_map, move_sheaf, move_sheaf, ← j.map_perm g n]
  refine ⟨by apart, by apart, Same.comap _ ?_⟩
  rw [map_product_map f f' a, map_product_map f f' a', sheaf_product_sheaf i x y', sheaf_product_sheaf i' (k m x).1 (k n' y').1, ← j.map_tens m n']
  exact .map _ (.sheaf (M.tens m n') (Bdl.tens x y'))

end Same
end SteinbergRankThree.Constants.Twists
