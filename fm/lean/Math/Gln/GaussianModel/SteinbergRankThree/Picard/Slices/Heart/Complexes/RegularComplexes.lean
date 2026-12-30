import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Resolution
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Cones
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits Pretriangulated CochainComplex

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {P Y : ModuleCochainComplex₂ ι 𝒜} {W a b c : ι → ℕ} {k : ι}

theorem Reg.mono {M : Deg ι ⥤ 𝒜} (h : Reg W M) (l : a ≤ W) : Reg a M := fun _ _ _ _ e f u => h e f (u.trans l)

theorem Reg.tw {M : Deg ι ⥤ 𝒜} (h : Reg W M) (l : a + b ≤ W) : Reg b ((tw a).obj M) := fun k p q r e f u =>
  @h k (p + a) (q + a) (r + a) (by rw [add_right_comm, e]) (by rw [add_right_comm, f]) (by grw [u, add_comm, l])

theorem shortExact_euler (h : ∀ n, Reg W (Y.X n)) (e : a + Pi.single k 1 = b) (f : b + Pi.single k 1 = c) (l : c ≤ W) :
    let x {a b} (e : a + Pi.single k 1 = b) (i) : (piece a).obj Y ⟶ (piece b).obj Y := (NatTrans.mapHomologicalComplex ((evaluation _ 𝒜).map (Deg.x e i)) _).app Y
    ∃ z, (ShortComplex.mk (biprod.lift (x e 0) (x e 1)) (biprod.desc (x f 1) (-x f 0)) z).ShortExact :=
  ⟨_, shortExact_of_square (square_of_terms fun n => h n e f l)⟩

theorem exists_add_single (h : 0 < c k) : ∃ b < c, b + Pi.single k 1 = c := by
  obtain ⟨b, rfl⟩ : ∃ b, c = Pi.single k 1 + b := ⟨c - Pi.single k 1, funext fun j => by by_cases e : j = k <;> simp [e]; omega⟩
  exact ⟨b, lt_add_of_pos_left _ (by simp), add_comm ..⟩

theorem isIso_twist (g : P ⟶ Y) [IsIso (loc.map g)] (p : ∀ n, Reg (a + 1) (P.X n)) (y : ∀ n, Reg (a + 1) (Y.X n)) : IsIso (loc.map ((twist a).map g)) := by
  suffices h : ∀ c ≤ a + 1, QuasiIso ((piece c).map g) from (isIso_loc _).2 fun b l => h (b + a) (by grw [l, add_comm])
  intro c l
  induction c using WellFoundedLT.induction with | _ c ih
  by_cases u : c ≤ 1
  · exact (isIso_loc g).1 ‹_› c u
  obtain ⟨k, u⟩ : ∃ k, 1 < c k := by simpa [Pi.le_def] using u
  obtain ⟨b, v, f⟩ := exists_add_single (zero_lt_one.trans u)
  obtain ⟨d, w, e⟩ := exists_add_single (c := b) (k := k) (by simpa [← f] using u)
  obtain ⟨_, s⟩ := shortExact_euler p e f l
  obtain ⟨_, t⟩ := shortExact_euler y e f l
  refine HomologicalComplex.HomologySequence.quasiIso_τ₃ ⟨(piece d).map g, biprod.map ((piece b).map g) ((piece b).map g), (piece c).map g, ?_, ?_⟩ s t
    (ih d (w.trans v) ((w.trans v).le.trans l)) ?_
  · apply biprod.hom_ext <;> simp
  · apply biprod.hom_ext' <;> simp
  let _ := HasDerivedCategory.standard 𝒜
  have := ih b v (v.le.trans l)
  let Q := DerivedCategory.Q (C := 𝒜)
  have := preservesBinaryBiproducts_of_preservesBiproducts Q
  dsimp only
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  convert (Q.mapBiprod _ _ ≪≫ biprod.mapIso (asIso (Q.map ((piece b).map g))) (asIso (Q.map ((piece b).map g))) ≪≫ (Q.mapBiprod _ _).symm).isIso_hom
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, Iso.symm_hom, Iso.eq_comp_inv]
  apply biprod.hom_ext <;> simp [Functor.mapBiprod_hom, Q, ← Functor.map_comp]

def IsReg (P : ModuleCochainComplex₂ ι 𝒜) : Prop := ∀ W n, Reg W (P.X n)

theorem IsReg.twist (h : IsReg P) (a : ι → ℕ) : IsReg ((twist a).obj P) := fun _ n => (h _ n).tw le_rfl

theorem IsReg.cone (p : IsReg P) (y : IsReg Y) (g : P ⟶ Y) : IsReg (mappingCone g) := fun W => reg_cone g (p W) (y W)

theorem IsReg.shift (h : IsReg P) (m : ℤ) : IsReg (P⟦m⟧) := fun W n => h W (n + m)

theorem exists_isReg (E : Cls (Der ι 𝒜)) : ∃ P, IsReg P ∧ cls (loc.obj P) = E := by
  obtain ⟨B, rfl⟩ := cls_surjective E
  obtain ⟨P, e, -, h, -⟩ := exists_regular (0 : B ⟶ loc.obj (⊥_ _))
  exact ⟨P, h, cls_eq.2 ⟨e⟩⟩

theorem exists_regular_roof (h : cls (loc.obj P) = cls (loc.obj Y)) : ∃ (Z : ModuleCochainComplex₂ ι 𝒜) (s : Z ⟶ P) (t : Z ⟶ Y), IsReg Z ∧ IsIso (loc.map s) ∧ IsIso (loc.map t) := by
  obtain ⟨i⟩ := cls_eq.1 h
  obtain ⟨Z, e, g, z, w⟩ := exists_regular (loc.map biprod.inl + i.hom ≫ loc.map biprod.inr)
  refine ⟨Z, g ≫ biprod.fst, g ≫ biprod.snd, z, ?_, ?_⟩ <;> rw [loc.map_comp, w] <;> simp [← loc.map_comp, -Functor.map_comp] <;> infer_instance

theorem cone_of_isIso {A B A' B' : Der ι 𝒜} {f : A ⟶ B} {g : A' ⟶ B'} (s : A ⟶ A') (t : B ⟶ B') [IsIso s] [IsIso t] (h : f ≫ t = s ≫ g) : cone f = cone g := by
  obtain ⟨_, _, m⟩ := (distinguished_cocone_triangle f).choose_spec
  obtain ⟨_, _, n⟩ := (distinguished_cocone_triangle g).choose_spec
  exact cls_eq.2 ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ m n (asIso s) (asIso t) h)⟩

theorem cone_map (g : P ⟶ Y) : cone (loc.map g) = cls (loc.obj (mappingCone g)) :=
  (cone_eq (DerivedCategory.mappingCone_triangle_distinguished _)).trans (cls_eq.2 ⟨DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso g res).symm⟩)

theorem exists_distinguished {S : ShortComplex (ModuleCochainComplex₂ ι 𝒜)} (h : S.ShortExact) : ∃ δ, Triangle.mk (loc.map S.f) (loc.map S.g) δ ∈ distTriang _ :=
  ⟨_, DerivedCategory.triangleOfSES_distinguished (h.map_of_exact (res.mapHomologicalComplex _))⟩

@[simps] def times (k : ι) (c : Fin 2) : 𝟭 (ModuleCochainComplex₂ ι 𝒜) ⟶ twist (Pi.single k 1) where
  app Y := ⟨fun n => (var k c).app (Y.X n), fun _ _ _ => ((var k c).naturality _).symm⟩
  naturality _ _ f := by ext1 n; exact (var k c).naturality (f.f n)

theorem times_natural (k : ι) (c : Fin 2) (g : P ⟶ Y) :
    loc.map ((times k c).app P) ≫ loc.map ((twist _).map g) = loc.map g ≫ loc.map ((times k c).app Y) := by
  rw [← loc.map_comp, ← loc.map_comp, ← NatTrans.naturality]; rfl

theorem IsReg.square (h : IsReg P) (k : ι) :
    BicartesianSq ((times k 0).app P) ((times k 1).app P) ((times k 1).app ((Cubes.twist (Pi.single k 1)).obj P)) ((times k 0).app ((Cubes.twist (Pi.single k 1)).obj P)) :=
  square_of_terms fun n => .of_isPullback_isPushout (.of_forall_isPullback_app fun a => (@h _ n k a.val _ _ rfl rfl le_rfl).toIsPullback)
    (.of_forall_isPushout_app fun a => (@h _ n k a.val _ _ rfl rfl le_rfl).toIsPushout)

theorem IsReg.cones (h : IsReg P) (k : ι) : letI Y := (Cubes.twist (Pi.single k 1)).obj P
    Slices.cone (biprod.lift (loc.map ((times k 0).app P)) (loc.map ((times k 1).app P))) = cls (loc.obj ((Cubes.twist (Pi.single k 1)).obj Y)) ∧
      Slices.cone (biprod.desc (loc.map ((times k 1).app Y)) (-loc.map ((times k 0).app Y))) = Triangles.shift (cls (loc.obj P)) := by
  obtain ⟨δ, m⟩ := exists_distinguished (shortExact_of_square (h.square k))
  have := preservesBinaryBiproducts_of_preservesBiproducts (loc (ι := ι) (𝒜 := 𝒜))
  refine ⟨(cone_of_isIso (𝟙 _) (loc.mapBiprod _ _).inv ?_).trans (cone_eq m), (cone_of_isIso (loc.mapBiprod _ _).inv (𝟙 _) ?_).trans (cone_eq (rot_of_distTriang _ m))⟩
  · exact (biprod.lift_mapBiprod ..).trans (Category.id_comp _).symm
  · rw [Category.comp_id, ← loc.map_neg]; exact (biprod.mapBiprod_inv_map_desc ..).symm

end SteinbergRankThree.Picard.Slices.Cubes
