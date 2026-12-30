import Mathlib.CategoryTheory.Triangulated.Subcategory

namespace RamanujanBound
open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {A B C A' B' C' X Y : D} {f : A ⟶ B} {g : B ⟶ C}

def IsTri (f : A ⟶ B) (g : B ⟶ C) : Prop := ∃ h, Triangle.mk f g h ∈ distTriang D

def IsExt (A B C : D) : Prop := ∃ (f : A ⟶ B) (g : B ⟶ C), IsTri f g

def Perp (A B : D) : Prop := ∀ f : A ⟶ B, f = 0

theorem isTri_of_mem {T : Triangle D} (h : T ∈ distTriang D) : IsTri T.mor₁ T.mor₂ := ⟨T.mor₃, h⟩

theorem IsTri.cone (f : A ⟶ B) : ∃ (C : D) (g : B ⟶ C), IsTri f g := distinguished_cocone_triangle f

theorem IsTri.cocone (g : B ⟶ C) : ∃ (A : D) (f : A ⟶ B), IsTri f g := distinguished_cocone_triangle₁ g

namespace IsTri

theorem isExt (t : IsTri f g) : IsExt A B C := ⟨f, g, t⟩

@[reassoc] theorem zero (t : IsTri f g) : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ t.choose_spec

theorem lift (t : IsTri f g) (u : X ⟶ B) (h : u ≫ g = 0) : ∃ v, v ≫ f = u :=
  (Triangle.coyoneda_exact₂ _ t.choose_spec u h).imp fun _ e => e.symm

theorem desc (t : IsTri f g) (u : B ⟶ X) (h : f ≫ u = 0) : ∃ v, g ≫ v = u :=
  (Triangle.yoneda_exact₂ _ t.choose_spec u h).imp fun _ e => e.symm

theorem rot (t : IsTri f g) : ∃ h : C ⟶ A⟦(1 : ℤ)⟧, IsTri g h := ⟨_, isTri_of_mem (rot_of_distTriang _ t.choose_spec)⟩

theorem inv (t : IsTri f g) : ∃ e : C⟦(-1 : ℤ)⟧ ⟶ A, IsTri e f := ⟨_, isTri_of_mem (inv_rot_of_distTriang _ t.choose_spec)⟩

theorem of_iso (t : IsTri f g) {f' : A' ⟶ B'} {g' : B' ⟶ C'} (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (h : f ≫ b.hom = a.hom ≫ f' := by simp) (h' : g ≫ c.hom = b.hom ≫ g' := by simp) : IsTri f' g' := by
  obtain ⟨w, t⟩ := t
  exact ⟨c.inv ≫ w ≫ a.hom⟦1⟧', isomorphic_distinguished _ t _ (Triangle.isoMk (.mk f g w) (.mk _ _ _) a b c h h' (c.hom_inv_id_assoc _).symm).symm⟩

theorem iso_comp (t : IsTri f g) (a : A' ⟶ A) [IsIso a] : IsTri (a ≫ f) g := t.of_iso (asIso a).symm (.refl _) (.refl _)

theorem comp_iso (t : IsTri f g) (c : C ⟶ C') [IsIso c] : IsTri f (g ≫ c) := t.of_iso (.refl _) (.refl _) (asIso c)

theorem smul (t : IsTri f g) (u v : ℤˣ) : IsTri (u • f) (v • g) :=
  t.of_iso (u • Iso.refl _) (.refl _) (v • Iso.refl _) (by simp [smul_smul])

theorem neg_left (t : IsTri f g) : IsTri (-f) g := by simpa using t.smul (-1) 1

theorem neg_right (t : IsTri f g) : IsTri f (-g) := by simpa using t.smul 1 (-1)

theorem map (t : IsTri f g) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] : IsTri (F.map f) (F.map g) :=
  isTri_of_mem (F.map_distinguished _ t.choose_spec)

theorem shift (t : IsTri f g) (n : ℤ) : IsTri (f⟦n⟧') (g⟦n⟧') := by
  have : IsTri (n.negOnePow • f⟦n⟧') (n.negOnePow • g⟦n⟧') := isTri_of_mem (Triangle.shift_distinguished _ t.choose_spec n)
  simpa [smul_smul] using this.smul n.negOnePow n.negOnePow

theorem isIso_left (t : IsTri f g) : IsIso f ↔ IsZero C := (Triangle.isZero₃_iff_isIso₁ _ t.choose_spec).symm

theorem isIso_right (t : IsTri f g) : IsIso g ↔ IsZero A := (Triangle.isZero₁_iff_isIso₂ _ t.choose_spec).symm

theorem id_zero (A : D) (h : IsZero C) : IsTri (𝟙 A) (0 : A ⟶ C) := by
  have : IsTri (𝟙 A) (0 : A ⟶ 0) := isTri_of_mem (contractible_distinguished A)
  simpa using this.comp_iso h.isoZero.inv

theorem zero_id (h : IsZero A) (C : D) : IsTri (0 : A ⟶ C) (𝟙 C) := by
  have : IsTri (0 : 0 ⟶ C) (𝟙 C) := isTri_of_mem (contractible_distinguished₁ C)
  simpa using this.iso_comp h.isoZero.hom

theorem biprod (A C : D) : IsTri (biprod.inl : A ⟶ A ⊞ C) biprod.snd := isTri_of_mem (binaryBiproductTriangle_distinguished A C)

theorem cone_unique (t : IsTri f g) {g' : B ⟶ C'} (t' : IsTri f g') : ∃ e : C ≅ C', g ≫ e.hom = g' := by
  obtain ⟨e, -, h⟩ := exists_iso_of_arrow_iso _ _ t.choose_spec t'.choose_spec (.refl _)
  exact ⟨Triangle.π₃.mapIso e, e.hom.comm₂.trans (by rw [h]; exact Category.id_comp g')⟩

theorem cocone_unique (t : IsTri f g) {f' : A' ⟶ B} (t' : IsTri f' g) : ∃ e : A ≅ A', e.hom ≫ f' = f := by
  obtain ⟨w, t⟩ := t
  obtain ⟨w', t'⟩ := t'
  have c : g ≫ 𝟙 C = 𝟙 B ≫ g := by simp
  obtain ⟨a, h, h'⟩ := complete_distinguished_triangle_morphism₁ _ _ t t' (𝟙 B) (𝟙 C) c
  have := isIso₁_of_isIso₂₃ (Triangle.homMk (.mk f g w) (.mk f' g w') a (𝟙 B) (𝟙 C) h c h') t t' (IsIso.id B) (IsIso.id C)
  exact ⟨@asIso _ _ _ _ a this, h.symm.trans (Category.comp_id f)⟩

theorem map_cone (t : IsTri f g) {f' : A' ⟶ B'} {g' : B' ⟶ C'} (t' : IsTri f' g') (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') :
    ∃ c, g ≫ c = b ≫ g' := t.desc _ (by rw [reassoc_of% h, t'.zero, comp_zero])

theorem cancel_left (t : IsTri f g) (p : Perp X (C⟦(-1 : ℤ)⟧)) {u v : X ⟶ A} (h : u ≫ f = v ≫ f) : u = v := by
  obtain ⟨e, t⟩ := t.inv
  obtain ⟨w, hw⟩ := t.lift (u - v) (by simp [h])
  rw [← sub_eq_zero, ← hw, p w, zero_comp]

theorem cancel_right (t : IsTri f g) (p : Perp (A⟦(1 : ℤ)⟧) X) {u v : C ⟶ X} (h : g ≫ u = g ≫ v) : u = v := by
  obtain ⟨e, t⟩ := t.rot
  obtain ⟨w, hw⟩ := t.desc (u - v) (by simp [h])
  rw [← sub_eq_zero, ← hw, p w, comp_zero]

variable [IsTriangulated D] {P Q S : D}

theorem exists_octahedron {p : B ⟶ P} {q : C ⟶ Q} {s : C ⟶ S} (t : IsTri f p) (t' : IsTri g q) (t'' : IsTri (f ≫ g) s) :
    ∃ (u : P ⟶ S) (v : S ⟶ Q), IsTri u v ∧ p ≫ u = g ≫ s ∧ s ≫ v = q :=
  have H := someOctahedron rfl t.choose_spec t'.choose_spec t''.choose_spec
  ⟨H.m₁, H.m₃, ⟨_, H.mem⟩, H.comm₁, H.comm₃⟩

theorem octahedral_cocone {p : P ⟶ A} {q : Q ⟶ B} {s : S ⟶ A} (t : IsTri p f) (t' : IsTri q g) (t'' : IsTri s (f ≫ g)) :
    ∃ (u : P ⟶ S) (v : S ⟶ Q), IsTri u v ∧ u ≫ s = p ∧ v ≫ q = s ≫ f :=
  have H := someOctahedron' rfl t.choose_spec t'.choose_spec t''.choose_spec
  ⟨H.m₁, H.m₃, ⟨_, H.mem⟩, H.comm₁, by first | exact H.comm₄ | exact H.comm₄.symm⟩

end IsTri

namespace IsExt

theorem rot : IsExt A B C → IsExt B C (A⟦(1 : ℤ)⟧) := fun ⟨_, g, t⟩ => ⟨g, t.rot⟩

theorem inv : IsExt A B C → IsExt (C⟦(-1 : ℤ)⟧) A B := fun ⟨_, _, t⟩ => t.inv.choose_spec.isExt

theorem of_iso (t : IsExt A B C) (a : A ≅ A') (b : B ≅ B') (c : C ≅ C') : IsExt A' B' C' :=
  have ⟨f, g, t⟩ := t; ⟨a.inv ≫ f ≫ b.hom, b.inv ≫ g ≫ c.hom, t.of_iso a b c⟩

theorem iso₁ (t : IsExt A B C) (a : A ≅ A') : IsExt A' B C := t.of_iso a (.refl _) (.refl _)

theorem iso₂ (t : IsExt A B C) (b : B ≅ B') : IsExt A B' C := t.of_iso (.refl _) b (.refl _)

theorem iso₃ (t : IsExt A B C) (c : C ≅ C') : IsExt A B C' := t.of_iso (.refl _) (.refl _) c

theorem of_rot (t : IsExt B C (A⟦(1 : ℤ)⟧)) : IsExt A B C := t.inv.iso₁ (shiftShiftNeg A (1 : ℤ))

theorem of_inv (t : IsExt (C⟦(-1 : ℤ)⟧) A B) : IsExt A B C := t.rot.iso₃ (shiftNegShift C (1 : ℤ))

theorem map (t : IsExt A B C) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] : IsExt (F.obj A) (F.obj B) (F.obj C) :=
  have ⟨_, _, t⟩ := t; (t.map F).isExt

theorem shift (t : IsExt A B C) (n : ℤ) : IsExt (A⟦n⟧) (B⟦n⟧) (C⟦n⟧) := have ⟨_, _, t⟩ := t; (t.shift n).isExt

theorem id_zero (A : D) (h : IsZero C) : IsExt A A C := (IsTri.id_zero A h).isExt

theorem zero_id (h : IsZero A) (C : D) : IsExt A C C := (IsTri.zero_id h C).isExt

theorem biprod (A C : D) : IsExt A (A ⊞ C) C := (IsTri.biprod A C).isExt

theorem perp_left (t : IsExt A B C) (h : Perp A X) (h' : Perp C X) : Perp B X := fun u => by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨v, rfl⟩ := t.desc u (h _)
  rw [h' v, comp_zero]

theorem perp_right (t : IsExt A B C) (h : Perp X A) (h' : Perp X C) : Perp X B := fun u => by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨v, rfl⟩ := t.lift u (h' _)
  rw [h v, zero_comp]

theorem isZero (t : IsExt A B C) (h : IsZero A) (h' : IsZero C) : IsZero B :=
  (IsZero.iff_id_eq_zero _).2 (t.perp_left (fun _ => h.eq_of_src ..) (fun _ => h'.eq_of_src ..) _)

variable [IsTriangulated D]

theorem assoc (t : IsExt A X B) (t' : IsExt X Y C) : ∃ W, IsExt A Y W ∧ IsExt B W C := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨g, _, t'⟩ := t'
  obtain ⟨W, s, h⟩ := IsTri.cone (f ≫ g)
  obtain ⟨_, _, k, -⟩ := t.exists_octahedron t' h
  exact ⟨W, h.isExt, k.isExt⟩

theorem assoc' (t : IsExt A Y X) (t' : IsExt B X C) : ∃ W, IsExt A W B ∧ IsExt W Y C := by
  obtain ⟨_, f, t⟩ := t
  obtain ⟨_, g, t'⟩ := t'
  obtain ⟨W, s, h⟩ := IsTri.cocone (f ≫ g)
  obtain ⟨_, _, k, -⟩ := t.octahedral_cocone t' h
  exact ⟨W, k.isExt, h.isExt⟩

end IsExt

namespace Perp

theorem of_iso (h : Perp A B) (a : A ≅ A') (b : B ≅ B') : Perp A' B' := fun f => by
  rw [← cancel_epi a.hom, ← cancel_mono b.inv, h (_ ≫ _)]; simp

theorem isZero (h : Perp A A) : IsZero A := (IsZero.iff_id_eq_zero _).2 (h _)

theorem zero_left (h : IsZero A) : Perp A B := fun _ => h.eq_of_src ..

theorem zero_right (h : IsZero B) : Perp A B := fun _ => h.eq_of_tgt ..

theorem retract_left (h : Perp A B) (r : Retract A' A) : Perp A' B := fun f => by rw [← r.retract_assoc f, h (r.r ≫ f), comp_zero]

theorem retract_right (h : Perp A B) (r : Retract B' B) : Perp A B' := fun f => by simpa using h (f ≫ r.i) =≫ r.r

theorem iff_subsingleton : Perp A B ↔ Subsingleton (A ⟶ B) := (subsingleton_iff_forall_eq 0).symm

theorem adj_iff {F : D ⥤ D'} {G : D' ⥤ D} (a : F ⊣ G) {B : D'} : Perp (F.obj A) B ↔ Perp A (G.obj B) := by
  simp only [iff_subsingleton, (a.homEquiv A B).subsingleton_congr]

theorem map_iff (F : D ⥤ D') [F.Full] [F.Faithful] : Perp (F.obj A) (F.obj B) ↔ Perp A B := by
  simp only [iff_subsingleton]; exact (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm.subsingleton_congr

theorem shift_iff (n : ℤ) : Perp (A⟦n⟧) B ↔ Perp A (B⟦-n⟧) := adj_iff (shiftEquiv D n).toAdjunction

end Perp
end RamanujanBound
