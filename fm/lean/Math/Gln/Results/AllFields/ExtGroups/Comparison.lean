import Gln.Results.AllFields.ExtGroups.AcyclicComplexes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Abelian HomologicalComplex Function

namespace MainClauses.ArithmeticGeometry.Mixed.BoundedAcyclicComplexes

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable [HasExt.{w} C]

def Orth (X Y : C) : Prop := ∀ (m : ℕ) (x : Ext.{w} X Y m), x = 0

lemma orth_left {X : C} (h : IsZero X) (Y : C) : Orth.{w} X Y := fun m x => by
  rw [← Ext.mk₀_id_comp x, h.eq_of_src (𝟙 X) 0]
  simp

lemma orth_right (X : C) {Y : C} (h : IsZero Y) : Orth.{w} X Y := fun m x => by
  rw [← Ext.comp_mk₀_id x, h.eq_of_src (𝟙 Y) 0]
  simp

lemma conj {K L X Y X' Y' : C} (a : K ≅ X') (b : L ≅ Y') (c : X' ≅ X) (d : Y' ≅ Y) {m : ℕ} (z : Ext.{w} K L m) (t : Ext.{w} X' Y' m)
    (h : t.comp (Ext.mk₀ d.hom) (add_zero m) = (Ext.mk₀ c.hom).comp
      ((Ext.mk₀ (c.inv ≫ a.inv)).comp (z.comp (Ext.mk₀ (b.hom ≫ d.hom)) (add_zero m)) (zero_add m)) (zero_add m)) :
    (Ext.mk₀ a.hom).comp (t.comp (Ext.mk₀ b.inv) (add_zero m)) (zero_add m) = z := by
  have e : t = (t.comp (Ext.mk₀ d.hom) (add_zero m)).comp (Ext.mk₀ d.inv) (add_zero m) := by simp
  rw [e, h]
  simp

variable {S : ShortComplex C} (hS : S.ShortExact) {X : C}

include hS

lemma orth_ext_left (h₁ : Orth.{w} S.X₁ X) (h₃ : Orth.{w} S.X₃ X) : Orth.{w} S.X₂ X := fun m x => by
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hS X x (h₁ _ _)
  simp [h₃ _ y]

lemma orth_ext_right (h₁ : Orth.{w} X S.X₁) (h₃ : Orth.{w} X S.X₃) : Orth.{w} X S.X₂ := fun m x => by
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ X hS x (h₃ _ _)
  simp [h₁ _ y]

lemma bij_pre (h : Orth.{w} S.X₃ X) (m : ℕ) : Bijective ((Ext.mk₀.{w} S.f).precomp X (zero_add m)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => Ext.contravariant_sequence_exact₁ hS X x rfl (h _ _)⟩
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hS X x hx
  simp [h _ y]

lemma bij_post (h : Orth.{w} X S.X₃) (m : ℕ) : Bijective ((Ext.mk₀.{w} S.f).postcomp X (add_zero m)) := by
  refine ⟨?_, fun x => Ext.covariant_sequence_exact₂ X hS x (h _ _)⟩
  obtain _ | m := m
  · have := hS.mono_f
    exact Ext.postcomp_mk₀_injective_of_mono X S.f
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ X hS x hx rfl
  simp [h _ y]

lemma bij_δ (h : Orth.{w} X S.X₂) (m : ℕ) : Bijective ((hS.extClass : Ext.{w} _ _ 1).postcomp X (rfl : m + 1 = m + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => Ext.covariant_sequence_exact₁ X hS x (h _ _) rfl⟩
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X hS x rfl hx
  simp [h _ y]

end

variable [HasExt.{w} (CochainComplex C ℤ)]

lemma IsDisc.orth_left {k : ℤ} {K L : CochainComplex C ℤ} (h : IsDisc k K) (hL : IsZero (L.X k)) : Orth.{w} K L := fun m x => by
  have e := Ext.mapExactFunctor_comp_mk₀_natTransApp x (counit k)
  rw [Ext.id_mapExactFunctor, orth_right _ ((disc C k).map_isZero hL) m (x.mapExactFunctor (eval C (.up ℤ) k ⋙ disc C k)), Ext.zero_comp] at e
  have : IsIso ((counit k).app K) := (isDisc k _).isIso_nullHomotopic_of_isDisc h _
  have e' : inv ((counit k).app K) ≫ (counit k).app K = 𝟙 K := IsIso.inv_hom_id _
  rw [← Ext.mk₀_id_comp x, ← e', ← Ext.mk₀_comp_mk₀_assoc]
  exact (congrArg (fun y => (Ext.mk₀ _).comp y (zero_add m)) e.symm).trans (Ext.comp_zero _ _ _ _ _)

lemma IsDisc.orth_right {k : ℤ} {K L : CochainComplex C ℤ} (h : IsDisc k L) (hK : IsZero (K.X (k + 1))) : Orth.{w} K L := fun m x => by
  have e := Ext.mapExactFunctor_comp_mk₀_natTransApp x (unit k)
  rw [Ext.id_mapExactFunctor, BoundedAcyclicComplexes.orth_left ((disc C k).map_isZero hK) _ m (x.mapExactFunctor (eval C (.up ℤ) (k + 1) ⋙ disc C k)),
    Ext.comp_zero] at e
  have : IsIso ((unit k).app L) := h.isIso_nullHomotopic_of_isDisc (isDisc k _) _
  have e' : (unit k).app L ≫ inv ((unit k).app L) = 𝟙 L := IsIso.hom_inv_id _
  rw [← Ext.comp_mk₀_id x, ← e', ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg (fun y => Ext.comp y (Ext.mk₀ _) (add_zero m)) e).trans (Ext.zero_comp _ _ _ _ _)

variable {K L M : CochainComplex C ℤ} (f : K ⟶ L) [Mono f] [hf : QuasiIso f] {a : ℤ} {n : ℕ} (hL : Supp a (a + n) L)

include hL in
lemma quasiIso_pre (hM : ∀ i, i < a + n → IsZero (M.X i)) (m : ℕ) : Bijective ((Ext.mk₀.{w} f).precomp M (zero_add m)) :=
  bij_pre (cokernel_shortComplex_shortExact f) (devissage (fun Q => Orth.{w} Q M) a (a + n) (fun _ h => orth_left h _) (fun k _ _ h hd => hd.orth_left (hM k h))
    (fun _ hS => orth_ext_left hS) n a _ le_rfl rfl (hL.cokernel f) ((cokernel_shortComplex_shortExact f).acyclic_X₃ hf)) m

include hL in
lemma quasiIso_post (hM : ∀ i, a < i → IsZero (M.X i)) (m : ℕ) : Bijective ((Ext.mk₀.{w} f).postcomp M (add_zero m)) :=
  bij_post (cokernel_shortComplex_shortExact f) (devissage (fun Q => Orth.{w} M Q) a (a + n) (fun _ h => orth_right _ h) (fun k _ h _ hd => hd.orth_right (hM _ (by omega)))
    (fun _ hS => orth_ext_right hS) n a _ le_rfl rfl (hL.cokernel f) ((cokernel_shortComplex_shortExact f).acyclic_X₃ hf)) m

lemma surj_eval [HasExt.{w} C] {X Y : C} (a : K ≅ (single C _ 0).obj X) (b : L ≅ (single C _ 0).obj Y) (m : ℕ) :
    Surjective fun x : Ext.{w} K L m => (x.mapExactFunctor (eval C _ 0) : Ext.{w} _ _ m) := fun z => by
  let E := eval C (.up ℤ) 0
  let e := singleCompEvalIsoSelf C (.up ℤ) 0
  let y : Ext.{w} X Y m := (Ext.mk₀ (e.inv.app X ≫ E.map a.inv)).comp (z.comp (Ext.mk₀ (E.map b.hom ≫ e.hom.app Y)) (add_zero m)) (zero_add m)
  refine ⟨(Ext.mk₀ a.hom).comp ((y.mapExactFunctor (single C _ 0)).comp (Ext.mk₀ b.inv) (add_zero m)) (zero_add m), ?_⟩
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp y e.hom
  rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor] at h
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact conj (E.mapIso a) (E.mapIso b) (e.app X) (e.app Y) z _ h

omit [HasExt.{w} (CochainComplex C ℤ)] in
lemma res {A₀ : C} {A : CochainComplex C ℤ} (ε : A₀ ⟶ A.X 0) (h0 : ∀ i : ℤ, i < 0 → IsZero (A.X i)) [Mono ε] (h : ε ≫ A.d 0 1 = 0)
    (he : (ShortComplex.mk _ _ h).Exact) (hA : ∀ i : ℤ, 0 < i → A.ExactAt i) (g : (single C _ 0).obj A₀ ⟶ A)
    (hg : g.f 0 = (singleObjXSelf _ _ _).hom ≫ ε) : Mono g ∧ QuasiIso g := by
  have : Mono (g.f 0) := by
    rw [hg]
    infer_instance
  refine ⟨mono_of_mono_f _ fun i => ?_, ⟨fun i => ?_⟩⟩
  · by_cases hi : i = 0
    · subst hi
      infer_instance
    · exact (isZero_single_obj_X _ _ _ _ hi).mono _
  · by_cases hi : i = 0
    · subst hi
      rw [quasiIsoAt_iff' g (-1) 0 1 (by simp) (by simp),
        ShortComplex.quasiIso_iff_of_zeros _ (single_obj_d (.up ℤ) _ _ _ _) (single_obj_d (.up ℤ) _ _ _ _) ((h0 (-1) (by omega)).eq_of_src _ _)]
      have w : g.f 0 ≫ A.d 0 1 = 0 := by rw [hg, Category.assoc, h, comp_zero]
      have e : ShortComplex.mk _ _ w ≅ ShortComplex.mk _ _ h :=
        ShortComplex.isoMk (singleObjXSelf (.up ℤ) 0 A₀) (Iso.refl _) (Iso.refl _) (by simp [hg]) (by simp)
      exact ⟨ShortComplex.exact_of_iso e.symm he, this⟩
    · rw [quasiIsoAt_iff_exactAt g i (exactAt_single_obj _ _ _ _ hi)]
      rcases lt_or_gt_of_ne hi with h' | h'
      · exact ExactAt.of_isZero (h0 i h')
      · exact hA i h'

end MainClauses.ArithmeticGeometry.Mixed.BoundedAcyclicComplexes
