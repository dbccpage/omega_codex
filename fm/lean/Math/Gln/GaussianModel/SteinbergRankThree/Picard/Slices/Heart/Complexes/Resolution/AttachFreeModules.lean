import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Resolution.FreeModules

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits CochainComplex Pretriangulated ZeroObject

variable {ι 𝒜 : Type} [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {P Y : ModuleCochainComplex₂ ι 𝒜} {W : ι → ℕ} {M N K : Deg ι ⥤ 𝒜}

theorem Reg.of_sum (hM : Reg W M) (hN : Reg W N) (p : K ⟶ M) (i : M ⟶ K) (q : K ⟶ N) (j : N ⟶ K) (t : p ≫ i + q ≫ j = 𝟙 K) : Reg W K := by
  intro k a b c e f l
  replace t (a) : p.app a ≫ i.app a + q.app a ≫ j.app a = 𝟙 _ := congr(NatTrans.app $t a)
  have m := hM e f l
  have n := hN e f l
  have w : K.map (Deg.x e 0) ≫ K.map (Deg.x f 1) = K.map (Deg.x e 1) ≫ K.map (Deg.x f 0) := by
    simp only [← K.map_comp]; exact K.congr_map (Deg.hom_ext (add_comm ..))
  refine .of_isPullback_isPushout (.mk' w (fun T u v x y => ?_) fun T u v x => ?_) (.mk' w (fun T u v x y => ?_) fun T u v x => ?_)
  · have h {M} (m : Reg W M) (p : K ⟶ M) : u ≫ p.app _ = v ≫ p.app _ := by
      apply (m e f l).toIsPullback.hom_ext <;> simp only [Category.assoc, ← p.naturality, reassoc_of% x, reassoc_of% y]
    rw [← Category.comp_id u, ← Category.comp_id v, ← t]
    simp only [Preadditive.comp_add, reassoc_of% h hM p, reassoc_of% h hN q]
  · have h {M} (p : K ⟶ M) : (u ≫ p.app _) ≫ M.map (Deg.x f 1) = (v ≫ p.app _) ≫ M.map (Deg.x f 0) := by
      simp only [Category.assoc, ← p.naturality, reassoc_of% x]
    refine ⟨m.toIsPullback.lift _ _ (h p) ≫ i.app _ + n.toIsPullback.lift _ _ (h q) ≫ j.app _, ?_, ?_⟩ <;>
      simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.naturality, IsPullback.lift_fst_assoc, IsPullback.lift_snd_assoc,
        ← Preadditive.comp_add, t, Category.comp_id]
  · have h {M} (m : Reg W M) (i : M ⟶ K) : i.app _ ≫ u = i.app _ ≫ v := by apply (m e f l).toIsPushout.hom_ext <;> simp [x, y]
    rw [← Category.id_comp u, ← Category.id_comp v, ← t]
    simp [h hM, h hN]
  · have h {M} (i : M ⟶ K) : M.map (Deg.x e 0) ≫ i.app _ ≫ u = M.map (Deg.x e 1) ≫ i.app _ ≫ v := by simp [x]
    refine ⟨p.app _ ≫ m.toIsPushout.desc _ _ (h i) + q.app _ ≫ n.toIsPushout.desc _ _ (h j), ?_, ?_⟩
    exacts [by simpa using t _ =≫ u, by simpa using t _ =≫ v]

theorem reg_of_isZero (h : IsZero M) : Reg W M := fun _ _ _ _ _ _ _ =>
  bicartesian_of_mono (.mk' ((h.obj _).eq_of_src ..) (fun _ _ _ _ _ => (h.obj _).eq_of_src ..)
    fun _ _ _ _ => ⟨0, (h.obj _).eq_of_src .., (h.obj _).eq_of_src ..⟩) ((h.obj _).mono _)

theorem reg_mappingCone (g : P ⟶ Y) (h : ∀ n, Reg W (P.X n)) (k : ∀ n, Reg W (Y.X n)) (n) : Reg W ((mappingCone g).X n) :=
  (h (n + 1)).of_sum (k n) _ _ _ _ (mappingCone.id_X g n (n + 1) rfl)

variable (ι 𝒜) in
abbrev ModuleHomotopyCategory := HomotopyCategory (Deg ι ⥤ 𝒜) (.up ℤ)

abbrev hot : ModuleCochainComplex₂ ι 𝒜 ⥤ ModuleHomotopyCategory ι 𝒜 := HomotopyCategory.quotient _ _

def RegType (X : ModuleHomotopyCategory ι 𝒜) : Prop := ∃ P : ModuleCochainComplex₂ ι 𝒜, (∀ W n, Reg W (P.X n)) ∧ Nonempty (hot.obj P ≅ X)

theorem RegType.shift {X : ModuleHomotopyCategory ι 𝒜} (m : ℤ) : RegType X → RegType (X⟦m⟧) :=
  fun ⟨P, h, ⟨e⟩⟩ => ⟨P⟦m⟧, fun W n => h W (n + m), ⟨(hot.commShiftIso m).app P ≪≫ (CategoryTheory.shiftFunctor _ m).mapIso e⟩⟩

theorem RegType.cone {t : Triangle (ModuleHomotopyCategory ι 𝒜)} (m : t ∈ distTriang _) : RegType t.obj₁ → RegType t.obj₂ → RegType t.obj₃ := by
  rintro ⟨P, h, ⟨e⟩⟩ ⟨Y, k, ⟨f⟩⟩
  obtain ⟨g, p⟩ := hot.map_surjective ((e.hom ≫ t.mor₁) ≫ f.inv)
  exact ⟨mappingCone g, fun W => reg_mappingCone g (h W) (k W),
    ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished g) m e f (f.eq_comp_inv.1 p))⟩⟩

attribute [local instance] HasDerivedCategory.standard

abbrev level (a : ι → ℕ) : ModuleHomotopyCategory ι 𝒜 ⥤ DerivedCategory 𝒜 := ((evaluation (Deg ι) 𝒜).obj ⟨a⟩).mapHomotopyCategory _ ⋙ DerivedCategory.Qh

theorem isIso_level (a) (g : P ⟶ Y) : IsIso ((level a).map (hot.map g)) ↔ QuasiIso ((piece a).map g) :=
  (DerivedCategory.isIso_Qh_map_iff _).trans (HomotopyCategory.quotient_map_mem_quasiIso_iff ((piece a).map g))

theorem isZero_level (a) : IsZero ((level a).obj (hot.obj P)) ↔ ((piece a).obj P).Acyclic := by
  simpa only [Functor.map_zero, isIsoZero_iff_source_target_isZero, and_self, quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
    HomologicalComplex.homologyMap_zero, HomologicalComplex.acyclic_iff, HomologicalComplex.exactAt_iff_isZero_homology] using isIso_level a (0 : P ⟶ P)

variable [Finite ι]

theorem exists_free (Q : ModuleHomotopyCategory ι 𝒜) {c : ι → ℕ} (l : c ≤ 1) :
    ∃ (F : ModuleHomotopyCategory ι 𝒜) (g : F ⟶ Q), RegType F ∧ IsIso ((level c).map g) ∧ ∀ a, ¬c ≤ a → IsZero ((level a).obj F) := by
  obtain ⟨Q, rfl⟩ := HomotopyCategory.quotient_obj_surjective Q
  let g : _ ⟶ Q := (NatTrans.mapHomologicalComplex (freeMap ⟨c⟩) _).app Q
  have (n : ℤ) : IsIso (((piece c).map g).f n) := isIso_freeMap ⟨c⟩ (Q.X n)
  have := HomologicalComplex.Hom.isIso_of_components ((piece c).map g)
  exact ⟨_, hot.map g, ⟨_, fun W n => reg_free l W ((Q.X n).obj ⟨c⟩), ⟨.refl _⟩⟩, (isIso_level c g).2 inferInstance,
    fun a h => (isZero_level a).2 fun n => ShortComplex.exact_of_isZero_X₂ _ (isZero_free (c := ⟨c⟩) (a := ⟨a⟩) h ((Q.X n).obj ⟨c⟩))⟩

theorem exists_regType (Y : ModuleHomotopyCategory ι 𝒜) (U : Finset (ι → ℕ)) (l : ∀ c ∈ U, c ≤ 1) :
    ∃ (X : ModuleHomotopyCategory ι 𝒜) (f : X ⟶ Y), RegType X ∧ (∀ c ∈ U, IsIso ((level c).map f)) ∧ ∀ a, (∀ c ∈ U, ¬c ≤ a) → IsZero ((level a).obj X) := by
  classical
  induction U using Finset.eraseInduction with | H U ih
  obtain rfl | n := U.eq_empty_or_nonempty
  · exact ⟨hot.obj 0, 0, ⟨0, fun W n => reg_of_isZero ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)), ⟨.refl _⟩⟩, by simp,
      fun a _ => (hot ⋙ level a).map_isZero (isZero_zero _)⟩
  obtain ⟨c, m⟩ := U.exists_maximal n
  obtain ⟨X, f, r, iso, null⟩ := ih c m.1 fun d h => l d (Finset.mem_of_mem_erase h)
  obtain ⟨Q, p, δ, T⟩ := distinguished_cocone_triangle f
  obtain ⟨F, g, s, i, z⟩ := exists_free Q (l c m.1)
  obtain ⟨Z, u, v, S⟩ := distinguished_cocone_triangle₂ (g ≫ δ)
  have e : (g ≫ δ) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = g ≫ δ := by simp
  obtain ⟨h, x, y⟩ := complete_distinguished_triangle_morphism₂ _ _ S T (𝟙 X) g e
  refine ⟨Z, h, .cone (inv_rot_of_distTriang _ S) (s.shift _) r, fun d k => ?_, fun a k =>
    Triangle.isZero₂_of_isZero₁₃ _ ((level a).map_distinguished _ S) (null a fun d h => k d (Finset.mem_of_mem_erase h)) (z a (k c m.1))⟩
  refine isIso₂_of_isIso₁₃ ((level d).mapTriangle.map (Triangle.homMk (.mk u v (g ≫ δ)) (.mk f p δ) (𝟙 X) h g x y e)) ((level d).map_distinguished _ S)
    ((level d).map_distinguished _ T) (inferInstanceAs (IsIso ((level d).map (𝟙 X)))) ?_
  obtain rfl | n := eq_or_ne d c
  · exact i
  exact (z d fun h => n (m.eq_of_ge k h)).isIso (Triangle.isZero₃_of_isIso₁ _ ((level d).map_distinguished _ T) (iso d (Finset.mem_erase.2 ⟨n, k⟩))) _

theorem finite_cube : {a : ι → ℕ | a ≤ 1}.Finite := have := Fintype.ofFinite ι; Set.finite_Iic _

theorem resolve_corners (Y : ModuleCochainComplex₂ ι 𝒜) (U : Set (ι → ℕ)) (l : ∀ c ∈ U, c ≤ 1) : ∃ (P : ModuleCochainComplex₂ ι 𝒜) (g : P ⟶ Y), (∀ W n, Reg W (P.X n)) ∧
    (∀ c ∈ U, QuasiIso ((piece c).map g)) ∧ ∀ a, (∀ c ∈ U, ¬c ≤ a) → ((piece a).obj P).Acyclic := by
  lift U to Finset (ι → ℕ) using finite_cube.subset l
  obtain ⟨X, f, ⟨P, r, ⟨e⟩⟩, i, z⟩ := exists_regType (hot.obj Y) U l
  obtain ⟨g, p⟩ := hot.map_surjective (e.hom ≫ f)
  refine ⟨P, g, r, fun c m => ?_, fun a h => (isZero_level a).1 ((z a h).of_iso ((level a).mapIso e))⟩
  have := i c m
  rw [← isIso_level, p, Functor.map_comp]
  infer_instance

end SteinbergRankThree.Picard.Slices.Cubes
