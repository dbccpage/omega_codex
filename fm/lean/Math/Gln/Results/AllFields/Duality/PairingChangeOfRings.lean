import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Pair

section

variable {C C' : Type 1} [Category.{1} C] [Category.{1} C'] [Abelian C] [Abelian C']

def IsQuo (a : ℕ) {O A : C} (u : O ⟶ A) : Prop := ∃ (g : O ⟶ O) (w : g ≫ u = 0), g = a • 𝟙 O ∧ (ShortComplex.mk g u w).ShortExact

theorem IsQuo.map {D : Type 1} [Category.{0} D] [Abelian D] (F : D ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {a : ℕ} {O A : D}
    {u : O ⟶ A} {w} (h : (ShortComplex.mk (a • 𝟙 O) u w).ShortExact) : IsQuo a (F.map u) :=
  ⟨F.map (a • 𝟙 O), _, by rw [F.map_nsmul, F.map_id], h.map_of_exact F⟩

theorem IsQuo.kill {a : ℕ} {O A : C} {u : O ⟶ A} (h : IsQuo a u) : a • 𝟙 A = 0 := by
  obtain ⟨g, w, rfl, h⟩ := h
  have : Epi u := h.epi_g
  rw [← cancel_epi u, Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← w, Preadditive.nsmul_comp, Category.id_comp]

variable [HasExt.{0} C] [HasExt.{0} C']

theorem vanish {a : ℕ} {O J : C} [Mono (a • 𝟙 O)] [Injective J] [Epi (a • 𝟙 J)] (i : ℕ) : Subsingleton (Ext.{0} O (kernel (a • 𝟙 J)) (i + 1)) := by
  have hS : (ShortComplex.mk _ _ (kernel.condition (a • 𝟙 J))).ShortExact := { exact := ShortComplex.exact_kernel _ }
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ O hS x (Ext.eq_zero_of_injective _) rfl
  obtain _ | i := i
  · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨h, rfl⟩ := Injective.factors (J := J) g (a • 𝟙 O)
    have e : (a • 𝟙 O) ≫ h = h ≫ (a • 𝟙 J) := by rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
    rw [e, ← Ext.mk₀_comp_mk₀_assoc]
    exact (congrArg (fun z => (Ext.mk₀ h).comp z (zero_add 1)) hS.comp_extClass).trans (Ext.comp_zero ..)
  · rw [Ext.eq_zero_of_injective (I := J) y]
    exact Ext.zero_comp ..

theorem abs_bij [EnoughInjectives C] (ρ : C' ⥤ C) [ρ.Additive] [PreservesFiniteLimits ρ] [PreservesFiniteColimits ρ] [ρ.Full] [ρ.Faithful] {a : ℕ}
    (kill : ∀ F, a • 𝟙 (ρ.obj F) = 0) (ess : ∀ T : C, a • 𝟙 T = 0 → ∃ F, Nonempty (ρ.obj F ≅ T)) (div : ∀ J : C, Injective J → Epi (a • 𝟙 J))
    {O A : C} {u : O ⟶ A} (hu : IsQuo a u) {A₀ : C'} (α : ρ.obj A₀ ≅ A) (F : C') (i : ℕ) :
    Bijective fun x : Ext.{0} A₀ F i => (Ext.mk₀ (u ≫ α.inv)).comp (x.mapExactFunctor ρ : Ext.{0} _ _ i) (zero_add i) := by
  obtain ⟨_, w, rfl, hu⟩ := hu
  have : Epi u := hu.epi_g
  have : Mono (a • 𝟙 O) := hu.mono_f
  have out {F : C'} {T : C} (g : ρ.obj F ⟶ T) : g ≫ (a • 𝟙 T) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp g, ← Preadditive.nsmul_comp, kill, zero_comp]
  refine bijective_ext_mapExactFunctor ρ _ (fun F => ⟨fun g g' h => ρ.map_injective ((cancel_epi _).1 h), fun g => ?_⟩) (fun F => ?_) F i
  · have hg : (a • 𝟙 O) ≫ g = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id g, ← Preadditive.comp_nsmul, kill, comp_zero]
    refine ⟨ρ.preimage (α.hom ≫ hu.exact.desc g hg), ?_⟩
    simp only [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_assoc]
    exact hu.exact.g_desc g hg
  · let J := Injective.under (ρ.obj F)
    have := div J inferInstance
    obtain ⟨G, ⟨e⟩⟩ := ess (kernel (a • 𝟙 J)) (by
      rw [← cancel_mono (kernel.ι (a • 𝟙 J)), zero_comp, ← kernel.condition (a • 𝟙 J), Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, Category.comp_id])
    have lift {H : C'} (g : ρ.obj H ⟶ J) : ∃ f : H ⟶ G, ρ.map f ≫ e.hom ≫ kernel.ι _ = g :=
      ⟨ρ.preimage (kernel.lift _ g (out g) ≫ e.inv), by simp⟩
    have : Injective G := ⟨fun g f _ => by
      obtain ⟨h, hh⟩ := Injective.factors (ρ.map g ≫ e.hom ≫ kernel.ι _) (ρ.map f)
      obtain ⟨h, rfl⟩ := lift h
      exact ⟨h, ρ.map_injective (by rw [← cancel_mono (e.hom ≫ kernel.ι _), ← hh, ρ.map_comp, Category.assoc])⟩⟩
    obtain ⟨f, hf⟩ := lift (Injective.ι _)
    have : Mono (ρ.map f) := mono_of_mono_fac hf
    exact ⟨G, f, ρ.mono_of_mono_map this, fun i => Ext.subsingleton_of_injective _ _ i, fun i => subsingleton_ext_of_iso₂ e _ (vanish i)⟩

end

section

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {a : ℕ} (X : Scheme.{0})

theorem full (hσ : Surjective σ) : (restrictScalarsSheaf σ X).Full :=
  have : (ModuleCat.restrictScalars.{0} σ).Full := ⟨fun {M N} f => ⟨ModuleCat.ofHom
    { toFun := fun x => f.hom x
      map_add' := fun x y => f.hom.map_add x y
      map_smul' := fun r x => by
        obtain ⟨r, rfl⟩ := hσ r
        exact f.hom.map_smul r x }, rfl⟩⟩
  inferInstanceAs (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} σ)).Full

theorem faithful : (restrictScalarsSheaf σ X).Faithful := inferInstanceAs (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} σ)).Faithful

theorem counit_iso (hσ : Surjective σ) (M : ModuleCat.{0} Λ) (h : ∀ r, σ r = 0 → ∀ x : M, r • x = 0) :
    IsIso ((ModuleCat.restrictCoextendScalarsAdj σ).counit.app M) := by
  have wd {r r'} (e : σ r = σ r') (x : M) : r • x = r' • x := by
    rw [← sub_eq_zero, ← sub_smul]
    exact h _ (by rw [map_sub, e, sub_self]) x
  have s := surjInv_eq hσ
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun φ ψ e => ModuleCat.CoextendScalars.ext (LinearMap.ext fun r => ?_), fun m => ⟨
    (ModuleCat.CoextendScalars.equiv σ M).symm
      { toFun := fun r : Λ' => surjInv hσ r • m
        map_add' := fun r r' : Λ' => (wd (by rw [map_add, s, s]; exact s _) m).trans (add_smul _ _ m)
        map_smul' := fun c (r : Λ') => (wd (by rw [map_mul, s]; exact s _) m).trans (mul_smul c _ m) },
    (wd (by rw [s, map_one]) m).trans (one_smul Λ m)⟩⟩
  obtain ⟨r, rfl⟩ := hσ r
  have k (χ : (ModuleCat.restrictScalars σ).obj (.of _ Λ') →ₗ[Λ] M) : χ (σ r) = r • χ (1 : Λ') :=
    (congrArg χ (mul_one (σ r)).symm).trans (χ.map_smul r (1 : Λ'))
  exact (k _).trans ((congrArg (r • ·) e).trans (k _).symm)

theorem ess (hσ : Surjective σ) (hk : ∀ r, σ r = 0 → (a : Λ) ∣ r) (T : Sh Λ X) (h : a • 𝟙 T = 0) : ∃ F, Nonempty ((restrictScalarsSheaf σ X).obj F ≅ T) := by
  have (V : X.Etaleᵒᵖ) : IsIso (((sheafToPresheaf _ _).map ((restrictCoextendAdj σ X).counit.app T)).app V) := counit_iso hσ (T.obj.obj V) fun r hr x => by
    obtain ⟨c, rfl⟩ := hk r hr
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
    have e := congrArg (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj V).map h
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at e
    exact ConcreteCategory.congr_hom e (c • x)
  have := NatIso.isIso_of_isIso_app ((sheafToPresheaf _ _).map ((restrictCoextendAdj σ X).counit.app T))
  have := isIso_of_reflects_iso ((restrictCoextendAdj σ X).counit.app T) (sheafToPresheaf _ _)
  exact ⟨_, ⟨asIso ((restrictCoextendAdj σ X).counit.app T)⟩⟩

theorem mono_nsmul [IsDomain Λ] (ha : (a : Λ) ≠ 0) : Mono (a • 𝟙 (ModuleCat.of Λ Λ)) :=
  (ModuleCat.mono_iff_injective _).2 fun x y (e : a • x = a • y) => mul_left_cancel₀ ha (by rwa [nsmul_eq_mul, nsmul_eq_mul] at e)

theorem div [IsDomain Λ] (ha : (a : Λ) ≠ 0) (J : Sh Λ X) (_ : Injective J) : Epi (a • 𝟙 J) := by
  obtain ⟨N, f, _⟩ := exists_mono_to_prod_of_jointly_faithful (stalkSkyscraperAdj Λ X) etaleModuleSheaf_hom_ext_stalkAt J
  obtain ⟨I, _, ι, _⟩ := (EnoughInjectives.presentation N).some
  have := mono_nsmul ha
  have : Epi (a • 𝟙 I) := (ModuleCat.epi_iff_surjective _).2 fun x => by
    obtain ⟨h, e⟩ := Injective.factors (J := I) (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ I x) : _ ⟶ I) (a • 𝟙 (ModuleCat.of Λ Λ))
    exact ⟨h.hom 1, (map_nsmul h.hom a 1).symm.trans ((ConcreteCategory.congr_hom e (1 : Λ)).trans (one_smul Λ x))⟩
  have (s : X) : (skyscraperAt Λ X s).IsRightAdjoint := (stalkSkyscraperAdj Λ X s).isRightAdjoint
  have (s : X) : (skyscraperAt Λ X s).Additive := Functor.additive_of_preserves_binary_products _
  have e : (Limits.Pi.map fun s => (skyscraperAt Λ X s).map (a • 𝟙 I)) = a • 𝟙 _ := Limits.Pi.hom_ext _ _ fun s => by
    rw [Limits.Pi.map_π, Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  have (V : X.Etaleᵒᵖ) : Epi (((sheafToPresheaf _ _).map (Limits.Pi.map fun s => (skyscraperAt Λ X s).map (a • 𝟙 I))).app V) := app_epi (a • 𝟙 I) V
  have := (sheafToPresheaf _ _).epi_of_epi_map (NatTrans.epi_of_epi_app ((sheafToPresheaf _ _).map (Limits.Pi.map fun s => (skyscraperAt Λ X s).map (a • 𝟙 I))))
  rw [e] at this
  have (s : X) : Mono ((skyscraperAt Λ X s).map ι) := inferInstance
  have : Mono (Limits.Pi.map fun s => (skyscraperAt Λ X s).map ι) := Limits.Pi.map_mono _
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 J) (f ≫ Limits.Pi.map fun s => (skyscraperAt Λ X s).map ι)
  have : Epi r := epi_of_epi_fac hr
  refine epi_of_epi_fac (f := r) (h := (a • 𝟙 _) ≫ r) ?_
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end

end MainClauses.ArithmeticGeometry.Mixed.Pair
