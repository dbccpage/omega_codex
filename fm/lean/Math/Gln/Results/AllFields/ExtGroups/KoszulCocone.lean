import Gln.Results.AllFields.WeightFiltration.Defs

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits

namespace MainClauses.ArithmeticGeometry.Mixed.Koszul

variable {C D : Type 1} [Category.{1} C] [Abelian C] [Category.{1} D] [Abelian D]

theorem map_res (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A₀ : C} {A : CochainComplex C ℤ} {ε : A₀ ⟶ A.X 0} {N : ℕ}
    (h : IsResolution ε N) : IsResolution (A := (F.mapHomologicalComplex _).obj A) (F.map ε) N := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨fun i hi => F.map_isZero (h1 i hi), inferInstanceAs (Mono (F.map ε)), ⟨((ShortComplex.mk _ _ h3).map F).zero, h4.map F⟩, fun i hi => ?_⟩
  exact ShortComplex.Exact.map (h5 i hi) F

theorem exactAt_iff (K : CochainComplex C ℤ) (i j k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
    K.ExactAt j ↔ ∀ ⦃T : C⦄ (x : T ⟶ K.X j), x ≫ K.d j k = 0 → ∃ (T' : C) (π : T' ⟶ T) (_ : Epi π) (y : T' ⟶ K.X i), π ≫ x = y ≫ K.d i j := by
  rw [K.exactAt_iff' i j k (by simp; omega) (by simp; omega), ShortComplex.exact_iff_exact_up_to_refinements]
  rfl

variable {A B : CochainComplex C ℤ} (φ : A ⟶ B)

def g (i j : ℤ) : A.X i ⟶ B.X j := if h : i = j then φ.f i ≫ (B.XIsoOfEq h).hom else 0

theorem g_self (i : ℤ) : g φ i i = φ.f i := by simp [g]

theorem g_d (i j k k' : ℤ) (h : i = j) (h' : k' = k) : g φ i j ≫ B.d j k = A.d i k' ≫ g φ k' k := by
  subst h h'
  simp [g_self]

def cd (i j : ℤ) : A.X i ⊞ B.X (i - 1) ⟶ A.X j ⊞ B.X (j - 1) :=
  biprod.lift (biprod.fst ≫ A.d i j) (biprod.fst ≫ g φ i (j - 1) - biprod.snd ≫ B.d (i - 1) (j - 1))

theorem biprod_lift_comp_coconeDifferential {T : C} (i j : ℤ) (a : T ⟶ A.X i) (b : T ⟶ B.X (i - 1)) :
    biprod.lift a b ≫ cd φ i j = biprod.lift (a ≫ A.d i j) (a ≫ g φ i (j - 1) - b ≫ B.d (i - 1) (j - 1)) := by
  ext <;> simp [cd]

def cocone : CochainComplex C ℤ where
  X i := A.X i ⊞ B.X (i - 1)
  d := cd φ
  shape i j h := by
    have h' : ¬ i + 1 = j := h
    have h1 : B.d (i - 1) (j - 1) = 0 := B.shape _ _ (by show ¬ _ + 1 = _; omega)
    have h2 : g φ i (j - 1) = 0 := dite_eq_right (by omega)
    apply biprod.hom_ext <;> simp [cd, A.shape i j h, h1, h2]
  d_comp_d' i j k h h' := by
    have h1 : i + 1 = j := h
    have h2 : j + 1 = k := h'
    have := g_d φ i (j - 1) (k - 1) j (by omega) (by omega)
    rw [cd, biprod_lift_comp_coconeDifferential]
    apply biprod.hom_ext <;> simp [this]

theorem lift_zero {T X Y : C} {a : T ⟶ X} {b : T ⟶ Y} (h : biprod.lift a b = 0) : a = 0 ∧ b = 0 :=
  ⟨by simpa using h =≫ biprod.fst, by simpa using h =≫ biprod.snd⟩

theorem exists_lift {T X Y : C} (x : T ⟶ X ⊞ Y) : ∃ a b, x = biprod.lift a b :=
  ⟨x ≫ biprod.fst, x ≫ biprod.snd, by ext <;> simp⟩

theorem cocone_res {S : ShortComplex C} (hS : S.ShortExact) {ε : S.X₂ ⟶ A.X 0} {η : S.X₃ ⟶ B.X 0} {N : ℕ} (hA : IsResolution ε N) (hB : IsResolution η N)
    (w : ε ≫ φ.f 0 = S.g ≫ η) : IsResolution (A := cocone φ) (biprod.lift (S.f ≫ ε) 0) (N + 1) := by
  obtain ⟨a1, a2, ⟨a3, a4⟩, a5⟩ := hA
  obtain ⟨b1, b2, ⟨b3, b4⟩, b5⟩ := hB
  have := hS.mono_f
  have := hS.epi_g
  have g0 : g φ 0 (1 - 1) = φ.f 0 := g_self φ 0
  refine ⟨fun i hi => ?_, ?_, ⟨?_, ?_⟩, fun i hi => ?_⟩
  · exact (biprod_isZero_iff _ _).2 ⟨a1 i (by omega), b1 _ (by omega)⟩
  · exact mono_of_mono_fac (biprod.lift_fst (S.f ≫ ε) (0 : _ ⟶ B.X (0 - 1)))
  · refine (biprod_lift_comp_coconeDifferential φ 0 1 _ _).trans ?_
    have : (S.f ≫ ε) ≫ g φ 0 (1 - 1) = 0 := by
      rw [g0]
      show (S.f ≫ ε) ≫ φ.f 0 = 0
      rw [Category.assoc, w, S.zero_assoc, zero_comp]
    rw [this, Category.assoc, a3]
    show _ = (0 : S.X₁ ⟶ A.X 1 ⊞ B.X (1 - 1))
    apply biprod.hom_ext <;> simp
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    obtain ⟨a, b, rfl⟩ := exists_lift (X := A.X 0) (Y := B.X (0 - 1)) x
    obtain ⟨h1, h2⟩ := lift_zero ((biprod_lift_comp_coconeDifferential φ 0 1 a b).symm.trans hx)
    obtain rfl : b = 0 := (b1 _ (by omega)).eq_of_tgt _ _
    rw [zero_comp, sub_zero, g0] at h2
    replace h2 : a ≫ φ.f 0 = 0 := h2
    obtain ⟨T₁, π₁, _, a₀, e₁⟩ := a4.exact_up_to_refinements a h1
    replace e₁ : π₁ ≫ a = a₀ ≫ ε := e₁
    obtain ⟨T₂, π₂, _, s, e₂⟩ := hS.exact.exact_up_to_refinements a₀ (by
      rw [← cancel_mono η, Category.assoc, ← w, ← Category.assoc, ← e₁, Category.assoc, h2, comp_zero, zero_comp])
    refine ⟨T₂, π₂ ≫ π₁, inferInstance, s, ?_⟩
    show (π₂ ≫ π₁) ≫ biprod.lift a 0 = s ≫ biprod.lift (S.f ≫ ε) 0
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst]
      rw [e₁, ← Category.assoc, e₂, Category.assoc]
    · simp
  · rw [exactAt_iff _ (i - 1) i (i + 1) (by omega) rfl]
    intro T x hx
    obtain ⟨a, b, rfl⟩ := exists_lift (X := A.X i) (Y := B.X (i - 1)) x
    obtain ⟨h1, h2⟩ := lift_zero ((biprod_lift_comp_coconeDifferential φ i (i + 1) a b).symm.trans hx)
    obtain ⟨T₁, π₁, _, a', e₁⟩ := (exactAt_iff A (i - 1) i (i + 1) (by omega) rfl).1 (a5 i hi) a h1
    have h3 : (a' ≫ g φ (i - 1) (i - 1) - π₁ ≫ b) ≫ B.d (i - 1) (i + 1 - 1) = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, g_d φ (i - 1) (i - 1) (i + 1 - 1) i rfl (by omega), ← Category.assoc, ← e₁, Category.assoc, Category.assoc,
        ← Preadditive.comp_sub, h2, comp_zero]
    by_cases h : i = 1
    · subst h
      obtain ⟨T₂, π₂, _, b₀, e₂⟩ := b4.exact_up_to_refinements _ h3
      obtain ⟨T₃, π₃, _, a₀, e₃⟩ := surjective_up_to_refinements_of_epi S.g b₀
      obtain ⟨ε', hε, hw⟩ : ∃ ε' : T₃ ⟶ A.X (1 - 1), ε' ≫ A.d (1 - 1) 1 = 0 ∧
          ε' ≫ g φ (1 - 1) (1 - 1) = π₃ ≫ π₂ ≫ (a' ≫ g φ (1 - 1) (1 - 1) - π₁ ≫ b) := by
        refine ⟨a₀ ≫ ε, ?_, Eq.trans ?_ (π₃ ≫= e₂.symm)⟩
        · show (a₀ ≫ ε) ≫ A.d 0 1 = 0
          rw [Category.assoc, a3, comp_zero]
        · rw [g_self]
          show (a₀ ≫ ε) ≫ φ.f 0 = π₃ ≫ b₀ ≫ η
          rw [Category.assoc, w, ← Category.assoc, ← e₃, Category.assoc]
      refine ⟨T₃, π₃ ≫ π₂ ≫ π₁, inferInstance, biprod.lift (π₃ ≫ π₂ ≫ a' - ε') 0, Eq.trans ?_ (biprod_lift_comp_coconeDifferential φ _ _ _ _).symm⟩
      show (π₃ ≫ π₂ ≫ π₁) ≫ biprod.lift a b = _
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, Preadditive.sub_comp, hε, sub_zero, e₁]
      · simp only [Category.assoc, biprod.lift_snd, Preadditive.sub_comp, hw, zero_comp, sub_zero, Preadditive.comp_sub, sub_sub_cancel]
    · obtain ⟨T₂, π₂, _, b', e₂⟩ := (exactAt_iff B (i - 1 - 1) (i - 1) (i + 1 - 1) (by omega) (by omega)).1 (b5 _ (by omega)) _ h3
      refine ⟨T₂, π₂ ≫ π₁, inferInstance, biprod.lift (π₂ ≫ a') b', Eq.trans ?_ (biprod_lift_comp_coconeDifferential φ _ _ _ _).symm⟩
      show (π₂ ≫ π₁) ≫ biprod.lift a b = _
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, e₁]
      · simp only [Category.assoc, biprod.lift_snd, ← e₂, Preadditive.comp_sub, sub_sub_cancel]

theorem single_res {X Y : C} (e : X ≅ Y) : ∃ (K : CochainComplex C ℤ) (ε : X ⟶ K.X 0), IsResolution ε 0 ∧ Nonempty (Y ≅ K.X 0) ∧ ∀ i, i ≠ 0 → IsZero (K.X i) := by
  let K : CochainComplex C ℤ := (HomologicalComplex.single C _ 0).obj Y
  let u : Y ≅ K.X 0 := (HomologicalComplex.singleObjXSelf _ 0 Y).symm
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (K.X i) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have hd : K.d 0 1 = 0 := (hz 1 (by omega)).eq_of_tgt _ _
  refine ⟨K, (e ≪≫ u).hom, ⟨fun i hi => hz i (by omega), inferInstance, ⟨by rw [hd, comp_zero], ?_⟩, fun i hi => ?_⟩, ⟨u⟩, hz⟩
  · exact (ShortComplex.exact_iff_epi _ hd).2 (inferInstanceAs (Epi (e ≪≫ u).hom))
  · exact ShortComplex.exact_of_isZero_X₂ _ (hz i (by omega))

omit [Abelian C] in
theorem shortExact_of_app (S : ShortComplex (C ⥤ D)) (h : ∀ X, (S.map ((evaluation C D).obj X)).ShortExact) : S.ShortExact :=
  (JointlyReflectIsomorphisms.shortExact_iff (F := fun X => (evaluation C D).obj X)
    ⟨fun f h => have : ∀ X, IsIso (f.app X) := h; NatIso.isIso_of_isIso_app f⟩ S).2 h

theorem step {V R P P' : C ⥤ C} [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R] (a : V ⟶ 𝟭 C) (b : 𝟭 C ⟶ R)
    (h : ∀ F, ∃ w : a.app F ≫ b.app F = 0, (ShortComplex.mk _ _ w).ShortExact) (e : P' ≅ P ⋙ V)
    {K : CochainComplex (C ⥤ C) ℤ} {ε : P ⟶ K.X 0} {N : ℕ} (hK : IsResolution ε N) :
    ∃ (K' : CochainComplex (C ⥤ C) ℤ) (ε' : P' ⟶ K'.X 0), IsResolution ε' (N + 1) ∧ ∀ i, K'.X i = (K.X i ⊞ (K.X (i - 1) ⋙ R)) := by
  let W := (Functor.whiskeringRight C C C).obj R
  have : W.Additive := ⟨fun {_ _ f g} => by ext X; exact R.map_add⟩
  have : PreservesFiniteLimits W := ⟨fun J _ _ => inferInstance⟩
  have : PreservesFiniteColimits W := ⟨fun J _ _ => inferInstance⟩
  let φ : K ⟶ (W.mapHomologicalComplex _).obj K :=
    { f i := Functor.whiskerLeft (K.X i) b
      comm' i j _ := by ext X; exact (b.naturality ((K.d i j).app X)).symm }
  let S₀ : ShortComplex (C ⥤ C) := ShortComplex.mk (X₂ := P) (Functor.whiskerLeft P a) (Functor.whiskerLeft P b) (by ext X; exact (h _).1)
  have h₀ : S₀.ShortExact := shortExact_of_app S₀ fun X => (h (P.obj X)).2
  let S : ShortComplex (C ⥤ C) := ShortComplex.mk (e.hom ≫ S₀.f) S₀.g (by rw [Category.assoc, S₀.zero, comp_zero])
  have hS : S.ShortExact := ShortComplex.shortExact_of_iso (S₁ := S₀) (ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
    ((e.inv_hom_id_assoc _).trans (Category.comp_id _).symm) ((Category.id_comp _).trans (Category.comp_id _).symm)) h₀
  exact ⟨cocone φ, _, cocone_res φ hS hK (map_res W hK) (by ext X; exact b.naturality (ε.app X)), fun _ => rfl⟩

end MainClauses.ArithmeticGeometry.Mixed.Koszul
