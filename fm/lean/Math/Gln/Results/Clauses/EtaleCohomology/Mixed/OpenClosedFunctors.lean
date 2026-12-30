import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Sub

section

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

theorem mono_iso {A B : C} {f : A ⟶ B} (h : IsIso f) : Mono f := inferInstance

theorem counit_iso (h : IsIso adj.unit) (B : D) : IsIso (R.map (adj.counit.app B)) := by
  have : IsIso (adj.unit.app (R.obj B) ≫ R.map (adj.counit.app B)) := by
    rw [adj.right_triangle_components]; exact IsIso.id _
  exact IsIso.of_isIso_comp_left (adj.unit.app (R.obj B)) _

theorem unit_iso (A : C) (h : IsIso (adj.counit.app (L.obj A))) : IsIso (L.map (adj.unit.app A)) := by
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h (IsIso.id (L.obj A)) (adj.left_triangle_components A)

end

variable {Λ : Type} [CommRing Λ] {X Y Z : Scheme.{0}}

theorem iso_pts {F G : Sh Λ X} (a : F ⟶ G) (h : ∀ x : GPt X, IsIso ((pb Λ x.x).map a)) : IsIso a := by
  have : Mono a := mono_of_small a fun x _ => mono_iso (h x)
  have : Epi a := epi_of_small a fun x _ => by have := h x; infer_instance
  exact isIso_of_mono_of_epi a

theorem iso_comp {y : Z ⟶ Y} {i : Y ⟶ X} {x : Z ⟶ X} (h : y ≫ i = x) {F G : Sh Λ X} (a : F ⟶ G) :
    IsIso ((pb Λ y).map ((pb Λ i).map a)) ↔ IsIso ((pb Λ x).map a) := NatIso.isIso_map_iff (pbComp Λ y i x h) a

theorem zero_comp' {y : Z ⟶ Y} {i : Y ⟶ X} {x : Z ⟶ X} (h : y ≫ i = x) {F : Sh Λ X} (hF : IsZero ((pb Λ x).obj F)) :
    IsZero ((pb Λ y).obj ((pb Λ i).obj F)) := hF.of_iso ((pbComp Λ y i x h).app F)

theorem pt_eq (x : GPt X) (t : Sp x.Ω) : x.x t = x.pt := by
  rw [Subsingleton.elim (α := PrimeSpectrum x.Ω) t (IsLocalRing.closedPoint x.Ω)]; rfl

theorem isIso_shriekPullbackAdj_unit (j : Y ⟶ X) [IsOpenImmersion j] : IsIso (shriekPullbackAdj j Λ).unit := inferInstance

theorem inside (γ : Y ⟶ X) (U : X.Opens) (F : Sh Λ X) (h : ∀ y, γ y ∈ U) : IsIso ((pb Λ γ).map ((subι Λ U).app F)) := by
  have hr : Set.range γ ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨γ y, h y⟩, rfl⟩
  have : IsIso ((pb Λ U.ι).map ((subι Λ U).app F)) := counit_iso (shriekPullbackAdj U.ι Λ) (isIso_shriekPullbackAdj_unit U.ι) F
  exact (iso_comp (IsOpenImmersion.lift_fac U.ι γ hr) _).1 inferInstance

theorem outside (γ : Y ⟶ X) (U : X.Opens) (F : Sh Λ X) (h : ∀ y, γ y ∉ U) : IsZero ((pb Λ γ).obj ((sub Λ U).obj F)) :=
  isZero_pullback_shriek_of_disjoint U.ι Λ γ (fun t u e => h t (by rw [e]; exact u.2)) _

theorem inside_pt (x : GPt X) (U : X.Opens) (F : Sh Λ X) (h : x.pt ∈ U) : IsIso ((pb Λ x.x).map ((subι Λ U).app F)) :=
  inside x.x U F fun t => by rw [pt_eq]; exact h

theorem outside_pt (x : GPt X) (U : X.Opens) (F : Sh Λ X) (h : x.pt ∉ U) : IsZero ((pb Λ x.x).obj ((sub Λ U).obj F)) :=
  outside x.x U F fun t => by rw [pt_eq]; exact h

theorem mono (U : X.Opens) (F : Sh Λ X) : Mono ((subι Λ U).app F) := mono_of_small _ fun x _ => by
  by_cases h : x.pt ∈ U
  · exact mono_iso (inside_pt x U F h)
  · exact (outside_pt x U F h).mono _

theorem nat (U : X.Opens) {F G : Sh Λ X} (a : F ⟶ G) : (sub Λ U).map a ≫ (subι Λ U).app G = (subι Λ U).app F ≫ a :=
  (subι Λ U).naturality a

theorem lin (U : X.Opens) : (sub Λ U).Linear Λ where
  map_smul {F G} a r := by
    have := mono U G
    rw [← cancel_mono ((subι Λ U).app G), Linear.smul_comp, nat, nat]
    exact Linear.comp_smul _ _ _ _ _ _

theorem unit_pt (i : Z ⟶ X) [IsClosedImmersion i] (x : GPt X) (F : Sh Λ X) (h : x.pt ∈ Set.range i) :
    IsIso ((pb Λ x.x).map ((etalePullbackPushAdj Λ i).unit.app F)) := by
  obtain ⟨y, hy⟩ := lift_closed4j x.x h
  have := unit_iso (etalePullbackPushAdj Λ i) F (isIso_counit_closed4j _)
  exact (iso_comp hy _).1 inferInstance

theorem exact (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) (F : Sh Λ X) (hi : Set.range i = (U : Set X)ᶜ) :
    ∃ h : (subι Λ U).app F ≫ (etalePullbackPushAdj Λ i).unit.app F = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have hz : ∀ x : GPt X, x.pt ∈ U → IsZero ((pb Λ x.x).obj ((push Λ i).obj ((pb Λ i).obj F))) := fun x h =>
    isZero_pb_push_of_not_mem_range x (by rw [hi]; exact fun h' => h' h) _
  have hu : ∀ x : GPt X, x.pt ∉ U → IsIso ((pb Λ x.x).map ((etalePullbackPushAdj Λ i).unit.app F)) := fun x h =>
    unit_pt i x F (by rw [hi]; exact h)
  have h0 : (subι Λ U).app F ≫ (etalePullbackPushAdj Λ i).unit.app F = 0 := sh_ext_small _ _ fun x _ => by
    by_cases h : x.pt ∈ U
    · exact (hz x h).eq_of_tgt _ _
    · exact (outside_pt x U F h).eq_of_src _ _
  have hm := mono U F
  have he : Epi ((etalePullbackPushAdj Λ i).unit.app F) := epi_of_small _ fun x _ => by
    by_cases h : x.pt ∈ U
    · exact (hz x h).epi _
    · have := hu x h
      infer_instance
  refine ⟨h0, ShortComplex.ShortExact.mk' (exact_of_small _ fun x _ => ?_) hm he⟩
  by_cases h : x.pt ∈ U
  · have := inside_pt x U F h
    exact (ShortComplex.exact_iff_epi _ ((hz x h).eq_of_tgt _ _)).2 (inferInstanceAs (Epi ((pb Λ x.x).map ((subι Λ U).app F))))
  · exact (ShortComplex.exact_iff_mono _ ((outside_pt x U F h).eq_of_src _ _)).2 (mono_iso (hu x h))

theorem pull_zero (γ : Y ⟶ X) (U : X.Opens) (F : Sh Λ X) (x : GPt Y) (h : x.pt ∉ γ ⁻¹ᵁ U) :
    IsZero ((pb Λ x.x).obj ((pb Λ γ).obj ((sub Λ U).obj F))) := zero_comp' rfl (outside_pt (x.map γ) U F h)

theorem spec (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (F : Sh Λ X) (hV : γ ⁻¹ᵁ U ≤ V) :
    subPull γ U V F ≫ (subι Λ V).app _ = (pb Λ γ).map ((subι Λ U).app F) := by
  have hI : IsIso ((subι Λ V).app ((pb Λ γ).obj ((sub Λ U).obj F))) := iso_pts _ fun x => by
    by_cases h : x.pt ∈ V
    · exact inside_pt x V _ h
    · exact (outside_pt x V _ h).isIso (pull_zero γ U F x fun h' => h (hV h')) _
  have h : ∃ a, a ≫ (subι Λ V).app _ = (pb Λ γ).map ((subι Λ U).app F) :=
    ⟨inv ((subι Λ V).app ((pb Λ γ).obj ((sub Λ U).obj F))) ≫ (sub Λ V).map ((pb Λ γ).map ((subι Λ U).app F)),
      (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 (nat V _))⟩
  unfold subPull
  rw [dite_eq_left h]
  exact h.choose_spec

theorem pull_iso (γ : Y ⟶ X) (U : X.Opens) (F : Sh Λ X) : IsIso (subPull γ U (γ ⁻¹ᵁ U) F) := iso_pts _ fun x => by
  by_cases h : x.pt ∈ γ ⁻¹ᵁ U
  · have := inside_pt x _ ((pb Λ γ).obj F) h
    have : IsIso ((pb Λ x.x).map ((pb Λ γ).map ((subι Λ U).app F))) := (iso_comp rfl _).2 (inside_pt (x.map γ) U F h)
    exact IsIso.of_isIso_fac_right (((pb Λ x.x).map_comp _ _).symm.trans (congrArg (pb Λ x.x).map (spec γ U _ F le_rfl)))
  · exact (pull_zero γ U F x h).isIso (outside_pt x _ _ h) _

theorem pull_nat (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (hV : γ ⁻¹ᵁ U ≤ V) {F G : Sh Λ X} (a : F ⟶ G) :
    (pb Λ γ).map ((sub Λ U).map a) ≫ subPull γ U V G = subPull γ U V F ≫ (sub Λ V).map ((pb Λ γ).map a) := by
  have := mono V ((pb Λ γ).obj G)
  refine (cancel_mono ((subι Λ V).app ((pb Λ γ).obj G))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spec γ U V G hV)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (nat V _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (spec γ U V F hV)).symm
  exact ((pb Λ γ).map_comp _ _).symm.trans ((congrArg (pb Λ γ).map (nat U a)).trans ((pb Λ γ).map_comp _ _))

theorem iso (γ : Y ⟶ X) (U : X.Opens) :
    ∃ e : sub Λ U ⋙ pb Λ γ ≅ pb Λ γ ⋙ sub Λ (γ ⁻¹ᵁ U), ∀ F, e.hom.app F = subPull γ U _ F :=
  ⟨NatIso.ofComponents (fun F => @asIso _ _ _ _ (subPull γ U (γ ⁻¹ᵁ U) F) (pull_iso γ U F)) fun a => pull_nat γ U _ le_rfl a,
    fun _ => rfl⟩

theorem res_char (P Q : Sh Λ Y ⥤ Sh Λ X) (b : P ⟶ Q) (i : Z ⟶ X) [IsClosedImmersion i]
    (h₁ : ∀ F (x : GPt X), x.pt ∈ Set.range i → IsIso ((pb Λ x.x).map (b.app F)))
    (h₂ : ∀ F (x : GPt X), x.pt ∉ Set.range i → IsZero ((pb Λ x.x).obj (Q.obj F))) : Nonempty (Q ≅ P ⋙ res Λ i) := by
  have k₁ : ∀ F, IsIso ((Functor.whiskerLeft Q (etalePullbackPushAdj Λ i).unit).app F) := fun F => iso_pts _ fun x => by
    by_cases h : x.pt ∈ Set.range i
    · exact unit_pt i x _ h
    · exact (h₂ F x h).isIso (isZero_pb_push_of_not_mem_range x h _) _
  have k₂ : ∀ F, IsIso ((Functor.whiskerRight b (res Λ i)).app F) := fun F => by
    have : IsIso ((pb Λ i).map (b.app F)) := iso_pts _ fun x => (iso_comp rfl _).2 (h₁ F (x.map i) ⟨x.pt, rfl⟩)
    exact inferInstanceAs (IsIso ((push Λ i).map ((pb Λ i).map (b.app F))))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft Q (etalePullbackPushAdj Λ i).unit)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight b (res Λ i))
  exact ⟨Q.rightUnitor.symm ≪≫ asIso (Functor.whiskerLeft Q (etalePullbackPushAdj Λ i).unit) ≪≫ (asIso (Functor.whiskerRight b (res Λ i))).symm⟩

theorem res_congr {Z' : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X) [IsClosedImmersion i] [IsClosedImmersion i']
    (h : Set.range i = Set.range i') : Nonempty (res Λ i ≅ res Λ i') :=
  (res_char (𝟭 _) (res Λ i) (etalePullbackPushAdj Λ i).unit i' (fun F x hx => unit_pt i x F (h ▸ hx))
    fun _ x hx => isZero_pb_push_of_not_mem_range x (h ▸ hx) _).map (· ≪≫ Functor.leftUnitor _)

theorem res_comp_pb_iso {Z' : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ Y) [IsClosedImmersion i] [IsClosedImmersion i'] (γ : Y ⟶ X)
    (h : Set.range i' = γ ⁻¹' Set.range i) : Nonempty (res Λ i ⋙ pb Λ γ ≅ pb Λ γ ⋙ res Λ i') :=
  res_char (𝟭 _ ⋙ pb Λ γ) (res Λ i ⋙ pb Λ γ) (Functor.whiskerRight (etalePullbackPushAdj Λ i).unit _) i'
    (fun F x hx => (iso_comp rfl _).2 (unit_pt i (x.map γ) F (by rw [h] at hx; exact hx)))
    fun _ x hx => zero_comp' rfl (isZero_pb_push_of_not_mem_range (x.map γ) (by rw [h] at hx; exact hx) _)

end Sub

theorem subs : OpenClosedFunctorLaws := fun Λ _ =>
  { mono := Sub.mono
    lin := Sub.lin
    inside := Sub.inside
    outside := Sub.outside
    push := fun i _ => ⟨inferInstance, @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun G => isIso_counit_closed4j (Λ := Λ) (i := i) G⟩
    exact := fun i _ => Sub.exact i
    spec := Sub.spec
    iso := Sub.iso
    res_congr := fun i i' _ _ => Sub.res_congr i i'
    restrictPullback₂ := fun i i' _ _ => Sub.res_comp_pb_iso i i' }

end MainClauses.ArithmeticGeometry.Mixed
