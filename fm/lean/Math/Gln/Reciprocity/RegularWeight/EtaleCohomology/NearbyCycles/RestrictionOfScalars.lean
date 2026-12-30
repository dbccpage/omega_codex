import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ChangeOfCoefficients
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleLocal
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DerivedRestrictScalarsPullback
section abstract
variable {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃] [Category* B₁] [Category* B₂]
  [Category* B₃] [Abelian A₁] [Abelian A₂] [Abelian A₃] [Abelian B₁] [Abelian B₂] [Abelian B₃]
  [HasDerivedCategory A₁] [HasDerivedCategory A₂] [HasDerivedCategory A₃] [HasDerivedCategory B₁]
  [HasDerivedCategory B₂] [HasDerivedCategory B₃]
  {ρ₃ : A₃ ⥤ B₃} {ρ₂ : A₂ ⥤ B₂} {ρ₁ : A₁ ⥤ B₁} {q₁ : A₃ ⥤ A₂} {q₂ : A₂ ⥤ A₁} {q : A₃ ⥤ A₁}
  {r₁ : B₃ ⥤ B₂} {r₂ : B₂ ⥤ B₁} {r : B₃ ⥤ B₁}
  [ρ₁.Additive] [PreservesFiniteLimits ρ₁] [PreservesFiniteColimits ρ₁]
  [ρ₂.Additive] [PreservesFiniteLimits ρ₂] [PreservesFiniteColimits ρ₂]
  [ρ₃.Additive] [PreservesFiniteLimits ρ₃] [PreservesFiniteColimits ρ₃]
  [q₁.Additive] [PreservesFiniteLimits q₁] [PreservesFiniteColimits q₁]
  [q₂.Additive] [PreservesFiniteLimits q₂] [PreservesFiniteColimits q₂]
  [q.Additive] [PreservesFiniteLimits q] [PreservesFiniteColimits q]
  [r₁.Additive] [PreservesFiniteLimits r₁] [PreservesFiniteColimits r₁]
  [r₂.Additive] [PreservesFiniteLimits r₂] [PreservesFiniteColimits r₂]
  [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]

theorem derivedComparison_id_eq_derivedComp_hom {F : A₃ ⥤ B₃} {G : B₃ ⥤ B₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    dC (𝟙 (F ⋙ G)) = (dComp F G).hom := by
  rw [dC, dNat_id, Category.comp_id]

theorem sq_comp (s₁ : ρ₃ ⋙ r₁ ⟶ q₁ ⋙ ρ₂) (s₂ : ρ₂ ⋙ r₂ ⟶ q₂ ⋙ ρ₁) (s : ρ₃ ⋙ r ⟶ q ⋙ ρ₁) (c : r₁ ⋙ r₂ ⟶ r)
    (c' : q₁ ⋙ q₂ ⟶ q)
    (hyp : ∀ F, c.app (ρ₃.obj F) ≫ s.app F = r₂.map (s₁.app F) ≫ s₂.app (q₁.obj F) ≫ ρ₁.map (c'.app F))
    (M : DerivedCategory A₃) :
    (dC c).app (ρ₃.mapDerivedCategory.obj M) ≫ (dC s).app M ≫ (dComp q ρ₁).inv.app M =
      r₂.mapDerivedCategory.map ((dC s₁).app M ≫ (dComp q₁ ρ₂).inv.app M) ≫
        ((dC s₂).app (q₁.mapDerivedCategory.obj M) ≫ (dComp q₂ ρ₁).inv.app (q₁.mapDerivedCategory.obj M)) ≫
        ρ₁.mapDerivedCategory.map ((dC c').app M) := by
  let E' : ρ₃ ⋙ (r₁ ⋙ r₂) ⟶ q ⋙ ρ₁ := Functor.whiskerLeft ρ₃ c ≫ s
  let E : (ρ₃ ⋙ r₁) ⋙ r₂ ⟶ q ⋙ ρ₁ := (Functor.associator _ _ _).hom ≫ E'
  let H : q₁ ⋙ (q₂ ⋙ ρ₁) ⟶ q ⋙ ρ₁ := (Functor.associator _ _ _).inv ≫ Functor.whiskerRight c' ρ₁
  let G : (q₁ ⋙ ρ₂) ⋙ r₂ ⟶ q ⋙ ρ₁ := (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft q₁ s₂ ≫ H
  have st1 := congr_app (dC_associativity (F₁ := ρ₃) (F₂ := r₁) (F₃ := r₂) (𝟙 _) c s E (by ext F; simp [E, E'])) M
  have st2 := congr_app (dC_associativity (F₁ := ρ₃) (F₂ := r₁) (F₃ := r₂) s₁ (𝟙 _) E' G (by
    ext F; simp [G, H, E']; exact (hyp F).symm)) M
  have st3 := congr_app (dC_associativity (F₁ := ρ₃) (F₂ := r₁) (F₃ := r₂) (𝟙 _) (𝟙 _) E' E (by ext F; simp [E])) M
  have st4 := congr_app (dC_associativity (F₁ := q₁) (F₂ := ρ₂) (F₃ := r₂) (𝟙 _) s₂ H G (by ext F; simp [G])) M
  have st5 := congr_app (dC_associativity (F₁ := q₁) (F₂ := q₂) (F₃ := ρ₁) c' (𝟙 _) H (𝟙 _) (by ext F; simp [H])) M
  simp only [derivedComparison_id_eq_derivedComp_hom, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at st1 st2 st3 st4 st5
  have a : (dC c).app (ρ₃.mapDerivedCategory.obj M) ≫ (dC s).app M =
      r₂.mapDerivedCategory.map ((dC s₁).app M) ≫ (dC G).app M := by rw [← st1, st3, ← st2]
  have b : ρ₁.mapDerivedCategory.map ((dC c').app M) = (dComp q₂ ρ₁).hom.app (q₁.mapDerivedCategory.obj M) ≫
      (dC H).app M ≫ (dComp q ρ₁).inv.app M := by
    rw [← Category.assoc, ← st5, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have c0 : (dC G).app M = r₂.mapDerivedCategory.map ((dComp q₁ ρ₂).inv.app M) ≫
      (dC s₂).app (q₁.mapDerivedCategory.obj M) ≫ (dC H).app M := by
    rw [← st4, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ (dC G).app M) (r₂.mapDerivedCategory.map_id _).symm)
  rw [reassoc_of% a, c0, b]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
end abstract
open DerivedRestrictScalars
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (σ : Λ →+* Λ') {X Y Z : SmallScheme₂}

theorem restrictScalarsPullbackIso_hom (f : X ⟶ Y) (L : D Λ' Y) :
    (restrictScalarsPullbackIso σ f).hom.app L = (dC (pullbackRestrictScalarsIso σ f).hom).app L ≫ (dComp (pb Λ' f) (restrictScalarsSheaf σ X)).inv.app L := by
  simp [restrictScalarsPullbackIso, dC, dNatIso]

theorem restrictScalarsPullbackIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : D Λ' Z) :
    (derivedPullbackCompIso Λ f g fg h).hom.app ((derivedRestrictScalars₂ σ Z).obj M) ≫ (restrictScalarsPullbackIso σ fg).hom.app M =
      (derivedEtalePullback Λ f).map ((restrictScalarsPullbackIso σ g).hom.app M) ≫ (restrictScalarsPullbackIso σ f).hom.app ((derivedEtalePullback Λ' g).obj M) ≫
        (derivedRestrictScalars₂ σ X).map ((derivedPullbackCompIso Λ' f g fg h).hom.app M) := by
  have H := sq_comp (ρ₃ := restrictScalarsSheaf σ Z) (ρ₂ := restrictScalarsSheaf σ Y) (ρ₁ := restrictScalarsSheaf σ X) (pullbackRestrictScalarsIso σ g).hom (pullbackRestrictScalarsIso σ f).hom
    (pullbackRestrictScalarsIso σ fg).hom (pbComp Λ f g fg h).hom (pbComp Λ' f g fg h).hom (pullbackRestrictScalarsIso_pbComp σ f g fg h) M
  rw [restrictScalarsPullbackIso_hom, restrictScalarsPullbackIso_hom, restrictScalarsPullbackIso_hom, derivedPullbackCompIso_hom, derivedPullbackCompIso_hom]
  simpa only [Category.assoc] using H
end DerivedRestrictScalarsPullback
namespace DerivedRestrictScalarsPullback
open DerivedRestrictScalars DerivedRestrictScalarsPullback
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y Z : SmallScheme₂}

instance restrictScalarsPullbackIso_cs (f : X ⟶ Y) : NatTrans.CommShift (restrictScalarsPullbackIso σ f).hom ℤ := by
  show NatTrans.CommShift ((dComp _ _).hom ≫ (dNat (pullbackRestrictScalarsIso σ f).hom) ≫ (dComp _ _).inv) ℤ
  infer_instance

theorem restrictScalarsHom_hom {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (ψ : DerivedArrowOver f n K L) :
    (homRestrictScalars (σ := σ) ψ).hom = (restrictScalarsPullbackIso σ f).hom.app L ≫ ψ.hom.map (derivedRestrictScalars₂ σ X) :=
  SH.mk0_comp _ _ _

theorem restrictScalarsPullbackIso_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : D Λ' Z) :
    (restrictScalarsPullbackIso σ fg).hom.app M ≫ (derivedRestrictScalars₂ σ X).map ((derivedPullbackCompIso Λ' f g fg h).inv.app M) =
      (derivedPullbackCompIso Λ f g fg h).inv.app ((derivedRestrictScalars₂ σ Z).obj M) ≫ (derivedEtalePullback Λ f).map ((restrictScalarsPullbackIso σ g).hom.app M) ≫
        (restrictScalarsPullbackIso σ f).hom.app ((derivedEtalePullback Λ' g).obj M) := by
  rw [← cancel_epi ((derivedPullbackCompIso Λ f g fg h).hom.app ((derivedRestrictScalars₂ σ Z).obj M)), reassoc_of% (restrictScalarsPullbackIso_comp σ f g fg h M),
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id]
  simp only [Category.comp_id]

theorem restrictScalarsHom_comp {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ' X} {L : D Λ' Y} {M : D Λ' Z}
    (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (fg : X ⟶ Z) (k : ℤ) (h : f ≫ g = fg) (hk : n + m = k) :
    homRestrictScalars (σ := σ) (φ.comp ψ fg k h hk) = (homRestrictScalars φ).comp (homRestrictScalars ψ) fg k h hk := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [restrictScalarsHom_hom, DerivedArrowOver.derivedArrowOver_comp_hom, DerivedArrowOver.derivedArrowOver_comp_hom, restrictScalarsHom_hom, restrictScalarsHom_hom]
  rw [SH.map_left, ShiftedHom.map_comp, SH.map_left, SH.comp_left, SH.comp_mid, ← ShiftedHom.comp_map]
  dsimp only
  rw [← ShiftedHom.comp_map, SH.map_nat (τ := (restrictScalarsPullbackIso σ f).hom), SH.comp_left, ← Category.assoc, restrictScalarsPullbackIso_comp_inv (σ := σ) f g fg h M]
  simp only [Category.assoc]
end DerivedRestrictScalarsPullback
namespace DerivedRestrictScalarsPullback
open DerivedRestrictScalars DerivedRestrictScalarsPullback
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y : SmallScheme₂}

instance restrictScalarsSheaf_faithful (X : SmallScheme₂) : (restrictScalarsSheaf σ X).Faithful where
  map_injective {F G} a b e := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
    have e1 := congrArg (fun t => t.hom.app U) e
    exact (ModuleCat.restrictScalars σ).map_injective e1

theorem isZero_of_isZero_rsc {X : SmallScheme₂} {F : Sh Λ' X} (h : IsZero ((restrictScalarsSheaf σ X).obj F)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  apply (restrictScalarsSheaf σ X).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero, h]

theorem derivedRestrictScalars₂_reflect {K : D Λ' X} (h : IsZero ((derivedRestrictScalars₂ σ X).obj K)) : IsZero K := by
  rw [isZero_iff_homology_3a]
  intro n
  exact isZero_of_isZero_rsc (((isZero_map_iff_3a (restrictScalarsSheaf σ X) K).1 h) n)

theorem derivedRestrictScalars₂_isIso {K L : D Λ' X} (u : K ⟶ L) (h : IsIso ((derivedRestrictScalars₂ σ X).map u)) : IsIso u :=
  isIso_of_family_3a (ι := Unit) (fun _ => derivedRestrictScalars₂ σ X) (fun _ hZ => derivedRestrictScalars₂_reflect (hZ ())) u (fun _ => h)

theorem derivedRestrictScalars₂_bdd {K : D Λ' X} (h : Bdd K) : Bdd ((derivedRestrictScalars₂ σ X).obj K) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, (isGE_map_iff_3a (restrictScalarsSheaf σ X) K a).2 fun n hn => ?_⟩
  exact (restrictScalarsSheaf σ X).map_isZero (K.isZero_of_isGE a n hn)

theorem restrictScalarsHom_reflect {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (ψ : DerivedArrowOver f n K L)
    (h : (homRestrictScalars (σ := σ) ψ).IsCartesianOfDegree) : ψ.IsCartesianOfDegree := by
  have h1 : IsIso ((restrictScalarsPullbackIso σ f).hom.app L ≫ (ψ.hom.map (derivedRestrictScalars₂ σ X) : _ ⟶ _)) := by
    have := h; unfold DerivedArrowOver.IsCartesianOfDegree at this; rwa [restrictScalarsHom_hom] at this
  have h2 : IsIso (ψ.hom.map (derivedRestrictScalars₂ σ X) : _ ⟶ _) := IsIso.of_isIso_comp_left ((restrictScalarsPullbackIso σ f).hom.app L) _
  have h3 : IsIso ((derivedRestrictScalars₂ σ X).map (ψ.hom : _ ⟶ _)) := by
    have e : (ψ.hom.map (derivedRestrictScalars₂ σ X) : _ ⟶ _) = (derivedRestrictScalars₂ σ X).map (ψ.hom : _ ⟶ _) ≫
        ((derivedRestrictScalars₂ σ X).commShiftIso n).hom.app K := rfl
    rw [e] at h2
    exact IsIso.of_isIso_comp_right _ (((derivedRestrictScalars₂ σ X).commShiftIso n).hom.app K)
  exact derivedRestrictScalars₂_isIso _ h3

end DerivedRestrictScalarsPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictScalarsPushforward
open DerivedRestrictScalars PushforwardRestrictScalars DerivedRestrictScalarsPullback DerivedRestrictScalarsPullback
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y : SmallScheme₂}

theorem split_deg {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (φ : DerivedArrowOver f n K L) :
    ∃ (K' : D Λ' X) (t : DerivedArrowOver (𝟙 X) n K K') (φ₀ : DerivedArrowOver f 0 K' L), t.IsCartesianOfDegree ∧ t.comp φ₀ f n = φ ∧ (Bdd K → Bdd K') := by
  let t : DerivedArrowOver (𝟙 X) n K (K⟦n⟧) := DerivedArrowOver.ofD (𝟙 (K⟦n⟧) : K⟦n⟧ ⟶ K⟦n⟧)
  let φ₀ : DerivedArrowOver f 0 (K⟦n⟧) L := DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl (φ.hom : (derivedEtalePullback Λ' f).obj L ⟶ K⟦n⟧))
  have ht : t.IsCartesianOfDegree := by
    unfold DerivedArrowOver.IsCartesianOfDegree
    rw [DerivedArrowOver.ofD_hom]
    exact IsIso.comp_isIso' inferInstance (by change IsIso (𝟙 (K⟦n⟧)); infer_instance)
  have hc : t.comp φ₀ f n = φ := by
    apply DerivedArrowOver.derivedArrowOver_ext
    rw [DerivedArrowOver.ofD_comp_hom _ _ (add_zero n)]
    exact (SH.mk0_comp _ _ _).trans (Category.comp_id _)
  refine ⟨_, t, φ₀, ht, hc, fun hK => ?_⟩
  obtain ⟨d, hd, -, -⟩ := ht.exists_inv (-n) (by omega)
  exact hd.bdd hK

theorem restrictScalarsHom_isPush (hP : RestrictScalarsCommutesWithPush σ) {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (φ : DerivedArrowOver f n K L) (hK : Bdd K)
    (h : φ.IsPush) : (homRestrictScalars (σ := σ) φ).IsPush := by
  obtain ⟨K', t, φ₀, ht, rfl, hb⟩ := split_deg φ
  have h0 : φ₀.IsPush := DerivedArrowOver.IsPush.of_comp (Category.id_comp f) (add_zero n) h ht.isPush
  rw [restrictScalarsHom_comp]
  exact (rsHm_isCartesian ht).isPush.comp (hP f K' L φ₀ (hb hK) h0) _ _

theorem isPush_of_restrictScalarsHom (hP : RestrictScalarsCommutesWithPush σ) {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (φ : DerivedArrowOver f n K L)
    (hK : Bdd K) (h : (homRestrictScalars (σ := σ) φ).IsPush) : φ.IsPush := by
  obtain ⟨K', t, φ₁, ht, rfl, hb⟩ := split_deg φ
  rw [restrictScalarsHom_comp] at h
  have h1 : (homRestrictScalars (σ := σ) φ₁).IsPush := DerivedArrowOver.IsPush.of_comp (Category.id_comp f) (add_zero n) h (rsHm_isCartesian ht).isPush
  obtain ⟨a, ha⟩ := hb hK
  obtain ⟨L₀, φ₀, -, hφ₀⟩ := DerivedArrowOver.exists_push f K' a
  obtain ⟨e, he⟩ := (hφ₀ 0 0 (add_zero 0) L).2 φ₁
  simp only at he
  have hr : (homRestrictScalars (σ := σ) φ₀).IsPush := hP f K' L₀ φ₀ ⟨a, ha⟩ hφ₀
  rw [← he, restrictScalarsHom_comp] at h1
  have he' : (homRestrictScalars (σ := σ) e).IsPush := DerivedArrowOver.IsPush.of_comp (Category.comp_id f) (add_zero 0) h1 hr
  have hc : e.IsCartesianOfDegree := restrictScalarsHom_reflect e ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 he')
  have hφ1 : φ₁.IsPush := he ▸ hφ₀.comp hc.isPush (Category.comp_id f) (add_zero 0)
  exact ht.isPush.comp hφ1 _ _
theorem properBaseChange_of_restrictScalars (hP : RestrictScalarsCommutesWithPush σ) {B X : SmallScheme₂} (π : B ⟶ X) (h : UniversalPushforwardBaseChange Λ π) : UniversalPushforwardBaseChange Λ' π := by
  intro X₁ S₁ S' _ _ p₁ a b hpb g X' p' g' n K L K' L' φ' φ ψ χ hbc hK hφ
  have hw : (homRestrictScalars (σ := σ) φ').comp (homRestrictScalars χ) (g' ≫ p₁) n hbc.sq.w.symm = (homRestrictScalars ψ).comp (homRestrictScalars φ) (g' ≫ p₁) n := by
    rw [← restrictScalarsHom_comp, ← restrictScalarsHom_comp, hbc.w]
  have H := h p₁ a b hpb g (homRestrictScalars (σ := σ) φ') (homRestrictScalars φ) (homRestrictScalars ψ) (homRestrictScalars χ)
    ⟨hbc.sq, rsHm_isCartesian hbc.c₁, rsHm_isCartesian hbc.c₂, hw⟩ (derivedRestrictScalars₂_bdd hK) (restrictScalarsHom_isPush hP φ hK hφ)
  exact isPush_of_restrictScalarsHom hP φ' (hbc.c₁.bdd hK) H
end RestrictScalarsPushforward
namespace RestrictScalarsPushforward
open DerivedRestrictScalars DerivedRestrictScalarsPullback DerivedRestrictScalarsPullback MiddleDegreeVanishing
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {B : SmallScheme₂}

theorem isCartesian_of_comp_left {V : SmallScheme₂} {x : V ⟶ B} {A A' : D Λ V} {P : D Λ B} (α : DerivedArrowOver (𝟙 V) 0 A A') (hα : α.IsCartesianOfDegree)
    (β : DerivedArrowOver x 0 A' P) (h : (α.comp β x 0).IsCartesianOfDegree) : β.IsCartesianOfDegree := by
  obtain ⟨d, hd, -, h2⟩ := hα.exists_inv 0 (add_zero 0)
  have e : β = d.comp (α.comp β x 0) x 0 := by
    rw [← ArrowVanishingMonotone.asc d α β (Category.id_comp _) (Category.id_comp x) (Category.id_comp x) (Category.id_comp x), h2,
      DerivedArrowOver.id_comp]
  rw [e]
  exact hd.comp h _ _

theorem isCart_restrictScalars_at_point {V : SmallScheme₂} (x : V ⟶ B) {P K : D Λ' B} (ρ : DerivedArrowOver (𝟙 B) 0 P K) (h : ((DerivedArrowOver.cartesianArrow x P).comp ρ x 0).IsCartesianOfDegree) :
    ((DerivedArrowOver.cartesianArrow x ((derivedRestrictScalars₂ σ B).obj P)).comp (homRestrictScalars (σ := σ) ρ) x 0).IsCartesianOfDegree := by
  have h1 : (homRestrictScalars (σ := σ) ((DerivedArrowOver.cartesianArrow x P).comp ρ x 0)).IsCartesianOfDegree := rsHm_isCartesian h
  rw [restrictScalarsHom_comp] at h1
  obtain ⟨α, hα⟩ := (DerivedArrowOver.cart_isCartesianOfDegree x ((derivedRestrictScalars₂ σ B).obj P)).ex_c3 (Category.id_comp x) (add_zero 0)
    (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow x P))
  have hαc : α.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp x) (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    rw [hα]; exact rsHm_isCartesian (DerivedArrowOver.cart_isCartesianOfDegree x P)
  rw [← hα, ArrowVanishingMonotone.asc α _ _ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x) (Category.id_comp x)] at h1
  exact isCartesian_of_comp_left α hαc _ h1

theorem isRes_F {T : Set B} {K P : D Λ' B} {ρ : DerivedArrowOver (𝟙 B) 0 P K} (h : IsRes T ρ) : IsRes T (homRestrictScalars (σ := σ) ρ) :=
  ⟨vanOn_derivedRestrictScalars h.1, fun x hx => isCart_restrictScalars_at_point x.x ρ (h.2 x hx)⟩

theorem isSub_F {T : Set B} {K J : D Λ' B} {ι : DerivedArrowOver (𝟙 B) 0 K J} (h : IsSub T ι) : IsSub T (homRestrictScalars (σ := σ) ι) :=
  ⟨vanOn_derivedRestrictScalars h.1, fun x hx => isCart_restrictScalars_at_point x.x ι (h.2 x hx)⟩

def restrictScalarsLocalisation {s : ClosedPair B} {K : D Λ' B} (ℓ : Loc (Λ := Λ') s K) : Loc (Λ := Λ) s ((derivedRestrictScalars₂ σ B).obj K) :=
  ⟨_, homRestrictScalars (σ := σ) ℓ.ρ, isRes_F ℓ.hρ, _, homRestrictScalars (σ := σ) ℓ.ι, isSub_F ℓ.hι⟩

end RestrictScalarsPushforward
namespace RestrictScalarsPushforward
open MiddleDegreeVanishing ArrowVanishingMonotone
variable {Λ : Type} [CommRing Λ] {B : SmallScheme₂} {K : D Λ B}

def IsLift {s₁ s₂ : ClosedPair B} (ℓ₁ : Loc (Λ := Λ) s₁ K) (ℓ₂ : Loc (Λ := Λ) s₂ K) (κ : DerivedArrowOver (𝟙 B) 0 ℓ₁.J ℓ₂.J) : Prop :=
  ∃ ψ₁ : DerivedArrowOver (𝟙 B) 0 ℓ₁.P ℓ₂.P, ψ₁.comp ℓ₂.ρ (𝟙 B) 0 = ℓ₁.ρ ∧ ℓ₁.ι.comp κ (𝟙 B) 0 = ψ₁.comp ℓ₂.ι (𝟙 B) 0

variable {s₁ s₂ s₃ : ClosedPair B} {ℓ₁ : Loc (Λ := Λ) s₁ K} {ℓ₂ : Loc (Λ := Λ) s₂ K} {ℓ₃ : Loc (Λ := Λ) s₃ K}

theorem isLift_unique (h : s₁.ClosedPairMapsTo (𝟙 B) s₂) {κ κ' : DerivedArrowOver (𝟙 B) 0 ℓ₁.J ℓ₂.J} (hκ : IsLift ℓ₁ ℓ₂ κ) (hκ' : IsLift ℓ₁ ℓ₂ κ') :
    κ = κ' := by
  obtain ⟨ψ, a, b⟩ := hκ
  obtain ⟨ψ', a', b'⟩ := hκ'
  have u := IsRes.lift (φ := DerivedArrowOver.id K) (m := 0) ℓ₁.hρ ℓ₂.hρ s₁.cT h.1
  have e : ψ = ψ' := u.unique (by rw [DerivedArrowOver.comp_id]; exact a) (by rw [DerivedArrowOver.comp_id]; exact a')
  subst e
  exact (IsSub.lift (φ := ψ) ℓ₁.hι ℓ₂.hι s₁.cT' h.2).unique b b'

theorem exists_isLift₂ (h : s₁.ClosedPairMapsTo (𝟙 B) s₂) : ∃ κ, IsLift ℓ₁ ℓ₂ κ := by
  obtain ⟨ψ, a, -⟩ := IsRes.lift (φ := DerivedArrowOver.id K) (m := 0) ℓ₁.hρ ℓ₂.hρ s₁.cT h.1
  obtain ⟨κ, b, -⟩ := IsSub.lift (φ := ψ) ℓ₁.hι ℓ₂.hι s₁.cT' h.2
  exact ⟨κ, ψ, by rw [a, DerivedArrowOver.comp_id], b⟩

theorem isLift_localisationMap (h : s₁.ClosedPairMapsTo (𝟙 B) s₂) : IsLift (lc s₁ K) (lc s₂ K) (lo h (DerivedArrowOver.id K)) := by
  obtain ⟨ψ, a, b⟩ := lo_spec h (DerivedArrowOver.id K)
  exact ⟨ψ, by rw [a, DerivedArrowOver.comp_id], b⟩

theorem isLift_comp₂ {κ : DerivedArrowOver (𝟙 B) 0 ℓ₁.J ℓ₂.J} {κ' : DerivedArrowOver (𝟙 B) 0 ℓ₂.J ℓ₃.J} (hκ : IsLift ℓ₁ ℓ₂ κ) (hκ' : IsLift ℓ₂ ℓ₃ κ') :
    IsLift ℓ₁ ℓ₃ (κ.comp κ' (𝟙 B) 0) := by
  obtain ⟨ψ, a, b⟩ := hκ
  obtain ⟨ψ', a', b'⟩ := hκ'
  have i := Category.id_comp (𝟙 B)
  refine ⟨ψ.comp ψ' (𝟙 B) 0, ?_, ?_⟩
  · rw [asc ψ ψ' ℓ₃.ρ i i i i, a', a]
  · rw [← asc ℓ₁.ι κ κ' i i i i, b, asc ψ ℓ₂.ι κ' i i i i, b', ← asc ψ ψ' ℓ₃.ι i i i i]

theorem id_isCartesianOfDegree (K : D Λ B) : (DerivedArrowOver.id K).IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance

theorem isCartesian_of_isLift (hT : s₁.T = s₂.T) (hT' : s₁.T' = s₂.T') {κ : DerivedArrowOver (𝟙 B) 0 ℓ₁.J ℓ₂.J} (hκ : IsLift ℓ₁ ℓ₂ κ) :
    κ.IsCartesianOfDegree := by
  obtain ⟨ψ, a, b⟩ := hκ
  have e : ∀ S : Set B, (𝟙 B : B ⟶ B) ⁻¹' S = S := fun S => by ext; simp
  have h1 : IsRes ((𝟙 B : B ⟶ B) ⁻¹' s₂.T) ℓ₁.ρ := by rw [e, ← hT]; exact ℓ₁.hρ
  have hψ : ψ.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.id K) h1 ℓ₂.hρ (id_isCartesianOfDegree K) (by rw [DerivedArrowOver.comp_id]; exact a)
  have h2 : IsSub ((𝟙 B : B ⟶ B) ⁻¹' s₂.T') ℓ₁.ι := by rw [e, ← hT']; exact ℓ₁.hι
  exact IsSub.lift_isCartesianOfDegree ψ h2 ℓ₂.hι hψ b

end RestrictScalarsPushforward
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictScalarsAcyclic
open DerivedRestrictScalars PushforwardRestrictScalars DerivedRestrictScalarsPullback DerivedRestrictScalarsPullback RestrictScalarsPushforward RestrictScalarsPushforward RestrictScalarsPushforward ArrowVanishingMonotone MiddleDegreeVanishing
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {B : SmallScheme₂}

theorem restrictScalarsHom_zero {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} :
    homRestrictScalars (σ := σ) (0 : DerivedArrowOver f n K L) = 0 := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [restrictScalarsHom_hom, DerivedArrowOver.derivedArrowOver_zero_hom, DerivedArrowOver.derivedArrowOver_zero_hom, ShiftedHom.map_zero, Limits.comp_zero]

theorem isLift_restrictScalars {s₁ s₂ : ClosedPair B} {K : D Λ' B} {ℓ₁ : Loc (Λ := Λ') s₁ K} {ℓ₂ : Loc (Λ := Λ') s₂ K}
    {κ : DerivedArrowOver (𝟙 B) 0 ℓ₁.J ℓ₂.J} (h : RestrictScalarsPushforward.IsLift ℓ₁ ℓ₂ κ) :
    RestrictScalarsPushforward.IsLift (restrictScalarsLocalisation (σ := σ) ℓ₁) (restrictScalarsLocalisation (σ := σ) ℓ₂) (homRestrictScalars (σ := σ) κ) := by
  obtain ⟨ψ, a, b⟩ := h
  refine ⟨homRestrictScalars (σ := σ) ψ, ?_, ?_⟩
  · show (homRestrictScalars ψ).comp (homRestrictScalars ℓ₂.ρ) (𝟙 B) 0 = homRestrictScalars ℓ₁.ρ
    rw [← restrictScalarsHom_comp, a]
  · show (homRestrictScalars ℓ₁.ι).comp (homRestrictScalars κ) (𝟙 B) 0 = (homRestrictScalars ψ).comp (homRestrictScalars ℓ₂.ι) (𝟙 B) 0
    rw [← restrictScalarsHom_comp, ← restrictScalarsHom_comp, b]

theorem arrowVanishes_restrictScalars (hP : RestrictScalarsCommutesWithPush σ) {X : SmallScheme₂} (π : B ⟶ X) (P' : D Λ' B) (hb : Bdd P') (W : Set X) (T₁ T₂ : Set B)
    (H : ArrowVanishes π P' W T₁ T₂) : ArrowVanishes π ((derivedRestrictScalars₂ σ B).obj P') W T₁ T₂ := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  obtain ⟨κ₁, hκ₁⟩ := exists_isLift₂ (ℓ₁ := lc t₁ ((derivedRestrictScalars₂ σ B).obj P')) (ℓ₂ := restrictScalarsLocalisation (σ := σ) (lc t₁ P')) (le_refl' t₁)
  obtain ⟨κ₂, hκ₂⟩ := exists_isLift₂ (ℓ₁ := restrictScalarsLocalisation (σ := σ) (lc t₂ P')) (ℓ₂ := lc t₂ ((derivedRestrictScalars₂ σ B).obj P')) (le_refl' t₂)
  let k₁ : DerivedArrowOver (𝟙 B) 0 (LocalisedObject t₁ ((derivedRestrictScalars₂ σ B).obj P')) ((derivedRestrictScalars₂ σ B).obj (LocalisedObject t₁ P')) := κ₁
  let k₂ : DerivedArrowOver (𝟙 B) 0 ((derivedRestrictScalars₂ σ B).obj (LocalisedObject t₂ P')) (LocalisedObject t₂ ((derivedRestrictScalars₂ σ B).obj P')) := κ₂
  have hm := isLift_restrictScalars (σ := σ) (isLift_localisationMap (K := P') h)
  have heq : lo h (DerivedArrowOver.id ((derivedRestrictScalars₂ σ B).obj P')) =
      k₁.comp ((homRestrictScalars (σ := σ) (lo h (DerivedArrowOver.id P'))).comp k₂ (𝟙 B) 0) (𝟙 B) 0 :=
    isLift_unique h (isLift_localisationMap h) (isLift_comp₂ hκ₁ (isLift_comp₂ hm hκ₂))
  have hc₂ : k₂.IsCartesianOfDegree := isCartesian_of_isLift rfl rfl hκ₂
  have hpush : (k₂.comp φ π 0).IsPush := hc₂.isPush.comp hφ (Category.id_comp π) (add_zero 0)
  obtain ⟨L₀, ψ₀, hψ₀⟩ := push_ex π (boundedBelow_localisation t₂ hb)
  have hr := hP π _ _ ψ₀ (boundedBelow_localisation t₂ hb) hψ₀
  obtain ⟨e, -, he⟩ := push_unique hr hpush
  have H0 := H t₁ t₂ h e₁ e₂ e₃ e₄ ψ₀ hψ₀
  have Z0 : (lo h (DerivedArrowOver.id P')).comp ψ₀ π 0 = 0 :=
    ((DerivedArrowOver.cart_isCartesianOfDegree (𝟙 B) _).isPush.bij π (𝟙 B ≫ π) rfl 0 0 (add_zero 0) L₀).1
      (H0.trans (DerivedArrowOver.comp_zero _ _ _).symm)
  have X0 : (lo h (DerivedArrowOver.id ((derivedRestrictScalars₂ σ B).obj P'))).comp φ π 0 = 0 := by
    rw [heq, asc k₁ ((homRestrictScalars (σ := σ) (lo h (DerivedArrowOver.id P'))).comp k₂ (𝟙 B) 0) φ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
      asc (homRestrictScalars (σ := σ) (lo h (DerivedArrowOver.id P'))) k₂ φ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), ← he,
      ← asc (homRestrictScalars (σ := σ) (lo h (DerivedArrowOver.id P'))) (homRestrictScalars (σ := σ) ψ₀) e (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
      ← restrictScalarsHom_comp, Z0, restrictScalarsHom_zero]
    simp
  rw [X0]
  simp

end RestrictScalarsAcyclic
namespace RestrictScalarsAcyclic
open DerivedRestrictScalars PushforwardRestrictScalars DerivedRestrictScalarsPullback DerivedRestrictScalarsPullback RestrictScalarsPushforward RestrictScalarsAcyclic ArrowVanishingMonotone

def oneIso {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (σ : Λ →+* Λ') (G : SmallScheme₂) :
    (derivedRestrictScalars₂ σ G).obj (done Λ' G) ≅ cN ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) G :=
  ((restrictScalarsSheaf σ G).mapDerivedCategorySingleFunctor 0).app _ ≪≫ (singleTerm₂ Λ G).mapIso ((constRestrictScalarsIso σ G).app (ModuleCat.of Λ' Λ'))

end RestrictScalarsAcyclic
open RestrictScalarsAcyclic DerivedRestrictScalars PushforwardRestrictScalars DerivedRestrictScalarsPullback DerivedRestrictScalarsPullback RestrictScalarsPushforward RestrictScalarsAcyclic ArrowVanishingMonotone in
theorem coefficientChangeAlongSurjection_of_pushR (Λ : Type) [CommRing Λ]
    (hP : ∀ (Λ' : Type) [CommRing Λ'] (σ : Λ →+* Λ'), Function.Surjective σ → RestrictScalarsCommutesWithPush σ) : CoefficientChangeAlongSurjection Λ := by
  intro Λ' _ σ hσ
  refine ⟨fun B X π h => properBaseChange_of_restrictScalars (hP Λ' σ hσ) π h, ?_⟩
  intro G B X g π W T₁ T₂ _ _ _ _ H K' φ hφ
  have hd : Bdd (done Λ' G) := ⟨0, inferInstance⟩
  obtain ⟨P', φ', hφ'⟩ := push_ex g hd
  have hb : Bdd P' := hφ'.bdd hd
  have HF := arrowVanishes_restrictScalars (hP Λ' σ hσ) π P' hb W T₁ T₂ (H φ' hφ')
  let c : DerivedArrowOver (𝟙 G) 0 (cN ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) G)
      ((derivedRestrictScalars₂ σ G).obj (done Λ' G)) := DerivedArrowOver.ofD₀ (oneIso σ G).hom
  have hc : c.IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance
  have hpush : (c.comp (homRestrictScalars (σ := σ) φ') g 0).IsPush :=
    hc.isPush.comp (hP Λ' σ hσ g _ _ φ' hd hφ') (Category.id_comp g) (add_zero 0)
  obtain ⟨e, he, -⟩ := push_unique hφ hpush
  exact arrowVanishesOn_of_isCartesian (𝟙 B) π e W T₁ T₂ he (derivedRestrictScalars₂_bdd hb) HF
namespace RestrictScalarsAcyclic
open DerivedRestrictScalars PushforwardRestrictScalars DerivedRestrictScalarsPullback DerivedRestrictScalarsPullback ArrowVanishingMonotone
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']

def RestrictScalarsPreservesCohomologyIso (σ : Λ →+* Λ') : Prop := ∀ ⦃X Y : SmallScheme₂⦄ (f : X ⟶ Y) (n : ℤ) (K : D Λ' X) (L : D Λ' Y) (ψ : DerivedArrowOver f n K L),
  Bdd K → Bdd L → ψ.Acyc → (homRestrictScalars (σ := σ) ψ).Acyc

theorem restrictScalars_pushforward_of_preservesCohomologyIso {σ : Λ →+* Λ'} (hA : RestrictScalarsPreservesCohomologyIso σ) : RestrictScalarsCommutesWithPush σ := by
  intro X Y f K L φ hK hφ
  have hL : Bdd L := hφ.bdd hK
  refine DerivedArrowOver.isPush_of_etale (homRestrictScalars (σ := σ) φ) (derivedRestrictScalars₂_bdd hK) (derivedRestrictScalars₂_bdd hL) ?_
  intro S' X' g _ _ p' g' K'' L'' φ' ψ χ hbc
  have sq := hbc.sq
  obtain ⟨φ₀, hφ₀⟩ := (DerivedArrowOver.cart_isCartesianOfDegree g L).ex_c3 (e := p') (ef := g' ≫ f) sq.w.symm (add_zero 0)
    ((DerivedArrowOver.cartesianArrow g' K).comp φ (g' ≫ f) 0)
  have hbc0 : IsBC φ₀ φ (DerivedArrowOver.cartesianArrow g' K) (DerivedArrowOver.cartesianArrow g L) := ⟨sq, DerivedArrowOver.cart_isCartesianOfDegree _ _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hφ₀⟩
  have hp0 : φ₀.IsPush := baseChangeAlong_etale f g φ₀ φ _ _ hbc0 hK hφ
  have hA0 : (homRestrictScalars (σ := σ) φ₀).Acyc :=
    hA _ _ _ _ φ₀ ((DerivedArrowOver.cart_isCartesianOfDegree g' K).bdd hK) ((DerivedArrowOver.cart_isCartesianOfDegree g L).bdd hL) hp0.acyc
  have hc₁ := rsHm_isCartesian (σ := σ) (DerivedArrowOver.cart_isCartesianOfDegree g' K)
  have hc₂ := rsHm_isCartesian (σ := σ) (DerivedArrowOver.cart_isCartesianOfDegree g L)
  obtain ⟨a₁, ha₁⟩ := hc₁.ex_c3 (e := 𝟙 X') (ef := g') (Category.id_comp _) (add_zero 0) ψ
  obtain ⟨a₂, ha₂⟩ := hc₂.ex_c3 (e := 𝟙 S') (ef := g) (Category.id_comp _) (add_zero 0) χ
  have hb₁ : a₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) (ha₁ ▸ hbc.c₁) hc₁
  have hb₂ : a₂.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) (ha₂ ▸ hbc.c₂) hc₂
  have E : (φ'.comp a₂ p' 0).comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g L)) (g' ≫ f) 0 sq.w.symm =
      (a₁.comp (homRestrictScalars (σ := σ) φ₀) p' 0).comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g L)) (g' ≫ f) 0 sq.w.symm := by
    calc (φ'.comp a₂ p' 0).comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g L)) (g' ≫ f) 0 sq.w.symm
        = φ'.comp (a₂.comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g L)) g 0) (g' ≫ f) 0 sq.w.symm :=
          asc φ' a₂ _ (Category.comp_id p') (Category.id_comp g) sq.w.symm sq.w.symm
      _ = φ'.comp χ (g' ≫ f) 0 sq.w.symm := by rw [ha₂]
      _ = ψ.comp (homRestrictScalars (σ := σ) φ) (g' ≫ f) 0 := hbc.w
      _ = (a₁.comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g' K)) g' 0).comp (homRestrictScalars (σ := σ) φ) (g' ≫ f) 0 := by rw [ha₁]
      _ = a₁.comp ((homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g' K)).comp (homRestrictScalars (σ := σ) φ) (g' ≫ f) 0) (g' ≫ f) 0 :=
          asc a₁ _ _ (Category.id_comp g') rfl rfl (Category.id_comp _)
      _ = a₁.comp (homRestrictScalars (σ := σ) ((DerivedArrowOver.cartesianArrow g' K).comp φ (g' ≫ f) 0)) (g' ≫ f) 0 := by rw [restrictScalarsHom_comp]
      _ = a₁.comp (homRestrictScalars (σ := σ) (φ₀.comp (DerivedArrowOver.cartesianArrow g L) (g' ≫ f) 0 sq.w.symm)) (g' ≫ f) 0 := by rw [hφ₀]
      _ = a₁.comp ((homRestrictScalars (σ := σ) φ₀).comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g L)) (g' ≫ f) 0 sq.w.symm) (g' ≫ f) 0 := by
          rw [restrictScalarsHom_comp]
      _ = (a₁.comp (homRestrictScalars (σ := σ) φ₀) p' 0).comp (homRestrictScalars (σ := σ) (DerivedArrowOver.cartesianArrow g L)) (g' ≫ f) 0 sq.w.symm :=
          (asc a₁ _ _ (Category.id_comp p') sq.w.symm sq.w.symm (Category.id_comp _)).symm
  have E2 := hc₂.inj_c3 sq.w.symm (add_zero 0) E
  have h3 : (φ'.comp a₂ p' 0).Acyc := by
    rw [E2]; exact (acyc_of_isCartesianOfDegree hb₁).comp hA0 (Category.id_comp p') (zero_add 0)
  exact DerivedArrowOver.Acyc.of_comp_right (Category.comp_id p') (add_zero 0) h3 (acyc_of_isCartesianOfDegree hb₂)

end RestrictScalarsAcyclic
open RestrictScalarsAcyclic in
theorem coefficientChangeAlongSurjection_of_acycR (Λ : Type) [CommRing Λ]
    (hA : ∀ (Λ' : Type) [CommRing Λ'] (σ : Λ →+* Λ'), Function.Surjective σ → RestrictScalarsPreservesCohomologyIso σ) : CoefficientChangeAlongSurjection Λ :=
  coefficientChangeAlongSurjection_of_pushR Λ fun Λ' _ σ hσ => restrictScalars_pushforward_of_preservesCohomologyIso (hA Λ' σ hσ)
namespace RestrictScalarsAcyclic
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']

def restrictScalarsUnitArrow (σ : Λ →+* Λ') (X : SmallScheme₂) : DerivedArrowOver (𝟙 X) 0 ((derivedRestrictScalars₂ σ X).obj (done Λ' X)) (done Λ X) :=
  DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (restrictScalarsUnit σ X) ≫ ((restrictScalarsSheaf σ X).mapDerivedCategorySingleFunctor 0).inv.app (one Λ' X))

def thetaR (σ : Λ →+* Λ') {X Y : SmallScheme₂} {f : X ⟶ Y} {k : ℤ} {K : D Λ' X} (x : DerivedArrowOver f k K (done Λ' Y)) :
    DerivedArrowOver f k ((derivedRestrictScalars₂ σ X).obj K) (done Λ Y) :=
  (homRestrictScalars (σ := σ) x).comp (restrictScalarsUnitArrow σ Y) f k (Category.comp_id f) (add_zero k)

def RelativeCohomologyScalarInvariance (σ : Λ →+* Λ') : Prop := ∀ ⦃X Y : SmallScheme₂⦄ (f : X ⟶ Y) (k : ℤ) (K : D Λ' X), Bdd K →
  Function.Bijective (thetaR σ (f := f) (k := k) (K := K))

theorem preservesCohomologyIso_of_relativeScalarInvariance {σ : Λ →+* Λ'} (h : RelativeCohomologyScalarInvariance σ) : RestrictScalarsPreservesCohomologyIso σ := by
  intro X Y f n K L ψ hK hL hψ
  rw [acyc_iff_bijective_comp] at hψ ⊢
  intro m k hk
  have comm : (fun c' : EtaleHypercohomology ((derivedRestrictScalars₂ σ Y).obj L) m => (homRestrictScalars (σ := σ) ψ).comp c' f k (by simp) hk) ∘
      (thetaR σ (f := 𝟙 Y) (k := m) (K := L)) =
      thetaR σ (f := f) (k := k) (K := K) ∘ (fun c : EtaleHypercohomology L m => ψ.comp c f k (by simp) hk) := by
    funext c
    simp only [Function.comp, thetaR]
    rw [restrictScalarsHom_comp, DerivedArrowOver.comp_assoc (homRestrictScalars (σ := σ) ψ) (homRestrictScalars (σ := σ) c) (restrictScalarsUnitArrow σ Y) (Category.comp_id f)
      (Category.comp_id (𝟙 Y)) (Category.comp_id f) hk (add_zero m) (add_zero k)]
  exact (Function.Bijective.of_comp_iff _ (h (𝟙 Y) m L hL)).1 (comm ▸ (h f k K hK).comp (hψ m k hk))

theorem cohomology_restrictScalars_of_rel {σ : Λ →+* Λ'} (h : RelativeCohomologyScalarInvariance σ) : PushforwardRestrictScalars.RestrictScalarsPreservesVanishing σ := by
  intro X K hK b hs
  obtain ⟨_, hsurj⟩ := h (𝟙 X) b K hK
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := hsurj x
  obtain ⟨y', rfl⟩ := hsurj y
  rw [Subsingleton.elim x' y']

end RestrictScalarsAcyclic
open RestrictScalarsAcyclic RestrictScalarsAcyclic in
theorem coefficientChangeAlongSurjection_of_relR (Λ : Type) [CommRing Λ]
    (hR : ∀ (Λ' : Type) [CommRing Λ'] (σ : Λ →+* Λ'), Function.Surjective σ → RelativeCohomologyScalarInvariance σ) : CoefficientChangeAlongSurjection Λ :=
  coefficientChangeAlongSurjection_of_acycR Λ fun Λ' _ σ hσ => preservesCohomologyIso_of_relativeScalarInvariance (hR Λ' σ hσ)
open RestrictScalarsAcyclic RestrictScalarsAcyclic ZModPrimePowerCoefficients in
theorem derivedCoefficientChange_of_rel (hR : ∀ (p k : ℕ) (hk : 0 < k), RelativeCohomologyScalarInvariance (zmodPrimePowReduction p k hk)) : DerivedCoefficientChange :=
  derivedCoefficientChange_of (fun p k hk => restrictScalars_pushforward_of_preservesCohomologyIso (preservesCohomologyIso_of_relativeScalarInvariance (hR p k hk))) (fun p k hk => cohomology_restrictScalars_of_rel (hR p k hk))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictScalarsRelativeReduction
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
def CohomologyScalarInvariance (σ : Λ →+* Λ') : Prop := ∀ ⦃X : SmallScheme₂⦄ (k : ℤ) (K : D Λ' X), Bdd K →
  Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := K))
def UnitCompatibleConstantArrows (σ : Λ →+* Λ') : Prop := ∀ ⦃X Y : SmallScheme₂⦄ (f : X ⟶ Y),
  (homRestrictScalars (σ := σ) (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ' X) (done Λ' Y))).comp (restrictScalarsUnitArrow σ Y) f 0 =
    (restrictScalarsUnitArrow σ X).comp (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) (done Λ Y)) f 0
theorem relativeScalarInvariance_of_cohomologyScalarInvariance {σ : Λ →+* Λ'} (hU : UnitCompatibleConstantArrows σ) (h1 : CohomologyScalarInvariance σ) : RelativeCohomologyScalarInvariance σ := by
  intro X Y f k K hK
  have B1 := (DerivedArrowOver.cst_isCartesianOfDegree (f := f) (ModuleCat.of Λ' Λ')).bij (𝟙 X) f (Category.id_comp f) k k (add_zero k) K
  have B2 := (DerivedArrowOver.cst_isCartesianOfDegree (f := f) (ModuleCat.of Λ Λ)).bij (𝟙 X) f (Category.id_comp f) k k (add_zero k)
    ((derivedRestrictScalars₂ σ X).obj K)
  have comm : thetaR σ (f := f) (k := k) (K := K) ∘
      (fun c : DerivedArrowOver (𝟙 X) k K (done Λ' X) => c.comp (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ' X) (done Λ' Y)) f k) =
      (fun d : DerivedArrowOver (𝟙 X) k ((derivedRestrictScalars₂ σ X).obj K) (done Λ X) => d.comp (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) (done Λ Y)) f k) ∘
        thetaR σ (f := 𝟙 X) (k := k) (K := K) := by
    funext c
    simp only [Function.comp_apply, thetaR]
    rw [restrictScalarsHom_comp, DerivedArrowOver.comp_assoc (homRestrictScalars (σ := σ) c) (homRestrictScalars (σ := σ) (DerivedArrowOver.u f)) (restrictScalarsUnitArrow σ Y) (Category.id_comp f)
      (Category.comp_id f) (Category.comp_id f) (add_zero k) (add_zero 0) (add_zero k), hU f,
      ← DerivedArrowOver.comp_assoc (homRestrictScalars (σ := σ) c) (restrictScalarsUnitArrow σ X) (DerivedArrowOver.u f) (Category.comp_id _) (Category.id_comp f)
      (Category.id_comp f) (add_zero k) (add_zero 0) (add_zero k)]
  exact (Function.Bijective.of_comp_iff _ B1).1 (comm ▸ B2.comp (h1 k K hK))
end RestrictScalarsRelativeReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictScalarsComparisonAdditive
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X Y : SmallScheme₂}
theorem restrictScalarsHom_add {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (a b : DerivedArrowOver f n K L) :
    homRestrictScalars (σ := σ) (a + b) = homRestrictScalars a + homRestrictScalars b := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [restrictScalarsHom_hom, DerivedArrowOver.derivedArrowOver_add_hom, DerivedArrowOver.derivedArrowOver_add_hom, restrictScalarsHom_hom, restrictScalarsHom_hom]
  simp [ShiftedHom.map, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
theorem theta_add {K : D Λ' X} {k : ℤ} (a b : DerivedArrowOver (𝟙 X) k K (done Λ' X)) :
    thetaR σ (a + b) = thetaR σ a + thetaR σ b := by
  simp only [thetaR, restrictScalarsHom_add, DerivedArrowOver.add_comp]
theorem theta_sub {K : D Λ' X} {k : ℤ} (a b : DerivedArrowOver (𝟙 X) k K (done Λ' X)) :
    thetaR σ (a - b) = thetaR σ a - thetaR σ b := by
  rw [eq_sub_iff_add_eq, ← theta_add, sub_add_cancel]
theorem theta_zero {K : D Λ' X} {k : ℤ} : thetaR σ (0 : DerivedArrowOver (𝟙 X) k K (done Λ' X)) = 0 := by
  simp only [thetaR, restrictScalarsHom_zero, DerivedArrowOver.zero_comp]
theorem theta_comp {K L : D Λ' X} {n m k : ℤ} (a : DerivedArrowOver (𝟙 X) n K L) (x : DerivedArrowOver (𝟙 X) m L (done Λ' X)) (hk : n + m = k) :
    thetaR σ (a.comp x (𝟙 X) k (Category.comp_id _) hk) =
      (homRestrictScalars (σ := σ) a).comp (thetaR σ x) (𝟙 X) k (Category.comp_id _) hk := by
  simp only [thetaR]
  rw [restrictScalarsHom_comp, DerivedArrowOver.comp_assoc (homRestrictScalars (σ := σ) a) (homRestrictScalars (σ := σ) x) (restrictScalarsUnitArrow σ X) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) hk (add_zero m) (by omega)]
end RestrictScalarsComparisonAdditive
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ComparisonFiveLemma
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic RestrictScalarsComparisonAdditive
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X : SmallScheme₂}
theorem comp_sub {Λ₀ : Type} [CommRing Λ₀] {K L M : D Λ₀ X} {n m k : ℤ} (φ : DerivedArrowOver (𝟙 X) n K L) (a b : DerivedArrowOver (𝟙 X) m L M)
    (hk : n + m = k) : φ.comp (a - b) (𝟙 X) k (Category.comp_id _) hk =
      φ.comp a (𝟙 X) k (Category.comp_id _) hk - φ.comp b (𝟙 X) k (Category.comp_id _) hk := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.comp_add, sub_add_cancel]
theorem five {K₁ K₂ K₃ : D Λ' X} (T : Tri K₁ K₂ K₃)
    (T' : Tri ((derivedRestrictScalars₂ σ X).obj K₁) ((derivedRestrictScalars₂ σ X).obj K₂) ((derivedRestrictScalars₂ σ X).obj K₃)) (ha : T'.a = homRestrictScalars T.a)
    (hb : T'.b = homRestrictScalars T.b) (hc : T'.c = homRestrictScalars T.c)
    (h1 : ∀ k, Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := K₁)))
    (h3 : ∀ k, Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := K₃))) (k : ℤ) :
    Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := K₂)) := by
  have cA : ∀ {k : ℤ} (x : DerivedArrowOver (𝟙 X) k K₁ (done Λ' X)),
      thetaR σ (T.a.comp x (𝟙 X) k) = T'.a.comp (thetaR σ x) (𝟙 X) k := fun x => by
    rw [ha]; exact theta_comp T.a x (zero_add _)
  have cB : ∀ {k : ℤ} (x : DerivedArrowOver (𝟙 X) k K₂ (done Λ' X)),
      thetaR σ (T.b.comp x (𝟙 X) k) = T'.b.comp (thetaR σ x) (𝟙 X) k := fun x => by
    rw [hb]; exact theta_comp T.b x (zero_add _)
  have cC : ∀ {k j : ℤ} (hj : 1 + k = j) (x : DerivedArrowOver (𝟙 X) k K₃ (done Λ' X)),
      thetaR σ (T.c.comp x (𝟙 X) j (Category.comp_id _) hj) =
        T'.c.comp (thetaR σ x) (𝟙 X) j (Category.comp_id _) hj := fun hj x => by
    rw [hc]; exact theta_comp T.c x hj
  constructor
  · intro y₁ y₂ hy
    rw [← sub_eq_zero]
    have hθ : thetaR σ (y₁ - y₂) = 0 := by rw [theta_sub]; exact sub_eq_zero.2 hy
    have hβ : T.b.comp (y₁ - y₂) (𝟙 X) k = 0 := (h3 k).1 (by rw [cB, hθ, DerivedArrowOver.comp_zero, theta_zero])
    obtain ⟨x, hx⟩ := T.ex₂ k _ (y₁ - y₂) hβ
    have hα' : T'.a.comp (thetaR σ x) (𝟙 X) k = 0 := by rw [← cA, hx, hθ]
    obtain ⟨z', hz'⟩ := T'.ex₁ (k - 1) k (by omega) _ (thetaR σ x) hα'
    obtain ⟨z, rfl⟩ := (h3 (k - 1)).2 z'
    have hzx : T.c.comp z (𝟙 X) k (Category.comp_id _) (by omega) = x := (h1 k).1 (by rw [cC (by omega)]; exact hz')
    rw [← hx, ← hzx, ← DerivedArrowOver.comp_assoc T.a T.c z (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (zero_add 1) (by omega) (by omega), T.a_c, DerivedArrowOver.zero_comp]
  · intro y'
    obtain ⟨z, hz⟩ := (h3 k).2 (T'.b.comp y' (𝟙 X) k)
    have hγ : T.c.comp z (𝟙 X) (1 + k) (Category.comp_id _) rfl = 0 := (h1 (1 + k)).1 (by
      rw [cC rfl, hz, ← DerivedArrowOver.comp_assoc T'.c T'.b y' (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
        (add_zero 1) (zero_add k) rfl, T'.c_b, DerivedArrowOver.zero_comp, theta_zero])
    obtain ⟨y₀, hy₀⟩ := T.ex₃ k (1 + k) rfl _ z hγ
    have hβ' : T'.b.comp (y' - thetaR σ y₀) (𝟙 X) k = 0 := by
      rw [comp_sub, ← cB, hy₀, hz, sub_self]
    obtain ⟨x', hx'⟩ := T'.ex₂ k _ (y' - thetaR σ y₀) hβ'
    obtain ⟨x, rfl⟩ := (h1 k).2 x'
    refine ⟨y₀ + T.a.comp x (𝟙 X) k, ?_⟩
    rw [theta_add, cA, hx', add_sub_cancel]
end ComparisonFiveLemma
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic RestrictScalarsRelativeReduction RestrictScalarsComparisonAdditive ComparisonFiveLemma
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
def RestrictScalarsPreservesTriangles (σ : Λ →+* Λ') : Prop := ∀ ⦃X : SmallScheme₂⦄ ⦃K₁ K₂ K₃ : D Λ' X⦄ (T : Tri K₁ K₂ K₃),
  ∃ T' : Tri ((derivedRestrictScalars₂ σ X).obj K₁) ((derivedRestrictScalars₂ σ X).obj K₂) ((derivedRestrictScalars₂ σ X).obj K₃),
    T'.a = homRestrictScalars T.a ∧ T'.b = homRestrictScalars T.b ∧ T'.c = homRestrictScalars T.c
def SheafRestrictScalarsComparison (σ : Λ →+* Λ') : Prop := ∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ' X) (k : ℤ),
  Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := (singleTerm₂ Λ' X).obj F))
namespace RestrictScalarsComparisonIso
variable {σ : Λ →+* Λ'} {X : SmallScheme₂}
theorem derivedRestrictScalars₂_isGE (K : D Λ' X) (a : ℤ) [K.IsGE a] : ((derivedRestrictScalars₂ σ X).obj K).IsGE a :=
  (isGE_map_iff_3a (restrictScalarsSheaf σ X) K a).2 fun n hn => (restrictScalarsSheaf σ X).map_isZero (K.isZero_of_isGE a n hn)
theorem theta_iso {K L : D Λ' X} (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L) (ha : a.IsCartesianOfDegree) (k j : ℤ) (hk : n + k = j) :
    Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := L)) ↔
      Function.Bijective (thetaR σ (f := 𝟙 X) (k := j) (K := K)) := by
  have A := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha).bij (𝟙 X) (𝟙 X) (Category.comp_id _) k j hk (done Λ' X)
  have B := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (rsHm_isCartesian (σ := σ) ha)).bij (𝟙 X) (𝟙 X) (Category.comp_id _) k j hk
    (done Λ X)
  have comm : thetaR σ (f := 𝟙 X) (k := j) (K := K) ∘ (fun x => a.comp x (𝟙 X) j (Category.comp_id _) hk) =
      (fun y => (homRestrictScalars (σ := σ) a).comp y (𝟙 X) j (Category.comp_id _) hk) ∘ thetaR σ (f := 𝟙 X) (k := k) (K := L) := by
    funext x
    exact theta_comp a x hk
  constructor
  · intro h
    exact (Function.Bijective.of_comp_iff _ A).1 (comm ▸ B.comp h)
  · intro h
    exact (Function.Bijective.of_comp_iff' B _).1 (comm ▸ h.comp A)
theorem cohomologyScalarInvariance_of_triangles (hT : RestrictScalarsPreservesTriangles σ) (hS : SheafRestrictScalarsComparison σ) : CohomologyScalarInvariance σ := by
  intro X k K hK
  have hb : ∀ (K : D Λ' X) (a b : ℤ) [K.IsGE a] [K.IsLE b], ∀ k, Function.Bijective
      (thetaR σ (f := 𝟙 X) (k := k) (K := K)) := by
    intro K a b _ _
    refine devissage_bounded (fun K => ∀ k, Function.Bijective (thetaR σ (f := 𝟙 X) (k := k) (K := K))) ?_ ?_
      (fun F k => hS F k) K a b
    · intro K L n a ha
      constructor
      · intro h k
        exact (theta_iso n a ha k (n + k) rfl).2 (h (n + k))
      · intro h j
        exact (theta_iso n a ha (j - n) j (by omega)).1 (h (j - n))
    · intro K₁ K₂ K₃ T h1 h3
      obtain ⟨T', ha, hb', hc⟩ := hT T
      exact five T T' ha hb' hc h1 h3
  obtain ⟨a, ha⟩ := hK
  obtain ⟨K₁, K₃, T, l1, g3, hg, -⟩ := exists_trunc K k
  have := hg a ha
  have h1 := hb K₁ a k k
  obtain ⟨T', ha', -, -⟩ := hT T
  have := derivedRestrictScalars₂_isGE (σ := σ) K₃ (k + 1)
  have A := T.bijective_HH_comp_of_isGE k
  have B := T'.bijective_HH_comp_of_isGE k
  have comm : thetaR σ (f := 𝟙 X) (k := k) (K := K) ∘ (fun c => T.a.comp c (𝟙 X) k) =
      (fun c => T'.a.comp c (𝟙 X) k) ∘ thetaR σ (f := 𝟙 X) (k := k) (K := K₁) := by
    funext c
    simp only [Function.comp_apply]
    rw [ha']
    exact theta_comp T.a c (zero_add k)
  exact (Function.Bijective.of_comp_iff _ A).1 (comm ▸ B.comp h1)
end RestrictScalarsComparisonIso
theorem relativeScalarInvariance_of_unit_triangles_sheaves {σ : Λ →+* Λ'} (hU : UnitCompatibleConstantArrows σ) (hT : RestrictScalarsPreservesTriangles σ) (hS : SheafRestrictScalarsComparison σ) : RelativeCohomologyScalarInvariance σ :=
  relativeScalarInvariance_of_cohomologyScalarInvariance hU (RestrictScalarsComparisonIso.cohomologyScalarInvariance_of_triangles hT hS)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory Abelian Pretriangulated
noncomputable section
namespace NearbyCycles
namespace RestrictScalarsSheafNaturality
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (σ : Λ →+* Λ') {X Y : SmallScheme₂}

theorem restrictScalarsArrow_id (L : D Λ' X) : homRestrictScalars (σ := σ) (DerivedArrowOver.id L) = DerivedArrowOver.id _ := by
  have c : (homRestrictScalars (σ := σ) (DerivedArrowOver.id L)).IsCartesianOfDegree := rsHm_isCartesian (DerivedArrowOver.id_isCartesianOfDegree L)
  refine (c.bij (𝟙 X) (𝟙 X) (Category.id_comp _) 0 0 (add_zero 0) _).1 ?_
  show (homRestrictScalars (σ := σ) (DerivedArrowOver.id L)).comp _ (𝟙 X) 0 = (DerivedArrowOver.id _).comp _ (𝟙 X) 0
  rw [← restrictScalarsHom_comp, DerivedArrowOver.id_comp, DerivedArrowOver.id_comp]

theorem coh (L : D Λ' X) : (restrictScalarsPullbackIso σ (𝟙 X)).hom.app L ≫ (derivedRestrictScalars₂ σ X).map ((derivedPullbackIdIso Λ' X).hom.app L) =
    (derivedPullbackIdIso Λ X).hom.app ((derivedRestrictScalars₂ σ X).obj L) := by
  have h := congrArg DerivedArrowOver.hom (restrictScalarsArrow_id σ L)
  rw [restrictScalarsHom_hom, DerivedArrowOver.id, DerivedArrowOver.id, DerivedArrowOver.ofD_degreeZero_hom, DerivedArrowOver.ofD_degreeZero_hom, ShiftedHom.map_mk₀, SH.left_mk0] at h
  simpa using (ShiftedHom.homEquiv (0 : ℤ) rfl).injective h

theorem restrictScalarsArrow_ofShiftedHom {K L : D Λ' X} {n : ℤ} (a : ShiftedHom L K n) : homRestrictScalars (σ := σ) (DerivedArrowOver.ofD a) = DerivedArrowOver.ofD (a.map (derivedRestrictScalars₂ σ X)) := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [restrictScalarsHom_hom, DerivedArrowOver.ofD_hom, DerivedArrowOver.ofD_hom, SH.map_left, ← Category.assoc, coh]

theorem restrictScalarsArrow_ofDerivedHom {K L : D Λ' X} (a : L ⟶ K) : homRestrictScalars (σ := σ) (DerivedArrowOver.ofD₀ a) = DerivedArrowOver.ofD₀ ((derivedRestrictScalars₂ σ X).map a) := by
  rw [DerivedArrowOver.ofD₀, restrictScalarsArrow_ofShiftedHom, ShiftedHom.map_mk₀, DerivedArrowOver.ofD₀]

theorem isDistinguished_restrictScalarsArrow {K₁ K₂ K₃ : D Λ' X} (T : Tri K₁ K₂ K₃) :
    IsDist (homRestrictScalars (σ := σ) T.a) (homRestrictScalars (σ := σ) T.b) (homRestrictScalars (σ := σ) T.c) := by
  obtain ⟨a, b, c, h, ha, hb, hc⟩ := T.dist
  exact ⟨_, _, _, (derivedRestrictScalars₂ σ X).map_distinguished _ h, by rw [ha, restrictScalarsArrow_ofDerivedHom]; rfl, by rw [hb, restrictScalarsArrow_ofDerivedHom]; rfl, by rw [hc, restrictScalarsArrow_ofShiftedHom]; rfl⟩

theorem sq_single (f : X ⟶ Y) (G : Sh Λ' Y) :
    (restrictScalarsPullbackIso σ f).hom.app ((singleTerm₂ Λ' Y).obj G) ≫ (derivedRestrictScalars₂ σ X).map (((pb Λ' f).mapDerivedCategorySingleFunctor 0).hom.app G) ≫
      ((restrictScalarsSheaf σ X).mapDerivedCategorySingleFunctor 0).hom.app _ =
    (derivedEtalePullback Λ f).map (((restrictScalarsSheaf σ Y).mapDerivedCategorySingleFunctor 0).hom.app G) ≫
      ((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.app _ ≫ (singleTerm₂ Λ X).map ((pullbackRestrictScalarsIso σ f).hom.app G) := by
  have a := dC_app_singleFunctor (pullbackRestrictScalarsIso σ f).hom G
  have b := dC_app_singleFunctor (𝟙 (pb Λ' f ⋙ restrictScalarsSheaf σ X)) G
  rw [derivedComparison_id_eq_derivedComp_hom, NatTrans.id_app] at b
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at b
  rw [restrictScalarsPullbackIso_hom, Category.assoc]
  erw [← b, Iso.inv_hom_id_app_assoc]
  exact a

set_option backward.isDefEq.respectTransparency false in
theorem one_sq (c : X ⟶ Y) : (pb Λ c).map (restrictScalarsUnit σ Y) ≫ (pullbackRestrictScalarsIso σ c).hom.app (one Λ' Y) ≫
    (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' c).hom.app _) = (constantSheafPullbackIso Λ c).hom.app _ ≫ restrictScalarsUnit σ X := by
  refine (Iso.cancel_iso_hom_right _ _ ((constRestrictScalarsIso σ X).app (ModuleCat.of Λ' Λ'))).1 ?_
  rw [Iso.app_hom, Category.assoc, Category.assoc, ← pullbackRestrictScalarsIso_cst, restrictScalarsUnit, restrictScalarsUnit,
    ← Functor.map_comp_assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app]
  erw [Category.comp_id, Category.comp_id]
  exact (constantSheafPullbackIso Λ c).hom.naturality _

theorem key {C E F : Type*} [Category C] [Category E] [Category F] (P : E ⥤ C) (R : F ⥤ C) {a b c : E} {d e g : F}
    {h i j k l : C} (r : a ⟶ b) (v : b ⟶ c) (v' : c ⟶ b) (δ : P.obj c ⟶ R.obj d) (x : d ⟶ e) (y : e ⟶ g) (w : R.obj e ⟶ h)
    (w₂ : R.obj g ⟶ i) (w₂' : i ⟶ R.obj g) (p : P.obj b ⟶ j) (q : j ⟶ h) (z : h ⟶ i) (p₀ : P.obj a ⟶ k) (r' : k ⟶ j)
    (u : k ⟶ l) (u' : l ⟶ i) (s : δ ≫ R.map x ≫ w = P.map v' ≫ p ≫ q) (n : R.map y ≫ w₂ = w ≫ z)
    (m : P.map r ≫ p = p₀ ≫ r') (o : r' ≫ q ≫ z = u ≫ u') (e₁ : v ≫ v' = 𝟙 _) (e₂ : w₂ ≫ w₂' = 𝟙 _) :
    P.map (r ≫ v) ≫ δ ≫ R.map (x ≫ y) = (p₀ ≫ u) ≫ u' ≫ w₂' := by
  rw [← Category.comp_id (R.map (x ≫ y)), ← e₂, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% n, reassoc_of% s, ← Functor.map_comp_assoc P v, e₁, P.map_id, Category.id_comp, reassoc_of% m, reassoc_of% o]

set_option backward.isDefEq.respectTransparency false in
theorem restrictScalars_unit_comm_constantArrow (f : X ⟶ Y) : (homRestrictScalars (σ := σ) (DerivedArrowOver.u f)).comp (restrictScalarsUnitArrow σ Y) f 0 = (restrictScalarsUnitArrow σ X).comp (DerivedArrowOver.u f) f 0 := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [restrictScalarsUnitArrow, restrictScalarsUnitArrow, DerivedArrowOver.ofD₀, DerivedArrowOver.ofD₀, DerivedArrowOver.comp_ofD_hom _ _ (add_zero 0), DerivedArrowOver.ofD_comp_hom _ _ (add_zero 0), restrictScalarsHom_hom, DerivedArrowOver.u, DerivedArrowOver.u,
    DerivedArrowOver.cst, DerivedArrowOver.cst, DerivedArrowOver.ofSh_hom, DerivedArrowOver.ofSh_hom, ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, SH.left_mk0,
    ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  congr 1
  have n : (derivedRestrictScalars₂ σ X).map ((singleTerm₂ Λ' X).map (show (pb Λ' f).obj (one Λ' Y) ⟶ one Λ' X from (constantSheafPullbackIso Λ' f).hom.app _)) ≫ _ = _ :=
    ((restrictScalarsSheaf σ X).mapDerivedCategorySingleFunctor 0).hom.naturality _
  have m : (derivedEtalePullback Λ f).map ((singleTerm₂ Λ Y).map (restrictScalarsUnit σ Y)) ≫ _ = _ :=
    ((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.naturality (restrictScalarsUnit σ Y)
  have o := congrArg (singleTerm₂ Λ X).map (one_sq σ f)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at o
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sq_single σ f (one Λ' Y)) n m o (Iso.inv_hom_id_app _ _) (Iso.hom_inv_id_app _ _)

theorem sheaf_nat (F : Sh Λ' X) (n : ℕ) : Function.Bijective (thetaR σ (f := 𝟙 X) (k := n) (K := (singleTerm₂ Λ' X).obj F)) := by
  let κ : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj ((restrictScalarsSheaf σ X).obj F)) ((derivedRestrictScalars₂ σ X).obj ((singleTerm₂ Λ' X).obj F)) :=
    DerivedArrowOver.ofD₀ (((restrictScalarsSheaf σ X).mapDerivedCategorySingleFunctor 0).hom.app F)
  have cκ : κ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree κ).2 ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
  have b := cκ n n (zero_add _) (done Λ X)
  refine (Function.Bijective.of_comp_iff' b _).1 ((Function.Bijective.of_comp_iff _ (extEquiv (one Λ' X) F n).bijective).1 ?_)
  have e : ((fun ψ => κ.comp ψ (𝟙 X) n) ∘ thetaR σ (f := 𝟙 X) (k := n) (K := (singleTerm₂ Λ' X).obj F)) ∘ extEquiv (one Λ' X) F n =
      extEquiv (one Λ X) ((restrictScalarsSheaf σ X).obj F) n ∘ fun x : Ext (one Λ' X) F n =>
        (Ext.mk₀ (restrictScalarsUnit σ X)).comp (x.mapExactFunctor (restrictScalarsSheaf σ X)) (zero_add n) := by
    funext x
    simp only [Function.comp, thetaR, extEquiv_apply, restrictScalarsUnitArrow, κ, DerivedArrowOver.ofD₀, restrictScalarsArrow_ofShiftedHom]
    rw [DerivedArrowOver.ofD_comp _ _ (add_zero _), DerivedArrowOver.ofD_comp _ _ (zero_add _), Ext.comp_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom]
    congr 1
    simp [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map]
  rw [e]
  exact (extEquiv _ _ n).bijective.comp (bijective_ext_restrictScalars σ F n)
end RestrictScalarsSheafNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictScalarsTriangleSheaf
open DerivedRestrictScalars DerivedRestrictScalarsPullback RestrictScalarsAcyclic RestrictScalarsRelativeReduction RestrictScalarsSheafNaturality
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'}
theorem restrictScalarsPreservesTriangles₂ : RestrictScalarsPreservesTriangles σ := fun _ _ _ _ T => ⟨⟨_, _, _, isDistinguished_restrictScalarsArrow σ T⟩, rfl, rfl, rfl⟩
theorem shR : SheafRestrictScalarsComparison σ := by
  intro X F k
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact sheaf_nat σ F n
  · have h1 : ∀ x : DerivedArrowOver (𝟙 X) k ((singleTerm₂ Λ' X).obj F) (done Λ' X), x = 0 := fun x =>
      DerivedArrowOver.eq_zero_of_le x 0 0 (by omega)
    have h2 : ∀ y : DerivedArrowOver (𝟙 X) k ((derivedRestrictScalars₂ σ X).obj ((singleTerm₂ Λ' X).obj F)) (done Λ X), y = 0 := by
      intro y
      have := RestrictScalarsComparisonIso.derivedRestrictScalars₂_isGE (σ := σ) ((singleTerm₂ Λ' X).obj F) 0
      exact DerivedArrowOver.eq_zero_of_le y 0 0 (by omega)
    refine ⟨fun a b _ => (h1 a).trans (h1 b).symm, fun y => ⟨0, (h2 _).trans (h2 y).symm⟩⟩
end RestrictScalarsTriangleSheaf
theorem relativeCohomologyScalarInvariance₂ {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (σ : Λ →+* Λ') : RestrictScalarsAcyclic.RelativeCohomologyScalarInvariance σ :=
  relativeScalarInvariance_of_unit_triangles_sheaves (fun _ _ f => RestrictScalarsSheafNaturality.restrictScalars_unit_comm_constantArrow σ f) RestrictScalarsTriangleSheaf.restrictScalarsPreservesTriangles₂ RestrictScalarsTriangleSheaf.shR
theorem coefficientChangeAlongSurjection_holds (Λ : Type) [CommRing Λ] : CoefficientChangeAlongSurjection Λ := coefficientChangeAlongSurjection_of_relR Λ fun _ _ σ _ => relativeCohomologyScalarInvariance₂ σ
end NearbyCycles
end
end
