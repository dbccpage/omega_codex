import Gln.PCurvature.GrothendieckKatz.Cover.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

namespace Pullback

variable {X Y : Scheme.{0}} {n : ℕ}

open scoped Matrix.Module in
theorem sum_smul_bijective {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    {Z : Fin n → Fin n → R} (hZ : IsUnit (Matrix.of Z).det) :
    Function.Bijective fun (t : Fin n → M) j => ∑ i, Z i j • t i := by
  have h : Function.Bijective fun t : Fin n → M => (Matrix.of Z)ᵀ • t :=
    ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_transpose _ hZ)).smul_bijective
  exact h

section Sections

variable {M N : X.Modules} {U V W : X.Opens}

def res (h : V ≤ U) : Γ(M, U) →+ Γ(M, V) := (M.presheaf.map (homOfLE h).op).hom

theorem res_res (h : W ≤ V) (h' : V ≤ U) (m : Γ(M, U)) : res h (res h' m) = res (h.trans h') m :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE h').op (homOfLE h).op) m).symm

theorem res_smul (h : V ≤ U) (f : Γ(X, U)) (m : Γ(M, U)) :
    res h (f • m) = X.presheaf.map (homOfLE h).op f • res h m :=
  M.map_smul (homOfLE h) f m

theorem app_res (φ : M ⟶ N) (h : V ≤ U) (m : Γ(M, U)) : φ.app V (res h m) = res h (φ.app U m) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) m

theorem sum_app (φ : Fin n → (M ⟶ N)) (m : Γ(M, U)) :
    (∑ i, φ i).app U m = ∑ i, (φ i).app U m :=
  map_sum (AddMonoidHom.mk' (fun ψ : M ⟶ N => ψ.app U m) fun _ _ => rfl) φ Finset.univ

theorem eq_of_locally_eq {m m' : Γ(M, U)}
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (hV : V ≤ U), x ∈ V ∧ res hV m = res hV m') : m = m' :=
  TopCat.Presheaf.IsSheaf.section_ext M.isSheaf h

theorem exists_gluing {ι : Type} (U : ι → X.Opens) (hU : ∀ x, ∃ i, x ∈ U i) (t : ∀ i, Γ(M, U i))
    (ht : ∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (t i) = res inf_le_right (t j)) :
    ∃ g : Γ(M, ⊤), ∀ i, res le_top g = t i :=
  (TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ U ⊤ (fun _ => homOfLE le_top)
    (fun x _ => TopologicalSpace.Opens.mem_iSup.2 (hU x)) t ht).exists

def homMk (φ : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U))
    (hφ : ∀ (U V : X.Opens) (h : V ≤ U) m, φ V (res h m) = res h (φ U m)) : M ⟶ N :=
  SheafOfModules.Hom.mk <| PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (φ U.unop).toAddMonoidHom
      naturality := fun U V i => AddCommGrpCat.ext (hφ U.unop V.unop i.unop.le) }
    fun U => (φ U.unop).map_smul

def ofSection (t : Γ(M, ⊤)) : structureModule X ⟶ M :=
  homMk (fun U => LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) (res le_top t)) fun U V h => by
    have hres (f : Γ(X, U)) : X.presheaf.map (homOfLE h).op f • res (V := V) le_top t =
        res h (f • res (V := U) le_top t) := by
      rw [res_smul, res_res]
    exact hres

def linearForm (ℓ : M ⟶ structureModule X) (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(X, U) where
  toFun m := ℓ.app U m
  map_add' := (ℓ.app U).hom.map_add
  map_smul' := Scheme.Modules.Hom.app_smul ℓ

theorem linearForm_res (ℓ : M ⟶ structureModule X) (h : V ≤ U) (m : Γ(M, U)) :
    linearForm ℓ V (res h m) = X.presheaf.map (homOfLE h).op (linearForm ℓ U m) :=
  app_res ℓ h m

theorem isIso_lift_of_dual (ℓ : Fin n → (M ⟶ structureModule X)) (t : Fin n → Γ(M, ⊤))
    (hdual : ∀ i j, linearForm (ℓ j) ⊤ (t i) = if i = j then 1 else 0)
    (htotal : ∑ i, ℓ i ≫ ofSection (t i) = 𝟙 M) : IsIso (Pi.lift ℓ) := by
  have hcomp (i j) : ofSection (t i) ≫ ℓ j = if i = j then 𝟙 _ else 0 := by
    have happ (U : X.Opens) (f : Γ(X, U)) :
        linearForm (ℓ j) U (f • res (V := U) le_top (t i)) = if i = j then f else 0 := by
      rw [LinearMap.map_smul, linearForm_res, hdual]
      split_ifs <;> simp
    by_cases h : i = j <;> simp only [h, ↓reduceIte] at happ ⊢ <;>
      exact Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext (happ U)
  refine ⟨∑ i, Pi.π (fun _ => structureModule X) i ≫ ofSection (t i), ?_,
    Pi.hom_ext _ _ fun j => ?_⟩
  · simpa only [Preadditive.comp_sum, Pi.lift_comp_π_assoc] using htotal
  · simp [Preadditive.sum_comp, hcomp, comp_ite]

end Sections

variable {E : X.Modules} {π : Y ⟶ X} {U V : X.Opens}

variable (π) in
def pullbackSection : Γ(E, U) →+ Γ((Scheme.Modules.pullback π).obj E, π ⁻¹ᵁ U) :=
  (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app E) U).hom

theorem pullbackSection_smul (f : Γ(X, U)) (m : Γ(E, U)) :
    pullbackSection π (f • m) = π.app U f • pullbackSection π m :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app E) f m

theorem pullbackSection_res (h : V ≤ U) (m : Γ(E, U)) :
    pullbackSection π (res h m) = res (π.preimage_mono h) (pullbackSection π m) :=
  app_res ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app E) h m

theorem pullback_hom_ext {N : Y.Modules} {φ ψ : (Scheme.Modules.pullback π).obj E ⟶ N}
    (h : ∀ (U : X.Opens) (m : Γ(E, U)),
      φ.app (π ⁻¹ᵁ U) (pullbackSection π m) = ψ.app (π ⁻¹ᵁ U) (pullbackSection π m)) : φ = ψ :=
  ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E N).injective <|
    Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext (h U)

theorem evalPullback_eq (ℓ : (Scheme.Modules.pullback π).obj E ⟶ structureModule Y) (m : Γ(E, U)) :
    evalPullback ℓ U m = linearForm ℓ (π ⁻¹ᵁ U) (pullbackSection π m) := rfl

theorem evalPullback_res (ℓ : (Scheme.Modules.pullback π).obj E ⟶ structureModule Y) (h : V ≤ U)
    (m : Γ(E, U)) : evalPullback ℓ V (res h m) =
      Y.presheaf.map (homOfLE (π.preimage_mono h)).op (evalPullback ℓ U m) := by
  rw [evalPullback_eq, evalPullback_eq, pullbackSection_res, linearForm_res]

theorem exists_evalPullback_eq (s : ∀ U : X.Opens, Γ(E, U) →+ Γ(Y, π ⁻¹ᵁ U))
    (hsmul : ∀ (U : X.Opens) (f : Γ(X, U)) (m : Γ(E, U)), s U (f • m) = π.app U f * s U m)
    (hres : ∀ (U V : X.Opens) (h : V ≤ U) (m : Γ(E, U)),
      s V (res h m) = Y.presheaf.map (homOfLE (π.preimage_mono h)).op (s U m)) :
    ∃ ℓ : (Scheme.Modules.pullback π).obj E ⟶ structureModule Y,
      ∀ U m, evalPullback ℓ U m = s U m := by
  obtain ⟨ℓ, hℓ⟩ :=
    ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E (structureModule Y)).surjective
      (homMk (fun U => { toFun := s U, map_add' := (s U).map_add, map_smul' := hsmul U }) hres)
  exact ⟨ℓ, fun U m => congrArg (fun φ => Scheme.Modules.Hom.app φ U m) hℓ⟩

variable {ℓ : Fin n → ((Scheme.Modules.pullback π).obj E ⟶ structureModule Y)}

theorem isUnit_det_res {e : Fin n → Γ(E, U)}
    (hdet : IsUnit (Matrix.of fun i j => evalPullback (ℓ i) U (e j)).det) (h : V ≤ U) :
    IsUnit (Matrix.of fun i j => evalPullback (ℓ i) V (res h (e j))).det := by
  have hmap := hdet.map (Y.presheaf.map (homOfLE (π.preimage_mono h)).op).hom
  rw [RingHom.map_det] at hmap
  simp only [evalPullback_res]
  exact hmap

theorem exists_local_expansion {e : Fin n → Γ(E, U)} (he : IsFrame e)
    (hdet : IsUnit (Matrix.of fun i j => evalPullback (ℓ i) U (e j)).det) :
    ∃ t : Fin n → Γ((Scheme.Modules.pullback π).obj E, π ⁻¹ᵁ U),
      ∀ (V : X.Opens) (h : V ≤ U) (m : Γ(E, V)),
        ∑ i, evalPullback (ℓ i) V m • res (π.preimage_mono h) (t i) = pullbackSection π m := by
  obtain ⟨t, ht⟩ := (sum_smul_bijective Γ((Scheme.Modules.pullback π).obj E, π ⁻¹ᵁ U) hdet).2
    fun j => pullbackSection π (e j)
  refine ⟨t, fun V h m => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin n) Γ(X, V) Γ(E, V), ∀ j, b j = res h (e j) := he V h
  have hm := b.mem_span m
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨j, rfl⟩ := hm
    rw [hb, pullbackSection_res, ← congrFun ht j]
    simp only [map_sum, res_smul, evalPullback_res]
  | zero => simp only [evalPullback_eq, map_zero, zero_smul, Finset.sum_const_zero]
  | add m m' _ _ hm hm' =>
    rw [map_add, ← hm, ← hm']
    simp only [evalPullback_eq, map_add, add_smul, Finset.sum_add_distrib]
  | smul f m _ hm =>
    rw [pullbackSection_smul, ← hm]
    simp only [evalPullback_eq, pullbackSection_smul, LinearMap.map_smul, smul_eq_mul, mul_smul,
      Finset.smul_sum]

variable (hdet : ∀ x : X, ∃ (U : X.Opens) (e : Fin n → Γ(E, U)),
  x ∈ U ∧ IsFrame e ∧ IsUnit (Matrix.of fun i j => evalPullback (ℓ i) U (e j)).det)

include hdet

theorem exists_global_expansion :
    ∃ t : Fin n → Γ((Scheme.Modules.pullback π).obj E, ⊤), ∀ (U : X.Opens) (m : Γ(E, U)),
      ∑ i, evalPullback (ℓ i) U m • res (V := π ⁻¹ᵁ U) le_top (t i) = pullbackSection π m := by
  choose U e hU he hunit using hdet
  choose t ht using fun x => exists_local_expansion (he x) (hunit x)
  have hcompat (x x' : X) {V : X.Opens} (h : V ≤ U x) (h' : V ≤ U x') :
      (fun i => res (π.preimage_mono h) (t x i)) = fun i => res (π.preimage_mono h') (t x' i) :=
    (sum_smul_bijective _ (isUnit_det_res (hunit x) h)).1 <|
      funext fun j => (ht x V h _).trans (ht x' V h' _).symm
  choose g hg using fun i => exists_gluing (fun x => π ⁻¹ᵁ U x) (fun y => ⟨π y, hU (π y)⟩)
    (fun x => t x i) fun x x' => congrFun (hcompat x x' inf_le_left inf_le_right) i
  refine ⟨g, fun V m => eq_of_locally_eq fun y hy => ?_⟩
  have h : V ⊓ U (π y) ≤ V := inf_le_left
  refine ⟨_, π.preimage_mono h, ⟨hy, hU (π y)⟩, ?_⟩
  rw [← pullbackSection_res h, ← ht (π y) _ inf_le_right, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [res_smul, evalPullback_res, ← hg i (π y), res_res, res_res]

theorem dual_of_expansion {t : Fin n → Γ((Scheme.Modules.pullback π).obj E, ⊤)}
    (ht : ∀ (U : X.Opens) (m : Γ(E, U)),
      ∑ i, evalPullback (ℓ i) U m • res (V := π ⁻¹ᵁ U) le_top (t i) = pullbackSection π m)
    (i j : Fin n) : linearForm (ℓ j) ⊤ (t i) = if i = j then 1 else 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext Y.IsSheaf fun y _ => ?_
  obtain ⟨U, e, hU, -, hunit⟩ := hdet (π y)
  have hlocal : (fun i => linearForm (ℓ j) (π ⁻¹ᵁ U) (res le_top (t i))) =
      fun i => if i = j then 1 else 0 := by
    refine (sum_smul_bijective Γ(Y, π ⁻¹ᵁ U) hunit).1 (funext fun a => ?_)
    simpa [← evalPullback_eq] using congrArg (linearForm (ℓ j) (π ⁻¹ᵁ U)) (ht U (e a))
  refine ⟨π ⁻¹ᵁ U, le_top, hU, ?_⟩
  refine ((linearForm_res (ℓ j) le_top (t i)).symm.trans (congrFun hlocal i)).trans ?_
  split_ifs <;> simp

theorem isIso_lift : IsIso (Pi.lift ℓ) := by
  obtain ⟨t, ht⟩ := exists_global_expansion hdet
  refine isIso_lift_of_dual ℓ t (dual_of_expansion hdet ht) (pullback_hom_ext fun U m => ?_)
  rw [sum_app]
  exact ht U m

end Pullback

theorem exists_pullback_iso {X Y : Scheme.{0}} {E : X.Modules} (π : Y ⟶ X) {n : ℕ}
    (s : ∀ U : X.Opens, Γ(E, U) →+ Fin n → Γ(Y, π ⁻¹ᵁ U))
    (hsmul : ∀ (U : X.Opens) (f : Γ(X, U)) (m : Γ(E, U)) i, s U (f • m) i = π.app U f * s U m i)
    (hres : ∀ (U V : X.Opens) (h : V ≤ U) (m : Γ(E, U)) i,
      s V (E.presheaf.map (homOfLE h).op m) i =
        Y.presheaf.map (homOfLE (π.preimage_mono h)).op (s U m i))
    (hdet : ∀ x : X, ∃ (U : X.Opens) (e : Fin n → Γ(E, U)),
      x ∈ U ∧ IsFrame e ∧ IsUnit (Matrix.of fun i j => s U (e j) i).det) :
    ∃ φ : (Scheme.Modules.pullback π).obj E ≅ ∏ᶜ fun _ : Fin n => structureModule Y,
      ∀ U m i, evalPullback (φ.hom ≫ Pi.π _ i) U m = s U m i := by
  have hforms (i : Fin n) : ∃ ℓ : (Scheme.Modules.pullback π).obj E ⟶ structureModule Y,
      ∀ U m, evalPullback ℓ U m = s U m i :=
    Pullback.exists_evalPullback_eq (fun U => (Pi.evalAddMonoidHom _ i).comp (s U))
      (fun U f m => hsmul U f m i) fun U V h m => hres U V h m i
  choose ℓ hℓ using hforms
  have : IsIso (Pi.lift ℓ) := Pullback.isIso_lift (by simpa only [hℓ] using hdet)
  exact ⟨asIso (Pi.lift ℓ), fun U m i => by rw [asIso_hom, Pi.lift_comp_π, hℓ]⟩

end GrothendieckKatz
