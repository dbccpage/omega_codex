import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra MvPolynomial
open ShtukaTheory.Abelian (Same)
open VersalFamily (sp PP IsCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace RegularCoordsMorphism

theorem ext_pt {X Y : Scheme.{0}} {f g : X ⟶ Y} (i : Y ⟶ Spec (.of ℂ)) [IsSeparated i] [LocallyOfFiniteType i] [IsReduced X]
    (t : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType t] (hf : f ≫ i = t) (hg : g ≫ i = t)
    (h : ∀ x : Spec (.of ℂ) ⟶ X, x ≫ t = 𝟙 _ → x ≫ f = x ≫ g) : f = g := by
  subst hf
  refine ext_of_apply_eq i Set.univ isClosed_univ.isLocallyClosed dense_univ (fun x _ hx => ?_) hg.symm
  obtain ⟨o⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have e := congrArg (fun q => q o) (h _ (pointOfClosedPoint_comp (f ≫ i) x hx))
  simpa only [Scheme.Hom.comp_apply, pointOfClosedPoint_apply] using e

theorem coords_same {N : ℕ} {y : Spec (.of ℂ) ⟶ PP ℂ N} {P Q : Fin (N + 1) → ℂ} (h : IsCoords y P) (hs : Same P Q) :
    IsCoords y Q := by
  obtain ⟨i, ψ, h₁, h₂, h₃⟩ := h
  obtain ⟨-, c, rfl⟩ := hs
  have h₀ : c * Q i ≠ 0 := h₂.ne_zero
  refine ⟨i, ψ, h₁, (right_ne_zero_of_mul h₀).isUnit, fun j => mul_left_cancel₀ (left_ne_zero_of_mul h₀) ?_⟩
  have e : _ * (c * Q i) = c * Q j := h₃ j
  rw [← e]
  ring

theorem chart (hL : VersalFamily.LCoords) {N : ℕ} {W : Scheme.{0}} (w : W ⟶ Spec (.of ℂ)) (r : Fin (N + 1) → Γ(W, ⊤))
    (hr : ∃ i, IsUnit (r i)) : ∃ φ : W ⟶ PP ℂ N, φ ≫ ProjSpace.π ℂ N = w ∧ ∀ y : Spec (.of ℂ) ⟶ W,
      IsCoords (y ≫ φ) fun j => (Scheme.ΓSpecIso (.of ℂ)).hom (y.appTop (r j)) := by
  obtain ⟨-, h₂, h₃, -⟩ := hL ℂ Γ(W, ⊤) N
  obtain ⟨q, hq, hc⟩ := h₃ ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ w.appTop).hom r hr
  let q' : Spec Γ(W, ⊤) ⟶ PP ℂ N := q
  have hq' : q' ≫ ProjSpace.π ℂ N = Spec.map ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ w.appTop) := hq
  refine ⟨W.toSpecΓ ≫ q', ?_, fun y => ?_⟩
  · rw [Category.assoc, hq', Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · rw [← Category.assoc, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    exact h₂ ℂ (y.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom q r hc

theorem in_basicOpen {T : Scheme.{0}} {x : AppellHumbert₂.CPt T} {U : T.Opens} (hx : AppellHumbert₂.In x U) {a : Γ(T, U)} (ha : AppellHumbert₂.val x U a ≠ 0) :
    AppellHumbert₂.In x (T.basicOpen a) := by
  have h₁ : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom (x.appLE U ⊤ hx a)) := by
    rw [AppellHumbert₂.val, dite_eq_left hx] at ha
    exact ha.isUnit
  have h₂ : IsUnit (x.appLE U ⊤ hx a) := by
    have := h₁.map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    rwa [Iso.hom_inv_id_apply] at this
  have h₃ := Scheme.basicOpen_appLE x ⊤ U hx a
  rw [Scheme.basicOpen_of_isUnit _ h₂] at h₃
  exact h₃.le.trans inf_le_right

theorem near (hL : VersalFamily.LCoords) {N : ℕ} {T : Scheme.{0}} (t : T ⟶ Spec (.of ℂ)) (U : T.Opens) (r : Fin (N + 1) → Γ(T, U))
    (i : Fin (N + 1)) : ∃ φ : (T.basicOpen (r i) : Scheme) ⟶ PP ℂ N, φ ≫ ProjSpace.π ℂ N = (T.basicOpen (r i)).ι ≫ t ∧
      ∀ y : Spec (.of ℂ) ⟶ T.basicOpen (r i), AppellHumbert₂.In (y ≫ (T.basicOpen (r i)).ι) U ∧
        IsCoords (y ≫ φ) fun j => AppellHumbert₂.val (y ≫ (T.basicOpen (r i)).ι) U (r j) := by
  have hW : T.basicOpen (r i) ≤ U := T.basicOpen_le _
  have hu : IsUnit (T.presheaf.map (homOfLE hW).op (r i)) := T.toRingedSpace.isUnit_res_basicOpen (r i)
  generalize T.basicOpen (r i) = W at hW hu
  have h₁ : ⊤ ≤ W.ι ⁻¹ᵁ W := W.ι_preimage_self.ge
  have h₂ : ⊤ ≤ W.ι ⁻¹ᵁ U := fun p hp => hW (h₁ hp)
  obtain ⟨φ, hφ, hc⟩ := chart hL (W.ι ≫ t) (fun j => W.ι.appLE U ⊤ h₂ (r j)) ⟨i, by
    have := hu.map (W.ι.appLE W ⊤ h₁).hom
    rwa [← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at this⟩
  refine ⟨φ, hφ, fun y => ?_⟩
  have hy : AppellHumbert₂.In (y ≫ W.ι) U := fun p _ => h₂ (x := y p) trivial
  refine ⟨hy, ?_⟩
  have e : W.ι.appLE U ⊤ h₂ ≫ y.appTop = (y ≫ W.ι).appLE U ⊤ hy := by
    rw [← Scheme.Hom.appLE_comp_appLE y W.ι U ⊤ ⊤ h₂ le_top]
    congr 1
  have e' : (fun j => AppellHumbert₂.val (y ≫ W.ι) U (r j)) =
      fun j => (Scheme.ΓSpecIso (.of ℂ)).hom (y.appTop (W.ι.appLE U ⊤ h₂ (r j))) := by
    funext j
    rw [AppellHumbert₂.val, dite_eq_left hy, ← e, CommRingCat.comp_apply]
  rw [e']
  exact hc y

end RegularCoordsMorphism

open RegularCoordsMorphism in
theorem sMor : VersalFamily.LCoords → RegularCoordinatesMorphism := by
  intro hL N T t s hred hft h
  have key : ∀ x : SchemeHomOver (𝟙 _) t, ∃ (W : T.Opens) (φ : (W : Scheme) ⟶ PP ℂ N), AppellHumbert₂.In x.1 W ∧
      φ ≫ ProjSpace.π ℂ N = W.ι ≫ t ∧ ∀ (y : Spec (.of ℂ) ⟶ W) (z : SchemeHomOver (𝟙 _) t), y ≫ W.ι = z.1 →
        IsCoords (y ≫ φ) (s z) := by
    intro x
    obtain ⟨U, r, hx, hs⟩ := h x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hs x hx).1
    obtain ⟨φ, hφ, hc⟩ := near hL t U r i
    refine ⟨_, φ, in_basicOpen hx hi, hφ, fun y z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := hc y
    rw [hz] at h₁ h₂
    exact coords_same h₂ (hs z h₁)
  choose W φ hx hφ hc using key
  have hcov : TopologicalSpace.IsOpenCover W := by
    have : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace t
    refine eq_top_iff.mpr fun p _ => by_contra fun hp => ?_
    obtain ⟨q, hq, hq'⟩ := nonempty_inter_closedPoints (Z := ((iSup W : T.Opens) : Set T)ᶜ) ⟨p, hp⟩
      (iSup W : T.Opens).isOpen.isClosed_compl.isLocallyClosed
    replace hq' : IsClosed {q} := hq'
    obtain ⟨o⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
    refine hq (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, pointOfClosedPoint_comp t q hq'⟩, ?_⟩)
    have e : pointOfClosedPoint t q hq' o ∈ W ⟨_, pointOfClosedPoint_comp t q hq'⟩ :=
      @hx ⟨_, pointOfClosedPoint_comp t q hq'⟩ o trivial
    rwa [pointOfClosedPoint_apply] at e
  have hglue : ∀ a b, pullback.fst (W a).ι (W b).ι ≫ φ a = pullback.snd (W a).ι (W b).ι ≫ φ b := by
    intro a b
    have : IsReduced (pullback (W a).ι (W b).ι) := isReduced_of_isOpenImmersion (pullback.fst (W a).ι (W b).ι ≫ (W a).ι)
    have e₁ : (pullback.fst (W a).ι (W b).ι ≫ φ a) ≫ ProjSpace.π ℂ N = pullback.fst (W a).ι (W b).ι ≫ (W a).ι ≫ t := by
      rw [Category.assoc, hφ]
    have e₂ : (pullback.snd (W a).ι (W b).ι ≫ φ b) ≫ ProjSpace.π ℂ N = pullback.fst (W a).ι (W b).ι ≫ (W a).ι ≫ t := by
      rw [Category.assoc, hφ, pullback.condition_assoc]
    refine ext_pt (ProjSpace.π ℂ N) _ e₁ e₂ fun y hy => ?_
    let z : SchemeHomOver (𝟙 _) t := ⟨y ≫ pullback.fst (W a).ι (W b).ι ≫ (W a).ι, by simpa only [Category.assoc] using hy⟩
    have c₁ := hc a (y ≫ pullback.fst _ _) z (Category.assoc ..)
    have c₂ := hc b (y ≫ pullback.snd _ _) z (by rw [Category.assoc, ← pullback.condition])
    rw [Category.assoc] at c₁ c₂
    refine ((hL ℂ ℂ N).2.2.2 _ _ _ _ c₁ c₂ ?_).mpr ⟨1, by simp⟩
    rw [Category.assoc y, Category.assoc y, e₁, e₂]
  have hι : ∀ a, (W a).ι ≫ (T.openCoverOfIsOpenCover W hcov).glueMorphisms φ hglue = φ a :=
    fun a => (T.openCoverOfIsOpenCover W hcov).ι_glueMorphisms φ hglue a
  refine ⟨(T.openCoverOfIsOpenCover W hcov).glueMorphisms φ hglue, ?_, fun x => ?_⟩
  · refine (T.openCoverOfIsOpenCover W hcov).hom_ext _ _ fun a => ?_
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ ProjSpace.π ℂ N) (hι a)).trans (hφ a))
  · have hr : Set.range x.1 ⊆ Set.range (W x).ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact @hx x p trivial
    have e := IsOpenImmersion.lift_fac (W x).ι x.1 hr
    have c := hc x _ x e
    rwa [← hι, ← Category.assoc, e] at c

end AbelianMotives.ClassicalResults₂.SiegelFamily
