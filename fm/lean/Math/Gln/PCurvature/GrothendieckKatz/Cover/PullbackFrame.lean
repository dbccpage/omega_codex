import Gln.PCurvature.GrothendieckKatz.Cover.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

namespace PullbackFrame

variable {X Y Z : Scheme.{0}} {E : X.Modules} {n r : ℕ} {U V W : X.Opens} {e : Fin r → Γ(E, U)}

theorem restrict_restrict (h : W ≤ V) (h' : V ≤ U) (m : Γ(E, U)) :
    E.presheaf.map (homOfLE h).op (E.presheaf.map (homOfLE h').op m) =
      E.presheaf.map (homOfLE (h.trans h')).op m :=
  (ConcreteCategory.congr_hom (E.presheaf.map_comp (homOfLE h').op (homOfLE h).op) m).symm

def basis (he : IsFrame e) (h : V ≤ U) : Basis (Fin r) Γ(X, V) Γ(E, V) :=
  (he V h).choose

theorem basis_apply (he : IsFrame e) (h : V ≤ U) (j : Fin r) :
    basis he h j = E.presheaf.map (homOfLE h).op (e j) :=
  (he V h).choose_spec j

theorem repr_restrict (he : IsFrame e) (hV : V ≤ U) (h : W ≤ V) (m : Γ(E, V)) (j : Fin r) :
    (basis he (h.trans hV)).repr (E.presheaf.map (homOfLE h).op m) j =
      X.presheaf.map (homOfLE h).op ((basis he hV).repr m j) := by
  have hm : E.presheaf.map (homOfLE h).op m =
      ∑ i, X.presheaf.map (homOfLE h).op ((basis he hV).repr m i) • basis he (h.trans hV) i := by
    conv_lhs => rw [← (basis he hV).sum_repr m, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Scheme.Modules.map_smul, basis_apply, basis_apply, restrict_restrict]
  rw [hm, Basis.repr_sum_self]

theorem preimage_le_preimage_inf {f : Z ⟶ X} (hf : ∀ z, f z ∈ U) (V : X.Opens) :
    f ⁻¹ᵁ V ≤ f ⁻¹ᵁ (V ⊓ U) :=
  fun z hz => ⟨hz, hf z⟩

section Coordinates

variable (he : IsFrame e) {f : Z ⟶ X} (hf : ∀ z, f z ∈ U) (j : Fin r)

def coord (V : X.Opens) : Γ(E, V) →+ Γ(Z, f ⁻¹ᵁ V) :=
  AddMonoidHom.mk' (fun m => f.appLE (V ⊓ U) (f ⁻¹ᵁ V) (preimage_le_preimage_inf hf V)
    ((basis he inf_le_right).repr (E.presheaf.map (homOfLE inf_le_left).op m) j))
    fun _ _ => by simp only [map_add, Finsupp.add_apply]

theorem coord_smul (a : Γ(X, V)) (m : Γ(E, V)) :
    coord he hf j V (a • m) = f.app V a * coord he hf j V m := by
  simp only [coord, AddMonoidHom.mk'_apply]
  rw [Scheme.Modules.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
    ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app]

theorem coord_restrict (h : W ≤ V) (m : Γ(E, V)) :
    coord he hf j W (E.presheaf.map (homOfLE h).op m) =
      Z.presheaf.map (homOfLE (f.preimage_mono h)).op (coord he hf j V m) := by
  simp only [coord, AddMonoidHom.mk'_apply]
  rw [restrict_restrict, ← restrict_restrict (inf_le_inf_right U h) inf_le_left m,
    repr_restrict he inf_le_right (inf_le_inf_right U h), ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem coord_frame (l : Fin r) : coord he hf j U (e l) = if j = l then 1 else 0 := by
  simp only [coord, AddMonoidHom.mk'_apply]
  rw [← basis_apply he, Basis.repr_self_apply]
  simp only [MonoidWithZeroHom.map_ite_one_zero, eq_comm (a := l)]

def coordHom : E ⟶ (Scheme.Modules.pushforward f).obj (structureModule Z) :=
  SheafOfModules.Hom.mk <| PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (coord he hf j V.unop)
      naturality _ _ i := AddCommGrpCat.ext fun m => coord_restrict he hf j i.unop.le m }
    fun V a m => coord_smul he hf j (V := V.unop) a m

end Coordinates

theorem exists_eq_sum_comp {F : X.Modules} (φ : E ≅ ∏ᶜ fun _ : Fin n => structureModule X)
    (ℓ : E ⟶ F) : ∃ q : Fin n → (structureModule X ⟶ F), ℓ = ∑ i, (φ.hom ≫ Pi.π _ i) ≫ q i := by
  obtain ⟨ι, hι⟩ : ∃ ι : Fin n → (structureModule X ⟶ ∏ᶜ fun _ : Fin n => structureModule X),
      ∑ i, (φ.hom ≫ Pi.π _ i) ≫ ι i = φ.hom :=
    ⟨fun i => Pi.lift fun j => if i = j then 𝟙 _ else 0,
      Pi.hom_ext _ _ fun j => by simp [Preadditive.sum_comp, comp_ite]⟩
  refine ⟨fun i => ι i ≫ φ.inv ≫ ℓ, ?_⟩
  simpa [Preadditive.sum_comp] using (hι =≫ (φ.inv ≫ ℓ)).symm

theorem sum_app_apply {F : X.Modules} (ψ : Fin n → (E ⟶ F)) (U : X.Opens) (m : Γ(E, U)) :
    (∑ i, ψ i).app U m = ∑ i, (ψ i).app U m :=
  map_sum (AddMonoidHom.mk' (fun χ : E ⟶ F => χ.app U m) fun _ _ => rfl) ψ _

theorem app_eq_smul_app_one (q : structureModule X ⟶ E) (a : Γ(X, U)) :
    q.app U a = a • q.app U (1 : Γ(X, U)) :=
  (congrArg (q.app U) (mul_one a)).symm.trans (Scheme.Modules.Hom.app_smul q a (1 : Γ(X, U)))

variable {π : Y ⟶ X} (φ : (Scheme.Modules.pullback π).obj E ≅ ∏ᶜ fun _ : Fin n => structureModule Y)

theorem exists_sum_smul_eq_app {F : Y.Modules} (ψ : E ⟶ (Scheme.Modules.pushforward π).obj F)
    (U : X.Opens) : ∃ q : Fin n → Γ(F, π ⁻¹ᵁ U),
      ∀ m, ∑ i, evalPullback (φ.hom ≫ Pi.π _ i) U m • q i = ψ.app U m := by
  obtain ⟨ℓ, rfl⟩ := ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E F).surjective ψ
  obtain ⟨q, rfl⟩ := exists_eq_sum_comp φ ℓ
  refine ⟨fun i => (q i).app (π ⁻¹ᵁ U) (1 : Γ(Y, π ⁻¹ᵁ U)), fun m => Eq.symm ?_⟩
  refine (sum_app_apply (fun i => (φ.hom ≫ Pi.π _ i) ≫ q i) (π ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app E).app U m)).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    app_eq_smul_app_one (q i) (evalPullback (φ.hom ≫ Pi.π _ i) U m)

theorem exists_sum_mul_eq_ite (he : IsFrame e) (g : Z ⟶ Y) (hg : ∀ z, (g ≫ π) z ∈ U) (j : Fin r) :
    ∃ q : Fin n → Γ(Z, g ⁻¹ᵁ π ⁻¹ᵁ U), ∀ l,
      ∑ i, g.app (π ⁻¹ᵁ U) (evalPullback (φ.hom ≫ Pi.π _ i) U (e l)) * q i =
        if j = l then 1 else 0 := by
  obtain ⟨q, hq⟩ := exists_sum_smul_eq_app φ
    (F := (Scheme.Modules.pushforward g).obj (structureModule Z)) (coordHom he hg j) U
  exact ⟨q, fun l => (hq (e l)).trans (coord_frame he hg j l)⟩

end PullbackFrame

theorem IsFrame.exists_left_inverse {X Y : Scheme.{0}} {E : X.Modules} {π : Y ⟶ X} {n r : ℕ}
    {U : X.Opens} {e : Fin r → Γ(E, U)} (he : IsFrame e)
    (φ : (Scheme.Modules.pullback π).obj E ≅ ∏ᶜ fun _ : Fin n => structureModule Y) :
    ∃ Q : Matrix (Fin r) (Fin n) Γ(Y, π ⁻¹ᵁ U),
      Q * (Matrix.of fun i j => evalPullback (φ.hom ≫ Pi.π _ i) U (e j)) = 1 := by
  have := (π ⁻¹ᵁ U).ι.isIso_app (π ⁻¹ᵁ U) (π ⁻¹ᵁ U).opensRange_ι.ge
  have hι := ConcreteCategory.bijective_of_isIso ((π ⁻¹ᵁ U).ι.app (π ⁻¹ᵁ U))
  choose q hq using PullbackFrame.exists_sum_mul_eq_ite φ he (π ⁻¹ᵁ U).ι fun z => z.2
  choose Q hQ using fun j i => hι.surjective (q j i)
  refine ⟨Matrix.of Q, Matrix.ext fun j l => hι.injective ?_⟩
  rw [Matrix.mul_apply, Matrix.one_apply, MonoidWithZeroHom.map_ite_one_zero, ← hq j l, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.of_apply, Matrix.of_apply, map_mul, hQ, mul_comm]

end GrothendieckKatz
