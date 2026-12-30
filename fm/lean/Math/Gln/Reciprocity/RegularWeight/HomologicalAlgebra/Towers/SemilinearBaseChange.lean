import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

noncomputable section

namespace Classicality
namespace SemilinearInducedMaps
open ChangeOfWeight CategoryTheory
section
variable {A A' R R' S Γ 𝒢 σ : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [Group 𝒢]
  {P : HeckeMonoidDatum Γ 𝒢 σ} {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {F' : ModuleCat.{0} A' ⥤ Rep.{0} R' Γ} {M : FiniteCoefficientModule A P.Δ} {M' : FiniteCoefficientModule A' P.Δ}
  (u : FX P F M →+ FX P F' M') (hact : ∀ δ v, u (fm F (M.act δ) v) = fm F' (M'.act δ) (u v))
def inducedSemilinearMap : IndS P F M →+ IndS P F' M' where
  toFun f := ⟨fun g => u (f.1 g), fun k hk g => by
    show fm F' (M'.act ⟨k, P.le k hk⟩) (u (f.1 (g * k))) = u (f.1 g)
    rw [← hact, f.2 k hk g]⟩
  map_zero' := Subtype.ext (funext fun g => map_zero u)
  map_add' f f' := Subtype.ext (funext fun g => map_add u _ _)
theorem inducedSemilinearMap_apply_val (f : IndS P F M) (g : 𝒢) : (inducedSemilinearMap u hact f).1 g = u (f.1 g) := rfl
theorem inducedSemilinearMap_inducedHecke (a : σ) (f : IndS P F M) : inducedSemilinearMap u hact (indU P F M a f) = indU P F' M' a (inducedSemilinearMap u hact f) :=
  Subtype.ext (funext fun g => by
    show u (∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x))) = ∑ x ∈ P.rep a, fm F' (M'.act x) (u (f.1 (g * x)))
    rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hact x _)
theorem inducedSemilinearMap_polynomial_action (ρ₁ : S →+* R) (ρ₂ : S →+* R') (hs : ∀ s v, u (ρ₁ s • v) = ρ₂ s • u v) (c : MvPolynomial σ S)
    (f : IndS P F M) : inducedSemilinearMap u hact (indA P F M (MvPolynomial.map ρ₁ c) f) = indA P F' M' (MvPolynomial.map ρ₂ c) (inducedSemilinearMap u hact f) := by
  induction c using MvPolynomial.induction_on generalizing f with
  | C s =>
    simp only [MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => hs s (f.1 g))
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p a hp => simp only [map_mul, MvPolynomial.map_X, Module.End.mul_apply, indA_X, hp, inducedSemilinearMap_inducedHecke]
theorem inducedSemilinearMap_group_action (hr : ∀ γ v, u ((F.obj (ModuleCat.of A M.X)).ρ γ v) = (F'.obj (ModuleCat.of A' M'.X)).ρ γ (u v)) (γ : Γ)
    (f : IndS P F M) : inducedSemilinearMap u hact (inducedLeftTranslation P F M γ f) = inducedLeftTranslation P F' M' γ (inducedSemilinearMap u hact f) :=
  Subtype.ext (funext fun g => hr γ _)
end
end SemilinearInducedMaps
end Classicality

namespace Classicality
namespace SemilinearInducedMaps
open ChangeOfWeight CategoryTheory
open scoped Classical
section
variable {R₁ R₂ S : Type} [CommRing R₁] [CommRing R₂] [CommRing S] {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {N : Rep.{0} R₁ Γ} {N' : Rep.{0} R₂ Γ} (ρ₁ : S →+* R₁) (ρ₂ : S →+* R₂) (u : N.V →+ N'.V)
  (hs : ∀ s v, u (ρ₁ s • v) = ρ₂ s • u v) (hg : ∀ γ v, u (N.ρ γ v) = N'.ρ γ (u v))
theorem dS {j : ℕ} (w : IntegralDuality.coch 𝒜.fr ℬ.fr N j) (w' : IntegralDuality.coch 𝒜.fr ℬ.fr N' j) (hw : ∀ y, w'.1 y = u (w.1 y)) (y) :
    u ((IntegralDuality.dCo 𝒜.fr ℬ.fr N j w).1 y) = (IntegralDuality.dCo 𝒜.fr ℬ.fr N' j w').1 y := by
  rw [IntegralDuality.dCo_val, IntegralDuality.dCo_val]
  split_ifs
  · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul, hw]
  · exact map_zero u
def cyS : NonnegCochainMap (complexRestrictScalars ρ₁ (cyC 𝒜 ℬ N)) (complexRestrictScalars ρ₂ (cyC 𝒜 ℬ N')) where
  f j := { toFun := fun v => ⟨fun y => u (v.1 y), fun γ y => by
              show u (v.1 (γ • y)) = N'.ρ γ (u (v.1 y))
              rw [v.2.1 γ y, hg], fun y h => by
              show u (v.1 y) = 0
              rw [v.2.2 y h, map_zero]⟩
           map_add' := fun v w => Subtype.ext (funext fun y => map_add u (v.1 y) (w.1 y))
           map_smul' := fun c v => Subtype.ext (funext fun y => hs c (v.1 y)) }
  comm j v := Subtype.ext (funext fun y => dS 𝒜 ℬ u v _ (fun _ => rfl) y)
theorem semilinearCochainMap_apply_val (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) (y) : ((cyS 𝒜 ℬ ρ₁ ρ₂ u hs hg).f j v).1 y = u (v.1 y) := rfl
end
section
variable {R₁ R₂ S : ℕ → Type} [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)] [∀ n, CommRing (S n)] {Γ Y : Type} [Group Γ]
  [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {𝒩 : RepTower R₁ Γ} {𝒩' : RepTower R₂ Γ} (ρ₁ : ∀ n, S n →+* R₁ n) (ρ₂ : ∀ n, S n →+* R₂ n)
  (τ : ℕ → ℕ) (hτ : Monotone τ) (u : ∀ n i, (𝒩.N n (τ i)).V →+ (𝒩'.N n i).V)
  (hs : ∀ n i s v, u n i (ρ₁ n s • v) = ρ₂ n s • u n i v)
  (hg : ∀ n i γ v, u n i ((𝒩.N n (τ i)).ρ γ v) = (𝒩'.N n i).ρ γ (u n i v))
  (hc : ∀ n i i' (h : i ≤ i') v, u n i ((𝒩.tr n (hτ h)).hom v) = (𝒩'.tr n h).hom (u n i' v))
def twS : ComplexTower₂.Hom ((𝒩.cy 𝒜 ℬ).res ρ₁) ((𝒩'.cy 𝒜 ℬ).res ρ₂) where
  σ := τ
  mono := hτ
  f n i := cyS 𝒜 ℬ (ρ₁ n) (ρ₂ n) (u n i) (hs n i) (hg n i)
  comm n i i' h j v := Subtype.ext (funext fun y => by
    show u n i (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (hτ h)).hom (v.1 y) else 0) =
      if 𝒜.fr.mem (Set.range y) then (𝒩'.tr n h).hom (u n i' (v.1 y)) else 0
    split_ifs
    · exact hc n i i' h _
    · exact map_zero _)
theorem semilinearTowerMap_apply_val (n i j : ℕ) (v) (y) : (((twS 𝒜 ℬ ρ₁ ρ₂ τ hτ u hs hg hc).f n i).f j v).1 y = u n i (v.1 y) := rfl
end
end SemilinearInducedMaps
end Classicality

namespace Classicality
namespace SemilinearInducedMaps
open ChangeOfWeight Filter
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
def idC {S : Type} [CommRing S] (C : NonnegCochainComplex S) : NonnegCochainMap C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
theorem hm_idC_apply {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) (x : ComplexCohomology C j) : hm (idC C) j x = x := by
  induction x using Submodule.Quotient.induction_on; rfl
def idH (T : ComplexTower₂ R) : T.Hom T := ⟨id, monotone_id, fun _ _ => idC _, fun _ _ _ _ _ _ => rfl⟩
theorem limitMap_id_apply (hL : T.TwLaw) (T : ComplexTower₂ R) (j : ℕ) (x : T.L U j) : (idH T).lm U j x = x := by
  have := (hL R U).2.1 T (idH T) 1 (fun i => ⟨le_refl i, Eventually.of_forall fun n j v => by
    rw [Pi.one_apply, one_smul]
    exact cohomologyMap_congr₃ _ _ j (fun w => (T.tr_id n i j w).symm) v⟩) j x
  rwa [one_smul] at this
def CompIsEventuallyTransition {T₁ T₂ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₁) : Prop :=
  ∀ i, ∃ (i' : ℕ) (h₁ : f.σ (g.σ i) ≤ i') (h₂ : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j w,
    (g.f n i).f j ((f.f n (g.σ i)).f j ((T₁.tr n h₁).f j w)) = (T₁.tr n h₂).f j w
theorem lm_inv (hL : T.TwLaw) {T₁ T₂ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₁) (H : CompIsEventuallyTransition U f g) (j : ℕ) (x : T₁.L U j) :
    g.lm U j (f.lm U j x) = x := by
  rw [(hL R U).1 T₁ T₂ T₁ f g (idH T₁) ?_ j x, limitMap_id_apply U hL]
  intro i
  obtain ⟨i', h₁, h₂, hn⟩ := H i
  refine ⟨i', h₁, h₂, hn.mono fun n hn j v => ?_⟩
  simp only [cohomologyMap_comp₅]
  exact cohomologyMap_congr₃ _ _ j (fun w => hn j w) v
theorem inv_cone {T₁ T₂ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₁) (H : CompIsEventuallyTransition U f g) (θ : ∀ n, R n) :
    CompIsEventuallyTransition U (f.cone θ) (g.cone θ) := by
  intro i
  obtain ⟨i', h₁, h₂, hn⟩ := H i
  refine ⟨i', h₁, h₂, hn.mono fun n hn j w => ?_⟩
  obtain ⟨a, b⟩ := w
  refine Prod.ext (hn j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact hn k b
def towerLimitEquiv (hL : T.TwLaw) {T₁ T₂ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₁) (H : CompIsEventuallyTransition U f g) (H' : CompIsEventuallyTransition U g f) (j : ℕ) :
    T₁.L U j ≃ₗ[∀ n, R n] T₂.L U j :=
  { f.lm U j with
    invFun := g.lm U j
    left_inv := lm_inv U hL f g H j
    right_inv := lm_inv U hL g f H' j }
theorem towerLimitEquiv_apply (hL : T.TwLaw) {T₁ T₂ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₁) (H : CompIsEventuallyTransition U f g) (H' : CompIsEventuallyTransition U g f) (j : ℕ)
    (x : T₁.L U j) : towerLimitEquiv U hL f g H H' j x = f.lm U j x := rfl
theorem quasiIso_of_levelwise_inverse (T₁ T₂ : ComplexTower₂ R) (f : T₁.Hom T₂) (hσ : f.σ = id)
    (H : ∀ n i, ∃ g : NonnegCochainMap (T₂.X n i) (T₁.X n (f.σ i)), (∀ j w, g.f j ((f.f n i).f j w) = w) ∧ ∀ j w, (f.f n i).f j (g.f j w) = w) :
    f.IsEventualQuasiIso U := by
  refine ⟨hσ, fun i => Eventually.of_forall fun n j => ?_⟩
  obtain ⟨g, h₁, h₂⟩ := H n i
  refine ⟨Function.LeftInverse.injective (g := hm g j) fun x => ?_, Function.RightInverse.surjective (g := hm g j) fun x => ?_⟩
  · rw [cohomologyMap_comp₅]; exact (cohomologyMap_congr₃ _ _ j (fun w => h₁ j w) x).trans (hm_idC_apply _ j x)
  · rw [cohomologyMap_comp₅]; exact (cohomologyMap_congr₃ _ _ j (fun w => h₂ j w) x).trans (hm_idC_apply _ j x)
end
end SemilinearInducedMaps
end Classicality

namespace Classicality
namespace SemilinearInducedMaps
open ChangeOfWeight Filter CategoryTheory
open scoped Classical
section
variable {R₁ R₂ S : ℕ → Type} [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)] [∀ n, CommRing (S n)] {Γ Y : Type} [Group Γ]
  [MulAction Γ Y] (U : Ultrafilter ℕ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {𝒩 : RepTower R₁ Γ} {𝒩' : RepTower R₂ Γ} (ρ₁ : ∀ n, S n →+* R₁ n) (ρ₂ : ∀ n, S n →+* R₂ n)
  (τ : ℕ → ℕ) (hτ : Monotone τ) (u : ∀ n i, (𝒩.N n (τ i)).V →+ (𝒩'.N n i).V)
  (hs : ∀ n i s v, u n i (ρ₁ n s • v) = ρ₂ n s • u n i v)
  (hg : ∀ n i γ v, u n i ((𝒩.N n (τ i)).ρ γ v) = (𝒩'.N n i).ρ γ (u n i v))
  (hc : ∀ n i i' (h : i ≤ i') v, u n i ((𝒩.tr n (hτ h)).hom v) = (𝒩'.tr n h).hom (u n i' v))
  (τ' : ℕ → ℕ) (hτ' : Monotone τ') (u' : ∀ n i, (𝒩'.N n (τ' i)).V →+ (𝒩.N n i).V)
  (hs' : ∀ n i s v, u' n i (ρ₂ n s • v) = ρ₁ n s • u' n i v)
  (hg' : ∀ n i γ v, u' n i ((𝒩'.N n (τ' i)).ρ γ v) = (𝒩.N n i).ρ γ (u' n i v))
  (hc' : ∀ n i i' (h : i ≤ i') v, u' n i ((𝒩'.tr n (hτ' h)).hom v) = (𝒩.tr n h).hom (u' n i' v))
theorem compIsEventuallyTransition_semilinearTowerMap (H : ∀ i, ∃ h₂ : i ≤ τ (τ' i), ∀ n v, u' n i (u n (τ' i) v) = (𝒩.tr n h₂).hom v) :
    SemilinearInducedMaps.CompIsEventuallyTransition U (SemilinearInducedMaps.twS 𝒜 ℬ ρ₁ ρ₂ τ hτ u hs hg hc) (SemilinearInducedMaps.twS 𝒜 ℬ ρ₂ ρ₁ τ' hτ' u' hs' hg' hc') := by
  intro i
  obtain ⟨h₂, key⟩ := H i
  refine ⟨τ (τ' i), le_refl _, h₂, Eventually.of_forall fun n j w => Subtype.ext (funext fun y => ?_)⟩
  show u' n i (u n (τ' i) (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (le_refl (τ (τ' i)))).hom (w.1 y) else 0)) =
    if 𝒜.fr.mem (Set.range y) then (𝒩.tr n h₂).hom (w.1 y) else 0
  split_ifs
  · rw [𝒩.tr_id]; exact key n _
  · rw [map_zero, map_zero]
end
end SemilinearInducedMaps
end Classicality

end
end
section

noncomputable section

namespace Classicality
namespace TowerFibreMaps
open ChangeOfWeight CategoryTheory
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (𝒳₀ : PrimeToPFunctor O Γ U R₀)
def BaseFunctorMap (n : ℕ) {Y Y' : ModuleCat.{0} O} (f : Y ⟶ Y') : ((𝒳₀.F n).obj Y).V →ₗ[R₀ n] ((𝒳₀.F n).obj Y').V :=
  ((𝒳₀.F n).map f).hom.toLinearMap
theorem Fm_Fm_eq_comp (n : ℕ) {Y Y' Y'' : ModuleCat.{0} O} (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (w) :
    BaseFunctorMap 𝒳₀ n f' (BaseFunctorMap 𝒳₀ n f w) = BaseFunctorMap 𝒳₀ n (f ≫ f') w := by
  simp [BaseFunctorMap, Functor.map_comp]
theorem Fm_id_apply (n : ℕ) (Y : ModuleCat.{0} O) (w) : BaseFunctorMap 𝒳₀ n (𝟙 Y) w = w := by
  simp [BaseFunctorMap]
theorem Fm_comm_rho (n : ℕ) {Y Y' : ModuleCat.{0} O} (f : Y ⟶ Y') (γ : Γ) (w) :
    BaseFunctorMap 𝒳₀ n f (((𝒳₀.F n).obj Y).ρ γ w) = ((𝒳₀.F n).obj Y').ρ γ (BaseFunctorMap 𝒳₀ n f w) :=
  Rep.hom_comm_apply ((𝒳₀.F n).map f) γ w
variable {𝒳₀} (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V)
  (hE : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X))
def dn (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (s : (underlyingModuleFunctor O).obj X ⟶ Y) :
    ((𝒳.F n).obj X).V →+ ((𝒳₀.F n).obj Y).V := (BaseFunctorMap 𝒳₀ n s).toAddMonoidHom.comp (e n X)
def eInv (n : ℕ) (X : ModuleCat.{0} A) : ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj X).V →+ ((𝒳.F n).obj X).V :=
  (AddEquiv.ofBijective (e n X) (hb n X)).symm.toAddMonoidHom
theorem e_eInv (n : ℕ) (X : ModuleCat.{0} A) (w) : e n X (eInv 𝒳 e hb n X w) = w :=
  (AddEquiv.ofBijective (e n X) (hb n X)).apply_symm_apply w
theorem eInv_e (n : ℕ) (X : ModuleCat.{0} A) (v) : eInv 𝒳 e hb n X (e n X v) = v :=
  (AddEquiv.ofBijective (e n X) (hb n X)).symm_apply_apply v
def mapUpFromBase (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (t : Y ⟶ (underlyingModuleFunctor O).obj X) :
    ((𝒳₀.F n).obj Y).V →+ ((𝒳.F n).obj X).V := (eInv 𝒳 e hb n X).comp (BaseFunctorMap 𝒳₀ n t).toAddMonoidHom
theorem e_inj (hb' : ∀ n X, Function.Bijective (e n X)) (n : ℕ) (X : ModuleCat.{0} A) {v v'} (h : e n X v = e n X v') : v = v' :=
  (hb' n X).1 h
variable {𝒳 e}
theorem dn_val (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (s : (underlyingModuleFunctor O).obj X ⟶ Y) (v) :
    dn 𝒳 e n X s v = BaseFunctorMap 𝒳₀ n s (e n X v) := rfl
theorem equiv_lift_eq_Fm (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (t : Y ⟶ (underlyingModuleFunctor O).obj X) (w) :
    e n X (mapUpFromBase 𝒳 e hb n X t w) = BaseFunctorMap 𝒳₀ n t w := e_eInv 𝒳 e hb n X _
theorem dn_map (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) {X X' : ModuleCat.{0} A} (q : X ⟶ X') {Y : ModuleCat.{0} O}
    (s : (underlyingModuleFunctor O).obj X' ⟶ Y) (v) : dn 𝒳 e n X' s (((𝒳.F n).map q).hom v) = dn 𝒳 e n X ((underlyingModuleFunctor O).map q ≫ s) v := by
  rw [dn_val, dn_val, hE.nat, ← Fm_Fm_eq_comp]; rfl
theorem Fm_dn_eq_dn_comp (n : ℕ) (X : ModuleCat.{0} A) {Y Y' : ModuleCat.{0} O} (s : (underlyingModuleFunctor O).obj X ⟶ Y) (f : Y ⟶ Y') (v) :
    BaseFunctorMap 𝒳₀ n f (dn 𝒳 e n X s v) = dn 𝒳 e n X (s ≫ f) v := Fm_Fm_eq_comp 𝒳₀ n s f _
theorem upm_Fm_eq_upm_comp (n : ℕ) (X : ModuleCat.{0} A) {Y Y' : ModuleCat.{0} O} (f : Y ⟶ Y') (t : Y' ⟶ (underlyingModuleFunctor O).obj X) (w) :
    mapUpFromBase 𝒳 e hb n X t (BaseFunctorMap 𝒳₀ n f w) = mapUpFromBase 𝒳 e hb n X (f ≫ t) w := by
  show eInv 𝒳 e hb n X (BaseFunctorMap 𝒳₀ n t (BaseFunctorMap 𝒳₀ n f w)) = eInv 𝒳 e hb n X (BaseFunctorMap 𝒳₀ n (f ≫ t) w)
  rw [Fm_Fm_eq_comp]
theorem map_fibreUp (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) {X X' : ModuleCat.{0} A} (q : X ⟶ X') {Y : ModuleCat.{0} O}
    (t : Y ⟶ (underlyingModuleFunctor O).obj X) (w) : ((𝒳.F n).map q).hom (mapUpFromBase 𝒳 e hb n X t w) = mapUpFromBase 𝒳 e hb n X' (t ≫ (underlyingModuleFunctor O).map q) w := by
  refine e_inj 𝒳 e hb n X' ?_
  rw [hE.nat, equiv_lift_eq_Fm, equiv_lift_eq_Fm, ← Fm_Fm_eq_comp]; rfl
theorem fibreDown_fibreUp (n : ℕ) (X : ModuleCat.{0} A) {Y Y' : ModuleCat.{0} O} (t : Y ⟶ (underlyingModuleFunctor O).obj X) (s : (underlyingModuleFunctor O).obj X ⟶ Y') (w) :
    dn 𝒳 e n X s (mapUpFromBase 𝒳 e hb n X t w) = BaseFunctorMap 𝒳₀ n (t ≫ s) w := by
  rw [dn_val, equiv_lift_eq_Fm, Fm_Fm_eq_comp]
theorem fibreUp_fibreDown (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) {X X' : ModuleCat.{0} A} {Y : ModuleCat.{0} O} (s : (underlyingModuleFunctor O).obj X ⟶ Y)
    (t : Y ⟶ (underlyingModuleFunctor O).obj X') (q : X ⟶ X') (h : s ≫ t = (underlyingModuleFunctor O).map q) (v) :
    mapUpFromBase 𝒳 e hb n X' t (dn 𝒳 e n X s v) = ((𝒳.F n).map q).hom v := by
  refine e_inj 𝒳 e hb n X' ?_
  rw [equiv_lift_eq_Fm, dn_val, Fm_Fm_eq_comp, h, hE.nat]; rfl
theorem dn_inl (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (s : (underlyingModuleFunctor O).obj X ⟶ Y) (r : R₀ n) (v) :
    dn 𝒳 e n X s (TensorExtensionRing.inl O A (R₀ n) r • v) = r • dn 𝒳 e n X s v := by
  rw [dn_val, dn_val, hE.lin, map_smul]
theorem fibreUp_smul_eq_inl_smul (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (t : Y ⟶ (underlyingModuleFunctor O).obj X) (r : R₀ n) (w) :
    mapUpFromBase 𝒳 e hb n X t (r • w) = TensorExtensionRing.inl O A (R₀ n) r • mapUpFromBase 𝒳 e hb n X t w := by
  refine e_inj 𝒳 e hb n X ?_
  rw [hE.lin, equiv_lift_eq_Fm, equiv_lift_eq_Fm, map_smul]
theorem dn_rho (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (s : (underlyingModuleFunctor O).obj X ⟶ Y) (γ : Γ) (v) :
    dn 𝒳 e n X s (((𝒳.F n).obj X).ρ γ v) = ((𝒳₀.F n).obj Y).ρ γ (dn 𝒳 e n X s v) := by
  rw [dn_val, dn_val, hE.act]; exact Fm_comm_rho 𝒳₀ n s γ (e n X v)
theorem fibreUp_equivariant (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (X : ModuleCat.{0} A) {Y : ModuleCat.{0} O} (t : Y ⟶ (underlyingModuleFunctor O).obj X) (γ : Γ) (w) :
    mapUpFromBase 𝒳 e hb n X t (((𝒳₀.F n).obj Y).ρ γ w) = ((𝒳.F n).obj X).ρ γ (mapUpFromBase 𝒳 e hb n X t w) := by
  refine e_inj 𝒳 e hb n X ?_
  rw [hE.act, equiv_lift_eq_Fm, equiv_lift_eq_Fm]; exact Fm_comm_rho 𝒳₀ n t γ w
theorem inr_smul (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (N : Type) [AddCommGroup N] [Module A N] (a : A) (v) :
    TensorExtensionRing.inr O A (R₀ n) a • v = ((𝒳.F n).map (ModuleCat.ofHom (a • LinearMap.id : N →ₗ[A] N))).hom v := by
  rw [← hE.s₁]; exact (𝒳.smul n N a v).symm
theorem alg_smul (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (N : Type) [AddCommGroup N] [Module O N] (o : O) (w) :
    algebraMap O (R₀ n) o • w = BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom (o • LinearMap.id : N →ₗ[O] N)) w := by
  rw [← hE.s₀]; exact (𝒳₀.smul n N o w).symm
end
end TowerFibreMaps
end Classicality

namespace Classicality
namespace TowerFibreMaps
open ChangeOfWeight
theorem depth (Q : ℕ → ℕ → Prop) (hup : ∀ i k k', Q i k → k ≤ k' → Q i k') (h : ∀ i, ∃ k, Q i k) :
    ∃ τ : ℕ → ℕ, Monotone τ ∧ (∀ i, i ≤ τ i) ∧ ∀ i, Q i (τ i) := by
  choose k hk using h
  refine ⟨fun i => i + ∑ j ∈ Finset.range (i + 1), k j, fun a b hab => ?_, fun i => Nat.le_add_right _ _,
    fun i => hup i _ _ (hk i) ?_⟩
  · exact Nat.add_le_add hab (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hab)))
  · exact le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_range.2 (Nat.lt_succ_self i)))
section
variable {A C Δ : Type} [CommRing A] [CommRing C] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule C Δ) (ε : A →+* C) (e₀ : M.X →+ M'.X)
  (he : ∀ a v, e₀ (a • v) = ε a • e₀ v)
def filtrationQuotientMap (k i : ℕ) (hk : ∀ v ∈ M.F k, e₀ v ∈ M'.F i) : (M.q k).X →+ (M'.q i).X :=
  letI : Module A (M'.X ⧸ M'.F i) := Module.compHom _ ε
  ((M.F k).liftQ ({ toFun := fun v => Submodule.Quotient.mk (e₀ v)
                    map_add' := fun v w => by rw [map_add]; rfl
                    map_smul' := fun a v => by rw [he]; rfl } : M.X →ₗ[A] M'.X ⧸ M'.F i)
    fun v hv => (Submodule.Quotient.mk_eq_zero _).2 (hk v hv)).toAddMonoidHom
theorem filtrationQuotientMap_mk (k i : ℕ) (hk : ∀ v ∈ M.F k, e₀ v ∈ M'.F i) (v : M.X) :
    filtrationQuotientMap M M' ε e₀ he k i hk (Submodule.Quotient.mk v) = Submodule.Quotient.mk (e₀ v) := rfl
end
end TowerFibreMaps
end Classicality

namespace Classicality
namespace TowerFibreMaps
open ChangeOfWeight CategoryTheory
section
variable {A C Δ : Type} [CommRing A] [CommRing C] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule C Δ) (f : M.X →+ M'.X)
def qZ (k i : ℕ) (hk : ∀ v ∈ M.F k, f v ∈ M'.F i) : (M.q k).X →+ (M'.q i).X :=
  (Submodule.Quotient.restrictScalarsEquiv ℤ (M'.F i)).toLinearMap.toAddMonoidHom.comp
    ((((M.F k).restrictScalars ℤ).liftQ (((M'.F i).restrictScalars ℤ).mkQ ∘ₗ f.toIntLinearMap) fun v hv =>
        (Submodule.Quotient.mk_eq_zero _).2 (hk v hv)).toAddMonoidHom.comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ (M.F k)).symm.toLinearMap.toAddMonoidHom)
theorem qZ_quotient_mk (k i : ℕ) (hk : ∀ v ∈ M.F k, f v ∈ M'.F i) (v : M.X) :
    qZ M M' f k i hk (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f v) := rfl
end
section
variable {O A C Δ : Type} [CommRing O] [CommRing A] [CommRing C] [Algebra O A] [Algebra O C] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ)
  (M' : ProfiniteCoefficientModule C Δ) (f : M.X →+ M'.X) (hf : ∀ o v, f (algebraMap O A o • v) = algebraMap O C o • f v)
def mB (k i : ℕ) (hk : ∀ v ∈ M.F k, f v ∈ M'.F i) :
    (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q k).X) ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of C (M'.q i).X) :=
  ModuleCat.ofHom (X := (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q k).X)) (Y := (underlyingModuleFunctor O).obj (ModuleCat.of C (M'.q i).X))
    { toFun := qZ M M' f k i hk
      map_add' := map_add _
      map_smul' := fun o x => by
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          show Submodule.Quotient.mk (f (algebraMap O A o • v)) = (Submodule.Quotient.mk (algebraMap O C o • f v) : M'.X ⧸ M'.F i)
          rw [hf] }
variable {M M' f hf}
section
variable {k i : ℕ} (hk : ∀ v ∈ M.F k, f v ∈ M'.F i)
theorem act_comp_mB (ha : ∀ δ v, f (M.act δ v) = M'.act δ (f v)) (δ : Δ) :
    (underlyingModuleFunctor O).map (ModuleCat.ofHom ((M.q k).act δ)) ≫ mB M M' f hf k i hk =
      mB M M' f hf k i hk ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom ((M'.q i).act δ)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (f (M.act δ v)) = (Submodule.Quotient.mk (M'.act δ (f v)) : M'.X ⧸ M'.F i)
      rw [ha])
theorem smul_comp_mB (a : A) (c : C) (h : ∀ v, f (a • v) = c • f v) :
    (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : (M.q k).X →ₗ[A] (M.q k).X)) ≫ mB M M' f hf k i hk =
      mB M M' f hf k i hk ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (c • LinearMap.id : (M'.q i).X →ₗ[C] (M'.q i).X)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (f (a • v)) = (Submodule.Quotient.mk (c • f v) : M'.X ⧸ M'.F i)
      rw [h])
theorem transition_comp_mB {k' i' : ℕ} (hk' : ∀ v ∈ M.F k', f v ∈ M'.F i') (hkk : k ≤ k') (hii : i ≤ i') :
    (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M hkk).1) ≫ mB M M' f hf k i hk =
      mB M M' f hf k' i' hk' ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M' hii).1) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem mB_comp_mB_eq_transition (f' : M'.X →+ M.X) (hf' : ∀ o v, f' (algebraMap O C o • v) = algebraMap O A o • f' v) (hff : ∀ v, f' (f v) = v)
    {i' : ℕ} (hk' : ∀ w ∈ M'.F i, f' w ∈ M.F i') (h : i' ≤ k) :
    mB M M' f hf k i hk ≫ mB M' M f' hf' i i' hk' = (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M h).1) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (f' (f v)) = (Submodule.Quotient.mk v : M.X ⧸ M.F i')
      rw [hff])
end
end
end TowerFibreMaps
end Classicality

end
end
section

noncomputable section

namespace Classicality
namespace SemilinearInverseMaps
open ChangeOfWeight CategoryTheory
section
variable {O A Δ : Type} [CommRing O] [CommRing A] [Algebra O A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule O Δ) (ε : A →ₐ[O] O)
  (e₀ : M.X ≃+ M'.X) (he : ∀ a v, e₀ (a • v) = ε a • e₀ v)
include he in
theorem heS (o : O) (w : M'.X) : e₀.symm (o • w) = algebraMap O A o • e₀.symm w :=
  e₀.injective (by rw [he, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, e₀.apply_symm_apply, e₀.apply_symm_apply])
include he in
theorem symm_smul_semilinear (a : A) (w : M'.X) : e₀.symm (ε a • w) = a • e₀.symm w :=
  e₀.injective (by rw [he, e₀.apply_symm_apply, e₀.apply_symm_apply])
def sO (k i : ℕ) (hk : ∀ v ∈ M.F k, e₀ v ∈ M'.F i) : (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q k).X) ⟶ ModuleCat.of O (M'.q i).X :=
  ModuleCat.ofHom (X := (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q k).X))
    { toFun := TowerFibreMaps.filtrationQuotientMap M M' (ε : A →+* O) e₀.toAddMonoidHom he k i hk
      map_add' := map_add _
      map_smul' := fun o x => by
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          show Submodule.Quotient.mk (e₀ (algebraMap O A o • v)) = (Submodule.Quotient.mk (o • e₀ v) : M'.X ⧸ M'.F i)
          rw [he, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
theorem filtrationQuotientHom_mk (k i : ℕ) (hk : ∀ v ∈ M.F k, e₀ v ∈ M'.F i) (v : M.X) :
    (sO M M' ε e₀ he k i hk).hom (Submodule.Quotient.mk v) = Submodule.Quotient.mk (e₀ v) := rfl
def tO (k i : ℕ) (hk : ∀ w ∈ M'.F k, e₀.symm w ∈ M.F i) : ModuleCat.of O (M'.q k).X ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q i).X) :=
  ModuleCat.ofHom (Y := (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q i).X))
    { toFun := TowerFibreMaps.filtrationQuotientMap M' M (algebraMap O A) e₀.symm.toAddMonoidHom (heS M M' ε e₀ he) k i hk
      map_add' := map_add _
      map_smul' := fun o x => by
        induction x using Submodule.Quotient.induction_on with
        | H w =>
          show Submodule.Quotient.mk (e₀.symm (o • w)) = (Submodule.Quotient.mk (algebraMap O A o • e₀.symm w) : M.X ⧸ M.F i)
          rw [heS M M' ε e₀ he] }
theorem filtrationQuotientInvHom_mk (k i : ℕ) (hk : ∀ w ∈ M'.F k, e₀.symm w ∈ M.F i) (w : M'.X) :
    (tO M M' ε e₀ he k i hk).hom (Submodule.Quotient.mk w) = Submodule.Quotient.mk (e₀.symm w) := rfl
variable {M M' ε e₀ he}
section
variable {k i : ℕ} (hk : ∀ v ∈ M.F k, e₀ v ∈ M'.F i)
theorem filtrationQuotientHom_comm_act (hact₀ : ∀ δ v, e₀ (M.act δ v) = M'.act δ (e₀ v)) (δ : Δ) :
    (underlyingModuleFunctor O).map (ModuleCat.ofHom ((M.q k).act δ)) ≫ sO M M' ε e₀ he k i hk = sO M M' ε e₀ he k i hk ≫ ModuleCat.ofHom ((M'.q i).act δ) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (e₀ (M.act δ v)) = (Submodule.Quotient.mk (M'.act δ (e₀ v)) : M'.X ⧸ M'.F i)
      rw [hact₀])
theorem filtrationQuotientHom_comm_smul (a : A) : (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : (M.q k).X →ₗ[A] (M.q k).X)) ≫ sO M M' ε e₀ he k i hk =
    sO M M' ε e₀ he k i hk ≫ ModuleCat.ofHom (ε a • LinearMap.id : (M'.q i).X →ₗ[O] (M'.q i).X) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (e₀ (a • v)) = (Submodule.Quotient.mk (ε a • e₀ v) : M'.X ⧸ M'.F i)
      rw [he])
theorem filtrationQuotientHom_comm_transition {k' i' : ℕ} (hk' : ∀ v ∈ M.F k', e₀ v ∈ M'.F i') (hkk : k ≤ k') (hii : i ≤ i') :
    (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M hkk).1) ≫ sO M M' ε e₀ he k i hk = sO M M' ε e₀ he k' i' hk' ≫ ModuleCat.ofHom (quotientTransition M' hii).1 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem filtrationQuotientHom_comp_invHom {i' : ℕ} (hk' : ∀ w ∈ M'.F i, e₀.symm w ∈ M.F i') (h : i' ≤ k) :
    sO M M' ε e₀ he k i hk ≫ tO M M' ε e₀ he i i' hk' = (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M h).1) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (e₀.symm (e₀ v)) = (Submodule.Quotient.mk v : M.X ⧸ M.F i')
      rw [e₀.symm_apply_apply])
end
section
variable {k i : ℕ} (hk : ∀ w ∈ M'.F k, e₀.symm w ∈ M.F i)
theorem filtrationQuotientInvHom_comm_act (hact₀ : ∀ δ v, e₀ (M.act δ v) = M'.act δ (e₀ v)) (δ : Δ) :
    ModuleCat.ofHom ((M'.q k).act δ) ≫ tO M M' ε e₀ he k i hk = tO M M' ε e₀ he k i hk ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom ((M.q i).act δ)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (e₀.symm (M'.act δ w)) = (Submodule.Quotient.mk (M.act δ (e₀.symm w)) : M.X ⧸ M.F i)
      rw [show M'.act δ w = e₀ (M.act δ (e₀.symm w)) by rw [hact₀, e₀.apply_symm_apply], e₀.symm_apply_apply])
theorem filtrationQuotientInvHom_comm_smul (a : A) : ModuleCat.ofHom (ε a • LinearMap.id : (M'.q k).X →ₗ[O] (M'.q k).X) ≫ tO M M' ε e₀ he k i hk =
    tO M M' ε e₀ he k i hk ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : (M.q i).X →ₗ[A] (M.q i).X)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (e₀.symm (ε a • w)) = (Submodule.Quotient.mk (a • e₀.symm w) : M.X ⧸ M.F i)
      rw [symm_smul_semilinear M M' ε e₀ he])
theorem filtrationQuotientInvHom_comm_transition {k' i' : ℕ} (hk' : ∀ w ∈ M'.F k', e₀.symm w ∈ M.F i') (hkk : k ≤ k') (hii : i ≤ i') :
    ModuleCat.ofHom (quotientTransition M' hkk).1 ≫ tO M M' ε e₀ he k i hk = tO M M' ε e₀ he k' i' hk' ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M hii).1) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H w => rfl)
theorem filtrationQuotientInvHom_comp_hom {i' : ℕ} (hk' : ∀ v ∈ M.F i, e₀ v ∈ M'.F i') (h : i' ≤ k) :
    tO M M' ε e₀ he k i hk ≫ sO M M' ε e₀ he i i' hk' = ModuleCat.ofHom (quotientTransition M' h).1 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (e₀ (e₀.symm w)) = (Submodule.Quotient.mk w : M'.X ⧸ M'.F i')
      rw [e₀.apply_symm_apply])
end
end
end SemilinearInverseMaps
end Classicality

namespace Classicality
namespace SemilinearInverseMaps
open ChangeOfWeight CategoryTheory
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
theorem aug_inl (ε : A →ₐ[O] O) (n : ℕ) (r : R₀ n) : TensorExtensionRing.aug (R₀ n) ε (TensorExtensionRing.inl O A (R₀ n) r) = r := by
  change (Algebra.TensorProduct.lift (AlgHom.id O (R₀ n)) ((Algebra.ofId O (R₀ n)).comp ε) fun _ _ => Commute.all _ _)
    (r ⊗ₜ[O] (1 : A)) = r
  rw [Algebra.TensorProduct.lift_tmul]; simp
theorem aug_inr (ε : A →ₐ[O] O) (n : ℕ) (a : A) : TensorExtensionRing.aug (R₀ n) ε (TensorExtensionRing.inr O A (R₀ n) a) = algebraMap O (R₀ n) (ε a) := by
  change (Algebra.TensorProduct.lift (AlgHom.id O (R₀ n)) ((Algebra.ofId O (R₀ n)).comp ε) fun _ _ => Commute.all _ _)
    ((1 : R₀ n) ⊗ₜ[O] a) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp
theorem tmul_eq (n : ℕ) (r : R₀ n) (a : A) : (r ⊗ₜ[O] a : TensorExtensionRing O A (R₀ n)) = TensorExtensionRing.inl O A (R₀ n) r * TensorExtensionRing.inr O A (R₀ n) a := by
  change r ⊗ₜ[O] a = (r ⊗ₜ[O] (1 : A)) * ((1 : R₀ n) ⊗ₜ[O] a)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
theorem dn_aug (hE : IsExt 𝒳₀ 𝒳 e) (ε : A →ₐ[O] O) (n : ℕ) (N N' : Type) [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module O N']
    (s : (underlyingModuleFunctor O).obj (ModuleCat.of A N) ⟶ ModuleCat.of O N')
    (h : ∀ a, (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : N →ₗ[A] N)) ≫ s = s ≫ ModuleCat.ofHom (ε a • LinearMap.id : N' →ₗ[O] N'))
    (x : TensorExtensionRing O A (R₀ n)) (v) : TowerFibreMaps.dn 𝒳 e n _ s (x • v) = TensorExtensionRing.aug (R₀ n) ε x • TowerFibreMaps.dn 𝒳 e n _ s v := by
  induction x using TensorProduct.induction_on with
  | zero => erw [zero_smul, map_zero, map_zero, zero_smul]
  | tmul r a =>
    rw [tmul_eq, mul_smul, TowerFibreMaps.dn_inl hE, TowerFibreMaps.inr_smul hE, TowerFibreMaps.dn_map hE, h, ← TowerFibreMaps.Fm_dn_eq_dn_comp,
      ← TowerFibreMaps.alg_smul hE, map_mul, aug_inl, aug_inr, mul_smul]
  | add x y hx hy => erw [add_smul, map_add, hx, hy, map_add, add_smul]
theorem fibreUp_aug_smul (hE : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X)) (ε : A →ₐ[O] O) (n : ℕ) (N N' : Type)
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module O N'] (t : ModuleCat.of O N' ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of A N))
    (h : ∀ a, ModuleCat.ofHom (ε a • LinearMap.id : N' →ₗ[O] N') ≫ t = t ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : N →ₗ[A] N)))
    (x : TensorExtensionRing O A (R₀ n)) (w) : TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ t (TensorExtensionRing.aug (R₀ n) ε x • w) = x • TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ t w := by
  induction x using TensorProduct.induction_on with
  | zero => erw [map_zero, zero_smul, map_zero, zero_smul]
  | tmul r a =>
    rw [tmul_eq, map_mul, aug_inl, aug_inr, mul_smul, TowerFibreMaps.fibreUp_smul_eq_inl_smul hb hE, TowerFibreMaps.alg_smul hE, TowerFibreMaps.upm_Fm_eq_upm_comp, h,
      ← TowerFibreMaps.map_fibreUp hb hE, ← TowerFibreMaps.inr_smul hE, mul_smul]
  | add x y hx hy => erw [map_add, add_smul, map_add, hx, hy, add_smul]
end
end SemilinearInverseMaps
end Classicality

namespace Classicality
namespace SemilinearInverseMaps
open ChangeOfWeight Filter CategoryTheory
open scoped Classical
section
variable {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V) (hE : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X))
  {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule O P.Δ} {ε : A →ₐ[O] O} {e₀ : M.X ≃+ M'.X} (he : ∀ a v, e₀ (a • v) = ε a • e₀ v)
  (hact₀ : ∀ δ v, e₀ (M.act δ v) = M'.act δ (e₀ v))
  {τ : ℕ → ℕ} (hk : ∀ i, ∀ v ∈ M.F (τ i), e₀ v ∈ M'.F i) {τ' : ℕ → ℕ} (hk' : ∀ i, ∀ w ∈ M'.F (τ' i), e₀.symm w ∈ M.F i)
def uD (n i : ℕ) : FX P (𝒳.F n) (M.q (τ i)) →+ FX P (𝒳₀.F n) (M'.q i) :=
  TowerFibreMaps.dn 𝒳 e n _ (SemilinearInverseMaps.sO M M' ε e₀ he (τ i) i (hk i))
def uU (n i : ℕ) : FX P (𝒳₀.F n) (M'.q (τ' i)) →+ FX P (𝒳.F n) (M.q i) :=
  TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ (SemilinearInverseMaps.tO M M' ε e₀ he (τ' i) i (hk' i))
include hE hact₀ in
theorem uD_comm_act (n i : ℕ) (δ : P.Δ) (v) :
    uD e he hk n i (fm (𝒳.F n) ((M.q (τ i)).act δ) v) = fm (𝒳₀.F n) ((M'.q i).act δ) (uD e he hk n i v) := by
  show TowerFibreMaps.dn 𝒳 e n _ _ (((𝒳.F n).map (ModuleCat.ofHom _)).hom v) = TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) (TowerFibreMaps.dn 𝒳 e n _ _ v)
  rw [TowerFibreMaps.dn_map hE, TowerFibreMaps.Fm_dn_eq_dn_comp, SemilinearInverseMaps.filtrationQuotientHom_comm_act _ hact₀]
include hE hact₀ in
theorem uU_comm_act (n i : ℕ) (δ : P.Δ) (w) :
    uU e hb he hk' n i (fm (𝒳₀.F n) ((M'.q (τ' i)).act δ) w) = fm (𝒳.F n) ((M.q i).act δ) (uU e hb he hk' n i w) := by
  show TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) w) = ((𝒳.F n).map (ModuleCat.ofHom _)).hom (TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ w)
  rw [TowerFibreMaps.upm_Fm_eq_upm_comp, TowerFibreMaps.map_fibreUp hb hE, SemilinearInverseMaps.filtrationQuotientInvHom_comm_act _ hact₀]
include hE in
theorem uD_fm_transition (n : ℕ) {i i' : ℕ} (h : i ≤ i') (h' : τ i ≤ τ i') (v) :
    uD e he hk n i (fm (𝒳.F n) (quotientTransition M h').1 v) = fm (𝒳₀.F n) (quotientTransition M' h).1 (uD e he hk n i' v) := by
  show TowerFibreMaps.dn 𝒳 e n _ _ (((𝒳.F n).map (ModuleCat.ofHom _)).hom v) = TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) (TowerFibreMaps.dn 𝒳 e n _ _ v)
  rw [TowerFibreMaps.dn_map hE, TowerFibreMaps.Fm_dn_eq_dn_comp, SemilinearInverseMaps.filtrationQuotientHom_comm_transition _ (hk i') h' h]
include hE in
theorem uU_fm_transition (n : ℕ) {i i' : ℕ} (h : i ≤ i') (h' : τ' i ≤ τ' i') (w) :
    uU e hb he hk' n i (fm (𝒳₀.F n) (quotientTransition M' h').1 w) = fm (𝒳.F n) (quotientTransition M h).1 (uU e hb he hk' n i' w) := by
  show TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) w) = ((𝒳.F n).map (ModuleCat.ofHom _)).hom (TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ w)
  rw [TowerFibreMaps.upm_Fm_eq_upm_comp, TowerFibreMaps.map_fibreUp hb hE, SemilinearInverseMaps.filtrationQuotientInvHom_comm_transition _ (hk' i') h' h]
include hE in
theorem uU_uD_eq_transition (n i : ℕ) (h : i ≤ τ (τ' i)) (v) :
    uU e hb he hk' n i (uD e he hk n (τ' i) v) = fm (𝒳.F n) (quotientTransition M h).1 v :=
  TowerFibreMaps.fibreUp_fibreDown hb hE n _ _ _ (SemilinearInverseMaps.filtrationQuotientHom_comp_invHom _ (hk' i) h) v
theorem uD_uU_eq_transition (n i : ℕ) (h : i ≤ τ' (τ i)) (w) :
    uD e he hk n i (uU e hb he hk' n (τ i) w) = fm (𝒳₀.F n) (quotientTransition M' h).1 w := by
  show TowerFibreMaps.dn 𝒳 e n _ _ (TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ w) = _
  rw [TowerFibreMaps.fibreDown_fibreUp, SemilinearInverseMaps.filtrationQuotientInvHom_comp_hom _ (hk i) h]; rfl
end
end SemilinearInverseMaps
end Classicality

end
end
section

noncomputable section
namespace Classicality
namespace QuotientSupportVanishing

variable {S S' : Type} [CommRing S] [CommRing S'] (ρ : S →+* S') (z : Ideal S') [z.IsPrime]

theorem not_zeroAt {M M' N : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] [AddCommGroup N] [Module S' N]
    (b : S) (hI : Isog b M M') (e : M' ≃+ N) (he : ∀ (s : S) x, e (s • x) = ρ s • e x) (hN : ¬ ZeroAt z N) (hb : ρ b ∉ z) :
    ¬ ZeroAt (z.comap ρ) M := by
  intro hM
  obtain ⟨k, φ, ψ, h1, h2⟩ := hI
  apply hN
  intro y
  obtain ⟨c, hc, hcy⟩ := hM (ψ (e.symm y))
  refine ⟨ρ (b ^ k * c), ?_, ?_⟩
  · rw [map_mul, map_pow]
    intro hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · exact hb (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h)
    · exact hc (Ideal.mem_comap.2 h)
  · have : (b ^ k * c) • e.symm y = 0 := by
      rw [mul_comm, mul_smul, ← h2, ← map_smul, hcy, map_zero]
    have h3 := he (b ^ k * c) (e.symm y)
    rw [this, map_zero, AddEquiv.apply_symm_apply] at h3
    exact h3.symm

theorem zeroAt_quot {M₁ M₂ M₃ M' N : Type} [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    [AddCommGroup M₃] [Module S M₃] [AddCommGroup M'] [Module S M'] [AddCommGroup N] [Module S' N]
    (f : M₁ →ₗ[S] M₂) (g : M₂ →ₗ[S] M₃) (hfg : LinearMap.range f = LinearMap.ker g)
    (b : S) (hI : Isog b M₃ M') (e : M' ≃+ N) (he : ∀ (s : S) x, e (s • x) = ρ s • e x)
    (c : S) (hc : ρ c ∉ z) (hcN : ∀ x : N, ρ c • x = 0) (hb : ρ b ∉ z) :
    ZeroAt (z.comap ρ) (M₂ ⧸ LinearMap.range f) := by
  obtain ⟨k, φ, ψ, h1, h2⟩ := hI
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H y =>
  refine ⟨b ^ k * c, ?_, ?_⟩
  · intro hm
    rw [Ideal.mem_comap, map_mul, map_pow] at hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · exact hb (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h)
    · exact hc h
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hfg, LinearMap.mem_ker]
    have h0 : c • φ (g y) = 0 := by
      apply e.injective
      rw [he, map_zero]; exact hcN _
    rw [map_smul, mul_comm, mul_smul, ← h1, ← map_smul, h0, map_zero]

end QuotientSupportVanishing
end Classicality
end
end
