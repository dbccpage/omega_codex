import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.KernelQuasiIsomorphism
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
section

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace KernelTowerMaps
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps SubTowerExactness TowerPullback

section
variable {A Γ Γ' 𝒢 σ Y Y' : Type} [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ Y] [MulAction Γ' Y']
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒳₀ : PrimeToPFunctor A Γ' U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (M : ProfiniteCoefficientModule A P.Δ) {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ)
  {τ : ∀ n X, (((𝒳.inf m.φ).F n).obj X).V →+ ((𝒳₀.F n).obj X).V} (hτ : SemilinearNatMap (𝒳.inf m.φ) 𝒳₀ (fun _ => Eq) τ)
  {τ' : ∀ n X, ((𝒳₀.F n).obj X).V →+ (((𝒳.inf m.φ).F n).obj X).V} (hτ' : SemilinearNatMap 𝒳₀ (𝒳.inf m.φ) (fun _ => Eq) τ')

theorem stratumRestriction_tr (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ) (v : ((𝒳.cy P InvariantDownwardFamily.all ℬ M).X n i').X j) (y) :
    (stratumRestriction m ((𝒳.tw P M).N n i) j (((𝒳.cy P InvariantDownwardFamily.all ℬ M).tr n h).f j v)).1 y =
      ((𝒳.tw P M).tr n h).hom ((stratumRestriction m ((𝒳.tw P M).N n i') j v).1 y) := by
  exact (stratumRestriction_val m _ j _ y).trans ((coefficientChangeMap_val₂ _ j v _).trans (congrArg _ (stratumRestriction_val m _ j v y).symm))

def kTow : ComplexTower₂ fun n => MvPolynomial σ (R n) :=
  subTw (𝒳.cy P InvariantDownwardFamily.all ℬ M) (fun n i j => kSub m ((𝒳.tw P M).N n i) j)
    (fun n i j v hv => ((kernelComplex m ((𝒳.tw P M).N n i)).d j ⟨v, hv⟩).2)
    (fun n i i' h j v hv => by
      show stratumRestriction m _ j _ = 0
      refine Subtype.ext (funext fun y => ?_)
      rw [stratumRestriction_tr, show stratumRestriction m _ j v = 0 from hv]; exact map_zero _)

def cSub (n i j : ℕ) : Submodule (MvPolynomial σ (R n)) (((𝒳.cy P InvariantDownwardFamily.all ℬ M).X n i).X j) :=
  (LinearMap.range ((coefficientChangeMap InvariantDownwardFamily.all ℬ' (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i)).f j)).comap (stratumRestriction m ((𝒳.tw P M).N n i) j)

theorem coefficientChangeMap_towerInducedToRes_val (n i j : ℕ) (e : (cyC InvariantDownwardFamily.all ℬ' ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).N n i)).X j) (y) :
    ((coefficientChangeMap InvariantDownwardFamily.all ℬ' (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i)).f j e).1 y = (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i).hom (e.1 y) :=
  coefficientChangeMap_val₂ (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i) j e y

def cTow : ComplexTower₂ fun n => MvPolynomial σ (R n) :=
  subTw (𝒳.cy P InvariantDownwardFamily.all ℬ M) (cSub 𝒳 𝒳₀ P M m hτ')
    (fun n i j v hv => by
      obtain ⟨e, he⟩ := LinearMap.mem_range.1 hv
      refine LinearMap.mem_range.2 ⟨(cyC InvariantDownwardFamily.all ℬ' _).d j e, ?_⟩
      rw [(coefficientChangeMap InvariantDownwardFamily.all ℬ' _).comm, he]
      exact (stratumRestriction_d m _ j v).symm)
    (fun n i i' h j v hv => by
      obtain ⟨e, he⟩ := LinearMap.mem_range.1 hv
      refine LinearMap.mem_range.2 ⟨(((𝒳₀.tw (P.comapGlobalGroup m.φ) M).cy InvariantDownwardFamily.all ℬ').tr n h).f j e, Subtype.ext (funext fun y => ?_)⟩
      refine (coefficientChangeMap_towerInducedToRes_val 𝒳 𝒳₀ P M m hτ' n i j _ y).trans ?_
      refine Eq.trans ?_ (stratumRestriction_tr 𝒳 P M m n h j v y).symm
      refine (congrArg _ (coefficientChangeMap_val₂ _ j e y)).trans ?_
      refine (tauR'_tr 𝒳 𝒳₀ P M m hτ' n h _).trans ?_
      exact congrArg (((𝒳.tw P M).tr n h).hom)
        ((coefficientChangeMap_towerInducedToRes_val 𝒳 𝒳₀ P M m hτ' n i' j e y).symm.trans (congrArg (fun c => c.1 y) he)))

def kernelTowerIncl : (kTow 𝒳 P M m).Hom (cTow 𝒳 𝒳₀ P M m hτ') :=
  subTowerCodRestrict subTowerIncl fun n i j v => LinearMap.mem_range.2 ⟨0, by rw [map_zero]; exact v.2.symm⟩

def gTow : (cTow 𝒳 𝒳₀ P M m hτ').Hom ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).cy InvariantDownwardFamily.all ℬ') :=
  subTowerRestrict (towerPullback₂ (morA m) (𝒳.tw P M) (𝒳₀.tw (P.comapGlobalGroup m.φ) M) (towerResToInduced 𝒳 𝒳₀ P M m hτ) fun n _ _ h v => towerResToInduced_tr 𝒳 𝒳₀ P M m hτ n h v)

def jTow : (cTow 𝒳 𝒳₀ P M m hτ').Hom (𝒳.cy (Y := Y) P InvariantDownwardFamily.all InvariantDownwardFamily.emp M) :=
  subTowerRestrict ((𝒳.tw P M).rel (𝒜 := InvariantDownwardFamily.all) (ℬ := ℬ) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x)

def morToAllEmpty : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') InvariantDownwardFamily.emp (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp :=
  ⟨m.φ, m.ψ, m.eqv, fun _ _ => trivial, fun _ _ h => h⟩

def hTow : (𝒳.cy (Y := Y) P InvariantDownwardFamily.all InvariantDownwardFamily.emp M).Hom ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).cy (Y := Y') InvariantDownwardFamily.all InvariantDownwardFamily.emp) :=
  towerPullback₂ (morToAllEmpty m) (𝒳.tw P M) (𝒳₀.tw (P.comapGlobalGroup m.φ) M) (towerResToInduced 𝒳 𝒳₀ P M m hτ) fun n _ _ h v => towerResToInduced_tr 𝒳 𝒳₀ P M m hτ n h v
end

end KernelTowerMaps
end IntegralDuality

end

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace KernelTowerQuasiIso
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps SubTowerExactness TowerPullback KernelTowerMaps

section
variable {A Γ Γ' 𝒢 σ Y Y' : Type} [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ Y] [MulAction Γ' Y']
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒳₀ : PrimeToPFunctor A Γ' U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (M : ProfiniteCoefficientModule A P.Δ) {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ)
  {τ : ∀ n X, (((𝒳.inf m.φ).F n).obj X).V →+ ((𝒳₀.F n).obj X).V} (hτ : SemilinearNatMap (𝒳.inf m.φ) 𝒳₀ (fun _ => Eq) τ)
  {τ' : ∀ n X, ((𝒳₀.F n).obj X).V →+ (((𝒳.inf m.φ).F n).obj X).V} (hτ' : SemilinearNatMap 𝒳₀ (𝒳.inf m.φ) (fun _ => Eq) τ')

theorem gTow_val (n i j : ℕ) (c : ((cTow 𝒳 𝒳₀ P M m hτ').X n i).X j) (y) :
    (((gTow 𝒳 𝒳₀ P M m hτ hτ').f n i).f j c).1 y = (towerResToInduced 𝒳 𝒳₀ P M m hτ n i).hom ((stratumRestriction m _ j c.1).1 y) := by
  refine (cyM_val (morA m) (towerResToInduced 𝒳 𝒳₀ P M m hτ n i) j c.1 y).trans ?_
  rw [if_pos (show (allFreeFamily Γ' Y').mem (Set.range y) from trivial)]
  exact congrArg _ (stratumRestriction_val m _ j c.1 y).symm

theorem gTow_kernelTowerIncl (n i j : ℕ) (k : ((kTow 𝒳 P M m).X n i).X j) :
    ((gTow 𝒳 𝒳₀ P M m hτ hτ').f n i).f j (((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i).f j k) = 0 :=
  Subtype.ext (funext fun y => by
    refine (gTow_val 𝒳 𝒳₀ P M m hτ hτ' n i j _ y).trans ?_
    have h0 : (stratumRestriction m _ j k.1).1 y = 0 := congrArg (fun v => v.1 y) (show stratumRestriction m _ j k.1 = 0 from k.2)
    exact (congrArg _ h0).trans (map_zero _))

theorem kernelTowerIncl_injective (n i j : ℕ) : Function.Injective (((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i).f j) := by
  intro a b h
  have := congrArg (fun x => x.1) h
  exact Subtype.ext this

variable (hττ : ∀ n X v, τ n X (τ' n X v) = v)
include hττ

theorem towerResToInduced_towerInducedToRes (n i : ℕ) (e) : (towerResToInduced 𝒳 𝒳₀ P M m hτ n i).hom ((towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i).hom e) = e :=
  Subtype.ext (funext fun g => hττ n _ _)

theorem gTow_surjective (hms : m.Strat) (n i j : ℕ) : Function.Surjective (((gTow 𝒳 𝒳₀ P M m hτ hτ').f n i).f j) := by
  intro e
  let w := (coefficientChangeMap InvariantDownwardFamily.all ℬ' (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i)).f j e
  obtain ⟨c, hc⟩ := ext_coch m.φ m.ψ m.eqv hms.injG hms.injY (allFreeFamily Γ Y) ℬ.fr (allFreeFamily Γ' Y') ℬ'.fr ((𝒳.tw P M).N n i) j w
    (fun y' _ hB => ⟨trivial, fun h => hB ((fr_mem ℬ' y').2 (hms.iffB _ ((fr_mem_range_tmap_iff m.φ m.ψ ℬ y').1 h)))⟩)
  have hp : stratumRestriction m _ j c = w := Subtype.ext (funext fun y' => by
    rw [stratumRestriction_val]
    have := hc 1 y'
    rw [one_smul, map_one] at this
    exact this)
  refine ⟨⟨c, LinearMap.mem_range.2 ⟨e, hp.symm⟩⟩, Subtype.ext (funext fun y => ?_)⟩
  refine (gTow_val 𝒳 𝒳₀ P M m hτ hτ' n i j _ y).trans ?_
  show (towerResToInduced 𝒳 𝒳₀ P M m hτ n i).hom ((stratumRestriction m _ j c).1 y) = e.1 y
  rw [hp]
  exact (congrArg _ (coefficientChangeMap_val₂ _ j e y)).trans (towerResToInduced_towerInducedToRes 𝒳 𝒳₀ P M m hτ hτ' hττ n i _)

theorem exists_kernelTowerIncl_eq_of_gTow_eq_zero (n i j : ℕ) (c : ((cTow 𝒳 𝒳₀ P M m hτ').X n i).X j)
    (hc : ((gTow 𝒳 𝒳₀ P M m hτ hτ').f n i).f j c = 0) : ∃ k, ((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i).f j k = c := by
  obtain ⟨e, he⟩ := LinearMap.mem_range.1 c.2
  have he0 : e = 0 := Subtype.ext (funext fun y => by
    have h1 := (gTow_val 𝒳 𝒳₀ P M m hτ hτ' n i j c y).symm.trans (congrArg (fun v => v.1 y) hc)
    have h2 : (stratumRestriction m _ j c.1).1 y = (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i).hom (e.1 y) :=
      (congrArg (fun v => v.1 y) he).symm.trans (coefficientChangeMap_towerInducedToRes_val 𝒳 𝒳₀ P M m hτ' n i j e y)
    exact (towerResToInduced_towerInducedToRes 𝒳 𝒳₀ P M m hτ hτ' hττ n i _).symm.trans ((congrArg _ h2.symm).trans h1))
  have hk : c.1 ∈ kSub m ((𝒳.tw P M).N n i) j := by
    show stratumRestriction m _ j c.1 = 0
    exact he.symm.trans ((congrArg _ he0).trans (map_zero _))
  exact ⟨⟨c.1, hk⟩, rfl⟩

variable (hsurj : ∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective ((𝒳.tw P M).tr n h).hom)
include hsurj

omit hττ in
theorem kTow_onto : (kTow 𝒳 P M m).Onto U := by
  intro i i' h
  filter_upwards [hsurj i i' h] with n hn
  intro j c
  obtain ⟨c', hc', hz⟩ := lift_coch (allFreeFamily Γ Y) ℬ.fr ((𝒳.tw P M).tr n h) hn j c.1
  have hk : c' ∈ kSub m ((𝒳.tw P M).N n i') j := by
    show stratumRestriction m _ j c' = 0
    refine Subtype.ext (funext fun y' => ?_)
    refine (stratumRestriction_val m _ j c' y').trans (hz _ ?_)
    exact (stratumRestriction_val m _ j c.1 y').symm.trans (congrArg (fun v => v.1 y') (show stratumRestriction m _ j c.1 = 0 from c.2))
  exact ⟨⟨c', hk⟩, Subtype.ext (Subtype.ext (funext fun y =>
    (coefficientChangeMap_val₂ (ℬ := ℬ) ((𝒳.tw P M).tr n h) j c' y).trans (hc' y)))⟩

include hτ in
theorem cTow_onto (hms : m.Strat) (h₃ : ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).cy InvariantDownwardFamily.all ℬ').Onto U) : (cTow 𝒳 𝒳₀ P M m hτ').Onto U :=
  onto_mid U (fun n i => (kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i) (fun n _ _ h j v => (kernelTowerIncl 𝒳 𝒳₀ P M m hτ').comm n h j v)
    (fun n i => (gTow 𝒳 𝒳₀ P M m hτ hτ').f n i) (fun n _ _ h j v => (gTow 𝒳 𝒳₀ P M m hτ hτ').comm n h j v)
    (gTow_surjective 𝒳 𝒳₀ P M m hτ hτ' hττ hms) (exists_kernelTowerIncl_eq_of_gTow_eq_zero 𝒳 𝒳₀ P M m hτ hτ' hττ) (kTow_onto 𝒳 P M m hsurj) h₃

omit hsurj in
include hτ in
theorem cTow_bdd (hms : m.Strat) (h₁ : (kTow 𝒳 P M m).Bdd U) (h₃ : ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).cy InvariantDownwardFamily.all ℬ').Bdd U) :
    (cTow 𝒳 𝒳₀ P M m hτ').Bdd U :=
  bdd_mid U (fun n i => (kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i) (fun n i => (gTow 𝒳 𝒳₀ P M m hτ hτ').f n i)
    (kernelTowerIncl_injective 𝒳 𝒳₀ P M m hτ') (gTow_surjective 𝒳 𝒳₀ P M m hτ hτ' hττ hms) (exists_kernelTowerIncl_eq_of_gTow_eq_zero 𝒳 𝒳₀ P M m hτ hτ' hττ) h₁ h₃

omit hsurj in
theorem kernelTowerIncl_shortExact (hms : m.Strat) : ComplexTower₂.Ses U (kernelTowerIncl 𝒳 𝒳₀ P M m hτ') (gTow 𝒳 𝒳₀ P M m hτ hτ') :=
  shortExact_of_termwise_exact U (fun n i => (kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i) (fun n _ _ h j v => (kernelTowerIncl 𝒳 𝒳₀ P M m hτ').comm n h j v)
    (fun n i => (gTow 𝒳 𝒳₀ P M m hτ hτ').f n i) (fun n _ _ h j v => (gTow 𝒳 𝒳₀ P M m hτ hτ').comm n h j v)
    (gTow_kernelTowerIncl 𝒳 𝒳₀ P M m hτ hτ') (gTow_surjective 𝒳 𝒳₀ P M m hτ hτ' hττ hms) (exists_kernelTowerIncl_eq_of_gTow_eq_zero 𝒳 𝒳₀ P M m hτ hτ' hττ)
    (kernelTowerIncl_injective 𝒳 𝒳₀ P M m hτ')
end

section
variable {A Γ Γ' 𝒢 σ Y Y' : Type} [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ Y] [MulAction Γ' Y']
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (M : ProfiniteCoefficientModule A P.Δ) {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ) (hle : ℬ.FamilyLe 𝒮)

def toKernelTower : (𝒳.cy P InvariantDownwardFamily.all 𝒮 M).Hom (kTow 𝒳 P M m) where
  σ := id
  mono := monotone_id
  f n i := toKernelComplex m ((𝒳.tw P M).N n i) hle
  comm n i i' h j v := Subtype.ext (Subtype.ext (funext fun y => by
    refine (congrArg (fun f => f y) (toKernelComplex_val m ((𝒳.tw P M).N n i) hle j _)).trans ?_
    refine (coefficientChangeMap_val₂ (ℬ := 𝒮) ((𝒳.tw P M).tr n h) j v y).trans ?_
    refine Eq.trans ?_ (coefficientChangeMap_val₂ (ℬ := ℬ) ((𝒳.tw P M).tr n h) j _ y).symm
    exact congrArg _ (congrArg (fun f => f y) (toKernelComplex_val m ((𝒳.tw P M).N n i') hle j v)).symm))

theorem toKernelTower_quasiIso (hE : Elem) (hS : StratumRestrictionSurjective) (hI : StrataRestrictionInjective) (hms : m.Strat)
    (hcov : ∀ B : Set Y, B.Finite → B.Nonempty → 𝒮.mem B → ¬ ℬ.mem B → ∃ γ : Γ, (γ • ·) '' B ⊆ Set.range m.ψ) :
    (toKernelTower 𝒳 P M m hle).IsEventualQuasiIso U :=
  ⟨rfl, fun i => Eventually.of_forall fun n j => hm_inclK_bijective m _ hle hE hS hI hms hcov j⟩
end

end KernelTowerQuasiIso
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace TowerHomComposition
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison TowerPullback

section
variable {T Γ₁ Γ₂ Γ₃ Y₁ Y₂ Y₃ : Type} [CommRing T] [Group Γ₁] [Group Γ₂] [Group Γ₃] [MulAction Γ₁ Y₁]
  [MulAction Γ₂ Y₂] [MulAction Γ₃ Y₃] {𝒜₁ ℬ₁ : InvariantDownwardFamily Γ₁ Y₁} {ℬ₂ : InvariantDownwardFamily Γ₂ Y₂} {ℬ₃ : InvariantDownwardFamily Γ₃ Y₃}

theorem cyM_comp (m₁ : Mor InvariantDownwardFamily.all ℬ₂ 𝒜₁ ℬ₁) (m₂ : Mor InvariantDownwardFamily.all ℬ₃ InvariantDownwardFamily.all ℬ₂) (m₃ : Mor InvariantDownwardFamily.all ℬ₃ 𝒜₁ ℬ₁)
    (hφ : ∀ g, m₃.φ g = m₁.φ (m₂.φ g)) (hψ : ∀ y, m₃.ψ y = m₁.ψ (m₂.ψ y)) {N₁ : Rep.{0} T Γ₁} {N₂ : Rep.{0} T Γ₂}
    {N₃ : Rep.{0} T Γ₃} (u₁ : Rep.res m₁.φ N₁ ⟶ N₂) (u₂ : Rep.res m₂.φ N₂ ⟶ N₃) (u₃ : Rep.res m₃.φ N₁ ⟶ N₃)
    (hu : ∀ v, u₃.hom v = u₂.hom (u₁.hom v)) (j : ℕ) (c : (cyC 𝒜₁ ℬ₁ N₁).X j) :
    (cyM m₂ u₂).f j ((cyM m₁ u₁).f j c) = (cyM m₃ u₃).f j c := Subtype.ext (funext fun y => by
  have e1 : ∀ {α : Type} [Zero α] (a : α) (p : Prop) [Decidable p], p → (if p then a else 0) = a := fun a p _ h => if_pos h
  rw [cyM_val, cyM_val, cyM_val]
  have t3 : (InvariantDownwardFamily.all : InvariantDownwardFamily Γ₃ Y₃).fr.mem (Set.range y) := trivial
  have t2 : (InvariantDownwardFamily.all : InvariantDownwardFamily Γ₂ Y₂).fr.mem (Set.range (tupleMap m₂.φ m₂.ψ y)) := trivial
  refine (e1 _ _ t3).trans (Eq.trans ?_ (e1 _ _ t3).symm)
  refine (congrArg u₂.hom (e1 _ _ t2)).trans ?_
  rw [hu]
  have ht : tupleMap m₁.φ m₁.ψ (tupleMap m₂.φ m₂.ψ y) = tupleMap m₃.φ m₃.ψ y :=
    funext fun i => Prod.ext (hφ _).symm (hψ _).symm
  rw [ht])
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)

def homComp {T₁ T₂ T₃ : ComplexTower₂ R} (g : T₂.Hom T₃) (f : T₁.Hom T₂) : T₁.Hom T₃ where
  σ i := f.σ (g.σ i)
  mono _ _ h := f.mono (g.mono h)
  f n i := (g.f n i).comp (f.f n (g.σ i))
  comm n _ _ h j v := by
    show (g.f n _).f j ((f.f n _).f j ((T₁.tr n (f.mono (g.mono h))).f j v)) = _
    rw [f.comm n (g.mono h) j v, g.comm n h j]; rfl

theorem lm_comp (hL : T.TwLaw) {T₁ T₂ T₃ : ComplexTower₂ R} (g : T₂.Hom T₃) (f : T₁.Hom T₂) (j : ℕ) (x : T₁.L U j) :
    g.lm U j (f.lm U j x) = (homComp g f).lm U j x :=
  comp_lm U hL f g (homComp g f) (fun i => ⟨_, le_refl _, le_refl _, fun n j v => rfl⟩) j x

theorem lm_comp_eq (hL : T.TwLaw) {T₁ T₂ T₃ T₂' : ComplexTower₂ R} (g : T₂.Hom T₃) (f : T₁.Hom T₂) (g' : T₂'.Hom T₃)
    (f' : T₁.Hom T₂') (hσ : ∀ i, f.σ (g.σ i) = i) (hσ' : ∀ i, f'.σ (g'.σ i) = i)
    (H : ∀ n i j v, ((homComp g f).f n i).f j ((T₁.tr n (hσ i).le).f j v) =
      ((homComp g' f').f n i).f j ((T₁.tr n (hσ' i).le).f j v)) (j : ℕ) (x : T₁.L U j) :
    g.lm U j (f.lm U j x) = g'.lm U j (f'.lm U j x) := by
  rw [lm_comp U hL g' f']
  exact comp_lm U hL f g (homComp g' f') (fun i => ⟨i, (hσ i).le, (hσ' i).le, fun n j v => H n i j v⟩) j x

theorem cone_eq {S : Type} [CommRing S] {C₁ C₂ C₃ C₂' : NonnegCochainComplex S} {φ₁ : NonnegCochainMap C₁ C₁} {φ₂ : NonnegCochainMap C₂ C₂}
    {φ₃ : NonnegCochainMap C₃ C₃} {φ₂' : NonnegCochainMap C₂' C₂'} (a : NonnegCochainMap C₁ C₂) (b : NonnegCochainMap C₂ C₃) (a' : NonnegCochainMap C₁ C₂')
    (b' : NonnegCochainMap C₂' C₃) (ha : ∀ j v, a.f j (φ₁.f j v) = φ₂.f j (a.f j v)) (hb : ∀ j v, b.f j (φ₂.f j v) = φ₃.f j (b.f j v))
    (ha' : ∀ j v, a'.f j (φ₁.f j v) = φ₂'.f j (a'.f j v)) (hb' : ∀ j v, b'.f j (φ₂'.f j v) = φ₃.f j (b'.f j v))
    (H : ∀ j v, b.f j (a.f j v) = b'.f j (a'.f j v)) (j : ℕ) (w : (C₁.cone φ₁).X j) :
    (NonnegCochainMap.coneMap b hb).f j ((NonnegCochainMap.coneMap a ha).f j w) = (NonnegCochainMap.coneMap b' hb').f j ((NonnegCochainMap.coneMap a' ha').f j w) := by
  obtain ⟨x, y⟩ := w
  cases j with
  | zero => exact Prod.ext (H 0 x) rfl
  | succ k => exact Prod.ext (H (k + 1) x) (H k y)
end

end TowerHomComposition
end IntegralDuality

end

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace RelativeTowerRestriction
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps SubTowerExactness TowerPullback KernelTowerMaps KernelTowerQuasiIso TowerInclusionQuasiIso TowerRestrictionQuasiIso TowerHomComposition AdditiveTowerMapLimit TowerRestrictScalarsCone

abbrev towerRelToAbsolute {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒩 : RepTower R Γ) (ℬ : InvariantDownwardFamily Γ Y) :
    (𝒩.cy InvariantDownwardFamily.all ℬ).Hom (𝒩.cy (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp) :=
  𝒩.rel (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ := ℬ) (𝒜' := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ' := (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y)) (fun _ x => x)
    fun _ _ x => False.elim x

def homRes {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R' n →+* R n) {T T' : ComplexTower₂ R}
    (φ : T.Hom T') : (T.res ρ).Hom (T'.res ρ) where
  σ := φ.σ
  mono := φ.mono
  f n i := cochainMapRestrictScalars (ρ n) (φ.f n i)
  comm := φ.comm

theorem cone_eq1 {S : Type} [CommRing S] {C₁ C₂ C₃ : NonnegCochainComplex S} {φ₁ : NonnegCochainMap C₁ C₁} {φ₂ : NonnegCochainMap C₂ C₂} {φ₃ : NonnegCochainMap C₃ C₃}
    (a : NonnegCochainMap C₁ C₂) (b : NonnegCochainMap C₂ C₃) (c : NonnegCochainMap C₁ C₃) (ha : ∀ j v, a.f j (φ₁.f j v) = φ₂.f j (a.f j v))
    (hb : ∀ j v, b.f j (φ₂.f j v) = φ₃.f j (b.f j v)) (hc : ∀ j v, c.f j (φ₁.f j v) = φ₃.f j (c.f j v))
    (H : ∀ j v, b.f j (a.f j v) = c.f j v) (j : ℕ) (w : (C₁.cone φ₁).X j) :
    (NonnegCochainMap.coneMap b hb).f j ((NonnegCochainMap.coneMap a ha).f j w) = (NonnegCochainMap.coneMap c hc).f j w := by
  obtain ⟨x, y⟩ := w
  cases j with
  | zero => exact Prod.ext (H 0 x) rfl
  | succ k => exact Prod.ext (H (k + 1) x) (H k y)

theorem mulC_comm {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (a : NonnegCochainMap C C') (b : S) :
    ∀ j v, a.f j ((mulC C b).f j v) = (mulC C' b).f j (a.f j v) := fun j v => by simp [mulC]

section
variable {A Γ Γ' 𝒢 σ Y Y' : Type} [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ Y] [MulAction Γ' Y']
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒳₀ : PrimeToPFunctor A Γ' U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (M : ProfiniteCoefficientModule A P.Δ) {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ)
  {τ : ∀ n X, (((𝒳.inf m.φ).F n).obj X).V →+ ((𝒳₀.F n).obj X).V} (hτ : SemilinearNatMap (𝒳.inf m.φ) 𝒳₀ (fun _ => Eq) τ)
  {τ' : ∀ n X, ((𝒳₀.F n).obj X).V →+ (((𝒳.inf m.φ).F n).obj X).V} (hτ' : SemilinearNatMap 𝒳₀ (𝒳.inf m.φ) (fun _ => Eq) τ')
  (θ : ∀ n, MvPolynomial σ (R n))

abbrev kernelTowerToAbsolute : (kTow 𝒳 P M m).Hom (𝒳.cy (Y := Y) P InvariantDownwardFamily.all InvariantDownwardFamily.emp M) := subTowerRestrict (towerRelToAbsolute (𝒳.tw P M) ℬ)

theorem cone_lm_kernelTowerIncl_toKernelTower (hL : T.TwLaw) (hle : ℬ.FamilyLe 𝒮) (q : ℕ) (x) :
    ((jTow 𝒳 𝒳₀ P M m hτ').cone θ).lm U q (((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').cone θ).lm U q (((toKernelTower 𝒳 P M m hle).cone θ).lm U q x)) =
      ((towerRelToAbsolute (𝒳.tw P M) 𝒮).cone θ).lm U q x := by
  rw [comp_lm U hL ((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').cone θ) ((jTow 𝒳 𝒳₀ P M m hτ').cone θ) ((kernelTowerToAbsolute 𝒳 P M m).cone θ)
    (fun i => ⟨i, le_refl _, le_refl _, fun n j v => cone_eq1 ((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').f n i) ((jTow 𝒳 𝒳₀ P M m hτ').f n i)
      ((kernelTowerToAbsolute 𝒳 P M m).f n i) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (fun j c => rfl) j _⟩)]
  refine comp_lm U hL ((toKernelTower 𝒳 P M m hle).cone θ) ((kernelTowerToAbsolute 𝒳 P M m).cone θ) ((towerRelToAbsolute (𝒳.tw P M) 𝒮).cone θ)
    (fun i => ⟨i, le_refl _, le_refl _, fun n j v => cone_eq1 ((toKernelTower 𝒳 P M m hle).f n i) ((kernelTowerToAbsolute 𝒳 P M m).f n i)
      ((towerRelToAbsolute (𝒳.tw P M) 𝒮).f n i) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (fun j c => ?_) j _⟩) q x
  exact cyM_comp _ _ (Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ x => x)
    fun _ _ x => False.elim x) (fun _ => rfl) (fun _ => rfl) _ _ _ (fun _ => rfl) j c

def morFromAllEmpty : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') InvariantDownwardFamily.emp InvariantDownwardFamily.all ℬ := ⟨m.φ, m.ψ, m.eqv, fun _ _ => trivial, fun _ _ h => h.elim⟩

theorem hg_eq (hL : T.TwLaw) (q : ℕ) (x) :
    ((hTow 𝒳 𝒳₀ P M m hτ).cone θ).lm U q (((jTow 𝒳 𝒳₀ P M m hτ').cone θ).lm U q x) =
      ((towerRelToAbsolute (𝒳₀.tw (P.comapGlobalGroup m.φ) M) ℬ').cone θ).lm U q (((gTow 𝒳 𝒳₀ P M m hτ hτ').cone θ).lm U q x) := by
  refine lm_comp_eq U hL _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun n i j v => cone_eq ((jTow 𝒳 𝒳₀ P M m hτ').f n i)
    ((hTow 𝒳 𝒳₀ P M m hτ).f n i) ((gTow 𝒳 𝒳₀ P M m hτ hτ').f n i) ((towerRelToAbsolute (𝒳₀.tw (P.comapGlobalGroup m.φ) M) ℬ').f n i)
    (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (fun j c => ?_) j _) q x
  refine (cyM_comp _ (morToAllEmpty m) (morFromAllEmpty m) (fun _ => rfl) (fun _ => rfl) _ _ (towerResToInduced 𝒳 𝒳₀ P M m hτ n i) (fun _ => rfl) j c.1).trans ?_
  exact (cyM_comp (morA m) _ (morFromAllEmpty m) (fun _ => rfl) (fun _ => rfl) (towerResToInduced 𝒳 𝒳₀ P M m hτ n i) _ _ (fun _ => rfl) j c.1).symm
end

end RelativeTowerRestriction
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace LimitMapBijection
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps TowerPullback TowerInclusionQuasiIso TowerRestrictionQuasiIso TowerHomComposition RelativeTowerRestriction AdditiveTowerMapLimit TowerRestrictScalarsCone

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)

theorem lm_bij (hL : T.TwLaw) {T T' : ComplexTower₂ R} (f : T.Hom T') (hf : f.IsEventualQuasiIso U) (θ : ∀ n, R n) (j : ℕ) :
    Function.Bijective ((f.cone θ).lm U j) :=
  ((hL R U).2.2.1 _ _ (f.cone θ) (((hL R U).2.2.1 _ _ f hf).2.2.2.2 θ)).1 j

theorem bdd_iff (hL : T.TwLaw) {T T' : ComplexTower₂ R} (f : T.Hom T') (hf : f.IsEventualQuasiIso U) : T.Bdd U ↔ T'.Bdd U :=
  ((hL R U).2.2.1 _ _ f hf).2.1
end

section
variable {R₁ R₂ : ℕ → Type} [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)] (U : Ultrafilter ℕ) (ρ : ∀ n, R₁ n →+* R₂ n)
  (hL : T.TwLaw) {E₀ E₁ : ComplexTower₂ R₁} {D : ComplexTower₂ R₂} (ιh : E₁.Hom E₀) (hι : ιh.IsEventualQuasiIso U) (rh : E₁.Hom (D.res ρ)) (hr : rh.IsEventualQuasiIso U)
  (θ : ∀ n, R₁ n) (q : ℕ)

def limitCohomologyConeEquiv : (E₀.cone θ).L U q ≃+ (D.cone fun n => ρ n (θ n)).L U q :=
  (LinearEquiv.ofBijective ((ιh.cone θ).lm U q) (lm_bij U hL ιh hι θ q)).symm.toAddEquiv.trans
    ((LinearEquiv.ofBijective ((rh.cone θ).lm U q) (lm_bij U hL rh hr θ q)).toAddEquiv.trans (lE U (coneRestrictTowerEquiv ρ D θ) q))

theorem limitCohomologyConeEquiv_apply (x) : limitCohomologyConeEquiv U ρ hL ιh hι rh hr θ q x =
    lE U (coneRestrictTowerEquiv ρ D θ) q ((rh.cone θ).lm U q ((LinearEquiv.ofBijective ((ιh.cone θ).lm U q) (lm_bij U hL ιh hι θ q)).symm x)) :=
  rfl

theorem limitCohomologyConeEquiv_smul (b : ∀ n, R₁ n) (x) :
    limitCohomologyConeEquiv U ρ hL ιh hι rh hr θ q (b • x) = (fun n => ρ n (b n) : ∀ n, R₂ n) • limitCohomologyConeEquiv U ρ hL ιh hι rh hr θ q x := by
  rw [limitCohomologyConeEquiv_apply, limitCohomologyConeEquiv_apply, LinearEquiv.map_smul, LinearMap.map_smul]
  exact lE_smul U (coneRestrictTowerEquiv ρ D θ) q b _
end

end LimitMapBijection
end IntegralDuality

end

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace LimitMapIdentities
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps TowerPullback TowerInclusionQuasiIso TowerRestrictionQuasiIso TowerHomComposition RelativeTowerRestriction LimitMapBijection AdditiveTowerMapLimit TowerRestrictScalarsCone

section
variable {A Γ' 𝒢 σ Y' : Type} [CommRing A] [Group Γ'] [Group 𝒢] [MulAction Γ' Y'] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (𝒳₁ 𝒳₀ : PrimeToPFunctor A Γ' U R) (𝒴 : PrimeToPFunctor A Γ' U R')
  (P' : HeckeMonoidDatum Γ' 𝒢 σ) (M : ProfiniteCoefficientModule A P'.Δ) (ρ : ∀ n, R n →+* R' n)
  {ι : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒳₀.F n).obj X).V} (hι : SemilinearNatMap 𝒳₁ 𝒳₀ (fun _ => Eq) ι)
  {r : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒴.F n).obj X).V} (hr : SemilinearNatMap 𝒳₁ 𝒴 (fun n x y => y = ρ n x) r)
  (ℬ' : InvariantDownwardFamily Γ' Y') (θ : ∀ n, MvPolynomial σ (R n))

theorem iotaTower_comm_towerRelToAbsolute (hL : T.TwLaw) (q : ℕ) (x) :
    ((iotaTower 𝒳₁ 𝒳₀ P' M hι InvariantDownwardFamily.all InvariantDownwardFamily.emp).cone θ).lm U q (((towerRelToAbsolute (𝒳₁.tw P' M) ℬ').cone θ).lm U q x) =
      ((towerRelToAbsolute (𝒳₀.tw P' M) ℬ').cone θ).lm U q (((iotaTower 𝒳₁ 𝒳₀ P' M hι InvariantDownwardFamily.all ℬ').cone θ).lm U q x) := by
  refine lm_comp_eq U hL _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun n i j v => cone_eq ((towerRelToAbsolute (𝒳₁.tw P' M) ℬ').f n i)
    ((iotaTower 𝒳₁ 𝒳₀ P' M hι InvariantDownwardFamily.all InvariantDownwardFamily.emp).f n i) ((iotaTower 𝒳₁ 𝒳₀ P' M hι InvariantDownwardFamily.all ℬ').f n i)
    ((towerRelToAbsolute (𝒳₀.tw P' M) ℬ').f n i) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n))
    (fun j c => ?_) j _) q x
  let m₃ := Mor.ofLe (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y')) (ℬ := ℬ') (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ x => x)
    fun _ _ x => False.elim x
  exact (cyM_comp _ _ m₃ (fun _ => rfl) (fun _ => rfl) _ _ (iotaInduced 𝒳₁ 𝒳₀ hι P' n (M.q i)) (fun _ => rfl) j c).trans
    (cyM_comp _ _ m₃ (fun _ => rfl) (fun _ => rfl) _ _ (iotaInduced 𝒳₁ 𝒳₀ hι P' n (M.q i)) (fun _ => rfl) j c).symm

theorem r_eq (hL : T.TwLaw) (q : ℕ) (x) :
    ((homRes (mvPolynomialRingChange ρ) (towerRelToAbsolute (𝒴.tw P' M) ℬ')).cone θ).lm U q (((rHom 𝒳₁ 𝒴 P' M ρ hr InvariantDownwardFamily.all ℬ').cone θ).lm U q x) =
      ((rHom 𝒳₁ 𝒴 P' M ρ hr InvariantDownwardFamily.all InvariantDownwardFamily.emp).cone θ).lm U q (((towerRelToAbsolute (𝒳₁.tw P' M) ℬ').cone θ).lm U q x) := by
  refine lm_comp_eq U hL _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun n i j v => cone_eq
    ((rHom 𝒳₁ 𝒴 P' M ρ hr InvariantDownwardFamily.all ℬ').f n i) ((homRes (mvPolynomialRingChange ρ) (towerRelToAbsolute (𝒴.tw P' M) ℬ')).f n i)
    ((towerRelToAbsolute (𝒳₁.tw P' M) ℬ').f n i) ((rHom 𝒳₁ 𝒴 P' M ρ hr InvariantDownwardFamily.all InvariantDownwardFamily.emp).f n i)
    (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (mulC_comm _ (θ n)) (fun j c => ?_) j _) q x
  refine Subtype.ext (funext fun y => ?_)
  exact (ite_hom (rInd 𝒳₁ 𝒴 P' ρ hr n (M.q i)) _ _).symm

theorem lE_eq (q : ℕ) (x) :
    ((towerRelToAbsolute (𝒴.tw P' M) ℬ').cone fun n => mvPolynomialRingChange ρ n (θ n)).lm U q (lE U (coneRestrictTowerEquiv (mvPolynomialRingChange ρ) ((𝒴.tw P' M).cy InvariantDownwardFamily.all ℬ') θ) q x) =
      lE U (coneRestrictTowerEquiv (mvPolynomialRingChange ρ) ((𝒴.tw P' M).cy (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') InvariantDownwardFamily.emp) θ) q
        (((homRes (mvPolynomialRingChange ρ) (towerRelToAbsolute (𝒴.tw P' M) ℬ')).cone θ).lm U q x) :=
  (lE_nat U (coneRestrictTowerEquiv (mvPolynomialRingChange ρ) ((𝒴.tw P' M).cy InvariantDownwardFamily.all ℬ') θ) (coneRestrictTowerEquiv (mvPolynomialRingChange ρ) ((𝒴.tw P' M).cy (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') InvariantDownwardFamily.emp) θ)
    _ _ ((homRes (mvPolynomialRingChange ρ) (towerRelToAbsolute (𝒴.tw P' M) ℬ')).cone θ).f ((homRes (mvPolynomialRingChange ρ) (towerRelToAbsolute (𝒴.tw P' M) ℬ')).cone θ).comm
    ((towerRelToAbsolute (𝒴.tw P' M) ℬ').cone fun n => mvPolynomialRingChange ρ n (θ n)).f ((towerRelToAbsolute (𝒴.tw P' M) ℬ').cone fun n => mvPolynomialRingChange ρ n (θ n)).comm
    (fun n i j v => by cases j <;> rfl) q x).symm
end

end LimitMapIdentities
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace SiegelStratumAssembly
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps SubTowerExactness TowerPullback KernelTowerMaps KernelTowerQuasiIso TowerInclusionQuasiIso TowerRestrictionQuasiIso TowerHomComposition RelativeTowerRestriction LimitMapBijection LimitMapIdentities AdditiveTowerMapLimit
  TowerRestrictScalarsCone

theorem sees_of {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    {Δ : Type} [Monoid Δ] (𝒳 : PrimeToPFunctor A Γ U R) (M : ProfiniteCoefficientModule A Δ) (h : IsTopologicallyNilpotentOn 𝒳.I M) : 𝒳.Sees M :=
  fun i => (h i).imp fun _ hk x hx v => hk (Submodule.smul_mem_smul hx trivial)

theorem siegel_stratum_data : Classicality.T.SiegelDataOfZigzag := by
  intro hLes hLaw hMaps A Γ Γ' 𝒢 σ Y Y' _ _ _ _ _ _ _ U R R' _ _ 𝒮 ℬ ℬ' m 𝒳 𝒴 ρ P M θ q hms hle hcov hZig hNil hBs _ hBy _
  obtain ⟨𝒳₀, 𝒳₁, τ, τ', ι, r, ⟨-, hI0, -⟩, ⟨-, hI1, -⟩, -, hτ, hτ', hττ, hι, hqb, hqe, hr, hbij⟩ := hZig
  have hIsRankOneSquareZero : IsTopologicallyNilpotentOn 𝒳₁.I M := by rw [hI1]; exact hNil
  have hSees0 : 𝒳₀.Sees (M : ProfiniteCoefficientModule A (P.comapGlobalGroup m.φ).Δ) := sees_of 𝒳₀ M (by rw [hI0]; exact hNil)
  have hsurj := ((hMaps A Γ 𝒢 σ Y U R 𝒳 P InvariantDownwardFamily.all ℬ).1 M (sees_of 𝒳 M hNil)).2.2.1
  have hOE := ((hMaps A Γ' 𝒢 σ Y' U R 𝒳₀ (P.comapGlobalGroup m.φ) InvariantDownwardFamily.all ℬ').1 M hSees0).1
  have hqs := toKernelTower_quasiIso (U := U) 𝒳 P M m hle elem stratumRestrictionSurjective_holds strataRestrictionInjective_holds hms hcov
  have hqib := iotaTower_quasiIso (U := U) 𝒳₁ 𝒳₀ (P.comapGlobalGroup m.φ) M hι InvariantDownwardFamily.all ℬ' hqb hIsRankOneSquareZero
  have hqie := iotaTower_quasiIso (U := U) 𝒳₁ 𝒳₀ (P.comapGlobalGroup m.φ) M hι InvariantDownwardFamily.all (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ' Y') hqe hIsRankOneSquareZero
  have hqrb := rHom_quasiIso (U := U) 𝒳₁ 𝒴 (P.comapGlobalGroup m.φ) M ρ hr InvariantDownwardFamily.all ℬ' hbij hIsRankOneSquareZero
  have hqre := rHom_quasiIso (U := U) 𝒳₁ 𝒴 (P.comapGlobalGroup m.φ) M ρ hr InvariantDownwardFamily.all (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ' Y') hbij hIsRankOneSquareZero
  have hBK : (kTow 𝒳 P M m).Bdd U := (bdd_iff U hLaw _ hqs).1 hBs
  have hBDR := ((hLaw (fun n => MvPolynomial σ (R' n)) U).2.2.2.2.2.2 (fun n => MvPolynomial σ (R n)) (mvPolynomialRingChange ρ)
    ((𝒴.tw (P.comapGlobalGroup m.φ) M).cy InvariantDownwardFamily.all ℬ')).1.1 hBy
  have hBE0 := (bdd_iff U hLaw _ hqib).1 ((bdd_iff U hLaw _ hqrb).2 hBDR)
  have hBC := cTow_bdd 𝒳 𝒳₀ P M m hτ hτ' hττ hms hBK hBE0
  have hOK := kTow_onto 𝒳 P M m hsurj
  have hOC := cTow_onto 𝒳 𝒳₀ P M m hτ hτ' hττ hsurj hms hOE
  have C5 := fun T : ComplexTower₂ fun n => MvPolynomial σ (R n) => (hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.2.1 T θ
  have hSes := (hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.2.2.1 _ _ _ _ _ θ (kernelTowerIncl_shortExact 𝒳 𝒳₀ P M m hτ hτ' hττ hms)
  obtain ⟨δ, -, hex⟩ := hLes (fun n => MvPolynomial σ (R n)) U _ _ _ _ _ hSes ((C5 _).1 hBK) ((C5 _).1 hBC)
    ((C5 _).1 hBE0) ((C5 _).2.1 hOK) ((C5 _).2.1 hOC) ((C5 _).2.1 hOE)
  let qsE := fun j => LinearEquiv.ofBijective (((toKernelTower 𝒳 P M m hle).cone θ).lm U j) (lm_bij U hLaw _ hqs θ j)
  let Φb := limitCohomologyConeEquiv U (mvPolynomialRingChange ρ) hLaw _ hqib _ hqrb θ q
  let Φe := limitCohomologyConeEquiv U (mvPolynomialRingChange ρ) hLaw _ hqie _ hqre θ q
  let gL := ((gTow 𝒳 𝒳₀ P M m hτ hτ').cone θ).lm U q
  have hΦb : ∀ (b : ∀ n, MvPolynomial σ (R n)) x, Φb.symm ((fun n => mvPolynomialRingChange ρ n (b n) : ∀ n, MvPolynomial σ (R' n)) • x) = b • Φb.symm x := fun b x => by
    apply Φb.injective
    rw [AddEquiv.apply_symm_apply, limitCohomologyConeEquiv_smul, AddEquiv.apply_symm_apply]
  refine ⟨((cTow 𝒳 𝒳₀ P M m hτ').cone θ).L U q, inferInstance, inferInstance,
    (((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').cone θ).lm U q).comp ((qsE q).toLinearMap), ((jTow 𝒳 𝒳₀ P M m hτ').cone θ).lm U q,
    { toFun := fun x => Φb (gL x)
      map_add' := fun x y => by rw [map_add, map_add]; try rfl
      map_smul' := fun b x => by rw [LinearMap.map_smul]; exact limitCohomologyConeEquiv_smul U (mvPolynomialRingChange ρ) hLaw _ hqib _ hqrb θ q b (gL x) },
    ((qsE (q + 1)).symm.toLinearMap.toAddMonoidHom).comp ((δ q).toAddMonoidHom.comp Φb.symm.toAddMonoidHom),
    { toFun := fun x => Φe (((hTow 𝒳 𝒳₀ P M m hτ).cone θ).lm U q x)
      map_add' := fun x y => by rw [map_add, map_add]; try rfl
      map_smul' := fun b x => by rw [LinearMap.map_smul]; exact limitCohomologyConeEquiv_smul U (mvPolynomialRingChange ρ) hLaw _ hqie _ hqre θ q b _ },
    fun x => cone_lm_kernelTowerIncl_toKernelTower 𝒳 𝒳₀ P M m hτ' θ hLaw hle q x, fun b x => ?_, fun y => ?_, fun z => ?_, fun x => ?_⟩
  · show (qsE (q + 1)).symm (δ q (Φb.symm ((fun n => mvPolynomialRingChange ρ n (b n) : ∀ n, MvPolynomial σ (R' n)) • x))) =
      b • (qsE (q + 1)).symm (δ q (Φb.symm x))
    refine (congrArg (fun w => (qsE (q + 1)).symm (δ q w)) (hΦb b x)).trans ?_
    rw [LinearMap.map_smul, LinearEquiv.map_smul]
  · show Φb (gL y) = 0 ↔ y ∈ LinearMap.range ((((kernelTowerIncl 𝒳 𝒳₀ P M m hτ').cone θ).lm U q).comp ((qsE q).toLinearMap))
    rw [AddEquiv.map_eq_zero_iff, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, (hex q).1]
    rfl
  · show (qsE (q + 1)).symm (δ q (Φb.symm z)) = 0 ↔ ∃ y, Φb (gL y) = z
    rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, ← (hex q).2.1, LinearMap.mem_range]
    exact exists_congr fun y => ⟨fun h => (congrArg Φb h).trans (Φb.apply_symm_apply z), fun h => by
      subst h; exact (Φb.symm_apply_apply _).symm⟩
  · show Φe (((hTow 𝒳 𝒳₀ P M m hτ).cone θ).lm U q (((jTow 𝒳 𝒳₀ P M m hτ').cone θ).lm U q x)) =
      ((towerRelToAbsolute (𝒴.tw (P.comapGlobalGroup m.φ) M) ℬ').cone fun n => mvPolynomialRingChange ρ n (θ n)).lm U q (Φb (gL x))
    rw [hg_eq 𝒳 𝒳₀ P M m hτ hτ' θ hLaw q x]
    set z := gL x
    let e1b := LinearEquiv.ofBijective (((iotaTower 𝒳₁ 𝒳₀ (P.comapGlobalGroup m.φ) M hι InvariantDownwardFamily.all ℬ').cone θ).lm U q) (lm_bij U hLaw _ hqib θ q)
    let e1e := LinearEquiv.ofBijective (((iotaTower 𝒳₁ 𝒳₀ (P.comapGlobalGroup m.φ) M hι InvariantDownwardFamily.all (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ' Y')).cone θ).lm U q)
      (lm_bij U hLaw _ hqie θ q)
    have key : ((towerRelToAbsolute (𝒳₁.tw (P.comapGlobalGroup m.φ) M) ℬ').cone θ).lm U q (e1b.symm z) =
        e1e.symm (((towerRelToAbsolute (𝒳₀.tw (P.comapGlobalGroup m.φ) M) ℬ').cone θ).lm U q z) := by
      apply e1e.injective
      rw [LinearEquiv.apply_symm_apply]
      show ((iotaTower 𝒳₁ 𝒳₀ (P.comapGlobalGroup m.φ) M hι InvariantDownwardFamily.all InvariantDownwardFamily.emp).cone θ).lm U q _ = _
      rw [iotaTower_comm_towerRelToAbsolute 𝒳₁ 𝒳₀ (P.comapGlobalGroup m.φ) M hι ℬ' θ hLaw q]
      exact congrArg _ (e1b.apply_symm_apply z)
    rw [limitCohomologyConeEquiv_apply, limitCohomologyConeEquiv_apply, lE_eq 𝒴 (P.comapGlobalGroup m.φ) M ρ ℬ' θ, r_eq 𝒳₁ 𝒴 (P.comapGlobalGroup m.φ) M ρ hr ℬ' θ hLaw q]
    exact congrArg _ (congrArg _ key.symm)

end SiegelStratumAssembly
end IntegralDuality

namespace IntegralDuality
theorem siegel_data_of_zigzag : Classicality.T.SiegelDataOfZigzag := SiegelStratumAssembly.siegel_stratum_data
end IntegralDuality

end

end
