import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace FramedDeformation
namespace SemilinearComplexHom₂
open Classicality

section hc
variable {S S' : Type} [CommRing S] [CommRing S'] {ρ : S →+* S'}

structure SemilinearCochainMap₂ (ρ : S →+* S') (C : NonnegCochainComplex S) (C' : NonnegCochainComplex S') : Type where
  f : ∀ j, C.X j →ₛₗ[ρ] C'.X j
  comm : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)

variable {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'}

def SemilinearCochainMap₂.cocycleMap₄ (F : SemilinearCochainMap₂ ρ C C') (j : ℕ) : LinearMap.ker (C.d j) →ₛₗ[ρ] LinearMap.ker (C'.d j) :=
  ((F.f j).comp (LinearMap.ker (C.d j)).subtype).codRestrict _ (fun v => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← F.comm, LinearMap.mem_ker.mp v.2, map_zero])

def SemilinearCochainMap₂.hmap (F : SemilinearCochainMap₂ ρ C C') (j : ℕ) : ComplexCohomology C j →ₛₗ[ρ] ComplexCohomology C' j :=
  Submodule.mapQ _ _ (F.cocycleMap₄ j) (by
    intro x hx
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
      simp [SemilinearCochainMap₂.cocycleMap₄, hx]
    | succ j =>
      simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      exact ⟨F.f j y, by simp [SemilinearCochainMap₂.cocycleMap₄, ← hy, F.comm]⟩)

theorem SemilinearCochainMap₂.cohomologyMap_mk₅ (F : SemilinearCochainMap₂ ρ C C') (j : ℕ) (v : LinearMap.ker (C.d j)) :
    F.hmap j (Submodule.Quotient.mk v) = Submodule.Quotient.mk (F.cocycleMap₄ j v) := rfl

theorem SemilinearCochainMap₂.cohomologyMap_bijective (F : SemilinearCochainMap₂ ρ C C') (hF : ∀ j, Function.Bijective (F.f j)) (j : ℕ) :
    Function.Bijective (F.hmap j) := by
  constructor
  · refine (injective_iff_map_eq_zero (F.hmap j)).2 fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have hx' : (Submodule.Quotient.mk (F.cocycleMap₄ j v) : NonnegCochainComplex.H C' j) = 0 := hx
      show (Submodule.Quotient.mk v : NonnegCochainComplex.H C j) = 0
      rw [Submodule.Quotient.mk_eq_zero] at hx' ⊢
      replace hx := hx'
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
      cases j with
      | zero =>
        simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
        exact (hF 0).1 (by rw [map_zero]; exact hx)
      | succ j =>
        simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
        obtain ⟨y, hy⟩ := hx
        obtain ⟨w, rfl⟩ := (hF j).2 y
        exact ⟨w, (hF (j + 1)).1 (by rw [F.comm]; exact hy)⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨w, hw⟩ := (hF j).2 v.1
      have hk : w ∈ LinearMap.ker (C.d j) := by
        rw [LinearMap.mem_ker]
        refine (hF (j + 1)).1 ?_
        rw [F.comm, hw, map_zero]
        exact LinearMap.mem_ker.mp v.2
      exact ⟨Submodule.Quotient.mk ⟨w, hk⟩, congrArg Submodule.Quotient.mk (Subtype.ext hw)⟩

theorem SemilinearCochainMap₂.cohomologyMap_naturality {D : NonnegCochainComplex S} {D' : NonnegCochainComplex S'} (F : SemilinearCochainMap₂ ρ C C') (G : SemilinearCochainMap₂ ρ D D') (g : NonnegCochainMap C D)
    (g' : NonnegCochainMap C' D') (h : ∀ j v, G.f j (g.f j v) = g'.f j (F.f j v)) (j : ℕ) (x : ComplexCohomology C j) :
    G.hmap j (hm g j x) = hm g' j (F.hmap j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h j v))

def SemilinearCochainMap₂.shiftedSemilinearMap (F : SemilinearCochainMap₂ ρ C C') : ∀ j, C.shX j →ₛₗ[ρ] C'.shX j
  | 0 => 0
  | j + 1 => F.f j

end hc
end SemilinearComplexHom₂
end FramedDeformation
end
end
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace FramedDeformation
namespace SemilinearTowerIso
open Classicality SemilinearComplexHom₂

section up
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n)

def piRingHomMap : (∀ n, R n) →+* ∀ n, R' n := RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom R n)

theorem piRingHom_apply₂ (b : ∀ n, R n) (n : ℕ) : piRingHomMap ρ b n = ρ n (b n) := rfl

variable {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (R n) (X n)] [∀ n, AddCommGroup (Y n)]
  [∀ n, Module (R' n) (Y n)]

def piS (g : ∀ n, X n →ₛₗ[ρ n] Y n) : (∀ n, X n) →ₛₗ[piRingHomMap ρ] (∀ n, Y n) where
  toFun x n := g n (x n)
  map_add' x y := funext fun n => by simp
  map_smul' c x := funext fun n => by
    show g n (c n • x n) = ρ n (c n) • g n (x n)
    exact map_smulₛₗ (g n) (c n) (x n)

variable (U : Ultrafilter ℕ)

def upS (g : ∀ n, X n →ₛₗ[ρ n] Y n) : UPr U R X →ₛₗ[piRingHomMap ρ] UPr U R' Y :=
  Submodule.mapQ _ _ (piS ρ g) fun x hx => by
    show ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
    filter_upwards [hx] with n h
    simp [h]

theorem ultraproductSemilinear_mk (g : ∀ n, X n →ₛₗ[ρ n] Y n) (x : ∀ n, X n) :
    upS ρ U g (Submodule.Quotient.mk x) = Submodule.Quotient.mk fun n => g n (x n) := rfl

theorem ultraproductSemilinear_bijective (g : ∀ n, X n →ₛₗ[ρ n] Y n) (hg : ∀ n, Function.Bijective (g n)) :
    Function.Bijective (upS ρ U g) := by
  constructor
  · refine (injective_iff_map_eq_zero (upS ρ U g)).2 fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [ultraproductSemilinear_mk, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      show ∀ᶠ n in (U : Filter ℕ), x n = 0
      have hx' : ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0 := hx
      filter_upwards [hx'] with n h
      exact (hg n).1 (by rw [h, map_zero])
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      refine ⟨Submodule.Quotient.mk fun n => Function.surjInv (hg n).2 (y n), ?_⟩
      rw [ultraproductSemilinear_mk]
      exact congrArg Submodule.Quotient.mk (funext fun n => Function.surjInv_eq (hg n).2 (y n))

end up

section tw
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n) (U : Ultrafilter ℕ)

structure SemilinearTowerIso₂ (T : ComplexTower₂ R) (T' : ComplexTower₂ R') : Type where
  F : ∀ n i, SemilinearCochainMap₂ (ρ n) (T.X n i) (T'.X n i)
  bij : ∀ n i j, Function.Bijective ((F n i).f j)
  tr : ∀ n i i' (h : i ≤ i') j v, (F n i).f j ((T.tr n h).f j v) = (T'.tr n h).f j ((F n i').f j v)

variable {ρ} {T : ComplexTower₂ R} {T' : ComplexTower₂ R'}

def SemilinearTowerIso₂.hU (E : SemilinearTowerIso₂ ρ T T') (j i : ℕ) : T.UltraproductCohomology₂ U j i →ₛₗ[piRingHomMap ρ] T'.UltraproductCohomology₂ U j i :=
  upS ρ U fun n => (E.F n i).hmap j

theorem ultraproductSemilinear_naturality {C D : ∀ n, NonnegCochainComplex (R n)} {C' D' : ∀ n, NonnegCochainComplex (R' n)} (F : ∀ n, SemilinearCochainMap₂ (ρ n) (C n) (C' n))
    (G : ∀ n, SemilinearCochainMap₂ (ρ n) (D n) (D' n)) (g : ∀ n, NonnegCochainMap (C n) (D n)) (g' : ∀ n, NonnegCochainMap (C' n) (D' n))
    (h : ∀ n j v, (G n).f j ((g n).f j v) = (g' n).f j ((F n).f j v)) (j : ℕ) (z : UPr U R fun n => ComplexCohomology (C n) j) :
    upS ρ U (fun n => (G n).hmap j) (ChangeOfWeight.Pk.upMap U (fun n => hm (g n) j) z) =
      ChangeOfWeight.Pk.upMap U (fun n => hm (g' n) j) (upS ρ U (fun n => (F n).hmap j) z) := by
  induction z using Submodule.Quotient.induction_on with
  | H z => exact congrArg Submodule.Quotient.mk (funext fun n => SemilinearCochainMap₂.cohomologyMap_naturality (F n) (G n) (g n) (g' n) (h n) j (z n))

def SemilinearTowerIso₂.lS (E : SemilinearTowerIso₂ ρ T T') (j : ℕ) : T.L U j →ₛₗ[piRingHomMap ρ] T'.L U j where
  toFun x := ⟨fun i => E.hU U j i (x.1 i), fun i i' h => by
    show upH U (fun n => T'.tr n h) j (E.hU U j i' (x.1 i')) = E.hU U j i (x.1 i)
    rw [← x.2 i i' h]
    exact (ultraproductSemilinear_naturality U (fun n => E.F n i') (fun n => E.F n i) (fun n => T.tr n h) (fun n => T'.tr n h)
      (fun n j v => E.tr n i i' h j v) j (x.1 i')).symm⟩
  map_add' x y := Subtype.ext (funext fun i => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun i => map_smulₛₗ (E.hU U j i) c (x.1 i))

theorem SemilinearTowerIso₂.lS_val_eq_hU (E : SemilinearTowerIso₂ ρ T T') (j : ℕ) (x : T.L U j) (i : ℕ) : (E.lS U j x).1 i = E.hU U j i (x.1 i) := rfl

theorem SemilinearTowerIso₂.hU_bij (E : SemilinearTowerIso₂ ρ T T') (j i : ℕ) : Function.Bijective (E.hU U j i) :=
  ultraproductSemilinear_bijective ρ U _ fun n => (E.F n i).cohomologyMap_bijective (E.bij n i) j

theorem SemilinearTowerIso₂.lS_bijective (E : SemilinearTowerIso₂ ρ T T') (j : ℕ) : Function.Bijective (E.lS U j) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (funext fun i => (E.hU_bij U j i).1 (congrArg (fun z : T'.L U j => z.1 i) hxy))
  · intro y
    let x : ∀ i, T.UltraproductCohomology₂ U j i := fun i => Function.surjInv (E.hU_bij U j i).2 (y.1 i)
    have hx : ∀ i, E.hU U j i (x i) = y.1 i := fun i => Function.surjInv_eq (E.hU_bij U j i).2 (y.1 i)
    refine ⟨⟨x, fun i i' h => (E.hU_bij U j i).1 ?_⟩, Subtype.ext (funext hx)⟩
    show E.hU U j i (upH U (fun n => T.tr n h) j (x i')) = E.hU U j i (x i)
    rw [hx i]
    refine (ultraproductSemilinear_naturality U (fun n => E.F n i') (fun n => E.F n i) (fun n => T.tr n h) (fun n => T'.tr n h)
      (fun n j v => E.tr n i i' h j v) j (x i')).trans ?_
    show upH U (fun n => T'.tr n h) j (E.hU U j i' (x i')) = y.1 i
    rw [hx i']
    exact y.2 i i' h

end tw
end SemilinearTowerIso
end FramedDeformation
end
end
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace FramedDeformation
namespace SemilinearCones
open Classicality SemilinearComplexHom₂ SemilinearTowerIso

section cone
variable {S S' : Type} [CommRing S] [CommRing S'] {ρ : S →+* S'} {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'}

def semilinearConeMap (F : SemilinearCochainMap₂ ρ C C') {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (h : ∀ j v, F.f j (φ.f j v) = φ'.f j (F.f j v)) :
    SemilinearCochainMap₂ ρ (C.cone φ) (C'.cone φ') where
  f j :=
    { toFun := fun p => (F.f j p.1, F.shiftedSemilinearMap j p.2)
      map_add' := fun p q => Prod.ext (map_add (F.f j) p.1 q.1) (map_add (F.shiftedSemilinearMap j) p.2 q.2)
      map_smul' := fun c p => Prod.ext (map_smulₛₗ (F.f j) c p.1) (map_smulₛₗ (F.shiftedSemilinearMap j) c p.2) }
  comm := by
    intro j v
    obtain ⟨a, b⟩ := v
    refine Prod.ext ?_ ?_
    · exact F.comm j a
    · cases j with
      | zero =>
        have h0 : C.shD 0 b = 0 := rfl
        have h1 : C'.shD 0 (F.shiftedSemilinearMap 0 b) = 0 := rfl
        show F.shiftedSemilinearMap 1 (C.shPhi φ 0 a + C.shD 0 b) = C'.shPhi φ' 0 (F.f 0 a) + C'.shD 0 (F.shiftedSemilinearMap 0 b)
        rw [h0, h1, add_zero, add_zero]
        exact h 0 a
      | succ k =>
        show F.f (k + 1) (φ.f (k + 1) a + -(C.d k) b) = φ'.f (k + 1) (F.f (k + 1) a) + -(C'.d k) (F.f k b)
        rw [map_add, map_neg, h, F.comm k b]

theorem semilinearConeMap_bijective (F : SemilinearCochainMap₂ ρ C C') {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'}
    (h : ∀ j v, F.f j (φ.f j v) = φ'.f j (F.f j v)) (hF : ∀ j, Function.Bijective (F.f j)) (j : ℕ) :
    Function.Bijective ((semilinearConeMap F h).f j) := by
  have hs : Function.Bijective (F.shiftedSemilinearMap j) := by
    cases j with
    | zero => exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
    | succ k => exact hF k
  exact (hF j).prodMap hs

theorem cone_terms (s b : S') (h : ∀ j (v : C'.X j), b • v = 0) (j : ℕ) (v : (C'.cone (mulC C' s)).X j) : b • v = 0 := by
  obtain ⟨a, c⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact h k c
end cone

section tw
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {ρ : ∀ n, R n →+* R' n} (U : Ultrafilter ℕ)
  {T : ComplexTower₂ R} {T' : ComplexTower₂ R'}

def TIso.cone (E : SemilinearTowerIso₂ ρ T T') (θ : ∀ n, R n) : SemilinearTowerIso₂ ρ (T.cone θ) (T'.cone (piRingHomMap ρ θ)) where
  F n i := semilinearConeMap (E.F n i) (φ := mulC _ (θ n)) (φ' := mulC _ (piRingHomMap ρ θ n)) fun j v => by
    show (E.F n i).f j (θ n • v) = ρ n (θ n) • (E.F n i).f j v
    exact map_smulₛₗ _ _ _
  bij n i j := semilinearConeMap_bijective _ _ (E.bij n i) j
  tr n i i' h j v := by
    obtain ⟨a, b⟩ := v
    refine Prod.ext (E.tr n i i' h j a) ?_
    cases j with
    | zero => rfl
    | succ k => exact E.tr n i i' h k b

theorem TIso.bdd (E : SemilinearTowerIso₂ ρ T T') : T.Bdd U → T'.Bdd U := fun hB i j => by
  obtain ⟨c, hc⟩ := hB i j
  refine ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨h1, h2⟩ := hn
  have hb := (E.F n i).cohomologyMap_bijective (E.bij n i) j
  exact ⟨Finite.of_surjective _ hb.2, by rw [← Nat.card_eq_of_bijective _ hb]; exact h2⟩

theorem TIso.killsCohomology_of_towerIso (E : SemilinearTowerIso₂ ρ T T') (j : ℕ) (g : ∀ n, R n) : T.KillsCohomology₂ U j g → T'.KillsCohomology₂ U j (piRingHomMap ρ g) := fun hK i => by
  filter_upwards [hK i] with n hn
  intro x
  obtain ⟨y, rfl⟩ := ((E.F n i).cohomologyMap_bijective (E.bij n i) j).2 x
  rw [piRingHom_apply₂, ← map_smulₛₗ, hn y, map_zero]

theorem TIso.nil (E : SemilinearTowerIso₂ ρ T T') (x : ∀ n, R n) : T.Nil U x → T'.Nil U (piRingHomMap ρ x) := fun hN i => by
  obtain ⟨e, he⟩ := hN i
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn
  intro j v
  obtain ⟨w, rfl⟩ := (E.bij n i j).2 v
  rw [piRingHom_apply₂, ← map_pow, ← map_smulₛₗ, hn j w, map_zero]

theorem kil_of_eventually_smul_eq_zero (j : ℕ) (b : ∀ n, R' n) (h : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (T'.X n i).X j), b n • v = 0) :
    T'.KillsCohomology₂ U j b := fun i => by
  filter_upwards [h i] with n hn
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    show b n • (Submodule.Quotient.mk v : NonnegCochainComplex.H _ j) = 0
    rw [← Submodule.Quotient.mk_smul, show b n • v = 0 from Subtype.ext (hn j v.1), Submodule.Quotient.mk_zero]
end tw
end SemilinearCones
end FramedDeformation
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace FramedDeformation
namespace RaD
open Classicality SemilinearComplexHom₂ SemilinearTowerIso SemilinearCones

section coch
variable {S S' Γ Y : Type} [CommRing S] [CommRing S'] [Group Γ] [MulAction Γ Y] {ρ : S →+* S'}
  {M : Rep.{0} S Γ} {M' : Rep.{0} S' Γ} (e : M'.V ≃+ M.V)

theorem symm_rho (hr : ∀ γ x, e (M'.ρ γ x) = M.ρ γ (e x)) (γ : Γ) (w : M.V) : e.symm (M.ρ γ w) = M'.ρ γ (e.symm w) :=
  e.injective (by rw [AddEquiv.apply_symm_apply, hr, AddEquiv.apply_symm_apply])

theorem symm_con (hc : ∀ r x, e (ρ r • x) = r • e x) (r : S) (w : M.V) : e.symm (r • w) = ρ r • e.symm w :=
  e.injective (by rw [AddEquiv.apply_symm_apply, hc, AddEquiv.apply_symm_apply])

variable (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

def cochainScalarMap (hr : ∀ γ x, e (M'.ρ γ x) = M.ρ γ (e x)) (hc : ∀ r x, e (ρ r • x) = r • e x) :
    SemilinearCochainMap₂ ρ (cyC 𝒜 ℬ M) (cyC 𝒜 ℬ M') where
  f j :=
    { toFun := fun f => ⟨fun y => e.symm (f.1 y), fun γ y => (congrArg e.symm (f.2.1 γ y)).trans (symm_rho e hr γ _),
        fun y h => (congrArg e.symm (f.2.2 y h)).trans (map_zero _)⟩
      map_add' := fun f g => Subtype.ext (funext fun y => map_add e.symm (f.1 y) (g.1 y))
      map_smul' := fun r f => Subtype.ext (funext fun y => symm_con e hc r (f.1 y)) }
  comm j v := Subtype.ext (funext fun y => by
    show e.symm (ite _ _ _) = ite _ _ _
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
      rfl
    · exact map_zero _)

theorem cochainScalarMap_val (hr : ∀ γ x, e (M'.ρ γ x) = M.ρ γ (e x)) (hc : ∀ r x, e (ρ r • x) = r • e x) (j : ℕ)
    (f : (cyC 𝒜 ℬ M).X j) (y) : ((cochainScalarMap e 𝒜 ℬ hr hc).f j f).1 y = e.symm (f.1 y) := rfl

theorem cochainScalarMap_bijective (hr : ∀ γ x, e (M'.ρ γ x) = M.ρ γ (e x)) (hc : ∀ r x, e (ρ r • x) = r • e x) (j : ℕ) :
    Function.Bijective ((cochainScalarMap e 𝒜 ℬ hr hc).f j) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun f' => ⟨fun y => e (f'.1 y), fun γ y => (congrArg e (f'.2.1 γ y)).trans (hr γ _),
    fun y h => (congrArg e (f'.2.2 y h)).trans (map_zero _)⟩, fun f => ?_, fun f' => ?_⟩
  · exact Subtype.ext (funext fun y => e.apply_symm_apply (f.1 y))
  · exact Subtype.ext (funext fun y => e.symm_apply_apply (f'.1 y))
end coch

section nat
variable {S S' Γ Y : Type} [CommRing S] [CommRing S'] [Group Γ] [MulAction Γ Y] {ρ : S →+* S'}
  {M₁ M₂ : Rep.{0} S Γ} {M₁' M₂' : Rep.{0} S' Γ} (e₁ : M₁'.V ≃+ M₁.V) (e₂ : M₂'.V ≃+ M₂.V)
  (hr₁ : ∀ γ x, e₁ (M₁'.ρ γ x) = M₁.ρ γ (e₁ x)) (hc₁ : ∀ r x, e₁ (ρ r • x) = r • e₁ x)
  (hr₂ : ∀ γ x, e₂ (M₂'.ρ γ x) = M₂.ρ γ (e₂ x)) (hc₂ : ∀ r x, e₂ (ρ r • x) = r • e₂ x)

theorem pull_nat {𝒜 ℬ 𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A)
    (u : M₁ ⟶ M₂) (u' : M₁' ⟶ M₂') (hu : ∀ x, e₂ (u'.hom x) = u.hom (e₁ x)) (j : ℕ) (v : (cyC 𝒜 ℬ M₁).X j) :
    (cochainScalarMap e₂ 𝒜' ℬ' hr₂ hc₂).f j ((cyM (IntegralDuality.Mor.ofLe hA hB) u).f j v) =
      (cyM (IntegralDuality.Mor.ofLe hA hB) u').f j ((cochainScalarMap e₁ 𝒜 ℬ hr₁ hc₁).f j v) := Subtype.ext (funext fun y => by
  show e₂.symm (ite _ _ _) = ite _ _ _
  split_ifs
  · exact e₂.symm_apply_eq.2 ((hu _).trans (congrArg (fun t => u.hom t) (e₁.apply_symm_apply _))).symm
  · exact map_zero _)
end nat
end RaD
end FramedDeformation
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace FramedDeformation
namespace InteriorConeNaturality
open Classicality SemilinearComplexHom₂ SemilinearTowerIso SemilinearCones RaD

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ ι Y : Type} [Group Γ] [MulAction Γ Y]
  {𝒩 : RepTower R Γ} {Z : ι → ∀ n i, 𝒩.N n i ⟶ 𝒩.N n i} {𝒩' : RepTower (fun n => MvPolynomial ι (R n)) Γ}
  {e : ∀ n i, (𝒩'.N n i).V ≃+ (𝒩.N n i).V}

def adjoinVariablesTowerIso (hA : IsAdj 𝒩 Z 𝒩' e) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) :
    SemilinearTowerIso₂ (fun n => (MvPolynomial.C : R n →+* MvPolynomial ι (R n))) (𝒩.cy 𝒜 ℬ) (𝒩'.cy 𝒜 ℬ) where
  F n i := cochainScalarMap (e n i) 𝒜 ℬ (hA.rho n i) (hA.con n i)
  bij _ _ j := cochainScalarMap_bijective _ _ _ _ _ j
  tr n i i' h j v := pull_nat (e n i') (e n i) (hA.rho n i') (hA.con n i') (hA.rho n i) (hA.con n i)
    (fun _ h => h) (fun _ _ h => h) (𝒩.tr n h) (𝒩'.tr n h) (hA.tr n i i' h) j v

theorem int_cone (hA : IsAdj 𝒩 Z 𝒩' e) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (θ : ∀ n, R n) (n i j : ℕ)
    (v : (((𝒩.cy IntegralDuality.InvariantDownwardFamily.all 𝒮).cone θ).X n i).X j) :
    ((SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) θ).F n i).f j ((((𝒩.int 𝒮).cone θ).f n i).f j v) =
      (((𝒩'.int 𝒮).cone (piRingHomMap _ θ)).f n i).f j (((SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all 𝒮) θ).F n i).f j v) := by
  have hp := fun j => pull_nat (e n i) (e n i) (hA.rho n i) (hA.con n i) (hA.rho n i) (hA.con n i)
    (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) (fun _ _ x => False.elim x)
    (𝟙 _) (𝟙 _) (fun x => rfl) j
  obtain ⟨a, b⟩ := v
  refine Prod.ext (hp j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact hp k b

theorem int_nat (hA : IsAdj 𝒩 Z 𝒩' e) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (θ : ∀ n, R n) (U : Ultrafilter ℕ) (j : ℕ)
    (w : ((𝒩.cy IntegralDuality.InvariantDownwardFamily.all 𝒮).cone θ).L U j) :
    (SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) θ).lS U j (((𝒩.int 𝒮).cone θ).lm U j w) =
      ((𝒩'.int 𝒮).cone (piRingHomMap _ θ)).lm U j ((SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all 𝒮) θ).lS U j w) :=
  Subtype.ext (funext fun i => ultraproductSemilinear_naturality U (fun n => (SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all 𝒮) θ).F n i)
    (fun n => (SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) θ).F n i) (fun n => ((𝒩.int 𝒮).cone θ).f n i)
    (fun n => ((𝒩'.int 𝒮).cone (piRingHomMap _ θ)).f n i) (fun n j v => int_cone hA 𝒮 θ n i j v) j (w.1 i))
end InteriorConeNaturality
end FramedDeformation
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
open FramedDeformation.SemilinearComplexHom₂ FramedDeformation.SemilinearTowerIso FramedDeformation.SemilinearCones FramedDeformation.RaD FramedDeformation.InteriorConeNaturality

theorem adjoinVariables_tower : AdjoinVariableDefs.AdjTw := by
  intro hTw R _ U Γ Y ι _ _ 𝒩 Z 𝒩' e hA
  have hL := hTw (fun n => MvPolynomial ι (R n)) U
  refine ⟨fun 𝒜 ℬ => ⟨FramedDeformation.SemilinearCones.TIso.bdd U (adjoinVariablesTowerIso hA 𝒜 ℬ), fun x hx => FramedDeformation.SemilinearCones.TIso.nil U (adjoinVariablesTowerIso hA 𝒜 ℬ) x hx,
    fun j g hg => FramedDeformation.SemilinearCones.TIso.killsCohomology_of_towerIso U (adjoinVariablesTowerIso hA 𝒜 ℬ) j g hg, ?_, ?_⟩, ?_⟩
  · intro A _ α p θ j hF
    obtain ⟨c, r, y, hy⟩ := hF
    refine ⟨c, r, fun k => (FramedDeformation.SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA 𝒜 ℬ) θ).lS U j (y k), fun x' => ?_⟩
    obtain ⟨x, rfl⟩ := ((FramedDeformation.SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA 𝒜 ℬ) θ).lS_bijective U j).2 x'
    obtain ⟨a, ha⟩ := hy x
    refine ⟨a, ?_⟩
    have h2 := congrArg ((FramedDeformation.SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA 𝒜 ℬ) θ).lS U j) ha
    simp only [map_smulₛₗ, map_sum, map_pow, map_natCast] at h2
    exact h2
  · intro b hb θ j v
    refine hL.2.2.2.1 _ j b (kil_of_eventually_smul_eq_zero U j b fun i => ?_) v
    filter_upwards [hb i] with n hn
    intro j' v'
    exact cone_terms (C' := (𝒩'.cy 𝒜 ℬ).X n i) (θ n) (b n) (fun q (f : ((𝒩'.cy 𝒜 ℬ).X n i).X q) => Subtype.ext (funext fun y => hn (f.1 y))) j' v'
  · intro 𝒮 θ j x hx
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hx
    refine ⟨((𝒩'.int 𝒮).cone (AdjoinVariableDefs.levelwiseConstants R ι θ)).lm U j ((FramedDeformation.SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all 𝒮) θ).lS U j w),
      LinearMap.mem_range_self _ _, fun b hb => ?_⟩
    apply ((FramedDeformation.SemilinearCones.TIso.cone (adjoinVariablesTowerIso hA IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) θ).lS_bijective U j).1
    rw [map_smulₛₗ, int_nat, map_zero]
    exact hb
end Classicality

end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial

noncomputable section
namespace FramedDeformation
namespace RootNormBound₂

variable {l : ℕ} [Fact l.Prime]

theorem norm_le_of_root {A : Type} [CommRing A] (f : A →+* Ql l) (hf : ∀ a, ‖f a‖ ≤ 1)
    (Q : Polynomial A) (hQ : Q.Monic) (u : Ql l) (hu : Q.eval₂ f u = 0) : ‖u‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hu0 : 0 < ‖u‖ := lt_trans zero_lt_one h
  have hs := hQ.as_sum
  rw [hs, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hu
  have h1 : u ^ Q.natDegree = -∑ i ∈ Finset.range Q.natDegree, f (Q.coeff i) * u ^ i := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [eval₂_mul, eval₂_C, eval₂_X_pow] using hu
  have h2 : ‖∑ i ∈ Finset.range Q.natDegree, f (Q.coeff i) * u ^ i‖ ≤ ‖u‖ ^ Q.natDegree / ‖u‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow, le_div_iff₀ hu0]
    have h4 : ‖u‖ ^ i * ‖u‖ ≤ ‖u‖ ^ Q.natDegree := by
      rw [← pow_succ]; exact pow_le_pow_right₀ h.le (Finset.mem_range.1 hi)
    calc ‖f (Q.coeff i)‖ * ‖u‖ ^ i * ‖u‖ = ‖f (Q.coeff i)‖ * (‖u‖ ^ i * ‖u‖) := by ring
      _ ≤ 1 * ‖u‖ ^ Q.natDegree := mul_le_mul (hf _) h4 (by positivity) zero_le_one
      _ = _ := one_mul _
  have h3 : ‖u‖ ^ Q.natDegree ≤ ‖u‖ ^ Q.natDegree / ‖u‖ := by
    calc ‖u‖ ^ Q.natDegree = ‖u ^ Q.natDegree‖ := (norm_pow _ _).symm
      _ = _ := by rw [h1, norm_neg]
      _ ≤ _ := h2
  rw [le_div_iff₀ hu0] at h3
  have := pow_pos hu0 Q.natDegree
  nlinarith

end RootNormBound₂
end FramedDeformation
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial

noncomputable section
namespace FramedDeformation
namespace AdjoinedPoint

theorem adjPt : Classicality.AdjoinVariableDefs.AdjPt := by
  intro hFinQ l _ E h T₀ T M _ _ _ _ α φ y x hE hfin hy hx
  classical
  have : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hE (Fin h)).noeth
  obtain ⟨I, c, hIfin, hI1, hI2⟩ := hFinQ (PS E h) T M (φ.comp α) l hfin
  have hint : ∀ t : T, ∃ P : Polynomial T₀, P.Monic ∧ P.eval₂ φ t ∈ I := by
    intro t
    obtain ⟨P, hP, hPt⟩ := RingHom.IsIntegral.of_finite hIfin (Ideal.Quotient.mk I t)
    refine ⟨P.map α, hP.map α, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    exact hPt
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  let N : Submodule T M := LinearMap.range (((l : T) ^ c) • (LinearMap.id : M →ₗ[T] M))
  have hmem : ∀ v : M, (l : T) ^ c • v ∈ N := fun v => ⟨v, by simp⟩
  let x' : N := ⟨(l : T) ^ c • x, hmem x⟩
  have hS : ∀ t ∈ (Set.univ : Set T), ∃ P : Polynomial T₀, P.Monic ∧ ∀ v : N, (P.eval₂ φ t) • v = 0 := by
    intro t _
    obtain ⟨P, hP, hPI⟩ := hint t
    refine ⟨P, hP, ?_⟩
    rintro ⟨_, w, rfl⟩
    apply Subtype.ext
    have := hI1 _ hPI w
    simp only [Submodule.coe_smul, Submodule.coe_zero, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [mul_comm]; exact this
  have hz : ∀ b, φ b • x' = 0 → y b = 0 := by
    intro b hb
    have h0 : φ (b * (l : T₀) ^ c) • x = 0 := by
      have h3 : φ b • ((l : T) ^ c • x) = 0 := congrArg Subtype.val hb
      rw [smul_smul] at h3
      simpa [map_mul, map_pow, map_natCast] using h3
    have := hx _ h0
    rw [map_mul, map_pow, map_natCast] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hl)
  obtain ⟨z', h1, h2⟩ := Classicality.curve_substatement_holds l T₀ T N φ Set.univ y x' hS hz
  let incl : T →+* Subring.closure (Set.range φ ∪ Set.univ) :=
    RingHom.codRestrict (RingHom.id T) _ (fun t => Subring.subset_closure (Or.inr trivial))
  let y' : T →+* Ql l := z'.comp incl
  have hy1 : ∀ b, y' (φ b) = y b := fun b => h1 b _
  have hy2 : ∀ t : T, t • x = 0 → y' t = 0 := by
    intro t ht
    apply h2 (incl t)
    apply Subtype.ext
    show t • ((l : T) ^ c • x) = 0
    rw [smul_comm, ht, smul_zero]
  have hkill : ∀ t ∈ I, y' t = 0 := by
    intro t ht
    have h0 := hy2 _ (hI1 t ht x)
    rw [map_mul, map_pow, map_natCast] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hl)
  refine ⟨y', hy1, ?_, hy2⟩
  obtain ⟨E', -, hE'⟩ := hy.fin
  have hnorm : ∀ t, ‖y' t‖ ≤ 1 := by
    intro t
    obtain ⟨P, hP, hPI⟩ := hint t
    apply FramedDeformation.RootNormBound₂.norm_le_of_root y (fun a => LocalLiftingRing.nle (E := E') ⟨y a, hE' a⟩) P hP
    have := hkill _ hPI
    rw [Polynomial.hom_eval₂] at this
    have e : y'.comp φ = y := RingHom.ext hy1
    rwa [e] at this
  let _ : Algebra (PS E h) (T ⧸ I) := ((Ideal.Quotient.mk I).comp (φ.comp α)).toAlgebra
  have hfinM : Module.Finite (PS E h) (T ⧸ I) := hIfin
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := PS E h) (M := T ⧸ I)
  let yb : T ⧸ I →+* Ql l := Ideal.Quotient.lift I y' hkill
  let S : Set (Ql l) := Set.range (fun k => yb (g k))
  let F : Cf l := IntermediateField.adjoin ℚ_[l] S
  have hF : FiniteDimensional ℚ_[l] F :=
    IntermediateField.finiteDimensional_adjoin (fun u _ => Algebra.IsIntegral.isIntegral u)
  obtain ⟨E₁, hE₁, hE₁m⟩ := hy.fin
  have hE₁' : FiniteDimensional ℚ_[l] E₁ := hE₁
  refine ⟨E₁ ⊔ F, IntermediateField.finiteDimensional_sup E₁ F, fun t => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, hnorm t⟩⟩
  have ht : Ideal.Quotient.mk I t ∈ Submodule.span (PS E h) (Set.range g) := by rw [hg]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (PS E h)).1 ht
  have e1 : y' t = yb (Ideal.Quotient.mk I t) := (Ideal.Quotient.lift_mk I y' hkill).symm
  rw [e1, ← ha, map_sum]
  refine IntermediateField.sum_mem _ fun k _ => ?_
  rw [Algebra.smul_def, map_mul]
  refine IntermediateField.mul_mem _ ?_ ?_
  · have e2 : yb (algebraMap (PS E h) (T ⧸ I) (a k)) = y (α (a k)) := by
      show yb (Ideal.Quotient.mk I (φ (α (a k)))) = _
      rw [Ideal.Quotient.lift_mk]; exact hy1 _
    rw [e2]
    exact (le_sup_left : E₁ ≤ E₁ ⊔ F) (LocalLiftingRing.mem_coefficientRing_iff.1 (hE₁m (α (a k)))).1
  · exact (le_sup_right : F ≤ E₁ ⊔ F) (IntermediateField.subset_adjoin ℚ_[l] S ⟨k, rfl⟩)

end AdjoinedPoint
end FramedDeformation
end
end
