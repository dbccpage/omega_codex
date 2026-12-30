import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PolydiscDifferentialForms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

open Classicality

noncomputable section
namespace ChangeOfWeight
namespace PatchedChainMapClasses

section
variable {S S' : Type} [CommRing S] [CommRing S']

abbrev hcl (C : NonnegCochainComplex S) (j : ℕ) (z : C.X j) (hz : z ∈ LinearMap.ker (C.d j)) : C.H j :=
  Submodule.Quotient.mk ⟨z, hz⟩

theorem cohomologyClass_eq_zero_iff (C : NonnegCochainComplex S) (j : ℕ) (z : C.X j) (hz : z ∈ LinearMap.ker (C.d j)) :
    hcl C j z hz = 0 ↔ z ∈ C.B j :=
  Submodule.Quotient.mk_eq_zero _

theorem cohomologyClass_sub (C : NonnegCochainComplex S) (j : ℕ) (z z' : C.X j) (hz : z ∈ LinearMap.ker (C.d j)) (hz' : z' ∈ LinearMap.ker (C.d j)) :
    hcl C j z hz - hcl C j z' hz' = hcl C j (z - z') (sub_mem hz hz') :=
  (Submodule.Quotient.mk_sub _).symm

theorem smul_cohomologyClass (C : NonnegCochainComplex S) (j : ℕ) (c : S) (z : C.X j) (hz : z ∈ LinearMap.ker (C.d j)) :
    c • hcl C j z hz = hcl C j (c • z) (Submodule.smul_mem _ c hz) :=
  (Submodule.Quotient.mk_smul _ _ _).symm

theorem homologyMap_class₂ {C C' : NonnegCochainComplex S} (g : NonnegCochainMap C C') (j : ℕ) (z : C.X j) (hz : z ∈ LinearMap.ker (C.d j)) :
    g.hmap j (hcl C j z hz) = hcl C' j (g.f j z) (by
      rw [LinearMap.mem_ker] at hz ⊢; rw [← g.comm, hz, map_zero]) :=
  rfl

theorem additiveChainMap_mem_ker {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : TowerKillingTransfer.AdditiveChainMap C C') (j : ℕ) (z : C.X j)
    (hz : z ∈ LinearMap.ker (C.d j)) : F.f j z ∈ LinearMap.ker (C'.d j) := by
  rw [LinearMap.mem_ker] at hz ⊢; rw [← F.comm, hz, map_zero]

theorem addChainMap_mem_boundaries {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'} (F : TowerKillingTransfer.AdditiveChainMap C C') (j : ℕ) (z : C.X j) (hz : z ∈ C.B j) :
    F.f j z ∈ C'.B j := by
  cases j with
  | zero =>
    have : z = 0 := hz
    rw [this, map_zero]; exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨y, rfl⟩ := (hz : z ∈ LinearMap.range (C.d j))
    exact (⟨F.f j y, (F.comm j y).symm⟩ : F.f (j + 1) (C.d j y) ∈ LinearMap.range (C'.d j))
end

end PatchedChainMapClasses
end ChangeOfWeight
end
end
section

open Classicality Filter

noncomputable section
namespace ChangeOfWeight
namespace PatchedChainMapClasses

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem ultraproduct_exists_cocycle_rep (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j k : ℕ) (x : UPr U 𝔇.H fun n => (𝔇.D n (M.q k)).H j) :
    ∃ (z : ∀ n, (𝔇.D n (M.q k)).X j) (hz : ∀ n, z n ∈ LinearMap.ker ((𝔇.D n (M.q k)).d j)),
      x = Submodule.Quotient.mk (fun n => hcl _ j (z n) (hz n)) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have : ∀ n, ∃ (z : (𝔇.D n (M.q k)).X j) (hz : z ∈ LinearMap.ker ((𝔇.D n (M.q k)).d j)),
      hcl _ j z hz = w n := fun n => by
    obtain ⟨⟨z, hz⟩, e⟩ := Submodule.Quotient.mk_surjective _ (w n)
    exact ⟨z, hz, e⟩
  choose z hz hw using this
  refine ⟨z, hz, ?_⟩
  congr 1
  funext n
  exact (hw n).symm

section
variable {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)]
theorem ultraproduct_mk_eq_iff (a b : ∀ n, X n) :
    (Submodule.Quotient.mk a : UPr U H X) = Submodule.Quotient.mk b ↔ ∀ᶠ n in (U : Filter ℕ), a n - b n = 0 :=
  Submodule.Quotient.eq _

theorem ultraproduct_mk_eq_zero_iff (a : ∀ n, X n) :
    (Submodule.Quotient.mk a : UPr U H X) = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem upMap_mk (g : ∀ n, X n →ₗ[H n] Y n) (a : ∀ n, X n) :
    upMap U g (Submodule.Quotient.mk a) = Submodule.Quotient.mk (fun n => g n (a n)) :=
  rfl
end

theorem mem_patched_annihilator_of_retraction (𝔇 𝔇' : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (F : ∀ n a, TowerKillingTransfer.AdditiveChainMap (𝔇.D n a) (𝔇'.D n a))
    (G : ∀ n a, TowerKillingTransfer.AdditiveChainMap (𝔇'.D n a) (𝔇.D n a)) (b : ∀ n, 𝔇.H n) (b' : ∀ n, 𝔇'.H n)
    (hnat : ∀ n {a c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a c) j v,
      (F n c).f j ((𝔇.map n f).f j v) = (𝔇'.map n f).f j ((F n a).f j v))
    (hGF : ∀ n a j v, (G n a).f j ((F n a).f j v) = v)
    (hG : ∀ n a j v, (G n a).f j (b' n • v) = b n • (G n a).f j v)
    (hb : b' ∈ 𝔇'.PatchedCohomologyAnnihilator₂ M) : b ∈ 𝔇.PatchedCohomologyAnnihilator₂ M := by
  unfold PatchedFunctor.PatchedCohomologyAnnihilator₂ at hb ⊢
  rw [Submodule.mem_iInf] at hb ⊢
  intro j
  have hb' := hb j
  rw [Submodule.mem_annihilator] at hb' ⊢
  intro x hx
  choose z hz hxz using fun k => ultraproduct_exists_cocycle_rep 𝔇 M j k (x k)
  let y : ∀ k, UPr U 𝔇'.H fun n => (𝔇'.D n (M.q k)).H j := fun k =>
    Submodule.Quotient.mk (fun n => hcl _ j ((F n (M.q k)).f j (z k n)) (additiveChainMap_mem_ker _ j _ (hz k n)))
  have hy : y ∈ 𝔇'.PatchedCohomologyLimit M j := by
    intro k
    have h1 : _ = _ := hx k
    rw [hxz, hxz, upMap_mk, ultraproduct_mk_eq_iff] at h1
    show upMap _ _ (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [upMap_mk, ultraproduct_mk_eq_iff]
    filter_upwards [h1] with n hn
    rw [homologyMap_class₂, cohomologyClass_sub, cohomologyClass_eq_zero_iff] at hn ⊢
    rw [← hnat, ← map_sub]
    exact addChainMap_mem_boundaries _ j _ hn
  have hby := hb' y hy
  funext k
  have h2 := congrFun hby k
  rw [Pi.smul_apply, ← Submodule.Quotient.mk_smul, Pi.zero_apply, ultraproduct_mk_eq_zero_iff] at h2
  rw [Pi.smul_apply, hxz, ← Submodule.Quotient.mk_smul, Pi.zero_apply, ultraproduct_mk_eq_zero_iff]
  filter_upwards [h2] with n hn
  rw [Pi.smul_apply', smul_cohomologyClass, cohomologyClass_eq_zero_iff] at hn ⊢
  have := addChainMap_mem_boundaries (G n (M.q k)) j _ hn
  rwa [hG, hGF] at this
end

end PatchedChainMapClasses
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace PatchedChainMapClasses

section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R') (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
  (G : ∀ n, R n → R' n → Prop)
  (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (hτ : SemilinearNatMap 𝒳 𝒴 G τ)

def cyT (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j →+
      (cyC 𝒜 ℬ (indRep P (𝒴.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j :=
  InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (InducedCochainScalarMaps.indP P (τ n) (fun f v => hτ.nat n f v) (restrictFiniteModule₂ e.toMonoidHom a))
    (fun γ v => InducedCochainScalarMaps.inducedAddMap_equivariant P (τ n) (fun f v => hτ.nat n f v) _ (hτ.rho n) γ v) j

theorem cochainTransfer_d (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) v :
    cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a (j + 1) ((cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).d j v) =
      (cyC 𝒜 ℬ (indRep P (𝒴.F n) (restrictFiniteModule₂ e.toMonoidHom a))).d j (cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j v) :=
  InducedCochainScalarMaps.cochainPostcomp_comm_d _ _ _ _ j v

theorem cochainTransfer_smul {R₀ : Type} [CommRing R₀] (n : ℕ) (α : R₀ →+* R n) (β : R₀ →+* R' n)
    (hs : ∀ X (r : R₀) v, τ n X (α r • v) = β r • τ n X v) (c : MvPolynomial Tp R₀) (a : FiniteCoefficientModule A Δ) (j : ℕ) v :
    cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j (MvPolynomial.map α c • v) =
      MvPolynomial.map β c • cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j v :=
  InducedCochainScalarMaps.cochainPostcomp_smul _ _ _ _ j _ _
    (fun w => InducedCochainScalarMaps.inducedAddMap_mvPolynomial_map P (τ n) (fun f v => hτ.nat n f v) (restrictFiniteModule₂ e.toMonoidHom a) α β hs c w) v

theorem cochainTransfer_naturality (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) v :
    cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n b j ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (M := restrictFiniteModule₂ e.toMonoidHom a)
      (M' := restrictFiniteModule₂ e.toMonoidHom b) ⟨f.1, fun δ w => f.2 _ w⟩)).f j v) =
    (coefficientChangeMap 𝒜 ℬ (indMap P (𝒴.F n) (M := restrictFiniteModule₂ e.toMonoidHom a)
      (M' := restrictFiniteModule₂ e.toMonoidHom b) ⟨f.1, fun δ w => f.2 _ w⟩)).f j (cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j v) := by
  refine Subtype.ext (funext fun y => ?_)
  simp only [cyT, coefficientChangeMap, cyM]
  erw [InducedCochainScalarMaps.cochainPostcomp_apply, IntegralDuality.Mor.pull_val, IntegralDuality.Mor.pull_val, InducedCochainScalarMaps.cochainPostcomp_apply]
  split_ifs
  · exact Subtype.ext (funext fun g => hτ.nat n _ _)
  · exact map_zero _
end

end PatchedChainMapClasses
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace PatchedChainMapClasses

section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R') (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
  (G : ∀ n, R n → R' n → Prop)
  (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (hτ : SemilinearNatMap 𝒳 𝒴 G τ)
  (𝔇 𝔇' : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) (φ' : ∀ n, MvPolynomial Tp (R' n) ≃+* 𝔇'.H n)
  (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j)
  (ε' : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒴.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇'.D n a).X j)
  (h : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (h' : IsPatchedFunctor 𝒴 P 𝒜 ℬ e 𝔇' φ' ε')

def chT (n : ℕ) (a : FiniteCoefficientModule A Δ) : TowerKillingTransfer.AdditiveChainMap (𝔇.D n a) (𝔇'.D n a) where
  f j := ((ε' n a j).toAddMonoidHom.comp (cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j)).comp (ε n a j).symm.toAddMonoidHom
  comm j v := by
    obtain ⟨w, rfl⟩ := (ε n a j).surjective v
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← h.dif, AddEquiv.symm_apply_apply, cochainTransfer_d, h'.dif]

theorem patchedChainTransfer_apply (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) v :
    (chT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n a).f j v = ε' n a j (cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j ((ε n a j).symm v)) :=
  rfl

include h in
theorem symm_smul (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) (c : MvPolynomial Tp (R n)) v :
    (ε n a j).symm (φ n c • v) = c • (ε n a j).symm v :=
  (ε n a j).injective (by rw [h.lin, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])

theorem patchedChainTransfer_smul {R₀ : Type} [CommRing R₀] (n : ℕ) (α : R₀ →+* R n) (β : R₀ →+* R' n)
    (hs : ∀ X (r : R₀) v, τ n X (α r • v) = β r • τ n X v) (c : MvPolynomial Tp R₀) (a : FiniteCoefficientModule A Δ) (j : ℕ) v :
    (chT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n a).f j (φ n (MvPolynomial.map α c) • v) =
      φ' n (MvPolynomial.map β c) • (chT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n a).f j v := by
  rw [patchedChainTransfer_apply, patchedChainTransfer_apply, symm_smul 𝒳 P 𝒜 ℬ e 𝔇 φ ε h, cochainTransfer_smul 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n α β hs, h'.lin]

theorem patchedChainTransfer_naturality (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) v :
    (chT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n b).f j ((𝔇.map n f).f j v) =
      (𝔇'.map n f).f j ((chT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n a).f j v) := by
  obtain ⟨w, rfl⟩ := (ε n a j).surjective v
  rw [patchedChainTransfer_apply, patchedChainTransfer_apply, ← h.nat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, cochainTransfer_naturality, h'.nat]

theorem patchedChainTransfer_leftInverse (G' : ∀ n, R' n → R n → Prop) (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)
    (hτ' : SemilinearNatMap 𝒴 𝒳 G' τ') (hid : ∀ n X v, τ' n X (τ n X v) = v) (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) v :
    (chT 𝒴 𝒳 P 𝒜 ℬ e G' τ' hτ' 𝔇' 𝔇 φ' φ ε' ε h' h n a).f j
      ((chT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n a).f j v) = v := by
  rw [patchedChainTransfer_apply, patchedChainTransfer_apply, AddEquiv.symm_apply_apply]
  have : ∀ w, cyT 𝒴 𝒳 P 𝒜 ℬ e G' τ' hτ' n a j (cyT 𝒳 𝒴 P 𝒜 ℬ e G τ hτ n a j w) = w := fun w =>
    Subtype.ext (funext fun y => Subtype.ext (funext fun g => hid n _ _))
  rw [this, AddEquiv.apply_symm_apply]
end

end PatchedChainMapClasses
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

abbrev Ap (A : Type) [CommRing A] (p : ℕ) : Type := Localization.Away ((p : ℕ) : A)

def apM {A T : Type} [CommRing A] [CommRing T] (p : ℕ) (α : A →+* T) (hα : IsUnit (α p)) : Ap A p →+* T :=
  IsLocalization.Away.lift ((p : ℕ) : A) (g := α) hα

def maximalCompactIndicator {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] : GL (Fin m) K → A :=
  fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0

def IwahoriDoubleCosetFinite : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (h : GL (Fin m) K),
  (Set.range fun k : iwahoriSubgroup L m => (QuotientGroup.mk ((k : GL (Fin m) K) * h) : GL (Fin m) K ⧸ iwahoriSubgroup L m)).Finite

def PaC : Prop := ∀ (p : ℕ) [Fact p.Prime] (A T M : Type) [CommRing A] [IsLocalRing A] [CommRing T] [AddCommGroup M]
  [Module T M] (α : A →+* T) (hα : IsUnit (α p)) (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl]
  (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)),
  letI : Module (Ap A p) M := Module.compHom M (apM p α hα)
  ∀ (Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) (Ap A p) M) (Uv : Pl → ℕ → T) (c : T) (z : T →+* Ql p),
  (p : A) ∈ IsLocalRing.maximalIdeal A → (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = Uv v k • x) →
  (∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g)) →
  (∀ v f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x, (Rv v).rho f (c • x) = c • (Rv v).rho f x) →
  (∀ x, c • (((Finset.univ : Finset Pl).toList.map fun v => (Rv v).rho (maximalCompactIndicator (L v) m (Ap A p))).prod x) = 0) →
  (∀ f : T, (∀ x : M, f • x = 0) → z f = 0) →
  (∀ v, ∀ k ≤ m, z (Uv v k) ≠ 0) →
  (∀ v, ∀ a < m, ∀ b < m, a ≠ b → ((L v).q : Ql p) ^ a * z (Uv v (a + 1)) / z (Uv v a) ≠
    ((L v).q : Ql p) * (((L v).q : Ql p) ^ b * z (Uv v (b + 1)) / z (Uv v b))) →
  z c = 0

abbrev LocalizedLimitCohomology {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ)
    (j : ℕ) : Type :=
  LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j)

abbrev moduleAddCommGroup {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ)
    (j : ℕ) : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := Module.addCommMonoidToAddCommGroup (𝔇.Tr p)

theorem alg_p_unit {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U) :
    IsUnit (𝔇.alg p p) := by
  rw [map_natCast]
  have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
  simpa using this

def AnnihilatorPullbackStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A) (j : ℕ),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ integralGL₂ (L v) m) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → (∀ g i, ∀ x ∈ V.F i, ac g x ∈ V.F i) →
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), ω g = Pi.mulSingle v (uniformizerCocharacter (L v) m m) → ∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ x, ac g x = c • x) →
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  ∃ Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) (Ap A p) (LocalizedLimitCohomology p 𝔇 V j),
  (∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) • x) ∧
  (∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g)) ∧
  (∀ (r : ∀ n, R n) v f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x,
    (Rv v).rho f ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • x) =
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • (Rv v).rho f x) ∧
  ∀ r : ∀ n, R n, (fun n => φ' n (MvPolynomial.C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V' → ∀ x,
    (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) •
      (((Finset.univ : Finset Pl).toList.map fun v => (Rv v).rho (maximalCompactIndicator (L v) m (Ap A p))).prod x) = 0

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem asm (hAB : AnnihilatorPullbackStatement) (hC : PaC) : ChangeOfWeight.T.IwahoriHyperspecialComparison := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L ω tU Mi
    V V' ev ac nv 𝒦₀ j z hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1 hiso hz u θ hu hgen
    r hr
  obtain ⟨Rv, h1, h2, h3, h4⟩ := hAB p A Γ 𝒢 Δ Tp Δ' Tp' Y U R 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl K L ω tU Mi
    V V' ev ac nv j hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  have hkill : ∀ f : 𝔇.Tr p, (∀ x : LocalizedLimitCohomology p 𝔇 V j, f • x = 0) → z f = 0 := by
    obtain ⟨ι⟩ := hiso
    intro f hf
    apply hz
    intro x
    apply ι.injective
    rw [map_smul, hf, map_zero]
  exact hC p A (𝔇.Tr p) (LocalizedLimitCohomology p 𝔇 V j) (𝔇.alg p) (alg_p_unit p 𝔇) m Pl K L Rv
    (fun v k => 𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) _ z hp hq h1 h2 (h3 r) (h4 r hr) hkill hu hgen

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)

open Classical in
def keyT (g : GL (Fin m) K) : Fin m → Fin m → Option L.rep := fun a b =>
  if h : (g : Matrix (Fin m) (Fin m) K) a b ∈ L.O then
    some ⟨Classical.choose (L.rep_uniq _ h).exists, (Classical.choose_spec (L.rep_uniq _ h).exists).1⟩
  else none

theorem keyT_diff {g h : GL (Fin m) K} (hg : g ∈ integralGL₂ L m) (hh : h ∈ integralGL₂ L m) (e : keyT L m g = keyT L m h)
    (a b : Fin m) :
    ((h : Matrix (Fin m) (Fin m) K) a b - (g : Matrix (Fin m) (Fin m) K) a b) * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O := by
  have e1 := congrFun (congrFun e a) b
  have ig := hg.1 a b
  have ih := hh.1 a b
  simp only [keyT, dif_pos ig, dif_pos ih, Option.some.injEq, Subtype.mk.injEq] at e1
  have sg := (Classical.choose_spec (L.rep_uniq _ ig).exists).2
  have sh := (Classical.choose_spec (L.rep_uniq _ ih).exists).2
  rw [e1] at sg
  have := Subring.sub_mem _ sh sg
  rw [← sub_mul] at this
  convert this using 2
  ring

theorem low_of {g h : GL (Fin m) K} (hg : g ∈ integralGL₂ L m)
    (hD : ∀ a b, ((h : Matrix (Fin m) (Fin m) K) a b - (g : Matrix (Fin m) (Fin m) K) a b) *
      ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O) :
    hasLowerEntriesInMaximalIdeal L m ((g⁻¹ * h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  intro a b hab
  have e : ((g⁻¹ * h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        ((h : Matrix (Fin m) (Fin m) K) - (g : Matrix (Fin m) (Fin m) K)) := by
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    abel
  rw [e, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hab).symm, zero_add, Matrix.mul_apply, Finset.sum_mul]
  refine Subring.sum_mem _ fun c _ => ?_
  rw [mul_assoc]
  exact Subring.mul_mem _ (hg.2 a c) (hD c b)

theorem iwahoriSubgroup_of {g h : GL (Fin m) K} (hg : g ∈ integralGL₂ L m) (hh : h ∈ integralGL₂ L m) (e : keyT L m g = keyT L m h) :
    g⁻¹ * h ∈ iwahoriSubgroup L m := by
  refine ⟨(integralGL₂ L m).mul_mem ((integralGL₂ L m).inv_mem hg) hh, low_of L m hg (keyT_diff L m hg hh e), ?_⟩
  rw [mul_inv_rev, inv_inv]
  refine low_of L m hh fun a b => ?_
  have := Subring.neg_mem _ (keyT_diff L m hg hh e a b)
  convert this using 1
  ring

theorem goodOneK (A : Type) [CommRing A] : GoodK (iwahoriSubgroup L m) (ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator L m A) := by
  classical
  refine ⟨fun a ha b hb x => ?_, ?_⟩
  · have e : a * x * b ∈ integralGL₂ L m ↔ x ∈ integralGL₂ L m := by
      rw [Subgroup.mul_mem_cancel_right _ hb.1, Subgroup.mul_mem_cancel_left _ ha.1]
    simp only [ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator, e]
  · let ch : (Fin m → Fin m → Option L.rep) → GL (Fin m) K := fun k =>
      if h : ∃ g ∈ integralGL₂ L m, keyT L m g = k then Classical.choose h else 1
    refine ⟨Finset.univ.image ch, fun x hx => ?_⟩
    have hxk : x ∈ integralGL₂ L m := by
      by_contra hn
      exact hx (by simp only [ChangeOfWeight.IwahoriHeckeAction.maximalCompactIndicator, hn, if_false])
    have hex : ∃ g ∈ integralGL₂ L m, keyT L m g = keyT L m x := ⟨x, hxk, rfl⟩
    have hs := Classical.choose_spec hex
    have hch : ch (keyT L m x) = Classical.choose hex := dif_pos hex
    refine ⟨ch (keyT L m x), Finset.mem_image_of_mem _ (Finset.mem_univ _), 1, (iwahoriSubgroup L m).one_mem,
      (ch (keyT L m x))⁻¹ * x, ?_, ?_⟩
    · rw [hch]; exact iwahoriSubgroup_of L m hs.1 hxk hs.2
    · group

end IwahoriSphericalScalar
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriSphericalScalar

variable {B T M : Type} [CommRing B] [CommRing T] [AddCommGroup M] [Module T M] [Module B M] (φ : B →+* T)
  (hf : ∀ (b : B) (x : M), b • x = φ b • x) {Pl : Type} {K : Pl → Type}
  [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (m : ℕ) (Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) B M) (U : Pl → ℕ → T)

def LocOp (v : Pl) (X : Module.End B M) : Prop :=
  (∀ w, w ≠ v → ∀ g, GoodK (iwahoriSubgroup (L w) m) g → Commute X ((Rv w).rho g)) ∧
  (∀ w, w ≠ v → ∀ k ≤ m, Commute X (tEnd φ hf (U w k)))

variable (hU : ∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = U v k • x)
  (hX : ∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g))

include hU hX in
theorem loc_rho (v : Pl) (g : GL (Fin m) (K v) → B) (hg : GoodK (iwahoriSubgroup (L v) m) g) :
    LocOp φ hf L m Rv U v ((Rv v).rho g) := by
  refine ⟨fun w hw g' hg' => hX v w (Ne.symm hw) g g' hg hg', fun w hw k hk => ?_⟩
  rw [← opUM_eq_tEnd φ hf (L w) m (Rv w) (U w) (hU w) k hk]
  exact hX v w (Ne.symm hw) g _ hg (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ _)

include hU hX in
theorem loc_U (v : Pl) (k : ℕ) (hk : k ≤ m) : LocOp φ hf L m Rv U v (tEnd φ hf (U v k)) := by
  rw [← opUM_eq_tEnd φ hf (L v) m (Rv v) (U v) (hU v) k hk]
  exact loc_rho φ hf L m Rv U hU hX v _ (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ _)

theorem commute_clearedDeltaPow (q : ℕ) (V : ℕ → T) (N : ℕ) (X : Module.End B M) (h : ∀ k ≤ m, Commute (tEnd φ hf (V k)) X) :
    Commute (tEnd φ hf (clearedDeltaPow q V m N)) X := by
  have hm := clearedDeltaPow_mem (Subring.comap (tEnd φ hf) (Subring.centralizer {X})) q V m N fun k hk => by
    rw [Subring.mem_comap, Subring.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (h k hk).eq.symm
  rw [Subring.mem_comap, Subring.mem_centralizer_iff] at hm
  exact (hm X rfl).symm

include hU hX in
theorem loc_D (v : Pl) (q : ℕ) (N : ℕ) : LocOp φ hf L m Rv U v (tEnd φ hf (clearedDeltaPow q (U v) m N)) :=
  ⟨fun w hw g hg => commute_clearedDeltaPow φ hf m q (U v) N _ fun k hk => (loc_U φ hf L m Rv U hU hX v k hk).1 w hw g hg,
    fun w _ k _ => tR_comm φ hf _ _⟩

end IwahoriSphericalScalar
end ChangeOfWeight
end
end
