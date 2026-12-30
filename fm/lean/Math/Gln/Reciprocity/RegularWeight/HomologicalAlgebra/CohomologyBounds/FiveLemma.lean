import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.CocyclesAndCoboundaries
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.SplitPolynomialNorms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
section

open ChangeOfWeight Classicality

noncomputable section
namespace IntegralDuality
namespace ComplexFiveLemma
open CocycleCohomologyTransfer
variable {S : Type} [CommRing S]

theorem bd_zero {C : NonnegCochainComplex S} {j : ℕ} {v : C.X j} (h : v ∈ C.B j) : C.d j v = 0 := by
  cases j with
  | zero => rw [show v = 0 from (Submodule.mem_bot S).1 h, map_zero]
  | succ k =>
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 (show v ∈ LinearMap.range (C.d k) from h)
    exact C.dd k w

theorem bd_succ {C : NonnegCochainComplex S} {k : ℕ} (w : C.X k) : C.d k w ∈ C.B (k + 1) :=
  show C.d k w ∈ LinearMap.range (C.d k) from LinearMap.mem_range.2 ⟨w, rfl⟩

theorem bd_get {C : NonnegCochainComplex S} {k : ℕ} {v : C.X (k + 1)} (h : v ∈ C.B (k + 1)) : ∃ w, C.d k w = v :=
  LinearMap.mem_range.1 (show v ∈ LinearMap.range (C.d k) from h)

theorem bd_map {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') {j : ℕ} {v : C.X j} (h : v ∈ C.B j) : f.f j v ∈ C'.B j := by
  cases j with
  | zero => rw [show v = 0 from (Submodule.mem_bot S).1 h, map_zero]; exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨w, rfl⟩ := bd_get h
    rw [f.comm]; exact bd_succ _

theorem bd_lift {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (hs : ∀ j, Function.Surjective (f.f j)) {j : ℕ} {v : C'.X j}
    (h : v ∈ C'.B j) : ∃ w ∈ C.B j, f.f j w = v := by
  cases j with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, (Submodule.mem_bot S).1 h]⟩
  | succ k =>
    obtain ⟨e, rfl⟩ := bd_get h
    obtain ⟨e', rfl⟩ := hs k e
    exact ⟨C.d k e', bd_succ e', f.comm k e'⟩

variable {C₁ C₂ C₃ D₁ D₂ D₃ : NonnegCochainComplex S}
structure ShortExactComplexMap (i : NonnegCochainMap C₁ C₂) (p : NonnegCochainMap C₂ C₃) (i' : NonnegCochainMap D₁ D₂) (p' : NonnegCochainMap D₂ D₃) (a : NonnegCochainMap C₁ D₁)
    (b : NonnegCochainMap C₂ D₂) (c : NonnegCochainMap C₃ D₃) : Prop where
  ii : ∀ j, Function.Injective (i.f j)
  ps : ∀ j, Function.Surjective (p.f j)
  ex : ∀ j, Function.Exact (i.f j) (p.f j)
  ii' : ∀ j, Function.Injective (i'.f j)
  ps' : ∀ j, Function.Surjective (p'.f j)
  ex' : ∀ j, Function.Exact (i'.f j) (p'.f j)
  c1 : ∀ j v, b.f j (i.f j v) = i'.f j (a.f j v)
  c2 : ∀ j v, c.f j (p.f j v) = p'.f j (b.f j v)

section
variable {i : NonnegCochainMap C₁ C₂} {p : NonnegCochainMap C₂ C₃} {i' : NonnegCochainMap D₁ D₂} {p' : NonnegCochainMap D₂ D₃} {a : NonnegCochainMap C₁ D₁}
  {b : NonnegCochainMap C₂ D₂} {c : NonnegCochainMap C₃ D₃} (H : ShortExactComplexMap i p i' p' a b c)
include H

theorem pi0 (j : ℕ) (x) : p.f j (i.f j x) = 0 := (H.ex j _).2 ⟨x, rfl⟩
theorem pi0' (j : ℕ) (x) : p'.f j (i'.f j x) = 0 := (H.ex' j _).2 ⟨x, rfl⟩

theorem surj (ha : ∀ j, Function.Bijective (hm a j)) (hc : ∀ j, Function.Bijective (hm c j)) (j : ℕ) :
    Function.Surjective (hm b j) := by
  refine hm_surjective_of_cocycles b j fun z' hz' => ?_
  have hpz : D₃.d j (p'.f j z') = 0 := by rw [← p'.comm, hz', map_zero]
  obtain ⟨u, hu, hcu⟩ := exists_cocycle_of_surjective_cohomologyMap c j (hc j).2 _ hpz
  obtain ⟨E, hE, hpE⟩ := bd_lift p' H.ps' hcu
  obtain ⟨v, rfl⟩ := H.ps j u
  obtain ⟨x, hx⟩ := (H.ex (j + 1) (C₂.d j v)).1 (by rw [p.comm, hu])
  have hdx : C₁.d (j + 1) x = 0 := H.ii (j + 2) (by rw [i.comm, hx, C₂.dd, map_zero])
  obtain ⟨y, hy⟩ := (H.ex' j (b.f j v - z' - E)).1 (by rw [map_sub, map_sub, ← H.c2, hpE]; abel)
  have hdy : D₁.d j y = a.f (j + 1) x := H.ii' (j + 1) (by
    rw [i'.comm, hy, map_sub, map_sub, hz', bd_zero hE, ← b.comm, ← hx, H.c1]; abel)
  obtain ⟨s, rfl⟩ := bd_get (mem_coboundaries_of_injective_cohomologyMap a (j + 1) (ha (j + 1)).1 x hdx (by rw [← hdy]; exact bd_succ y))
  have hcy : D₁.d j (y - a.f j s) = 0 := by rw [map_sub, hdy, a.comm, sub_self]
  obtain ⟨r, hr, har⟩ := exists_cocycle_of_surjective_cohomologyMap a j (ha j).2 _ hcy
  refine ⟨v - i.f j s - i.f j r, ?_, ?_⟩
  · rw [map_sub, map_sub, ← i.comm, ← i.comm, hr, map_zero, hx]; abel
  · have e : b.f j (v - i.f j s - i.f j r) - z' = E - i'.f j (a.f j r - (y - a.f j s)) := by
      rw [map_sub, map_sub, H.c1, H.c1, map_sub, map_sub, hy]; abel
    rw [e]; exact Submodule.sub_mem _ hE (bd_map i' har)

theorem inj (ha : ∀ j, Function.Bijective (hm a j)) (hc : ∀ j, Function.Bijective (hm c j)) (j : ℕ) :
    Function.Injective (hm b j) := by
  refine hm_injective_of_cocycles b j fun z hz hb => ?_
  have hpz : C₃.d j (p.f j z) = 0 := by rw [← p.comm, hz, map_zero]
  cases j with
  | zero =>
    have hb0 : b.f 0 z = 0 := (Submodule.mem_bot S).1 hb
    have h0 : p.f 0 z = 0 := (Submodule.mem_bot S).1
      (mem_coboundaries_of_injective_cohomologyMap c 0 (hc 0).1 _ hpz (by rw [H.c2, hb0, map_zero]; exact Submodule.zero_mem _))
    obtain ⟨x, rfl⟩ := (H.ex 0 z).1 h0
    have hdx : C₁.d 0 x = 0 := H.ii 1 (by rw [i.comm, hz, map_zero])
    have hax : a.f 0 x = 0 := H.ii' 0 (by rw [← H.c1, hb0, map_zero])
    rw [(Submodule.mem_bot S).1 (mem_coboundaries_of_injective_cohomologyMap a 0 (ha 0).1 x hdx (by rw [hax]; exact Submodule.zero_mem _)), map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨w, hw⟩ := bd_get hb
    obtain ⟨u, hu⟩ := bd_get (mem_coboundaries_of_injective_cohomologyMap c (k + 1) (hc (k + 1)).1 _ hpz (by rw [H.c2, ← hw, p'.comm]; exact bd_succ _))
    obtain ⟨v, rfl⟩ := H.ps k u
    obtain ⟨x, hx⟩ := (H.ex (k + 1) (z - C₂.d k v)).1 (by rw [map_sub, p.comm, hu, sub_self])
    have hz' : z = i.f (k + 1) x + C₂.d k v := by rw [hx]; abel
    subst hz'
    have hcyc : D₃.d k (p'.f k (w - b.f k v)) = 0 := by
      rw [← p'.comm, map_sub, hw, ← b.comm, map_add, add_sub_cancel_right, H.c1, pi0' H]
    obtain ⟨u', hu', hcu'⟩ := exists_cocycle_of_surjective_cohomologyMap c k (hc k).2 _ hcyc
    obtain ⟨E, hE, hpE⟩ := bd_lift p' H.ps' hcu'
    obtain ⟨v', rfl⟩ := H.ps k u'
    obtain ⟨y, hy⟩ := (H.ex' k (b.f k v' - (w - b.f k v) - E)).1 (by rw [map_sub, map_sub, ← H.c2, hpE]; abel)
    obtain ⟨t, ht⟩ := (H.ex (k + 1) (C₂.d k v')).1 (by rw [p.comm, hu'])
    have hdy : D₁.d k y = a.f (k + 1) t - a.f (k + 1) x := H.ii' (k + 1) (by
      rw [i'.comm, hy, map_sub, map_sub, map_sub, bd_zero hE, hw, ← b.comm, ← b.comm, ← ht, map_add, H.c1, H.c1, map_sub]
      abel)
    have hdxt : C₁.d (k + 1) (x - t) = 0 := H.ii (k + 2) (by
      rw [map_sub, map_sub, i.comm, i.comm, ht, C₂.dd, ← hz, map_zero, map_add, C₂.dd]; simp)
    obtain ⟨s, hs⟩ := bd_get (mem_coboundaries_of_injective_cohomologyMap a (k + 1) (ha (k + 1)).1 _ hdxt
      (by rw [map_sub, show a.f (k + 1) x - a.f (k + 1) t = D₁.d k (-y) by rw [map_neg, hdy]; abel]; exact bd_succ _))
    have e : i.f (k + 1) x + C₂.d k v = C₂.d k (v + v' + i.f k s) := by
      rw [map_add, map_add, ← i.comm, hs, ← ht, map_sub]; abel
    rw [e]; exact bd_succ _

theorem five (ha : ∀ j, Function.Bijective (hm a j)) (hc : ∀ j, Function.Bijective (hm c j)) (j : ℕ) :
    Function.Bijective (hm b j) := ⟨inj H ha hc j, surj H ha hc j⟩
end
end ComplexFiveLemma
end IntegralDuality
end
end
section

open ChangeOfWeight Classicality CategoryTheory

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace InducedComplexShortExact
open FreeActionCochainLift CoefficientFunctorKernelLift InducedCochainLift ReindexedTower

section fmod
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem jstab (a : FiniteCoefficientModule A Δ) (J : Ideal A) (δ : Δ) :
    ∀ v ∈ (J • ⊤ : Submodule A a.X), a.act δ v ∈ (J • ⊤ : Submodule A a.X) := fun v hv => by
  refine Submodule.smul_induction_on hv (fun r hr x _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]; exact add_mem hx hy

def idealSmulSubmodule (a : FiniteCoefficientModule A Δ) (J : Ideal A) : FiniteCoefficientModule A Δ where
  X := (J • ⊤ : Submodule A a.X)
  fin := by have := a.fin; exact Subtype.finite
  act := { toFun := fun δ => (a.act δ).restrict (jstab a J δ)
           map_one' := by ext v; simp
           map_mul' := fun δ δ' => by ext v; simp }

def idealSmulQuotient (a : FiniteCoefficientModule A Δ) (J : Ideal A) : FiniteCoefficientModule A Δ where
  X := a.X ⧸ (J • ⊤ : Submodule A a.X)
  fin := by have := a.fin; exact Finite.of_surjective _ (Submodule.mkQ_surjective _)
  act := { toFun := fun δ => Submodule.mapQ _ _ (a.act δ) (jstab a J δ)
           map_one' := by ext v; simp
           map_mul' := fun δ δ' => by ext v; simp }

def idealSmulInclusion (a : FiniteCoefficientModule A Δ) (J : Ideal A) : FiniteCoefficientModule.Hom (idealSmulSubmodule a J) a := ⟨Submodule.subtype _, fun δ v => rfl⟩
def prJ (a : FiniteCoefficientModule A Δ) (J : Ideal A) : FiniteCoefficientModule.Hom a (idealSmulQuotient a J) := ⟨Submodule.mkQ _, fun δ v => rfl⟩

theorem kill_inj {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : N →ₗ[A] M)
    (hφ : Function.Injective φ) (K : Ideal A) (h : (K • ⊤ : Submodule A M) = ⊥) : (K • ⊤ : Submodule A N) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
  rw [Submodule.mem_bot]
  refine hφ ?_
  rw [map_smul, map_zero]
  have : r • φ v ∈ (K • ⊤ : Submodule A M) := Submodule.smul_mem_smul hr trivial
  rwa [h, Submodule.mem_bot] at this

theorem smul_top_eq_bot_of_surjective {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (ψ : M →ₗ[A] N)
    (hψ : Function.Surjective ψ) (K : Ideal A) (h : (K • ⊤ : Submodule A M) = ⊥) : (K • ⊤ : Submodule A N) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
  obtain ⟨w, rfl⟩ := hψ v
  rw [Submodule.mem_bot, ← map_smul]
  have : r • w ∈ (K • ⊤ : Submodule A M) := Submodule.smul_mem_smul hr trivial
  rw [h, Submodule.mem_bot] at this
  rw [this, map_zero]

theorem sub_kill (a : FiniteCoefficientModule A Δ) (J : Ideal A) (m : ℕ) (h : (J ^ (m + 1) • ⊤ : Submodule A a.X) = ⊥) :
    (J ^ m • ⊤ : Submodule A (idealSmulSubmodule a J).X) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  show r • v.1 = 0
  have : r • v.1 ∈ ((J ^ m * J) • ⊤ : Submodule A a.X) := by
    rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul hr v.2
  rwa [← pow_succ, h, Submodule.mem_bot] at this

theorem quo_kill (a : FiniteCoefficientModule A Δ) (J : Ideal A) : (J • ⊤ : Submodule A (idealSmulQuotient a J).X) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (J • ⊤ : Submodule A a.X) v
  rw [Submodule.mem_bot]
  show r • (prJ a J).1 w = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr trivial)
end fmod

section nat
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {𝒳 𝒴 : PrimeToPFunctor A Γ U R} {τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V}

def tN (hτ : SemilinearNatMap 𝒳 𝒴 (fun _ => Eq) τ) (n : ℕ) : 𝒳.F n ⟶ 𝒴.F n where
  app X := Rep.ofHom ⟨{ toFun := τ n X, map_add' := map_add _, map_smul' := fun r v => hτ.lin n X r r v rfl },
    fun γ => LinearMap.ext fun v => hτ.rho n X γ v⟩
  naturality X Y f := by
    ext v
    exact hτ.nat n f v
end nat

section ses
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

theorem inducedCochainExact_val {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (j : ℕ) (c : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F M) j) y g :
    (show IndS P F M' from ((coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j c).1 y).1 g = fm F φ.1 ((show IndS P F M from c.1 y).1 g) := by
  rw [coefficientChangeMap_val]; rfl

theorem coefficientChangeMap_indMap_shortExact {M₁ M₂ M₃ : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M₁ M₂) (ψ : FiniteCoefficientModule.Hom M₂ M₃) (hi : Function.Injective (fm F φ.1))
    (hs : Function.Surjective (fm F ψ.1)) (he : Function.Exact (fm F φ.1) (fm F ψ.1)) (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j) ∧ Function.Surjective ((coefficientChangeMap 𝒜 ℬ (indMap P F ψ)).f j) ∧
      Function.Exact ((coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j) ((coefficientChangeMap 𝒜 ℬ (indMap P F ψ)).f j) := by
  refine ⟨fun c c' h => ?_, fun c => ci_lift 𝒜 ℬ P F ψ _ (fun v g => rfl) j c fun y g => hs _, fun c => ⟨fun h => ?_, ?_⟩⟩
  · refine Subtype.ext (funext fun y => ind_ext P F _ _ fun g => hi ?_)
    have e := congrArg (fun d : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F M₂) j => (show IndS P F M₂ from d.1 y).1 g) h
    exact (inducedCochainExact_val 𝒜 ℬ P F φ j c y g).symm.trans (e.trans (inducedCochainExact_val 𝒜 ℬ P F φ j c' y g))
  · refine ci_lift 𝒜 ℬ P F φ _ (fun v g => rfl) j c fun y g => (he _).1 ?_
    have e := congrArg (fun d : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F M₃) j => (show IndS P F M₃ from d.1 y).1 g) h
    exact (inducedCochainExact_val 𝒜 ℬ P F ψ j c y g).symm.trans (e.trans rfl)
  · rintro ⟨c', rfl⟩
    refine Subtype.ext (funext fun y => ind_ext P F _ _ fun g => ?_)
    exact (inducedCochainExact_val 𝒜 ℬ P F ψ j _ y g).trans ((congrArg (fm F ψ.1) (inducedCochainExact_val 𝒜 ℬ P F φ j c' y g)).trans
      ((he _).2 ⟨_, rfl⟩))
end ses
end InducedComplexShortExact
end IntegralDuality
end
end
section

open ChangeOfWeight Classicality CategoryTheory

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace IdealDevissageExactness
open ComplexFiveLemma InducedComplexShortExact FreeActionCochainLift CoefficientFunctorKernelLift InducedCochainLift ReindexedTower

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (Q : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem exact_functor_ideal_smul_inclusion (𝒵 : PrimeToPFunctor A Γ U R) (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (J : Ideal A) (h : (𝒵.I ^ 𝒵.κ n • ⊤ : Submodule A a.X) = ⊥) :
    Function.Injective (fm (𝒵.F n) (idealSmulInclusion a J).1) ∧ Function.Surjective (fm (𝒵.F n) (prJ a J).1) ∧
      Function.Exact (fm (𝒵.F n) (idealSmulInclusion a J).1) (fm (𝒵.F n) (prJ a J).1) :=
  𝒵.exact n (idealSmulSubmodule a J).X a.X (idealSmulQuotient a J).X (idealSmulInclusion a J).1 (prJ a J).1 a.fin h Subtype.val_injective
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)

variable {𝒳 𝒴 : PrimeToPFunctor A Γ U R} {τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V}

theorem dev (hτ : SemilinearNatMap 𝒳 𝒴 (fun _ => Eq) τ) (hI : 𝒴.I = 𝒳.I) (hκ : 𝒴.κ = 𝒳.κ) (n : ℕ)
    (hJ : ∀ (a : FiniteCoefficientModule A Q.Δ) (f : indRep Q (𝒳.F n) a ⟶ indRep Q (𝒴.F n) a), (𝒳.I • ⊤ : Submodule A a.X) = ⊥ →
      (∀ (v : IndS Q (𝒳.F n) a) g, (show IndS Q (𝒴.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
      ∀ j, Function.Bijective (hm (coefficientChangeMap 𝒜 ℬ f) j)) :
    ∀ (m : ℕ) (a : FiniteCoefficientModule A Q.Δ) (f : indRep Q (𝒳.F n) a ⟶ indRep Q (𝒴.F n) a), (𝒳.I ^ m • ⊤ : Submodule A a.X) = ⊥ →
      (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ →
      (∀ (v : IndS Q (𝒳.F n) a) g, (show IndS Q (𝒴.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
      ∀ j, Function.Bijective (hm (coefficientChangeMap 𝒜 ℬ f) j) := by
  intro m
  induction m with
  | zero =>
    intro a f h0 _ hf
    refine hJ a f (eq_bot_iff.2 ?_) hf
    rw [← h0]; exact Submodule.smul_mono_left (show 𝒳.I ≤ 𝒳.I ^ 0 by rw [pow_zero, Ideal.one_eq_top]; exact le_top)
  | succ m ih =>
    intro a f hm hk hf
    have hk' : (𝒴.I ^ 𝒴.κ n • ⊤ : Submodule A a.X) = ⊥ := by rw [hI, hκ]; exact hk
    obtain ⟨hi, hs, he⟩ := exact_functor_ideal_smul_inclusion Q 𝒳 n a 𝒳.I hk
    obtain ⟨hi', hs', he'⟩ := exact_functor_ideal_smul_inclusion Q 𝒴 n a 𝒳.I hk'
    have H : ShortExactComplexMap (coefficientChangeMap 𝒜 ℬ (indMap Q (𝒳.F n) (idealSmulInclusion a 𝒳.I))) (coefficientChangeMap 𝒜 ℬ (indMap Q (𝒳.F n) (prJ a 𝒳.I)))
        (coefficientChangeMap 𝒜 ℬ (indMap Q (𝒴.F n) (idealSmulInclusion a 𝒳.I))) (coefficientChangeMap 𝒜 ℬ (indMap Q (𝒴.F n) (prJ a 𝒳.I)))
        (coefficientChangeMap 𝒜 ℬ (inducedNatTrans Q (tN hτ n) (idealSmulSubmodule a 𝒳.I))) (coefficientChangeMap 𝒜 ℬ f) (coefficientChangeMap 𝒜 ℬ (inducedNatTrans Q (tN hτ n) (idealSmulQuotient a 𝒳.I))) :=
      { ii := fun j => (coefficientChangeMap_indMap_shortExact 𝒜 ℬ Q _ _ _ hi hs he j).1
        ps := fun j => (coefficientChangeMap_indMap_shortExact 𝒜 ℬ Q _ _ _ hi hs he j).2.1
        ex := fun j => (coefficientChangeMap_indMap_shortExact 𝒜 ℬ Q _ _ _ hi hs he j).2.2
        ii' := fun j => (coefficientChangeMap_indMap_shortExact 𝒜 ℬ Q _ _ _ hi' hs' he' j).1
        ps' := fun j => (coefficientChangeMap_indMap_shortExact 𝒜 ℬ Q _ _ _ hi' hs' he' j).2.1
        ex' := fun j => (coefficientChangeMap_indMap_shortExact 𝒜 ℬ Q _ _ _ hi' hs' he' j).2.2
        c1 := fun j v => Subtype.ext (funext fun y => by
          refine (coefficientChangeMap_val 𝒜 ℬ f j _ y).trans (Eq.trans ?_ (coefficientChangeMap_val 𝒜 ℬ _ j _ y).symm)
          refine ind_ext Q (𝒴.F n) _ _ fun g => ?_
          refine (hf _ g).trans ?_
          refine Eq.trans (congrArg (τ n _) (inducedCochainExact_val 𝒜 ℬ Q (𝒳.F n) (idealSmulInclusion a 𝒳.I) j v y g)) ?_
          refine (hτ.nat n (ModuleCat.ofHom (idealSmulInclusion a 𝒳.I).1) _).trans ?_
          exact congrArg (fm (𝒴.F n) (idealSmulInclusion a 𝒳.I).1)
            (congrArg (fun w : (indRep Q (𝒴.F n) (idealSmulSubmodule a 𝒳.I)).V => (show IndS Q (𝒴.F n) (idealSmulSubmodule a 𝒳.I) from w).1 g)
              (coefficientChangeMap_val 𝒜 ℬ (inducedNatTrans Q (tN hτ n) (idealSmulSubmodule a 𝒳.I)) j v y)).symm)
        c2 := fun j v => Subtype.ext (funext fun y => by
          refine (coefficientChangeMap_val 𝒜 ℬ _ j _ y).trans (Eq.trans ?_ (coefficientChangeMap_val 𝒜 ℬ _ j _ y).symm)
          refine ind_ext Q (𝒴.F n) _ _ fun g => ?_
          refine Eq.trans (congrArg (τ n _) (inducedCochainExact_val 𝒜 ℬ Q (𝒳.F n) (prJ a 𝒳.I) j v y g)) ?_
          refine (hτ.nat n (ModuleCat.ofHom (prJ a 𝒳.I).1) _).trans ?_
          refine congrArg (fm (𝒴.F n) (prJ a 𝒳.I).1) ?_
          refine Eq.trans ?_ (congrArg (fun w => (show IndS Q (𝒴.F n) a from w).1 g) (coefficientChangeMap_val 𝒜 ℬ f j v y)).symm
          exact (hf _ g).symm) }
    exact five H (ih _ _ (sub_kill a 𝒳.I m hm) (kill_inj (idealSmulInclusion a 𝒳.I).1 Subtype.val_injective _ hk) fun v g => rfl)
      (hJ _ _ (quo_kill a 𝒳.I) fun v g => rfl)
end
end IdealDevissageExactness
end IntegralDuality
end
end
section

open ChangeOfWeight Classicality

noncomputable section
namespace IntegralDuality

theorem filtrationDevissage_holds : Classicality.UnipotentQuasiIsoStatements.FiltrationDevissage := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 𝒴 τ P 𝒜 ℬ hτ hI hκ hJ n a f ha hf j
  exact IdealDevissageExactness.dev P.bare 𝒜 ℬ hτ hI hκ n (hJ n) (𝒳.κ n) a f ha ha hf j

end IntegralDuality

end
end
section

open NumberField IsDedekindDomain Matrix
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent siegel)

noncomputable section
namespace IntegralDuality
namespace TameConjugationEntryBound

theorem one_add_pow {R : Type} [Ring R] (N : R) (h : N * N = 0) (e : ℕ) : (1 + N) ^ e = 1 + e • N := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, add_zero, succ_nsmul]
    abel

theorem conj_sq {R : Type} [Ring R] (a b c : R) (hab : b * a = 1) (h : c * c = 0) : (a * c * b) * (a * c * b) = 0 := by
  calc (a * c * b) * (a * c * b) = a * (c * (b * a) * c) * b := by simp only [mul_assoc]
    _ = 0 := by rw [hab, mul_one, h, mul_zero, zero_mul]

theorem resChar_prime {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    (ringChar (𝓞 L ⧸ w.asIdeal)).Prime := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  exact CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) _

theorem resChar_mem {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    ((ringChar (𝓞 L ⧸ w.asIdeal) : ℕ) : 𝓞 L) ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

theorem val_nat_lt {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (n : ℕ)
    (h : (n : 𝓞 L) ∈ w.asIdeal) : Valued.v ((n : ℕ) : w.adicCompletion L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) (w.adicCompletion L)) n]
  exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) w _).trans_lt ((HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 h)

theorem mat_sq [Rank] {A : Type} [CommRing A] [StarRing A] (pr : siegel A →* GL (Fin Rank.r) A) (hpr : WeightedShifting.IsSiegelProjection pr)
    (y : siegel A) (hy : pr y = 1) : (UnitaryLift.mat y.1 - 1) * (UnitaryLift.mat y.1 - 1) = 0 := by
  set M := UnitaryLift.mat y.1 with hMd
  have h21 : M.toBlocks₂₁ = 0 := y.2
  have h11 : M.toBlocks₁₁ = 1 := by
    ext i j
    have := hpr y i j
    rw [hy] at this
    simpa [toBlocks₁₁] using this.symm
  have hu : M * UnitaryLift.EvenFormMatrix Rank.r A * Mᴴ = UnitaryLift.EvenFormMatrix Rank.r A := y.1.2
  have hM : M = fromBlocks 1 M.toBlocks₁₂ 0 M.toBlocks₂₂ := by rw [← h11, ← h21, fromBlocks_toBlocks]
  have h22 : M.toBlocks₂₂ = 1 := by
    rw [hM] at hu
    simp only [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply] at hu
    simp at hu
    exact hu.2
  rw [hM, h22, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply]
  simp

def cmpHom [Rank] {L : Fld} [NumberField L] [IsCMField L] (w : AdelicSymplecticBasics.Pl L) :
    Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →+* Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv L w) :=
  (reindexAlgEquiv ℤ (AdelicSymplecticBasics.Fv L w) IwahoriModel.VH.ix4).toRingHom.comp (AutomorphicRepresentationsGL.ev w).mapMatrix

theorem cmp_val [Rank] {L : Fld} [NumberField L] [IsCMField L] (w : AdelicSymplecticBasics.Pl L) (g : UUa L) :
    (unitaryLocalComponent w g).val = cmpHom w (UnitaryLift.mat g) := rfl

theorem cmp_sq [Rank] {L : Fld} [NumberField L] [IsCMField L] (w : AdelicSymplecticBasics.Pl L) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* ArithmeticGroupCohomology.GLa L Rank.r)
    (hpr : WeightedShifting.IsSiegelProjection prA) (y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hy : prA y = 1) :
    ((unitaryLocalComponent w y.1).val - 1) * ((unitaryLocalComponent w y.1).val - 1) = 0 := by
  rw [cmp_val, ← map_one (cmpHom w), ← map_sub, ← map_mul, mat_sq prA hpr y hy, map_zero]

end TameConjugationEntryBound
end IntegralDuality

namespace IntegralDuality
namespace TameConjugationEntryBound
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (H : Subgroup (UUa L)) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* ArithmeticGroupCohomology.GLa L Rank.r)

def orbRel : Setoid (Classicality.OpenSiegelOrbit H) where
  r z z' := ∃ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 ∧ z' = x • z
  iseqv := ⟨fun z => ⟨1, map_one _, (one_smul _ _).symm⟩,
    fun ⟨x, hx, e⟩ => ⟨x⁻¹, by simp [hx], by rw [e, inv_smul_smul]⟩,
    fun ⟨x, hx, e⟩ ⟨y, hy, f⟩ => ⟨y * x, by simp [hx, hy], by rw [f, e, mul_smul]⟩⟩

abbrev UnipotentOrbitQuotient : Type := Quotient (orbRel H prA)

variable {H prA}

theorem smul_comm_a (x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (h : H) (z : Classicality.OpenSiegelOrbit H) : x • (h • z) = h • (x • z) :=
  Subtype.ext (mul_assoc _ _ _).symm

theorem smul_comm_q (γ : siegel L) (h : H) (z : Classicality.OpenSiegelOrbit H) : γ • (h • z) = h • (γ • z) :=
  Subtype.ext (mul_assoc _ _ _).symm

theorem rel_right (h : H) {a b : Classicality.OpenSiegelOrbit H} (r : orbRel H prA a b) : orbRel H prA (h • a) (h • b) := by
  obtain ⟨x, hx, e⟩ := r
  exact ⟨x, hx, by rw [e, smul_comm_a]⟩

theorem rel_left (γ : siegel L) {a b : Classicality.OpenSiegelOrbit H} (r : orbRel H prA a b) : orbRel H prA (γ • a) (γ • b) := by
  obtain ⟨x, hx, e⟩ := r
  refine ⟨Classicality.siegelRationalToAdelic L γ * x * (Classicality.siegelRationalToAdelic L γ)⁻¹, by simp [hx], ?_⟩
  rw [e]
  show Classicality.siegelRationalToAdelic L γ • (x • a) = (Classicality.siegelRationalToAdelic L γ * x * (Classicality.siegelRationalToAdelic L γ)⁻¹) • (Classicality.siegelRationalToAdelic L γ • a)
  rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

instance actH : MulAction H (UnipotentOrbitQuotient H prA) where
  smul h := Quotient.map (h • ·) fun _ _ r => rel_right h r
  one_smul := Quotient.ind fun z => congrArg (Quotient.mk _) (one_smul _ z)
  mul_smul a b := Quotient.ind fun z => congrArg (Quotient.mk _) (mul_smul a b z)

instance actP : MulAction (siegel L) (UnipotentOrbitQuotient H prA) where
  smul γ := Quotient.map (γ • ·) fun _ _ r => rel_left γ r
  one_smul := Quotient.ind fun z => congrArg (Quotient.mk _) (one_smul _ z)
  mul_smul a b := Quotient.ind fun z => congrArg (Quotient.mk _) (mul_smul a b z)

def quotMap : Classicality.OpenSiegelOrbit H → UnipotentOrbitQuotient H prA := Quotient.mk _

theorem isZ1_unipotentOrbitQuotient : Classicality.IsUnipotentQuotient H prA (UnipotentOrbitQuotient H prA) quotMap where
  sur := Quotient.mk_surjective
  rel _ _ := Quotient.eq
  right _ _ := rfl
  left _ _ := rfl

theorem comm : SMulCommClass (siegel L) H (UnipotentOrbitQuotient H prA) where
  smul_comm γ h := Quotient.ind fun z => congrArg (Quotient.mk _) (smul_comm_q γ h z)


omit [Rank] in
theorem entry_le {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ} {g : TameTaylorWilesSystems.Gv v a} (hg : g ∈ TameTaylorWilesSystems.Kx v a)
    (i j : Fin a) : Valued.v (g.val i j - (1 : Matrix (Fin a) (Fin a) (TameTaylorWilesSystems.Fv v)) i j) ≤ 1 := by
  refine Valuation.map_sub_le _ ((TameTaylorWilesSystems.UnitaryFormTowers.mem_maximalCompact_iff₃.1 hg).1 i j) ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem tame {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {S : Finset (AdelicSymplecticBasics.Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
    (𝒬t : Classicality.GlobalLevelData Λ (2 * Rank.r) (Classicality.hU l S Jt)) {twistedPlaceIndex : ∀ n, 𝒬t.I n → AdelicSymplecticBasics.Pl L × ℕ} (huu : Classicality.UnitaryGlobalData 𝒬t twistedPlaceIndex)
    (hov : ∀ w, w ∈ UnitaryTraceFormula.ovP L l → w ∈ S) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* ArithmeticGroupCohomology.GLa L Rank.r) (hpr : WeightedShifting.IsSiegelProjection prA) :
    𝒬t.Tame (UnipotentOrbitQuotient (Classicality.hU l S Jt) prA) := by
  intro n z₁ k hk x hx hz
  induction z₁ using Quotient.ind with
  | _ z =>
  obtain ⟨y, hy, e⟩ := Quotient.exact hz
  have e1 : z.1 * (x.1)⁻¹ = y.1 * (z.1 * (((𝒬t.D n).j k).1)⁻¹) := congrArg Subtype.val e
  have hpx : (𝒬t.D n).p x = 1 := Subgroup.mem_bot.1 hx.2
  have hN : ∀ i, ((k i).val - 1) * ((k i).val - 1) = 0 := by
    intro i
    have hp : unitaryLocalComponent (Λ.w n i) x.1 = 1 := by rw [← huu.proj, hpx]; rfl
    have hj : unitaryLocalComponent (Λ.w n i) ((𝒬t.D n).j k).1 = k i := by rw [← huu.proj, (𝒬t.D n).pj]
    have e2 := congrArg (unitaryLocalComponent (Λ.w n i)) e1
    simp only [map_mul, map_inv, hp, hj, inv_one, mul_one] at e2
    set G := unitaryLocalComponent (Λ.w n i) z.1
    set Y := unitaryLocalComponent (Λ.w n i) y.1
    have e4 : Y * G = G * k i := mul_inv_eq_iff_eq_mul.1 (by rw [mul_assoc]; exact e2.symm)
    have e5 : k i = G⁻¹ * Y * G := by rw [mul_assoc, e4, inv_mul_cancel_left]
    have e6 : (k i).val - 1 = (G⁻¹).val * (Y.val - 1) * G.val := by
      rw [e5, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
    rw [e6]
    exact conj_sq _ _ _ (Units.mul_inv G) (cmp_sq _ prA hpr y hy)
  refine ⟨∏ i, ringChar (𝓞 L ⧸ (Λ.w n i).asIdeal), Nat.Coprime.prod_left fun i _ => ?_, fun i a b => ?_⟩
  · refine (Nat.coprime_primes (resChar_prime _) (Fact.out)).2 fun heq => ?_
    have hm := resChar_mem (Λ.w n i)
    rw [heq] at hm
    exact (huu.off n i).1 (hov _ hm)
  · have hk1 : (k i).val = 1 + ((k i).val - 1) := by abel
    rw [Pi.pow_apply, Units.val_pow_eq_pow_val, hk1, one_add_pow _ (hN i), Matrix.add_apply, add_sub_cancel_left,
      Matrix.smul_apply, nsmul_eq_mul, Valuation.map_mul]
    have hle : Valued.v (((k i).val - 1) a b) ≤ 1 := by
      rw [Matrix.sub_apply]; exact entry_le (hk i (Set.mem_univ i)) a b
    have hmem : (((∏ j, ringChar (𝓞 L ⧸ (Λ.w n j).asIdeal) : ℕ)) : 𝓞 L) ∈ (Λ.w n i).asIdeal := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => ringChar (𝓞 L ⧸ (Λ.w n j).asIdeal)) (Finset.mem_univ i)
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (resChar_mem _)
    exact (mul_le_of_le_one_right' hle).trans_lt (val_nat_lt _ _ hmem)

end TameConjugationEntryBound
end IntegralDuality

end
end
section

namespace IntegralDuality

theorem existsUnipotentQuotient_holds : Classicality.T.ExistsUnipotentQuotient := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 _ _ _ _ huu _ hlev _
  obtain ⟨S₀, _, hsh⟩ := hlev.shp
  exact ⟨TameConjugationEntryBound.UnipotentOrbitQuotient (Classicality.hU l S Jt) 𝒢.prA, TameConjugationEntryBound.actH, TameConjugationEntryBound.actP, TameConjugationEntryBound.quotMap, TameConjugationEntryBound.isZ1_unipotentOrbitQuotient, TameConjugationEntryBound.comm,
    TameConjugationEntryBound.tame 𝒬t huu (fun _ hw => hsh.sub (hsh.ov hw)) 𝒢.prA 𝒢.isSiegelProjectionA⟩

end IntegralDuality

end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open ArithmeticGroupCohomology (GLa)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.LevelPartAtL
section
variable {A Δ B : Type} [CommRing A] [Monoid Δ] [CommRing B]
def functorInducedAction (G : ModuleCat.{0} A ⥤ ModuleCat.{0} B) (a : FiniteCoefficientModule A Δ) : Δ →* AddMonoid.End (G.obj (ModuleCat.of A a.X)) where
  toFun d := (G.map (ModuleCat.ofHom (a.act d))).hom.toAddMonoidHom
  map_one' := AddMonoidHom.ext fun v => by
    show (G.map (ModuleCat.ofHom (a.act 1))).hom v = v
    have h : ModuleCat.ofHom (a.act 1) = 𝟙 (ModuleCat.of A a.X) := by rw [map_one]; rfl
    rw [h, G.map_id]; rfl
  map_mul' d d' := AddMonoidHom.ext fun v => by
    show (G.map (ModuleCat.ofHom (a.act (d * d')))).hom v =
      (G.map (ModuleCat.ofHom (a.act d))).hom ((G.map (ModuleCat.ofHom (a.act d'))).hom v)
    have h : ModuleCat.ofHom (a.act (d * d')) = ModuleCat.ofHom (a.act d') ≫ ModuleCat.ofHom (a.act d) := by
      rw [map_mul]; rfl
    rw [h, G.map_comp]; rfl
theorem functorInducedAction_apply (G : ModuleCat.{0} A ⥤ ModuleCat.{0} B) (a : FiniteCoefficientModule A Δ) (d : Δ) (v) :
    functorInducedAction G a d v = (G.map (ModuleCat.ofHom (a.act d))).hom v := rfl
end

variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ}

theorem mem_off {J' : AutomorphicCohomology.LocalLevelFamily L} (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = ⊤) {g : UUa L}
    (hg : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → unitaryLocalComponent w g = 1) : g ∈ unitaryProductLevel₂ J' :=
  IntegralDuality.UnitaryLevelSectionAtL.mem_prod.2 fun w => if hw : w ∈ UnitaryTraceFormula.ovP L l then by rw [hJ w hw]; trivial else by rw [hg w hw]; exact one_mem _

theorem mem_hU_of_cmpUU_eq_one {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {g : UUa L} (hg : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → unitaryLocalComponent w g = 1) :
    g ∈ hU l S Jt := mem_off (fun w hw => if_neg fun h => h.2 hw) hg

theorem mem_levelFullAtPrime₂ {Jt : AutomorphicCohomology.LocalLevelFamily L} {g : UUa L} (hg : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → unitaryLocalComponent w g = 1) :
    g ∈ levelFullAtPrime l Jt := mem_off (fun w hw => if_pos hw) hg

theorem exists_primePart_mem_ker_siegelProjection {S₀ : Finset (Pl L)} (pr : UUa L →* UUa L) (hpr : ∀ g w, unitaryLocalComponent w (pr g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) (u : prA.ker) :
    ∃ h : pr u.1.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA ⟨_, h⟩ = 1 := by
  have hev : ∀ w a b, AutomorphicRepresentationsGL.ev w ((pr u.1.1).1.val a b) =
      if w ∈ S₀ then AutomorphicRepresentationsGL.ev w (u.1.1.1.val a b) else (1 : GL (Fin (2 * Rank.r)) (Fv L w)).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) := by
    intro w a b
    rw [← AutomorphicCohomology.SplitPairComponents.cmp_val, hpr]
    split_ifs
    · rw [AutomorphicCohomology.SplitPairComponents.cmp_val]
    · rfl
  have hs : ∀ i j, u.1.1.1.val (.inr i) (.inl j) = 0 := fun i j => congrFun (congrFun u.1.2 i) j
  have hp : ∀ i j, u.1.1.1.val (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) i j := fun i j => by
    have h := isSiegelProjectionA u.1 i j
    rw [MonoidHom.mem_ker.1 u.2, Units.val_one] at h
    exact h.symm
  have h1 : pr u.1.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := by
    show (UnitaryLift.mat (pr u.1.1)).toBlocks₂₁ = 0
    refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => ?_
    show AutomorphicRepresentationsGL.ev w ((pr u.1.1).1.val (.inr i) (.inl j)) = AutomorphicRepresentationsGL.ev w 0
    rw [hev]
    split_ifs
    · rw [hs]
    · rw [map_zero, Units.val_one, Matrix.one_apply_ne (IwahoriModel.VH.ix4.injective.ne Sum.inr_ne_inl)]
  refine ⟨h1, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [isSiegelProjectionA]
  refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
  show AutomorphicRepresentationsGL.ev w ((pr u.1.1).1.val (.inl i) (.inl j)) = AutomorphicRepresentationsGL.ev w ((1 : Matrix (Fin Rank.r) (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) i j)
  rw [hev]
  split_ifs
  · rw [hp]
  · by_cases hij : i = j
    · subst hij; simp
    · rw [Units.val_one, Matrix.one_apply_ne (IwahoriModel.VH.ix4.injective.ne (fun h => hij (Sum.inl_injective h))),
        Matrix.one_apply_ne hij, map_zero]
end IntegralDuality.LevelPartAtL
end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.QuotientSectionFunctors
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L}
  {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Glob Lc pv κ) {σ : Type}

instance smulCommClass_siegel_openCell : SMulCommClass (siegel L) (hU l S Jt) (OpenSiegelOrbit (hU l S Jt)) where
  smul_comm γ h z := Subtype.ext (mul_assoc _ _ _).symm

theorem smulCommClass_siegel_of_isZ1 {Z₁ : Type} [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {b : OpenSiegelOrbit (hU l S Jt) → Z₁}
    (hZ : IsUnipotentQuotient (hU l S Jt) 𝒢.prA Z₁ b) : SMulCommClass (siegel L) (hU l S Jt) Z₁ where
  smul_comm γ h y := by
    obtain ⟨z, rfl⟩ := hZ.sur y
    rw [← hZ.right, ← hZ.left, ← hZ.left, ← hZ.right, smul_comm]

def pointPartAtL (z : OpenSiegelOrbit (hU l S Jt)) : Lc.G (2 * Rank.r) := 𝒢.jU z.1
def kerProjToLocalGroup : 𝒢.prA.ker →* Lc.G (2 * Rank.r) := 𝒢.jU.comp ((siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).subtype.comp 𝒢.prA.ker.subtype)
def jURestrictHU : hU l S Jt →* Lc.G (2 * Rank.r) := 𝒢.jU.comp (hU l S Jt).subtype

theorem cmpUU_proj_eq_one_of_not_mem_ovP {S₀ : Finset (Pl L)} (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (pr : UUa L →* UUa L)
    (hpr : ∀ g w, unitaryLocalComponent w (pr g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) (g : UUa L) (w : Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) :
    unitaryLocalComponent w (pr g) = 1 := by
  rw [hpr, if_neg]; rwa [← Finset.mem_coe, hS₀]

def sectionCodRestrictLevel (sp : Lc.G (2 * Rank.r) →* UUa L) (hsp : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) :
    Lc.G (2 * Rank.r) →* hU l S Jt := sp.codRestrict _ fun y => IntegralDuality.LevelPartAtL.mem_hU_of_cmpUU_eq_one (hsp y)

theorem sSec (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ) (hA : UnitaryDataAtPrime l 𝒢.jU Jt P) {S₀ : Finset (Pl L)}
    (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (pr : UUa L →* UUa L) (hpr : ∀ g w, unitaryLocalComponent w (pr g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (sp : Lc.G (2 * Rank.r) →* UUa L) (hsp : ∀ y, 𝒢.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1)
    (hcm : ∀ y g, 𝒢.jU g = 1 → Commute (sp y) g) :
    IntegralDuality.SectionFunctorData.IsCommutingSection (P.comapGlobalGroup (siegel L).subtype).bare (jURestrictHU 𝒢 (S := S) (Jt := Jt)) (pointPartAtL 𝒢 (S := S) (Jt := Jt)) (kerProjToLocalGroup 𝒢)
      ((levelFullAtPrime l Jt).subgroupOf (hU l S Jt)) (sectionCodRestrictLevel sp fun y => (hsp y).2) where
  iot γ z := by
    show 𝒢.jU (rationalToAdelicUnitary₂ L γ.1 * z.1) = P.ι γ.1 * 𝒢.jU z.1
    rw [map_mul, hA.iot]; rfl
  jzH h z := by
    show 𝒢.jU (z.1 * h.1⁻¹) = 𝒢.jU z.1 * (𝒢.jU h.1)⁻¹
    rw [map_mul, map_inv]
  jzU u z := by
    show 𝒢.jU (u.1.1 * z.1) = 𝒢.jU u.1.1 * 𝒢.jU z.1
    rw [map_mul]
  sec y := (hsp y).1
  spK y := Subgroup.mem_subgroupOf.2 (IntegralDuality.LevelPartAtL.mem_levelFullAtPrime₂ (hsp y).2)
  cm y g hg := Subtype.ext (hcm y g.1 hg).eq
  cUH u h z := Subtype.ext (mul_assoc _ _ _).symm
  dec u z := by
    obtain ⟨hs, hp⟩ := IntegralDuality.LevelPartAtL.exists_primePart_mem_ker_siegelProjection pr hpr 𝒢.prA 𝒢.isSiegelProjectionA u
    have hoff := cmpUU_proj_eq_one_of_not_mem_ovP hS₀ pr hpr u.1.1
    refine ⟨u * (⟨⟨pr u.1.1, hs⟩, hp⟩ : 𝒢.prA.ker)⁻¹, ?_, ⟨z.1⁻¹ * (pr u.1.1)⁻¹ * z.1, IntegralDuality.LevelPartAtL.mem_hU_of_cmpUU_eq_one fun w hw => ?_⟩,
      Subgroup.mem_subgroupOf.2 (IntegralDuality.LevelPartAtL.mem_levelFullAtPrime₂ fun w hw => ?_), Subtype.ext ?_⟩
    · show 𝒢.jU (u.1.1 * (pr u.1.1)⁻¹) = 1
      refine (hA.ker _).2 fun w hw => ?_
      rw [map_mul, map_inv, hpr, if_pos (by rw [← Finset.mem_coe, hS₀]; exact hw), mul_inv_cancel]
    · simp only [map_mul, map_inv, hoff w hw, inv_one, mul_one, inv_mul_cancel]
    · show unitaryLocalComponent w (z.1⁻¹ * (pr u.1.1)⁻¹ * z.1) = 1
      simp only [map_mul, map_inv, hoff w hw, inv_one, mul_one, inv_mul_cancel]
    · show u.1.1 * z.1 = u.1.1 * (pr u.1.1)⁻¹ * (z.1 * (z.1⁻¹ * (pr u.1.1)⁻¹ * z.1)⁻¹)
      group
section pk
variable {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {A O' : Type} [CommRing A]
  [CommRing O'] [Algebra O' A] {J : Ideal A} {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)}

def precompAddMonoidHom {V W Z₀ Z₁ : Type} [AddCommGroup V] [AddCommGroup W] (g : V →+ (Z₁ → W)) (b : Z₀ → Z₁) : V →+ (Z₀ → W) where
  toFun x z := g x (b z)
  map_zero' := funext fun z => by rw [map_zero]; rfl
  map_add' x x' := funext fun z => by rw [map_add]; rfl

theorem precompAddMonoidHom_apply {V W Z₀ Z₁ : Type} [AddCommGroup V] [AddCommGroup W] (g : V →+ (Z₁ → W)) (b : Z₀ → Z₁) (x : V) (z : Z₀) :
    precompAddMonoidHom g b x z = g x (b z) := rfl

set_option maxHeartbeats 1000000 in
theorem sFn1 (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ) {Z₁ : Type} [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁]
    {b : OpenSiegelOrbit (hU l S Jt) → Z₁} (hZ : IsUnipotentQuotient (hU l S Jt) 𝒢.prA Z₁ b) (Pk : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (hK : 𝒬t.K = (levelFullAtPrime l Jt).subgroupOf (hU l S Jt)) (n : ℕ) (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
    (hη : ∀ i (v : a.X), η i • v = 0) :
    IntegralDuality.SectionFunctorData.SectionFunctor (𝒰 := 𝒢.prA.ker) (P.comapGlobalGroup (siegel L).subtype).bare (Pk.𝒟.F n) a (IntegralDuality.LevelPartAtL.functorInducedAction (moduleReductionFunctor (J ^ Λ.κ n)) a)
      ((levelFullAtPrime l Jt).subgroupOf (hU l S Jt)) (precompAddMonoidHom (Pk.g n (ModuleCat.of A a.X)) b) := by
  have hfin : Finite (ModuleCat.of A a.X) := a.fin
  have hη' : ∀ i (v : ModuleCat.of A a.X), η i • v = 0 := hη
  have hg := Pk.g_inj n (ModuleCat.of A a.X) hfin hη'
  have := smulCommClass_siegel_of_isZ1 𝒢 hZ
  refine ⟨fun x x' hxx => hg.1 (funext fun y => ?_), fun φ => ⟨?_, ?_⟩, fun d x z => ?_, fun γ x z => ?_⟩
  · obtain ⟨z, hz⟩ := hZ.sur y
    rw [← hz]
    exact (precompAddMonoidHom_apply _ b x z).symm.trans ((congrFun hxx z).trans (precompAddMonoidHom_apply _ b x' z))
  · rintro ⟨x, rfl⟩
    refine ⟨fun k hk z => ?_, fun u z => ?_⟩
    · rw [precompAddMonoidHom_apply, precompAddMonoidHom_apply, hZ.right]
      exact ((hg.2 _).1 ⟨x, rfl⟩) k (by rw [hK]; exact hk) (b z)
    · have hb : b z = b (u • z) := (hZ.rel z (u • z)).2 ⟨u.1, MonoidHom.mem_ker.1 u.2, Subgroup.smul_def u z⟩
      exact (precompAddMonoidHom_apply _ b x (u • z)).trans ((congrArg _ hb.symm).trans (precompAddMonoidHom_apply _ b x z).symm)
  · rintro ⟨hK', hU'⟩
    choose z₀ hz₀ using hZ.sur
    have hφ : ∀ z, φ z = φ (z₀ (b z)) := fun z => by
      obtain ⟨x, hx, e⟩ := (hZ.rel (z₀ (b z)) z).1 (hz₀ (b z))
      exact (congrArg φ (e.trans (Subgroup.smul_def (⟨x, MonoidHom.mem_ker.2 hx⟩ : 𝒢.prA.ker) (z₀ (b z))).symm)).trans
        (hU' _ _)
    have hinv : ∀ k ∈ 𝒬t.K, ∀ y, φ (z₀ (k • y)) = φ (z₀ y) := fun k hk y => by
      obtain ⟨z, hz⟩ := hZ.sur y
      rw [← hz, ← hZ.right, ← hφ, ← hφ]
      exact hK' k (by rw [← hK]; exact hk) z
    have hψ : (fun y => φ (z₀ y)) ∈ Set.range (Pk.g n (ModuleCat.of A a.X)) := (hg.2 _).2 hinv
    obtain ⟨x, hx⟩ := hψ
    exact ⟨x, funext fun z => by rw [precompAddMonoidHom_apply, hx]; exact (hφ z).symm⟩
  · exact (precompAddMonoidHom_apply _ b _ z).trans ((IntegralDuality.CosetRepresentativeAction.g_nat Pk n hfin hη' hfin hη' (ModuleCat.ofHom (a.act d)) x (b z)).trans
      (congrArg _ (precompAddMonoidHom_apply _ b x z).symm))
  · exact (precompAddMonoidHom_apply _ b _ z).trans ((IntegralDuality.CosetRepresentativeAction.g_act Pk n _ hfin hη' γ x (b z)).trans
      ((congrArg (Pk.g n _ x) (hZ.left γ⁻¹ z).symm).trans (precompAddMonoidHom_apply _ b x _).symm))

attribute [local instance] IntegralDuality.SectionFunctorData.punitTrivialMulAction in
theorem sFn0 (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ) (Pk : CochainPackage 𝒬t J (siegel L) (OpenSiegelOrbit (hU l S Jt)) η c)
    (hK : 𝒬t.K = (levelFullAtPrime l Jt).subgroupOf (hU l S Jt)) (n : ℕ) (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
    (hη : ∀ i (v : a.X), η i • v = 0) :
    IntegralDuality.SectionFunctorData.SectionFunctor (𝒰 := PUnit) (P.comapGlobalGroup (siegel L).subtype).bare (Pk.𝒟.F n) a
      (IntegralDuality.LevelPartAtL.functorInducedAction (moduleReductionFunctor (J ^ Λ.κ n)) a) ((levelFullAtPrime l Jt).subgroupOf (hU l S Jt)) (Pk.g n (ModuleCat.of A a.X)) := by
  have hfin : Finite (ModuleCat.of A a.X) := a.fin
  have hη' : ∀ i (v : ModuleCat.of A a.X), η i • v = 0 := hη
  have hg := Pk.g_inj n (ModuleCat.of A a.X) hfin hη'
  refine ⟨hg.1, fun φ => ?_, fun d x z => ?_, fun γ x z => ?_⟩
  · rw [hg.2, hK]
    exact ⟨fun H => ⟨H, fun u z => rfl⟩, fun H => H.1⟩
  · exact IntegralDuality.CosetRepresentativeAction.g_nat Pk n hfin hη' hfin hη' (ModuleCat.ofHom (a.act d)) x z
  · exact IntegralDuality.CosetRepresentativeAction.g_act Pk n _ hfin hη' γ x z
end pk
end IntegralDuality.QuotientSectionFunctors
end
end
