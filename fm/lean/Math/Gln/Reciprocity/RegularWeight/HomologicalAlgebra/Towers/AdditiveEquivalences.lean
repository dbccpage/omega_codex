import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
section

open ChangeOfWeight

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ComplexAddEquivCohomology

section
variable {S S' : Type} [CommRing S] [CommRing S']

structure ComplexAddEquiv (C : NonnegCochainComplex S) (C' : NonnegCochainComplex S') : Type where
  e : ∀ j, C.X j ≃+ C'.X j
  comm : ∀ j v, e (j + 1) (C.d j v) = C'.d j (e j v)

variable {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'}

theorem symm_comm (E : ComplexAddEquiv C C') (j : ℕ) (w) : (E.e (j + 1)).symm (C'.d j w) = C.d j ((E.e j).symm w) := by
  apply (E.e (j + 1)).injective
  rw [E.comm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

def cocyclesAddEquiv (E : ComplexAddEquiv C C') (j : ℕ) : LinearMap.ker (C.d j) ≃+ LinearMap.ker (C'.d j) where
  toFun v := ⟨E.e j v.1, by rw [LinearMap.mem_ker, ← E.comm, LinearMap.mem_ker.1 v.2, map_zero]⟩
  invFun v := ⟨(E.e j).symm v.1, by rw [LinearMap.mem_ker, ← symm_comm, LinearMap.mem_ker.1 v.2, map_zero]⟩
  left_inv v := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)
  map_add' v w := Subtype.ext (map_add _ _ _)

theorem mem_coboundaries_iff_map_mem (E : ComplexAddEquiv C C') (j : ℕ) (v : C.X j) : v ∈ C.B j ↔ E.e j v ∈ C'.B j := by
  cases j with
  | zero =>
    show v ∈ (⊥ : Submodule S _) ↔ E.e 0 v ∈ (⊥ : Submodule S' _)
    simp only [Submodule.mem_bot]
    exact (AddEquivClass.map_eq_zero_iff (f := E.e 0)).symm
  | succ j =>
    show v ∈ LinearMap.range (C.d j) ↔ E.e (j + 1) v ∈ LinearMap.range (C'.d j)
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨E.e j w, (E.comm j w).symm⟩
    · rintro ⟨w, hw⟩
      refine ⟨(E.e j).symm w, ?_⟩
      rw [← symm_comm, hw, AddEquiv.symm_apply_apply]

def hcE (E : ComplexAddEquiv C C') (j : ℕ) : ComplexCohomology C j ≃+ ComplexCohomology C' j :=
  QuotientAddGroup.congr ((C.B j).submoduleOf (LinearMap.ker (C.d j))).toAddSubgroup
    ((C'.B j).submoduleOf (LinearMap.ker (C'.d j))).toAddSubgroup (cocyclesAddEquiv E j) (by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (mem_coboundaries_iff_map_mem E j y.1).1 hy
      · intro hx
        refine ⟨(cocyclesAddEquiv E j).symm x, ?_, (cocyclesAddEquiv E j).apply_symm_apply x⟩
        show (E.e j).symm x.1 ∈ C.B j
        rw [mem_coboundaries_iff_map_mem E j, AddEquiv.apply_symm_apply]
        exact hx)

theorem cohomologyAddEquiv_smul (E : ComplexAddEquiv C C') (j : ℕ) (t : S) (t' : S') (h : ∀ v, E.e j (t • v) = t' • E.e j v) (x : ComplexCohomology C j) :
    hcE E j (t • x) = t' • hcE E j x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    have hk : cocyclesAddEquiv E j (t • v) = t' • cocyclesAddEquiv E j v := Subtype.ext (h v.1)
    exact congrArg (fun w => (Submodule.Quotient.mk w : ComplexCohomology C' j)) hk

end
end ComplexAddEquivCohomology
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainComplexEquiv
open Classicality.ComplexAddEquivCohomology

section
variable {T T' Γ Y : Type} [CommRing T] [CommRing T'] [Group Γ] [MulAction Γ Y]
  {N : Rep.{0} T Γ} {N' : Rep.{0} T' Γ} (e : N.V ≃+ N'.V) (hρ : ∀ γ v, e (N.ρ γ v) = N'.ρ γ (e v))

def cochainAddEquiv (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ) : IntegralDuality.coch 𝒜 ℬ N n ≃+ IntegralDuality.coch 𝒜 ℬ N' n where
  toFun f := ⟨fun y => e (f.1 y), fun γ y => by show e (f.1 (γ • y)) = _; rw [f.2.1 γ y, hρ],
    fun y h => by show e (f.1 y) = 0; rw [f.2.2 y h, map_zero]⟩
  invFun f := ⟨fun y => e.symm (f.1 y), fun γ y => by
      show e.symm (f.1 (γ • y)) = N.ρ γ (e.symm (f.1 y))
      apply e.injective; rw [hρ, e.apply_symm_apply, e.apply_symm_apply, f.2.1 γ y],
    fun y h => by show e.symm (f.1 y) = 0; rw [f.2.2 y h, map_zero]⟩
  left_inv f := Subtype.ext (funext fun y => e.symm_apply_apply _)
  right_inv f := Subtype.ext (funext fun y => e.apply_symm_apply _)
  map_add' f g := Subtype.ext (funext fun y => map_add e _ _)

theorem dE (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) (v : IntegralDuality.coch 𝒜 ℬ N j) :
    cochainAddEquiv e hρ 𝒜 ℬ (j + 1) (IntegralDuality.dCo 𝒜 ℬ N j v) = IntegralDuality.dCo 𝒜 ℬ N' j (cochainAddEquiv e hρ 𝒜 ℬ j v) :=
  Subtype.ext (funext fun y => by
    show e ((IntegralDuality.dCo 𝒜 ℬ N j v).1 y) = (IntegralDuality.dCo 𝒜 ℬ N' j (cochainAddEquiv e hρ 𝒜 ℬ j v)).1 y
    rw [IntegralDuality.dCo_val, IntegralDuality.dCo_val]
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact map_zero e)

def cyE (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) : ComplexAddEquiv (cyC 𝒜 ℬ N) (cyC 𝒜 ℬ N') where
  e j := cochainAddEquiv e hρ 𝒜.fr ℬ.fr j
  comm j v := dE e hρ 𝒜.fr ℬ.fr j v

theorem cochainComplexAddEquiv_smul (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (t : T) (t' : T') (h : ∀ v, e (t • v) = t' • e v) (j : ℕ) (v) :
    (cyE e hρ 𝒜 ℬ).e j (t • v) = t' • (cyE e hρ 𝒜 ℬ).e j v :=
  Subtype.ext (funext fun y => h _)

end
end CochainComplexEquiv
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FunctorRepEquiv

section
variable {A R Γ 𝒢 σ σ' : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢]
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

theorem functorMap_id_apply₄ {M : Type} [AddCommGroup M] [Module A M] (v) : fm F (LinearMap.id : M →ₗ[A] M) v = v := by
  unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

def functorMapLinearEquiv {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (ψ : M ≃ₗ[A] N) :
    (F.obj (ModuleCat.of A M)).V ≃ₗ[R] (F.obj (ModuleCat.of A N)).V where
  toFun := fm F ψ.toLinearMap
  invFun := fm F ψ.symm.toLinearMap
  left_inv v := by
    show fm F ψ.symm.toLinearMap (fm F ψ.toLinearMap v) = v
    rw [functorMap_comp₂]
    have : (ψ.symm.toLinearMap ∘ₗ ψ.toLinearMap) = LinearMap.id := LinearMap.ext fun x => ψ.symm_apply_apply x
    rw [this, functorMap_id_apply₄]
  right_inv v := by
    show fm F ψ.toLinearMap (fm F ψ.symm.toLinearMap v) = v
    rw [functorMap_comp₂]
    have : (ψ.toLinearMap ∘ₗ ψ.symm.toLinearMap) = LinearMap.id := LinearMap.ext fun x => ψ.apply_symm_apply x
    rw [this, functorMap_id_apply₄]
  map_add' := map_add _
  map_smul' := map_smul _

variable (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢 σ') (a : FiniteCoefficientModule A P.Δ) (b : FiniteCoefficientModule A P'.Δ)
  (hK : ∀ k, k ∈ P.K ↔ k ∈ P'.K) (hι : ∀ γ, P.ι γ = P'.ι γ) (ψ : a.X ≃ₗ[A] b.X)
  (hψ : ∀ k (h : k ∈ P.K) (h' : k ∈ P'.K) v, ψ (a.act ⟨k, P.le k h⟩ v) = b.act ⟨k, P'.le k h'⟩ (ψ v))

include hK hψ

omit hK in
theorem hψs (k : 𝒢) (h : k ∈ P.K) (h' : k ∈ P'.K) (v) :
    ψ.symm (b.act ⟨k, P'.le k h'⟩ v) = a.act ⟨k, P.le k h⟩ (ψ.symm v) := by
  apply ψ.injective; rw [ψ.apply_symm_apply, hψ k h h', ψ.apply_symm_apply]

def inducedLinearEquiv : IndS P F a ≃ₗ[R] IndS P' F b where
  toFun f := ⟨fun g => functorMapLinearEquiv F ψ (f.1 g), fun k hk g => by
    show fm F (b.act _) (fm F ψ.toLinearMap (f.1 (g * k))) = fm F ψ.toLinearMap (f.1 g)
    rw [← f.2 k ((hK k).2 hk) g, functorMap_comp₂, functorMap_comp₂]; congr 2
    exact LinearMap.ext fun v => (hψ k ((hK k).2 hk) hk v).symm⟩
  invFun f := ⟨fun g => (functorMapLinearEquiv F ψ).symm (f.1 g), fun k hk g => by
    show fm F (a.act _) (fm F ψ.symm.toLinearMap (f.1 (g * k))) = fm F ψ.symm.toLinearMap (f.1 g)
    rw [← f.2 k ((hK k).1 hk) g, functorMap_comp₂, functorMap_comp₂]; congr 2
    exact LinearMap.ext fun v => (hψs P P' a b ψ hψ k hk ((hK k).1 hk) v).symm⟩
  left_inv f := Subtype.ext (funext fun g => (functorMapLinearEquiv F ψ).symm_apply_apply _)
  right_inv f := Subtype.ext (funext fun g => (functorMapLinearEquiv F ψ).apply_symm_apply _)
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => (functorMapLinearEquiv F ψ).map_smul c _)

def inducedRepAddEquiv : (indRep P F a).V ≃+ (indRep P' F b).V := (inducedLinearEquiv F P P' a b hK ψ hψ).toAddEquiv

include hι in
theorem inducedRepAddEquiv_equivariant (γ : Γ) (f) : inducedRepAddEquiv F P P' a b hK ψ hψ ((indRep P F a).ρ γ f) =
    (indRep P' F b).ρ γ (inducedRepAddEquiv F P P' a b hK ψ hψ f) :=
  Subtype.ext (funext fun g => by
    show fm F ψ.toLinearMap ((F.obj _).ρ γ (f.1 (P.ι γ⁻¹ * g))) = (F.obj _).ρ γ (fm F ψ.toLinearMap (f.1 (P'.ι γ⁻¹ * g)))
    rw [functorMap_rho, hι])

theorem inducedRepAddEquiv_C_smul (r : R) (f : (indRep P F a).V) :
    inducedRepAddEquiv F P P' a b hK ψ hψ ((MvPolynomial.C r : MvPolynomial σ R) • f) =
      (MvPolynomial.C r : MvPolynomial σ' R) • inducedRepAddEquiv F P P' a b hK ψ hψ f := by
  show inducedLinearEquiv F P P' a b hK ψ hψ (indA P F a (MvPolynomial.C r) f) =
    indA P' F b (MvPolynomial.C r) (inducedLinearEquiv F P P' a b hK ψ hψ f)
  simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
  exact (inducedLinearEquiv F P P' a b hK ψ hψ).map_smul r f

end
end FunctorRepEquiv
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FiniteAsProfiniteModule
open Classicality.ComplexAddEquivCohomology Classicality.CochainComplexEquiv Classicality.FunctorRepEquiv

theorem hcEq {A R Γ 𝒢 σ σ' Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y]
    (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢 σ') (a : FiniteCoefficientModule A P.Δ) (b : FiniteCoefficientModule A P'.Δ)
    (hK : ∀ k, k ∈ P.K ↔ k ∈ P'.K) (hι : ∀ γ, P.ι γ = P'.ι γ) (ψ : a.X ≃ₗ[A] b.X)
    (hψ : ∀ k (h : k ∈ P.K) (h' : k ∈ P'.K) v, ψ (a.act ⟨k, P.le k h⟩ v) = b.act ⟨k, P'.le k h'⟩ (ψ v))
    (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) :
    ∃ E : ComplexCohomology (cyC 𝒜 ℬ (indRep P F a)) j ≃+ ComplexCohomology (cyC 𝒜 ℬ (indRep P' F b)) j,
      ∀ r x, E ((MvPolynomial.C r : MvPolynomial σ R) • x) = (MvPolynomial.C r : MvPolynomial σ' R) • E x :=
  ⟨hcE (cyE (inducedRepAddEquiv F P P' a b hK ψ hψ) (inducedRepAddEquiv_equivariant F P P' a b hK hι ψ hψ) 𝒜 ℬ) j, fun r x =>
    cohomologyAddEquiv_smul _ j _ _ (fun v => cochainComplexAddEquiv_smul _ _ 𝒜 ℬ _ _ (fun w => inducedRepAddEquiv_C_smul F P P' a b hK ψ hψ r w) j v) x⟩

def profiniteOfFinite {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ'] (φ : Δ' →* Δ) (a : FiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ' where
  X := a.X
  act := a.act.comp φ
  F _ := ⊥
  anti _ _ _ := le_rfl
  stab i δ v hv := by
    rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  fin i := by
    have := a.fin
    exact Finite.of_surjective _ (Submodule.Quotient.mk_surjective (⊥ : Submodule A a.X))

def psiOf {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ'] (φ : Δ' →* Δ) (a : FiniteCoefficientModule A Δ) :
    a.X ≃ₗ[A] ((profiniteOfFinite φ a).q 0).X :=
  (Submodule.quotEquivOfEqBot (⊥ : Submodule A a.X) rfl).symm

theorem psiOf_act {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ'] (φ : Δ' →* Δ) (a : FiniteCoefficientModule A Δ) (δ : Δ') (v : a.X) :
    psiOf φ a (a.act (φ δ) v) = ((profiniteOfFinite φ a).q 0).act δ (psiOf φ a v) := rfl

def incl {Γ 𝒢 σ : Type} [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) : P.bare.Δ →* P.Δ where
  toFun k := ⟨k.1, P.le k.1 k.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem seesOf {A Γ Δ Δ' : Type} [CommRing A] [Group Γ] [Monoid Δ] [Monoid Δ'] {U : Ultrafilter ℕ} {R : ℕ → Type}
    [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (φ : Δ' →* Δ) (a : FiniteCoefficientModule A Δ) (k : ℕ)
    (hk : (𝒳.I ^ k • ⊤ : Submodule A a.X) = ⊥) : 𝒳.Sees (profiniteOfFinite φ a) := fun i =>
  ⟨k, fun x hx v => by
    have : x • (show a.X from v) ∈ (𝒳.I ^ k • ⊤ : Submodule A a.X) := Submodule.smul_mem_smul hx Submodule.mem_top
    rw [hk] at this; exact this⟩

end FiniteAsProfiniteModule
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FiniteModuleComparison
open Classicality.FiniteAsProfiniteModule

theorem brF_holds₂ : T.BrF := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ
  refine ⟨fun D hD a ⟨k, hk⟩ j => ?_, fun j b hb a ⟨k, hk⟩ => ?_⟩
  · obtain ⟨hB, hT⟩ := hD (profiniteOfFinite (incl P) a) (seesOf 𝒳 _ a k hk)
    obtain ⟨c, hc⟩ := hB 0 j
    refine ⟨c, ?_⟩
    have hev : ∀ᶠ n in (U : Filter ℕ), D < j →
        Subsingleton (ComplexCohomology (((𝒳.tw P.bare (profiniteOfFinite (incl P) a)).cy 𝒜 ℬ).X n 0) j) := by
      by_cases hj : D < j
      · exact (hT 0 j hj).mono fun n h _ => h
      · exact Eventually.of_forall fun n h => absurd h hj
    filter_upwards [hc, hev] with n hn hn'
    obtain ⟨E, -⟩ := hcEq (𝒳.F n) P P.bare a ((profiniteOfFinite (incl P) a).q 0) (fun _ => Iff.rfl) (fun _ => rfl)
      (psiOf _ a) (fun k h h' v => psiOf_act _ a (⟨k, h'⟩ : ↥P.bare.Δ) v) 𝒜 ℬ j
    obtain ⟨hf, hcard⟩ := hn
    refine ⟨?_, ?_, fun hj => ?_⟩
    · exact @Finite.of_equiv _ _ hf E.toEquiv.symm
    · rw [Nat.card_congr E.toEquiv]; exact hcard
    · exact @Equiv.subsingleton _ _ E.toEquiv (hn' hj)
  · have hK := hb (profiniteOfFinite (MonoidHom.id _) a) (seesOf 𝒳 _ a k hk) 0
    filter_upwards [hK] with n hn x
    obtain ⟨E, hE⟩ := hcEq (𝒳.F n) P P a ((profiniteOfFinite (MonoidHom.id _) a).q 0) (fun _ => Iff.rfl) (fun _ => rfl)
      (psiOf _ a) (fun k h h' v => psiOf_act _ a (⟨k, P.le k h'⟩ : ↥P.Δ) v) 𝒜 ℬ j
    apply E.injective
    rw [map_zero]
    exact (hE (b n) x).trans (hn (E x))

end FiniteModuleComparison
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwoVariableRingFacts

def UFacts : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) [IsLocalRing (PS E 2)], FiniteDimensional ℚ_[l] E → Irreducible ϖ →
  IsNoetherianRing (PS E 2) ∧ IsAdicComplete (maximalIdeal (PS E 2)) (PS E 2) ∧
  ∃ (_ : IsDomain (OE E)) (_ : IsDiscreteValuationRing (OE E)), IsAdicComplete (maximalIdeal (OE E)) (OE E) ∧
  (∃ (e : ℕ) (w : (OE E)ˣ), (l : OE E) = ϖ ^ e * w ∧ 0 < e) ∧
  (∀ o, algebraMap (OE E) (PS E 2) o = MvPowerSeries.C o) ∧
  (MvPowerSeries.C ϖ : PS E 2) ∈ maximalIdeal (PS E 2) ∧ (MvPowerSeries.X 0 : PS E 2) ∈ maximalIdeal (PS E 2) ∧
  (MvPowerSeries.X 1 : PS E 2) ∈ maximalIdeal (PS E 2) ∧
  (∀ k, 0 < k → (MvPowerSeries.X 0 - (l : PS E 2) ^ k : PS E 2) ∈ maximalIdeal (PS E 2)) ∧
  IsUnit (1 + MvPowerSeries.X 1 : PS E 2) ∧ IsUnit (MvPowerSeries.X 0 - 1 : PS E 2) ∧ CompleteLocalCoefficient (PS E 2) (MvPowerSeries.C ϖ) ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 2) ([MvPowerSeries.C ϖ] : List (PS E 2)) ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 2) ([MvPowerSeries.X 0, MvPowerSeries.X 1, MvPowerSeries.C ϖ] : List (PS E 2)) ∧
  (∀ k, 0 < k → RingTheory.Sequence.IsWeaklyRegular (PS E 2) ([MvPowerSeries.X 0 - (l : PS E 2) ^ k, MvPowerSeries.C ϖ] : List (PS E 2))) ∧
  (∀ k, RingTheory.Sequence.IsWeaklyRegular (PS E 2) ([MvPowerSeries.X 0 - (l : PS E 2) ^ k] : List (PS E 2))) ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 2) ([MvPowerSeries.X 0] : List (PS E 2)) ∧
  T.RegularModuloPowers (MvPowerSeries.C ϖ : PS E 2) [] [MvPowerSeries.X 0, MvPowerSeries.X 1] ∧
  T.RegularModuloPowers (MvPowerSeries.C ϖ : PS E 2) [MvPowerSeries.X 0, MvPowerSeries.X 1] [] ∧
  (∀ k, 0 < k → T.RegularModuloPowers (MvPowerSeries.C ϖ : PS E 2) [MvPowerSeries.X 0 - (l : PS E 2) ^ k] [MvPowerSeries.X 1]) ∧
  ∀ f : PowerSeries (OE E) →+* PS E 2, IsFirstVariableInclusion f → f (PowerSeries.C ϖ) = MvPowerSeries.C ϖ ∧
    ∃ (φ : PowerSeries (PS E 1) ≃ₐ[OE E] PS E 2) (f₀ : PowerSeries (OE E) →+* PS E 1),
      (φ : PowerSeries (PS E 1) →+* PS E 2).comp (PowerSeries.C.comp f₀) = f ∧ φ PowerSeries.X = MvPowerSeries.X 1 ∧
      φ (PowerSeries.C (MvPowerSeries.X 0)) = MvPowerSeries.X 0

end TwoVariableRingFacts
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace HeckeConeTransportStatements
def UnitMultipleConeFiniteness : Prop := T.TwOf → T.TowerLongExactSequence → T.TwLaw → T.TwFin → T.TowerNakayama → T.TwDep → ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D =>
  ∀ [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : A) (v w : Aˣ)
    (k h e p : ℕ) (l : List A) (C C' : ∀ n, MvPolynomial σ (R n)), h < k → (p : A) = ϖ ^ e * w → 0 < e → ϖ ∈ maximalIdeal A →
    (∀ x ∈ l, x ∈ maximalIdeal A) → 𝒳.I ≤ maximalIdeal A → IsTopologicallyNilpotentOn (maximalIdeal A) M → CompactnessFiltrationData P a ϖ k l M →
    (∀ n i j (x : ((𝒳.cy P 𝒜 ℬ M).X n i).X j), (C * C') n • x = x) →
    ∀ j, IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy P 𝒜 ℬ M).cone ((fun _ => MvPolynomial.X a) * C - 𝒳.al σ (ϖ ^ h * v))).L U j)
def IndTr : Prop := ∀ (O A Γ 𝒢 σ Y : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (𝒳₀ : PrimeToPFunctor O Γ U R₀)
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (b : ∀ n, MvPolynomial σ (R₀ n)),
  IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) → (∀ n (N : FiniteCoefficientModule O P.Δ) (x : Ind P (𝒳₀.F n) N), b n • x = x) →
  ∀ (M : ProfiniteCoefficientModule A P.Δ) n i j (x : ((𝒳.cy P 𝒜 ℬ M).X n i).X j), piPolynomialInclusion (O := O) R₀ σ A b n • x = x
def Str {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ] (g : A →+* B) (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule B Δ) : Prop :=
  ∃ e : M.X ≃+ M'.X, (∀ a v, e (a • v) = g a • e v) ∧ (∀ δ v, e (M.act δ v) = M'.act δ (e v)) ∧ ∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i
def ModTr : Prop := ∀ (A B Δ : Type) [CommRing A] [CommRing B] [Monoid Δ] (g : A →+* B) (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule B Δ) (x : A),
  Str g M M' → Str g (filteredQuotientSMul M x) (filteredQuotientSMul M' (g x))
open MvPowerSeries in
def Rings : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) [IsLocalRing (OE E)], FiniteDimensional ℚ_[l] E → Irreducible ϖ →
  ∃ (f₃ : PowerSeries (OE E) →+* PS E 3) (g g₁ : PS E 3 →ₐ[OE E] PS E 2) (g₂ : PS E 2 →ₐ[OE E] PS E 1) (ε₁ : PS E 1 →ₐ[OE E] OE E)
    (ε₃ : PS E 3 →ₐ[OE E] OE E) (φ₁ φ₂ : PowerSeries (PS E 2) ≃ₐ[OE E] PS E 3),
  IsNoetherianRing (PS E 3) ∧ IsAdicComplete (maximalIdeal (PS E 3)) (PS E 3) ∧
  CompleteLocalCoefficient (PS E 3) (C ϖ) ∧ CompleteLocalCoefficient (PS E 2) (C ϖ) ∧ CompleteLocalCoefficient (PS E 1) (C ϖ) ∧ CompleteLocalCoefficient (OE E) ϖ ∧
  (∀ o, f₃ (PowerSeries.C o) = C o) ∧
  (∀ f : PowerSeries (OE E) →+* PS E 2, IsFirstVariableInclusion f → (g : PS E 3 →+* PS E 2).comp f₃ = f ∧
     (φ₁ : PowerSeries (PS E 2) →+* PS E 3).comp (PowerSeries.C.comp f) = f₃ ∧
     (φ₂ : PowerSeries (PS E 2) →+* PS E 3).comp (PowerSeries.C.comp f) = f₃) ∧
  (ε₁ : PS E 1 →+* OE E).comp ((g₂ : PS E 2 →+* PS E 1).comp ((g₁ : PS E 3 →+* PS E 2).comp f₃)) = PowerSeries.constantCoeff ∧
  Function.Surjective g ∧ RingHom.ker g = Ideal.span {X 2} ∧ Function.Surjective g₁ ∧ RingHom.ker g₁ = Ideal.span {X 1} ∧
  Function.Surjective g₂ ∧ RingHom.ker g₂ = Ideal.span {X 1} ∧ Function.Surjective ε₁ ∧ RingHom.ker ε₁ = Ideal.span {X 0} ∧
  g₁ (X 2) = X 1 ∧ g₂ (g₁ (X 0)) = X 0 ∧ g (X 1) = X 1 ∧
  (∀ x, ε₃ x = constantCoeff x) ∧ (∀ x, constantCoeff (g x) = constantCoeff x) ∧ (∀ x, ε₁ (g₂ (g₁ x)) = ε₃ x) ∧
  φ₁ PowerSeries.X = X 1 ∧ φ₂ PowerSeries.X = X 2 ∧ φ₁ (PowerSeries.C (X 1)) = X 2 ∧ φ₂ (PowerSeries.C (X 1)) = X 1 ∧
  (RingHom.ker (ε₃ : PS E 3 →+* OE E)).height ≤ 3 ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), X 2] ∧ RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), X 2, X 0] ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), C ϖ] ∧ RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 2 : PS E 3), C ϖ] ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), X 2, C ϖ] ∧ T.RegularModuloPowers (C ϖ : PS E 3) [X 1, X 2] [X 0] ∧
  T.RegularModuloPowers (C ϖ : PS E 3) [X 1] [X 0, X 2] ∧ T.RegularModuloPowers (C ϖ : PS E 3) [X 2] [X 0, X 1] ∧
  (∃ (e : ℕ) (w : (OE E)ˣ), 0 < e ∧ (l : OE E) = ϖ ^ e * w) ∧ ∀ u : OE E, u ≠ 0 → ∃ (h : ℕ) (v : (OE E)ˣ), u = ϖ ^ h * v
end HeckeConeTransportStatements
end Classicality
end
end
section

open ChangeOfWeight Filter IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AugmentationExtension
section
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)]
  [∀ n, Algebra O (R₀ n)] {σ : Type}

theorem aug_inl (R : Type) [CommRing R] [Algebra O R] (ε : A →ₐ[O] O) (r : R) : TensorExtensionRing.aug R ε (TensorExtensionRing.inl O A R r) = r := by
  show (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp ε) fun _ _ => Commute.all _ _) (r ⊗ₜ[O] (1 : A)) = r
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem aug_inr (R : Type) [CommRing R] [Algebra O R] (ε : A →ₐ[O] O) (x : A) :
    TensorExtensionRing.aug R ε (TensorExtensionRing.inr O A R x) = algebraMap O R (ε x) := by
  show (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp ε) fun _ _ => Commute.all _ _) ((1 : R) ⊗ₜ[O] x) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem mapA_inl (R : Type) [CommRing R] [Algebra O R] (g : A →ₐ[O] B) (r : R) : TensorExtensionRing.mapA R g (TensorExtensionRing.inl O A R r) = TensorExtensionRing.inl O B R r := by
  show (Algebra.TensorProduct.map (AlgHom.id O R) g) (r ⊗ₜ[O] (1 : A)) = r ⊗ₜ[O] (1 : B)
  simp

theorem mapA_inr (R : Type) [CommRing R] [Algebra O R] (g : A →ₐ[O] B) (x : A) :
    TensorExtensionRing.mapA R g (TensorExtensionRing.inr O A R x) = TensorExtensionRing.inr O B R (g x) := by
  show (Algebra.TensorProduct.map (AlgHom.id O R) g) ((1 : R) ⊗ₜ[O] x) = (1 : R) ⊗ₜ[O] g x
  simp

theorem polyAugmentation_polyInl (ε : A →ₐ[O] O) (b : ∀ n, MvPolynomial σ (R₀ n)) : piPolynomialAugmentation R₀ σ ε (piPolynomialInclusion R₀ σ A b) = b := by
  funext n
  simp only [piPolynomialAugmentation, piPolynomialInclusion, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, MvPolynomial.map_map]
  rw [show (TensorExtensionRing.aug (R₀ n) ε).comp (TensorExtensionRing.inl O A (R₀ n)) = RingHom.id _ from RingHom.ext fun r => aug_inl _ ε r,
    MvPolynomial.map_id]

theorem polyCoeffChange_polyInl (g : A →ₐ[O] B) (b : ∀ n, MvPolynomial σ (R₀ n)) : chB R₀ σ g (piPolynomialInclusion R₀ σ A b) = piPolynomialInclusion R₀ σ B b := by
  funext n
  simp only [chB, piPolynomialInclusion, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, MvPolynomial.map_map]
  rw [show (TensorExtensionRing.mapA (R₀ n) g).comp (TensorExtensionRing.inl O A (R₀ n)) = TensorExtensionRing.inl O B (R₀ n) from RingHom.ext fun r => mapA_inl _ g r]

theorem polyAugmentation_X (ε : A →ₐ[O] O) (a : σ) :
    piPolynomialAugmentation R₀ σ ε (fun _ => MvPolynomial.X a) = fun _ => MvPolynomial.X a := by
  funext n; simp [piPolynomialAugmentation]

theorem polyCoeffChange_X (g : A →ₐ[O] B) (a : σ) :
    chB R₀ σ g (fun _ => MvPolynomial.X a) = fun _ => MvPolynomial.X a := by
  funext n; simp [chB]

variable {Γ : Type} [Group Γ] {U : Ultrafilter ℕ}

theorem polyAugmentation_scalar {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)} {e} (hX : IsExt 𝒳₀ 𝒳 e) (ε : A →ₐ[O] O) (x : A) :
    piPolynomialAugmentation R₀ σ ε (𝒳.al σ x) = 𝒳₀.al σ (ε x) := by
  funext n
  simp only [piPolynomialAugmentation, PrimeToPFunctor.al, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, MvPolynomial.map_C, hX.s₀, hX.s₁]
  rw [aug_inr]

theorem polyCoeffChange_scalar {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)} {𝒴 : PrimeToPFunctor B Γ U fun n => TensorExtensionRing O B (R₀ n)} {e e'}
    (hX : IsExt 𝒳₀ 𝒳 e) (hY : IsExt 𝒳₀ 𝒴 e') (g : A →ₐ[O] B) (x : A) : chB R₀ σ g (𝒳.al σ x) = 𝒴.al σ (g x) := by
  funext n
  simp only [chB, PrimeToPFunctor.al, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, MvPolynomial.map_C, hX.s₁, hY.s₁]
  rw [mapA_inr]

theorem aug_mapA (R : Type) [CommRing R] [Algebra O R] (g : A →ₐ[O] B) (ε : B →ₐ[O] O) (x : TensorExtensionRing O A R) :
    TensorExtensionRing.aug R ε (TensorExtensionRing.mapA R g x) = TensorExtensionRing.aug R (ε.comp g) x := by
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero ((TensorExtensionRing.aug R ε).comp (TensorExtensionRing.mapA R g))).trans (map_zero (TensorExtensionRing.aug R (ε.comp g))).symm
  | tmul r a =>
    show (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp ε) fun _ _ => Commute.all _ _)
      ((Algebra.TensorProduct.map (AlgHom.id O R) g) (r ⊗ₜ[O] a)) =
      (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp (ε.comp g)) fun _ _ => Commute.all _ _) (r ⊗ₜ[O] a)
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]; rfl
  | add x y hx hy =>
    have := congrArg₂ (· + ·) hx hy
    exact ((map_add ((TensorExtensionRing.aug R ε).comp (TensorExtensionRing.mapA R g)) x y).trans this).trans (map_add _ x y).symm

theorem polyAugmentation_polyCoeffChange (g : A →ₐ[O] B) (ε : B →ₐ[O] O) (b : ∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n))) :
    piPolynomialAugmentation R₀ σ ε (chB R₀ σ g b) = piPolynomialAugmentation R₀ σ (ε.comp g) b := by
  funext n
  simp only [piPolynomialAugmentation, chB, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, MvPolynomial.map_map]
  rw [show (TensorExtensionRing.aug (R₀ n) ε).comp (TensorExtensionRing.mapA (R₀ n) g) = TensorExtensionRing.aug (R₀ n) (ε.comp g) from RingHom.ext fun x => aug_mapA _ g ε x]

theorem mapA_surj (R : Type) [CommRing R] [Algebra O R] (g : A →ₐ[O] B) (hg : Function.Surjective g) :
    Function.Surjective (TensorExtensionRing.mapA R g) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul r b =>
    obtain ⟨a, rfl⟩ := hg b
    exact ⟨TensorExtensionRing.inl O A R r * TensorExtensionRing.inr O A R a, by
      rw [map_mul, mapA_inl, mapA_inr]
      show (r ⊗ₜ[O] (1 : B)) * ((1 : R) ⊗ₜ[O] g a) = r ⊗ₜ[O] g a
      simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩

theorem polyCoeffChange_surjective (g : A →ₐ[O] B) (hg : Function.Surjective g) : Function.Surjective (chB R₀ σ g) := by
  intro b
  choose c hc using fun n => MvPolynomial.map_surjective _ (mapA_surj (R₀ n) g hg) (b n)
  exact ⟨c, funext fun n => hc n⟩
end

section
variable {T T' L L' : Type} [CommRing T] [CommRing T'] [AddCommGroup L] [Module T L] [AddCommGroup L'] [Module T' L']
  (φ : T →+* T') (E : L ≃+ L') (hE : ∀ b x, E (b • x) = φ b • E x) (z' : Ideal T')
include hE

theorem zeroAt_push : ZeroAt (z'.comap φ) L → ZeroAt z' L' := fun h y => by
  obtain ⟨b, hb, hx⟩ := h (E.symm y)
  exact ⟨φ b, hb, by rw [← E.apply_symm_apply y, ← hE, hx, map_zero]⟩

theorem zeroAt_pull (hφ : Function.Surjective φ) : ZeroAt z' L' → ZeroAt (z'.comap φ) L := fun h x => by
  obtain ⟨b', hb, hx⟩ := h (E x)
  obtain ⟨b, rfl⟩ := hφ b'
  exact ⟨b, hb, E.injective (by rw [hE, hx, map_zero])⟩
end

theorem xmem {O : Type} [CommRing O] [IsLocalRing O] {k : ℕ} (i : Fin k) :
    (MvPowerSeries.X i : MvPowerSeries (Fin k) O) ∈ maximalIdeal (MvPowerSeries (Fin k) O) :=
  (IsLocalRing.mem_maximalIdeal _).2 fun hu => not_isUnit_zero (M₀ := O) (by simpa using hu.map MvPowerSeries.constantCoeff)

theorem str_semi {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ] {g : A →+* B} {M : ProfiniteCoefficientModule A Δ} {M' : ProfiniteCoefficientModule B Δ}
    (h : HeckeConeTransportStatements.Str g M M') : IsSemilinearlyEquiv g M M' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, h1, h2, fun i => ⟨i, fun v hv => (h3 i v).1 hv⟩, fun i => ⟨i, fun v hv => (h3 i v).2 hv⟩⟩

theorem str_comp {A B C Δ : Type} [CommRing A] [CommRing B] [CommRing C] [Monoid Δ] {g : A →+* B} {g' : B →+* C} {M : ProfiniteCoefficientModule A Δ}
    {M' : ProfiniteCoefficientModule B Δ} {M'' : ProfiniteCoefficientModule C Δ} (h : HeckeConeTransportStatements.Str g M M') (h' : HeckeConeTransportStatements.Str g' M' M'') : HeckeConeTransportStatements.Str (g'.comp g) M M'' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  exact ⟨e.trans e', fun a v => by simp [h1, h1'], fun δ v => by simp [h2, h2'], fun i v => (h3 i v).trans (h3' i _)⟩

theorem isExt_sub {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)} {e}
    (hX : IsExt 𝒳₀ 𝒳 e) (H : Subgroup Γ) : IsExt (𝒳₀.sub H) (𝒳.sub H) e where
  s₀ := hX.s₀
  s₁ := hX.s₁
  kap := hX.kap
  le := hX.le
  bij := hX.bij
  act n M γ v := hX.act n M γ v
  lin := hX.lin
  nat := hX.nat
end AugmentationExtension
end Classicality
end
end
