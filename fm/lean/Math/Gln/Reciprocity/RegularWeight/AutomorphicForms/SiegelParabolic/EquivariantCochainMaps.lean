import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.WeylOperatorsOnQuotients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.FreeModelComplexes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.UltrafilterConstancy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.DeterminantFromTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.ElementarySymmetricCoefficients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.InvariantSubalgebra
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EquivariantMapOnCochains
section
variable {T T' Γ Y : Type} [CommRing T] [CommRing T'] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {N : Rep.{0} T Γ} {N' : Rep.{0} T' Γ} (φ : N.V →+ N'.V) (hφ : ∀ γ v, φ (N.ρ γ v) = N'.ρ γ (φ v))

def cp (j : ℕ) (f : (cyC 𝒜 ℬ N).X j) : (cyC 𝒜 ℬ N').X j :=
  ⟨fun z => φ (f.1 z), fun γ z => by
    show φ (f.1 (γ • z)) = _
    rw [f.2.1 γ z, hφ], fun z h => by
    show φ (f.1 z) = 0
    rw [f.2.2 z h, map_zero]⟩

theorem equivariantCochainMap_apply (j : ℕ) (f : (cyC 𝒜 ℬ N).X j) (z) : (cp 𝒜 ℬ φ hφ j f).1 z = φ (f.1 z) := rfl

theorem cp_map_zero (j : ℕ) : cp 𝒜 ℬ φ hφ j 0 = 0 := Subtype.ext (funext fun z => map_zero φ)

theorem cp_comm_differential (j : ℕ) (f : (cyC 𝒜 ℬ N).X j) :
    cp 𝒜 ℬ φ hφ (j + 1) ((cyC 𝒜 ℬ N).d j f) = (cyC 𝒜 ℬ N').d j (cp 𝒜 ℬ φ hφ j f) := by
  apply Subtype.ext
  funext z
  show φ (if _ then _ else 0) = (if _ then _ else 0)
  split_ifs
  · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul, equivariantCochainMap_apply]
  · exact map_zero φ

theorem cp_mem_coboundaries (j : ℕ) (f : (cyC 𝒜 ℬ N).X j) (hf : f ∈ (cyC 𝒜 ℬ N).B j) :
    cp 𝒜 ℬ φ hφ j f ∈ (cyC 𝒜 ℬ N').B j := by
  cases j with
  | zero =>
    have h0 : f = 0 := hf
    subst h0
    rw [cp_map_zero]
    exact (Submodule.mem_bot _).2 rfl
  | succ j =>
    obtain ⟨b, rfl⟩ := hf
    exact ⟨cp 𝒜 ℬ φ hφ j b, (cp_comm_differential 𝒜 ℬ φ hφ j b).symm⟩

end
end EquivariantMapOnCochains
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PolynomialOperatorEvaluation
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

def ev (g : 𝒢) : (indRep P F M).V →+ FX P F M where
  toFun f := (show IndS P F M from f).1 g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_ind (f : (indRep P F M).V) (k : 𝒢) (hk : k ∈ P.K) (g : 𝒢) :
    fm F (M.act ⟨k, P.le k hk⟩) (ev P F M (g * k) f) = ev P F M g f := (show IndS P F M from f).2 k hk g

theorem ind_ext (f f' : (indRep P F M).V) (h : ∀ g, ev P F M g f = ev P F M g f') : f = f' :=
  Subtype.ext (funext h)

theorem ev_C (g : 𝒢) (r : R) (f : (indRep P F M).V) :
    ev P F M g ((MvPolynomial.C r : MvPolynomial σ R) • f) = r • ev P F M g f := by
  show (indA P F M (MvPolynomial.C r) f).1 g = _
  rw [MvPolynomial.algHom_C]
  rfl

theorem ev_sum {κ : Type} [Fintype κ] (g : 𝒢) (r : κ → R) (β : κ → (indRep P F M ⟶ indRep P F M)) (f : (indRep P F M).V) :
    ev P F M g ((∑ k, (MvPolynomial.C (r k) : MvPolynomial σ R) • β k).hom f) = ∑ k, r k • ev P F M g ((β k).hom f) := by
  rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Rep.smul_hom, Representation.IntertwiningMap.smul_apply, ev_C]

end
end PolynomialOperatorEvaluation
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NormMapEquivariance
open PolynomialOperatorEvaluation
section
variable {A R Γ W : Type} [CommRing A] [CommRing R] [Group Γ] [Group W] [Fintype W] [MulSemiringAction W R]
  (E : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (D : ModuleCat.{0} A ⥤ Rep.{0} (InvariantRing R W) Γ)
  (s : W → ∀ X, (E.obj X).V →+ (E.obj X).V) (i : ∀ X, (D.obj X).V →+ (E.obj X).V)

structure NormImageProperties : Prop where
  s_nat : ∀ w {X₁ X₂ : ModuleCat.{0} A} (f : X₁ ⟶ X₂) v, s w X₂ ((E.map f).hom v) = (E.map f).hom (s w X₁ v)
  s_rho : ∀ w X γ v, s w X ((E.obj X).ρ γ v) = (E.obj X).ρ γ (s w X v)
  s_mul : ∀ w w' X v, s w X (s w' X v) = s (w * w') X v
  inj : ∀ X, Function.Injective (i X)
  rng : ∀ X v, v ∈ Set.range (i X) ↔ ∃ x, ∑ w, s w X x = v
  nat : ∀ {X₁ X₂ : ModuleCat.{0} A} (f : X₁ ⟶ X₂) v, i X₂ ((D.map f).hom v) = (E.map f).hom (i X₁ v)
  rho : ∀ X γ v, i X ((D.obj X).ρ γ v) = (E.obj X).ρ γ (i X v)
  lin : ∀ X (r : InvariantRing R W) v, i X (r • v) = InvariantRing.val _ W r • i X v

variable {E D s i}

theorem ex_n (h : NormImageProperties E D s i) (X) (v : (E.obj X).V) : ∃ x, i X x = ∑ w, s w X v := (h.rng X _).2 ⟨v, rfl⟩

def nv (h : NormImageProperties E D s i) (X) (v : (E.obj X).V) : (D.obj X).V := Classical.choose (ex_n h X v)

theorem apply_nv_eq_sum (h : NormImageProperties E D s i) (X) (v : (E.obj X).V) : i X (nv h X v) = ∑ w, s w X v :=
  Classical.choose_spec (ex_n h X v)

def nA (h : NormImageProperties E D s i) (X) : (E.obj X).V →+ (D.obj X).V where
  toFun := nv h X
  map_zero' := h.inj X (by
    rw [apply_nv_eq_sum, map_zero]
    exact Finset.sum_eq_zero fun w _ => map_zero _)
  map_add' v v' := h.inj X (by
    rw [map_add (i X), apply_nv_eq_sum, apply_nv_eq_sum, apply_nv_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => map_add _ _ _)

theorem nA_eq_nv (h : NormImageProperties E D s i) (X) (v : (E.obj X).V) : nA h X v = nv h X v := rfl

theorem nA_apply_i_eq_card_smul (h : NormImageProperties E D s i) (X) (x : (D.obj X).V) : nA h X (i X x) = Fintype.card W • x := by
  apply h.inj X
  rw [nA_eq_nv, apply_nv_eq_sum, map_nsmul]
  obtain ⟨y, hy⟩ := (h.rng X (i X x)).1 ⟨x, rfl⟩
  have hw : ∀ w, s w X (i X x) = i X x := fun w => by
    rw [← hy, map_sum]
    simp only [h.s_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_const, Finset.card_univ]

theorem nA_rho_comm (h : NormImageProperties E D s i) (X) (γ : Γ) (v : (E.obj X).V) :
    nA h X ((E.obj X).ρ γ v) = (D.obj X).ρ γ (nA h X v) := by
  apply h.inj X
  rw [h.rho, nA_eq_nv, nA_eq_nv, apply_nv_eq_sum, apply_nv_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => h.s_rho w X γ v

theorem nA_naturality (h : NormImageProperties E D s i) {X₁ X₂ : ModuleCat.{0} A} (f : X₁ ⟶ X₂) (v : (E.obj X₁).V) :
    nA h X₂ ((E.map f).hom v) = (D.map f).hom (nA h X₁ v) := by
  apply h.inj X₂
  rw [h.nat, nA_eq_nv, nA_eq_nv, apply_nv_eq_sum, apply_nv_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => h.s_nat w f v

end
end NormMapEquivariance
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedNormInclusion
open PolynomialOperatorEvaluation NormMapEquivariance
section
variable {A R Γ 𝒢 σ W : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group W] [Fintype W] [MulSemiringAction W R]
  {E : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {D : ModuleCat.{0} A ⥤ Rep.{0} (InvariantRing R W) Γ}
  {s : W → ∀ X, (E.obj X).V →+ (E.obj X).V} {i : ∀ X, (D.obj X).V →+ (E.obj X).V} (h : NormImageProperties E D s i)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)
include h

theorem inclusion_comm_functorMap (φ : M.X →ₗ[A] M.X) (v : FX P D M) :
    i (ModuleCat.of A M.X) (fm D φ v) = fm E φ (i (ModuleCat.of A M.X) v) := h.nat _ v

theorem norm_comm_functorMap (φ : M.X →ₗ[A] M.X) (v : FX P E M) :
    nA h (ModuleCat.of A M.X) (fm E φ v) = fm D φ (nA h (ModuleCat.of A M.X) v) := nA_naturality h _ v

def iI : (indRep P D M).V →+ (indRep P E M).V where
  toFun f := (⟨fun g => i (ModuleCat.of A M.X) (ev P D M g f), fun k hk g => by
    show fm E _ (i _ (ev P D M (g * k) f)) = i _ (ev P D M g f)
    rw [← inclusion_comm_functorMap h P M, ev_ind P D M f k hk g]⟩ : IndS P E M)
  map_zero' := Subtype.ext (funext fun g => map_zero _)
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)

def nI : (indRep P E M).V →+ (indRep P D M).V where
  toFun f := (⟨fun g => nA h (ModuleCat.of A M.X) (ev P E M g f), fun k hk g => by
    show fm D _ (nA h _ (ev P E M (g * k) f)) = nA h _ (ev P E M g f)
    rw [← norm_comm_functorMap h P M, ev_ind P E M f k hk g]⟩ : IndS P D M)
  map_zero' := Subtype.ext (funext fun g => map_zero _)
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)

theorem ev_inducedInclusion (g : 𝒢) (f : (indRep P D M).V) : ev P E M g (iI h P M f) = i _ (ev P D M g f) := rfl

theorem ev_inducedNorm (g : 𝒢) (f : (indRep P E M).V) : ev P D M g (nI h P M f) = nA h _ (ev P E M g f) := rfl

theorem iI_rho_comm (γ : Γ) (f : (indRep P D M).V) : iI h P M ((indRep P D M).ρ γ f) = (indRep P E M).ρ γ (iI h P M f) :=
  Subtype.ext (funext fun g => h.rho _ γ _)

theorem nI_rho_comm (γ : Γ) (f : (indRep P E M).V) : nI h P M ((indRep P E M).ρ γ f) = (indRep P D M).ρ γ (nI h P M f) :=
  Subtype.ext (funext fun g => nA_rho_comm h _ γ _)

theorem iI_comm_of_isKer (Z : 𝒢 →₀ Module.End A M.X) (βE : indRep P E M ⟶ indRep P E M) (βD : indRep P D M ⟶ indRep P D M)
    (hE : IsKer P E M Z βE) (hD : IsKer P D M Z βD) (f : (indRep P D M).V) :
    βE.hom (iI h P M f) = iI h P M (βD.hom f) := by
  apply ind_ext
  intro g
  rw [ev_inducedInclusion]
  have e1 := congrFun (hE (iI h P M f)) g
  have e2 := congrFun (hD f) g
  refine e1.trans ?_
  show _ = i _ ((show IndS P D M from βD.hom f).1 g)
  rw [e2]
  simp only [kernelConvolution, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => (inclusion_comm_functorMap h P M _ _).symm

end
end InducedNormInclusion
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NormOnCohomology
open InteriorClassKilling₂ EquivariantMapOnCochains PolynomialOperatorEvaluation NormMapEquivariance InducedNormInclusion

theorem normSh_holds : EliminationNormStatements.NormSh := by
  intro A R Γ 𝒢 σ Y W κ _ _ _ _ _ _ _ _ _ E D s i P 𝒮 q c a t Z βE βD hsn hsr hss hs1 hsm hinj hrng hnat hrho hlin hK hE
  have h : NormImageProperties E D s i := ⟨hsn, hsr, hsm, hinj, hrng, hnat, hrho, hlin⟩
  rw [killsInteriorClasses_iff] at hE ⊢
  intro u hu
  have hu' : (cyC IntegralDuality.InvariantDownwardFamily.all 𝒮 (indRep P E a)).d q (cp IntegralDuality.InvariantDownwardFamily.all 𝒮 (iI h P a) (iI_rho_comm h P a) q u) = 0 := by
    rw [← cp_comm_differential, hu, cp_map_zero]
  have hB := cp_mem_coboundaries IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (nI h P a) (nI_rho_comm h P a) q _ (hE _ hu')
  have key : pc 𝒮 (∑ k, (MvPolynomial.C ((Fintype.card W : InvariantRing R W) * c * t k) : MvPolynomial σ (InvariantRing R W)) • βD k) u =
      cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (nI h P a) (nI_rho_comm h P a) q
        (pc 𝒮 (∑ k, (MvPolynomial.C (InvariantRing.val _ W (c * t k)) : MvPolynomial σ R) • βE k)
          (cp IntegralDuality.InvariantDownwardFamily.all 𝒮 (iI h P a) (iI_rho_comm h P a) q u)) := by
    apply Subtype.ext
    funext z
    rw [equivariantCochainMap_apply, cochainEndo_apply, cochainEndo_apply, equivariantCochainMap_apply]
    apply ind_ext
    intro g
    rw [ev_inducedNorm, ev_sum, ev_sum]
    have e : ∀ k, ev P E a g ((βE k).hom (iI h P a (u.1 z))) = i _ (ev P D a g ((βD k).hom (u.1 z))) := fun k => by
      rw [iI_comm_of_isKer h P a (Z k) _ _ (hK k).1 (hK k).2, ev_inducedInclusion]
    simp only [e, ← h.lin, ← map_sum, nA_apply_i_eq_card_smul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [key]
  exact hB

end NormOnCohomology
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedPointwiseMap
open EquivariantMapOnCochains PolynomialOperatorEvaluation

theorem ker_step {T : Type} [CommRing T] {C₁ C₂ C₃ : NonnegCochainComplex T} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃} (hs : KillingAlongLongExactSequence.IsShortExactComplexes f g)
    {c : T} (q : ℕ) (h3 : ∀ j, q = j + 1 → KillingAlongLongExactSequence.KillsCohomology C₃ j c) (v : C₁.X q) (hv : C₁.d q v = 0)
    (hf : f.f q v ∈ C₂.B q) : c • v ∈ C₁.B q := by
  obtain ⟨δ, hex, -⟩ := snake_lemma_holds T
  have hx : f.hmap q (Submodule.Quotient.mk ⟨v, hv⟩) = 0 :=
    (Submodule.Quotient.mk_eq_zero (p := (C₂.B q).submoduleOf (LinearMap.ker (C₂.d q)))
      (x := f.cocycleMap₃ q ⟨v, hv⟩)).2 hf
  have hc : c • (Submodule.Quotient.mk ⟨v, hv⟩ : C₁.H q) = 0 := by
    cases q with
    | zero =>
      have h0 := (hex C₁ C₂ C₃ f g hs).1 (hx.trans (map_zero _).symm)
      rw [h0, smul_zero]
    | succ j =>
      have hk : (Submodule.Quotient.mk ⟨v, hv⟩ : C₁.H (j + 1)) ∈ LinearMap.ker (f.hmap (j + 1)) := hx
      rw [← ((hex C₁ C₂ C₃ f g hs).2 j).2.2] at hk
      obtain ⟨z, hz⟩ := hk
      rw [← hz, ← map_smul, h3 j rfl z, map_zero]
  have := (Submodule.Quotient.mk_eq_zero (p := (C₁.B q).submoduleOf (LinearMap.ker (C₁.d q)))
    (x := c • (⟨v, hv⟩ : LinearMap.ker (C₁.d q)))).1 (by rw [Submodule.Quotient.mk_smul]; exact hc)
  exact this

section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem coefficientChangeMap_eq_cp {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (v : (cyC IntegralDuality.InvariantDownwardFamily.all ℬ N).X j) :
    (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all ℬ u).f j v = cp IntegralDuality.InvariantDownwardFamily.all ℬ u.hom.toLinearMap.toAddMonoidHom (fun γ v => Rep.hom_comm_apply u γ v) j v := by
  apply Subtype.ext
  funext z
  show (if (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y).fr.mem (Set.range z) then _ else (0 : N'.V)) = _
  split_ifs with h1
  · rfl
  · exact absurd trivial h1
end

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)
  {F₁ F₂ : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (ψ : FX P F₁ M →+ FX P F₂ M) (hψ : ∀ φ v, ψ (fm F₁ φ v) = fm F₂ φ (ψ v))

def pI : (indRep P F₁ M).V →+ (indRep P F₂ M).V where
  toFun f := (⟨fun g => ψ (ev P F₁ M g f), fun k hk g => by
    show fm F₂ _ (ψ (ev P F₁ M (g * k) f)) = ψ (ev P F₁ M g f)
    rw [← hψ, ev_ind P F₁ M f k hk g]⟩ : IndS P F₂ M)
  map_zero' := Subtype.ext (funext fun g => map_zero _)
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)

theorem ev_inducedPostcomp (g : 𝒢) (f : (indRep P F₁ M).V) : ev P F₂ M g (pI P M ψ hψ f) = ψ (ev P F₁ M g f) := rfl

theorem inducedPostcomp_equivariant (hρ : ∀ γ v, ψ ((F₁.obj (ModuleCat.of A M.X)).ρ γ v) = (F₂.obj (ModuleCat.of A M.X)).ρ γ (ψ v))
    (γ : Γ) (f : (indRep P F₁ M).V) : pI P M ψ hψ ((indRep P F₁ M).ρ γ f) = (indRep P F₂ M).ρ γ (pI P M ψ hψ f) :=
  Subtype.ext (funext fun g => hρ γ _)

theorem kernel_comm_inducedPostcomp (Z : 𝒢 →₀ Module.End A M.X) (β₁ : indRep P F₁ M ⟶ indRep P F₁ M) (β₂ : indRep P F₂ M ⟶ indRep P F₂ M)
    (h₁ : IsKer P F₁ M Z β₁) (h₂ : IsKer P F₂ M Z β₂) (f : (indRep P F₁ M).V) :
    β₂.hom (pI P M ψ hψ f) = pI P M ψ hψ (β₁.hom f) := by
  apply ind_ext
  intro g
  rw [ev_inducedPostcomp]
  have e1 := congrFun (h₂ (pI P M ψ hψ f)) g
  have e2 := congrFun (h₁ f) g
  refine e1.trans ?_
  show _ = ψ ((show IndS P F₁ M from β₁.hom f).1 g)
  rw [e2]
  simp only [kernelConvolution, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => (hψ _ _).symm

end
end InducedPointwiseMap
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EliminationBaseCase
open EquivariantMapOnCochains PolynomialOperatorEvaluation InducedPointwiseMap VanishingShiftDefs KillingAlongLongExactSequence

section
variable {A R Γ 𝒢 σ Y ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y]
  (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (δ : ι → Rˣ) (Pl : ι → R) (P : HeckeMonoidDatum Γ 𝒢 σ) (a : FiniteCoefficientModule A P.Δ) (q : ℕ) (g : R)

def Good (S : Set ι) (n : ℕ) (ψ : FX P (QuotientByRelations C δ Pl S) a →+ FX P C a) : Prop :=
  ∃ (hψ : ∀ φ v, ψ (fm _ φ v) = fm C φ (ψ v))
    (hρ : ∀ γ v, ψ (((QuotientByRelations C δ Pl S).obj (ModuleCat.of A a.X)).ρ γ v) = (C.obj (ModuleCat.of A a.X)).ρ γ (ψ v)),
    (∀ (r : R) v, ψ (r • v) = r • ψ v) ∧
    ∀ v : (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P (QuotientByRelations C δ Pl S) a)).X q,
      (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P (QuotientByRelations C δ Pl S) a)).d q v = 0 →
      cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (pI P a ψ hψ) (inducedPostcomp_equivariant P a ψ hψ hρ) q v ∈
        (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P C a)).B q →
      (MvPolynomial.C g : MvPolynomial σ R) ^ (q + 1) ^ n • v ∈
        (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P (QuotientByRelations C δ Pl S) a)).B q

theorem good_base : ∃ ψ, Good (Y := Y) C δ Pl P a q g ∅ 0 ψ := by
  obtain ⟨Z, hZ⟩ := NoRelationExactSequence.noRelationShortExact_holds A R Γ ι C δ Pl
  obtain ⟨hz, a₀, b, na, nb, hab⟩ := hZ (ModuleCat.of A a.X)
  have binj : Function.Injective b.hom := by
    intro x y hxy
    have hx : x - y ∈ Set.range a₀.hom := (hab.2.2 (x - y)).1 (by rw [map_sub, hxy, sub_self])
    obtain ⟨z, hz'⟩ := hx
    rw [Subsingleton.elim z 0, map_zero] at hz'
    exact sub_eq_zero.1 hz'.symm
  let e := AddEquiv.ofBijective b.hom.toLinearMap.toAddMonoidHom ⟨binj, hab.2.1⟩
  have be : ∀ v, b.hom (e.symm v) = v := fun v => e.apply_symm_apply v
  have hψ : ∀ φ v, e.symm.toAddMonoidHom (fm _ φ v) = fm C φ (e.symm.toAddMonoidHom v) := fun φ v => binj (by
    show b.hom (e.symm (fm _ φ v)) = b.hom (fm C φ (e.symm v))
    rw [be, InductionExactness.natural_comm_functorMap P a nb φ (e.symm v), be])
  have hρ : ∀ γ v, e.symm.toAddMonoidHom (((QuotientByRelations C δ Pl ∅).obj (ModuleCat.of A a.X)).ρ γ v) =
      (C.obj (ModuleCat.of A a.X)).ρ γ (e.symm.toAddMonoidHom v) := fun γ v => binj (by
    show b.hom (e.symm _) = b.hom ((C.obj (ModuleCat.of A a.X)).ρ γ (e.symm v))
    rw [be, Rep.hom_comm_apply, be])
  have hs : ∀ (r : R) v, e.symm.toAddMonoidHom (r • v) = r • e.symm.toAddMonoidHom v := fun r v => binj (by
    show b.hom (e.symm (r • v)) = b.hom (r • e.symm v)
    have hb : ∀ (r : R) x, b.hom (r • x) = r • b.hom x := fun r x => b.hom.toLinearMap.map_smul r x
    rw [be, hb, be])
  refine ⟨e.symm.toAddMonoidHom, hψ, hρ, hs, fun v hv hB => ?_⟩
  have h2 := cp_mem_coboundaries IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) nb).hom.toLinearMap.toAddMonoidHom
    (fun γ w => Rep.hom_comm_apply (InductionExactness.inducedRepHom₂ (P := P) (M := a) nb) γ w) q _ hB
  have h3 : cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) nb).hom.toLinearMap.toAddMonoidHom
      (fun γ w => Rep.hom_comm_apply (InductionExactness.inducedRepHom₂ (P := P) (M := a) nb) γ w) q
      (cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (pI P a _ hψ) (inducedPostcomp_equivariant P a _ hψ hρ) q v) = v := by
    apply Subtype.ext
    funext z
    exact ind_ext P _ a _ _ fun g' => be _
  rw [h3] at h2
  rw [pow_zero, pow_one]
  exact Submodule.smul_mem _ _ h2

end
end EliminationBaseCase
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EliminationInductionStep
open EquivariantMapOnCochains PolynomialOperatorEvaluation InducedPointwiseMap EliminationBaseCase VanishingShiftDefs KillingAlongLongExactSequence

section
variable {A R Γ 𝒢 σ Y ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y]
  (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (Mn : ℕ) (δ : ι → Rˣ) (Pl : ι → R) (P : HeckeMonoidDatum Γ 𝒢 σ) (a : FiniteCoefficientModule A P.Δ) (q : ℕ) (g : R)

theorem exp_le (q n : ℕ) : q ^ n * q + (q + 1) ^ n ≤ (q + 1) ^ (n + 1) := by
  have h1 : q ^ n ≤ (q + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ q) n
  rw [pow_succ]
  nlinarith

theorem good_step (hct : CTv C Mn δ Pl)
    (hK : ∀ k < q, KillsCohomology (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P C a)) k (MvPolynomial.C g))
    (S : Finset ι) (l : ι) (hl : l ∉ S) (ψ : FX P (QuotientByRelations C δ Pl ↑S) a →+ FX P C a)
    (hg : Good (Y := Y) C δ Pl P a q g ↑S S.card ψ) :
    ∃ ψ', Good (Y := Y) C δ Pl P a q g (insert l ↑S) (S.card + 1) ψ' := by
  obtain ⟨hψ, hρ, hs, hc⟩ := hg
  obtain ⟨Wf, hW⟩ := OneRelationExactSequence.oneRelationShortExact_holds A R Γ ι C Mn δ Pl hct (↑S) l (by exact_mod_cast hl)
  obtain ⟨a₁, b₁, a₂, b₂, na₁, nb₁, na₂, nb₂, h1, h2⟩ := hW (ModuleCat.of A a.X) a.fin
  have s₁ : IsShortExactComplexes (coefficientChangeMap (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) na₁))
      (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) nb₁)) :=
    CochainShortExact.coefficientChangeMap_shortExact₂ (InductionExactness.ind_inj na₁ h1.1) (InductionExactness.ind_surj nb₁ h1.2.1) (InductionExactness.ind_exact na₁ nb₁ h1.1 h1.2.2)
  have s₂ : IsShortExactComplexes (coefficientChangeMap (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) na₂))
      (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) nb₂)) :=
    CochainShortExact.coefficientChangeMap_shortExact₂ (InductionExactness.ind_inj na₂ h2.1) (InductionExactness.ind_surj nb₂ h2.2.1) (InductionExactness.ind_exact na₂ nb₂ h2.1 h2.2.2)
  have hKS := VanishingShiftInduction.upCore InducedCochainExactness.inducedCochainExact_holds OneRelationExactSequence.oneRelationShortExact_holds NoRelationExactSequence.noRelationShortExact_holds (P := P)
    (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (Mi := a) hct hK S
  have hup := up s₁ s₂ hKS
  have ha : ∀ (r : R) x, a₁.hom (r • x) = r • a₁.hom x := fun r x => a₁.hom.toLinearMap.map_smul r x
  let ψ' : FX P (QuotientByRelations C δ Pl (insert l ↑S)) a →+ FX P C a := ψ.comp a₁.hom.toLinearMap.toAddMonoidHom
  have hψ' : ∀ φ v, ψ' (fm _ φ v) = fm C φ (ψ' v) := fun φ v => by
    show ψ (a₁.hom (fm _ φ v)) = fm C φ (ψ (a₁.hom v))
    rw [InductionExactness.natural_comm_functorMap P a na₁, hψ]
  have hρ' : ∀ γ v, ψ' (((QuotientByRelations C δ Pl (insert l ↑S)).obj (ModuleCat.of A a.X)).ρ γ v) =
      (C.obj (ModuleCat.of A a.X)).ρ γ (ψ' v) := fun γ v => by
    show ψ (a₁.hom _) = _
    rw [Rep.hom_comm_apply, hρ]
    rfl
  have hs' : ∀ (r : R) v, ψ' (r • v) = r • ψ' v := fun r v => by
    show ψ (a₁.hom (r • v)) = r • ψ (a₁.hom v)
    rw [ha, hs]
  refine ⟨ψ', hψ', hρ', hs', fun v hv hB => ?_⟩
  have hv' : (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P (QuotientByRelations C δ Pl ↑S) a)).d q
      ((coefficientChangeMap (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) na₁)).f q v) = 0 := by
    rw [← NonnegCochainMap.comm, hv, map_zero]
  have heq : cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (pI P a ψ' hψ') (inducedPostcomp_equivariant P a ψ' hψ' hρ') q v =
      cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (pI P a ψ hψ) (inducedPostcomp_equivariant P a ψ hψ hρ) q
        ((coefficientChangeMap (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (InductionExactness.inducedRepHom₂ (P := P) (M := a) na₁)).f q v) := by
    rw [coefficientChangeMap_eq_cp]
    apply Subtype.ext
    funext z
    exact ind_ext P _ a _ _ fun g' => rfl
  have hIH := hc _ hv' (heq ▸ hB)
  rw [← map_smul] at hIH
  have hker := ker_step s₁ q (c := ((MvPolynomial.C g : MvPolynomial σ R) ^ q ^ S.card) ^ q)
    (fun j hj => by have h := (hup j (by omega)).2; rwa [← hj] at h) _ (by rw [map_smul, hv, smul_zero]) hIH
  rw [smul_smul, ← pow_mul, ← pow_add] at hker
  have hle := exp_le q S.card
  rw [show (q + 1) ^ (S.card + 1) = ((q + 1) ^ (S.card + 1) - (q ^ S.card * q + (q + 1) ^ S.card)) +
    (q ^ S.card * q + (q + 1) ^ S.card) by omega, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ hker

theorem good_all (hct : CTv C Mn δ Pl)
    (hK : ∀ k < q, KillsCohomology (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P C a)) k (MvPolynomial.C g)) :
    ∀ S : Finset ι, ∃ ψ, Good (Y := Y) C δ Pl P a q g ↑S S.card ψ := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Finset.card_empty]
    exact good_base C δ Pl P a q g
  | insert l S hl ih =>
    obtain ⟨ψ, hψ⟩ := ih
    rw [Finset.coe_insert, Finset.card_insert_of_notMem hl]
    exact good_step C Mn δ Pl P a q g hct hK S l hl ψ hψ

end
end EliminationInductionStep
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EliminationOnCohomology
open InteriorClassKilling₂ EquivariantMapOnCochains PolynomialOperatorEvaluation InducedPointwiseMap EliminationBaseCase

theorem elimSh_holds : EliminationNormStatements.ElimSh := by
  intro A R Γ 𝒢 σ Y ι κ _ _ _ _ _ _ _ C E Mn δ Pl P 𝒮 q g a t Z βC βE hE hct hK hZ hC
  subst hE
  have hg := EliminationInductionStep.good_all (Y := Y) C Mn δ Pl P a q g hct hK Finset.univ
  rw [Finset.coe_univ, Finset.card_univ] at hg
  obtain ⟨ψ, hψ, hρ, hs, hc⟩ := hg
  rw [killsInteriorClasses_iff] at hC ⊢
  intro u hu
  have hw : (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P (VanishingShiftDefs.QuotientByRelations C δ Pl Set.univ) a)).d q
      (pc 𝒮 (∑ k, (MvPolynomial.C (t k) : MvPolynomial σ R) • βE k) u) = 0 := by
    show (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _).d q ((coefficientChangeMap _ _ _).f q ((cyM _ _).f q u)) = 0
    rw [← NonnegCochainMap.comm, ← NonnegCochainMap.comm, hu, map_zero, map_zero]
  have hu' : (cyC IntegralDuality.InvariantDownwardFamily.all 𝒮 (indRep P C a)).d q (cp IntegralDuality.InvariantDownwardFamily.all 𝒮 (pI P a ψ hψ) (inducedPostcomp_equivariant P a ψ hψ hρ) q u) = 0 := by
    rw [← cp_comm_differential, hu, cp_map_zero]
  have h1 := hC _ hu'
  have h2 : cp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (pI P a ψ hψ) (inducedPostcomp_equivariant P a ψ hψ hρ) q
      (pc 𝒮 (∑ k, (MvPolynomial.C (t k) : MvPolynomial σ R) • βE k) u) =
      pc 𝒮 (∑ k, (MvPolynomial.C (t k) : MvPolynomial σ R) • βC k)
        (cp IntegralDuality.InvariantDownwardFamily.all 𝒮 (pI P a ψ hψ) (inducedPostcomp_equivariant P a ψ hψ hρ) q u) := by
    apply Subtype.ext
    funext z
    rw [equivariantCochainMap_apply, cochainEndo_apply, cochainEndo_apply, equivariantCochainMap_apply]
    apply ind_ext
    intro g'
    rw [ev_inducedPostcomp, ev_sum, ev_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs, kernel_comm_inducedPostcomp P a ψ hψ (Z k) (βE k) (βC k) (hZ k).2 (hZ k).1, ev_inducedPostcomp]
  have h3 := hc _ hw (h2 ▸ h1)
  have h4 : pc 𝒮 (∑ k, (MvPolynomial.C (g ^ (q + 1) ^ Fintype.card ι * t k) : MvPolynomial σ R) • βE k) u =
      (MvPolynomial.C g : MvPolynomial σ R) ^ (q + 1) ^ Fintype.card ι •
        pc 𝒮 (∑ k, (MvPolynomial.C (t k) : MvPolynomial σ R) • βE k) u := by
    apply Subtype.ext
    funext z
    show _ = (MvPolynomial.C g : MvPolynomial σ R) ^ (q + 1) ^ Fintype.card ι •
      (pc 𝒮 (∑ k, (MvPolynomial.C (t k) : MvPolynomial σ R) • βE k) u).1 z
    rw [cochainEndo_apply, cochainEndo_apply]
    apply ind_ext
    intro g'
    rw [ev_sum, ← map_pow, ev_C, ev_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul]
  rw [h4]
  exact h3

end EliminationOnCohomology
end Classicality
end
end
section

namespace Classicality

theorem intSh_holds : Classicality.T.IntSh := InteriorKillingAssembly.intSh_of EliminationOnCohomology.elimSh_holds NormOnCohomology.normSh_holds

end Classicality

end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace LocalGaloisRelation
open IntegralIdealPowers UltralimitBoundDefs
variable {l : ℕ} [Fact l.Prime]

theorem relL (hD : NewtonDeterminantTraceDefs.DetTr) (hLF : T.LocFin) {L : Fld} [NumberField L] {U : Ultrafilter ℕ}
    {S : ℕ → Set (AdelicSymplecticBasics.Pl L)} {N : ℕ} {t : (ℕ → G) → Ql l} {a : ℕ → Ql l} {P : Ideal Zb} {j : Qb →+* Ql l}
    {Φ : PadicHodge.LRep l N → (ℕ → Ql l) → Prop} {r : (ℕ → G) → GL (Fin N) (Ql l)} (hP : P.IsMaximal)
    (hBd : BdE l t a) (hX : ApproximationHypothesis l L U S N t a j Φ) (hS : IsInternalSequenceRep L U S r)
    (htr : ∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) (hGF : IsGivenByTraceForm L t r) :
    IsRelationLimit (PadicHodge.localGaloisComap j L P) (fun g => r fun _ => PadicHodge.res j g) a Φ := by
  intro m
  obtain ⟨s, g, C, hgL, hrC⟩ := hGF
  obtain ⟨B, hB0, hCB⟩ := IntegralProjectionEntryBounds.ent_bd C
  obtain ⟨e, he⟩ := IntegralProjectionEntryBounds.e_exists (l := l) hB0
  obtain ⟨P0, hP0⟩ := hD N
  have hNf : 0 < ‖(N.factorial : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
  obtain ⟨e2, he2⟩ := IntegralProjectionEntryBounds.e_exists (l := l) (inv_pos.2 hNf)
  obtain ⟨E, -, htE, haE⟩ := hBd
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => (LocalLiftingRing.mem_coefficientRing_iff.1 (haE i)).2
  have ht1 : ∀ γ, ‖t γ‖ ≤ 1 := fun γ => (LocalLiftingRing.mem_coefficientRing_iff.1 (htE γ)).2
  obtain ⟨x, hx1, hx2⟩ := hX (m + e + e2)
  have hU := fun i => UniformTraceApproximation.unif_x hLF hS hP htr hx2 (hgL i)
  have hU1 := UniformTraceApproximation.unif_x hLF hS hP htr hx2 (q := 1) (fun _ => (Gal L).one_mem)
  obtain ⟨n, hn1, hnU, hn1'⟩ := (hx1.and ((Filter.eventually_all.2 hU).and hU1)).exists
  obtain ⟨J, hJ, σ, b, hσ, hQ⟩ := hn1
  have hσh : ∀ i, IsHom (Gal L) (σ i) := fun i => (hσ i).1.1
  refine ⟨J, hJ, fun i => PadicHodge.localPullbackRep j (σ i), b, fun i => (hσ i).2.2.2, fun c hc => ?_⟩
  have hc' : ∀ z ∈ c.support, PadicHodge.res j z.1 ∈ loc L P ∧ ‖c z‖ ≤ 1 := fun z hz => ⟨(hc z hz).1, (hc z hz).2⟩
  refine ⟨fun hrel s0 t0 => ?_, fun hrel => ?_⟩
  · have hQ' := fun Q hQ0 => (hQ Q hQ0).trans (eps_mono (l := l) (show m + e ≤ m + e + e2 by omega))
    have hU' : ∀ i, ∀ g' ∈ loc L P, ‖x n (g' * g i n) - t ((fun _ => g') * g i)‖ ≤ ‖(l : Ql l)‖ ^ (m + e) :=
      fun i g' hg' => (hnU i g' hg').trans (eps_mono (by omega))
    exact UltralimitTracePart.tr_part hrC hCB he ha1 σ hσh b (x n) (fun i => g i n) (fun i => hgL i n) hQ' hU' c
      (fun z => PadicHodge.res j z.1) (fun z => z.2) hc' hrel s0 t0
  · have hUd : ∀ g' ∈ loc L P, ‖x n g' - t (fun _ => g')‖ ≤ ‖(l : Ql l)‖ ^ (m + e + e2) := fun g' hg' => by
      simpa using hn1' g' hg'
    exact (UltralimitDeterminantPart.det_part hS.mul htr ht1 P0 (fun A => hP0 (Ql l) A) he2 ha1 σ hσh b (x n) hQ hUd c
      (fun z => PadicHodge.res j z.1) (fun z => z.2) hc' hrel).trans (eps_mono (by omega))
end LocalGaloisRelation
end Classicality
end
end
section

namespace Classicality
theorem uLimLoc_holds : T.ULimLoc :=
  fun hLF _ _ _ _ _ _ _ _ _ _ _ _ _ hP hj hBd hX hS htr hGF =>
    ⟨ConstantSequenceRepresentation.isIntegralRepOverFiniteExt_local hLF hS hP hj, LocalGaloisRelation.relL detTr_holds hLF hP hBd hX hS htr hGF⟩
end Classicality

end
section

namespace Classicality
theorem invariantsGenerated_holds : Classicality.InvariantMapsStatements.InvariantsGenerated := GenerationAssembly.gen_of DeltaIdealMembership.del_holds InvariantGenerationStep.step_holds GenerationBaseCase.base_holds
end Classicality

end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientMapExistence
open SectionRestrictionMapDefs BlockPositionRelations QuotientClassAdditivity
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)}
  {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
  {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁]
  {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  {ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n}
theorem exE (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) (π : siegel L →* GLq L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ)
    (hP : IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂)) (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V)
    (hrC : IsSectionRestrictionMap Pk₁ Pk₂ π sA b ρ rC) : ∃ τE, IsRestrictionDescent Pk₁ Pk₂ π ρ rC τE := by
  obtain ⟨τE, h1, h2⟩ := exG Pk₁.hE Pk₂.hE π ρ (rel_mem hR hP) rC hrC.nat
  exact ⟨τE, h1, h2⟩
end
end QuotientMapExistence
theorem QuotientMapExistence.rmE : SectionRestrictionMapDefs.RmE := by
  intro hds _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
    O' A Z₁ _ _ _ _ _ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC hrC
  exact QuotientMapExistence.exE Pk₁ Pk₂ 𝒢.π 𝒢.sA b k6 k8 rC hrC
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DescentToNorms
section
variable {A Γ₁ Γ₂ W₁ W₂ : Type} [CommRing A] [Group Γ₁] [Group Γ₂] [Group W₁] [Fintype W₁] [Group W₂] [Fintype W₂] {U : Ultrafilter ℕ}
  {R₁ R₂ : ℕ → Type} [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)] [∀ n, MulSemiringAction W₁ (R₁ n)] [∀ n, MulSemiringAction W₂ (R₂ n)]
  {ℰ₁ : PrimeToPFunctor A Γ₁ U R₁} {ℰ₂ : PrimeToPFunctor A Γ₂ U R₂} {𝒟₁ : PrimeToPFunctor A Γ₁ U fun n => InvariantRing (R₁ n) W₁} {𝒟₂ : PrimeToPFunctor A Γ₂ U fun n => InvariantRing (R₂ n) W₂}
  {s₁ : ∀ n, W₁ → ∀ X, ((ℰ₁.F n).obj X).V →+ ((ℰ₁.F n).obj X).V} {i₁ : ∀ n X, ((𝒟₁.F n).obj X).V →+ ((ℰ₁.F n).obj X).V}
  {s₂ : ∀ n, W₂ → ∀ X, ((ℰ₂.F n).obj X).V →+ ((ℰ₂.F n).obj X).V} {i₂ : ∀ n X, ((𝒟₂.F n).obj X).V →+ ((ℰ₂.F n).obj X).V}
theorem exists_descent_to_norms (π : Γ₁ →* Γ₂) (ρ : ∀ n, R₁ n →+* R₂ n) (ρW : ∀ n, InvariantRing (R₁ n) W₁ → InvariantRing (R₂ n) W₂)
    (hW : ∀ n x, InvariantRing.val _ _ (ρW n x) = ρ n (InvariantRing.val _ _ x)) (hn₁ : IsNorm ℰ₁ 𝒟₁ s₁ i₁) (hn₂ : IsNorm ℰ₂ 𝒟₂ s₂ i₂)
    (τE : ∀ n X, ((ℰ₁.F n).obj X).V →+ (((ℰ₂.inf π).F n).obj X).V) (hτ : SemilinearNatMap ℰ₁ (ℰ₂.inf π) (fun n x y => y = ρ n x) τE)
    (hsum : ∀ n X v, ∃ v', τE n X (∑ w, s₁ n w X v) = ∑ w, s₂ n w X v') :
    ∃ τD : ∀ n X, ((𝒟₁.F n).obj X).V →+ (((𝒟₂.inf π).F n).obj X).V, SemilinearNatMap 𝒟₁ (𝒟₂.inf π) (fun n x y => y = ρW n x) τD ∧
      ∀ n X v, i₂ n X (τD n X v) = τE n X (i₁ n X v) := by
  let τP : ∀ n X, ((ℰ₁.F n).obj X).V →+ ((ℰ₂.F n).obj X).V := fun n X => τE n X
  have pnat : ∀ n {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τP n Y (((ℰ₁.F n).map f).hom v) = ((ℰ₂.F n).map f).hom (τP n X v) :=
    fun n X Y f v => hτ.nat n f v
  have prho : ∀ n X γ v, τP n X (((ℰ₁.F n).obj X).ρ γ v) = ((ℰ₂.F n).obj X).ρ (π γ) (τP n X v) := fun n X γ v => hτ.rho n X γ v
  have plin : ∀ n X (r : R₁ n) v, τP n X (r • v) = ρ n r • τP n X v := fun n X r v => hτ.lin n X r _ v rfl
  have ex : ∀ n X v, ∃ v', i₂ n X v' = τP n X (i₁ n X v) := by
    intro n X v
    obtain ⟨x, hx⟩ := (hn₁.rng n X (i₁ n X v)).1 ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := hsum n X x
    obtain ⟨y, hy⟩ := (hn₂.rng n X _).2 ⟨v', rfl⟩
    exact ⟨y, by rw [hy, ← hx]; exact hv'.symm⟩
  choose τ0 hτ0 using ex
  let τD : ∀ n X, ((𝒟₁.F n).obj X).V →+ ((𝒟₂.F n).obj X).V := fun n X =>
    { toFun := τ0 n X
      map_zero' := hn₂.inj n X (by simp only [hτ0, map_zero])
      map_add' := fun v w => hn₂.inj n X (by simp only [hτ0, map_add]) }
  have hD : ∀ n X v, τD n X v = τ0 n X v := fun _ _ _ => rfl
  have dnat : ∀ n {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τD n Y (((𝒟₁.F n).map f).hom v) = ((𝒟₂.F n).map f).hom (τD n X v) := by
    intro n X Y f v
    apply hn₂.inj n Y
    simp only [hD, hτ0, hn₂.nat, hn₁.nat, pnat]
  have drho : ∀ n X γ v, τD n X (((𝒟₁.F n).obj X).ρ γ v) = ((𝒟₂.F n).obj X).ρ (π γ) (τD n X v) := by
    intro n X γ v
    apply hn₂.inj n X
    simp only [hD, hτ0, hn₂.rho, hn₁.rho, prho]
  have dlin : ∀ n X (r : InvariantRing (R₁ n) W₁) v, τD n X (r • v) = ρW n r • τD n X v := by
    intro n X r v
    apply hn₂.inj n X
    simp only [hD, hτ0, hn₂.lin, hn₁.lin, plin, hW]
  refine ⟨τD, ⟨fun n X Y f v => dnat n f v, fun n X γ v => drho n X γ v, fun n X r r' v hr => ?_⟩, fun n X v => hτ0 n X v⟩
  subst hr
  exact dlin n X r v
end
end DescentToNorms
theorem DescentToNorms.rmD : SectionRestrictionMapDefs.RmD := by
  intro hds _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
    O' A Z₁ _ _ _ _ _ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC τE hrC hτE hsum
  exact DescentToNorms.exists_descent_to_norms 𝒢.π ρ (fun n x => ρW n x) k7 Pk₁.hD Pk₂.hD τE hτE.nat hsum
end Classicality
end
end
section

open Classicality.SectionRestrictionMapDefs

namespace Classicality
theorem rMap_holds (hC : RmC) (hN : RmN) (hB : RmB) : T.LeviRestriction := by
  have hE : RmE := QuotientMapExistence.rmE
  have hD : RmD := DescentToNorms.rmD
  intro h5 hds _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ _ _ _ _ _ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8
  obtain ⟨rC, hrC⟩ := hC L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8
  obtain ⟨τE, hτE⟩ := hE hds L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC hrC
  have hn := hN L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC τE hrC hτE
  obtain ⟨τD, hτD, hi⟩ := hD hds L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC τE hrC hτE hn
  exact ⟨τD, hτD, hB h5 L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5' h6 h7 h8
    O' A Z₁ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8 rC τE τD hrC hτE hτD hi⟩
end Classicality

end
