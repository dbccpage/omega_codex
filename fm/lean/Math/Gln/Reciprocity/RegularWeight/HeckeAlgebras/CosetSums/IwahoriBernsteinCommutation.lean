import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RefinedPointTransport
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayRelation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LatticeRestriction
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.FiveLemma
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IwahoriHeckeBernstein
open Classicality Classicality.SphericalHeckeProperties Classicality.HeckeFiniteGenerationBernstein Classicality.IdealizerQuotientRelation

variable {L : Fld} [NumberField L] {v : Pl L} {N : ℕ}

theorem mem_idl_iff_mem_ideal {y : (lev L v N).hecke} : y ∈ levelIdealInIdealizer L v N ↔ (y : MonoidAlgebra ℚ (GLv (Fin N) v)) ∈ (lev L v N).ideal :=
  Iff.rfl

def idealizerLeftMul (h : (lev L v N).hecke) : Module.End ℚ (IwahoriHeckeQuotientModule L v N) :=
  (levelIdealInIdealizer L v N).mapQ (levelIdealInIdealizer L v N) (LinearMap.mulLeft ℚ h) fun y hy => by
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mem_idl_iff_mem_ideal]
    exact (lev L v N).ideal.mul_mem_left _ (mem_idl_iff_mem_ideal.1 hy)

theorem idealizerLeftMul_mk (h y : (lev L v N).hecke) : idealizerLeftMul h (mk y) = mk (h * y) := rfl

theorem end_ext {E E' : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} (h : ∀ y, E (mk y) = E' (mk y)) : E = E' :=
  Submodule.linearMap_qext _ (LinearMap.ext h)

theorem idealizerLeftMul_mul (h h' : (lev L v N).hecke) : idealizerLeftMul (h * h') = idealizerLeftMul h * idealizerLeftMul h' :=
  end_ext fun y => by rw [Module.End.mul_apply, idealizerLeftMul_mk, idealizerLeftMul_mk, idealizerLeftMul_mk, mul_assoc]

theorem idealizerLeftMul_sub (h h' : (lev L v N).hecke) : idealizerLeftMul (h - h') = idealizerLeftMul h - idealizerLeftMul h' :=
  end_ext fun y => by rw [LinearMap.sub_apply, idealizerLeftMul_mk, idealizerLeftMul_mk, idealizerLeftMul_mk, sub_mul]; rfl

theorem mem_ideal_of_idealizerLeftMul_eq_zero {h : (lev L v N).hecke} (h0 : idealizerLeftMul h = 0) :
    (h : MonoidAlgebra ℚ (GLv (Fin N) v)) ∈ (lev L v N).ideal := by
  have e := LinearMap.congr_fun h0 (mk 1)
  rw [idealizerLeftMul_mk, mul_one, LinearMap.zero_apply] at e
  exact mem_idl_iff_mem_ideal.1 ((Submodule.Quotient.mk_eq_zero _).1 e)

variable (a : (lev L v N).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))

def polynomialHeckeOperator₂ (P : MvPolynomial (Fin N ⊕ Fin N) ℚ) : Module.End ℚ (IwahoriHeckeQuotientModule L v N) := idealizerLeftMul ⟨a.op P, a.mem P⟩

theorem rel_polynomialHeckeOperator (P : MvPolynomial (Fin N ⊕ Fin N) ℚ) : Rel a (polynomialHeckeOperator₂ a P) P := fun y w hw => by
  rw [polynomialHeckeOperator₂, idealizerLeftMul_mk, mk_eq]
  have := (lev L v N).ideal.neg_mem hw
  rwa [neg_sub] at this

variable {a}

theorem rel_uniq {E E' : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P : MvPolynomial (Fin N ⊕ Fin N) ℚ} (h : Rel a E P)
    (h' : Rel a E' P) : E = E' :=
  end_ext fun y => by rw [rel_app h, rel_app h']

variable (a)

theorem polynomialHeckeOperator_zero : polynomialHeckeOperator₂ a 0 = 0 :=
  rel_uniq (rel_polynomialHeckeOperator a 0) (by simpa using rel_sub (rel_polynomialHeckeOperator a 0) (rel_polynomialHeckeOperator a 0))

theorem polynomialHeckeOperator_add (P Q : MvPolynomial (Fin N ⊕ Fin N) ℚ) : polynomialHeckeOperator₂ a (P + Q) = polynomialHeckeOperator₂ a P + polynomialHeckeOperator₂ a Q := by
  have h := rel_sub (rel_polynomialHeckeOperator a P) (rel_sub (rel_polynomialHeckeOperator a 0) (rel_polynomialHeckeOperator a Q))
  rw [polynomialHeckeOperator_zero, zero_sub, sub_neg_eq_add, zero_sub, sub_neg_eq_add] at h
  exact rel_uniq (rel_polynomialHeckeOperator a _) h

set_option synthInstance.maxHeartbeats 200000 in
def polynomialHeckeAlgHom : MvPolynomial (Fin N ⊕ Fin N) ℚ →ₐ[ℚ] Module.End ℚ (IwahoriHeckeQuotientModule L v N) where
  toFun := polynomialHeckeOperator₂ a
  map_one' := rel_uniq (rel_polynomialHeckeOperator a 1) rel_one
  map_mul' P Q := rel_uniq (rel_polynomialHeckeOperator a _) (rel_mul (rel_polynomialHeckeOperator a P) (rel_polynomialHeckeOperator a Q))
  map_zero' := polynomialHeckeOperator_zero a
  map_add' := polynomialHeckeOperator_add a
  commutes' c := by
    have h := rel_smul c (rel_one (a := a))
    rw [← Algebra.algebraMap_eq_smul_one] at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact rel_uniq (rel_polynomialHeckeOperator a _) h

set_option synthInstance.maxHeartbeats 200000 in
theorem polynomialHeckeAlgHom_apply (P : MvPolynomial (Fin N ⊕ Fin N) ℚ) : polynomialHeckeAlgHom a P = idealizerLeftMul ⟨a.op P, a.mem P⟩ := rfl

end IwahoriHeckeBernstein
end IntegralDuality

namespace Classicality
namespace HeckeFiniteGenerationBernstein
open SphericalHeckeProperties IntegralDuality.IwahoriHeckeBernstein EichlerShimuraIwahori.IwahoriHeckeStatements

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem bernsteinCommutation_holds (hR : IdealizerIwahoriHeckeModule) (hF : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) : BernsteinCommutation := by
  intro L _ v N a ha j hj
  obtain ⟨ld, hI, hK, hq, R, hf, -, hth⟩ := hR L v N a ha
  have eT : elt (doubleCosetIndicator₃ (iwahoriSubgroup ld N) (simpleReflectionGL N j)) = tOp L v N j := by
    rw [hI]; exact IwahoriHeckeBaseAction.cosetSumElement_indicator₂ (simpleReflectionGL N j)
  have hfT := hf _ (IntegralDuality.ElementarySymmetricMembership.good_ind ld (simpleReflectionGL N j))
  rw [eT] at hfT
  refine ⟨hfT.1, fun i hi => ?_⟩
  let T : (lev L v N).hecke := ⟨tOp L v N j, hfT.1⟩
  have lT : idealizerLeftMul T = simpleReflectionHeckeOperator ld R j := end_ext fun y => (hfT.2 y _ rfl).symm
  have hX : ∀ k : Fin N, polynomialHeckeAlgHom a (MvPolynomial.X (Sum.inl k)) = thM ld R k :=
    fun k => rel_uniq (rel_polynomialHeckeOperator a _) (IdealizerQuotientRelation.rel_of_eq (hth k))
  have hC : simpleReflectionHeckeOperator ld R j * polynomialHeckeAlgHom a (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) =
      polynomialHeckeAlgHom a (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * simpleReflectionHeckeOperator ld R j := by
    let j0 : Fin N := ⟨j, by omega⟩
    let j1 : Fin N := ⟨j + 1, hj⟩
    have hne : j0 ≠ j1 := fun h => by simp [j0, j1, Fin.ext_iff] at h
    have hmem := IntegralDuality.ElementarySymmetricMembership.esymm_mem j0 j1 hne i
    have hle : Algebra.adjoin ℚ (IntegralDuality.ElementarySymmetricMembership.gens j0 j1) ≤
        Subalgebra.comap ((polynomialHeckeAlgHom a).comp (MvPolynomial.rename Sum.inl)) (Subalgebra.centralizer ℚ {simpleReflectionHeckeOperator ld R j}) := by
      refine Algebra.adjoin_le ?_
      rintro p (⟨k, hk0, hk1, rfl⟩ | rfl | rfl) <;>
        simp only [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
          forall_eq, AlgHom.comp_apply, map_mul, map_add, MvPolynomial.rename_X, hX]
      · exact (IntegralDuality.ElementarySymmetricMembership.T_comm_th R hF hT j hj k (fun h => hk0 (Fin.ext h)) (fun h => hk1 (Fin.ext h))).eq
      · exact (IntegralDuality.ElementarySymmetricMembership.T_comm_mul R hF hT j hj).eq
      · exact (IntegralDuality.ElementarySymmetricMembership.T_comm_add R hF hT j hj).eq
    have := hle hmem
    simpa only [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      AlgHom.comp_apply] using this
  let P : (lev L v N).hecke := ⟨a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)), a.mem _⟩
  have lP : idealizerLeftMul P = polynomialHeckeAlgHom a (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) := rfl
  have h0 : idealizerLeftMul (P * T - T * P) = 0 := by rw [idealizerLeftMul_sub, idealizerLeftMul_mul, idealizerLeftMul_mul, lP, lT, hC, sub_self]
  exact mem_ideal_of_idealizerLeftMul_eq_zero h0

end HeckeFiniteGenerationBernstein
end Classicality

end

end
section

open ChangeOfWeight NumberField
open IwahoriModel (Rank)
open IwahoriModel.VH (siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LatticeComparisonStatement
open OrbitFunctionStatements (UnitaryLevelSubgroup UlC)
def LatC : Prop := Classicality.T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker), Λ₀ ≤ Λ₁ →
    (∀ c, c ∈ Λ₀ ↔ ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = (k : Classicality.hU l S Jt) • z) →
    (∀ c, c ∈ Λ₁ ↔ ∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : Classicality.hU l S Jt) • z) →
    ∃ (R : ℕ) (y : 𝒢.π.ker → Fin R → ZMod l), (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
      (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod l) Λ₀ y ∧
      (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) ∧ ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c
end LatticeComparisonStatement
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open IntegralDuality.SectionFunctorData
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FunctionRangeComparison
section abs
variable {A R Γ 𝒢 σ H 𝒰 Z V : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group H] [Group 𝒰]
  [MulAction H Z] [MulAction Γ Z] [MulAction 𝒰 Z] [AddCommGroup V]
  {P : HeckeMonoidDatum Γ 𝒢 σ} {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {a : FiniteCoefficientModule A P.Δ}
  {θ : P.Δ →* AddMonoid.End V} {K' K : Subgroup H} {e : FX P F a →+ (Z → V)} {jH : H →* 𝒢} {jz : Z → 𝒢}
  {ju : 𝒰 →* 𝒢} {sp : 𝒢 →* H}

theorem mem_fnL_iff_equivariant (l : ℕ) [NeZero l] (hlX : ∀ v : V, l • v = 0) (jKOf : K →* P.Δ) (hjK : ∀ k, (jKOf k : 𝒢) = jH k)
    (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K) (φ : Z → V) :
    φ ∈ Classicality.OrbitFunctionStatements.FnL Z K (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX (θ.comp jKOf)) ↔
      ∀ k (hk : k ∈ K) z, φ (k • z) = θ ⟨jH k, P.le _ ((hK k).1 hk).2⟩ (φ z) := by
  have e1 : ∀ k : K, jKOf k = ⟨jH k, P.le _ ((hK k).1 k.2).2⟩ := fun k => Subtype.ext (hjK k)
  constructor
  · intro H' k hk z
    have h1 : φ ((⟨k, hk⟩ : K) • z) = (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX (θ.comp jKOf)).ρ ⟨k, hk⟩ (φ z) := H' ⟨k, hk⟩ z
    rw [IntegralDuality.PrimePowerQuotientFinite.wRep_apply, MonoidHom.comp_apply, e1] at h1
    exact h1
  · intro H' k z
    show φ ((k : H) • z) = (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX (θ.comp jKOf)).ρ k (φ z)
    rw [IntegralDuality.PrimePowerQuotientFinite.wRep_apply, MonoidHom.comp_apply, e1]
    exact H' k.1 k.2 z

theorem rngL (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (hs : IsCommutingSection P jH jz ju K' sp) (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K)
    (l : ℕ) [NeZero l] (hlX : ∀ v : V, l • v = 0) (jKOf : K →* P.Δ) (hjK : ∀ k, (jKOf k : 𝒢) = jH k) (φ : Z → V) :
    φ ∈ Set.range (gFun e jz) ↔ φ ∈ Classicality.OrbitFunctionStatements.FnL Z K (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX (θ.comp jKOf)) ∧
      ∀ u : 𝒰, ju u = 1 → ∀ z, φ (u • z) = φ z := by
  rw [G_rng he hs hK, mem_fnL_iff_equivariant l hlX jKOf hjK hK]

theorem rng1 (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (hs : IsCommutingSection P jH jz ju K' sp) (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K)
    (l : ℕ) [NeZero l] (hlX : ∀ v : V, l • v = 0) (jKOf : K →* P.Δ) (hjK : ∀ k, (jKOf k : 𝒢) = jH k) (φ : Z → V) :
    φ ∈ Set.range (gFun e jz) ↔
      φ ∈ Classicality.OrbitFunctionStatements.FnL Z K (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX (θ.comp jKOf)) ⊓ Classicality.OrbitFunctionStatements.FnU Z ju.ker V := by
  rw [rngL he hs hK l hlX jKOf hjK]
  exact ⟨fun h => ⟨h.1, fun u hu z => h.2 u hu z⟩, fun h => ⟨h.1, fun u hu z => h.2 u hu z⟩⟩

attribute [local instance] punitTrivialMulAction in
theorem rng0 (he : SectionFunctor (𝒰 := PUnit) P F a θ K' e) (hs : IsCommutingSection P jH jz (1 : PUnit →* 𝒢) K' sp) (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K)
    (l : ℕ) [NeZero l] (hlX : ∀ v : V, l • v = 0) (jKOf : K →* P.Δ) (hjK : ∀ k, (jKOf k : 𝒢) = jH k) (φ : Z → V) :
    φ ∈ Set.range (gFun e jz) ↔ φ ∈ Classicality.OrbitFunctionStatements.FnL Z K (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX (θ.comp jKOf)) := by
  rw [rngL he hs hK l hlX jKOf hjK]
  exact and_iff_left fun u _ z => rfl
end abs
theorem kerZ_singleton {Z Z' V : Type} [AddCommGroup V] (b : Z' → Z) (f : Z → V) (z : Z') :
    Classicality.kernelSum (fun z => ({b z} : Multiset Z)) f z = f (b z) := by
  simp only [Classicality.kernelSum, Multiset.map_singleton, Multiset.sum_singleton]

section pk
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {σ : Type}
  {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {A O' : Type} [CommRing A]
  [CommRing O'] [Algebra O' A] {J : Ideal A} {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)}

theorem gFun_hom_eq_gFun_precomp {Z₁ : Type} [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {b : OpenSiegelOrbit (hU l S Jt) → Z₁}
    (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₀ : CochainPackage 𝒬t J (siegel L) (OpenSiegelOrbit (hU l S Jt)) η c)
    {τC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ ((Pk₀.𝒞.F n).obj X).V} {τ : ∀ n X, ((Pk₁.𝒟.F n).obj X).V →+ ((Pk₀.𝒟.F n).obj X).V}
    (hKM : IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ) (n : ℕ) (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
    (hη : ∀ i (v : a.X), η i • v = 0)
    (f : Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a ⟶ Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a)
    (hf : ∀ (v : Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a) g,
      (show Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a from f.hom v).1 g = τ n _ (v.1 g))
    (jz : OpenSiegelOrbit (hU l S Jt) → Lc.G (2 * Rank.r)) (v : (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a).V) :
    gFun (Pk₀.g n (ModuleCat.of A a.X)) jz (f.hom v) = gFun (IntegralDuality.QuotientSectionFunctors.precompAddMonoidHom (Pk₁.g n (ModuleCat.of A a.X)) b) jz v := by
  have hfin : Finite (ModuleCat.of A a.X) := a.fin
  have hη' : ∀ i (v : ModuleCat.of A a.X), η i • v = 0 := hη
  refine funext fun z => ?_
  exact (G_apply _ jz (f.hom v) z).trans ((congrArg (fun x => Pk₀.g n (ModuleCat.of A a.X) x z) (hf v (jz z))).trans
    (((congrFun (hKM.lev n _ hfin hη' ((show Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a from v).1 (jz z))) z).trans
      (kerZ_singleton b _ z)).trans ((IntegralDuality.QuotientSectionFunctors.precompAddMonoidHom_apply _ b _ z).symm.trans (G_apply _ jz v z).symm)))
end pk
end IntegralDuality.FunctionRangeComparison
end
end
