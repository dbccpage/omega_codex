import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.FamilyAtAuxiliaryPrimes
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
section

open scoped Classical
open Polynomial
noncomputable section
namespace Classicality
namespace SplitPolynomialNorm

def normAlongMonic {A : Type} [CommRing A] (f : A[X]) (d : ℕ) (F : A[X]) : A := f.resultant (F %ₘ f) d d

theorem nrm_eq (hR : FamilyConstructionStatements.NormEqResultant) {A R : Type} [CommRing A] [CommRing R] [Nontrivial R] (φ : A →+* R) {N : ℕ}
    (S : Finset (Fin N)) (t : Fin N → R) (f : A[X]) (hf : f.Monic) (hft : f.map φ = ∏ a ∈ S, (X - C (t a)))
    (F : A[X]) : φ (normAlongMonic f S.card F) = ∏ a ∈ S, (F.map φ).eval (t a) := by
  have hd : f.natDegree = S.card := by
    rw [← hf.natDegree_map φ, hft, natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C (t a))]
    simp
  rw [normAlongMonic, hR A R φ N S t f (F %ₘ f) S.card hft (hd ▸ natDegree_modByMonic_le F hf)]
  refine Finset.prod_congr rfl fun a ha => ?_
  have h0 : (f.map φ).eval (t a) = 0 := by
    rw [hft, eval_prod]; exact Finset.prod_eq_zero ha (by simp)
  conv_rhs => rw [← modByMonic_add_div F f]
  rw [Polynomial.map_add, eval_add, Polynomial.map_mul, eval_mul, h0, zero_mul, add_zero]

theorem nrm_cong {A : Type} [CommRing A] (f : A[X]) (hf : f.Monic) (d : ℕ) (𝔞 : Ideal A) (F G : A[X])
    (h : F - G ∈ Ideal.map C 𝔞 ⊔ Ideal.span {f}) : normAlongMonic f d F - normAlongMonic f d G ∈ 𝔞 := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [← Ideal.Quotient.eq]
  set π := Ideal.Quotient.mk 𝔞
  have hy0 : y.map π = 0 := by
    ext k; rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_C_iff.1 hy k
  have hm : (F.map π) %ₘ (f.map π) = (G.map π) %ₘ (f.map π) := by
    refine modByMonic_eq_of_dvd_sub (hf.map π) ⟨Q.map π, ?_⟩
    rw [← Polynomial.map_sub, ← hyz, Polynomial.map_add, hy0, zero_add, Polynomial.map_mul, mul_comm]
  simp only [normAlongMonic, ← resultant_map_map]
  rw [map_modByMonic π hf, map_modByMonic π hf, hm]

end SplitPolynomialNorm
end Classicality
end
end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace GeometricBinomialIdentity
open BlockPolynomialFamilyDefs

theorem keyId {R : Type} [CommRing R] (π π' ζ₀ ζ' η W G H : R) (K : ℕ) (hπ : π = 1 + η * π') (hζ : ζ₀ = 1 + η * ζ')
    (hW : W = ζ' * G + H) (hG : G * (-(η * π') - 1) = (-(η * π')) ^ K - 1) (hH : η * H = -(η * π') * G) :
    π * (1 + η * W) = ζ₀ + (π - ζ₀) * (-(η * π')) ^ K := by
  subst hπ hζ hW
  linear_combination (1 + η * π') * hH - (η * ζ' - η * π') * hG

theorem geom {R : Type} [CommRing R] (x : R) (K : ℕ) :
    (∑ k ∈ Finset.range K, x ^ k) * (x - 1) = x ^ K - 1 := geom_sum_mul x K

theorem bin_apply {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (ϖ η : O) (m : ℕ) (b' : ℕ → O)
    (hB : IsTruncatedBinomialRoot ϖ η m b') (K : ℕ) (W : R) : ∃ y : Polynomial O,
    (1 + algebraMap O R ϖ * ∑ k ∈ Finset.range K, algebraMap O R (b' k) * W ^ (k + 1)) ^ m =
      1 + algebraMap O R η * W + algebraMap O R (ϖ ^ (K + 1)) * Polynomial.aeval W y := by
  obtain ⟨y, hy⟩ := hB K
  refine ⟨y, ?_⟩
  have := congrArg (Polynomial.aeval W) hy
  simpa [map_sum, Polynomial.aeval_C] using this

end GeometricBinomialIdentity
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentQuasiIsoStatements
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
def QuasiIsoOnKilledModules {𝒳 𝒴 : PrimeToPFunctor A Γ U R} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) : Prop :=
  ∀ n (a : FiniteCoefficientModule A P.bare.Δ) (f : indRep P.bare (𝒳.F n) a ⟶ indRep P.bare (𝒴.F n) a), (𝒳.I • ⊤ : Submodule A a.X) = ⊥ →
    (∀ (v : IndS P.bare (𝒳.F n) a) g, (show IndS P.bare (𝒴.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
    ∀ j, Function.Bijective (hm (coefficientChangeMap 𝒜 ℬ f) j)
end
def FiltrationDevissage : Prop := ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type)
  [∀ n, CommRing (R n)] (𝒳 𝒴 : PrimeToPFunctor A Γ U R) (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y),
  SemilinearNatMap 𝒳 𝒴 (fun _ => Eq) τ → 𝒴.I = 𝒳.I → 𝒴.κ = 𝒳.κ → QuasiIsoOnKilledModules τ P 𝒜 ℬ → IsQuasiIsoOnFiniteModules τ P 𝒜 ℬ
def LinearOverHeckeRing : Prop := T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₀ : CochainPackage 𝒬t J (siegel L) (OpenSiegelOrbit (hU l S Jt)) η c) τC τ, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → ∀ n r, IsIntertwined τ n r r
def UnipotentQuasiIsoKilled : Prop := T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ σ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₀ : CochainPackage 𝒬t J (siegel L) (OpenSiegelOrbit (hU l S Jt)) η c) τC τ (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → UnitaryDataAtPrime l 𝒢.jU Jt P → (∀ n r, IsIntertwined τ n r r) →
    QuasiIsoOnKilledModules τ (P.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all (bdP 𝒢.π) ∧ QuasiIsoOnKilledModules (Y := SiegelLinesAndSubspaces 𝒢.π) τ (P.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
end UnipotentQuasiIsoStatements
end Classicality
end
end
section

open IwahoriModel (Rank)

namespace Classicality
namespace UnipotentQuasiIsoAssembly
theorem unipotentAwayQuasiIso_of (hD : UnipotentQuasiIsoStatements.FiltrationDevissage) (hL : UnipotentQuasiIsoStatements.LinearOverHeckeRing) (hJ : UnipotentQuasiIsoStatements.UnipotentQuasiIsoKilled) : T.UnipotentAwayQuasiIso := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    O' A Z₁ σ _ _ _ _ _ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hK hU
  have hr := hL L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ O' A Z₁ b J h η c Pk₁ Pk₀ τC τ hZ hη hl hK
  have hj := hJ L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ O' A Z₁ σ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hK hU hr
  have hS : SemilinearNatMap Pk₁.𝒟 Pk₀.𝒟 (fun _ => Eq) τ :=
    ⟨hK.nat.nat, hK.nat.rho, fun n X r r' v e => by subst e; exact hr n r X v⟩
  have hI : Pk₀.𝒟.I = Pk₁.𝒟.I := by rw [Pk₀.hD.I, Pk₀.hE.I, Pk₀.hC.I, Pk₁.hD.I, Pk₁.hE.I, Pk₁.hC.I]
  have hκ : Pk₀.𝒟.κ = Pk₁.𝒟.κ := by rw [Pk₀.hD.κ, Pk₀.hE.κ, Pk₀.hC.κ, Pk₁.hD.κ, Pk₁.hE.κ, Pk₁.hC.κ]
  exact ⟨hD _ _ _ _ _ _ _ _ _ _ _ _ _ hS hI hκ hj.1, hD _ _ _ _ _ _ _ _ _ _ _ _ _ hS hI hκ hj.2⟩
end UnipotentQuasiIsoAssembly
end Classicality
end
section

open CategoryTheory
open IwahoriModel (Rank)

namespace Classicality
namespace IntertwinedSubring₂
section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 𝒴 : PrimeToPFunctor A Γ U R}
  (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ)
theorem isIntertwined_add₂ {r s : R n} (hr : IsIntertwined τ n r r) (hs : IsIntertwined τ n s s) : IsIntertwined τ n (r + s) (r + s) := fun X v => by
  rw [add_smul, map_add, hr, hs, add_smul]
theorem isIntertwined_mul₂ {r s : R n} (hr : IsIntertwined τ n r r) (hs : IsIntertwined τ n s s) : IsIntertwined τ n (r * s) (r * s) := fun X v => by
  rw [mul_smul, hr, hs, mul_smul]
theorem isIntertwined_one₂ : IsIntertwined τ n (1 : R n) 1 := fun X v => by rw [one_smul, one_smul]
theorem intertwines_zero : IsIntertwined τ n (0 : R n) 0 := fun X v => by rw [zero_smul, zero_smul, map_zero]
end
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A Γ : Type} [CommRing A] [Group Γ] (J : Ideal A)
  {𝒳 𝒴 : PrimeToPFunctor A Γ U (𝒬.R J)} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ)
theorem intertwines_algebraMap (ho : ∀ a, IsIntertwined τ n (𝒬.o J n a) (𝒬.o J n a)) (hp : ∀ i, IsIntertwined τ n (𝒬.op J n i) (𝒬.op J n i)) (t : 𝒬.T J n) :
    IsIntertwined τ n (algebraMap (𝒬.T J n) (𝒬.R J n) t) (algebraMap (𝒬.T J n) (𝒬.R J n) t) := by
  induction t using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ho a'
  | add p p' hp₁ hp₂ => rw [map_add]; exact isIntertwined_add₂ τ n hp₁ hp₂
  | mul_X p i hp₁ => rw [map_mul]; exact isIntertwined_mul₂ τ n hp₁ (hp i)
def selfIntertwinedSubalgebra (hT : ∀ t, IsIntertwined τ n (algebraMap (𝒬.T J n) (𝒬.R J n) t) (algebraMap (𝒬.T J n) (𝒬.R J n) t)) :
    Subalgebra (𝒬.T J n) (𝒬.R J n) where
  carrier := {r | IsIntertwined τ n r r}
  mul_mem' := fun {_ _} hr hs => isIntertwined_mul₂ τ n hr hs
  one_mem' := isIntertwined_one₂ τ n
  add_mem' := fun {_ _} hr hs => isIntertwined_add₂ τ n hr hs
  zero_mem' := intertwines_zero τ n
  algebraMap_mem' := hT
theorem isIntertwined_self_of_generators [Fact l.Prime] (hT : ∀ t, IsIntertwined τ n (algebraMap (𝒬.T J n) (𝒬.R J n) t) (algebraMap (𝒬.T J n) (𝒬.R J n) t))
    (hd : ∀ z, IsIntertwined τ n (𝒬.δ J n z : 𝒬.R J n) (𝒬.δ J n z : 𝒬.R J n)) (ht : ∀ z, IsIntertwined τ n (𝒬.t J n z : 𝒬.R J n) (𝒬.t J n z : 𝒬.R J n))
    (hi : ∀ z, IsIntertwined τ n ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val) (r : 𝒬.R J n) : IsIntertwined τ n r r := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hS := NormFunctor.DiamondLaurentRing.sub_top (selfIntertwinedSubalgebra 𝒬 J τ n hT) hd ht hi
  have h2 : ∀ x, x ∈ selfIntertwinedSubalgebra 𝒬 J τ n hT := by
    exact Algebra.eq_top_iff.mp hS
  exact h2 r
end
end IntertwinedSubring₂
end Classicality
end
section

open IwahoriModel (Rank)
open IwahoriModel.VH (siegel)

namespace Classicality
namespace KernelOperatorLinearity
theorem kerOp {L : CharactersWithLocalConditions.Fld} [Rank] [NumberField L] [NumberField.IsCMField L] {H : Subgroup (IwahoriModel.VH.UUa L)} {Z₁ : Type} [MulAction H Z₁]
    [MulAction (siegel L) Z₁] {prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* ArithmeticGroupCohomology.GLa L Rank.r} {b : OpenSiegelOrbit H → Z₁} (hZ : IsUnipotentQuotient H prA Z₁ b)
    {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} (𝒬 : GlobalLevelData Λ m H) (n : ℕ) (i : 𝒬.I n) :
    KerOp 𝒬 𝒬 (fun z => ({b z} : Multiset Z₁)) n i i := by
  intro V _ f _ z'
  simp only [kernelSum, Multiset.map_singleton, Multiset.sum_singleton]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => by rw [hZ.right])
theorem linearOverHeckeRing_holds : UnipotentQuasiIsoStatements.LinearOverHeckeRing := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    O' A Z₁ _ _ _ _ _ b J h η c Pk₁ Pk₀ τC τ hZ hη hl hK n r
  apply hK.inv n r r
  have g := hK.gen n
  exact IntertwinedSubring₂.isIntertwined_self_of_generators 𝒬t J τC n (IntertwinedSubring₂.intertwines_algebraMap 𝒬t J τC n g.1 fun i => g.2.2 i i (kerOp hZ 𝒬t n i))
    (fun z => (g.2.1 z).1) (fun z => (g.2.1 z).2.1) (fun z => (g.2.1 z).2.2) _
end KernelOperatorLinearity
end Classicality
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ siegel)

noncomputable section
namespace Classicality
namespace SiegelActionKernel
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (H : Subgroup (UUa L))
def siegelLeftAction : MulAction (siegel L) (AdelicUnitaryBiSet H) := MulAction.compHom _ (siegel L).subtype
abbrev memOpenSiegelOrbit (g : UUa L) : Prop := ∃ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), x.1⁻¹ * g ∈ H
def toUnitarySynonym (g : UUa L) : AdelicUnitaryBiSet H := g
def ofUnitarySynonym (z : AdelicUnitaryBiSet H) : UUa L := z
def mkO (g : UUa L) (h : memOpenSiegelOrbit H g) : OpenSiegelOrbit H := ⟨g, h⟩
def kRes : OpenSiegelOrbit H → Multiset (AdelicUnitaryBiSet H) := fun z => {toUnitarySynonym H z.1}
open scoped Classical in
def kExt : AdelicUnitaryBiSet H → Multiset (OpenSiegelOrbit H) := fun z => if hz : memOpenSiegelOrbit H (ofUnitarySynonym H z) then {mkO H (ofUnitarySynonym H z) hz} else 0

theorem kerZ_restriction_apply {V : Type} [AddCommGroup V] (f : AdelicUnitaryBiSet H → V) (z : OpenSiegelOrbit H) : kernelSum (kRes H) f z = f (toUnitarySynonym H z.1) := by
  unfold kernelSum kRes; rw [Multiset.map_singleton, Multiset.sum_singleton]
open scoped Classical in
theorem kerZ_extension_by_zero_apply {V : Type} [AddCommGroup V] (f : OpenSiegelOrbit H → V) (z : AdelicUnitaryBiSet H) :
    kernelSum (kExt H) f z = if hz : memOpenSiegelOrbit H (ofUnitarySynonym H z) then f (mkO H (ofUnitarySynonym H z) hz) else 0 := by
  unfold kernelSum kExt; split_ifs
  · rw [Multiset.map_singleton, Multiset.sum_singleton]
  · rw [Multiset.map_zero, Multiset.sum_zero]

theorem mem_right (z : UUa L) (g : H) : memOpenSiegelOrbit H (z * g.1⁻¹) ↔ memOpenSiegelOrbit H z := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have := mul_mem hx g.2
    simpa [mul_assoc] using this
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have := mul_mem hx (inv_mem g.2)
    simpa [mul_assoc] using this
theorem mem_left (z : UUa L) (y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) : memOpenSiegelOrbit H (y.1 * z) ↔ memOpenSiegelOrbit H z := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨y⁻¹ * x, by simpa [mul_assoc] using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨y * x, by simpa [mul_assoc] using hx⟩

theorem ext_map {V : Type} [AddCommGroup V] (f : OpenSiegelOrbit H → V) (σ : AdelicUnitaryBiSet H → AdelicUnitaryBiSet H) (σ' : OpenSiegelOrbit H → OpenSiegelOrbit H)
    (hσ : ∀ z : OpenSiegelOrbit H, (σ' z).1 = ofUnitarySynonym H (σ (toUnitarySynonym H z.1))) (hm : ∀ z, memOpenSiegelOrbit H (ofUnitarySynonym H (σ z)) ↔ memOpenSiegelOrbit H (ofUnitarySynonym H z)) (z : AdelicUnitaryBiSet H) :
    kernelSum (kExt H) f (σ z) = kernelSum (kExt H) (fun w => f (σ' w)) z := by
  rw [kerZ_extension_by_zero_apply, kerZ_extension_by_zero_apply]
  by_cases hz : memOpenSiegelOrbit H (ofUnitarySynonym H z)
  · rw [dif_pos ((hm z).2 hz), dif_pos hz]; exact congrArg f (Subtype.ext (hσ ⟨ofUnitarySynonym H z, hz⟩).symm)
  · rw [dif_neg (mt (hm z).1 hz), dif_neg hz]

theorem res_ext {V : Type} [AddCommGroup V] (f : OpenSiegelOrbit H → V) (z : OpenSiegelOrbit H) : kernelSum (kRes H) (kernelSum (kExt H) f) z = f z := by
  rw [kerZ_restriction_apply]; exact (kerZ_extension_by_zero_apply H f z.1).trans (dif_pos z.2)

variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} (𝒬 : GlobalLevelData Λ m H)
  [MulAction (siegel L) (AdelicUnitaryBiSet H)] (hS : ∀ (γ : siegel L) (z : AdelicUnitaryBiSet H), ofUnitarySynonym H (γ • z) = rationalToAdelicUnitary₂ L γ.1 * ofUnitarySynonym H z)
include hS in
theorem isEquivariantKernel_kRes : IsEquivariantKernel 𝒬 𝒬 (siegel L) (kRes H) := by
  intro n V _ f hf
  refine ⟨fun x hx z => ?_, fun g z => ?_, fun γ z => ?_⟩ <;> simp only [kerZ_restriction_apply]
  · exact hf x hx z.1
  · rfl
  · exact congrArg f (hS γ z.1)
theorem op_res (n : ℕ) (i : 𝒬.I n) : KerOp 𝒬 𝒬 (kRes H) n i i := by
  intro V _ f hf z
  simp only [kerZ_restriction_apply]
  rfl
include hS in
theorem isEquivariantKernel_extension : IsEquivariantKernel 𝒬 𝒬 (siegel L) (kExt H) := by
  intro n V _ f hf
  refine ⟨fun x hx z => ?_, fun g z => ?_, fun γ z => ?_⟩
  · rw [ext_map H f (x • ·) (x • ·) (fun _ => rfl) (fun w => mem_right H w x) z]
    exact congrArg (fun g => kernelSum (kExt H) g z) (funext fun w => hf x hx w)
  · exact (ext_map H f _ _ (fun _ => rfl) (fun w => mem_right H w _) z).symm
  · refine (ext_map H f (γ • ·) (γ • ·) (fun w => (hS γ w.1).symm) (fun w => ?_) z).symm
    rw [show memOpenSiegelOrbit H (ofUnitarySynonym H (γ • w)) = memOpenSiegelOrbit H ((siegelRationalToAdelic L γ).1 * ofUnitarySynonym H w) from congrArg (memOpenSiegelOrbit H) (hS γ w)]
    exact mem_left H w _
theorem op_ext (n : ℕ) (i : 𝒬.I n) : KerOp 𝒬 𝒬 (kExt H) n i i := by
  intro V _ f hf z
  rw [Multiset.map_congr rfl fun x _ => ext_map H f (x⁻¹ • ·) (x⁻¹ • ·) (fun _ => rfl) (fun w => mem_right H w x⁻¹) z]
  by_cases hz : memOpenSiegelOrbit H (ofUnitarySynonym H z)
  · simp only [kerZ_extension_by_zero_apply, dif_pos hz]
  · simp only [kerZ_extension_by_zero_apply, dif_neg hz, Multiset.map_const', Multiset.sum_replicate, smul_zero]
end
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {H : Subgroup (UUa L)} {Z₁ : Type} [MulAction H Z₁]
  [MulAction (siegel L) Z₁] {prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* ArithmeticGroupCohomology.GLa L Rank.r} {b : OpenSiegelOrbit H → Z₁}
  {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U}
theorem isEquivariantKernel_siegel_singleton (hZ : IsUnipotentQuotient H prA Z₁ b) (𝒬 : GlobalLevelData Λ m H) : IsEquivariantKernel 𝒬 𝒬 (siegel L) (fun z => ({b z} : Multiset Z₁)) := by
  intro n V _ f hf
  simp only [kernelSum, Multiset.map_singleton, Multiset.sum_singleton]
  exact ⟨fun x hx z => by rw [hZ.right]; exact hf x hx _, fun g z => by rw [hZ.right], fun γ z => by rw [hZ.left]⟩
end
end SiegelActionKernel
end Classicality
end
end
