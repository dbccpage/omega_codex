import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Exactness
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.Exactness
import Gln.Reciprocity.RegularWeight.Families.Patching.FreeCoefficientInvariants
section

open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi fixedVectors₂ diamondElementPi piQ permElementPi HyperspecialFactorData WQ ratioNormIdeal diamondEliminationIdeal)
open Classicality CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.ComparisonMapNaturality
open NormFunctor.FiniteQuotientModuleComparison
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {n : ℕ} {A0 : Type} [CommRing A0] (θ : A0 →+* A ⧸ J ^ Λ.κ n) (hC : IsC 𝒬 J Γ Z 𝒞 e)

include hC in
theorem e_smul (X : ModuleCat.{0} A) (b : A) (x : ((𝒞.F n).obj X).V) (z : Z) :
    e n X (𝒬.o J n b • x) z = Ideal.Quotient.mk (J ^ Λ.κ n) b • e n X x z := by
  have h1 := (𝒞.smul n X b x).symm
  rw [hC.s] at h1
  rw [h1]
  refine (hC.nat n (ModuleCat.ofHom (b • LinearMap.id)) x z).trans ?_
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e n X x z)
  rw [← hv]; rfl

theorem quoEq_smul (X : ModuleCat.{0} A) [Finite X] (c : A0)
    (w : (quotientFiniteModule θ X).X ⧸ ((⊥ : Ideal A0) • ⊤ : Submodule A0 (quotientFiniteModule θ X).X)) : quoEq θ X (c • w) = θ c • quoEq θ X w := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rfl

theorem quoEq_sum (X : ModuleCat.{0} A) [Finite X] (s : Multiset (CoefficientReduction Λ J n X)) :
    (quoEq θ X).symm s.sum = (s.map (quoEq θ X).symm).sum := map_multiset_sum _ _

def fCoef : A0 ⧸ (⊥ : Ideal A0) →+* 𝒬.T J n :=
  (MvPolynomial.C).comp (θ.comp (RingEquiv.quotientBot A0).toRingHom)

theorem fCoef_mk (c : A0) : fCoef (𝒬 := 𝒬) θ (Ideal.Quotient.mk ⊥ c) = MvPolynomial.C (θ c) := by
  simp [fCoef, RingEquiv.quotientBot_mk]

def diamondLaurentCoeffMap : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) →+* 𝒬.R J n := NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap (fCoef θ)

variable (L₀ : ChangeOfWeight.FunctorialTaylorWilesLevel A0 (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (A0 ⧸ (⊥ : Ideal A0)) (PlaceRankIndex q m) (NormFunctor.WQ q m) Unit Unit Unit
    Unit 1 (Ideal.Quotient.mk ⊥) (algebraMap _ _) (l ^ n) (laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)))
  (e₀ : ∀ X : ChangeOfWeight.FiniteCoefficientModule A0 Unit, (L₀.C₁ X).X 0 ≃+ NormFunctor.HSetFunctionStatements.fnLev (𝒬.D n) Z (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    (X.X ⧸ ((⊥ : Ideal A0) • ⊤ : Submodule A0 X.X)))

section gens
variable (hsc : ∀ X (c : A0) v z, (e₀ X (algebraMap _ (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (Ideal.Quotient.mk ⊥ c) • v)).1 z =
    c • (e₀ X v).1 z)

include hsc in
theorem gen_c (X : ModuleCat.{0} A) [Finite X] (c : A0 ⧸ (⊥ : Ideal A0)) :
    algebraMap _ (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) c ∈ NormFunctor.IntertwiningSubring.intertwinedSubring₃ (diamondLaurentCoeffMap (𝒬 := 𝒬) θ) (degreeZeroComparison θ hC L₀ e₀ X) := by
  intro x
  obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (θ c0)
  apply (e₀ (quotientFiniteModule θ X)).injective
  apply Subtype.ext; funext z
  rw [degreeZeroComparison_val, hsc, degreeZeroComparison_val]
  have h1 : diamondLaurentCoeffMap (𝒬 := 𝒬) θ (algebraMap _ (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (Ideal.Quotient.mk ⊥ c0)) = 𝒬.o J n b := by
    rw [diamondLaurentCoeffMap, NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_alg, fCoef_mk, ← hb]; rfl
  rw [h1, e_smul hC]
  apply (quoEq θ X).injective
  rw [quoEq_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← hb]

variable (hdl : ∀ X y v z, (e₀ X ((laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) y : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) • v)).1 z =
    (e₀ X v).1 (((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹ • z))

include hdl in
theorem gen_d (X : ModuleCat.{0} A) [Finite X] (y : PlaceRankIndex q m) :
    (laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) y : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) ∈
      NormFunctor.IntertwiningSubring.intertwinedSubring₃ (diamondLaurentCoeffMap (𝒬 := 𝒬) θ) (degreeZeroComparison θ hC L₀ e₀ X) := by
  intro x
  apply (e₀ (quotientFiniteModule θ X)).injective
  apply Subtype.ext; funext z
  rw [degreeZeroComparison_val, hdl, degreeZeroComparison_val, diamondLaurentCoeffMap, NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_dlL]
  exact congrArg _ (hC.dia n X y x z)

variable [Fact l.Prime] (hg : HeckeValueSums.Good 𝒬 J)
  (htp : ∀ X (y : PlaceRankIndex q m) v z (Y : Multiset ℋ),
    (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y →
    (e₀ X ((∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) (y.1, i) :
      LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n))) • v)).1 z = (Y.map fun h => (e₀ X v).1 (h⁻¹ • z)).sum)

include htp hg in
theorem gen_U (X : ModuleCat.{0} A) [Finite X] (y : PlaceRankIndex q m) :
    (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) (y.1, i) : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n))) ∈
      NormFunctor.IntertwiningSubring.intertwinedSubring₃ (diamondLaurentCoeffMap (𝒬 := 𝒬) θ) (degreeZeroComparison θ hC L₀ e₀ X) := by
  intro x
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))))
  apply (e₀ (quotientFiniteModule θ X)).injective
  apply Subtype.ext; funext z
  rw [degreeZeroComparison_val, htp _ y _ z Y hY, diamondLaurentCoeffMap, map_prod]
  simp only [NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_t]
  erw [hC.upOperator n X y x z Y hY]
  rw [quoEq_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun h _ => (degreeZeroComparison_val θ hC L₀ e₀ X x _).symm)

include hsc hdl htp hg in
theorem psi_lin (X : ModuleCat.{0} A) [Finite X] (r : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (x : ((𝒞.F n).obj X).V) :
    degreeZeroComparison θ hC L₀ e₀ X (diamondLaurentCoeffMap (𝒬 := 𝒬) θ r • x) = r • degreeZeroComparison θ hC L₀ e₀ X x := by
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact NormFunctor.IntertwiningSubring.allGood (gen_c θ hC L₀ e₀ hsc X) (gen_d θ hC L₀ e₀ hdl X) (gen_U θ hC L₀ e₀ hg htp X) r x

end gens

section wn
variable [Fact l.Prime] (hg : HeckeValueSums.Good 𝒬 J)
  (hwy : ∀ X σ v z (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) Y →
    (e₀ X (L₀.s σ X 0 v)).1 z = (Y.map fun h => (e₀ X v).1 (h⁻¹ • z)).sum)

include hwy in
theorem degreeZeroComparison_weyl (X : ModuleCat.{0} A) [Finite X] (σ : NormFunctor.WQ q m) (x : ((𝒞.F n).obj X).V) :
    degreeZeroComparison θ hC L₀ e₀ X (WeylValueOnFunctions.weylOperator₃ hC n X hg σ x) = L₀.s σ (quotientFiniteModule θ X) 0 (degreeZeroComparison θ hC L₀ e₀ X x) := by
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg (permElementPi σ))
  apply (e₀ (quotientFiniteModule θ X)).injective
  apply Subtype.ext; funext z
  rw [degreeZeroComparison_val, hwy _ σ _ z Y hY, WeylValueOnFunctions.wey_apply_eq_sum_translates hC n X hg σ Y hY, quoEq_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun h _ => (degreeZeroComparison_val θ hC L₀ e₀ X x _).symm)

include hwy in
theorem psi_nrm (X : ModuleCat.{0} A) [Finite X] (x : ((𝒞.F n).obj X).V) :
    degreeZeroComparison θ hC L₀ e₀ X (∑ σ, WeylValueOnFunctions.weylOperator₃ hC n X hg σ x) = L₀.nrm (quotientFiniteModule θ X) 0 (degreeZeroComparison θ hC L₀ e₀ X x) := by
  rw [map_sum, ChangeOfWeight.FunctorialTaylorWilesLevel.nrm, AddMonoidHom.finset_sum_apply]
  exact Finset.sum_congr rfl fun σ _ => degreeZeroComparison_weyl θ hC L₀ e₀ hg hwy X σ x
end wn

def quotientFiniteModuleHom {X Y : ModuleCat.{0} A} [Finite X] [Finite Y] (φ : X ⟶ Y) : ChangeOfWeight.FiniteCoefficientModule.Hom (quotientFiniteModule θ X) (quotientFiniteModule θ Y) :=
  ⟨{ toFun := fun v => (show (quotientFiniteModule θ Y).X from ((moduleReductionFunctor (J ^ Λ.κ n)).map φ).hom (show CoefficientReduction Λ J n X from v))
     map_add' := fun v w => map_add ((moduleReductionFunctor (J ^ Λ.κ n)).map φ).hom _ _
     map_smul' := fun c v => ((moduleReductionFunctor (J ^ Λ.κ n)).map φ).hom.map_smul (θ c) _ }, fun _ _ => rfl⟩

theorem psi_nat (hnt : ∀ (X X' : ChangeOfWeight.FiniteCoefficientModule A0 Unit) (f : ChangeOfWeight.FiniteCoefficientModule.Hom X X') v z,
      (e₀ X' ((L₀.map₁ f).f 0 v)).1 z = Submodule.mapQ _ _ f.1 (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top) ((e₀ X v).1 z))
    {X Y : ModuleCat.{0} A} [Finite X] [Finite Y] (φ : X ⟶ Y) (x : ((𝒞.F n).obj X).V) :
    degreeZeroComparison θ hC L₀ e₀ Y (((𝒞.F n).map φ).hom x) = (L₀.map₁ (quotientFiniteModuleHom θ φ)).f 0 (degreeZeroComparison θ hC L₀ e₀ X x) := by
  apply (e₀ (quotientFiniteModule θ Y)).injective
  apply Subtype.ext; funext z
  rw [degreeZeroComparison_val, hnt, degreeZeroComparison_val, hC.nat]
  rfl

end NormFunctor.ComparisonMapNaturality

end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi fixedVectors₂ diamondElementPi piQ permElementPi HyperspecialFactorData WQ ratioNormIdeal diamondEliminationIdeal)
open Classicality CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.IdealAnnihilationSubQuotient
open NormFunctor.FiniteQuotientModuleComparison NormFunctor.ComparisonMapNaturality

theorem elim_tr {R R₀ V V₀ ι : Type} [CommRing R] [CommRing R₀] [AddCommGroup V] [Module R V] [AddCommGroup V₀]
    [Module R₀ V₀] [Fintype ι] (β : R₀ →+* R) (Ψ : V ≃+ V₀) (hΨ : ∀ r x, Ψ (β r • x) = r • Ψ x) (g₀ : ι → R₀)
    (g : ι → R) (hg : ∀ i, g i = β (g₀ i)) (x : V) :
    x ∈ (Ideal.span (Set.range g) • ⊤ : Submodule R V) ↔ Ψ x ∈ (Ideal.span (Set.range g₀) • ⊤ : Submodule R₀ V₀) := by
  have hΨ' : ∀ r y, Ψ.symm (r • y) = β r • Ψ.symm y := fun r y =>
    Ψ.injective (by rw [hΨ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hr
    rw [Finset.sum_smul, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hg, mul_comm, mul_smul, hΨ]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial
  · intro hx
    have key : ∀ y ∈ (Ideal.span (Set.range g₀) • ⊤ : Submodule R₀ V₀),
        Ψ.symm y ∈ (Ideal.span (Set.range g) • ⊤ : Submodule R V) := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun r hr w _ => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
      obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hr
      rw [Finset.sum_smul, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [mul_comm, mul_smul, hΨ', ← hg]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial
    simpa using key _ hx

theorem mkQ_inj {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {I : Ideal A} (h : (I • ⊤ : Submodule A X) = ⊥) :
    Function.Injective (Submodule.mkQ (I • ⊤ : Submodule A X)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, h]

theorem kill_sub {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {I : Ideal A}
    (φ : M →ₗ[A] N) (hφ : Function.Injective φ) (h : (I • ⊤ : Submodule A N) = ⊥) : (I • ⊤ : Submodule A M) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  refine Submodule.smul_induction_on hx (fun a ha y _ => (Submodule.mem_bot A).2 (hφ ?_))
    (fun a b ha hb => by rw [Submodule.mem_bot] at ha hb ⊢; rw [ha, hb, add_zero])
  have h1 : a • φ y ∈ (I • ⊤ : Submodule A N) := Submodule.smul_mem_smul ha trivial
  rw [h, Submodule.mem_bot] at h1
  rw [map_smul, h1, map_zero]

theorem kill_quo {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {I : Ideal A}
    (ψ : M →ₗ[A] N) (hψ : Function.Surjective ψ) (h : (I • ⊤ : Submodule A M) = ⊥) : (I • ⊤ : Submodule A N) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  refine Submodule.smul_induction_on hx (fun a ha y _ => (Submodule.mem_bot A).2 ?_)
    (fun a b ha hb => by rw [Submodule.mem_bot] at ha hb ⊢; rw [ha, hb, add_zero])
  obtain ⟨y', rfl⟩ := hψ y
  have h1 : a • y' ∈ (I • ⊤ : Submodule A M) := Submodule.smul_mem_smul ha trivial
  rw [h, Submodule.mem_bot] at h1
  rw [← map_smul, h1, map_zero]

end NormFunctor.IdealAnnihilationSubQuotient

end
end
