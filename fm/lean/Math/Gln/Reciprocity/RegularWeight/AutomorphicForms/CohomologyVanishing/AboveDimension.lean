import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.TowerVanishing
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ExactQuotient
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RefinedPointTransport
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi MaximalCompactAtQ diamondElementPi)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace AdelicVanishingAboveDimension
open VanishingAboveDimension

section
variable {L : Fld} [NumberField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
  {O A 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)

abbrev adelicFunctionHom (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (n : ℕ) (a : FiniteCoefficientModule A P.Δ) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    FX P (Pk.𝒞.F n) a →+ (GLa L m → a.X) :=
  QuotientSection.eQ (G := GLa L m) P (Pk.𝒞.F n) a (J ^ Λ.κ n) hI (Pk.e n (ModuleCat.of A a.X))

theorem functionModel_identification (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (n : ℕ) (a : FiniteCoefficientModule A P.Δ) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    FunctionModelKernelOperator.FnId P (Pk.𝒞.F n) a (rationalToAdelicGL₅ L m) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))
      (adelicFunctionHom Pk P n a hI) := by
  have := QuotientSection.fnId_of_reduction P (Pk.𝒞.F n) a (rationalToAdelicGL₅ L m) (MonoidHom.id (GLa L m)) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))
    (J ^ Λ.κ n) hI (Pk.e n (ModuleCat.of A a.X)) (Pk.hC.inj n _) (fun f => Pk.hC.rng n _ f)
    (fun u x z => Pk.hC.nat n (ModuleCat.ofHom u) x z) (fun γ x z => Pk.hC.act n _ γ x z)
  rwa [Subgroup.map_id] at this

end

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {O A 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)

theorem pZero (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (hη : ∀ i, η i ∈ J) (n : ℕ) (a : FiniteCoefficientModule A P.Δ) (hJ : ∀ x ∈ J, ∀ v : a.X, x • v = 0)
    (i : PlaceRankIndex q m) (v : FX P (Pk.𝒞.F n) a) : 𝒬.P J η c n i • v = 0 := by
  unfold GlobalLevelData.P
  rw [Finset.sum_smul]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h1 := Pk.𝒞.smul n a.X (η b) v
  have h2 : (η b • LinearMap.id : a.X →ₗ[A] a.X) = 0 := LinearMap.ext fun v => hJ _ (hη b) v
  have := Pk.𝒞.add n
  rw [h2, CoefficientFunctorKernelLift.functorMap_zero₂ (F := Pk.𝒞.F n), Pk.hC.s] at h1
  rw [mul_comm, mul_smul, ← h1, smul_zero]

theorem dZero (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (n : ℕ) (a : FiniteCoefficientModule A P.Δ) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥)
    (i : PlaceRankIndex q m) (x : FX P (Pk.𝒞.F n) a) (z : GLa L m) :
    adelicFunctionHom Pk P n a hI ((𝒬.δ J n i : 𝒬.R J n) • x) z = adelicFunctionHom Pk P n a hI x (z * (𝒬.D n).j (diamondElementPi (Λ.u n) i)) := by
  refine congrArg (QuotientSection.qe a _ hI) ((Pk.hC.dia n _ i x z).trans (congrArg (Pk.e n _ x) ?_))
  show (show GLa L m from z) * (MonoidHom.id (GLa L m) ((𝒬.D n).j (diamondElementPi (Λ.u n) i))⁻¹)⁻¹ = _
  rw [MonoidHom.id_apply, inv_inv]
end


variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {O A 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)

theorem pi_local_le_maximalCompact (n : ℕ) (S : Set (PlaceRankIndex q m)) :
    Subgroup.pi Set.univ (enlargedLocalLevel (Λ.w n) (l ^ n) (Λ.u n) S) ≤ MaximalCompactAtQ (Λ.w n) m := fun g hg i _ => by
  show g i ∈ TameTaylorWilesSystems.Kx (Λ.w n i) m
  rw [← NormFunctor.LocalComponentCommutation.integralGL_eq_Kx]
  exact enlargedLocalLevel_le_integralGL (Λ.w n) (l ^ n) (Λ.u n) (fun i => (Λ.tw n i).unit) S i (hg i trivial)

theorem pi_iwahoriPowerSubgroup_le (n : ℕ) (S : Set (PlaceRankIndex q m)) :
    Subgroup.pi Set.univ (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) m (l ^ n)) ≤ MaximalCompactAtQ (Λ.w n) m := fun g hg =>
  pi_local_le_maximalCompact n S ((Subgroup.mem_pi _).2 fun i _ =>
    (le_sup_left : NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) m (l ^ n) ≤ enlargedLocalLevel (Λ.w n) (l ^ n) (Λ.u n) S i) (hg i trivial))

theorem closure_eq {Jl : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} (hG : GeneralLinearGlobalData 𝒬 Jl ix) (n : ℕ) (S : Set (PlaceRankIndex q m)) :
    Subgroup.closure (((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) : Set (GLa L m)) ∪
      (fun i => (𝒬.D n).j (diamondElementPi (Λ.u n) i)) '' S) = levelAwayFromPrime l (levelInfAtPlaces Jl (Λ.w n) (enlargedLocalLevel (Λ.w n) (l ^ n) (Λ.u n) S)) := by
  rw [← lev_rep hG n]
  exact LevelClosure.lev_closure (𝒬.D n) (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) m (l ^ n)) (Λ.u n) S
    (pi_iwahoriPowerSubgroup_le n S)
    fun x hx => pi_local_le_maximalCompact n S (LevelClosure.diamondElementPi_mem_pi _ _ S x hx)

theorem cohomology_vanish_above_dim (hIB : IndBd) (hPk : GLLevelSPartGeometry) {Jl : LvJ L m} {S₀ : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
    {P : HeckeMonoidDatum (GLq L m) 𝒢 σ} {jp : GLa L m →* 𝒢} (hm : 0 < m) (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hGood : IsHyperspecialOutsideLevel l Jl S₀)
    (hAt : GeneralLinearAtP l jp Jl P) (hη : ∀ i, η i ∈ J) (n : ℕ) (S : Set (PlaceRankIndex q m)) (a : FiniteCoefficientModule A P.Δ)
    (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) (hJ : ∀ x ∈ J, ∀ v : a.X, x • v = 0) (j : ℕ)
    (hj : Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 < j) :
    Subsingleton (ComplexCohomology (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily (GLq L m) (GLLines L m)) IntegralDuality.InvariantDownwardFamily.emp
      (indRep P (Pk.𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (𝒬.δ J n) (𝒬.P J η c n) S)) a)) j) := by
  obtain ⟨S', rfl⟩ : ∃ S' : Finset (PlaceRankIndex q m), (S' : Set (PlaceRankIndex q m)) = S := ⟨S.toFinite.toFinset, S.toFinite.coe_toFinset⟩
  have hX : Finite (ModuleCat.of A a.X) := a.fin
  obtain ⟨y, hy⟩ := RelationQuotientFunctor.ids_of (Pk.hE.ct n)
  obtain ⟨i1, k1, k2⟩ := hy _ hX
  have hQ := QuotientFunctionModel.fnIdQuo (functionModel_identification Pk P n a hI) i1 k1 k2 (pZero Pk P hη n a hJ) (fun i => (𝒬.D n).j (diamondElementPi (Λ.u n) i))
    (dZero Pk P n a hI) S'
  rw [closure_eq hG n] at hQ
  set J' := levelInfAtPlaces Jl (Λ.w n) (enlargedLocalLevel (Λ.w n) (l ^ n) (Λ.u n) ↑S') with hJ'
  obtain ⟨pr, hpr, -, -, -⟩ := hPk L m l Jl S₀ hm hGood
  obtain ⟨sp, hsp1, hsp2, -, hsp3⟩ := QuotientSection.secOf (fun w => localComponentGL w) (fun g g' hg => GeneralLinearInducedModel.glExt L m hg)
    (UnitaryTraceFormula.ovP L l) pr hpr jp hAt.sur hAt.ker
  have hs : FunctionModelKernelOperator.SecD P (rationalToAdelicGL₅ L m) (levelAwayFromPrime l J') jp sp :=
    ⟨hAt.iot, hsp1, fun y => (mem_primeToLLevel_iff l J' _).2 fun v hv => by rw [hsp2 y v hv]; exact one_mem _, hsp3⟩
  have hK : ∀ g, g ∈ prodGL J' ↔ g ∈ levelAwayFromPrime l J' ∧ jp g ∈ P.K :=
    prod_iff (levelInfAtPlaces_of_over_residueChar Jl _ _ fun i => (hG.off n i).1) hAt pr hpr
  have hsm : ∀ (x : A) (v : FX P (Pk.𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (𝒬.δ J n) (𝒬.P J η c n) ↑S')) a),
      algebraMap A (𝒬.R J n) x • v = fm (Pk.𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (𝒬.δ J n) (𝒬.P J η c n) ↑S')) (x • LinearMap.id) v := by
    intro x v
    rw [show algebraMap A (𝒬.R J n) x = Pk.𝒞.s n x by rw [Pk.hC.s]; rfl]
    exact ((RelationQuotientFunctor.quotientByRelationsAtS Pk.𝒞 (l ^ ·) (𝒬.δ J) (𝒬.P J η c) ↑S' Pk.hE.ct).smul n a.X x v).symm
  have hM := FunctionModelKernelOperator.indM_indRep hQ hs hsm hK
  obtain ⟨pr', hpr', hS', hw', hG'⟩ := hPk L m l J' (S₀ ∪ Finset.univ.image (Λ.w n)) hm
    (good_levelInfAtPlaces Jl S₀ (hG.inj n) _ hGood (isOpen_enlargedLocalLevel _ _ _ _) (enlargedLocalLevel_le_integralGL _ _ _ (fun i => (Λ.tw n i).unit) _))
  have hY := GeneralLinearInducedModel.nonempty_YG L m hm
  have hκ : ∀ k : prodGL J', pr' k.1 = 1 → FunctionModelKernelOperator.kap P a jp (prodGL J') (fun k hk => ((hK k).1 hk).2) k = 1 := by
    intro k hk
    have h1 : jp k.1 = 1 := (hAt.ker _).2 fun w hw => by
      have := hpr' k.1 w
      rw [if_pos hw, hk, map_one] at this
      exact this.symm
    rw [FunctionModelKernelOperator.kap_apply]
    have h2 : (⟨jp k.1, P.le _ (((hK k.1).1 k.2).2)⟩ : P.Δ) = 1 := Subtype.ext h1
    rw [h2, map_one]
  obtain ⟨cb, hcb⟩ := hIB A (GLq L m) (GLa L m) a.X (GLLines L m) (rationalToAdelicGL₅ L m) (prodGL J') (levelAwayFromPrime l J') (levelArithmeticSubgroup l J') pr'
    (FunctionModelKernelOperator.kap P a jp (prodGL J') fun k hk => ((hK k).1 hk).2) (bdG L m) (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1)
    hS' hw' hκ hG' hY j
  exact ((hcb _ _ _ hM).1 hj).1 (GLLines L m) hY

end AdelicVanishingAboveDimension
end IntegralDuality
end
end
section

open ChangeOfWeight Classicality
open CharactersWithLocalConditions (Fld)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality

theorem topG_of (hIB : IndBd) (hPk : GLLevelSPartGeometry) : Classicality.T.VanishingAboveDimension₂ := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGLd hGood hAt hη hl
  have h1 : QuotientCohomologyVanishesAbove (Y := GLLines L m) Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) (𝒬.δ J) (𝒬.P J η c) :=
    QuotientCohomologyBijection.topS_of_annihilated_modules Pk.𝒞 (l ^ ·) (𝒬.δ J) (𝒬.P J η c) Pk.hE.ct P _ _ _ (fun n X _ _ _ => ReductionBijection.homologyReduction_of Pk.hC n X)
      fun n S a hK hI j hj => AdelicVanishingAboveDimension.cohomology_vanish_above_dim Pk hIB hPk hm hGLd hGood hAt hη n S a
        (by have := hK.2; rwa [Pk.hC.I, Pk.hC.κ] at this) (by rw [← Pk.hC.I]; exact hI) j hj
  have h2 := VanishingAboveDimension.vanishing_above_of_quotient_vanishing Pk.hE P _ _ _ h1
  exact ⟨h1, h2, VanishingAboveDimension.killsAllFiniteCohomology_of_topN _ P _ _ _ h2⟩
end IntegralDuality

end
end
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace OrbitElementInduction
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution
variable {G : Type} [Group G] (I : Subgroup G)

section cp
variable {I}
theorem good_ind (δ : G) : GoodK I (doubleCosetIndicator₃ (A := ℚ) I δ) := by
  refine ⟨fun a ha b hb x => ?_, {δ}, fun x hx => ?_⟩
  · simp only [doubleCosetIndicator₃]
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', I.mul_mem (I.inv_mem ha) ha', b' * b⁻¹, I.mul_mem hb' (I.inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', I.mul_mem ha ha', b' * b, I.mul_mem hb' hb, by rw [e]; group⟩
  · have : ∃ a ∈ I, ∃ b ∈ I, x = a * δ * b := by
      by_contra h; exact hx (by rw [doubleCosetIndicator₃, if_neg h])
    obtain ⟨a, ha, b, hb, e⟩ := this
    exact ⟨δ, Finset.mem_singleton_self _, a, ha, b, hb, e⟩

theorem mem_orbit_iff (δ : G) (x : G ⧸ I) :
    (∃ a ∈ I, ∃ b ∈ I, Quotient.out x = a * δ * b) ↔ x ∈ MulAction.orbit I (δ : G ⧸ I) := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [← out_mk x, e]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)
  · rintro ⟨a, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I ((a : G) * δ)
    exact ⟨a, a.2, h, h.2, hh⟩

theorem cosetSumElement_indicator (δ : G) : cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I δ) = ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I δ := by
  rw [cosetSumElement, ArithmeticGroupCohomology.dbl]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if, doubleCosetIndicator₃]
  by_cases hx : x ∈ MulAction.orbit I (δ : G ⧸ I)
  · rw [if_pos ((mem_orbit_iff δ x).2 hx), if_pos hx, one_smul]; rfl
  · rw [if_neg (fun h => hx ((mem_orbit_iff δ x).1 h)), if_neg hx, zero_smul]
end cp

abbrev RationalDoubleCosetSum (g : G) : MonoidAlgebra ℚ G := ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I g

def Gd (S : Subalgebra ℚ (MonoidAlgebra ℚ G)) (z : MonoidAlgebra ℚ G) : Prop :=
  ∃ p ∈ S, z - p ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal

variable {I} {S : Subalgebra ℚ (MonoidAlgebra ℚ G)}

theorem memModIdeal_of_mem {z : MonoidAlgebra ℚ G} (h : z ∈ S) : Gd I S z := ⟨z, h, by simp⟩

theorem memModIdeal_add {z z' : MonoidAlgebra ℚ G} (h : Gd I S z) (h' : Gd I S z') : Gd I S (z + z') := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p + p', S.add_mem hp hp', by rw [add_sub_add_comm]; exact add_mem e e'⟩

theorem memModIdeal_smul (c : ℚ) {z : MonoidAlgebra ℚ G} (h : Gd I S z) : Gd I S (c • z) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨c • p, S.smul_mem hp c, by rw [← smul_sub]; exact smul_mem_id c e⟩

theorem memModIdeal_zero : Gd I S 0 := memModIdeal_of_mem S.zero_mem

theorem memModIdeal_congr {z z' : MonoidAlgebra ℚ G} (h : Gd I S z') (e : z - z' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) : Gd I S z := by
  obtain ⟨p, hp, e'⟩ := h
  exact ⟨p, hp, by rw [show z - p = (z - z') + (z' - p) by abel]; exact add_mem e e'⟩

theorem memModIdeal_mul {z z' : MonoidAlgebra ℚ G} (h : Gd I S z) (h' : Gd I S z') (hz' : z' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    Gd I S (z * z') := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  refine ⟨p * p', S.mul_mem hp hp', ?_⟩
  rw [show z * z' - p * p' = (z - p) * z' + p * (z' - p') by noncomm_ring]
  exact add_mem (hz' _ e) (Ideal.mul_mem_left _ _ e')

def piL (I : Subgroup G) : MonoidAlgebra ℚ G →ₗ[ℚ] (G ⧸ I →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (QuotientGroup.mk : G → G ⧸ I) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem cosetProjection_single (g : G) (c : ℚ) : piL I (MonoidAlgebra.single g c) = Finsupp.single (g : G ⧸ I) c := by
  simp [piL, MonoidAlgebra.coeff_single]

theorem cosetProjection_mul_single (x : MonoidAlgebra ℚ G) {k : G} (hk : k ∈ I) :
    piL I (x * MonoidAlgebra.single k 1) = piL I x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy]
  | single h c =>
    rw [MonoidAlgebra.single_mul_single, mul_one, cosetProjection_single, cosetProjection_single]
    congr 1
    exact QuotientGroup.eq.2 (by simpa using I.inv_mem hk)

theorem cosetProjection_eq_zero_of_mem_ideal {x : MonoidAlgebra ℚ G} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) : piL I x = 0 := by
  refine ideal_ind (H := I) (P := fun x => piL I x = 0) (by simp) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    (fun b k hk => ?_) x hx
  rw [gk, mul_sub, mul_one, map_sub, cosetProjection_mul_single b hk, sub_self]

theorem cosetProjection_single_mul (g : G) (x : MonoidAlgebra ℚ G) (u : G ⧸ I) :
    piL I (MonoidAlgebra.single g 1 * x) u = piL I x (g⁻¹ • u) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single h c =>
    rw [MonoidAlgebra.single_mul_single, one_mul, cosetProjection_single, cosetProjection_single, Finsupp.single_apply, Finsupp.single_apply]
    congr 1
    apply propext
    constructor
    · intro e; rw [← e]; show _ = ((g⁻¹ * (g * h) : G) : G ⧸ I); rw [inv_mul_cancel_left]
    · intro e
      have : ((g * h : G) : G ⧸ I) = g • (h : G ⧸ I) := rfl
      rw [this, e, smul_inv_smul]

theorem cosetProjection_smul_of_mem_hecke {y : MonoidAlgebra ℚ G} (hy : y ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) {k : G} (hk : k ∈ I) (u : G ⧸ I) :
    piL I y (k • u) = piL I y u := by
  have h := cosetProjection_eq_zero_of_mem_ideal (hy _ (gk_mem_ideal (I.inv_mem hk)))
  rw [gk, sub_mul, one_mul, map_sub, sub_eq_zero] at h
  have := congrArg (fun p => p u) h
  rw [cosetProjection_single_mul, inv_inv] at this
  exact this

def fOf (I : Subgroup G) (y : MonoidAlgebra ℚ G) : G → ℚ := fun g => piL I y (g : G ⧸ I)

theorem good_fOf {y : MonoidAlgebra ℚ G} (hy : y ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : GoodK I (fOf I y) := by
  refine ⟨fun a ha b hb x => ?_, (piL I y).support.image Quotient.out, fun x hx => ?_⟩
  · simp only [fOf]
    have e : ((a * x * b : G) : G ⧸ I) = a • (x : G ⧸ I) := by
      rw [show ((a * x * b : G) : G ⧸ I) = ((a * x : G) : G ⧸ I) from QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)]
      rfl
    rw [e, cosetProjection_smul_of_mem_hecke hy ha]
  · refine ⟨Quotient.out (x : G ⧸ I), Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hx), 1, I.one_mem, ?_⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I x
    exact ⟨h⁻¹, I.inv_mem h.2, by rw [hh]; group⟩

def sgL (I : Subgroup G) : (G ⧸ I →₀ ℚ) →ₗ[ℚ] MonoidAlgebra ℚ G :=
  Finsupp.linearCombination ℚ fun u : G ⧸ I => MonoidAlgebra.single (Quotient.out u) (1 : ℚ)

theorem sub_cosetSection_mem_ideal (x : MonoidAlgebra ℚ G) : x - sgL I (piL I x) ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy
  | single g c =>
    rw [cosetProjection_single, sgL, Finsupp.linearCombination_single]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I g
    rw [hh]
    have e : MonoidAlgebra.single g c - c • MonoidAlgebra.single (g * h) (1 : ℚ) =
        MonoidAlgebra.single (g * h) c * gk ((h : G)⁻¹) := by
      rw [gk, mul_sub, MonoidAlgebra.single_mul_single, mul_inv_cancel_right, mul_one, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one, mul_one]
    rw [e]
    exact Ideal.mul_mem_left _ _ (gk_mem_ideal (I.inv_mem h.2))

theorem cosetSumElement_eq_cosetSection (y : MonoidAlgebra ℚ G) : cosetSumElement I (fOf I y) = sgL I (piL I y) := by
  have h0 : cosetSumElement I (fOf I y) = ∑ᶠ u : G ⧸ I, piL I y u • MonoidAlgebra.single (Quotient.out u) (1 : ℚ) :=
    finsum_congr fun u => by simp only [fOf, out_mk]
  rw [h0, finsum_eq_sum_of_support_subset (s := (piL I y).support) _ fun u hu => ?_, sgL,
    Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Function.mem_support] at hu
  exact Finsupp.mem_support_iff.2 fun h0 => hu (by rw [h0, zero_smul])

theorem sub_cosetSumElement_mem_ideal (y : MonoidAlgebra ℚ G) : y - cosetSumElement I (fOf I y) ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  rw [cosetSumElement_eq_cosetSection]; exact sub_cosetSection_mem_ideal y

end OrbitElementInduction
end Classicality
end
end
section
open AutomorphicComparison (Rp)
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace GroupAlgebraCommonEigenvector
variable {G : Type} [Group G] (ρ : Rp G)
def groupAlgebraAction (x : MonoidAlgebra ℚ G) (y : ρ.Y) : ρ.Y := x.coeff.sum fun g c => (c : ℂ) • ρ.π g y
variable {ρ}
theorem act_add (x x' : MonoidAlgebra ℚ G) (y : ρ.Y) : groupAlgebraAction ρ (x + x') y = groupAlgebraAction ρ x y + groupAlgebraAction ρ x' y := by
  unfold groupAlgebraAction
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; exact add_smul _ _ _)]
theorem act_zero (y : ρ.Y) : groupAlgebraAction ρ 0 y = 0 := by simp [groupAlgebraAction]
theorem act_zeror (x : MonoidAlgebra ℚ G) : groupAlgebraAction ρ x 0 = 0 := by simp [groupAlgebraAction]
theorem act_single (g : G) (c : ℚ) (y : ρ.Y) : groupAlgebraAction ρ (MonoidAlgebra.single g c) y = (c : ℂ) • ρ.π g y := by
  unfold groupAlgebraAction
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
theorem act_neg (x : MonoidAlgebra ℚ G) (y : ρ.Y) : groupAlgebraAction ρ (-x) y = -groupAlgebraAction ρ x y :=
  eq_neg_of_add_eq_zero_left (by rw [← act_add, neg_add_cancel, act_zero])
theorem act_sub (x x' : MonoidAlgebra ℚ G) (y : ρ.Y) : groupAlgebraAction ρ (x - x') y = groupAlgebraAction ρ x y - groupAlgebraAction ρ x' y := by
  rw [sub_eq_add_neg, act_add, act_neg, ← sub_eq_add_neg]
theorem groupAlgebraAction_smul_right (x : MonoidAlgebra ℚ G) (c : ℂ) (y : ρ.Y) : groupAlgebraAction ρ x (c • y) = c • groupAlgebraAction ρ x y := by
  unfold groupAlgebraAction
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun g _ => by rw [map_smul, smul_comm]
theorem act_addr (x : MonoidAlgebra ℚ G) (y y' : ρ.Y) : groupAlgebraAction ρ x (y + y') = groupAlgebraAction ρ x y + groupAlgebraAction ρ x y' := by
  unfold groupAlgebraAction
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun g _ => by rw [map_add, smul_add]
theorem act_mul (x x' : MonoidAlgebra ℚ G) (y : ρ.Y) : groupAlgebraAction ρ (x * x') y = groupAlgebraAction ρ x (groupAlgebraAction ρ x' y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [act_zero]
  | add a b ha hb => rw [add_mul, act_add, act_add, ha, hb]
  | single g c =>
    induction x' using MonoidAlgebra.induction_linear with
    | zero => simp [act_zero, act_single]
    | add a b ha hb => rw [mul_add, act_add, act_add, ha, hb, act_addr]
    | single h d =>
      rw [MonoidAlgebra.single_mul_single, act_single, act_single, act_single, map_smul, map_mul,
        Module.End.mul_apply, smul_smul]
      push_cast; ring_nf
theorem act_one (y : ρ.Y) : groupAlgebraAction ρ 1 y = y := by
  rw [MonoidAlgebra.one_def, act_single]; simp
theorem act_alg (s : ℚ) (y : ρ.Y) : groupAlgebraAction ρ (algebraMap ℚ (MonoidAlgebra ℚ G) s) y = (s : ℂ) • y := by
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, act_single]; simp
theorem act_smul (s : ℚ) (x : MonoidAlgebra ℚ G) (y : ρ.Y) : groupAlgebraAction ρ (s • x) y = (s : ℂ) • groupAlgebraAction ρ x y := by
  rw [Algebra.smul_def, act_mul, act_alg]
variable (J : Subgroup G)
theorem act_ideal {x} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ J).ideal) {y : ρ.Y} (hy : ∀ k ∈ J, ρ.π k y = y) :
    groupAlgebraAction ρ x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [act_sub, act_single, act_single]
    have e : ρ.π k.1 y = y := hy k.1 k.2
    change ((1 : ℚ) : ℂ) • ρ.π k.1 y - (((1 : ℚˣ) : ℚ) : ℂ) • ρ.π 1 y = 0
    simp [e]
  | zero => exact act_zero y
  | add x x' _ _ hx hx' => rw [act_add, hx, hx', add_zero]
  | smul r x _ hx => rw [smul_eq_mul, act_mul, hx, act_zeror]
theorem act_congr {x x'} (h : x - x' ∈ (ArithmeticGroupCohomology.Level.triv ℚ J).ideal) {y : ρ.Y} (hy : ∀ k ∈ J, ρ.π k y = y) :
    groupAlgebraAction ρ x y = groupAlgebraAction ρ x' y := by
  rw [← sub_eq_zero, ← act_sub]; exact act_ideal J h hy
theorem act_fix {t} (ht : t ∈ (ArithmeticGroupCohomology.Level.triv ℚ J).hecke) {y : ρ.Y} (hy : ∀ k ∈ J, ρ.π k y = y) :
    ∀ k ∈ J, ρ.π k (groupAlgebraAction ρ t y) = groupAlgebraAction ρ t y := fun k hk => by
  have hm : MonoidAlgebra.single k (1 : ℚ) - MonoidAlgebra.single 1 ((1 : J →* ℚˣ) ⟨k, hk⟩).val ∈
      (ArithmeticGroupCohomology.Level.triv ℚ J).ideal := Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  have := act_ideal J (ht _ hm) hy
  rw [sub_mul, act_sub, act_mul, act_mul, act_single, act_single, sub_eq_zero] at this
  simpa using this
theorem orbit_eq (J : Subgroup G) (δ : G) : MulAction.orbit J (δ : G ⧸ J) = UnitaryTraceComparison.dc J δ := by
  ext c
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k.1, k.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
theorem act_dbl (J : Subgroup G) (δ : G) (y : ρ.Y) :
    groupAlgebraAction ρ (ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) J δ) y = UnitaryBaseChange.hk ρ J δ y := by
  classical
  unfold ArithmeticGroupCohomology.dbl UnitaryBaseChange.hk
  rw [orbit_eq]
  by_cases hy : y = 0
  · subst hy; simp [act_zeror]
  by_cases hs : (UnitaryTraceComparison.dc J δ).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
    induction hs.toFinset using Finset.induction_on with
    | empty => simp [act_zero]
    | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, act_add, ih, act_single]; simp
  · have h1 : (UnitaryTraceComparison.dc J δ ∩ Function.support fun c : G ⧸ J => MonoidAlgebra.single (MonoidHom.id G c.out) (1 : ℚ)).Infinite := by
      rw [Set.inter_eq_left.2 fun c _ => by simp [MonoidAlgebra.single_eq_zero]]; exact hs
    have h2 : (UnitaryTraceComparison.dc J δ ∩ Function.support fun c : G ⧸ J => ρ.π c.out y).Infinite := by
      have e1 : UnitaryTraceComparison.dc J δ ⊆ Function.support fun c : G ⧸ J => ρ.π c.out y := fun c _ e => hy (by
        simpa [← Module.End.mul_apply, ← map_mul] using congrArg (ρ.π c.out⁻¹) e)
      rw [Set.inter_eq_left.2 e1]; exact hs
    rw [finsum_mem_eq_zero_of_infinite h1, finsum_mem_eq_zero_of_infinite h2, act_zero]
theorem common_ev {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ι : Type} [DecidableEq ι] (f : ι → Module.End ℂ Y)
    (s : Finset ι) : ∀ (W : Submodule ℂ Y), FiniteDimensional ℂ W → W ≠ ⊥ → (∀ j, ∀ u ∈ W, f j u ∈ W) →
    (∀ j j', ∀ u ∈ W, f j (f j' u) = f j' (f j u)) → ∃ u ∈ W, u ≠ 0 ∧ ∀ j ∈ s, ∃ μ : ℂ, f j u = μ • u := by
  induction s using Finset.induction_on with
  | empty =>
    intro W _ hW _ _
    obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨u, hu, h0, by simp⟩
  | insert j s hj ih =>
    intro W hf hW hs hc
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue ((f j).restrict (hs j))
    obtain ⟨x, hx⟩ := hcv.exists_hasEigenvector
    have hx1 := Module.End.mem_eigenspace_iff.1 hx.1
    let W' : Submodule ℂ Y := W ⊓ LinearMap.ker (f j - c • LinearMap.id)
    have mem' : ∀ u, u ∈ W' ↔ u ∈ W ∧ f j u = c • u := fun u => by
      simp [W', sub_eq_zero]
    have hW' : W' ≠ ⊥ := fun e => hx.2 (Subtype.ext (by
      have : (x : Y) ∈ W' := (mem' _).2 ⟨x.2, congrArg Subtype.val hx1⟩
      rw [e] at this; simpa using this))
    obtain ⟨u, hu, h0, he⟩ := ih W' (Submodule.finiteDimensional_of_le inf_le_left) hW'
      (fun j' u hu => (mem' _).2 ⟨hs j' u ((mem' u).1 hu).1, by
        rw [hc j j' u ((mem' u).1 hu).1, ((mem' u).1 hu).2, map_smul]⟩)
      fun j₁ j₂ u hu => hc j₁ j₂ u ((mem' u).1 hu).1
    refine ⟨u, ((mem' u).1 hu).1, h0, fun j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | h
    · exact ⟨c, ((mem' u).1 hu).2⟩
    · exact he j' h
theorem act_poly {J : Subgroup G} {σ : Type} (a : (ArithmeticGroupCohomology.Level.triv ℚ J).Act (MvPolynomial σ ℚ)) {u : ρ.Y}
    (hu : ∀ k ∈ J, ρ.π k u = u) (μ : σ → ℂ) (h : ∀ j, groupAlgebraAction ρ (a.op (MvPolynomial.X j)) u = μ j • u)
    (p : MvPolynomial σ ℚ) : groupAlgebraAction ρ (a.op p) u = MvPolynomial.aeval μ p • u := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    have e := a.alg s
    rw [MvPolynomial.algebraMap_eq] at e
    rw [act_congr J e hu, act_alg, MvPolynomial.aeval_C]
    rfl
  | add p q hp hq => rw [act_congr J (a.add p q) hu, act_add, hp, hq, map_add, add_smul]
  | mul_X p j hp =>
    rw [act_congr J (a.mul p _) hu, act_mul, h, groupAlgebraAction_smul_right, hp, smul_smul, map_mul, MvPolynomial.aeval_X, mul_comm]
end GroupAlgebraCommonEigenvector
end IntegralDuality
end
end
