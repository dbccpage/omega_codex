import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ComparisonLemmas
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.BaseChange
section

open Classicality CategoryTheory
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi HyperspecialFactorData)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.LevelTransitionMaps

section one
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
theorem weyl_exists_eq_doubleCosetSum (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (g : GQ (Λ.w n) m) (Y : Multiset ℋ)
    (hY : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) g Y) (x : ((𝒞.F n).obj X).V) :
    ∃ x', ∀ z, e n X x' z = (Y.map fun h => e n X x (h⁻¹ • z)).sum := by
  obtain ⟨x', hx'⟩ := (hC.rng n X (fun z => (Y.map fun h => e n X x (h⁻¹ • z)).sum)).2 (fun k hk z =>
    NormFunctor.InjectiveEmbeddingTransfer.double_coset_sum_invariant (𝒬.D n) _ ((NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ) g Y hY (e n X x) ((hC.rng n X _).1 ⟨x, rfl⟩) k hk z)
  exact ⟨x', fun z => congrFun hx' z⟩
end one

section two
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 𝒬b : GlobalLevelData Λ m ℋ} {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ]
  [MulAction ℋ Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {𝒞b : PrimeToPFunctor A Γ U (𝒬b.R J)} {eb : ∀ n (X : ModuleCat.{0} A), ((𝒞b.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (hCb : IsC 𝒬b J Γ Z 𝒞b eb)
  (hlev : ∀ n J', (𝒬b.D n).lev J' = (𝒬.D n).lev J')
include hC hCb hlev

theorem exists_eb_eq_e (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) : ∃ y, eb n X y = e n X x :=
  (hCb.rng n X (e n X x)).2 (by rw [hlev]; exact (hC.rng n X _).1 ⟨x, rfl⟩)
theorem exists_e_eq_eb (n : ℕ) (X : ModuleCat.{0} A) (y : ((𝒞b.F n).obj X).V) : ∃ x, e n X x = eb n X y :=
  (hC.rng n X (eb n X y)).2 (by rw [← hlev]; exact (hCb.rng n X _).1 ⟨y, rfl⟩)

def tC (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞.F n).obj X).V →+ ((𝒞b.F n).obj X).V :=
  NormFunctor.InjectiveEmbeddingTransfer.trans (e n X) (eb n X) (hCb.inj n X) (exists_eb_eq_e hC hCb hlev n X)
def tB (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞b.F n).obj X).V →+ ((𝒞.F n).obj X).V :=
  NormFunctor.InjectiveEmbeddingTransfer.trans (eb n X) (e n X) (hC.inj n X) (exists_e_eq_eb hC hCb hlev n X)

theorem eb_tC_eq_e (n : ℕ) (X : ModuleCat.{0} A) (x) : eb n X (tC hC hCb hlev n X x) = e n X x := NormFunctor.InjectiveEmbeddingTransfer.trans_spec _ _ _ _ x
theorem e_tB_eq_eb (n : ℕ) (X : ModuleCat.{0} A) (y) : e n X (tB hC hCb hlev n X y) = eb n X y := NormFunctor.InjectiveEmbeddingTransfer.trans_spec _ _ _ _ y
theorem tB_apply_tC (n : ℕ) (X : ModuleCat.{0} A) (x) : tB hC hCb hlev n X (tC hC hCb hlev n X x) = x :=
  hC.inj n X (by rw [e_tB_eq_eb, eb_tC_eq_e])
theorem tC_apply_tB (n : ℕ) (X : ModuleCat.{0} A) (y) : tC hC hCb hlev n X (tB hC hCb hlev n X y) = y :=
  hCb.inj n X (by rw [eb_tC_eq_e, e_tB_eq_eb])
theorem tC_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    tC hC hCb hlev n Y (((𝒞.F n).map f).hom v) = ((𝒞b.F n).map f).hom (tC hC hCb hlev n X v) :=
  hCb.inj n Y (funext fun z => by rw [eb_tC_eq_e, hC.nat, hCb.nat, eb_tC_eq_e])
theorem tB_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    tB hC hCb hlev n Y (((𝒞b.F n).map f).hom v) = ((𝒞.F n).map f).hom (tB hC hCb hlev n X v) :=
  hC.inj n Y (funext fun z => by rw [e_tB_eq_eb, hC.nat, hCb.nat, e_tB_eq_eb])
theorem tC_equivariant (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) :
    tC hC hCb hlev n X (((𝒞.F n).obj X).ρ γ v) = ((𝒞b.F n).obj X).ρ γ (tC hC hCb hlev n X v) :=
  hCb.inj n X (funext fun z => by rw [eb_tC_eq_e, hC.act, hCb.act, eb_tC_eq_e])
theorem tB_equivariant (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) :
    tB hC hCb hlev n X (((𝒞b.F n).obj X).ρ γ v) = ((𝒞.F n).obj X).ρ γ (tB hC hCb hlev n X v) :=
  hC.inj n X (funext fun z => by rw [e_tB_eq_eb, hC.act, hCb.act, e_tB_eq_eb])

variable (hj : ∀ n, (𝒬b.D n).j = (𝒬.D n).j)
  (hDc : ∀ n J' g Y, (𝒬b.D n).IsDoubleCosetList J' g Y ↔ (𝒬.D n).IsDoubleCosetList J' g Y) (hX : ∀ n i, 𝒬b.X n (ιb n i) = 𝒬.X n i)

include hj hDc hX in
theorem tB_semilinear (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (y) :
    tB hC hCb hlev n X (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n r • y) = r • tB hC hCb hlev n X y := by
  have good : ∀ r : 𝒬.R J n, (∀ y z, eb n X (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n r • y) z = e n X (r • tB hC hCb hlev n X y) z) →
      r ∈ NormFunctor.IntertwiningSubring.intertwinedSubring₃ (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) (tB hC hCb hlev n X) := fun r h y =>
    hC.inj n X (funext fun z => by rw [e_tB_eq_eb]; exact h y z)
  have hop : ∀ i, (𝒬.op J n i) ∈ NormFunctor.IntertwiningSubring.intertwinedSubring₃ (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) (tB hC hCb hlev n X) := fun i => good _ fun y z => by
    rw [NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_op, hCb.operatorDatum, hX, hC.operatorDatum]
    exact congrArg _ (Multiset.map_congr rfl fun h _ => (e_tB_eq_eb hC hCb hlev n X y).symm ▸ rfl)
  have hco : ∀ a : A, (𝒬.o J n a) ∈ NormFunctor.IntertwiningSubring.intertwinedSubring₃ (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) (tB hC hCb hlev n X) := fun a y => by
    have h1 := 𝒞b.smul n X a y
    have h2 := 𝒞.smul n X a (tB hC hCb hlev n X y)
    rw [hCb.s] at h1
    rw [hC.s] at h2
    rw [NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_scalar, ← h1, ← h2]
    exact tB_naturality hC hCb hlev n (ModuleCat.ofHom (a • LinearMap.id)) y
  have hc : ∀ c : 𝒬.T J n, algebraMap (𝒬.T J n) (𝒬.R J n) c ∈ NormFunctor.IntertwiningSubring.intertwinedSubring₃ (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) (tB hC hCb hlev n X) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hco a
    | add p p' hp hp' =>
      rw [map_add]; exact Subring.add_mem _ hp hp'
    | mul_X p i hp =>
      rw [map_mul]; exact Subring.mul_mem _ hp (hop i)
  have hd : ∀ z, (laurentDeltaUnit (𝒬.T J n) q m (l ^ n) z : 𝒬.R J n) ∈ NormFunctor.IntertwiningSubring.intertwinedSubring₃ (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) (tB hC hCb hlev n X) :=
    fun y => good _ fun v z => by
      have e1 := NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_diamond ιb J n y
      have e2 := hCb.dia n X y v z
      have e3 := hC.dia n X y (tB hC hCb hlev n X v) z
      unfold GlobalLevelData.δ at e1 e2 e3
      rw [e1, e2, e3, e_tB_eq_eb, hj]
  have hU : ∀ (y : PlaceRankIndex q m), (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit (𝒬.T J n) q m (l ^ n) (y.1, i) : 𝒬.R J n)) ∈
      NormFunctor.IntertwiningSubring.intertwinedSubring₃ (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) (tB hC hCb hlev n X) := fun y => good _ fun v z => by
    obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))))
    have e1 : NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit (𝒬.T J n) q m (l ^ n) (y.1, i) : 𝒬.R J n)) =
        ∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), ((𝒬b.t J n (y.1, i) : (𝒬b.R J n)ˣ) : 𝒬b.R J n) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_t ιb J n _
    have e2 := hCb.upOperator n X y v z Y ((hDc n _ _ _).2 hY)
    have e3 := hC.upOperator n X y (tB hC hCb hlev n X v) z Y hY
    unfold GlobalLevelData.t at e2 e3
    rw [e1]; unfold GlobalLevelData.t
    rw [e2, e3]
    exact congrArg _ (Multiset.map_congr rfl fun h _ => (e_tB_eq_eb hC hCb hlev n X v).symm ▸ rfl)
  exact NormFunctor.IntertwiningRenameMap.mem_intertwining_of_generators hc hd hU r y

include hj hDc hX in
theorem tC_smul₂ (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (x) :
    tC hC hCb hlev n X (r • x) = NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n r • tC hC hCb hlev n X x := by
  conv_lhs => rw [← tB_apply_tC hC hCb hlev n X x, ← tB_semilinear hC hCb hlev hj hDc hX n X r]
  exact tC_apply_tB hC hCb hlev n X _
end two
end NormFunctor.LevelTransitionMaps
end
end
section

open Classicality CategoryTheory
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi HyperspecialFactorData permElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.TransitionClassCompatibility
open NormFunctor.LevelTransitionMaps NormFunctor.InjectiveEmbeddingTransfer

variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 𝒬b : GlobalLevelData Λ m ℋ} {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O]
  [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (Pkb : CochainPackage 𝒬b J Γ Z η c)
  (hlev : ∀ n J', (𝒬b.D n).lev J' = (𝒬.D n).lev J') (hj : ∀ n, (𝒬b.D n).j = (𝒬.D n).j)
  (hDc : ∀ n J' g Y, (𝒬b.D n).IsDoubleCosetList J' g Y ↔ (𝒬.D n).IsDoubleCosetList J' g Y) (hX : ∀ n i, 𝒬b.X n (ιb n i) = 𝒬.X n i)
include hlev hj hDc hX

theorem rhoR_mem_elimI (n : ℕ) (r : 𝒬.R J n) (hr : r ∈ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n)) :
    NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n r ∈ diamondEliminationIdeal (𝒬b.δ J n) (𝒬b.P J η c n) := by
  have h1 := Ideal.mem_map_of_mem (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) hr
  refine (show (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n)).map (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n) ≤ diamondEliminationIdeal (𝒬b.δ J n) (𝒬b.P J η c n) from ?_) h1
  unfold diamondEliminationIdeal
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨z, ?_⟩
  simp only [map_sub, map_one, NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_diamond, NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_P]

theorem tC_mem_elimI_smul_top (n : ℕ) (X : ModuleCat.{0} A) (x) (hx : x ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V)) :
    tC Pk.hC Pkb.hC hlev n X x ∈ (diamondEliminationIdeal (𝒬b.δ J n) (𝒬b.P J η c n) • ⊤ : Submodule (𝒬b.R J n) ((Pkb.𝒞.F n).obj X).V) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) fun y y' h h' => by rw [map_add]; exact add_mem h h'
  rw [tC_smul₂ Pk.hC Pkb.hC hlev hj hDc hX]
  exact Submodule.smul_mem_smul (rhoR_mem_elimI hlev hj hDc hX n r hr) trivial

theorem tB_mem_elimI_smul_top (n : ℕ) (X : ModuleCat.{0} A) (y) (hy : y ∈ (diamondEliminationIdeal (𝒬b.δ J n) (𝒬b.P J η c n) • ⊤ : Submodule (𝒬b.R J n) ((Pkb.𝒞.F n).obj X).V)) :
    tB Pk.hC Pkb.hC hlev n X y ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V) := by
  refine Submodule.smul_induction_on hy (fun r hr v _ => ?_) fun y y' h h' => by rw [map_add]; exact add_mem h h'
  refine (Submodule.span_induction (p := fun r _ => ∀ v, tB Pk.hC Pkb.hC hlev n X (r • v) ∈
    (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V)) ?_ ?_ ?_ ?_ hr) v
  · rintro _ ⟨z, rfl⟩ v
    have e : ((𝒬b.δ J n z : (𝒬b.R J n)ˣ) : 𝒬b.R J n) - 1 - 𝒬b.P J η c n z =
        NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n (((𝒬.δ J n z : (𝒬.R J n)ˣ) : 𝒬.R J n) - 1 - 𝒬.P J η c n z) := by
      simp only [map_sub, map_one, NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_diamond, NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_P]
    beta_reduce
    rw [e, tB_semilinear Pk.hC Pkb.hC hlev hj hDc hX]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨z, rfl⟩) trivial
  · intro v; rw [zero_smul, map_zero]; exact zero_mem _
  · intro a b _ _ ha hb v; rw [add_smul, map_add]; exact add_mem (ha v) (hb v)
  · intro a b _ hb v
    rw [smul_eq_mul, mul_comm, mul_smul]; exact hb _

theorem wdF (n : ℕ) (X : ModuleCat.{0} A) (x x') (h : eliminationClass Pk.hE n X x = eliminationClass Pk.hE n X x') :
    eliminationClass Pkb.hE n X (tC Pk.hC Pkb.hC hlev n X x) = eliminationClass Pkb.hE n X (tC Pk.hC Pkb.hC hlev n X x') := by
  rw [clsEq] at h ⊢
  rw [← map_sub]; exact tC_mem_elimI_smul_top Pk Pkb hlev hj hDc hX n X _ h
theorem wdB (n : ℕ) (X : ModuleCat.{0} A) (y y') (h : eliminationClass Pkb.hE n X y = eliminationClass Pkb.hE n X y') :
    eliminationClass Pk.hE n X (tB Pk.hC Pkb.hC hlev n X y) = eliminationClass Pk.hE n X (tB Pk.hC Pkb.hC hlev n X y') := by
  rw [clsEq] at h ⊢
  rw [← map_sub]; exact tB_mem_elimI_smul_top Pk Pkb hlev hj hDc hX n X _ h

theorem keyF (n : ℕ) (X : ModuleCat.{0} A) (v x) (hx : eliminationClass Pk.hE n X x = v) :
    eliminationClass Pkb.hE n X (tC Pk.hC Pkb.hC hlev n X (clsSurj Pk.hE n X v).choose) = eliminationClass Pkb.hE n X (tC Pk.hC Pkb.hC hlev n X x) :=
  wdF Pk Pkb hlev hj hDc hX n X _ _ ((clsSurj Pk.hE n X v).choose_spec.trans hx.symm)
theorem keyB (n : ℕ) (X : ModuleCat.{0} A) (v y) (hy : eliminationClass Pkb.hE n X y = v) :
    eliminationClass Pk.hE n X (tB Pk.hC Pkb.hC hlev n X (clsSurj Pkb.hE n X v).choose) = eliminationClass Pk.hE n X (tB Pk.hC Pkb.hC hlev n X y) :=
  wdB Pk Pkb hlev hj hDc hX n X _ _ ((clsSurj Pkb.hE n X v).choose_spec.trans hy.symm)

def tE (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.ℰ.F n).obj X).V →+ ((Pkb.ℰ.F n).obj X).V :=
  AddMonoidHom.mk' (fun v => eliminationClass Pkb.hE n X (tC Pk.hC Pkb.hC hlev n X (clsSurj Pk.hE n X v).choose)) fun v w => by
    obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X v
    obtain ⟨y, rfl⟩ := clsSurj Pk.hE n X w
    beta_reduce
    rw [keyF Pk Pkb hlev hj hDc hX n X _ (x + y) (clsAdd _ _ _ _ _), keyF Pk Pkb hlev hj hDc hX n X _ x rfl,
      keyF Pk Pkb hlev hj hDc hX n X _ y rfl, map_add, clsAdd]
def backwardTransitionE (n : ℕ) (X : ModuleCat.{0} A) : ((Pkb.ℰ.F n).obj X).V →+ ((Pk.ℰ.F n).obj X).V :=
  AddMonoidHom.mk' (fun v => eliminationClass Pk.hE n X (tB Pk.hC Pkb.hC hlev n X (clsSurj Pkb.hE n X v).choose)) fun v w => by
    obtain ⟨x, rfl⟩ := clsSurj Pkb.hE n X v
    obtain ⟨y, rfl⟩ := clsSurj Pkb.hE n X w
    beta_reduce
    rw [keyB Pk Pkb hlev hj hDc hX n X _ (x + y) (clsAdd _ _ _ _ _), keyB Pk Pkb hlev hj hDc hX n X _ x rfl,
      keyB Pk Pkb hlev hj hDc hX n X _ y rfl, map_add, clsAdd]

theorem tE_clsE (n : ℕ) (X : ModuleCat.{0} A) (x) :
    tE Pk Pkb hlev hj hDc hX n X (eliminationClass Pk.hE n X x) = eliminationClass Pkb.hE n X (tC Pk.hC Pkb.hC hlev n X x) :=
  keyF Pk Pkb hlev hj hDc hX n X _ x rfl
theorem backwardTransitionE_clsE (n : ℕ) (X : ModuleCat.{0} A) (y) :
    backwardTransitionE Pk Pkb hlev hj hDc hX n X (eliminationClass Pkb.hE n X y) = eliminationClass Pk.hE n X (tB Pk.hC Pkb.hC hlev n X y) :=
  keyB Pk Pkb hlev hj hDc hX n X _ y rfl
end NormFunctor.TransitionClassCompatibility
end
end
section

open Classicality CategoryTheory
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi HyperspecialFactorData permElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.TransitionInverseMaps
open NormFunctor.LevelTransitionMaps NormFunctor.InjectiveEmbeddingTransfer NormFunctor.TransitionClassCompatibility

variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 𝒬b : GlobalLevelData Λ m ℋ} {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O]
  [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (Pkb : CochainPackage 𝒬b J Γ Z η c)
  (hlev : ∀ n J', (𝒬b.D n).lev J' = (𝒬.D n).lev J') (hj : ∀ n, (𝒬b.D n).j = (𝒬.D n).j)
  (hDc : ∀ n J' g Y, (𝒬b.D n).IsDoubleCosetList J' g Y ↔ (𝒬.D n).IsDoubleCosetList J' g Y) (hX : ∀ n i, 𝒬b.X n (ιb n i) = 𝒬.X n i)
include hlev hj hDc hX

theorem backwardTransitionE_tE (n : ℕ) (X : ModuleCat.{0} A) (v) : backwardTransitionE Pk Pkb hlev hj hDc hX n X (tE Pk Pkb hlev hj hDc hX n X v) = v := by
  obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X v
  rw [tE_clsE, backwardTransitionE_clsE, tB_apply_tC]
theorem tE_backwardTransitionE (n : ℕ) (X : ModuleCat.{0} A) (v) : tE Pk Pkb hlev hj hDc hX n X (backwardTransitionE Pk Pkb hlev hj hDc hX n X v) = v := by
  obtain ⟨x, rfl⟩ := clsSurj Pkb.hE n X v
  rw [backwardTransitionE_clsE, tE_clsE, tC_apply_tB]
theorem tE_smul₂ (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (v) :
    tE Pk Pkb hlev hj hDc hX n X (r • v) = NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n r • tE Pk Pkb hlev hj hDc hX n X v := by
  obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X v
  rw [← clsSmul, tE_clsE, tE_clsE, tC_smul₂ Pk.hC Pkb.hC hlev hj hDc hX, clsSmul]
theorem backwardTransitionE_rhoR_smul (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (v) :
    backwardTransitionE Pk Pkb hlev hj hDc hX n X (NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J n r • v) = r • backwardTransitionE Pk Pkb hlev hj hDc hX n X v := by
  obtain ⟨x, rfl⟩ := clsSurj Pkb.hE n X v
  rw [← clsSmul, backwardTransitionE_clsE, backwardTransitionE_clsE, tB_semilinear Pk.hC Pkb.hC hlev hj hDc hX, clsSmul]
theorem tE_naturality₂ (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    tE Pk Pkb hlev hj hDc hX n Y (((Pk.ℰ.F n).map f).hom v) = ((Pkb.ℰ.F n).map f).hom (tE Pk Pkb hlev hj hDc hX n X v) := by
  obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X v
  rw [clsMap, tE_clsE, tE_clsE, tC_naturality, clsMap]
theorem backwardTransitionE_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    backwardTransitionE Pk Pkb hlev hj hDc hX n Y (((Pkb.ℰ.F n).map f).hom v) = ((Pk.ℰ.F n).map f).hom (backwardTransitionE Pk Pkb hlev hj hDc hX n X v) := by
  obtain ⟨x, rfl⟩ := clsSurj Pkb.hE n X v
  rw [clsMap, backwardTransitionE_clsE, backwardTransitionE_clsE, tB_naturality, clsMap]
theorem tE_equivariant₂ (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) :
    tE Pk Pkb hlev hj hDc hX n X (((Pk.ℰ.F n).obj X).ρ γ v) = ((Pkb.ℰ.F n).obj X).ρ γ (tE Pk Pkb hlev hj hDc hX n X v) := by
  obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X v
  rw [clsRho, tE_clsE, tE_clsE, tC_equivariant, clsRho]
theorem backwardTransitionE_equivariant (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) :
    backwardTransitionE Pk Pkb hlev hj hDc hX n X (((Pkb.ℰ.F n).obj X).ρ γ v) = ((Pk.ℰ.F n).obj X).ρ γ (backwardTransitionE Pk Pkb hlev hj hDc hX n X v) := by
  obtain ⟨x, rfl⟩ := clsSurj Pkb.hE n X v
  rw [clsRho, backwardTransitionE_clsE, backwardTransitionE_clsE, tB_equivariant, clsRho]
theorem tE_weyl_comm (n : ℕ) (X : ModuleCat.{0} A) (σ : NormFunctor.WQ q m) (v) :
    tE Pk Pkb hlev hj hDc hX n X (Pk.s n σ X v) = Pkb.s n σ X (tE Pk Pkb hlev hj hDc hX n X v) := by
  obtain ⟨x, rfl⟩ := clsSurj Pk.hE n X v
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi (M := l ^ n) (permElementPi σ))
  obtain ⟨x', hx'⟩ := weyl_exists_eq_doubleCosetSum Pk.hC n X _ Y hY x
  rw [Pk.weylOperator₃ n σ X x x' Y hY hx', tE_clsE, tE_clsE, Pkb.weylOperator₃ n σ X (tC Pk.hC Pkb.hC hlev n X x) (tC Pk.hC Pkb.hC hlev n X x') Y ((hDc n _ _ _).2 hY) (fun z => by
    rw [eb_tC_eq_e, hx']; exact congrArg _ (Multiset.map_congr rfl fun h _ => by rw [eb_tC_eq_e]))]
theorem backwardTransitionE_weyl_comm (n : ℕ) (X : ModuleCat.{0} A) (σ : NormFunctor.WQ q m) (v) :
    backwardTransitionE Pk Pkb hlev hj hDc hX n X (Pkb.s n σ X v) = Pk.s n σ X (backwardTransitionE Pk Pkb hlev hj hDc hX n X v) := by
  conv_lhs => rw [← tE_backwardTransitionE Pk Pkb hlev hj hDc hX n X v, ← tE_weyl_comm]
  exact backwardTransitionE_tE Pk Pkb hlev hj hDc hX n X _

theorem exists_incl_eq_tE_comp_incl (n : ℕ) (X : ModuleCat.{0} A) (v) : ∃ w, Pkb.i n X w = ((tE Pk Pkb hlev hj hDc hX n X).comp (Pk.i n X)) v := by
  obtain ⟨x, hx⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  refine (Pkb.hD.rng n X _).2 ⟨tE Pk Pkb hlev hj hDc hX n X x, ?_⟩
  rw [AddMonoidHom.comp_apply, ← hx, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (tE_weyl_comm Pk Pkb hlev hj hDc hX n X σ x).symm
theorem exists_eq_backward_transition (n : ℕ) (X : ModuleCat.{0} A) (v) : ∃ w, Pk.i n X w = ((backwardTransitionE Pk Pkb hlev hj hDc hX n X).comp (Pkb.i n X)) v := by
  obtain ⟨x, hx⟩ := (Pkb.hD.rng n X (Pkb.i n X v)).1 ⟨v, rfl⟩
  refine (Pk.hD.rng n X _).2 ⟨backwardTransitionE Pk Pkb hlev hj hDc hX n X x, ?_⟩
  rw [AddMonoidHom.comp_apply, ← hx, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (backwardTransitionE_weyl_comm Pk Pkb hlev hj hDc hX n X σ x).symm

def tD (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.𝒟.F n).obj X).V →+ ((Pkb.𝒟.F n).obj X).V :=
  trans _ (Pkb.i n X) (Pkb.hD.inj n X) (exists_incl_eq_tE_comp_incl Pk Pkb hlev hj hDc hX n X)
def backwardTransitionD (n : ℕ) (X : ModuleCat.{0} A) : ((Pkb.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V :=
  trans _ (Pk.i n X) (Pk.hD.inj n X) (exists_eq_backward_transition Pk Pkb hlev hj hDc hX n X)
theorem i_tD_eq_tE_i (n : ℕ) (X : ModuleCat.{0} A) (v) :
    Pkb.i n X (tD Pk Pkb hlev hj hDc hX n X v) = tE Pk Pkb hlev hj hDc hX n X (Pk.i n X v) := trans_spec _ _ _ _ v
theorem incl_backwardTransitionD (n : ℕ) (X : ModuleCat.{0} A) (v) :
    Pk.i n X (backwardTransitionD Pk Pkb hlev hj hDc hX n X v) = backwardTransitionE Pk Pkb hlev hj hDc hX n X (Pkb.i n X v) := trans_spec _ _ _ _ v

theorem forward_transition_natural : SemilinearNatMap Pk.𝒟 Pkb.𝒟 (fun n r r' => r' = NormFunctor.IntertwiningRenameMap.rho ιb J n r) (tD Pk Pkb hlev hj hDc hX) where
  nat n X Y f v := Pkb.hD.inj n Y (by rw [i_tD_eq_tE_i, Pk.hD.nat, tE_naturality₂, Pkb.hD.nat, i_tD_eq_tE_i])
  rho n X γ v := Pkb.hD.inj n X (by rw [i_tD_eq_tE_i, Pk.hD.rho, tE_equivariant₂, Pkb.hD.rho, i_tD_eq_tE_i])
  lin n X r r' v h := Pkb.hD.inj n X (by rw [h, i_tD_eq_tE_i, Pk.hD.lin, tE_smul₂, Pkb.hD.lin, i_tD_eq_tE_i, NormFunctor.IntertwiningRenameMap.rho_val])
theorem backward_transition_natural : SemilinearNatMap Pkb.𝒟 Pk.𝒟 (fun n r' r => r' = NormFunctor.IntertwiningRenameMap.rho ιb J n r) (backwardTransitionD Pk Pkb hlev hj hDc hX) where
  nat n X Y f v := Pk.hD.inj n Y (by rw [incl_backwardTransitionD, Pkb.hD.nat, backwardTransitionE_naturality, Pk.hD.nat, incl_backwardTransitionD])
  rho n X γ v := Pk.hD.inj n X (by rw [incl_backwardTransitionD, Pkb.hD.rho, backwardTransitionE_equivariant, Pk.hD.rho, incl_backwardTransitionD])
  lin n X r' r v h := Pk.hD.inj n X (by rw [h, incl_backwardTransitionD, Pkb.hD.lin, NormFunctor.IntertwiningRenameMap.rho_val, backwardTransitionE_rhoR_smul, Pk.hD.lin, incl_backwardTransitionD])
theorem backwardTransitionD_tD (n : ℕ) (X : ModuleCat.{0} A) (v) : backwardTransitionD Pk Pkb hlev hj hDc hX n X (tD Pk Pkb hlev hj hDc hX n X v) = v :=
  Pk.hD.inj n X (by rw [incl_backwardTransitionD, i_tD_eq_tE_i, backwardTransitionE_tE])
theorem tD_backwardTransitionD (n : ℕ) (X : ModuleCat.{0} A) (v) : tD Pk Pkb hlev hj hDc hX n X (backwardTransitionD Pk Pkb hlev hj hDc hX n X v) = v :=
  Pkb.hD.inj n X (by rw [i_tD_eq_tE_i, incl_backwardTransitionD, tE_backwardTransitionE])
end NormFunctor.TransitionInverseMaps
end
end
section

open Classicality

noncomputable section
namespace NormFunctor.C

theorem levelDatumComparison_holds : NormFunctor.LevelDatumComparisonStatements.LevelDatumComparison := by
  intro F _ _ l q m U Λ ℋ _ 𝒬 𝒬b ιb A _ J O _ _ Γ Z _ _ _ h η c Pk Pkb hK hD hinj hX
  have hd := fun n => NormFunctor.InjectiveEmbeddingTransfer.dEq 𝒬.D 𝒬b.D hK hD n
  have hj : ∀ n, (𝒬b.D n).j = (𝒬.D n).j := fun n => (hd n).1
  have hlev : ∀ n J', (𝒬b.D n).lev J' = (𝒬.D n).lev J' := fun n => (hd n).2.1
  have hDc : ∀ n J' g Y, (𝒬b.D n).IsDoubleCosetList J' g Y ↔ (𝒬.D n).IsDoubleCosetList J' g Y := fun n => (hd n).2.2
  exact ⟨NormFunctor.IntertwiningRenameMap.operatorRenameRingHom ιb J, NormFunctor.IntertwiningRenameMap.rho ιb J, NormFunctor.TransitionInverseMaps.tD Pk Pkb hlev hj hDc hX, NormFunctor.TransitionInverseMaps.backwardTransitionD Pk Pkb hlev hj hDc hX,
    fun n i => NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_op ιb J n i, fun n a => NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_scalar ιb J n a,
    fun n z => ⟨NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_diamond ιb J n z, NormFunctor.IntertwiningRenameMap.operatorRenameRingHom_t ιb J n z⟩, fun n r => NormFunctor.IntertwiningRenameMap.rho_val ιb J n r,
    NormFunctor.TransitionInverseMaps.forward_transition_natural Pk Pkb hlev hj hDc hX, NormFunctor.TransitionInverseMaps.backward_transition_natural Pk Pkb hlev hj hDc hX,
    fun n X v => NormFunctor.TransitionInverseMaps.backwardTransitionD_tD Pk Pkb hlev hj hDc hX n X v, fun n X v => NormFunctor.TransitionInverseMaps.tD_backwardTransitionD Pk Pkb hlev hj hDc hX n X v⟩
end NormFunctor.C
end
end
section

namespace NormFunctor
theorem concEx_of (hPat : Classicality.T.PatchedFunctorExists) (braidFactB : Classicality.T.BrF) (hBnd : Classicality.T.GeneralLinearCohomologyBounds) (hTop : Classicality.T.VanishingAboveDimension₂) (hLoc : ChangeOfWeight.T.LocPEx) :
    ReciprocityAssembly.A.ConcretePatchedFunctorExists := C.concreteFunctor_exists hPat braidFactB hBnd hTop hLoc C.levelDatumComparison_holds C.hypP_holds
end NormFunctor
end
