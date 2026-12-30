import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
section

open CategoryTheory IsDedekindDomain NumberField
open ArithmeticGroupCohomology (Level)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace Classicality.TranslationInvariantFunctions

section gen
variable {S T ℋ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {X : Type} [AddCommGroup X] [Module S X]

theorem mem_invariantFunctions_iff {K : Subgroup ℋ} {f : Z → X} : f ∈ subZ S Z X K ↔ ∀ k ∈ K, ∀ z, f (k • z) = f z := by
  rw [Classicality.mem_subZ_iff_translate_eq_zero]
  constructor
  · intro h k hk z
    have := congrFun (h _ (Ideal.subset_span ⟨⟨k⁻¹, inv_mem hk⟩, rfl⟩)) z
    change (trZ Z X (MonoidAlgebra.single k⁻¹ (1 : S) - MonoidAlgebra.single 1 1)) f z = 0 at this
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, Classicality.translate_single₂, Classicality.translate_single₂, inv_inv, inv_one, one_smul,
      one_smul, one_smul] at this
    exact sub_eq_zero.1 this
  · intro hf x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      funext z
      change (trZ Z X (MonoidAlgebra.single (k : ℋ) (1 : S) - MonoidAlgebra.single 1 1)) f z = 0
      rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, Classicality.translate_single₂, Classicality.translate_single₂, inv_one, one_smul,
        one_smul, one_smul, hf _ (inv_mem k.2), sub_self]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

theorem translate_comp_comm {Y : Type} [AddCommGroup Y] [Module S Y] (σ : X →ₗ[S] Y) (τ : Z → Z) (hτ : ∀ (h : ℋ) z, τ (h • z) = h • τ z)
    (x : MonoidAlgebra S ℋ) (f : Z → X) : trZ Z Y x (fun z => σ (f (τ z))) = fun z => σ (trZ Z X x f (τ z)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => funext z; simp
  | add x y hx hy => funext z; simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single h c => funext z; rw [Classicality.translate_single₂, Classicality.translate_single₂, map_smul, hτ]

variable {K : Subgroup ℋ} (a : (Level.triv S K).Act T)

theorem smul_val (t : T) (f : EquivariantFunctions a Z X) : (t • f).val = trZ Z X (a.op t) f.val := rfl

theorem fn_ext {f f' : EquivariantFunctions a Z X} (h : ∀ z, f.val z = f'.val z) : f = f' := Subtype.ext (funext h)

theorem C_smul_equivariantFunctions {I : Type} (a : (Level.triv S K).Act (MvPolynomial I S)) (c : S) (f : EquivariantFunctions a Z X) :
    (MvPolynomial.C (σ := I) c • f).val = c • f.val := by
  have := a.alg c
  rw [MvPolynomial.algebraMap_eq] at this
  rw [smul_val]
  exact (Classicality.translate_congr_of_sub_mem this f.2).trans (by rw [AlgHom.commutes]; rfl)

def compBothSides {Y : Type} [AddCommGroup Y] [Module S Y] (σ : X →ₗ[S] Y) (τ : Z → Z) (hτ : ∀ (h : ℋ) z, τ (h • z) = h • τ z) :
    EquivariantFunctions a Z X →ₗ[T] EquivariantFunctions a Z Y where
  toFun f := ⟨fun z => σ (f.val (τ z)), mem_invariantFunctions_iff.2 fun k hk z => by
    show σ (f.val (τ (k • z))) = σ (f.val (τ z))
    rw [hτ]; exact congrArg σ ((mem_invariantFunctions_iff.1 f.2) k hk (τ z))⟩
  map_add' f g := fn_ext a fun z => map_add σ _ _
  map_smul' t f := fn_ext a fun z => by
    show σ (trZ Z X (a.op t) f.val (τ z)) = trZ Z Y (a.op t) (fun z => σ (f.val (τ z))) z
    rw [translate_comp_comm σ τ hτ]

theorem compBothSides_val {Y : Type} [AddCommGroup Y] [Module S Y] (σ : X →ₗ[S] Y) (τ : Z → Z)
    (hτ : ∀ (h : ℋ) z, τ (h • z) = h • τ z) (f : EquivariantFunctions a Z X) (z : Z) : (compBothSides a σ τ hτ f).val z = σ (f.val (τ z)) := rfl
end gen

section lev
variable {S ℋ : Type} [CommRing S] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K)
  {I : Type} {Xs : I → Multiset ℋ} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
  (hs : IsSys a Xs) (hX : ∀ i, ∀ x ∈ Xs i, D.p x = 1)

theorem proj_eq_one_of_mem_level_bot {k : ℋ} (hk : k ∈ D.lev ⊥) : D.p k = 1 := by
  simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot] at hk
  exact hk.2

theorem trans_mem {X : Type} [AddCommGroup X] [Module S X] (f : EquivariantFunctions a Z X) (h : GQ w m) :
    (fun z => f.val ((D.j h)⁻¹ • z)) ∈ subZ S Z X (D.lev ⊥) := mem_invariantFunctions_iff.2 fun k hk z => by
  show f.val ((D.j h)⁻¹ • k • z) = f.val ((D.j h)⁻¹ • z)
  have hc : Commute k (D.j h)⁻¹ := (D.cm k h (proj_eq_one_of_mem_level_bot D hk)).inv_right
  rw [smul_smul, ← hc.eq, mul_smul]; exact (mem_invariantFunctions_iff.1 f.2) k hk _

theorem trans_single {X : Type} [AddCommGroup X] [Module S X] (f : Z → X) (h : ℋ) :
    (fun z => f (h⁻¹ • z)) = trZ Z X (MonoidAlgebra.single h (1 : S)) f := by
  funext z; rw [Classicality.translate_single₂, one_smul]

include hs hX in
theorem op_commZ {X : Type} [AddCommGroup X] [Module S X] (t : MvPolynomial I S) (f : EquivariantFunctions a Z X) (h : GQ w m) :
    trZ Z X (a.op t) (fun z => f.val ((D.j h)⁻¹ • z)) = fun z => trZ Z X (a.op t) f.val ((D.j h)⁻¹ • z) := by
  obtain ⟨y, hc, hy⟩ := NormFunctor.TaylorWilesProductRep.exists_comm D a hs hX t
  rw [Classicality.translate_congr_of_sub_mem hy (trans_mem D a f h)]
  erw [Classicality.translate_congr_of_sub_mem hy f.2]
  rw [trans_single (S := S), trans_single (S := S), ← Module.End.mul_apply,
    ← map_mul, (hc h).eq, map_mul, Module.End.mul_apply]
  rfl

include hs hX
def translationRep (X : Type) [AddCommGroup X] [Module S X] : Representation (MvPolynomial I S) (GQ w m) (EquivariantFunctions a Z X) where
  toFun h :=
    { toFun := fun f => ⟨fun z => f.val ((D.j h)⁻¹ • z), trans_mem D a f h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => fn_ext a fun z => by
        show trZ Z X (a.op t) f.val ((D.j h)⁻¹ • z) = trZ Z X (a.op t) (fun z => f.val ((D.j h)⁻¹ • z)) z
        rw [op_commZ D a hs hX t f h] }
  map_one' := LinearMap.ext fun f => fn_ext a fun z => by
    show f.val ((D.j 1)⁻¹ • z) = f.val z
    rw [map_one, inv_one, one_smul]
  map_mul' x y := LinearMap.ext fun f => fn_ext a fun z => by
    show f.val ((D.j (x * y))⁻¹ • z) = f.val ((D.j y)⁻¹ • (D.j x)⁻¹ • z)
    rw [map_mul, mul_inv_rev, mul_smul]

theorem translationRep_val {X : Type} [AddCommGroup X] [Module S X] (h : GQ w m) (f : EquivariantFunctions a Z X) (z : Z) :
    (translationRep D a hs hX X h f).val z = f.val ((D.j h)⁻¹ • z) := rfl

theorem mem_fixed_translationRep_iff {X : Type} [AddCommGroup X] [Module S X] (J : Subgroup (GQ w m)) (f : EquivariantFunctions a Z X) :
    f ∈ NormFunctor.fixedVectors₂ (translationRep D a hs hX X) J ↔ ∀ u ∈ J, ∀ z, f.val (D.j u • z) = f.val z := by
  simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h u hu z
    have := congrArg (fun f' : EquivariantFunctions a Z X => f'.val z) (h u⁻¹ (inv_mem hu))
    simp only [translationRep_val, map_inv, inv_inv] at this
    exact this
  · intro h u hu
    refine fn_ext a fun z => ?_
    rw [translationRep_val, ← map_inv]
    exact h _ (inv_mem hu) z
end lev

end Classicality.TranslationInvariantFunctions
end
end
section

open CategoryTheory IsDedekindDomain NumberField NormFunctor
open ArithmeticGroupCohomology (Level)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedVariables false

noncomputable section
namespace Classicality.HeckeValueSums
open Classicality.TranslationInvariantFunctions NormFunctor.IwahoriPowerInvariants NormFunctor.UnitOperatorAction

section val
variable {S T ℋ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {X : Type} [AddCommGroup X] [Module S X] {K : Subgroup ℋ} (a : (Level.triv S K).Act T)
def valAddHom₂ : EquivariantFunctions a Z X →+ (Z → X) where
  toFun f := f.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_sum {ι : Type} (s : Finset ι) (φ : ι → EquivariantFunctions a Z X) : (∑ c ∈ s, φ c).val = ∑ c ∈ s, (φ c).val :=
  map_sum (valAddHom₂ a) φ s
end val

theorem capOf {G : Type} [Group G] {J : Subgroup G} {g z : G} {o1 o2 : J} (h1 : z⁻¹ * ((o1 : G) * g) ∈ J)
    (h2 : z⁻¹ * ((o2 : G) * g) ∈ J) : o1⁻¹ * o2 ∈ TameTaylorWilesSystems.cap J J g := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  refine ⟨(z⁻¹ * ((o1 : G) * g))⁻¹ * (z⁻¹ * ((o2 : G) * g)), mul_mem (inv_mem h1) h2, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

section hk
variable {S ℋ : Type} [CommRing S] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K)
  {I : Type} {Xs : I → Multiset ℋ} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
  (hs : IsSys a Xs) (hX : ∀ i, ∀ x ∈ Xs i, D.p x = 1)

theorem hecke_translationRep_val_eq_sum {X : Type} [AddCommGroup X] [Module S X] (J : Subgroup (GQ w m)) (g : GQ w m) (Y : Multiset ℋ)
    (hD : D.IsDoubleCosetList J g Y) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) (f : EquivariantFunctions a Z X) (hf : f ∈ fixedVectors₂ (translationRep D a hs hX X) J) (z : Z) :
    (hkG (translationRep D a hs hX X) J J g f).val z = (Y.map fun h => f.val (h⁻¹ • z)).sum := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  rw [mem_fixed_translationRep_iff] at hf
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J g, ∃ y, y ∈ Z' ∧ y⁻¹ * (((c.out : J) : GQ w m) * g) ∈ J :=
    fun c => (h2 _ c.out.2).exists
  rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum, hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  rw [val_sum, Finset.sum_apply]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    exact (QuotientGroup.out_eq' c1).symm.trans ((QuotientGroup.eq.2 (capOf s1 s2)).trans (QuotientGroup.out_eq' c2))
  · intro b hb
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 b hb
    refine ⟨QuotientGroup.mk ⟨c, hc⟩, Finset.mem_univ _, ?_⟩
    obtain ⟨dd, hd⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap J J g) (⟨c, hc⟩ : J)
    have hdm : ((dd : J) : GQ w m) ∈ J.map (MulAut.conj g).toMonoidHom := Subgroup.mem_subgroupOf.1 dd.2
    rw [Subgroup.mem_map] at hdm
    obtain ⟨e, he, hde⟩ := hdm
    apply (h2 _ (QuotientGroup.mk (s := TameTaylorWilesSystems.cap J J g) (⟨c, hc⟩ : J)).out.2).unique (hex _).choose_spec
    refine ⟨hb, ?_⟩
    rw [hd, Subgroup.coe_mul, ← hde]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    convert mul_mem (inv_mem hc') he using 1
    group
  · intro c _
    have s := (hex c).choose_spec.2
    show f.val ((D.j (((c.out : J) : GQ w m) * g))⁻¹ • z) = f.val ((D.j (hex c).choose)⁻¹ • z)
    generalize (hex c).choose = y at s ⊢
    generalize ((c.out : J) : GQ w m) * g = x at s ⊢
    have e : x = y * (y⁻¹ * x) := by group
    rw [e, map_mul, mul_inv_rev, mul_smul, ← map_inv]
    exact hf _ (inv_mem s) _
end hk

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
  (Z : Type) [MulAction ℋ Z]

def aS (n : ℕ) : (Level.triv (A ⧸ J ^ Λ.κ n) ((𝒬.D n).lev ⊥)).Act (𝒬.T J n) := (𝒬.sys n (A ⧸ J ^ Λ.κ n)).choose

theorem hsS (n : ℕ) : IsSys (aS 𝒬 J n) (𝒬.X n) := (𝒬.sys n (A ⧸ J ^ Λ.κ n)).choose_spec

abbrev LevelFunctionsModIdealPow (n : ℕ) (X : ModuleCat.{0} A) : Type := EquivariantFunctions (aS 𝒬 J n) Z (CoefficientReduction Λ J n X)

def levelTranslationRep (n : ℕ) (X : ModuleCat.{0} A) : Representation (𝒬.T J n) (GQ (Λ.w n) m) (LevelFunctionsModIdealPow 𝒬 J Z n X) :=
  translationRep (𝒬.D n) (aS 𝒬 J n) (hsS 𝒬 J n) (𝒬.away n) _

def Good : Prop := 0 < m ∧ ∀ n, ((l ^ n : ℕ) : 𝒬.T J n) = 0

variable [Fact l.Prime]

theorem hyp (hg : Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) : IwahoriLevelHypotheses (levelTranslationRep 𝒬 J Z n X) (l ^ n) (Λ.π n) (Λ.u n) := by
  have htw := Λ.tw n
  have hpos : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
  have hnorm : ∀ i, (Ideal.absNorm (Λ.w n i).asIdeal : 𝒬.T J n) = 1 := by
    intro i
    obtain ⟨k, hk⟩ := (htw i).dvd
    have hne : Ideal.absNorm (Λ.w n i).asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (Λ.w n i).ne_bot
    have e : Ideal.absNorm (Λ.w n i).asIdeal = l ^ n * k + 1 := by omega
    rw [e, Nat.cast_add, Nat.cast_mul, hg.2 n, zero_mul, zero_add, Nat.cast_one]
  exact ⟨NormFunctor.hMany_holds F q (Λ.w n) m (l ^ n) (Λ.π n) (Λ.u n) _ _ _ htw hg.1,
    NormFunctor.C.hExactM F q (Λ.w n) m (l ^ n) (Λ.π n) (Λ.u n) _ _ _ htw hg.1,
    NormFunctor.hLevel_holds F q (Λ.w n) m (l ^ n) (Λ.π n) (Λ.u n) _ _ _ htw hg.1, hg.2 n, hpos, hnorm⟩

end Classicality.HeckeValueSums
end
end
section

open CategoryTheory IsDedekindDomain NumberField NormFunctor ChangeOfWeight
open ArithmeticGroupCohomology (Level)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedVariables false

noncomputable section
namespace Classicality.WeylValueOnFunctions
open Classicality.TranslationInvariantFunctions Classicality.HeckeValueSums NormFunctor.IwahoriPowerInvariants NormFunctor.UnitOperatorAction NormFunctor.DeepLevelModule

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A)

theorem k1_le : IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ≤ MaximalCompactAtQ (Λ.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
def functionOfElement : ((𝒞.F n).obj X).V →+ LevelFunctionsModIdealPow 𝒬 J Z n X where
  toFun x := ⟨e n X x, mem_invariantFunctions_iff.2 fun k hk z => (hC.rng n X _).1 ⟨x, rfl⟩ k
    ⟨hk.1, by show (𝒬.D n).p k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n); rw [proj_eq_one_of_mem_level_bot _ hk]; exact one_mem _⟩ z⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
theorem functionOfElement_mem_iwahoriPowerFixed (x) : functionOfElement hC n X x ∈ IwahoriPowerFixed (levelTranslationRep 𝒬 J Z n X) (l ^ n) := (mem_fixed_translationRep_iff _ _ _ _ _ _).2 fun g hg z =>
  (hC.rng n X _).1 ⟨x, rfl⟩ _ ⟨(𝒬.D n).jK g (k1_le n hg), by show (𝒬.D n).p _ ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n); rw [(𝒬.D n).pj]; exact hg⟩ z
theorem exists_functionOfElement_eq (y : LevelFunctionsModIdealPow 𝒬 J Z n X) (hy : y ∈ IwahoriPowerFixed (levelTranslationRep 𝒬 J Z n X) (l ^ n)) : ∃ x, functionOfElement hC n X x = y := by
  obtain ⟨x, hx⟩ := (hC.rng n X y.val).2 fun k hk z => by
    obtain ⟨hkK, hkp⟩ := hk
    have hy' := (mem_fixed_translationRep_iff _ _ _ _ _ _).1 hy
    have hjg : (𝒬.D n).j ((𝒬.D n).p k) ∈ 𝒬.K := (𝒬.D n).jK _ (k1_le n hkp)
    have h1 : k * ((𝒬.D n).j ((𝒬.D n).p k))⁻¹ ∈ (𝒬.D n).lev ⊥ := ⟨𝒬.K.mul_mem hkK (𝒬.K.inv_mem hjg), by
      show (𝒬.D n).p _ ∈ (⊥ : Subgroup _)
      simp [(𝒬.D n).pj]⟩
    have e2 := mem_invariantFunctions_iff.1 y.2 _ h1 ((𝒬.D n).j ((𝒬.D n).p k) • z)
    rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] at e2
    exact e2.trans (hy' _ hkp z)
  exact ⟨x, Subtype.ext hx⟩
theorem functionOfElement_algebraMap_smul (c : 𝒬.T J n) (x) : functionOfElement hC n X (algebraMap _ (𝒬.R J n) c • x) = c • functionOfElement hC n X x := by
  induction c using MvPolynomial.induction_on generalizing x with
  | C s =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine fn_ext _ fun z => ?_
    rw [C_smul_equivariantFunctions]
    have h1 := 𝒞.smul n X a x
    rw [hC.s] at h1
    show e n X (𝒬.o J n a • x) z = Ideal.Quotient.mk (J ^ Λ.κ n) a • e n X x z
    rw [← h1]
    refine (hC.nat n (ModuleCat.ofHom (a • LinearMap.id : X →ₗ[A] X)) x z).trans ?_
    induction e n X x z using Submodule.Quotient.induction_on
    rfl
  | add p p' hp hp' => rw [map_add, add_smul, map_add, hp, hp', add_smul]
  | mul_X p i hp =>
    rw [map_mul, mul_smul, hp, mul_smul]
    congr 1
    refine fn_ext _ fun z => (hC.operatorDatum n X i x z).trans ?_
    rw [smul_val, translate_congr_of_sub_mem (f := (functionOfElement hC n X x).val) (hsS 𝒬 J n i) (functionOfElement hC n X x).2, opS, map_multiset_sum, Multiset.map_map]
    induction 𝒬.X n i using Multiset.induction_on with
    | empty => rfl
    | cons h s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih, LinearMap.add_apply, Pi.add_apply]
      congr 1
      exact ((translate_single₂ h 1 _ z).trans (one_smul _ _)).symm
variable [Fact l.Prime] (hg : Good 𝒬 J)
include hg in
theorem finite_iwahoriPower_quotient_cap (g : GQ (Λ.w n) m) : Finite (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ⧸ TameTaylorWilesSystems.cap (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) g) :=
  ((hyp 𝒬 J PUnit hg n (ModuleCat.of A A)).exact.1 _ (by simp) _ (by simp) g).1
def psi : ((𝒞.F n).obj X).V ≃+ IwahoriPowerModule (hyp 𝒬 J Z hg n X) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun x => (⟨functionOfElement hC n X x, functionOfElement_mem_iwahoriPowerFixed hC n X x⟩ : IwahoriPowerFixed (levelTranslationRep 𝒬 J Z n X) (l ^ n)))
      fun x y => Subtype.ext (map_add _ x y))
    ⟨fun x y h => hC.inj n X (congrArg (fun v => v.1.1) h), fun y => (exists_functionOfElement_eq hC n X y.1 y.2).imp fun x hx => Subtype.ext hx⟩
theorem op_val (g : GQ (Λ.w n) m) (Y : Multiset ℋ) (hY : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) g Y) (x) (z : Z) :
    (iwahoriPowerHeckeOp (hyp 𝒬 J Z hg n X) g (psi hC n X hg x)).1.val z = (Y.map fun h => e n X x (h⁻¹ • z)).sum :=
  hecke_translationRep_val_eq_sum _ _ _ _ _ g Y hY (finite_iwahoriPower_quotient_cap n hg g) _ (functionOfElement_mem_iwahoriPowerFixed hC n X x) z
theorem psi_lin (r : 𝒬.R J n) (x) : psi hC n X hg (r • x) = (show DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n) from r) • psi hC n X hg x := by
  have : NeZero (l ^ n) := ⟨(pow_pos (Fact.out : l.Prime).pos n).ne'⟩
  let S : Subalgebra (𝒬.T J n) (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n)) :=
    { carrier := {r | ∀ x, psi hC n X hg ((show 𝒬.R J n from r) • x) = r • psi hC n X hg x}
      mul_mem' := fun {r s} hr hs x => by
        rw [mul_smul, ← hs, ← hr]; exact congrArg _ (mul_smul (show 𝒬.R J n from r) (show 𝒬.R J n from s) x)
      add_mem' := fun {r s} hr hs x => by
        rw [add_smul, ← hs, ← hr, ← map_add]; exact congrArg _ (add_smul (show 𝒬.R J n from r) (show 𝒬.R J n from s) x)
      algebraMap_mem' := fun c x => by
        show _ = diamondLaurentAction (hyp 𝒬 J Z hg n X) (algebraMap _ _ c) (psi hC n X hg x)
        rw [phi_alg]
        exact Subtype.ext (functionOfElement_algebraMap_smul hC n X c x) }
  have hinv : ∀ v : (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))ˣ, v.val ∈ S → (v⁻¹).val ∈ S := fun v hv x => by
    have := hv ((show 𝒬.R J n from (v⁻¹).val) • x)
    rw [← mul_smul (show 𝒬.R J n from v.val), show (show 𝒬.R J n from v.val) * (show 𝒬.R J n from (v⁻¹).val) = 1 from v.mul_inv,
      one_smul] at this
    rw [this, ← mul_smul, v.inv_mul, one_smul]
  have hU : ∀ (i : Fin q) (k : ℕ), k ≤ m → (∏ a ∈ TameTaylorWilesSystems.firstS m k, (DiamondLaurentRing.tUnit (i, a) : (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))ˣ)).val ∈ S := by
    intro i k hk
    cases k with
    | zero =>
      have : TameTaylorWilesSystems.firstS m 0 = ∅ := by ext i; simp [TameTaylorWilesSystems.firstS]
      rw [this, Finset.prod_empty]; exact S.one_mem
    | succ k =>
      intro x
      obtain ⟨Y, hY⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (finite_iwahoriPower_quotient_cap n hg (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m (k + 1))))
      rw [Units.coe_prod]
      show _ = diamondLaurentAction (hyp 𝒬 J Z hg n X) _ (psi hC n X hg x)
      rw [DiamondAlgebraGeneratorsFreeness.map_prod_units_telescope _ i _ hk, uUnit_val]
      exact Subtype.ext (fn_ext _ fun z => (hC.upOperator n X (i, ⟨k, hk⟩) x z Y hY).trans (op_val hC n X hg _ Y hY x z).symm)
  have ht : ∀ z, (DiamondLaurentRing.tUnit z : (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))ˣ).val ∈ S := fun z => by
    have h1 := S.mul_mem (hU z.1 (z.2.val + 1) z.2.2) (hinv _ (hU z.1 z.2.val z.2.2.le))
    rwa [← Units.val_mul, DiagonalPermutationIdentities.firstS_succ _ z.2.2, Finset.prod_insert (DiagonalPermutationIdentities.notMem_firstS _ z.2.2), mul_inv_cancel_right] at h1
  have hS : S = ⊤ := DiamondLaurentRing.sub_top S (fun y x => by
      show _ = diamondLaurentAction (hyp 𝒬 J Z hg n X) _ (psi hC n X hg x)
      rw [phi_del]
      refine Subtype.ext (Eq.trans ?_ (diamondOperator_apply _ y _).symm)
      exact fn_ext _ fun z => hC.dia n X y x z) ht fun z => hinv _ (ht z)
  have : (show DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n) from r) ∈ S := hS ▸ Algebra.mem_top
  exact this x
theorem psi_mem (I : Ideal (𝒬.R J n)) (x) (hx : psi hC n X hg x ∈
    ((show Ideal (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n)) from I) • ⊤ :
      Submodule (DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n)) (IwahoriPowerModule (hyp 𝒬 J Z hg n X)))) :
    x ∈ (I • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := by
  rw [← (psi hC n X hg).symm_apply_apply x]
  refine Submodule.smul_induction_on (p := fun y => (psi hC n X hg).symm y ∈ (I • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) hx
    (fun r hr y _ => ?_) fun y y' h h' => by rw [map_add]; exact add_mem h h'
  obtain ⟨v, rfl⟩ := (psi hC n X hg).surjective y
  have := psi_lin hC n X hg r v
  erw [← this]
  rw [AddEquiv.symm_apply_apply]
  exact Submodule.smul_mem_smul hr trivial
def weylOperator₃ (σ : NormFunctor.WQ q m) : ((𝒞.F n).obj X).V →+ ((𝒞.F n).obj X).V :=
  ((psi hC n X hg).symm.toAddMonoidHom.comp (SphericalLevelModule.sMap _ σ)).comp (psi hC n X hg).toAddMonoidHom
theorem psi_weyl (σ x) : psi hC n X hg (weylOperator₃ hC n X hg σ x) = SphericalLevelModule.sMap _ σ (psi hC n X hg x) := (psi hC n X hg).apply_symm_apply _
theorem wey_apply_eq_sum_translates (σ) (Y : Multiset ℋ) (hY : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) Y) (x) (z : Z) :
    e n X (weylOperator₃ hC n X hg σ x) z = (Y.map fun h => e n X x (h⁻¹ • z)).sum :=
  (congrArg (fun v : IwahoriPowerFixed (levelTranslationRep 𝒬 J Z n X) (l ^ n) => v.1.val z) (psi_weyl hC n X hg σ x)).trans (op_val hC n X hg _ Y hY x z)
def lev [SMulCommClass Γ ℋ Z] : IwahoriLevelFunctor A (𝒬.R J n) Γ (PlaceRankIndex q m) (NormFunctor.WQ q m) (𝒬.o J n) (l ^ n) (𝒬.δ J n) where
  C := 𝒞.F n
  add := 𝒞.add n
  smul X c v := (𝒞.smul n X c v).trans (by rw [hC.s])
  s σ X := weylOperator₃ hC n X hg σ
  fix w c := DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _
  perm w z := DiamondLaurentRing.smul_del (NormFunctor.WQ q m) w z
  s_nat σ X X' f v := hC.inj n _ (funext fun z => by
    obtain ⟨Y, hY⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (finite_iwahoriPower_quotient_cap n hg (permElementPi σ))
    rw [wey_apply_eq_sum_translates hC n _ hg σ Y hY, hC.nat, wey_apply_eq_sum_translates hC n _ hg σ Y hY, map_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun h _ => hC.nat n f v _))
  s_rho σ X γ v := hC.inj n _ (funext fun z => by
    obtain ⟨Y, hY⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (finite_iwahoriPower_quotient_cap n hg (permElementPi σ))
    rw [wey_apply_eq_sum_translates hC n _ hg σ Y hY, hC.act, wey_apply_eq_sum_translates hC n _ hg σ Y hY]
    exact congrArg _ (Multiset.map_congr rfl fun h _ => by rw [hC.act, smul_comm]))
  s_smul σ X r v := psi_mem hC n X hg _ _ (by
    rw [map_sub, psi_weyl, psi_lin, psi_lin, psi_weyl]; exact TraceKernelWeylAction.s_smul _ σ r _)
  s_one X v := (psi hC n X hg).injective (by rw [psi_weyl]; exact TraceKernelWeylAction.s_one _ _)
  s_mul σ τ X v := psi_mem hC n X hg _ _ (by
    rw [map_sub, psi_weyl, psi_weyl, psi_weyl]; exact TraceKernelWeylAction.s_mul _ σ τ _)
end Classicality.WeylValueOnFunctions
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def LocEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (w₀ : AdelicSymplecticBasics.Pl L), w₀ ∈ UnitaryTraceFormula.ovP L l →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, cP w ≠ w) → ∀ (E : Cf l) [Algebra (OE E) E] [Algebra ℤ_[l] (OE E)],
  (∀ o : OE E, ((algebraMap (OE E) E o : E) : Ql l) = o) →
  (∀ x : ℤ_[l], ((algebraMap ℤ_[l] (OE E) x : OE E) : Ql l) = algebraMap ℚ_[l] (Ql l) x) → FiniteDimensional ℚ_[l] E → (∀ (σ : L →+* Ql l) x, σ x ∈ E) →
  ∃ (_ : IsDiscreteValuationRing (OE E)), (∃ ϖ : OE E, Irreducible ϖ) ∧ (∀ ϖ : OE E, Irreducible ϖ → CoefficientRingConditions l (OE E) E ϖ) ∧
  ∃ (Lc : LocalDataAtPrime l (OE E) E) (pv : Lc.V → AdelicSymplecticBasics.Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (v₀ : Lc.V) (eb : Lc.dbl.Emb ≃ (L →+* Ql l)),
    IsLoc Lc pv κ ∧ pv v₀ = w₀ ∧ 2 * Fintype.card Lc.V = (UnitaryTraceFormula.ovP L l).ncard ∧ ∑ v, Lc.d v = Fintype.card (AutomorphicRepresentationsGL.CP L) ∧
    (∀ v (x : ℚ), κ v (algebraMap ℚ_[l] (Lc.K v) x) = x) ∧ (∀ v, Lc.d v = Module.finrank ℚ_[l] (Lc.K v)) ∧
    (∀ e (x : L), eb (e, false) x = (Lc.τ e ((κ (Lc.pl e)).symm (algebraMap L (Fv L (pv (Lc.pl e))) x)) : Ql l) ∧
      eb (e, true) x = eb (e, false) (star x)) ∧
    ∀ v, (Finset.univ.filter fun e => Lc.pl e = v).card = Lc.d v
end T
end Classicality
end
end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace PermutationSignFactor

section
variable {q r : ℕ} {G : Type} [AddCommGroup G]

def signedExponent (f : PlaceRankIndex q (2 * r) → G) : PlaceRankIndex (q + q) r → G := fun y =>
  Fin.addCases (motive := fun _ => G) (fun i => f (i, posB r false y.2)) (fun i => - f (i, posB r true y.2.rev)) y.1

theorem signedExponent_castAdd (f : PlaceRankIndex q (2 * r) → G) (i : Fin q) (a : Fin r) : signedExponent f (Fin.castAdd q i, a) = f (i, posB r false a) := by
  simp [signedExponent]

theorem signedExponent_natAdd (f : PlaceRankIndex q (2 * r) → G) (i : Fin q) (a : Fin r) : signedExponent f (Fin.natAdd q i, a) = - f (i, posB r true a.rev) := by
  unfold signedExponent; exact Fin.addCases_right (motive := fun _ => G) _

omit [AddCommGroup G] in
theorem funext_castAdd_natAdd {f g : PlaceRankIndex (q + q) r → G} (h₁ : ∀ i a, f (Fin.castAdd q i, a) = g (Fin.castAdd q i, a))
    (h₂ : ∀ i a, f (Fin.natAdd q i, a) = g (Fin.natAdd q i, a)) : f = g := by
  funext ⟨j, a⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact h₁ i a
  · exact h₂ i a

def signedExponentHom : (PlaceRankIndex q (2 * r) → G) →+ (PlaceRankIndex (q + q) r → G) where
  toFun := signedExponent
  map_zero' := funext_castAdd_natAdd (fun i a => by rw [signedExponent_castAdd]; rfl) (fun i a => by rw [signedExponent_natAdd, Pi.zero_apply, neg_zero]; rfl)
  map_add' f g := funext_castAdd_natAdd (fun i a => by rw [Pi.add_apply, signedExponent_castAdd, signedExponent_castAdd, signedExponent_castAdd]; rfl)
    (fun i a => by rw [Pi.add_apply, signedExponent_natAdd, signedExponent_natAdd, signedExponent_natAdd, Pi.add_apply, neg_add])

theorem signedExponentHom_apply (f : PlaceRankIndex q (2 * r) → G) : signedExponentHom f = signedExponent f := rfl
end

def blk (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr (two_mul r).symm)

theorem blk_inl {r : ℕ} (a : Fin r) : blk r (Sum.inl a) = posB r false a := by
  ext; simp [blk, posB]

theorem blk_inr {r : ℕ} (a : Fin r) : blk r (Sum.inr a) = posB r true a := by
  ext; simp [blk, posB]; omega

def wp {r : ℕ} (σ τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (2 * r)) :=
  (blk r).permCongr (Equiv.sumCongr σ (Fin.revPerm.trans (τ.trans Fin.revPerm)))

theorem wp_false {r : ℕ} (σ τ : Equiv.Perm (Fin r)) (a : Fin r) : wp σ τ (posB r false a) = posB r false (σ a) := by
  rw [← blk_inl, ← blk_inl]; simp [wp, Equiv.permCongr_apply]

theorem wp_true {r : ℕ} (σ τ : Equiv.Perm (Fin r)) (a : Fin r) : wp σ τ (posB r true a) = posB r true (τ a.rev).rev := by
  rw [← blk_inr, ← blk_inr]; simp [wp, Equiv.permCongr_apply]

theorem wp_inv_false {r : ℕ} (σ τ : Equiv.Perm (Fin r)) (a : Fin r) : (wp σ τ)⁻¹ (posB r false a) = posB r false (σ⁻¹ a) := by
  rw [Equiv.Perm.inv_eq_iff_eq, wp_false]; simp

theorem wp_inv_true {r : ℕ} (σ τ : Equiv.Perm (Fin r)) (a : Fin r) : (wp σ τ)⁻¹ (posB r true a.rev) = posB r true (τ⁻¹ a).rev := by
  rw [Equiv.Perm.inv_eq_iff_eq, wp_true, Fin.rev_rev]; simp

def weylElementOfPair {q r : ℕ} (w₂ : NormFunctor.WQ (q + q) r) : NormFunctor.WQ q (2 * r) := fun i => wp (w₂ (Fin.castAdd q i)) (w₂ (Fin.natAdd q i))

theorem signedExponent_perm {q r : ℕ} {G : Type} [AddCommGroup G] (w₂ : NormFunctor.WQ (q + q) r) (f : PlaceRankIndex q (2 * r) → G) :
    signedExponent (fun y => f ((weylElementOfPair w₂)⁻¹ • y)) = fun y => signedExponent f (w₂⁻¹ • y) := by
  refine funext_castAdd_natAdd (fun i a => ?_) (fun i a => ?_)
  · rw [signedExponent_castAdd]
    show f (i, (weylElementOfPair w₂ i)⁻¹ (posB r false a)) = signedExponent f (Fin.castAdd q i, (w₂ (Fin.castAdd q i))⁻¹ a)
    rw [signedExponent_castAdd, weylElementOfPair, wp_inv_false]
  · rw [signedExponent_natAdd]
    show -f (i, (weylElementOfPair w₂ i)⁻¹ (posB r true a.rev)) = signedExponent f (Fin.natAdd q i, (w₂ (Fin.natAdd q i))⁻¹ a)
    rw [signedExponent_natAdd, weylElementOfPair, wp_inv_true]

end PermutationSignFactor
end Classicality
end
end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace LaurentRingInduction
open PermutationSignFactor NormFunctor.DiamondLaurentRing

theorem posB_eq_iff {r : ℕ} (b b' : Bool) (a a' : Fin r) : posB r b a = posB r b' a' ↔ b = b' ∧ a = a' := by
  cases b <;> cases b' <;> simp [posB, Fin.ext_iff] <;> omega

theorem cast_ne_nat {q : ℕ} (i i' : Fin q) : Fin.castAdd q i ≠ Fin.natAdd q i' := by
  intro h; have h2 := congrArg Fin.val h; simp at h2; omega

section
variable {q r : ℕ} {G : Type} [AddCommGroup G]

theorem signedExponent_single_false (i : Fin q) (a : Fin r) (g : G) :
    signedExponent (Pi.single (i, posB r false a) g) = Pi.single (Fin.castAdd q i, a) g := by
  refine funext_castAdd_natAdd (fun i' a' => ?_) (fun i' a' => ?_)
  · rw [signedExponent_castAdd]
    by_cases h : i' = i ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne]
      · intro h'; apply h; simp only [Prod.mk.injEq, Fin.castAdd_inj] at h'; exact h'
      · intro h'; apply h; simp only [Prod.mk.injEq, posB_eq_iff] at h'; exact ⟨h'.1, h'.2.2⟩
  · rw [signedExponent_natAdd, Pi.single_eq_of_ne, Pi.single_eq_of_ne, neg_zero]
    · intro h'; simp only [Prod.mk.injEq] at h'; exact cast_ne_nat _ _ h'.1.symm
    · intro h'; simp only [Prod.mk.injEq, posB_eq_iff] at h'; exact absurd h'.2.1 (by decide)

theorem signedExponent_single_true (i : Fin q) (a : Fin r) (g : G) :
    signedExponent (Pi.single (i, posB r true a) g) = Pi.single (Fin.natAdd q i, a.rev) (-g) := by
  refine funext_castAdd_natAdd (fun i' a' => ?_) (fun i' a' => ?_)
  · rw [signedExponent_castAdd, Pi.single_eq_of_ne, Pi.single_eq_of_ne]
    · intro h'; simp only [Prod.mk.injEq] at h'; exact cast_ne_nat _ _ h'.1
    · intro h'; simp only [Prod.mk.injEq, posB_eq_iff] at h'; exact absurd h'.2.1 (by decide)
  · rw [signedExponent_natAdd]
    by_cases h : i' = i ∧ a' = a.rev
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne, neg_zero]
      · intro h'; apply h; simp only [Prod.mk.injEq, Fin.natAdd_inj] at h'; exact h'
      · intro h'; apply h; simp only [Prod.mk.injEq, posB_eq_iff] at h'
        exact ⟨h'.1, by rw [← h'.2.2, Fin.rev_rev]⟩
end

section ring
variable {q r M : ℕ} {Tt T₂ : Type} [CommRing Tt] [CommRing T₂]

def ex : DiamondLaurentExponent (PlaceRankIndex q (2 * r)) M →+ DiamondLaurentExponent (PlaceRankIndex (q + q) r) M := AddMonoidHom.prodMap signedExponentHom signedExponentHom

theorem ex_apply (e : DiamondLaurentExponent (PlaceRankIndex q (2 * r)) M) : ex e = (signedExponent e.1, signedExponent e.2) := rfl

def rhoL (f : Tt →+* T₂) : LevelLaurentRing Tt q (2 * r) M →+* LevelLaurentRing T₂ (q + q) r M :=
  AddMonoidAlgebra.liftNCRingHom (k := Tt) (G := DiamondLaurentExponent (PlaceRankIndex q (2 * r)) M) ((algebraMap T₂ (LevelLaurentRing T₂ (q + q) r M)).comp f)
    ((AddMonoidAlgebra.of T₂ (DiamondLaurentExponent (PlaceRankIndex (q + q) r) M)).comp (AddMonoidHom.toMultiplicative ex)) fun _ _ => Commute.all _ _

theorem leviLaurentHom_single (f : Tt →+* T₂) (e : DiamondLaurentExponent (PlaceRankIndex q (2 * r)) M) (c : Tt) :
    rhoL f (AddMonoidAlgebra.single e c : DiamondLaurentAlgebra Tt (PlaceRankIndex q (2 * r)) M) =
      (AddMonoidAlgebra.single (ex e) (f c) : DiamondLaurentAlgebra T₂ (PlaceRankIndex (q + q) r) M) := by
  show AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single e c) = _
  rw [AddMonoidAlgebra.liftNC_single]
  show (AddMonoidAlgebra.single 0 (f c) : DiamondLaurentAlgebra T₂ (PlaceRankIndex (q + q) r) M) * AddMonoidAlgebra.single (ex e) 1 = _
  have h := AddMonoidAlgebra.single_mul_single (R := T₂) (M := DiamondLaurentExponent (PlaceRankIndex (q + q) r) M) (0 : DiamondLaurentExponent (PlaceRankIndex (q + q) r) M) (ex e) (f c) 1
  rw [zero_add, mul_one] at h
  exact h

theorem leviLaurentHom_algebraMap (f : Tt →+* T₂) (c : Tt) :
    rhoL (q := q) (r := r) (M := M) f (algebraMap Tt _ c) = algebraMap T₂ _ (f c) := by
  show rhoL f (AddMonoidAlgebra.single 0 c : DiamondLaurentAlgebra Tt (PlaceRankIndex q (2 * r)) M) = (AddMonoidAlgebra.single 0 (f c) : DiamondLaurentAlgebra T₂ (PlaceRankIndex (q + q) r) M)
  rw [leviLaurentHom_single, map_zero]

theorem ex_eqv (w₂ : NormFunctor.WQ (q + q) r) (e : DiamondLaurentExponent (PlaceRankIndex q (2 * r)) M) :
    ex (exponentPermEquiv (NormFunctor.WQ q (2 * r)) (weylElementOfPair w₂) e) = exponentPermEquiv (NormFunctor.WQ (q + q) r) w₂ (ex e) :=
  Prod.ext (signedExponent_perm w₂ e.1) (signedExponent_perm w₂ e.2)

theorem groupAlgebra_induction_on_single {T : Type} [CommRing T] {q m : ℕ} {P : LevelLaurentRing T q m M → Prop} (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (e : DiamondLaurentExponent (PlaceRankIndex q m) M) (c : T), P (AddMonoidAlgebra.single e c)) (x : LevelLaurentRing T q m M) : P x :=
  AddMonoidAlgebra.induction_linear (motive := P) x h0 hadd hs

theorem leviLaurentHom_smul (f : Tt →+* T₂) (w₂ : NormFunctor.WQ (q + q) r) (x : LevelLaurentRing Tt q (2 * r) M) :
    rhoL f (weylElementOfPair w₂ • x) = w₂ • rhoL f x := by
  refine groupAlgebra_induction_on_single (P := fun x => rhoL f (weylElementOfPair w₂ • x) = w₂ • rhoL f x) ?_ (fun a b ha hb => ?_) (fun e c => ?_) x
  · rw [smul_zero, map_zero, smul_zero]
  · rw [smul_add, map_add, ha, hb, map_add, smul_add]
  · show rhoL f (AddMonoidAlgebra.domCongr Tt Tt (exponentPermEquiv (NormFunctor.WQ q (2 * r)) (weylElementOfPair w₂)) (AddMonoidAlgebra.single e c)) =
      AddMonoidAlgebra.domCongr T₂ T₂ (exponentPermEquiv (NormFunctor.WQ (q + q) r) w₂) (rhoL f (AddMonoidAlgebra.single e c : DiamondLaurentAlgebra Tt (PlaceRankIndex q (2 * r)) M))
    rw [AddMonoidAlgebra.domCongr_single, leviLaurentHom_single, leviLaurentHom_single, AddMonoidAlgebra.domCongr_single, ex_eqv]
end ring

end LaurentRingInduction
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RingMapOnGenerators
open PermutationSignFactor LaurentRingInduction NormFunctor.DiamondLaurentRing

variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r))
  (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) {A : Type} [CommRing A] (J : Ideal A)

def cf (hκ : Λ₂.κ = Λ.κ) (n : ℕ) : A ⧸ J ^ Λ.κ n →+* A ⧸ J ^ Λ₂.κ n := Ideal.Quotient.factor (le_of_eq (by rw [hκ]))

def sel (n : ℕ) (w : Pl L) (a : ℕ) (b : Bool) : 𝒬₂.T J n :=
  if h : ∃ j, ix₂ n j = (w, a, b) then MvPolynomial.X h.choose else 1

def opT (n : ℕ) (i : 𝒬t.I n) : 𝒬₂.T J n :=
  ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
    (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal : 𝒬₂.T J n) ^ (a * (Rank.r - b)) * sel 𝒬₂ ix₂ J n (twistedPlaceIndex n i).1 a true *
      sel 𝒬₂ ix₂ J n (cP (twistedPlaceIndex n i).1) b false else 0

def fT (hκ : Λ₂.κ = Λ.κ) (n : ℕ) : 𝒬t.T J n →+* 𝒬₂.T J n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (cf J hκ n)) (opT 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J n)

def rho (hκ : Λ₂.κ = Λ.κ) (n : ℕ) : 𝒬t.R J n →+* 𝒬₂.R J n := rhoL (fT 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n)

theorem rho_o (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (a : A) : rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (𝒬t.o J n a) = 𝒬₂.o J n a := by
  simp only [GlobalLevelData.o, rho, RingHom.comp_apply]
  rw [leviLaurentHom_algebraMap]
  congr 1
  rw [fT, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, cf, Ideal.Quotient.factor_mk]

theorem laurentDeltaUnit_eq_single {T : Type} [CommRing T] {q m M : ℕ} (z : PlaceRankIndex q m) :
    ((laurentDeltaUnit T q m M z : LevelLaurentRing T q m M)) = (AddMonoidAlgebra.single (Pi.single z 1, 0) 1 : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
  unfold laurentDeltaUnit diamondLaurentDeltaUnit; show AddMonoidAlgebra.single _ _ = _; congr; exact Subsingleton.elim _ _

theorem laurentTUnit_eq_single {T : Type} [CommRing T] {q m M : ℕ} (z : PlaceRankIndex q m) :
    ((levelLaurentUnit T q m M z : LevelLaurentRing T q m M)) = (AddMonoidAlgebra.single (0, Pi.single z 1) 1 : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
  unfold levelLaurentUnit tUnit; show AddMonoidAlgebra.single _ _ = _; congr; exact Subsingleton.elim _ _

theorem rho_op (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (i : 𝒬t.I n) : rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (𝒬t.op J n i) =
    ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
      (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal : 𝒬₂.R J n) ^ (a * (Rank.r - b)) *
        algebraMap (𝒬₂.T J n) (𝒬₂.R J n) (sel 𝒬₂ ix₂ J n (twistedPlaceIndex n i).1 a true) *
        algebraMap (𝒬₂.T J n) (𝒬₂.R J n) (sel 𝒬₂ ix₂ J n (cP (twistedPlaceIndex n i).1) b false) else 0 := by
  simp only [GlobalLevelData.op, rho]
  rw [leviLaurentHom_algebraMap, fT, MvPolynomial.eval₂Hom_X', opT, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem isT_algebraMap_sel (n : ℕ) (w : Pl L) (a : ℕ) (b : Bool) (ha : 0 < a → ∃ j, ix₂ n j = (w, a, b)) :
    IsHeckeOperatorElement 𝒬₂ ix₂ J n w a b (algebraMap (𝒬₂.T J n) (𝒬₂.R J n) (sel 𝒬₂ ix₂ J n w a b)) := by
  unfold sel
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec, rfl⟩
  · left
    refine ⟨?_, map_one _⟩
    by_contra h0
    exact h (ha (Nat.pos_of_ne_zero h0))

theorem rho_del_false (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (𝒬t.δ J n (i, posB _ false a)) = 𝒬₂.δ J n (Fin.castAdd q i, a) := by
  rw [GlobalLevelData.δ, GlobalLevelData.δ, laurentDeltaUnit_eq_single, laurentDeltaUnit_eq_single, rho, leviLaurentHom_single, map_one, ex_apply, signedExponent_single_false]
  congr
  exact map_zero (signedExponentHom (q := q) (r := Rank.r) (G := ℤ))

theorem rho_t_false (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (𝒬t.t J n (i, posB _ false a)) = 𝒬₂.t J n (Fin.castAdd q i, a) := by
  rw [GlobalLevelData.t, GlobalLevelData.t, laurentTUnit_eq_single, laurentTUnit_eq_single, rho, leviLaurentHom_single, map_one, ex_apply, signedExponent_single_false]
  congr
  exact map_zero (signedExponentHom (q := q) (r := Rank.r) (G := ZMod (l ^ n)))

end RingMapOnGenerators
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RingMapOnInvariants
open PermutationSignFactor LaurentRingInduction RingMapOnGenerators NormFunctor.DiamondLaurentRing

variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r))
  (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) {A : Type} [CommRing A] (J : Ideal A)

theorem rho_del_true (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (𝒬t.δ J n (i, posB _ true a)) * 𝒬₂.δ J n (Fin.natAdd q i, a.rev) = 1 := by
  rw [GlobalLevelData.δ, GlobalLevelData.δ, laurentDeltaUnit_eq_single, laurentDeltaUnit_eq_single, rho, leviLaurentHom_single, map_one, ex_apply, signedExponent_single_true]
  have h0 : signedExponent (0 : PlaceRankIndex q (2 * Rank.r) → ℤ) = 0 := map_zero (signedExponentHom (q := q) (r := Rank.r) (G := ℤ))
  rw [h0]
  have h2 := AddMonoidAlgebra.single_mul_single (R := 𝒬₂.T J n) (M := DiamondLaurentExponent (PlaceRankIndex (q + q) Rank.r) (l ^ n))
    ((Pi.single (Fin.natAdd q i, a.rev) (-1), 0) : DiamondLaurentExponent (PlaceRankIndex (q + q) Rank.r) (l ^ n)) (Pi.single (Fin.natAdd q i, a.rev) 1, 0) 1 1
  rw [Prod.mk_add_mk, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero, mul_one, Prod.mk_zero_zero,
    ← AddMonoidAlgebra.one_def] at h2
  exact h2

theorem rho_t_true (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (𝒬t.t J n (i, posB _ true a)) * 𝒬₂.t J n (Fin.natAdd q i, a.rev) = 1 := by
  rw [GlobalLevelData.t, GlobalLevelData.t, laurentTUnit_eq_single, laurentTUnit_eq_single, rho, leviLaurentHom_single, map_one, ex_apply, signedExponent_single_true]
  have h0 : signedExponent (0 : PlaceRankIndex q (2 * Rank.r) → ZMod (l ^ n)) = 0 := map_zero (signedExponentHom (q := q) (r := Rank.r) (G := ZMod (l ^ n)))
  rw [h0]
  have h2 := AddMonoidAlgebra.single_mul_single (R := 𝒬₂.T J n) (M := DiamondLaurentExponent (PlaceRankIndex (q + q) Rank.r) (l ^ n))
    ((0, Pi.single (Fin.natAdd q i, a.rev) (-1)) : DiamondLaurentExponent (PlaceRankIndex (q + q) Rank.r) (l ^ n)) (0, Pi.single (Fin.natAdd q i, a.rev) 1) 1 1
  rw [Prod.mk_add_mk, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero, mul_one, Prod.mk_zero_zero,
    ← AddMonoidAlgebra.one_def] at h2
  exact h2

theorem rho_smul (hκ : Λ₂.κ = Λ.κ) (n : ℕ) (w₂ : NormFunctor.WQ (q + q) Rank.r) (x : 𝒬t.R J n) :
    rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (weylElementOfPair w₂ • x) = w₂ • rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n x :=
  leviLaurentHom_smul _ w₂ x

def leviInvariantsHom (hκ : Λ₂.κ = Λ.κ) (n : ℕ) : 𝒬t.WeylInvariantLevelRing J n →ₐ[A] 𝒬₂.WeylInvariantLevelRing J n :=
  { ((rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n).comp (InvariantRing.val _ _)).codRestrict (FixedPoints.subring (𝒬₂.R J n) (NormFunctor.WQ (q + q) Rank.r))
      (fun x w₂ => by
        show w₂ • rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (InvariantRing.val _ _ x) = rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n (InvariantRing.val _ _ x)
        rw [← rho_smul]
        congr 1
        exact (show ↥(FixedPoints.subring (𝒬t.R J n) (NormFunctor.WQ q (2 * Rank.r))) from x).2 (weylElementOfPair w₂)) with
    commutes' := fun a => Subtype.ext (rho_o 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n a) }

theorem isRho (hκ : Λ₂.κ = Λ.κ) (hix : ∀ n i, ∀ a ≤ Rank.r, 0 < a → (∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true)) ∧
    ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false)) : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J (rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ) where
  o := rho_o 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ
  op n i := ⟨fun a => algebraMap _ _ (sel 𝒬₂ ix₂ J n (twistedPlaceIndex n i).1 a true),
    fun b => algebraMap _ _ (sel 𝒬₂ ix₂ J n (cP (twistedPlaceIndex n i).1) b false),
    fun a ha => ⟨isT_algebraMap_sel 𝒬₂ ix₂ J n _ a true fun h => (hix n i a ha h).1,
      isT_algebraMap_sel 𝒬₂ ix₂ J n _ a false fun h => (hix n i a ha h).2⟩, rho_op 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n i⟩
  fst n i a := ⟨rho_del_false 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n i a, rho_t_false 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n i a⟩
  snd n i a := ⟨rho_del_true 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n i a, rho_t_true 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ n i a⟩

theorem isRhoW (hκ : Λ₂.κ = Λ.κ) : IsRhoW 𝒬t 𝒬₂ J (rho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ) (leviInvariantsHom 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J hκ) :=
  fun _ _ => rfl

end RingMapOnInvariants
end Classicality
end
end
