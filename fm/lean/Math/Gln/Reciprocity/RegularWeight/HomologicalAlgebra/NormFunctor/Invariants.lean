import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Mathlib.Algebra.Module.Torsion.Basic
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TameSums
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev)
open scoped Classical

noncomputable section
namespace NormFunctor.InvariantFunctionsHeckeSums

section gen
variable {T G N : Type} [CommRing T] [Group G] [AddCommGroup N] [Module T N] (ρ : Representation T G N)

theorem mem_fixS_iff {J : Subgroup G} {x : N} : x ∈ fixedVectors₂ ρ J ↔ ∀ g ∈ J, ρ g x = x := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
end gen

section lev
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {T Y : Type} [CommRing T] [AddCommGroup Y] [Module T Y]

theorem j_mem_lev {J : Subgroup (GQ w m)} (hJ : J ≤ MaximalCompactAtQ w m) {g : GQ w m} (hg : g ∈ J) : D.j g ∈ D.lev J := by
  refine Subgroup.mem_inf.2 ⟨D.jK g (hJ hg), ?_⟩
  rw [Subgroup.mem_comap, D.pj]
  exact hg

theorem rho_val (g : GQ w m) (f : kernelInvariantFunctions D Z T Y) (z : Z) : (kernelInvariantFunctionsRep D Z T Y g f).1 z = f.1 ((D.j g)⁻¹ • z) := rfl

theorem mem_fix_iff {J : Subgroup (GQ w m)} (hJ : J ≤ MaximalCompactAtQ w m) (f : kernelInvariantFunctions D Z T Y) :
    f ∈ fixedVectors₂ (kernelInvariantFunctionsRep D Z T Y) J ↔ ∀ k ∈ D.lev J, ∀ z, f.1 (k • z) = f.1 z := by
  rw [mem_fixS_iff]
  constructor
  · intro h k hk z
    obtain ⟨hkK, hkJ⟩ := Subgroup.mem_inf.1 hk
    rw [Subgroup.mem_comap] at hkJ
    set g := D.p k
    have hk' : k * (D.j g)⁻¹ ∈ K := K.mul_mem hkK (K.inv_mem (D.jK g (hJ hkJ)))
    have hp' : D.p (k * (D.j g)⁻¹) = 1 := by rw [map_mul, map_inv, D.pj, mul_inv_cancel]
    have e1 : k • z = (k * (D.j g)⁻¹) • (D.j g • z) := by rw [mul_smul, inv_smul_smul]
    rw [e1, f.2 _ hk' hp' _]
    have e2 := congrArg (fun f' : kernelInvariantFunctions D Z T Y => f'.1 z) (h g⁻¹ (inv_mem hkJ))
    simp only [rho_val, map_inv, inv_inv] at e2
    exact e2
  · intro h g hg
    apply Subtype.ext
    funext z
    exact h _ (inv_mem (j_mem_lev D hJ hg)) z

theorem mem_kernelInvariantFunctions_of_invariant {J : Subgroup (GQ w m)} (f : Z → Y) (hf : ∀ k ∈ D.lev J, ∀ z, f (k • z) = f z) :
    f ∈ kernelInvariantFunctions D Z T Y := fun k hk hp z =>
  hf k (Subgroup.mem_inf.2 ⟨hk, by rw [Subgroup.mem_comap, hp]; exact J.one_mem⟩) z

def evL (J : Subgroup (GQ w m)) (hJ : J ≤ MaximalCompactAtQ w m) : fixedVectors₂ (kernelInvariantFunctionsRep D Z T Y) J ≃+ fnLev D Z J Y where
  toFun v := ⟨v.1.1, (mem_fix_iff D Z hJ v.1).1 v.2⟩
  invFun f := ⟨⟨f.1, mem_kernelInvariantFunctions_of_invariant D Z (J := J) f.1 f.2⟩, (mem_fix_iff D Z hJ _).2 f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem evL_val (J : Subgroup (GQ w m)) (hJ : J ≤ MaximalCompactAtQ w m) (v : fixedVectors₂ (kernelInvariantFunctionsRep D Z T Y) J) (z : Z) :
    (evL D Z J hJ v).1 z = (v : kernelInvariantFunctions D Z T Y).1 z := rfl

theorem capOf {G : Type} [Group G] {J : Subgroup G} {g z : G} {o1 o2 : J} (h1 : z⁻¹ * ((o1 : G) * g) ∈ J)
    (h2 : z⁻¹ * ((o2 : G) * g) ∈ J) : o1⁻¹ * o2 ∈ TameTaylorWilesSystems.cap J J g := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  refine ⟨(z⁻¹ * ((o1 : G) * g))⁻¹ * (z⁻¹ * ((o2 : G) * g)), mul_mem (inv_mem h1) h2, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem hkG_kernelInvariantFunctionsRep_eq_sum (J : Subgroup (GQ w m)) (g : GQ w m) (Ys : Multiset ℋ) (hD : D.IsDoubleCosetList J g Ys)
    (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) (f : kernelInvariantFunctions D Z T Y) (hf : f ∈ fixedVectors₂ (kernelInvariantFunctionsRep D Z T Y) J) (z : Z) :
    (hkG (kernelInvariantFunctionsRep D Z T Y) J J g f).1 z = (Ys.map fun h => f.1 (h⁻¹ • z)).sum := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  rw [mem_fixS_iff] at hf
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J g, ∃ y, y ∈ Z' ∧ y⁻¹ * (((c.out : J) : GQ w m) * g) ∈ J :=
    fun c => (h2 _ c.out.2).exists
  rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum, hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Submodule.coe_sum, Finset.sum_apply]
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
    show f.1 ((D.j (((c.out : J) : GQ w m) * g))⁻¹ • z) = f.1 ((D.j (hex c).choose)⁻¹ • z)
    generalize (hex c).choose = y at s ⊢
    generalize ((c.out : J) : GQ w m) * g = x at s ⊢
    have e : x = y * (y⁻¹ * x) := by group
    have e2 := congrArg (fun f' : kernelInvariantFunctions D Z T Y => f'.1 ((D.j y)⁻¹ • z)) (hf _ s)
    simp only [rho_val] at e2
    rw [e, map_mul, mul_inv_rev, mul_smul]
    exact e2
end lev

section hyp
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]

theorem hypZ {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (ρ : Representation T (GQ w m) N)
    (htw : ∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)) (hm : 0 < m) (hl : l.Prime) (hz : ((l ^ n : ℕ) : T) = 0) :
    NormFunctor.IwahoriPowerInvariants.IwahoriLevelHypotheses ρ (l ^ n) ϖ u := by
  have hpos : 0 < l ^ n := pow_pos hl.pos n
  have hnorm : ∀ i, (Ideal.absNorm (w i).asIdeal : T) = 1 := by
    intro i
    obtain ⟨k, hk⟩ := (htw i).dvd
    have hne : Ideal.absNorm (w i).asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (w i).ne_bot
    have e : Ideal.absNorm (w i).asIdeal = l ^ n * k + 1 := by omega
    rw [e, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add, Nat.cast_one]
  exact ⟨NormFunctor.hMany_holds F q w m (l ^ n) ϖ u T N ρ htw hm, NormFunctor.C.hExactM F q w m (l ^ n) ϖ u T N ρ htw hm,
    NormFunctor.hLevel_holds F q w m (l ^ n) ϖ u T N ρ htw hm, hz, hpos, hnorm⟩
end hyp

section nat
open NormFunctor.IwahoriPowerInvariants NormFunctor.GeometricSumUnitOperators NormFunctor.UnitOperatorAction NormFunctor.DiamondLaurentRing
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {T N N' : Type} [CommRing T] [AddCommGroup N] [Module T N] [AddCommGroup N'] [Module T N']
  {ρ : Representation T (GQ w m) N} {ρ' : Representation T (GQ w m) N'} {M : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ}
  (H : IwahoriLevelHypotheses ρ M ϖ u) (H' : IwahoriLevelHypotheses ρ' M ϖ u) (φ : N →ₗ[T] N') (hφ : ∀ h v, φ (ρ h v) = ρ' h (φ v))

include hφ in
theorem fix_map (J : Subgroup (GQ w m)) {v : N} (hv : v ∈ fixedVectors₂ ρ J) : φ v ∈ fixedVectors₂ ρ' J := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
  intro h hh
  rw [← hφ, hv h hh]

def iwahoriPowerFixedRestrict : IwahoriPowerFixed ρ M →ₗ[T] IwahoriPowerFixed ρ' M := φ.restrict fun v hv => fix_map φ hφ _ hv

theorem coe_iwahoriPowerFixedRestrict (x : IwahoriPowerFixed ρ M) : (iwahoriPowerFixedRestrict φ hφ x : N') = φ x := rfl

include hφ in
theorem hecke_natural (U V : Subgroup (GQ w m)) (g : GQ w m) [Finite (U ⧸ TameTaylorWilesSystems.cap U V g)] (v : N) :
    φ (hkG ρ U V g v) = hkG ρ' U V g (φ v) := by
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [hkG, hkG, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ => hφ _ _

include H in
theorem op_nat (g : GQ w m) (x : IwahoriPowerFixed ρ M) : iwahoriPowerFixedRestrict φ hφ (iwahoriPowerHeckeOp H g x) = iwahoriPowerHeckeOp H' g (iwahoriPowerFixedRestrict φ hφ x) := by
  have := (H.exact.1 (IwahoriPowerSubgroupPi w m M) (by simp) (IwahoriPowerSubgroupPi w m M) (by simp) g).1
  exact Subtype.ext (hecke_natural φ hφ _ _ g x)

theorem unit_nat (U : (Module.End T (IwahoriPowerFixed ρ M))ˣ) (U' : (Module.End T (IwahoriPowerFixed ρ' M))ˣ)
    (hU : ∀ x, iwahoriPowerFixedRestrict φ hφ ((U : Module.End T (IwahoriPowerFixed ρ M)) x) = (U' : Module.End T (IwahoriPowerFixed ρ' M)) (iwahoriPowerFixedRestrict φ hφ x)) (x) :
    iwahoriPowerFixedRestrict φ hφ (((U⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ) : Module.End T (IwahoriPowerFixed ρ M)) x) =
      ((U'⁻¹ : (Module.End T (IwahoriPowerFixed ρ' M))ˣ) : Module.End T (IwahoriPowerFixed ρ' M)) (iwahoriPowerFixedRestrict φ hφ x) := by
  have hinj : Function.Injective (U' : Module.End T (IwahoriPowerFixed ρ' M)) := fun y y' h => by
    have := congrArg (((U'⁻¹ : (Module.End T (IwahoriPowerFixed ρ' M))ˣ) : Module.End T (IwahoriPowerFixed ρ' M))) h
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, Module.End.one_apply] at this
  apply hinj
  rw [← hU, ← Module.End.mul_apply, ← Module.End.mul_apply, Units.mul_inv, Units.mul_inv, Module.End.one_apply,
    Module.End.one_apply]

include H in
theorem iwahoriPowerFixedRestrict_tEnd (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) :
    iwahoriPowerFixedRestrict φ hφ ((tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) x) = (tEnd H' z : Module.End T (IwahoriPowerFixed ρ' M)) (iwahoriPowerFixedRestrict φ hφ x) := by
  simp only [tEnd, Units.val_mul, Module.End.mul_apply]
  rw [uUnit_val, op_nat H H' φ hφ, unit_nat φ hφ _ _ (fun y => by rw [uUnit_val, uUnit_val]; exact op_nat H H' φ hφ _ y), uUnit_val]

include H in
theorem phi_nat (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (x : IwahoriPowerFixed ρ M) :
    iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H r x) = diamondLaurentAction H' r (iwahoriPowerFixedRestrict φ hφ x) := by
  haveI : NeZero M := ⟨H.posM.ne'⟩
  let S : Subalgebra T (DiamondLaurentAlgebra T (Fin q × Fin m) M) :=
    { carrier := {r | ∀ x, iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H r x) = diamondLaurentAction H' r (iwahoriPowerFixedRestrict φ hφ x)}
      mul_mem' := fun {r s} hr hs x => by
        show iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H (r * s) x) = diamondLaurentAction H' (r * s) (iwahoriPowerFixedRestrict φ hφ x)
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        exact (hr _).trans (congrArg _ (hs x))
      add_mem' := fun {r s} hr hs x => by
        show iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H (r + s) x) = diamondLaurentAction H' (r + s) (iwahoriPowerFixedRestrict φ hφ x)
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) (hr x) (hs x)
      algebraMap_mem' := fun c x => by
        show iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H (algebraMap T _ c) x) = diamondLaurentAction H' (algebraMap T _ c) (iwahoriPowerFixedRestrict φ hφ x)
        rw [phi_alg, phi_alg, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul] }
  have hS : S = ⊤ := NormFunctor.DiamondLaurentRing.sub_top S
    (fun z x => by
      show iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H _ x) = diamondLaurentAction H' _ (iwahoriPowerFixedRestrict φ hφ x)
      rw [phi_del, phi_del]; exact op_nat H H' φ hφ _ x)
    (fun z x => by
      show iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H _ x) = diamondLaurentAction H' _ (iwahoriPowerFixedRestrict φ hφ x)
      rw [phi_t, phi_t]; exact iwahoriPowerFixedRestrict_tEnd H H' φ hφ z x)
    (fun z x => by
      show iwahoriPowerFixedRestrict φ hφ (diamondLaurentAction H _ x) = diamondLaurentAction H' _ (iwahoriPowerFixedRestrict φ hφ x)
      rw [diamondLaurentAction_tUnit_inv, diamondLaurentAction_tUnit_inv]; exact unit_nat φ hφ _ _ (iwahoriPowerFixedRestrict_tEnd H H' φ hφ z) x)
  have : r ∈ S := hS ▸ Algebra.mem_top
  exact this x
end nat
end NormFunctor.InvariantFunctionsHeckeSums
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open scoped Classical

noncomputable section
namespace NormFunctor.TameFreeAction

section chi
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i))
include hT

theorem chiQ_one : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (1 : GQ w m) = 0 := by
  funext z
  exact congrFun (NormFunctor.IwahoriCosetClasses.diagonalExponents_one (hT z.1)) z.2

theorem chiQ_pow {g : GQ w m} (hg : g ∈ IwQ w m) (k : ℕ) : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (g ^ k) = k • NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g := by
  induction k with
  | zero => rw [pow_zero, chiQ_one hT, zero_smul]
  | succ k ih => rw [pow_succ, NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT ((IwQ w m).pow_mem hg k) hg, ih, succ_nsmul]

theorem chiQ_list_prod (L : List (GQ w m)) (hL : ∀ x ∈ L, x ∈ IwQ w m) :
    NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u L.prod = (L.map (NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u)).sum := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.sum_nil, chiQ_one hT]
  | cons a L ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons, NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT (hL a List.mem_cons_self)
      (Subgroup.list_prod_mem _ fun x hx => hL x (List.mem_cons_of_mem _ hx)), ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]

theorem diamondElementPi_mem_IwQ (z : Fin q × Fin m) : diamondElementPi u z ∈ IwQ w m := NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi (fun i => (hT i).unit) z

omit hT in
def dE (u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (e : Fin q × Fin m → ZMod M) : GQ w m :=
  ((Finset.univ : Finset (Fin q × Fin m)).toList.map fun z => diamondElementPi u z ^ (e z).val).prod

theorem diamondElement_mem₂ (e : Fin q × Fin m → ZMod M) : dE (M := M) u e ∈ IwQ w m :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact (IwQ w m).pow_mem (diamondElementPi_mem_IwQ hT z) _

theorem cosetCharacter_diamondElement (e : Fin q × Fin m → ZMod M) : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (dE u e) = e := by
  rw [dE, chiQ_list_prod hT _ fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact (IwQ w m).pow_mem (diamondElementPi_mem_IwQ hT z) _]
  rw [List.map_map, Finset.sum_map_toList]
  simp_rw [Function.comp_def, chiQ_pow hT (diamondElementPi_mem_IwQ hT _), NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi hT]
  funext y
  have : NeZero M := ⟨(NormFunctor.IwahoriCosetClasses.pos_of (hT y.1)).ne'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single y (fun b _ hb => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero])
    (fun h => absurd (Finset.mem_univ y) h)]
  rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

omit hT in
theorem iwahoriPowerSubgroupPi_le_iwQ : IwahoriPowerSubgroupPi w m M ≤ IwQ w m := fun g hg =>
  (Subgroup.mem_pi _).2 fun i _ => NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori ((Subgroup.mem_pi _).1 hg i (Set.mem_univ _))

omit hT in
theorem IwQ_le_maximalCompactAtQ : IwQ w m ≤ MaximalCompactAtQ w m := fun g hg =>
  (Subgroup.mem_pi _).2 fun i _ => NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ ((Subgroup.mem_pi _).1 hg i (Set.mem_univ _))
end chi

theorem zmod_cancel {l n e : ℕ} [Fact l.Prime] (he : e.Coprime l) {x : ZMod (l ^ n)} (hx : e • x = 0) : x = 0 := by
  have hu : IsUnit ((e : ℕ) : ZMod (l ^ n)) := (ZMod.unitOfCoprime e (Nat.Coprime.pow_right n he)).isUnit
  rw [nsmul_eq_mul] at hx
  exact (hu.mul_right_eq_zero).1 hx

section frd
variable {ℋ Z : Type} [Group ℋ] [MulAction ℋ Z] {E : Type} [AddCommGroup E]

structure IsFreeActionModKernel (Z : Type) [MulAction ℋ Z] (B G : Subgroup ℋ) (χ : ℋ → E) (g : E → ℋ) : Prop where
  le : G ≤ B
  mul : ∀ a ∈ B, ∀ b ∈ B, χ (a * b) = χ a + χ b
  ker : ∀ b ∈ B, χ b = 0 → b ∈ G
  kerG : ∀ b ∈ G, χ b = 0
  sec : ∀ e, g e ∈ B
  secχ : ∀ e, χ (g e) = e
  free : ∀ b ∈ B, ∀ z : Z, b • z = z → χ b = 0

variable {B G : Subgroup ℋ} {χ : ℋ → E} {g : E → ℋ} (h : IsFreeActionModKernel Z B G χ g)
include h

theorem IsFreeActionModKernel.one : χ 1 = 0 := by
  have := h.mul 1 B.one_mem 1 B.one_mem
  rw [mul_one] at this
  exact (add_eq_left.1 this.symm)

theorem IsFreeActionModKernel.inv {b : ℋ} (hb : b ∈ B) : χ b⁻¹ = -χ b := by
  have := h.mul b hb b⁻¹ (B.inv_mem hb)
  rw [mul_inv_cancel, h.one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem IsFreeActionModKernel.shift {Y : Type} {f : Z → Y} (hf : ∀ k ∈ G, ∀ z, f (k • z) = f z) {a b : ℋ} (ha : a ∈ B) (hb : b ∈ B)
    (hab : χ a = χ b) (z : Z) : f (a • z) = f (b • z) := by
  have hk : a * b⁻¹ ∈ G := h.ker _ (B.mul_mem ha (B.inv_mem hb)) (by
    rw [h.mul _ ha _ (B.inv_mem hb), h.inv hb, hab, add_neg_cancel])
  rw [← hf _ hk (b • z), smul_smul, inv_mul_cancel_right]

omit h in
theorem orb_ex (B : Subgroup ℋ) (z : Z) : ∃ b : B, (b : ℋ) • (Quotient.mk (MulAction.orbitRel B Z) z).out = z := by
  obtain ⟨b, hb⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel B Z) z)
  refine ⟨b⁻¹, ?_⟩
  have hb' : (b : ℋ) • z = (Quotient.mk (MulAction.orbitRel B Z) z).out := hb
  rw [← hb', Subgroup.coe_inv, inv_smul_smul]

omit h in
def pos (Z : Type) [MulAction ℋ Z] (B : Subgroup ℋ) (χ : ℋ → E) (z : Z) : E :=
  χ ((Classical.choose (orb_ex (Z := Z) B z) : B) : ℋ)

omit h in
theorem pos_spec (z : Z) : ∃ c ∈ B, c • (Quotient.mk (MulAction.orbitRel B Z) z).out = z ∧ χ c = pos Z B χ z :=
  ⟨_, (Classical.choose (orb_ex (Z := Z) B z)).2, Classical.choose_spec (orb_ex (Z := Z) B z), rfl⟩

theorem pos_eq {z : Z} {c : ℋ} (hc : c ∈ B) (e : c • (Quotient.mk (MulAction.orbitRel B Z) z).out = z) :
    pos Z B χ z = χ c := by
  obtain ⟨c', hc', e', hχ⟩ := pos_spec (B := B) (χ := χ) z
  rw [← hχ]
  have hfix : (c⁻¹ * c') • (Quotient.mk (MulAction.orbitRel B Z) z).out = (Quotient.mk (MulAction.orbitRel B Z) z).out := by
    rw [mul_smul, e', inv_smul_eq_iff]; exact e.symm
  have := h.free _ (B.mul_mem (B.inv_mem hc) hc') _ hfix
  rw [h.mul _ (B.inv_mem hc) _ hc', h.inv hc] at this
  rw [← sub_eq_zero, ← this]; abel

theorem pos_smul {b : ℋ} (hb : b ∈ B) (z : Z) : pos Z B χ (b • z) = χ b + pos Z B χ z := by
  obtain ⟨c, hc, e, hχ⟩ := pos_spec (B := B) (χ := χ) z
  have hq : (Quotient.mk (MulAction.orbitRel B Z) (b • z)) = Quotient.mk (MulAction.orbitRel B Z) z :=
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨b, hb⟩, rfl⟩)
  rw [pos_eq h (c := b * c) (B.mul_mem hb hc) (by rw [hq, mul_smul, e]), h.mul _ hb _ hc, hχ]

theorem pos_out (o : Quotient (MulAction.orbitRel B Z)) : pos Z B χ o.out = 0 := by
  rw [pos_eq h (c := 1) B.one_mem (by rw [one_smul, Quotient.out_eq]), h.one]

def orbitProductFunctionEquiv {Y : Type} [AddCommGroup Y] (S : AddSubgroup (Z → Y))
    (hS : ∀ f : Z → Y, f ∈ S ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z) :
    S ≃+ (Quotient (MulAction.orbitRel B Z) × E → Y) where
  toFun f p := f.1 (g p.2 • p.1.out)
  invFun F := ⟨fun z => F (Quotient.mk (MulAction.orbitRel B Z) z, pos Z B χ z), (hS _).2 fun k hk z => by
      show F (Quotient.mk (MulAction.orbitRel B Z) (k • z), pos Z B χ (k • z)) =
        F (Quotient.mk (MulAction.orbitRel B Z) z, pos Z B χ z)
      rw [pos_smul h (h.le hk), h.kerG k hk, zero_add,
        Quotient.sound (s := MulAction.orbitRel B Z) (a := k • z) (b := z) (MulAction.orbitRel_apply.2 ⟨⟨k, h.le hk⟩, rfl⟩)]⟩
  left_inv f := by
    apply Subtype.ext; funext z
    obtain ⟨c, hc, e, hχ⟩ := pos_spec (B := B) (χ := χ) z
    show f.1 (g (pos Z B χ z) • (Quotient.mk (MulAction.orbitRel B Z) z).out) = f.1 z
    conv_rhs => rw [← e]
    exact h.shift ((hS _).1 f.2) (h.sec _) hc (by rw [h.secχ, hχ]) _
  right_inv F := by
    funext ⟨o, e⟩
    show F (Quotient.mk (MulAction.orbitRel B Z) (g e • o.out), pos Z B χ (g e • o.out)) = F (o, e)
    rw [pos_smul h (h.sec e), pos_out h, add_zero, h.secχ,
      Quotient.sound (s := MulAction.orbitRel B Z) (a := g e • o.out) (b := o.out)
        (MulAction.orbitRel_apply.2 ⟨⟨g e, h.sec e⟩, rfl⟩), Quotient.out_eq]
  map_add' _ _ := rfl

theorem orbitProductFunctionEquiv_apply {Y : Type} [AddCommGroup Y] (S : AddSubgroup (Z → Y))
    (hS : ∀ f : Z → Y, f ∈ S ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z) (f : S) (o : Quotient (MulAction.orbitRel B Z)) (e : E) :
    orbitProductFunctionEquiv h S hS f (o, e) = f.1 (g e • o.out) := rfl

theorem orbitProductFunctionEquiv_symm_apply {Y : Type} [AddCommGroup Y] (S : AddSubgroup (Z → Y))
    (hS : ∀ f : Z → Y, f ∈ S ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z) (F : Quotient (MulAction.orbitRel B Z) × E → Y) (z : Z) :
    ((orbitProductFunctionEquiv h S hS).symm F).1 z = F (Quotient.mk (MulAction.orbitRel B Z) z, pos Z B χ z) := rfl

theorem orbitProductFunctionEquiv_translate {Y : Type} [AddCommGroup Y] (S : AddSubgroup (Z → Y))
    (hS : ∀ f : Z → Y, f ∈ S ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z) {d : ℋ} (hd : d ∈ B) (f f' : S)
    (hf : ∀ z, f'.1 z = f.1 (d⁻¹ • z)) (o : Quotient (MulAction.orbitRel B Z)) (e : E) :
    orbitProductFunctionEquiv h S hS f' (o, e) = orbitProductFunctionEquiv h S hS f (o, e - χ d) := by
  rw [orbitProductFunctionEquiv_apply, orbitProductFunctionEquiv_apply, hf, smul_smul]
  exact h.shift ((hS _).1 f.2) (B.mul_mem (B.inv_mem hd) (h.sec e)) (h.sec _)
    (by rw [h.mul _ (B.inv_mem hd) _ (h.sec e), h.inv hd, h.secχ, h.secχ]; abel) _
end frd

section tame
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K)

theorem j_mem_B {h : GQ w m} (hh : h ∈ IwQ w m) : D.j h ∈ D.lev (IwQ w m) :=
  NormFunctor.InvariantFunctionsHeckeSums.j_mem_lev D IwQ_le_maximalCompactAtQ hh

theorem freeActionData_of_tame {l n : ℕ} [Fact l.Prime] {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hT : ∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i))
    (Z : Type) [MulAction ℋ Z] (hJetGapDef3 : HasTameStabilizers D Z l) :
    IsFreeActionModKernel Z (D.lev (IwQ w m)) (D.lev (IwahoriPowerSubgroupPi w m (l ^ n))) (fun h => NormFunctor.IwahoriCosetClasses.diagonalExponentsPi (l ^ n) u (D.p h))
      (fun e => D.j (dE u e)) := by
  refine ⟨fun b hb => ⟨hb.1, iwahoriPowerSubgroupPi_le_iwQ hb.2⟩, fun a ha b hb => ?_, fun b hb hχ => ⟨hb.1, ?_⟩,
    fun b hb => ?_, fun e => j_mem_B D (diamondElement_mem₂ hT e), fun e => ?_, fun b hb z hz => ?_⟩
  · simp only [map_mul]
    exact NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT ha.2 hb.2
  · exact (NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT hb.2).2 hχ
  · exact (NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT (iwahoriPowerSubgroupPi_le_iwQ hb.2)).1 hb.2
  · simp only [D.pj]
    exact cosetCharacter_diamondElement hT e
  · have hk : D.p b ∈ MaximalCompactAtQ w m := D.pK b hb.1
    have hx : D.j (D.p b) * b⁻¹ ∈ D.lev ⊥ := by
      refine ⟨K.mul_mem (D.jK _ hk) (K.inv_mem hb.1), ?_⟩
      show D.p _ ∈ (⊥ : Subgroup _)
      rw [map_mul, map_inv, D.pj, mul_inv_cancel]
      exact Subgroup.one_mem _
    obtain ⟨e, he, hP⟩ := hJetGapDef3 z _ hk _ hx (by rw [mul_smul, inv_smul_eq_iff.2 hz.symm])
    have hK : D.p b ^ e ∈ IwahoriPowerSubgroupPi w m (l ^ n) :=
      (Subgroup.mem_pi _).2 fun i _ => NormFunctor.FixedSubmoduleDiagonalResidue.mem_iwahoriPowerSubgroup_of_sub_one fun a c => by
        have := hP i a c
        rwa [Matrix.sub_apply]
    have h0 := (NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT ((IwQ _ m).pow_mem hb.2 e)).1 hK
    rw [chiQ_pow hT hb.2] at h0
    funext y
    exact zmod_cancel he (congrFun h0 y)
end tame
end NormFunctor.TameFreeAction
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev)
open scoped Classical

noncomputable section
namespace NormFunctor.LevelFunctorShortExact

section setup
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A)

structure Gd (m : ℕ) (tr : Ideal A) (l n : ℕ) (ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) : Prop where
  hl : l.Prime
  htw : ∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)
  hm : 0 < m
  hlt : (l : A) ^ n ∈ tr

abbrev CoefficientQuotient (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : Type := X.X ⧸ (tr • ⊤ : Submodule A X.X)

abbrev rX (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : Representation (A ⧸ tr) (GQ w m) (kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)) :=
  kernelInvariantFunctionsRep D Z (A ⧸ tr) (CoefficientQuotient tr X)

theorem qsmul {X : ChangeOfWeight.FiniteCoefficientModule A Unit} (a : A) (y : CoefficientQuotient tr X) : (Ideal.Quotient.mk tr a) • y = a • y := by
  induction y using Submodule.Quotient.induction_on with | _ y => rfl

theorem hzero {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u) : ((l ^ n : ℕ) : A ⧸ tr) = 0 := by
  rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk tr), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact hg.hlt

theorem hypL_rX {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u) (X : ChangeOfWeight.FiniteCoefficientModule A Unit) :
    NormFunctor.IwahoriPowerInvariants.IwahoriLevelHypotheses (rX D Z tr X) (l ^ n) ϖ u :=
  NormFunctor.InvariantFunctionsHeckeSums.hypZ _ hg.htw hg.hm hg.hl (hzero tr hg)

variable {X Y : ChangeOfWeight.FiniteCoefficientModule A Unit}

def yq (f : X.X →ₗ[A] Y.X) : CoefficientQuotient tr X →ₗ[A] CoefficientQuotient tr Y :=
  Submodule.mapQ _ _ f (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)

theorem yq_quotient_mk (f : X.X →ₗ[A] Y.X) (x : X.X) : yq tr f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

theorem yq_map_quotient_smul (f : X.X →ₗ[A] Y.X) (c : A ⧸ tr) (y : CoefficientQuotient tr X) : yq tr f (c • y) = c • yq tr f y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [qsmul, qsmul, map_smul]

def quotientFunctionMap (f : X.X →ₗ[A] Y.X) : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X) →ₗ[A ⧸ tr] kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y) where
  toFun v := ⟨fun z => yq tr f (v.1 z), fun k hk hp z => by simp only [v.2 k hk hp z]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' c v := Subtype.ext (funext fun z => yq_map_quotient_smul tr f c (v.1 z))

theorem quotientFunctionMap_val (f : X.X →ₗ[A] Y.X) (v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)) (z : Z) :
    (quotientFunctionMap D Z tr f v).1 z = yq tr f (v.1 z) := rfl

theorem quotientFunctionMap_rX (f : X.X →ₗ[A] Y.X) (h : GQ w m) (v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)) :
    quotientFunctionMap D Z tr f (rX D Z tr X h v) = rX D Z tr Y h (quotientFunctionMap D Z tr f v) := rfl

def fixedVectorsQuotientMap (J : Subgroup (GQ w m)) (f : X.X →ₗ[A] Y.X) : fixedVectors₂ (rX D Z tr X) J →ₗ[A ⧸ tr] fixedVectors₂ (rX D Z tr Y) J :=
  (quotientFunctionMap D Z tr f).restrict fun _ hv => NormFunctor.InvariantFunctionsHeckeSums.fix_map (quotientFunctionMap D Z tr f) (quotientFunctionMap_rX D Z tr f) J hv

theorem fixedVectorsQuotientMap_val (J : Subgroup (GQ w m)) (f : X.X →ₗ[A] Y.X) (v : fixedVectors₂ (rX D Z tr X) J) (z : Z) :
    ((fixedVectorsQuotientMap D Z tr J f v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y))).1 z = yq tr f ((v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)).1 z) := rfl

theorem fix_ext {J : Subgroup (GQ w m)} {v v' : fixedVectors₂ (rX D Z tr X) J}
    (h : ∀ z, (v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)).1 z = (v' : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)).1 z) : v = v' :=
  Subtype.ext (Subtype.ext (funext h))

theorem yq_comp_apply {W : ChangeOfWeight.FiniteCoefficientModule A Unit} (f : X.X →ₗ[A] Y.X) (g : Y.X →ₗ[A] W.X) (y : CoefficientQuotient tr X) :
    yq tr (g.comp f) y = yq tr g (yq tr f y) := by
  induction y using Submodule.Quotient.induction_on with | _ y => rfl

theorem yq_smul_id (x : A) (y : CoefficientQuotient tr X) : yq tr (x • LinearMap.id) y = x • y := by
  induction y using Submodule.Quotient.induction_on with | _ y => rfl

theorem yq_add_apply (f g : X.X →ₗ[A] Y.X) (y : CoefficientQuotient tr X) : yq tr (f + g) y = yq tr f y + yq tr g y := by
  induction y using Submodule.Quotient.induction_on with | _ y => rfl

theorem kill_bot {V : Type} [AddCommGroup V] [Module A V] (h : ∀ x ∈ tr, ∀ v : V, x • v = 0) :
    (tr • ⊤ : Submodule A V) = ⊥ :=
  eq_bot_iff.2 (Submodule.smul_le.2 fun r hr n _ => by rw [Submodule.mem_bot]; exact h r hr n)

theorem yq_injective {f : X.X →ₗ[A] Y.X} (hf : Function.Injective f) (hY : ∀ x ∈ tr, ∀ v : Y.X, x • v = 0) :
    Function.Injective (yq tr f) := by
  intro a b e
  induction a using Submodule.Quotient.induction_on with | _ a =>
  induction b using Submodule.Quotient.induction_on with | _ b =>
  rw [yq_quotient_mk, yq_quotient_mk, Submodule.Quotient.eq, kill_bot tr hY, Submodule.mem_bot, ← map_sub] at e
  rw [sub_eq_zero.1 (hf (e.trans (map_zero f).symm))]

theorem yq_surjective {g : X.X →ₗ[A] Y.X} (hg : Function.Surjective g) : Function.Surjective (yq tr g) := by
  intro y
  induction y using Submodule.Quotient.induction_on with | _ y =>
  obtain ⟨x, rfl⟩ := hg y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem yq_yq_eq_zero_of_exact {W : ChangeOfWeight.FiniteCoefficientModule A Unit} {f : X.X →ₗ[A] Y.X} {g : Y.X →ₗ[A] W.X} (h : LinearMap.range f = LinearMap.ker g)
    (x : CoefficientQuotient tr X) : yq tr g (yq tr f x) = 0 := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  have : g (f x) = 0 := by
    have hx : f x ∈ LinearMap.ker g := h ▸ LinearMap.mem_range_self f x
    exact hx
  rw [yq_quotient_mk, yq_quotient_mk, this, Submodule.Quotient.mk_zero]

theorem exists_yq_eq_of_yq_eq_zero {W : ChangeOfWeight.FiniteCoefficientModule A Unit} {f : X.X →ₗ[A] Y.X} {g : Y.X →ₗ[A] W.X} (h : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) (hY : ∀ x ∈ tr, ∀ v : Y.X, x • v = 0) (y : CoefficientQuotient tr Y) (hy : yq tr g y = 0) :
    ∃ x, yq tr f x = y := by
  induction y using Submodule.Quotient.induction_on with | _ y =>
  have hW : ∀ x ∈ tr, ∀ v : W.X, x • v = 0 := fun x hx v => by
    obtain ⟨v, rfl⟩ := hg v
    rw [← map_smul, hY x hx v, map_zero]
  rw [yq_quotient_mk, Submodule.Quotient.mk_eq_zero, kill_bot tr hW, Submodule.mem_bot] at hy
  obtain ⟨x, hx⟩ : y ∈ LinearMap.range f := h ▸ hy
  exact ⟨Submodule.Quotient.mk x, by rw [yq_quotient_mk, hx]⟩

theorem fixedVectorsQuotientMap_comp {W : ChangeOfWeight.FiniteCoefficientModule A Unit} (J : Subgroup (GQ w m)) (f : X.X →ₗ[A] Y.X) (g : Y.X →ₗ[A] W.X)
    (v : fixedVectors₂ (rX D Z tr X) J) : fixedVectorsQuotientMap D Z tr J (g.comp f) v = fixedVectorsQuotientMap D Z tr J g (fixedVectorsQuotientMap D Z tr J f v) :=
  fix_ext D Z tr fun _ => yq_comp_apply tr f g _

theorem fixedVectorsQuotientMap_smul_id (J : Subgroup (GQ w m)) (x : A) (v : fixedVectors₂ (rX D Z tr X) J) :
    fixedVectorsQuotientMap D Z tr J (x • LinearMap.id) v = Ideal.Quotient.mk tr x • v :=
  fix_ext D Z tr fun z => (yq_smul_id tr x _).trans (qsmul tr x _).symm

theorem fixedVectorsQuotientMap_add (J : Subgroup (GQ w m)) (f g : X.X →ₗ[A] Y.X) (v : fixedVectors₂ (rX D Z tr X) J) :
    fixedVectorsQuotientMap D Z tr J (f + g) v = fixedVectorsQuotientMap D Z tr J f v + fixedVectorsQuotientMap D Z tr J g v :=
  fix_ext D Z tr fun _ => yq_add_apply tr f g _

theorem fixedVectorsQuotientMap_injective (J : Subgroup (GQ w m)) {f : X.X →ₗ[A] Y.X} (hf : Function.Injective (yq tr f)) :
    Function.Injective (fixedVectorsQuotientMap D Z tr J f) := fun v v' e =>
  fix_ext D Z tr fun z => hf (congrArg (fun t : fixedVectors₂ (rX D Z tr Y) J => (t : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y)).1 z) e)

theorem orb_rep (G : Subgroup ℋ) (z : Z) : ∃ k ∈ G, k • z = (Quotient.mk (MulAction.orbitRel G Z) z).out := by
  obtain ⟨b, hb⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G Z) z)
  exact ⟨b, b.2, hb⟩

theorem orb_smul (G : Subgroup ℋ) {k : ℋ} (hk : k ∈ G) (z : Z) :
    (Quotient.mk (MulAction.orbitRel G Z) (k • z)).out = (Quotient.mk (MulAction.orbitRel G Z) z).out := by
  rw [Quotient.sound (s := MulAction.orbitRel G Z) (a := k • z) (b := z) (MulAction.orbitRel_apply.2 ⟨⟨k, hk⟩, rfl⟩)]

theorem fixedVectorsQuotientMap_surjective (J : Subgroup (GQ w m)) (hJ : J ≤ MaximalCompactAtQ w m) {g : X.X →ₗ[A] Y.X} (hg : Function.Surjective (yq tr g)) :
    Function.Surjective (fixedVectorsQuotientMap D Z tr J g) := by
  intro v
  have hv := (NormFunctor.InvariantFunctionsHeckeSums.mem_fix_iff D Z hJ _).1 v.2
  let O : Z → Z := fun z => (Quotient.mk (MulAction.orbitRel (D.lev J) Z) z).out
  let Fn : Z → CoefficientQuotient tr X := fun z => (hg ((v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y)).1 (O z))).choose
  have hF : ∀ k ∈ D.lev J, ∀ z, Fn (k • z) = Fn z := fun k hk z => by
    simp only [Fn, O, orb_smul Z (D.lev J) hk z]
  refine ⟨(NormFunctor.InvariantFunctionsHeckeSums.evL D Z J hJ).symm ⟨Fn, hF⟩, fix_ext D Z tr fun z => ?_⟩
  rw [fixedVectorsQuotientMap_val]
  show yq tr g (Fn z) = _
  rw [(hg _).choose_spec]
  obtain ⟨k, hk, e⟩ := orb_rep Z (D.lev J) z
  show (v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y)).1 (O z) = _
  simp only [O]
  rw [← e, hv k hk z]

theorem fixedVectorsQuotientMap_exact {W : ChangeOfWeight.FiniteCoefficientModule A Unit} (J : Subgroup (GQ w m)) (hJ : J ≤ MaximalCompactAtQ w m) {f : X.X →ₗ[A] Y.X}
    {g : Y.X →ₗ[A] W.X} (hf : Function.Injective (yq tr f)) (hex : ∀ y, yq tr g y = 0 → ∃ x, yq tr f x = y)
    (v : fixedVectors₂ (rX D Z tr Y) J) (hv0 : fixedVectorsQuotientMap D Z tr J g v = 0) : ∃ x, fixedVectorsQuotientMap D Z tr J f x = v := by
  have hv := (NormFunctor.InvariantFunctionsHeckeSums.mem_fix_iff D Z hJ _).1 v.2
  have h0 : ∀ z, yq tr g ((v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y)).1 z) = 0 := fun z =>
    congrArg (fun t : fixedVectors₂ (rX D Z tr W) J => (t : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr W)).1 z) hv0
  let Fn : Z → CoefficientQuotient tr X := fun z => (hex _ (h0 z)).choose
  have hFn : ∀ z, yq tr f (Fn z) = (v : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr Y)).1 z := fun z => (hex _ (h0 z)).choose_spec
  have hF : ∀ k ∈ D.lev J, ∀ z, Fn (k • z) = Fn z := fun k hk z => hf (by rw [hFn, hFn, hv k hk z])
  exact ⟨(NormFunctor.InvariantFunctionsHeckeSums.evL D Z J hJ).symm ⟨Fn, hF⟩, fix_ext D Z tr fun z => hFn z⟩

theorem levM_shortExact {W : ChangeOfWeight.FiniteCoefficientModule A Unit} (J : Subgroup (GQ w m)) (hJ : J ≤ MaximalCompactAtQ w m) {f : X.X →ₗ[A] Y.X}
    {g : Y.X →ₗ[A] W.X} (hf : Function.Injective f) (hg : Function.Surjective g) (h : LinearMap.range f = LinearMap.ker g)
    (hY : ∀ x ∈ tr, ∀ v : Y.X, x • v = 0) :
    Function.Injective (fixedVectorsQuotientMap D Z tr J f) ∧ Function.Surjective (fixedVectorsQuotientMap D Z tr J g) ∧
      LinearMap.range (fixedVectorsQuotientMap D Z tr J f) = LinearMap.ker (fixedVectorsQuotientMap D Z tr J g) := by
  refine ⟨fixedVectorsQuotientMap_injective D Z tr J (yq_injective tr hf hY), fixedVectorsQuotientMap_surjective D Z tr J hJ (yq_surjective tr hg), ?_⟩
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← fixedVectorsQuotientMap_comp]
    exact fix_ext D Z tr fun z => by
      rw [fixedVectorsQuotientMap_val, yq_comp_apply]; exact yq_yq_eq_zero_of_exact tr h _
  · intro hv
    exact fixedVectorsQuotientMap_exact D Z tr J hJ (yq_injective tr hf hY) (exists_yq_eq_of_yq_eq_zero tr h hg hY) v hv
end setup
end NormFunctor.LevelFunctorShortExact
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev)
open NormFunctor.LevelFunctorShortExact
open scoped Classical

noncomputable section
namespace NormFunctor.DegreeZeroLevelComplexes

section cpx
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u)

abbrev M1 (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : Type := NormFunctor.DeepLevelModule.IwahoriPowerModule (hypL_rX D Z tr hg X)

instance (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : Module (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (M1 D Z tr hg X) :=
  inferInstanceAs (Module (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (A ⧸ tr) (Fin q × Fin m) (l ^ n)) (NormFunctor.DeepLevelModule.IwahoriPowerModule (hypL_rX D Z tr hg X)))

abbrev M0 (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : Type := fixedVectors₂ (rX D Z tr X) (MaximalCompactAtQ w m)

theorem iwahoriPowerSubgroupPi_pow_le_maximalCompactAtQ : IwahoriPowerSubgroupPi w m (l ^ n) ≤ MaximalCompactAtQ w m := NormFunctor.TameFreeAction.iwahoriPowerSubgroupPi_le_iwQ.trans NormFunctor.TameFreeAction.IwQ_le_maximalCompactAtQ

variable {X Y : ChangeOfWeight.FiniteCoefficientModule A Unit}

theorem smul_M1 (r : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (x : M1 D Z tr hg X) :
    r • x = NormFunctor.UnitOperatorAction.diamondLaurentAction (hypL_rX D Z tr hg X) r x := rfl

def m1 (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) : M1 D Z tr hg X →ₗ[Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)] M1 D Z tr hg Y where
  toFun x := fixedVectorsQuotientMap D Z tr (IwahoriPowerSubgroupPi w m (l ^ n)) f.1 x
  map_add' x y := map_add (fixedVectorsQuotientMap D Z tr (IwahoriPowerSubgroupPi w m (l ^ n)) f.1) x y
  map_smul' r x := by
    show fixedVectorsQuotientMap D Z tr (IwahoriPowerSubgroupPi w m (l ^ n)) f.1 (NormFunctor.UnitOperatorAction.diamondLaurentAction (hypL_rX D Z tr hg X) r x) =
      NormFunctor.UnitOperatorAction.diamondLaurentAction (hypL_rX D Z tr hg Y) r (fixedVectorsQuotientMap D Z tr (IwahoriPowerSubgroupPi w m (l ^ n)) f.1 x)
    exact NormFunctor.InvariantFunctionsHeckeSums.phi_nat (hypL_rX D Z tr hg X) (hypL_rX D Z tr hg Y) (quotientFunctionMap D Z tr f.1) (quotientFunctionMap_rX D Z tr f.1) r x

def val1 (x : M1 D Z tr hg X) (z : Z) : CoefficientQuotient tr X :=
  (NormFunctor.DeepLevelModule.iwahoriPowerModuleEquiv (hypL_rX D Z tr hg X) x : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X)).1 z

theorem m1_val (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (x : M1 D Z tr hg X) (z : Z) :
    val1 D Z tr hg (m1 D Z tr hg f x) z = yq tr f.1 (val1 D Z tr hg x z) := rfl

variable (X) in
def cX : ℕ → Type
  | 0 => M1 D Z tr hg X
  | _ + 1 => PUnit

variable (X) in
instance cAg : ∀ j, AddCommGroup (cX D Z tr hg X j)
  | 0 => inferInstanceAs (AddCommGroup (M1 D Z tr hg X))
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

variable (X) in
instance cMd : ∀ j, Module (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X j)
  | 0 => inferInstanceAs (Module (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (M1 D Z tr hg X))
  | _ + 1 => inferInstanceAs (Module (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) PUnit)

variable (X) in
def C1 : ChangeOfWeight.NonnegCochainComplex (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) where
  X := cX D Z tr hg X
  d _ := 0
  dd _ _ := rfl

variable (X) in
def dX : ℕ → Type
  | 0 => M0 D Z tr X
  | _ + 1 => PUnit

variable (X) in
instance dAg : ∀ j, AddCommGroup (dX D Z tr X j)
  | 0 => inferInstanceAs (AddCommGroup (M0 D Z tr X))
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

variable (X) in
instance dMd : ∀ j, Module (A ⧸ tr) (dX D Z tr X j)
  | 0 => inferInstanceAs (Module (A ⧸ tr) (M0 D Z tr X))
  | _ + 1 => inferInstanceAs (Module (A ⧸ tr) PUnit)

variable (X) in
def C0 : ChangeOfWeight.NonnegCochainComplex (A ⧸ tr) where
  X := dX D Z tr X
  d _ := 0
  dd _ _ := rfl

def degreeZeroChainMap (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) : ∀ j, cX D Z tr hg X j →ₗ[Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)] cX D Z tr hg Y j
  | 0 => m1 D Z tr hg f
  | _ + 1 => 0

def map1 (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) : ChangeOfWeight.NonnegCochainMap (C1 D Z tr hg X) (C1 D Z tr hg Y) where
  f := degreeZeroChainMap D Z tr hg f
  comm _ _ := rfl

def m0j (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) : ∀ j, dX D Z tr X j →ₗ[A ⧸ tr] dX D Z tr Y j
  | 0 => fixedVectorsQuotientMap D Z tr (MaximalCompactAtQ w m) f.1
  | _ + 1 => 0

def sphericalLevelCochainMap (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) : ChangeOfWeight.NonnegCochainMap (C0 D Z tr X) (C0 D Z tr Y) where
  f := m0j D Z tr f
  comm _ _ := rfl
end cpx
end NormFunctor.DegreeZeroLevelComplexes
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes
open scoped Classical

noncomputable section
namespace NormFunctor.WeylActionNaturality

section hk
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u)
  {X Y : ChangeOfWeight.FiniteCoefficientModule A Unit}

def eq1 (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : M1 D Z tr hg X ≃+ fnLev D Z (IwahoriPowerSubgroupPi w m (l ^ n)) (CoefficientQuotient tr X) :=
  NormFunctor.InvariantFunctionsHeckeSums.evL D Z (IwahoriPowerSubgroupPi w m (l ^ n)) (iwahoriPowerSubgroupPi_pow_le_maximalCompactAtQ (l := l) (n := n))

theorem eq1_val (v : M1 D Z tr hg X) (z : Z) : (eq1 D Z tr hg X v).1 z = val1 D Z tr hg v z := rfl

theorem val1_algebraMap_smul (c : A) (v : M1 D Z tr hg X) (z : Z) :
    val1 D Z tr hg (algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr c) • v) z =
      c • val1 D Z tr hg v z := by
  rw [smul_M1]
  have := NormFunctor.UnitOperatorAction.phi_alg (hypL_rX D Z tr hg X) (Ideal.Quotient.mk tr c)
  erw [this]
  exact qsmul tr c _

theorem val1_laurentDeltaUnit_smul (y : Fin q × Fin m) (v : M1 D Z tr hg X) (z : Z) :
    val1 D Z tr hg ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) z =
      val1 D Z tr hg v ((D.j (diamondElementPi u y))⁻¹ • z) := by
  rw [smul_M1]
  have := NormFunctor.UnitOperatorAction.phi_del (hypL_rX D Z tr hg X) y
  erw [this]
  have h2 := NormFunctor.IwahoriPowerInvariants.diamondOperator_apply (hypL_rX D Z tr hg X) y v
  exact congrArg (fun f : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X) => f.1 z) h2

theorem val_op (g : GQ w m) (v : M1 D Z tr hg X) (Ys : Multiset ℋ) (hD : D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) g Ys) (z : Z) :
    val1 D Z tr hg (NormFunctor.IwahoriPowerInvariants.iwahoriPowerHeckeOp (hypL_rX D Z tr hg X) g v) z = (Ys.map fun h => val1 D Z tr hg v (h⁻¹ • z)).sum := by
  have hfin := ((hypL_rX D Z tr hg X).exact.1 (IwahoriPowerSubgroupPi w m (l ^ n)) (by simp) (IwahoriPowerSubgroupPi w m (l ^ n)) (by simp) g).1
  have h1 := NormFunctor.IwahoriPowerInvariants.op_apply (hypL_rX D Z tr hg X) g v
  have h2 := congrArg (fun f : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X) => f.1 z) h1
  exact h2.trans (NormFunctor.InvariantFunctionsHeckeSums.hkG_kernelInvariantFunctionsRep_eq_sum D Z _ g Ys hD hfin _ v.2 z)

theorem val_t (y : Fin q × Fin m) (v : M1 D Z tr hg X) (Ys : Multiset ℋ)
    (hD : D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖ y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Ys) (z : Z) :
    val1 D Z tr hg ((∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1),
      (Classicality.levelLaurentUnit (A ⧸ tr) q m (l ^ n) (y.1, i) : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n))) • v) z =
      (Ys.map fun h => val1 D Z tr hg v (h⁻¹ • z)).sum := by
  rw [smul_M1]
  have := NormFunctor.DiamondAlgebraGeneratorsFreeness.map_prod_units_telescope (hypL_rX D Z tr hg X) y.1 (y.2.val + 1) y.2.isLt
  erw [this, NormFunctor.UnitOperatorAction.uUnit_val]
  exact val_op D Z tr hg _ v Ys hD z

def sM (σ : NormFunctor.WQ q m) (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : M1 D Z tr hg X →+ M1 D Z tr hg X := NormFunctor.SphericalLevelModule.sMap (hypL_rX D Z tr hg X) σ

theorem val_s (σ : NormFunctor.WQ q m) (v : M1 D Z tr hg X) (Ys : Multiset ℋ) (hD : D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (permElementPi σ) Ys)
    (z : Z) : val1 D Z tr hg (sM D Z tr hg σ X v) z = (Ys.map fun h => val1 D Z tr hg v (h⁻¹ • z)).sum :=
  val_op D Z tr hg _ v Ys hD z

theorem s_nat (σ : NormFunctor.WQ q m) (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (v : M1 D Z tr hg X) :
    sM D Z tr hg σ Y (m1 D Z tr hg f v) = m1 D Z tr hg f (sM D Z tr hg σ X v) :=
  (NormFunctor.InvariantFunctionsHeckeSums.op_nat (hypL_rX D Z tr hg X) (hypL_rX D Z tr hg Y) (quotientFunctionMap D Z tr f.1) (quotientFunctionMap_rX D Z tr f.1) (permElementPi σ) v).symm
end hk
end NormFunctor.WeylActionNaturality
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ diamondAugmentationIdeal ratioNormIdeal)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes NormFunctor.WeylActionNaturality
open scoped Classical

noncomputable section
namespace NormFunctor.InclusionProjectionComplex

section parts
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u)
  (hT : ∀ X : ChangeOfWeight.FiniteCoefficientModule A Unit, NormFunctor.TameTraceKernel.TameCoinduction (rX D Z tr X) (l ^ n) u)

instance cSub (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (j : ℕ) : Subsingleton (cX D Z tr hg X (j + 1)) := inferInstanceAs (Subsingleton PUnit)
instance dSub' (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (j : ℕ) : Subsingleton (dX D Z tr X (j + 1)) := inferInstanceAs (Subsingleton PUnit)

theorem quo_sub {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Subsingleton V] (P : Submodule R V) :
    Subsingleton (V ⧸ P) := ⟨fun a b => by
  induction a using Submodule.Quotient.induction_on with | _ a =>
  induction b using Submodule.Quotient.induction_on with | _ b =>
  rw [Subsingleton.elim a b]⟩

variable {X Y : ChangeOfWeight.FiniteCoefficientModule A Unit}

variable (X) in
def sJ (σ : NormFunctor.WQ q m) : ∀ j, cX D Z tr hg X j →+ cX D Z tr hg X j
  | 0 => sM D Z tr hg σ X
  | _ + 1 => 0

variable (X) in
def gradedInclusion : ∀ j, dX D Z tr X j →+ cX D Z tr hg X j ⧸ (diamondAugmentationIdeal (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) • ⊤ :
    Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X j))
  | 0 => NormFunctor.TameTraceKernel.sphericalToIwahoriHom (hypL_rX D Z tr hg X) (hT X)
  | _ + 1 => 0

variable (X) in
def prJ : ∀ j, cX D Z tr hg X j →+ dX D Z tr X j
  | 0 => NormFunctor.TameTraceKernel.prM (hypL_rX D Z tr hg X)
  | _ + 1 => 0

theorem sJ_smul_sub_mem_normI_smul_top (σ : NormFunctor.WQ q m) (j : ℕ) (r : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (v : cX D Z tr hg X j) :
    sJ D Z tr hg X σ j (r • v) - (σ • r) • sJ D Z tr hg X σ j v ∈
      (ratioNormIdeal (l ^ n) (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) • ⊤ : Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X j)) := by
  cases j with
  | zero => exact NormFunctor.TraceKernelWeylAction.s_smul (hypL_rX D Z tr hg X) σ r v
  | succ j => rw [Subsingleton.elim (_ - _) 0]; exact Submodule.zero_mem _

theorem sJ_mul_sub_mem_normI_smul_top (σ τ : NormFunctor.WQ q m) (j : ℕ) (v : cX D Z tr hg X j) :
    sJ D Z tr hg X σ j (sJ D Z tr hg X τ j v) - sJ D Z tr hg X (σ * τ) j v ∈
      (ratioNormIdeal (l ^ n) (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) • ⊤ : Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X j)) := by
  cases j with
  | zero => exact NormFunctor.TraceKernelWeylAction.s_mul (hypL_rX D Z tr hg X) σ τ v
  | succ j => rw [Subsingleton.elim (_ - _) 0]; exact Submodule.zero_mem _

theorem sJ_one₂ (j : ℕ) (v : cX D Z tr hg X j) : sJ D Z tr hg X 1 j v = v := by
  cases j with
  | zero => exact NormFunctor.TraceKernelWeylAction.s_one (hypL_rX D Z tr hg X) v
  | succ j => exact Subsingleton.elim _ _

theorem sJ_naturality (σ : NormFunctor.WQ q m) (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (j : ℕ) (v : cX D Z tr hg X j) :
    sJ D Z tr hg Y σ j ((map1 D Z tr hg f).f j v) = (map1 D Z tr hg f).f j (sJ D Z tr hg X σ j v) := by
  cases j with
  | zero => exact s_nat D Z tr hg σ f v
  | succ j => exact Subsingleton.elim _ _

theorem prJ_algebraMap_smul (j : ℕ) (c : A ⧸ tr) (v : cX D Z tr hg X j) :
    prJ D Z tr hg X j (algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) c • v) = c • prJ D Z tr hg X j v := by
  cases j with
  | zero => exact NormFunctor.TameTraceKernel.iwahoriProjection_algebraMap_smul (hypL_rX D Z tr hg X) c v
  | succ j => exact Subsingleton.elim _ _

include hT in
theorem prJ_surjective (j : ℕ) : Function.Surjective (prJ D Z tr hg X j) := by
  cases j with
  | zero => exact NormFunctor.TameTraceKernel.iwahoriProjection_surjective (hypL_rX D Z tr hg X) (hT X)
  | succ j => exact fun _ => ⟨0, Subsingleton.elim _ _⟩

theorem prJ_naturality (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (j : ℕ) (v : cX D Z tr hg X j) :
    prJ D Z tr hg Y j ((map1 D Z tr hg f).f j v) = (sphericalLevelCochainMap D Z tr f).f j (prJ D Z tr hg X j v) := by
  cases j with
  | zero =>
    apply Subtype.ext
    have := ((hypL_rX D Z tr hg X).exact.1 (MaximalCompactAtQ w m) (by simp) (IwahoriPowerSubgroupPi w m (l ^ n)) (by simp) 1).1
    exact (NormFunctor.InvariantFunctionsHeckeSums.hecke_natural (quotientFunctionMap D Z tr f.1) (quotientFunctionMap_rX D Z tr f.1) (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m (l ^ n)) 1 _).symm
  | succ j => exact Subsingleton.elim _ _

theorem gradedInclusion_prJ (j : ℕ) (v : cX D Z tr hg X j) :
    gradedInclusion D Z tr hg hT X j (prJ D Z tr hg X j v) = Submodule.Quotient.mk (∑ σ : NormFunctor.WQ q m, sJ D Z tr hg X σ j v) := by
  cases j with
  | zero => exact NormFunctor.TameTraceKernel.sphericalToIwahoriHom_projection (hypL_rX D Z tr hg X) (hT X) v
  | succ j => have := quo_sub (diamondAugmentationIdeal (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) • ⊤ :
        Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X (j + 1))); exact Subsingleton.elim _ _

theorem mem_smul_top_of_gradedInclusion_mem (j : ℕ) (𝔠 : Ideal A) (y : dX D Z tr X j)
    (hy : gradedInclusion D Z tr hg hT X j y ∈ (𝔠.map ((algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n))).comp
      (Ideal.Quotient.mk tr)) • ⊤ : Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) _)) :
    y ∈ (𝔠.map (Ideal.Quotient.mk tr) • ⊤ : Submodule (A ⧸ tr) (dX D Z tr X j)) := by
  cases j with
  | zero =>
    rw [← Ideal.map_map] at hy
    exact NormFunctor.TameTraceKernel.incInj (hypL_rX D Z tr hg X) (hT X) _ y hy
  | succ j => rw [Subsingleton.elim y 0]; exact Submodule.zero_mem _
end parts
end NormFunctor.InclusionProjectionComplex
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ diamondAugmentationIdeal ratioNormIdeal)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes NormFunctor.WeylActionNaturality NormFunctor.InclusionProjectionComplex
open scoped Classical

noncomputable section
namespace NormFunctor.LevelComplexExactness

section laws
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u)
  {X Y W : ChangeOfWeight.FiniteCoefficientModule A Unit}

instance c1Sub (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (j : ℕ) : Subsingleton ((C1 D Z tr hg X).X (j + 1)) :=
  inferInstanceAs (Subsingleton PUnit)
instance c0Sub (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (j : ℕ) : Subsingleton ((C0 D Z tr X).X (j + 1)) :=
  inferInstanceAs (Subsingleton PUnit)

theorem smul_0 (J : Subgroup (GQ w m)) (x : A) (h : ChangeOfWeight.FiniteCoefficientModule.Hom X X) (hh : h.1 = x • LinearMap.id)
    (v : fixedVectors₂ (rX D Z tr X) J) : fixedVectorsQuotientMap D Z tr J h.1 v = Ideal.Quotient.mk tr x • v := by
  rw [hh]; exact fixedVectorsQuotientMap_smul_id D Z tr J x v

theorem yq_smul_apply (c : A) (f : X.X →ₗ[A] Y.X) (y : CoefficientQuotient tr X) : yq tr (c • f) y = c • yq tr f y := by
  induction y using Submodule.Quotient.induction_on with | _ y => rfl

theorem levelMap_eq_smul_of_eq_smul (J : Subgroup (GQ w m)) (c : A) (f h : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (hh : h.1 = c • f.1)
    (v : fixedVectors₂ (rX D Z tr X) J) : fixedVectorsQuotientMap D Z tr J h.1 v = Ideal.Quotient.mk tr c • fixedVectorsQuotientMap D Z tr J f.1 v :=
  fix_ext D Z tr fun z => by
    show yq tr h.1 _ = Ideal.Quotient.mk tr c • yq tr f.1 _
    rw [hh, qsmul, yq_smul_apply]

theorem comp1J (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (g : ChangeOfWeight.FiniteCoefficientModule.Hom Y W) (h : ChangeOfWeight.FiniteCoefficientModule.Hom X W) (hh : h.1 = g.1.comp f.1) (j : ℕ)
    (v : cX D Z tr hg X j) : (map1 D Z tr hg h).f j v = (map1 D Z tr hg g).f j ((map1 D Z tr hg f).f j v) := by
  cases j with
  | zero =>
    show fixedVectorsQuotientMap D Z tr _ h.1 v = fixedVectorsQuotientMap D Z tr _ g.1 (fixedVectorsQuotientMap D Z tr _ f.1 v)
    rw [hh]; exact fixedVectorsQuotientMap_comp D Z tr _ f.1 g.1 v
  | succ j => exact Subsingleton.elim _ _

theorem comp0J (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (g : ChangeOfWeight.FiniteCoefficientModule.Hom Y W) (h : ChangeOfWeight.FiniteCoefficientModule.Hom X W) (hh : h.1 = g.1.comp f.1) (j : ℕ)
    (v : dX D Z tr X j) : (sphericalLevelCochainMap D Z tr h).f j v = (sphericalLevelCochainMap D Z tr g).f j ((sphericalLevelCochainMap D Z tr f).f j v) := by
  cases j with
  | zero =>
    show fixedVectorsQuotientMap D Z tr _ h.1 v = fixedVectorsQuotientMap D Z tr _ g.1 (fixedVectorsQuotientMap D Z tr _ f.1 v)
    rw [hh]; exact fixedVectorsQuotientMap_comp D Z tr _ f.1 g.1 v
  | succ j => exact Subsingleton.elim _ _

theorem smul1J (x : A) (h : ChangeOfWeight.FiniteCoefficientModule.Hom X X) (hh : h.1 = x • LinearMap.id) (j : ℕ) (v : cX D Z tr hg X j) :
    (map1 D Z tr hg h).f j v = algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr x) • v := by
  cases j with
  | zero =>
    show fixedVectorsQuotientMap D Z tr _ h.1 v = NormFunctor.UnitOperatorAction.diamondLaurentAction (hypL_rX D Z tr hg X) (algebraMap _ _ (Ideal.Quotient.mk tr x)) v
    erw [NormFunctor.UnitOperatorAction.phi_alg]
    exact smul_0 D Z tr _ x h hh v
  | succ j => exact Subsingleton.elim _ _

theorem smul0J (x : A) (h : ChangeOfWeight.FiniteCoefficientModule.Hom X X) (hh : h.1 = x • LinearMap.id) (j : ℕ) (v : dX D Z tr X j) :
    (sphericalLevelCochainMap D Z tr h).f j v = Ideal.Quotient.mk tr x • v := by
  cases j with
  | zero =>
    exact smul_0 D Z tr _ x h hh v
  | succ j => exact Subsingleton.elim _ _

theorem map1_add (f g h : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (hh : h.1 = f.1 + g.1) (j : ℕ) (v : cX D Z tr hg X j) :
    (map1 D Z tr hg h).f j v = (map1 D Z tr hg f).f j v + (map1 D Z tr hg g).f j v := by
  cases j with
  | zero =>
    show fixedVectorsQuotientMap D Z tr _ h.1 v = fixedVectorsQuotientMap D Z tr _ f.1 v + fixedVectorsQuotientMap D Z tr _ g.1 v
    rw [hh]; exact fixedVectorsQuotientMap_add D Z tr _ f.1 g.1 v
  | succ j => exact Subsingleton.elim _ _

theorem iwahoriPowerComplexMap_eq_smul_of_eq_smul (c : A) (f h : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (hh : h.1 = c • f.1) (j : ℕ) (v : cX D Z tr hg X j) :
    (map1 D Z tr hg h).f j v =
      algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr c) • (map1 D Z tr hg f).f j v := by
  cases j with
  | zero =>
    show fixedVectorsQuotientMap D Z tr _ h.1 v = NormFunctor.UnitOperatorAction.diamondLaurentAction (hypL_rX D Z tr hg Y) (algebraMap _ _ (Ideal.Quotient.mk tr c)) (fixedVectorsQuotientMap D Z tr _ f.1 v)
    erw [NormFunctor.UnitOperatorAction.phi_alg]
    exact levelMap_eq_smul_of_eq_smul D Z tr _ c f h hh v
  | succ j => exact Subsingleton.elim _ _

theorem exact1J (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (g : ChangeOfWeight.FiniteCoefficientModule.Hom Y W) (hs : ChangeOfWeight.FiniteCoefficientModule.IsShortExact₂ f g)
    (hY : ∀ x ∈ tr, ∀ v : Y.X, x • v = 0) (j : ℕ) :
    Function.Injective ((map1 D Z tr hg f).f j) ∧ Function.Surjective ((map1 D Z tr hg g).f j) ∧
      LinearMap.range ((map1 D Z tr hg f).f j) = LinearMap.ker ((map1 D Z tr hg g).f j) := by
  cases j with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := levM_shortExact D Z tr (IwahoriPowerSubgroupPi w m (l ^ n)) (iwahoriPowerSubgroupPi_pow_le_maximalCompactAtQ (l := l) (n := n)) hs.1 hs.2.1 hs.2.2 hY
    refine ⟨h1, h2, ?_⟩
    ext v
    exact SetLike.ext_iff.1 h3 v
  | succ j =>
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    ext v
    exact ⟨fun _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _), fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem exact0J (f : ChangeOfWeight.FiniteCoefficientModule.Hom X Y) (g : ChangeOfWeight.FiniteCoefficientModule.Hom Y W) (hs : ChangeOfWeight.FiniteCoefficientModule.IsShortExact₂ f g)
    (hY : ∀ x ∈ tr, ∀ v : Y.X, x • v = 0) (j : ℕ) :
    Function.Injective ((sphericalLevelCochainMap D Z tr f).f j) ∧ Function.Surjective ((sphericalLevelCochainMap D Z tr g).f j) ∧
      LinearMap.range ((sphericalLevelCochainMap D Z tr f).f j) = LinearMap.ker ((sphericalLevelCochainMap D Z tr g).f j) := by
  cases j with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := levM_shortExact D Z tr (MaximalCompactAtQ w m) le_rfl hs.1 hs.2.1 hs.2.2 hY
    exact ⟨h1, h2, h3⟩
  | succ j =>
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    ext v
    exact ⟨fun _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _), fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
end laws
end NormFunctor.LevelComplexExactness
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes NormFunctor.WeylActionNaturality
open scoped Classical

noncomputable section
namespace NormFunctor.DegreeZeroCoinduction

section phi
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u)
  (ht : HasTameStabilizers D Z l)

abbrev Og : Type := Quotient (MulAction.orbitRel (D.lev (IwQ w m)) Z)

include hg ht in
theorem iwahori_isFreeActionModKernel : NormFunctor.TameFreeAction.IsFreeActionModKernel Z (D.lev (IwQ w m)) (D.lev (IwahoriPowerSubgroupPi w m (l ^ n))) (fun h => NormFunctor.IwahoriCosetClasses.diagonalExponentsPi (l ^ n) u (D.p h))
    (fun e => D.j (NormFunctor.TameFreeAction.dE u e)) := by
  haveI := Fact.mk hg.hl
  exact NormFunctor.TameFreeAction.freeActionData_of_tame D hg.htw Z ht

def Phi (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : M1 D Z tr hg X ≃+ (Og D Z × (Fin q × Fin m → ZMod (l ^ n)) → CoefficientQuotient tr X) :=
  (eq1 D Z tr hg X).trans (NormFunctor.TameFreeAction.orbitProductFunctionEquiv (iwahori_isFreeActionModKernel D Z tr hg ht) (fnLev D Z (IwahoriPowerSubgroupPi w m (l ^ n)) (CoefficientQuotient tr X)) fun _ => Iff.rfl)

variable {X : ChangeOfWeight.FiniteCoefficientModule A Unit}

theorem Phi_apply (v : M1 D Z tr hg X) (o : Og D Z) (e : Fin q × Fin m → ZMod (l ^ n)) :
    Phi D Z tr hg ht X v (o, e) = val1 D Z tr hg v (D.j (NormFunctor.TameFreeAction.dE u e) • o.out) := rfl

theorem Phi_smul (c : A) (v : M1 D Z tr hg X) :
    Phi D Z tr hg ht X (algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr c) • v) =
      c • Phi D Z tr hg ht X v :=
  funext fun p => val1_algebraMap_smul D Z tr hg c v _

theorem Phi_laurentDeltaUnit_smul (y : Fin q × Fin m) (v : M1 D Z tr hg X) (o : Og D Z) (e : Fin q × Fin m → ZMod (l ^ n)) :
    Phi D Z tr hg ht X ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) (o, e) =
      Phi D Z tr hg ht X v (o, e - Pi.single y 1) := by
  have hd : D.j (diamondElementPi u y) ∈ D.lev (IwQ w m) := NormFunctor.TameFreeAction.j_mem_B D (NormFunctor.TameFreeAction.diamondElementPi_mem_IwQ hg.htw y)
  have := NormFunctor.TameFreeAction.orbitProductFunctionEquiv_translate (iwahori_isFreeActionModKernel D Z tr hg ht) (fnLev D Z (IwahoriPowerSubgroupPi w m (l ^ n)) (CoefficientQuotient tr X)) (fun _ => Iff.rfl) hd
    (eq1 D Z tr hg X v) (eq1 D Z tr hg X ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v))
    (fun z => val1_laurentDeltaUnit_smul D Z tr hg y v z) o e
  simp only [D.pj, NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi hg.htw y] at this
  exact this

include ht in
theorem coind0 (X : ChangeOfWeight.FiniteCoefficientModule A Unit) : ∃ (Y : Type) (_ : AddCommGroup Y) (i : M1 D Z tr hg X →+ ((Fin q × Fin m → ZMod (l ^ n)) → Y))
    (r : ((Fin q × Fin m → ZMod (l ^ n)) → Y) →+ M1 D Z tr hg X), (∀ v, r (i v) = v) ∧
    (∀ y v e, i ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) e = i v (e - Pi.single y 1)) ∧
    ∀ y (f : (Fin q × Fin m → ZMod (l ^ n)) → Y), r (fun e => f (e - Pi.single y 1)) =
      (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • r f := by
  let P := Phi D Z tr hg ht X
  let i : M1 D Z tr hg X →+ ((Fin q × Fin m → ZMod (l ^ n)) → (Og D Z → CoefficientQuotient tr X)) :=
    { toFun := fun v e o => P v (o, e)
      map_zero' := by funext e o; simp
      map_add' := fun a b => by funext e o; simp }
  let r : ((Fin q × Fin m → ZMod (l ^ n)) → (Og D Z → CoefficientQuotient tr X)) →+ M1 D Z tr hg X :=
    { toFun := fun f => P.symm fun p => f p.2 p.1
      map_zero' := by rw [← P.symm.map_zero]; rfl
      map_add' := fun a b => by rw [← P.symm.map_add]; rfl }
  refine ⟨Og D Z → CoefficientQuotient tr X, inferInstance, i, r, fun v => ?_, fun y v e => ?_, fun y f => ?_⟩
  · show P.symm (fun p => P v (p.1, p.2)) = v
    exact P.symm_apply_apply v
  · funext o
    exact Phi_laurentDeltaUnit_smul D Z tr hg ht y v o e
  · apply P.injective
    funext ⟨o, e⟩
    rw [Phi_laurentDeltaUnit_smul D Z tr hg ht y]
    show P (P.symm _) (o, e) = P (P.symm _) (o, e - Pi.single y 1)
    rw [P.apply_symm_apply, P.apply_symm_apply]
end phi
end NormFunctor.DegreeZeroCoinduction
end
end
