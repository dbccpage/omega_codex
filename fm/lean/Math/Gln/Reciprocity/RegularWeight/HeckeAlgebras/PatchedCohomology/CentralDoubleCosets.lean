import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
section

open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open NormFunctor (LvJ levelAwayFromPrime IwahoriPowerSubgroupPi diamondElementPi piQ GQ)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality.CentralDoubleCosetGL
open Classicality

theorem cen_of_val {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] (c : GL n R) (a : R)
    (h : c.val = a • (1 : Matrix n n R)) (g : GL n R) : g * c = c * g :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])

theorem mul_tk_comm {L : Type} [Field L] [NumberField L] (w : Pl L) (m : ℕ) (g : GL (Fin m) (Fv L w)) :
    g * UnitaryTraceFormula.tk w m m = UnitaryTraceFormula.tk w m m * g :=
  cen_of_val _ (SymplecticTransfer.unif w).val (by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, h]) g

theorem rat_cen (L : Type) [Field L] [NumberField L] (m : ℕ) (γ : Lˣ) (g : GLa L m) :
    g * rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ) = rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ) * g :=
  cen_of_val _ (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L) γ) (by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [rationalToAdelicGL₅, h]) g

theorem dbl_cen {S H G : Type} [CommRing S] [Group H] [Group G] (j : H →* G) (Kw : Subgroup H) (c : H)
    (hc : ∀ g, g * c = c * g) : ∃ k ∈ Kw, dbl S j Kw c = MonoidAlgebra.single (j c * j k) 1 := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Kw c
  refine ⟨k, k.2, ?_⟩
  have ho : MulAction.orbit Kw (c : H ⧸ Kw) = {(c : H ⧸ Kw)} := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k', rfl⟩
      show (((k' : H) * c : H) : H ⧸ Kw) = c
      rw [hc]
      exact (QuotientGroup.eq).2 (by simp)
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  unfold dbl
  rw [ho, finsum_mem_singleton, hk, map_mul]

theorem cmp_loc {L : Type} [Field L] [NumberField L] {m : ℕ} (w : Pl L) (x : GL (Fin m) (Fv L w)) :
    localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {L : Type} [Field L] [NumberField L] {m : ℕ} {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (Fv L w)) :
    localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

section gl
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}

theorem loc_mem (hG : GeneralLinearGlobalData 𝒬 Jl ix) (n : ℕ) (i : 𝒬.I n) (k : GL (Fin m) (Fv L (ix n i).1))
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m)) : localToAdelicGL (ix n i).1 k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [hG.K]
    simp only [levelAwayFromPrime, prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro w'
    by_cases h : w' = (ix n i).1
    · subst h
      rw [cmp_loc, if_neg (hG.ops n i).1, (hG.ops n i).2.1]
      exact hk
    · rw [cmp_loc_ne h]
      exact one_mem _
  · have hp : (𝒬.D n).p (localToAdelicGL (ix n i).1 k) = 1 := funext fun a => by
      rw [hG.proj]
      exact cmp_loc_ne ((hG.ops n i).2.2.1 a).symm _
    rw [Subgroup.mem_comap, hp]
    exact one_mem _

theorem op_rel (hG : GeneralLinearGlobalData 𝒬 Jl ix) (n : ℕ) (i : 𝒬.I n) (hi : (ix n i).2.1 = m) :
    ∃ k, k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ∧ NormFunctor.opS ℤ (𝒬.X n i) - MonoidAlgebra.single (localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹) * k) (1 : ℤ) ∈
        (ArithmeticGroupCohomology.Level.triv ℤ ((𝒬.D n).lev ⊥)).ideal := by
  have h := (hG.ops n i).2.2.2.2
  rw [hi] at h
  have hc : ∀ g, g * (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹) =
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹) * g := by
    intro g
    split_ifs
    · exact mul_tk_comm _ _ g
    · exact (Commute.inv_right (mul_tk_comm _ _ g : Commute g _)).eq
  obtain ⟨k, hk, hd⟩ := dbl_cen (S := ℤ) (localToAdelicGL (ix n i).1) (SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m)) _ hc
  rw [hd] at h
  exact ⟨_, loc_mem hG n i k hk, h⟩
end gl

end IntegralDuality.CentralDoubleCosetGL
end
end
section

open IsDedekindDomain NumberField NormFunctor
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace HeckeModuleTraceDoubleCoset

@[reducible] def zmodModuleOfTorsion (c : ℕ) (V : Type) [AddCommGroup V] [hc : Fact (∀ v : V, c • v = 0)] : Module (ZMod c) V :=
  AddCommGroup.zmodModule hc.out

attribute [local instance] zmodModuleOfTorsion

section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {ℋ : Type} [Group ℋ]
  {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z] (V : Type) [AddCommGroup V] (c : ℕ)
  [Fact (∀ v : V, c • v = 0)]

def zmodTranslationRep : Representation (ZMod c) (GQ w m) (Z → V) where
  toFun h := { toFun := fun f z => f ((D.j h)⁻¹ • z), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f z; simp
  map_mul' x y := by
    ext f z
    show f ((D.j (x * y))⁻¹ • z) = f ((D.j y)⁻¹ • (D.j x)⁻¹ • z)
    rw [map_mul, mul_inv_rev, mul_smul]

variable {D Z V c} in
theorem zmodTranslationRep_apply (h : GQ w m) (f : Z → V) (z : Z) : zmodTranslationRep D Z V c h f z = f ((D.j h)⁻¹ • z) := rfl

theorem mem_fixed_zmodTranslationRep_iff (J : Subgroup (GQ w m)) (f : Z → V) :
    f ∈ fixedVectors₂ (zmodTranslationRep D Z V c) J ↔ ∀ u ∈ J, ∀ z, f (D.j u • z) = f z := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h u hu z
    have := congrFun (h u⁻¹ (inv_mem hu)) z
    rw [zmodTranslationRep_apply, map_inv, inv_inv] at this
    exact this
  · intro h u hu
    funext z
    rw [zmodTranslationRep_apply, ← map_inv]
    exact h _ (inv_mem hu) z

theorem hypL_zmodTranslationRep (hm : 0 < m) (hc0 : 0 < c) {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (htw : ∀ i, TaylorWilesLocalData₂ c (ϖ i) (u i)) :
    IwahoriPowerInvariants.IwahoriLevelHypotheses (zmodTranslationRep D Z V c) c ϖ u := by
  have hnorm : ∀ i, (Ideal.absNorm (w i).asIdeal : ZMod c) = 1 := by
    intro i
    obtain ⟨k, hk⟩ := (htw i).dvd
    have hne : Ideal.absNorm (w i).asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (w i).ne_bot
    have e : Ideal.absNorm (w i).asIdeal = c * k + 1 := by omega
    rw [e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  exact ⟨NormFunctor.hMany_holds F q w m c ϖ u _ _ _ htw hm, NormFunctor.C.hExactM F q w m c ϖ u _ _ _ htw hm,
    NormFunctor.hLevel_holds F q w m c ϖ u _ _ _ htw hm, ZMod.natCast_self c, hc0, hnorm⟩
end

section hk
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {ℋ : Type} [Group ℋ]
  {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) {Z : Type} [MulAction ℋ Z] {V : Type} [AddCommGroup V] {c : ℕ}
  [Fact (∀ v : V, c • v = 0)]

theorem heckeOperator_eq_sum_doubleCoset (J : Subgroup (GQ w m)) (g : GQ w m) (Y : Multiset ℋ) (hD : D.IsDoubleCosetList J g Y)
    (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) (f : Z → V) (hf : f ∈ fixedVectors₂ (zmodTranslationRep D Z V c) J) (z : Z) :
    hkG (zmodTranslationRep D Z V c) J J g f z = (Y.map fun h => f (h⁻¹ • z)).sum := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  rw [mem_fixed_zmodTranslationRep_iff] at hf
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J g, ∃ y, y ∈ Z' ∧ y⁻¹ * (((c.out : J) : GQ w m) * g) ∈ J :=
    fun c => (h2 _ c.out.2).exists
  rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum, hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Finset.sum_apply]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    exact (QuotientGroup.out_eq' c1).symm.trans
      ((QuotientGroup.eq.2 (Classicality.HeckeValueSums.capOf s1 s2)).trans (QuotientGroup.out_eq' c2))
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
    show f ((D.j (((c.out : J) : GQ w m) * g))⁻¹ • z) = f ((D.j (hex c).choose)⁻¹ • z)
    generalize (hex c).choose = y at s ⊢
    generalize ((c.out : J) : GQ w m) * g = x at s ⊢
    have e : x = y * (y⁻¹ * x) := by group
    rw [e, map_mul, mul_inv_rev, mul_smul, ← map_inv]
    exact hf _ (inv_mem s) _

theorem heckeOperator_one_eq_sum_cosets (J J' : Subgroup (GQ w m)) (Y : Finset (GQ w m)) (hY : ∀ k ∈ J, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ J')
    (hYJ : ∀ y ∈ Y, y ∈ J) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J' 1)) (f : Z → V) (hf : f ∈ fixedVectors₂ (zmodTranslationRep D Z V c) J')
    (z : Z) : hkG (zmodTranslationRep D Z V c) J J' 1 f z = ∑ y ∈ Y, f ((D.j y)⁻¹ • z) := by
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J' 1)
  rw [mem_fixed_zmodTranslationRep_iff] at hf
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J' 1, ∃ y, y ∈ Y ∧ y⁻¹ * (((c.out : J) : GQ w m) * 1) ∈ J' :=
    fun c => (hY _ (by rw [mul_one]; exact c.out.2)).exists
  have hcap : ∀ {o1 o2 : J} {y : GQ w m}, y⁻¹ * ((o1 : GQ w m) * 1) ∈ J' → y⁻¹ * ((o2 : GQ w m) * 1) ∈ J' →
      o1⁻¹ * o2 ∈ TameTaylorWilesSystems.cap J J' 1 := fun {o1 o2 y} h1 h2 => by
    rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    refine ⟨(y⁻¹ * ((o1 : GQ w m) * 1))⁻¹ * (y⁻¹ * ((o2 : GQ w m) * 1)), mul_mem (inv_mem h1) h2, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    exact (QuotientGroup.out_eq' c1).symm.trans ((QuotientGroup.eq.2 (hcap s1 s2)).trans (QuotientGroup.out_eq' c2))
  · intro b hb
    refine ⟨QuotientGroup.mk ⟨b, hYJ b hb⟩, Finset.mem_univ _, ?_⟩
    obtain ⟨dd, hd⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap J J' 1) (⟨b, hYJ b hb⟩ : J)
    have hdm : ((dd : J) : GQ w m) ∈ J'.map (MulAut.conj (1 : GQ w m)).toMonoidHom := Subgroup.mem_subgroupOf.1 dd.2
    rw [Subgroup.mem_map] at hdm
    obtain ⟨e, he, hde⟩ := hdm
    apply (hY _ (by rw [mul_one]; exact (QuotientGroup.mk (s := TameTaylorWilesSystems.cap J J' 1) (⟨b, hYJ b hb⟩ : J)).out.2)).unique
      (hex _).choose_spec
    refine ⟨hb, ?_⟩
    rw [hd, mul_one, Subgroup.coe_mul, ← hde]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one]
    simpa using he
  · intro c _
    have s := (hex c).choose_spec.2
    show f ((D.j (((c.out : J) : GQ w m) * 1))⁻¹ • z) = f ((D.j (hex c).choose)⁻¹ • z)
    generalize (hex c).choose = y at s ⊢
    generalize ((c.out : J) : GQ w m) * 1 = x at s ⊢
    have e : x = y * (y⁻¹ * x) := by group
    rw [e, map_mul, mul_inv_rev, mul_smul, ← map_inv]
    exact hf _ (inv_mem s) _
end hk
end HeckeModuleTraceDoubleCoset
end IntegralDuality
end
end
section

open CategoryTheory IsDedekindDomain NumberField NormFunctor ChangeOfWeight Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace FixedVectorTraceLevel
open HeckeModuleTraceDoubleCoset IwahoriPowerInvariants UnitOperatorAction DeepLevelModule

attribute [local instance] zmodModuleOfTorsion

section pk
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A]
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) [Fact (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0)]

abbrev rho (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) [Fact (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0)] :
    Representation (ZMod (l ^ n)) (GQ (Λ.w n) m) (Z → CoefficientReduction Λ J n X) := zmodTranslationRep (𝒬.D n) Z (CoefficientReduction Λ J n X) (l ^ n)

theorem e_fix (x : ((Pk.𝒞.F n).obj X).V) : Pk.e n X x ∈ fixedVectors₂ (rho Pk n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) :=
  (mem_fixed_zmodTranslationRep_iff _ _ _ _ _ _).2 fun g hg z =>
    (Pk.hC.rng n X _).1 ⟨x, rfl⟩ _ ⟨(𝒬.D n).jK g (WeylValueOnFunctions.k1_le n hg), by
      show (𝒬.D n).p _ ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n); rw [(𝒬.D n).pj]; exact hg⟩ z

def psi (x : ((Pk.𝒞.F n).obj X).V) : IwahoriPowerFixed (rho Pk n X) (l ^ n) := ⟨Pk.e n X x, e_fix Pk n X x⟩

theorem psi_val (x : ((Pk.𝒞.F n).obj X).V) : (psi Pk n X x : Z → CoefficientReduction Λ J n X) = Pk.e n X x := rfl

variable (hm : 0 < m)
include hm

theorem hyp : IwahoriLevelHypotheses (rho Pk n X) (l ^ n) (Λ.π n) (Λ.u n) :=
  hypL_zmodTranslationRep (𝒬.D n) Z (CoefficientReduction Λ J n X) (l ^ n) hm (pow_pos (Fact.out : l.Prime).pos n) (Λ.tw n)


theorem psi_prod_smul_eq_iwahoriPowerHeckeOp (i : Fin q) (k : ℕ) (hk : k ≤ m) (x : ((Pk.𝒞.F n).obj X).V) :
    psi Pk n X ((∏ a ∈ TameTaylorWilesSystems.firstS m k, (𝒬.t J n (i, a) : 𝒬.R J n)) • x) =
      iwahoriPowerHeckeOp (hyp Pk n X hm) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m k)) (psi Pk n X x) := by
  cases k with
  | zero =>
    have e0 : TameTaylorWilesSystems.firstS m 0 = ∅ := by ext i; simp [TameTaylorWilesSystems.firstS]
    rw [e0, Finset.prod_empty, one_smul, DiagonalPermutationIdentities.uniformizerElement_empty, op_one]; rfl
  | succ k =>
    have hfin := ((hyp Pk n X hm).exact.1 (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp)
      (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m (k + 1)))).1
    obtain ⟨Y, hY⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ hfin
    apply Subtype.ext
    funext z
    show Pk.e n X _ z = hkG (rho Pk n X) _ _ _ (Pk.e n X x) z
    rw [heckeOperator_eq_sum_doubleCoset (𝒬.D n) _ _ Y hY hfin _ (e_fix Pk n X x) z]
    exact Pk.hC.upOperator n X (i, ⟨k, hk⟩) x z Y hY

theorem psi_t (i : Fin q) (a : Fin m) (x : ((Pk.𝒞.F n).obj X).V) :
    psi Pk n X ((𝒬.t J n (i, a) : 𝒬.R J n) • x) =
      (tEnd (hyp Pk n X hm) (i, a)).val (psi Pk n X x) := by
  set H := hyp Pk n X hm
  let u : (𝒬.R J n)ˣ := ∏ a' ∈ TameTaylorWilesSystems.firstS m a.val, 𝒬.t J n (i, a')
  set x' := ((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) • x
  have hx : ((u : (𝒬.R J n)ˣ) : 𝒬.R J n) • x' = x := by rw [← mul_smul, Units.mul_inv, one_smul]
  have hu : ((u : (𝒬.R J n)ˣ) : 𝒬.R J n) = ∏ a' ∈ TameTaylorWilesSystems.firstS m a.val, (𝒬.t J n (i, a') : 𝒬.R J n) := Units.coe_prod _ _
  have h1 : psi Pk n X x = iwahoriPowerHeckeOp H (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m a.val)) (psi Pk n X x') := by
    have := psi_prod_smul_eq_iwahoriPowerHeckeOp Pk n X hm i a.val a.2.le x'
    rw [← hu, hx] at this
    exact this
  have h2 : (𝒬.t J n (i, a) : 𝒬.R J n) • x =
      (∏ a' ∈ TameTaylorWilesSystems.firstS m (a.val + 1), (𝒬.t J n (i, a') : 𝒬.R J n)) • x' := by
    rw [DiagonalPermutationIdentities.firstS_succ _ a.2, Finset.prod_insert (DiagonalPermutationIdentities.notMem_firstS _ a.2), mul_smul, ← hu, hx]
  rw [h2, psi_prod_smul_eq_iwahoriPowerHeckeOp Pk n X hm i (a.val + 1) a.2 x']
  show iwahoriPowerHeckeOp H (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m (a.val + 1))) (psi Pk n X x') =
    ((uUnit H i (a.val + 1)).val * ((uUnit H i a.val)⁻¹).val) (psi Pk n X x)
  rw [Module.End.mul_apply, h1]
  have e := congrArg (fun G => G (psi Pk n X x')) (uUnit H i a.val).inv_mul
  simp only [Module.End.mul_apply, uUnit_val, Module.End.one_apply] at e
  rw [e, uUnit_val]

theorem psi_auxOperator (i : Fin q) (S : Finset (Fin m)) (x : ((Pk.𝒞.F n).obj X).V) :
    psi Pk n X ((∏ a ∈ S, (𝒬.t J n (i, a) : 𝒬.R J n)) • x) =
      diamondLaurentAction (hyp Pk n X hm) (∏ a ∈ S, ((DiamondLaurentRing.tUnit (i, a) : (DiamondLaurentRing.DiamondLaurentAlgebra (ZMod (l ^ n)) (Fin q × Fin m) (l ^ n))ˣ) :
        DiamondLaurentRing.DiamondLaurentAlgebra (ZMod (l ^ n)) (Fin q × Fin m) (l ^ n))) (psi Pk n X x) := by
  induction S using Finset.induction_on generalizing x with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, one_smul, map_one, Module.End.one_apply]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_smul, map_mul, Module.End.mul_apply, psi_t Pk n X hm, ih,
      phi_t (hyp Pk n X hm)]
end pk

section tr
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)

theorem heckeOperator_eq_self_of_mem (V : Subgroup (GQ w m)) (g : GQ w m) (hg : g ∈ V) (x : N) (hx : x ∈ fixedVectors₂ ρ V) :
    hkG ρ V V g x = x := by
  have hsub : ∀ a b : V ⧸ TameTaylorWilesSystems.cap V V g, a = b := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        refine QuotientGroup.eq.2 ?_
        rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        refine ⟨g⁻¹ * ((a⁻¹ * b : V) : GQ w m) * g, mul_mem (mul_mem (inv_mem hg) (a⁻¹ * b).2) hg, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
  rw [hkG, finsum_eq_single _ (QuotientGroup.mk 1 : V ⧸ TameTaylorWilesSystems.cap V V g) (fun a ha => absurd (hsub a _) ha)]
  have hmem : (((QuotientGroup.mk 1 : V ⧸ TameTaylorWilesSystems.cap V V g).out : V) : GQ w m) * g ∈ V := mul_mem (Subtype.prop _) hg
  have := hx
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
  exact this _ hmem

include H

theorem trace_diamondOperator (z : Fin q × Fin m) (y : IwahoriPowerFixed ρ M) : traceToIwahori (diamondOperator H z y) = traceToIwahori y := by
  rw [show diamondOperator H z = iwahoriPowerHeckeOp H (diamondElementPi u z) from rfl, TraceToIwahoriLevel.tr_op H _ (DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u z).mon]
  exact heckeOperator_eq_self_of_mem _ _ (H.exact.2.1 z).2 _ (tr_mem H y)

theorem tr_nrm' (hM : ∀ v : N, M • v = 0) (y : IwahoriPowerFixed ρ M) (hy : y ∈ diamondNormRange H) : traceToIwahori y = 0 := by
  have hle : diamondNormRange H ≤ LinearMap.ker (traceToIwahori (ρ := ρ) (M := M)) := by
    refine iSup_le fun a => iSup_le fun b => ?_
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, diamondNormOperator, LinearMap.sum_apply, map_sum]
    have hq : ∀ j (y : IwahoriPowerFixed ρ M), traceToIwahori ((diamondOperator H b ^ j) y) = traceToIwahori y := by
      intro j
      induction j with
      | zero => intro y; rfl
      | succ j ih => intro y; rw [pow_succ', Module.End.mul_apply, trace_diamondOperator H, ih]
    have hp : ∀ i, traceToIwahori (((diamondOperator H a * diamondOperator H b ^ (M - 1)) ^ i) v) = traceToIwahori v := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, trace_diamondOperator H, hq, ih]
    rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_const, Finset.card_range]
    exact hM _
  exact hle hy
end tr

section pk2
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A]
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) [Fact (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0)]

theorem pow_nsmul_function_eq_zero : ∀ v : Z → CoefficientReduction Λ J n X, (l ^ n) • v = 0 := fun v =>
  funext fun z => (Fact.out : ∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0) (v z)

theorem psi_sum {ι : Type} (s : Finset ι) (x : ι → ((Pk.𝒞.F n).obj X).V) :
    psi Pk n X (∑ i ∈ s, x i) = ∑ i ∈ s, psi Pk n X (x i) :=
  Subtype.ext (by rw [psi_val, map_sum, Submodule.coe_sum]; rfl)

variable (hm : 0 < m)
include hm

theorem trS (i : Fin q) (S : Finset (Fin m)) (x : ((Pk.𝒞.F n).obj X).V) :
    traceToIwahori (psi Pk n X ((∏ a ∈ S, (𝒬.t J n (i, a) : 𝒬.R J n)) • x)) =
      hkG (rho Pk n X) (IwQ (Λ.w n) m) (IwQ (Λ.w n) m) (piQ (Λ.π n) i S) (traceToIwahori (psi Pk n X x)) := by
  rw [psi_auxOperator Pk n X hm]
  have h2 := tr_nrm' (hyp Pk n X hm) (pow_nsmul_function_eq_zero n X) _ (WeylOperatorCongruence.prod_cong (hyp Pk n X hm) i S (psi Pk n X x))
  rw [map_sub, sub_eq_zero] at h2
  rw [h2, TraceToIwahoriLevel.tr_op (hyp Pk n X hm) _ (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement (Λ.π n) i S).mon]

theorem trE (i : Fin q) (k : ℕ) (x : ((Pk.𝒞.F n).obj X).V) :
    traceToIwahori (psi Pk n X (NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k • x)) =
      ∑ S ∈ Finset.univ.powersetCard k,
        hkG (rho Pk n X) (IwQ (Λ.w n) m) (IwQ (Λ.w n) m) (piQ (Λ.π n) i S) (traceToIwahori (psi Pk n X x)) := by
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.sum_smul, psi_sum, map_sum]
  exact Finset.sum_congr rfl fun S _ => trS Pk n X hm i S x

theorem trK (i : Fin q) (k : ℕ) (hk : k ≤ m) (x : ((Pk.𝒞.F n).obj X).V)
    (hx : traceToIwahori (psi Pk n X x) ∈ fixedVectors₂ (rho Pk n X) (MaximalCompactAtQ (Λ.w n) m)) :
    traceToIwahori (psi Pk n X (NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k • x)) =
      hkG (rho Pk n X) (MaximalCompactAtQ (Λ.w n) m) (MaximalCompactAtQ (Λ.w n) m) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m k)) (traceToIwahori (psi Pk n X x)) := by
  rw [trE Pk n X hm, (hyp Pk n X hm).level.2 (hyp Pk n X hm).norm1 _ hx i k hk]
end pk2
end FixedVectorTraceLevel
end IntegralDuality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi diamondElementPi piQ)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality.TranslationActionCentral
open Classicality

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}

def TrAct (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)) (n : ℕ) (r : 𝒬.R J n) (g : ℋ) : Prop :=
  ∀ X x z, e n X (r • x) z = e n X x (g⁻¹ • z)

theorem tr_one (n : ℕ) : TrAct e n 1 1 := fun X x z => by rw [one_smul, inv_one, one_smul]

theorem tr_mul {n : ℕ} {r r' : 𝒬.R J n} {g g' : ℋ} (h : TrAct e n r g) (h' : TrAct e n r' g') : TrAct e n (r * r') (g * g') :=
  fun X x z => by rw [mul_smul, h, h', mul_inv_rev, mul_smul]

theorem tr_inv {n : ℕ} {u : (𝒬.R J n)ˣ} {g : ℋ} (h : TrAct e n u g) :
    TrAct e n ((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) g⁻¹ := fun X x z => by
  have := h X (((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) • x) (g • z)
  rw [← mul_smul, Units.mul_inv, one_smul, inv_smul_smul] at this
  rw [inv_inv, ← this]

theorem tr_zpow {n : ℕ} {u : (𝒬.R J n)ˣ} {g : ℋ} (h : TrAct e n u g) (k : ℤ) :
    TrAct e n ((u ^ k : (𝒬.R J n)ˣ) : 𝒬.R J n) (g ^ k) := by
  induction k using Int.induction_on with
  | zero => simpa using tr_one (e := e) n
  | succ k ih => rw [zpow_add_one, zpow_add_one, Units.val_mul]; exact tr_mul ih h
  | pred k ih => rw [zpow_sub_one, zpow_sub_one, Units.val_mul]; exact tr_mul ih (tr_inv h)

theorem tr_prod {n : ℕ} {D ι : Type} [CommGroup D] (φ : D →* ℋ) (s : Finset ι) (r : ι → (𝒬.R J n)ˣ) (d : ι → D)
    (h : ∀ i ∈ s, TrAct e n (r i) (φ (d i))) : TrAct e n ((∏ i ∈ s, r i : (𝒬.R J n)ˣ) : 𝒬.R J n) (φ (∏ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tr_one (e := e) n
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, map_mul]
    exact tr_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tr_list {n : ℕ} {ι : Type} (L : List ι) (r : ι → 𝒬.R J n) (g : ι → ℋ) (h : ∀ i ∈ L, TrAct e n (r i) (g i)) :
    TrAct e n (L.map r).prod (L.map g).prod := by
  induction L with
  | nil => simpa using tr_one (e := e) n
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact tr_mul (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem a hi))

theorem trZ_opS_eq_sum₂ {S : Type} [CommRing S] {X : Type} [AddCommGroup X] [Module S X] (Y : Multiset ℋ) (f : Z → X) (z : Z) :
    trZ Z X (NormFunctor.opS S Y) f z = (Y.map fun h => f (h⁻¹ • z)).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons a Y ih =>
    simp only [NormFunctor.opS, Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, Pi.add_apply] at ih ⊢
    rw [ih, translate_single₂, one_smul]

variable (hC : IsC 𝒬 J Γ Z 𝒞 e)
include hC

theorem inv_K1 {n : ℕ} {X : ModuleCat.{0} A} (x : ((𝒞.F n).obj X).V) {k : ℋ}
    (hk : k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))) (z : Z) : e n X x (k • z) = e n X x z :=
  (hC.rng n X (e n X x)).1 ⟨x, rfl⟩ k hk z

theorem trAct_delta (n : ℕ) (y : PlaceRankIndex q m) : TrAct e n (𝒬.δ J n y) ((𝒬.D n).j (diamondElementPi (Λ.u n) y)) :=
  fun X x z => hC.dia n X y x z

theorem transfer_uOperator (n : ℕ) (y : PlaceRankIndex q m)
    (hD : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1)))
      {(𝒬.D n).j (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1)))}) :
    TrAct e n (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t J n (y.1, i) : 𝒬.R J n))
      ((𝒬.D n).j (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1)))) := fun X x z => by
  rw [hC.upOperator n X y x z _ hD, Multiset.map_singleton, Multiset.sum_singleton]

theorem tr_op (n : ℕ) (i : 𝒬.I n) (g k : ℋ) (hk : k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))
    (hop : NormFunctor.opS ℤ (𝒬.X n i) - MonoidAlgebra.single (g * k) (1 : ℤ) ∈ (Level.triv ℤ ((𝒬.D n).lev ⊥)).ideal) :
    TrAct e n (𝒬.op J n i) g := fun X x z => by
  have hf : e n X x ∈ subZ ℤ Z (CoefficientReduction Λ J n X) ((𝒬.D n).lev ⊥) := TranslationInvariantFunctions.mem_invariantFunctions_iff.2 fun k' hk' z' =>
    inv_K1 hC x (inf_le_inf_left _ (Subgroup.comap_mono bot_le) hk') z'
  rw [hC.operatorDatum n X i x z, ← trZ_opS_eq_sum₂ (S := ℤ), translate_congr_of_sub_mem hop hf, translate_single₂, one_smul, mul_inv_rev, mul_smul,
    inv_K1 hC x (inv_mem hk)]

end IntegralDuality.TranslationActionCentral

namespace IntegralDuality.TranslationActionCentral
open Classicality

theorem quo_fix {R Γ A : Type} [CommRing R] [Group Γ] [CommRing A] (G H : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (I : Ideal R)
    (hF : H = G ⋙ idealQuotientRepFunctor I) (r : R) (γ : Γ) (X : ModuleCat.{0} A) (h : ∀ x : (G.obj X).V, r • (G.obj X).ρ γ x = x)
    (y : (H.obj X).V) : r • (H.obj X).ρ γ y = y := by
  subst hF
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    have e1 : ((G ⋙ idealQuotientRepFunctor I).obj X).ρ γ (Submodule.Quotient.mk x) =
        (Submodule.Quotient.mk ((G.obj X).ρ γ x) : ((G ⋙ idealQuotientRepFunctor I).obj X).V) := rfl
    rw [e1]
    exact ((Submodule.Quotient.mk_smul _ r ((G.obj X).ρ γ x)).symm).trans (congrArg Submodule.Quotient.mk (h x))

theorem norm_fix {Γ A W : Type} {R : ℕ → Type} [∀ n, CommRing (R n)] [Group Γ] [CommRing A] [Group W] [Fintype W]
    [∀ n, MulSemiringAction W (R n)] {U : Ultrafilter ℕ} {ℰ : PrimeToPFunctor A Γ U R} {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W}
    {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V} {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V}
    (hD : IsNorm ℰ 𝒟 s i) (n : ℕ) (r : InvariantRing (R n) W) (γ : Γ) (X : ModuleCat.{0} A)
    (h : ∀ y : ((ℰ.F n).obj X).V, InvariantRing.val (R n) W r • ((ℰ.F n).obj X).ρ γ y = y) (v : ((𝒟.F n).obj X).V) :
    r • ((𝒟.F n).obj X).ρ γ v = v :=
  hD.inj n X (by rw [hD.lin, hD.rho, h])

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A}

theorem op_fix (n : ℕ) (w : NormFunctor.WQ q m) (i : 𝒬.I n) : w • 𝒬.op J n i = 𝒬.op J n i :=
  NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _

theorem t_fix (n : ℕ) (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) :
    Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w : 𝒬.R J n →* 𝒬.R J n) (𝒬.t J n z) = 𝒬.t J n (w • z) :=
  Units.ext (NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w z)

theorem d_fix (n : ℕ) (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) :
    Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w : 𝒬.R J n →* 𝒬.R J n) (𝒬.δ J n z) = 𝒬.δ J n (w • z) :=
  Units.ext (NormFunctor.DiamondLaurentRing.smul_del (NormFunctor.WQ q m) w z)

theorem cen_mem (n : ℕ) (lst : List (𝒬.I n)) (a b : Fin q → ℤ) :
    (lst.map (𝒬.op J n)).prod * ((∏ z, 𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1 : (𝒬.R J n)ˣ) : 𝒬.R J n) ∈
      FixedPoints.subring (𝒬.R J n) (NormFunctor.WQ q m) := by
  intro w
  change (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w) _ = _
  rw [map_mul, map_list_prod, List.map_map]
  congr 1
  · congr 1
    exact List.map_congr_left fun i _ => op_fix n w i
  · change ((Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w : 𝒬.R J n →* 𝒬.R J n)
      (∏ z, 𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1)) : 𝒬.R J n) = _
    rw [map_prod]
    have key : ∀ z : PlaceRankIndex q m, Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (𝒬.R J n) w : 𝒬.R J n →* 𝒬.R J n)
        (𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1) = 𝒬.t J n (w • z) ^ a (w • z).1 * 𝒬.δ J n (w • z) ^ b (w • z).1 :=
      fun z => by rw [map_mul, map_zpow, map_zpow, t_fix, d_fix]; rfl
    rw [Finset.prod_congr rfl fun z _ => key z]
    congr 1
    exact Fintype.prod_bijective (w • ·) (MulAction.bijective w) _ _ fun z => rfl
end

end IntegralDuality.TranslationActionCentral
end
end
section

open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open NormFunctor (LvJ IwahoriPowerSubgroupPi diamondElementPi piQ GQ HyperspecialFactorData)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality.DiagonalCentralTranslation

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}

abbrev LocalDiagonalEntries {p : ℕ} (v : Fin p → HeightOneSpectrum (𝓞 F)) (k : ℕ) : Type := ∀ i, Fin k → (TameTaylorWilesSystems.Fv (v i))ˣ

def singlePlaceEntries (i : Fin q) (x : Fin m → (TameTaylorWilesSystems.Fv (w i))ˣ) : LocalDiagonalEntries w m := Pi.mulSingle i x

theorem sQ_zpow (i : Fin q) (x : Fin m → (TameTaylorWilesSystems.Fv (w i))ˣ) (k : ℤ) : singlePlaceEntries i x ^ k = singlePlaceEntries i (x ^ k) := by
  unfold singlePlaceEntries; rw [Pi.mulSingle_zpow]

theorem sQ_prod (i : Fin q) (x : Fin m → Fin m → (TameTaylorWilesSystems.Fv (w i))ˣ) : ∏ j, singlePlaceEntries i (x j) = singlePlaceEntries i (∏ j, x j) :=
  (map_prod (MonoidHom.mulSingle (fun i => Fin m → (TameTaylorWilesSystems.Fv (w i))ˣ) i) x Finset.univ).symm

theorem sQ_univ (x : LocalDiagonalEntries w m) : ∏ i, singlePlaceEntries i (x i) = x := Finset.univ_prod_mulSingle x

def localDiagonalHom : LocalDiagonalEntries w m →* GQ w m where
  toFun d i := ⟨diagonal fun j => (d i j : TameTaylorWilesSystems.Fv (w i)), diagonal fun j => ((d i j)⁻¹ : (TameTaylorWilesSystems.Fv (w i))ˣ),
    by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
  map_one' := funext fun i => Units.ext (by simp)
  map_mul' d d' := funext fun i => Units.ext (by simp [diagonal_mul_diagonal])

theorem localDiagonalHom_val (d : LocalDiagonalEntries w m) (i : Fin q) :
    (localDiagonalHom d i).val = diagonal fun j => (d i j : TameTaylorWilesSystems.Fv (w i)) := rfl

theorem diagonalPowerOnSet_val {v : HeightOneSpectrum (𝓞 F)} (x : (TameTaylorWilesSystems.Fv v)ˣ) (S : Finset (Fin m)) :
    (TameTaylorWilesSystems.diagonalPowerOnSet x S).val = diagonal fun j => ((if j ∈ S then x else 1 : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) := by
  simp only [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂]
  congr 1
  funext j
  split_ifs <;> simp

theorem diamondElementPi_eq_localDiagonalHom (u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (y : Fin q × Fin m) :
    diamondElementPi u y = localDiagonalHom (singlePlaceEntries y.1 (Pi.mulSingle y.2 (u y.1))) := by
  funext i
  apply Units.ext
  rw [localDiagonalHom_val]
  by_cases h : i = y.1
  · subst h
    simp only [diamondElementPi, singlePlaceEntries, Pi.mulSingle_eq_same, NormFunctor.diagonalUnitAt, diagonalPowerOnSet_val]
    congr 1
    funext j
    by_cases hj : j = y.2
    · subst hj; simp
    · simp [hj]
  · simp [diamondElementPi, singlePlaceEntries, Pi.mulSingle_eq_of_ne h]

theorem piQ_univ_eq_localDiagonalHom (π : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) :
    piQ π i Finset.univ = localDiagonalHom (singlePlaceEntries i fun _ : Fin m => π i) := by
  funext i'
  apply Units.ext
  rw [localDiagonalHom_val]
  by_cases h : i' = i
  · subst h
    simp [piQ, singlePlaceEntries, diagonalPowerOnSet_val]
  · simp [piQ, singlePlaceEntries, Pi.mulSingle_eq_of_ne h]

theorem diagonalPowerOnSet_univ_eq_localDiagonalHom (x : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) :
    (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (x i) (Finset.univ : Finset (Fin m))) = localDiagonalHom (fun i _ => x i) := by
  funext i
  apply Units.ext
  rw [localDiagonalHom_val, diagonalPowerOnSet_val]
  simp

theorem prod_eq (π u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (a b : Fin q → ℤ) :
    (∏ i, singlePlaceEntries i (fun _ : Fin m => π i) ^ a i) * ∏ z : Fin q × Fin m, singlePlaceEntries z.1 (Pi.mulSingle z.2 (u z.1)) ^ b z.1 =
      fun i _ => π i ^ a i * u i ^ b i := by
  simp only [sQ_zpow, Fintype.prod_prod_type, sQ_prod, sQ_univ]
  have h : ∀ i, (∏ j : Fin m, Pi.mulSingle j (u i) ^ b i) = fun _ => u i ^ b i := fun i => by
    rw [← Finset.univ_prod_mulSingle (fun _ : Fin m => u i ^ b i)]
    exact Finset.prod_congr rfl fun j _ => by rw [Pi.mulSingle_zpow]
  funext i j
  simp [h]

theorem mul_piQ_univ_comm (π : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) (c : GQ w m) :
    c * piQ π i Finset.univ = piQ π i Finset.univ * c := by
  funext i'
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : i' = i
  · subst h
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    simp only [piQ, Pi.mulSingle_eq_same, diagonalPowerOnSet_val, Finset.mem_univ, if_true]
    refine Matrix.ext fun a b => ?_
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [piQ, Pi.mulSingle_eq_of_ne h]

theorem doubleCoset_singleton_of_central {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K) (J : Subgroup (GQ w m)) (g : GQ w m)
    (hg : ∀ c, c * g = g * c) : D.IsDoubleCosetList J g {D.j g} := by
  refine ⟨{g}, by simp, fun z hz => ?_, fun c hc => ⟨g, ⟨Finset.mem_singleton_self _, ?_⟩, fun z hz => Finset.mem_singleton.1 hz.1⟩⟩
  · rw [Finset.mem_singleton] at hz
    subst hz
    exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  · rw [hg, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hc

theorem firstS_top (hm : 0 < m) : TameTaylorWilesSystems.firstS m ((⟨m - 1, by omega⟩ : Fin m).val + 1) = Finset.univ := by
  ext j
  simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

end IntegralDuality.DiagonalCentralTranslation

namespace IntegralDuality.DiagonalCentralTranslation
open Classicality IntegralDuality.TranslationActionCentral IntegralDuality.CentralDoubleCosetGL

section gen
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}

theorem units_eq (n : ℕ) (a b : Fin q → ℤ) :
    (∏ z, 𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1 : (𝒬.R J n)ˣ) =
      (∏ i, (∏ j, 𝒬.t J n (i, j)) ^ a i) * ∏ z, 𝒬.δ J n z ^ b z.1 := by
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type (f := fun z => 𝒬.t J n z ^ a z.1)]
  simp [Finset.prod_zpow]

theorem tr_T (hC : IsC 𝒬 J Γ Z 𝒞 e) (hm : 0 < m) (n : ℕ) (a b : Fin q → ℤ) :
    TrAct e n ((∏ z, 𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1 : (𝒬.R J n)ˣ) : 𝒬.R J n)
      ((𝒬.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i ^ a i * Λ.u n i ^ b i) Finset.univ)) := by
  have hT : ∀ i, TrAct e n ((∏ j, 𝒬.t J n (i, j) : (𝒬.R J n)ˣ) : 𝒬.R J n)
      (((𝒬.D n).j.comp localDiagonalHom) (singlePlaceEntries i fun _ => Λ.π n i)) := by
    intro i
    have := transfer_uOperator hC n (i, ⟨m - 1, by omega⟩) (by
      rw [firstS_top hm]
      exact doubleCoset_singleton_of_central _ _ _ (mul_piQ_univ_comm _ _))
    rw [firstS_top hm, piQ_univ_eq_localDiagonalHom] at this
    simpa [Units.coe_prod] using this
  have hD : ∀ z : PlaceRankIndex q m, TrAct e n (𝒬.δ J n z : 𝒬.R J n) (((𝒬.D n).j.comp localDiagonalHom) (singlePlaceEntries z.1 (Pi.mulSingle z.2 (Λ.u n z.1)))) :=
    fun z => by
      have := trAct_delta hC n z
      rwa [diamondElementPi_eq_localDiagonalHom] at this
  have := tr_mul (tr_prod ((𝒬.D n).j.comp localDiagonalHom) Finset.univ (fun i => (∏ j, 𝒬.t J n (i, j)) ^ a i)
      (fun i => singlePlaceEntries i (fun _ => Λ.π n i) ^ a i) fun i _ => by rw [map_zpow]; exact tr_zpow (hT i) _)
    (tr_prod ((𝒬.D n).j.comp localDiagonalHom) Finset.univ (fun z => 𝒬.δ J n z ^ b z.1)
      (fun z => singlePlaceEntries z.1 (Pi.mulSingle z.2 (Λ.u n z.1)) ^ b z.1) fun z _ => by rw [map_zpow]; exact tr_zpow (hD z) _)
  rw [← map_mul, prod_eq, ← Units.val_mul, ← units_eq] at this
  rw [diagonalPowerOnSet_univ_eq_localDiagonalHom]
  exact this
end gen

section gl
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {A : Type} [CommRing A] {J : Ideal A}
  {𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ J n X)}

theorem cen_C (hC : IsC 𝒬 J (GLq L m) (AdelicGLBiSet L m) 𝒞 e) (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hm : 0 < m) (n : ℕ) (γ : Lˣ) (lst : List (𝒬.I n))
    (a b : Fin q → ℤ) (hl : ∀ i ∈ lst, (ix n i).2.1 = m)
    (hk : rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ) * ((lst.map fun i => localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹)).prod *
      (𝒬.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i ^ a i * Λ.u n i ^ b i) Finset.univ))⁻¹ ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))
    (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    ((lst.map (𝒬.op J n)).prod * ((∏ z, 𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1 : (𝒬.R J n)ˣ) : 𝒬.R J n)) •
      ((𝒞.F n).obj X).ρ (Matrix.GeneralLinearGroup.scalar (Fin m) γ) x = x := by
  apply hC.inj n X
  funext z
  have hops := tr_list (e := e) lst (𝒬.op J n) (fun i => localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹)) fun i hi => by
    obtain ⟨k, hk', hrel⟩ := op_rel hG n i (hl i hi)
    exact tr_op hC n i _ k hk' hrel
  rw [tr_mul hops (tr_T hC hm n a b) X _ z, hC.act, ← inv_K1 hC x hk z]
  refine congrArg (e n X x) ?_
  set R := rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ)
  set G := (lst.map fun i => localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹)).prod *
      (𝒬.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i ^ a i * Λ.u n i ^ b i) Finset.univ)
  have hc : Commute ((show GLa L m from z) * G) R⁻¹ := (Commute.inv_right (rat_cen L m γ _ : Commute _ R))
  show (rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ)⁻¹ * ((show GLa L m from z) * (MonoidHom.id _ G⁻¹)⁻¹) : GLa L m) =
    (show GLa L m from z) * (MonoidHom.id _ (R * G⁻¹))⁻¹
  rw [map_inv, MonoidHom.id_apply, MonoidHom.id_apply, inv_inv, _root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc]
  exact hc.eq.symm.trans (mul_assoc _ _ _)
end gl

end IntegralDuality.DiagonalCentralTranslation
end
end
