import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
section

open CategoryTheory IsDedekindDomain NumberField
open ArithmeticGroupCohomology (Level)
open Classicality (trZ subZ EquivariantFunctions)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.TranslationFunctionRepresentation

section gen
variable {S T ℋ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {X : Type} [AddCommGroup X] [Module S X]

theorem mem_subZ_iff {K : Subgroup ℋ} {f : Z → X} : f ∈ subZ S Z X K ↔ ∀ k ∈ K, ∀ z, f (k • z) = f z := by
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

theorem trZ_comp_linear_equivariant {Y : Type} [AddCommGroup Y] [Module S Y] (σ : X →ₗ[S] Y) (τ : Z → Z) (hτ : ∀ (h : ℋ) z, τ (h • z) = h • τ z)
    (x : MonoidAlgebra S ℋ) (f : Z → X) : trZ Z Y x (fun z => σ (f (τ z))) = fun z => σ (trZ Z X x f (τ z)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => funext z; simp
  | add x y hx hy => funext z; simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single h c => funext z; rw [Classicality.translate_single₂, Classicality.translate_single₂, map_smul, hτ]

variable {K : Subgroup ℋ} (a : (Level.triv S K).Act T)

theorem smul_val (t : T) (f : EquivariantFunctions a Z X) : (t • f).val = trZ Z X (a.op t) f.val := rfl

theorem fn_ext {f f' : EquivariantFunctions a Z X} (h : ∀ z, f.val z = f'.val z) : f = f' := Subtype.ext (funext h)

theorem C_smul_equivariantFunctions₂ {I : Type} (a : (Level.triv S K).Act (MvPolynomial I S)) (c : S) (f : EquivariantFunctions a Z X) :
    (MvPolynomial.C (σ := I) c • f).val = c • f.val := by
  have := a.alg c
  rw [MvPolynomial.algebraMap_eq] at this
  rw [smul_val]
  exact (Classicality.translate_congr_of_sub_mem this f.2).trans (by rw [AlgHom.commutes]; rfl)

def prePostComposition {Y : Type} [AddCommGroup Y] [Module S Y] (σ : X →ₗ[S] Y) (τ : Z → Z) (hτ : ∀ (h : ℋ) z, τ (h • z) = h • τ z) :
    EquivariantFunctions a Z X →ₗ[T] EquivariantFunctions a Z Y where
  toFun f := ⟨fun z => σ (f.val (τ z)), mem_subZ_iff.2 fun k hk z => by
    show σ (f.val (τ (k • z))) = σ (f.val (τ z))
    rw [hτ]; exact congrArg σ ((mem_subZ_iff.1 f.2) k hk (τ z))⟩
  map_add' f g := fn_ext a fun z => map_add σ _ _
  map_smul' t f := fn_ext a fun z => by
    show σ (trZ Z X (a.op t) f.val (τ z)) = trZ Z Y (a.op t) (fun z => σ (f.val (τ z))) z
    rw [trZ_comp_linear_equivariant σ τ hτ]

theorem prePostComposition_val {Y : Type} [AddCommGroup Y] [Module S Y] (σ : X →ₗ[S] Y) (τ : Z → Z)
    (hτ : ∀ (h : ℋ) z, τ (h • z) = h • τ z) (f : EquivariantFunctions a Z X) (z : Z) : (prePostComposition a σ τ hτ f).val z = σ (f.val (τ z)) := rfl
end gen

section lev
variable {S ℋ : Type} [CommRing S] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K)
  {I : Type} {Xs : I → Multiset ℋ} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
  (hs : IsSys a Xs) (hX : ∀ i, ∀ x ∈ Xs i, D.p x = 1)

theorem proj_eq_one_of_mem_lev_bot {k : ℋ} (hk : k ∈ D.lev ⊥) : D.p k = 1 := by
  simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot] at hk
  exact hk.2

theorem trans_mem {X : Type} [AddCommGroup X] [Module S X] (f : EquivariantFunctions a Z X) (h : GQ w m) :
    (fun z => f.val ((D.j h)⁻¹ • z)) ∈ subZ S Z X (D.lev ⊥) := mem_subZ_iff.2 fun k hk z => by
  show f.val ((D.j h)⁻¹ • k • z) = f.val ((D.j h)⁻¹ • z)
  have hc : Commute k (D.j h)⁻¹ := (D.cm k h (proj_eq_one_of_mem_lev_bot D hk)).inv_right
  rw [smul_smul, ← hc.eq, mul_smul]; exact (mem_subZ_iff.1 f.2) k hk _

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
def equivariantTranslationRep (X : Type) [AddCommGroup X] [Module S X] : Representation (MvPolynomial I S) (GQ w m) (EquivariantFunctions a Z X) where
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

theorem equivariantTranslationRep_val {X : Type} [AddCommGroup X] [Module S X] (h : GQ w m) (f : EquivariantFunctions a Z X) (z : Z) :
    (equivariantTranslationRep D a hs hX X h f).val z = f.val ((D.j h)⁻¹ • z) := rfl

theorem mem_fixS_equivariantTranslationRep {X : Type} [AddCommGroup X] [Module S X] (J : Subgroup (GQ w m)) (f : EquivariantFunctions a Z X) :
    f ∈ NormFunctor.fixedVectors₂ (equivariantTranslationRep D a hs hX X) J ↔ ∀ u ∈ J, ∀ z, f.val (D.j u • z) = f.val z := by
  simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h u hu z
    have := congrArg (fun f' : EquivariantFunctions a Z X => f'.val z) (h u⁻¹ (inv_mem hu))
    simp only [equivariantTranslationRep_val, map_inv, inv_inv] at this
    exact this
  · intro h u hu
    refine fn_ext a fun z => ?_
    rw [equivariantTranslationRep_val, ← map_inv]
    exact h _ (inv_mem hu) z
end lev

end NormFunctor.TranslationFunctionRepresentation
end
end
section

open IsDedekindDomain NumberField
open ArithmeticGroupCohomology (Level)
open Classicality (trZ subZ EquivariantFunctions)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.FunctionHeckeValues
open NormFunctor.TranslationFunctionRepresentation

section val
variable {S T ℋ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ℋ] {Z : Type} [MulAction ℋ Z]
  {X : Type} [AddCommGroup X] [Module S X] {K : Subgroup ℋ} (a : (Level.triv S K).Act T)
def equivariantFunctionsValAddHom : EquivariantFunctions a Z X →+ (Z → X) where
  toFun f := f.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_sum {ι : Type} (s : Finset ι) (φ : ι → EquivariantFunctions a Z X) : (∑ c ∈ s, φ c).val = ∑ c ∈ s, (φ c).val :=
  map_sum (equivariantFunctionsValAddHom a) φ s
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

theorem hkG_equivariantTranslationRep_val_eq_sum {X : Type} [AddCommGroup X] [Module S X] (J : Subgroup (GQ w m)) (g : GQ w m) (Y : Multiset ℋ)
    (hD : D.IsDoubleCosetList J g Y) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) (f : EquivariantFunctions a Z X) (hf : f ∈ fixedVectors₂ (equivariantTranslationRep D a hs hX X) J) (z : Z) :
    (hkG (equivariantTranslationRep D a hs hX X) J J g f).val z = (Y.map fun h => f.val (h⁻¹ • z)).sum := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  rw [mem_fixS_equivariantTranslationRep] at hf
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

section nat
open NormFunctor.IwahoriPowerInvariants NormFunctor.GeometricSumUnitOperators NormFunctor.UnitOperatorAction NormFunctor.DiamondLaurentRing
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N N' : Type} [CommRing T] [AddCommGroup N] [Module T N] [AddCommGroup N'] [Module T N']
  {ρ : Representation T (GQ w m) N} {ρ' : Representation T (GQ w m) N'} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ}
  (H : IwahoriLevelHypotheses ρ M ϖ u) (H' : IwahoriLevelHypotheses ρ' M ϖ u) (φ : N →ₗ[T] N') (hφ : ∀ h v, φ (ρ h v) = ρ' h (φ v))

include hφ in
theorem fix_map (J : Subgroup (GQ w m)) {v : N} (hv : v ∈ fixedVectors₂ ρ J) : φ v ∈ fixedVectors₂ ρ' J := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
  intro h hh
  rw [← hφ, hv h hh]

def iwahoriPowerFixedMap : IwahoriPowerFixed ρ M →ₗ[T] IwahoriPowerFixed ρ' M := φ.restrict fun v hv => fix_map φ hφ _ hv

theorem coe_iwahoriPowerFixedMap (x : IwahoriPowerFixed ρ M) : (iwahoriPowerFixedMap φ hφ x : N') = φ x := rfl

include hφ in
theorem hecke_natural (U V : Subgroup (GQ w m)) (g : GQ w m) [Finite (U ⧸ TameTaylorWilesSystems.cap U V g)] (v : N) :
    φ (hkG ρ U V g v) = hkG ρ' U V g (φ v) := by
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [hkG, hkG, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ => hφ _ _

include H in
theorem op_nat (g : GQ w m) (x : IwahoriPowerFixed ρ M) : iwahoriPowerFixedMap φ hφ (iwahoriPowerHeckeOp H g x) = iwahoriPowerHeckeOp H' g (iwahoriPowerFixedMap φ hφ x) := by
  have := (H.exact.1 (IwahoriPowerSubgroupPi w m M) (by simp) (IwahoriPowerSubgroupPi w m M) (by simp) g).1
  exact Subtype.ext (hecke_natural φ hφ _ _ g x)

theorem unit_nat (U : (Module.End T (IwahoriPowerFixed ρ M))ˣ) (U' : (Module.End T (IwahoriPowerFixed ρ' M))ˣ)
    (hU : ∀ x, iwahoriPowerFixedMap φ hφ ((U : Module.End T (IwahoriPowerFixed ρ M)) x) = (U' : Module.End T (IwahoriPowerFixed ρ' M)) (iwahoriPowerFixedMap φ hφ x)) (x) :
    iwahoriPowerFixedMap φ hφ (((U⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ) : Module.End T (IwahoriPowerFixed ρ M)) x) =
      ((U'⁻¹ : (Module.End T (IwahoriPowerFixed ρ' M))ˣ) : Module.End T (IwahoriPowerFixed ρ' M)) (iwahoriPowerFixedMap φ hφ x) := by
  have hinj : Function.Injective (U' : Module.End T (IwahoriPowerFixed ρ' M)) := fun y y' h => by
    have := congrArg (((U'⁻¹ : (Module.End T (IwahoriPowerFixed ρ' M))ˣ) : Module.End T (IwahoriPowerFixed ρ' M))) h
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, Module.End.one_apply] at this
  apply hinj
  rw [← hU, ← Module.End.mul_apply, ← Module.End.mul_apply, Units.mul_inv, Units.mul_inv, Module.End.one_apply,
    Module.End.one_apply]

include H in
theorem iwahoriPowerFixedMap_tEnd (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) :
    iwahoriPowerFixedMap φ hφ ((tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) x) = (tEnd H' z : Module.End T (IwahoriPowerFixed ρ' M)) (iwahoriPowerFixedMap φ hφ x) := by
  simp only [tEnd, Units.val_mul, Module.End.mul_apply]
  rw [uUnit_val, op_nat H H' φ hφ, unit_nat φ hφ _ _ (fun y => by rw [uUnit_val, uUnit_val]; exact op_nat H H' φ hφ _ y), uUnit_val]

include H in
theorem phi_nat (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (x : IwahoriPowerFixed ρ M) :
    iwahoriPowerFixedMap φ hφ (diamondLaurentAction H r x) = diamondLaurentAction H' r (iwahoriPowerFixedMap φ hφ x) := by
  haveI : NeZero M := ⟨H.posM.ne'⟩
  let S : Subalgebra T (DiamondLaurentAlgebra T (Fin q × Fin m) M) :=
    { carrier := {r | ∀ x, iwahoriPowerFixedMap φ hφ (diamondLaurentAction H r x) = diamondLaurentAction H' r (iwahoriPowerFixedMap φ hφ x)}
      mul_mem' := fun {r s} hr hs x => by
        show iwahoriPowerFixedMap φ hφ (diamondLaurentAction H (r * s) x) = diamondLaurentAction H' (r * s) (iwahoriPowerFixedMap φ hφ x)
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        exact (hr _).trans (congrArg _ (hs x))
      add_mem' := fun {r s} hr hs x => by
        show iwahoriPowerFixedMap φ hφ (diamondLaurentAction H (r + s) x) = diamondLaurentAction H' (r + s) (iwahoriPowerFixedMap φ hφ x)
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) (hr x) (hs x)
      algebraMap_mem' := fun c x => by
        show iwahoriPowerFixedMap φ hφ (diamondLaurentAction H (algebraMap T _ c) x) = diamondLaurentAction H' (algebraMap T _ c) (iwahoriPowerFixedMap φ hφ x)
        rw [phi_alg, phi_alg, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul] }
  have hS : S = ⊤ := NormFunctor.DiamondLaurentRing.sub_top S
    (fun z x => by
      show iwahoriPowerFixedMap φ hφ (diamondLaurentAction H _ x) = diamondLaurentAction H' _ (iwahoriPowerFixedMap φ hφ x)
      rw [phi_del, phi_del]; exact op_nat H H' φ hφ _ x)
    (fun z x => by
      show iwahoriPowerFixedMap φ hφ (diamondLaurentAction H _ x) = diamondLaurentAction H' _ (iwahoriPowerFixedMap φ hφ x)
      rw [phi_t, phi_t]; exact iwahoriPowerFixedMap_tEnd H H' φ hφ z x)
    (fun z x => by
      show iwahoriPowerFixedMap φ hφ (diamondLaurentAction H _ x) = diamondLaurentAction H' _ (iwahoriPowerFixedMap φ hφ x)
      rw [diamondLaurentAction_tUnit_inv, diamondLaurentAction_tUnit_inv]; exact unit_nat φ hφ _ _ (iwahoriPowerFixedMap_tEnd H H' φ hφ z) x)
  have : r ∈ S := hS ▸ Algebra.mem_top
  exact this x
end nat

end NormFunctor.FunctionHeckeValues
end
end
section

open CategoryTheory IsDedekindDomain NumberField
open ArithmeticGroupCohomology (Level)
open Classicality (trZ subZ EquivariantFunctions AuxiliaryLocalData GlobalLevelData CoefficientReduction moduleReductionFunctor)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.LevelFunctorAction
open NormFunctor.TranslationFunctionRepresentation NormFunctor.FunctionHeckeValues NormFunctor.IwahoriPowerInvariants NormFunctor.UnitOperatorAction

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
  (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z]

def heckeActionAwayFromQ (n : ℕ) : (Level.triv (A ⧸ J ^ Λ.κ n) ((𝒬.D n).lev ⊥)).Act (𝒬.T J n) := (𝒬.sys n (A ⧸ J ^ Λ.κ n)).choose

theorem hsSys (n : ℕ) : IsSys (heckeActionAwayFromQ 𝒬 J n) (𝒬.X n) := (𝒬.sys n (A ⧸ J ^ Λ.κ n)).choose_spec

abbrev FnX (n : ℕ) (X : ModuleCat.{0} A) : Type := EquivariantFunctions (heckeActionAwayFromQ 𝒬 J n) Z (CoefficientReduction Λ J n X)

def levelTranslationRep₂ (n : ℕ) (X : ModuleCat.{0} A) : Representation (𝒬.T J n) (GQ (Λ.w n) m) (FnX 𝒬 J Z n X) :=
  equivariantTranslationRep (𝒬.D n) (heckeActionAwayFromQ 𝒬 J n) (hsSys 𝒬 J n) (𝒬.away n) _

def Good : Prop := 0 < m ∧ ∀ n, ((l ^ n : ℕ) : 𝒬.T J n) = 0

variable [Fact l.Prime]

theorem hypL_levelTranslationRep (hg : Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) : IwahoriLevelHypotheses (levelTranslationRep₂ 𝒬 J Z n X) (l ^ n) (Λ.π n) (Λ.u n) := by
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

def IwahoriPowerInvariantValues (hg : Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) : Type := IwahoriPowerFixed (levelTranslationRep₂ 𝒬 J Z n X) (l ^ n)

instance (hg : Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) : AddCommGroup (IwahoriPowerInvariantValues 𝒬 J Z hg n X) :=
  inferInstanceAs (AddCommGroup (IwahoriPowerFixed (levelTranslationRep₂ 𝒬 J Z n X) (l ^ n)))

instance (hg : Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) : Module (𝒬.R J n) (IwahoriPowerInvariantValues 𝒬 J Z hg n X) :=
  Module.compHom (IwahoriPowerFixed (levelTranslationRep₂ 𝒬 J Z n X) (l ^ n)) (diamondLaurentAction (hypL_levelTranslationRep 𝒬 J Z hg n X))

variable {𝒬 J Z}

def toInvariantVector {hg : Good 𝒬 J} {n : ℕ} {X : ModuleCat.{0} A} (v : IwahoriPowerInvariantValues 𝒬 J Z hg n X) : ↥(IwahoriPowerFixed (levelTranslationRep₂ 𝒬 J Z n X) (l ^ n)) := v

def evV {hg : Good 𝒬 J} {n : ℕ} {X : ModuleCat.{0} A} (v : IwahoriPowerInvariantValues 𝒬 J Z hg n X) : Z → CoefficientReduction Λ J n X := (toInvariantVector v).1.val

theorem evV_ext {hg : Good 𝒬 J} {n : ℕ} {X : ModuleCat.{0} A} {v v' : IwahoriPowerInvariantValues 𝒬 J Z hg n X} (h : ∀ z, evV v z = evV v' z) :
    v = v' := Subtype.ext (fn_ext (heckeActionAwayFromQ 𝒬 J n) (f := (toInvariantVector v).1) (f' := (toInvariantVector v').1) h)

variable (𝒬 J Z)

def postcomposeReduction (n : ℕ) {X Y : ModuleCat.{0} A} (φ : X ⟶ Y) : FnX 𝒬 J Z n X →ₗ[𝒬.T J n] FnX 𝒬 J Z n Y :=
  prePostComposition (heckeActionAwayFromQ 𝒬 J n) ((moduleReductionFunctor (J ^ Λ.κ n)).map φ).hom id (fun _ _ => rfl)

theorem postcomposeReduction_levelTranslationRep (n : ℕ) {X Y : ModuleCat.{0} A} (φ : X ⟶ Y) (h : GQ (Λ.w n) m) (v : FnX 𝒬 J Z n X) :
    postcomposeReduction 𝒬 J Z n φ (levelTranslationRep₂ 𝒬 J Z n X h v) = levelTranslationRep₂ 𝒬 J Z n Y h (postcomposeReduction 𝒬 J Z n φ v) := rfl

def groupTranslation (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) : FnX 𝒬 J Z n X →ₗ[𝒬.T J n] FnX 𝒬 J Z n X :=
  prePostComposition (heckeActionAwayFromQ 𝒬 J n) LinearMap.id (γ⁻¹ • ·) (fun h z => smul_comm γ⁻¹ h z)

theorem groupTranslation_levelTranslationRep (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (h : GQ (Λ.w n) m) (v : FnX 𝒬 J Z n X) :
    groupTranslation 𝒬 J Γ Z n X γ (levelTranslationRep₂ 𝒬 J Z n X h v) = levelTranslationRep₂ 𝒬 J Z n X h (groupTranslation 𝒬 J Γ Z n X γ v) := fn_ext _ fun z => by
  show v.val (((𝒬.D n).j h)⁻¹ • γ⁻¹ • z) = v.val (γ⁻¹ • ((𝒬.D n).j h)⁻¹ • z)
  rw [← smul_comm γ⁻¹ ((𝒬.D n).j h)⁻¹ z]

variable (hg : Good 𝒬 J)

def invariantValuesMap (n : ℕ) {X Y : ModuleCat.{0} A} (φ : X ⟶ Y) : IwahoriPowerInvariantValues 𝒬 J Z hg n X →ₗ[𝒬.R J n] IwahoriPowerInvariantValues 𝒬 J Z hg n Y where
  toFun v := iwahoriPowerFixedMap (postcomposeReduction 𝒬 J Z n φ) (postcomposeReduction_levelTranslationRep 𝒬 J Z n φ) v
  map_add' v v' := map_add _ v v'
  map_smul' r v := phi_nat (hypL_levelTranslationRep 𝒬 J Z hg n X) (hypL_levelTranslationRep 𝒬 J Z hg n Y) _ _ r v

def invariantValuesRep (n : ℕ) (X : ModuleCat.{0} A) : Representation (𝒬.R J n) Γ (IwahoriPowerInvariantValues 𝒬 J Z hg n X) where
  toFun γ :=
    { toFun := fun v => iwahoriPowerFixedMap (groupTranslation 𝒬 J Γ Z n X γ) (groupTranslation_levelTranslationRep 𝒬 J Γ Z n X γ) v
      map_add' := fun v v' => map_add _ v v'
      map_smul' := fun r v => phi_nat (hypL_levelTranslationRep 𝒬 J Z hg n X) (hypL_levelTranslationRep 𝒬 J Z hg n X) _ _ r v }
  map_one' := LinearMap.ext fun v => evV_ext fun z => by
    show evV v ((1 : Γ)⁻¹ • z) = evV v z
    rw [inv_one, one_smul]
  map_mul' x y := LinearMap.ext fun v => evV_ext fun z => by
    show evV v ((x * y)⁻¹ • z) = evV v (y⁻¹ • x⁻¹ • z)
    rw [mul_inv_rev, mul_smul]

theorem evV_invariantValuesMap (n : ℕ) {X Y : ModuleCat.{0} A} (φ : X ⟶ Y) (v : IwahoriPowerInvariantValues 𝒬 J Z hg n X) (z : Z) :
    evV (invariantValuesMap 𝒬 J Z hg n φ v) z = ((moduleReductionFunctor (J ^ Λ.κ n)).map φ).hom (evV v z) := rfl

theorem evV_invariantValuesRep (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v : IwahoriPowerInvariantValues 𝒬 J Z hg n X) (z : Z) :
    evV (invariantValuesRep 𝒬 J Γ Z hg n X γ v) z = evV v (γ⁻¹ • z) := rfl

def lvF (n : ℕ) : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ where
  obj X := Rep.of (invariantValuesRep 𝒬 J Γ Z hg n X)
  map φ := Rep.ofHom ⟨invariantValuesMap 𝒬 J Z hg n φ, fun γ => LinearMap.ext fun v => rfl⟩
  map_id X := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    change invariantValuesMap 𝒬 J Z hg n (𝟙 X) v = v
    exact evV_ext fun z => by rw [evV_invariantValuesMap, CategoryTheory.Functor.map_id]; rfl))
  map_comp φ ψ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    change invariantValuesMap 𝒬 J Z hg n (φ ≫ ψ) v = invariantValuesMap 𝒬 J Z hg n ψ (invariantValuesMap 𝒬 J Z hg n φ v)
    exact evV_ext fun z => by rw [evV_invariantValuesMap, evV_invariantValuesMap, evV_invariantValuesMap, CategoryTheory.Functor.map_comp]; rfl))

end NormFunctor.LevelFunctorAction
end
end
section

open CategoryTheory IsDedekindDomain NumberField
open ArithmeticGroupCohomology (Level)
open Classicality (trZ subZ EquivariantFunctions AuxiliaryLocalData GlobalLevelData CoefficientReduction moduleReductionFunctor PrimeToPFunctor fm)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.LevelFunctionEvaluation
open NormFunctor.TranslationFunctionRepresentation NormFunctor.FunctionHeckeValues NormFunctor.IwahoriPowerInvariants NormFunctor.UnitOperatorAction NormFunctor.LevelFunctorAction

theorem iwahoriPowerSubgroupPi_le_maximalCompactAtQ {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m M : ℕ} :
    IwahoriPowerSubgroupPi w m M ≤ MaximalCompactAtQ w m := fun g hg =>
  (Subgroup.mem_pi _).2 fun i hi => NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ (Subgroup.mem_inf.1 ((Subgroup.mem_pi _).1 hg i hi)).1

section red
variable {A : Type} [CommRing A] (I : Ideal A)

theorem red_mk {X Y : ModuleCat.{0} A} (φ : X ⟶ Y) (x : X) :
    ((moduleReductionFunctor I).map φ).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.hom x) := rfl

theorem red_add {X Y : ModuleCat.{0} A} (φ ψ : X ⟶ Y) (x : (moduleReductionFunctor I).obj X) :
    ((moduleReductionFunctor I).map (φ + ψ)).hom x = ((moduleReductionFunctor I).map φ).hom x + ((moduleReductionFunctor I).map ψ).hom x := by
  induction x using Submodule.Quotient.induction_on; rfl

theorem red_smul {M : Type} [AddCommGroup M] [Module A M] (a : A) (x : (moduleReductionFunctor I).obj (ModuleCat.of A M)) :
    ((moduleReductionFunctor I).map (ModuleCat.ofHom (a • LinearMap.id : M →ₗ[A] M))).hom x = Ideal.Quotient.mk I a • x := by
  induction x using Submodule.Quotient.induction_on
  rfl
end red

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A}
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z] [Fact l.Prime] {hg : Good 𝒬 J}

theorem evV_smul_of_mem_lev {n : ℕ} {X : ModuleCat.{0} A} (v : IwahoriPowerInvariantValues 𝒬 J Z hg n X) :
    ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, evV v (k • z) = evV v z := by
  intro k hk z
  have hk' := Subgroup.mem_inf.1 hk
  have hu : (𝒬.D n).p k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) := Subgroup.mem_comap.1 hk'.2
  have h0 : k * ((𝒬.D n).j ((𝒬.D n).p k))⁻¹ ∈ (𝒬.D n).lev ⊥ := by
    refine Subgroup.mem_inf.2 ⟨mul_mem hk'.1 (inv_mem ((𝒬.D n).jK _ (iwahoriPowerSubgroupPi_le_maximalCompactAtQ hu))), Subgroup.mem_comap.2 ?_⟩
    rw [map_mul, map_inv, (𝒬.D n).pj, mul_inv_cancel]; exact Subgroup.one_mem _
  have e : k • z = (k * ((𝒬.D n).j ((𝒬.D n).p k))⁻¹) • ((𝒬.D n).j ((𝒬.D n).p k) • z) := by
    rw [smul_smul, inv_mul_cancel_right]
  rw [e]
  exact ((mem_subZ_iff.1 (toInvariantVector v).1.2) _ h0 _).trans
    ((mem_fixS_equivariantTranslationRep (𝒬.D n) (heckeActionAwayFromQ 𝒬 J n) (hsSys 𝒬 J n) (𝒬.away n) _ _).1 (toInvariantVector v).2 _ hu z)

variable (hg) in
def mkVal {n : ℕ} {X : ModuleCat.{0} A} (f : Z → CoefficientReduction Λ J n X)
    (hf : ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, f (k • z) = f z) : IwahoriPowerInvariantValues 𝒬 J Z hg n X :=
  (⟨⟨f, mem_subZ_iff.2 fun k hk z => hf k (inf_le_inf_left _ (Subgroup.comap_mono bot_le) hk) z⟩,
    (mem_fixS_equivariantTranslationRep (𝒬.D n) (heckeActionAwayFromQ 𝒬 J n) (hsSys 𝒬 J n) (𝒬.away n) _ _).2 fun u hu z =>
      hf _ (Subgroup.mem_inf.2 ⟨(𝒬.D n).jK u (iwahoriPowerSubgroupPi_le_maximalCompactAtQ hu), Subgroup.mem_comap.2 (by rw [(𝒬.D n).pj]; exact hu)⟩) z⟩ :
    IwahoriPowerFixed (levelTranslationRep₂ 𝒬 J Z n X) (l ^ n))

theorem evV_mkVal {n : ℕ} {X : ModuleCat.{0} A} (f : Z → CoefficientReduction Λ J n X) (hf) : evV (mkVal hg f hf) = f := rfl

theorem evV_add {n : ℕ} {X : ModuleCat.{0} A} (v v' : IwahoriPowerInvariantValues 𝒬 J Z hg n X) (z : Z) : evV (v + v') z = evV v z + evV v' z := rfl

theorem evV_zero {n : ℕ} {X : ModuleCat.{0} A} (z : Z) : evV (0 : IwahoriPowerInvariantValues 𝒬 J Z hg n X) z = 0 := rfl

theorem evV_scalar_smul {n : ℕ} {X : ModuleCat.{0} A} (a : A) (v : IwahoriPowerInvariantValues 𝒬 J Z hg n X) (z : Z) :
    evV (𝒬.o J n a • v) z = Ideal.Quotient.mk (J ^ Λ.κ n) a • evV v z := by
  change evV (diamondLaurentAction (hypL_levelTranslationRep 𝒬 J Z hg n X) (algebraMap (𝒬.T J n) (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))
    (MvPolynomial.C (Ideal.Quotient.mk (J ^ Λ.κ n) a))) (toInvariantVector v)) z = _
  rw [phi_alg, Module.algebraMap_end_apply]
  exact congrFun (C_smul_equivariantFunctions₂ (heckeActionAwayFromQ 𝒬 J n) _ (toInvariantVector v).1) z

end NormFunctor.LevelFunctionEvaluation
end
end
section

open CategoryTheory IsDedekindDomain NumberField
open Classicality (AuxiliaryLocalData GlobalLevelData CoefficientReduction moduleReductionFunctor PrimeToPFunctor fm)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.PrimeToPLevelFunctor
open NormFunctor.TranslationFunctionRepresentation NormFunctor.LevelFunctorAction NormFunctor.LevelFunctionEvaluation

section red
variable {A : Type} [CommRing A] (I : Ideal A) {M N L : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup L] [Module A L] (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L)

theorem red_inj (hJ : (I • ⊤ : Submodule A N) = ⊥) (hφ : Function.Injective φ) :
    Function.Injective ((moduleReductionFunctor I).map (ModuleCat.ofHom φ)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change Submodule.Quotient.mk (φ x) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, hJ, Submodule.mem_bot] at hx
    rw [hφ (hx.trans (map_zero φ).symm)]
    rfl

theorem red_surj (hψ : Function.Surjective ψ) : Function.Surjective ((moduleReductionFunctor I).map (ModuleCat.ofHom ψ)).hom := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y =>
    obtain ⟨x, rfl⟩ := hψ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem red_exact (hJ : (I • ⊤ : Submodule A N) = ⊥) (hψ : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    Function.Exact ((moduleReductionFunctor I).map (ModuleCat.ofHom φ)).hom ((moduleReductionFunctor I).map (ModuleCat.ofHom ψ)).hom := by
  have hL : (I • ⊤ : Submodule A L) = ⊥ := by
    have : (⊤ : Submodule A L) = (⊤ : Submodule A N).map ψ := by rw [Submodule.map_top, LinearMap.range_eq_top.2 hψ]
    rw [this, ← Submodule.map_smul'', hJ, Submodule.map_bot]
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y =>
    constructor
    · intro h
      change Submodule.Quotient.mk (ψ y) = 0 at h
      rw [Submodule.Quotient.mk_eq_zero, hL, Submodule.mem_bot] at h
      obtain ⟨x, rfl⟩ := (hex y).1 h
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (ψ (φ x)) = 0
        rw [hex.apply_apply_eq_zero, Submodule.Quotient.mk_zero]
end red

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
  (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z] [Fact l.Prime] (hg : Good 𝒬 J)

theorem exactV (n : ℕ) (M N L : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L]
    [Module A L] (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L) (hJ : (J ^ Λ.κ n • ⊤ : Submodule A N) = ⊥) (hφ : Function.Injective φ)
    (hψ : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    Function.Injective (fm (lvF 𝒬 J Γ Z hg n) φ) ∧ Function.Surjective (fm (lvF 𝒬 J Γ Z hg n) ψ) ∧
      Function.Exact (fm (lvF 𝒬 J Γ Z hg n) φ) (fm (lvF 𝒬 J Γ Z hg n) ψ) := by
  have r3 := red_exact (J ^ Λ.κ n) φ ψ hJ hψ hex
  refine ⟨fun v v' h => evV_ext (hg := hg) (n := n) (X := ModuleCat.of A M) (v := v) (v' := v') fun z =>
    red_inj (J ^ Λ.κ n) φ hJ hφ (congrArg (fun u : IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A N) => evV u z) h), fun w => ?_,
    fun v => ⟨fun h => ?_, ?_⟩⟩
  · let s := Function.surjInv (red_surj (J ^ Λ.κ n) ψ hψ)
    refine ⟨mkVal hg (fun z => s (evV (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A L) from w) z)) fun k hk z => by
      exact congrArg s (evV_smul_of_mem_lev (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A L) from w) k hk z), ?_⟩
    exact evV_ext (hg := hg) fun z => Function.surjInv_eq (red_surj (J ^ Λ.κ n) ψ hψ) _
  · have hz : ∀ z, ((moduleReductionFunctor (J ^ Λ.κ n)).map (ModuleCat.ofHom ψ)).hom (evV (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A N) from v) z) = 0 :=
      fun z => congrArg (fun u : IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A L) => evV u z) h
    let g := fun z => Function.invFun ((moduleReductionFunctor (J ^ Λ.κ n)).map (ModuleCat.ofHom φ)).hom
      (evV (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A N) from v) z)
    refine ⟨mkVal hg g fun k hk z => by
      exact congrArg (Function.invFun ((moduleReductionFunctor (J ^ Λ.κ n)).map (ModuleCat.ofHom φ)).hom)
        (evV_smul_of_mem_lev (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A N) from v) k hk z), ?_⟩
    exact evV_ext (hg := hg) fun z => Function.invFun_eq ((r3 _).1 (hz z))
  · rintro ⟨u, rfl⟩
    exact evV_ext (hg := hg) fun z => (r3 _).2 ⟨_, rfl⟩

def primeToPFunctorIwahoriPowerLevel : PrimeToPFunctor A Γ U (𝒬.R J) where
  s := 𝒬.o J
  I := J
  κ := Λ.κ
  lim := Λ.lim
  F := lvF 𝒬 J Γ Z hg
  add n := ⟨fun {X Y f g} => Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    change invariantValuesMap 𝒬 J Z hg n (f + g) v = invariantValuesMap 𝒬 J Z hg n f v + invariantValuesMap 𝒬 J Z hg n g v
    exact evV_ext (hg := hg) fun z => red_add (J ^ Λ.κ n) f g (evV (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from v) z)))⟩
  smul n M _ _ a v := by
    change invariantValuesMap 𝒬 J Z hg n (ModuleCat.ofHom (a • LinearMap.id)) v = 𝒬.o J n a • v
    exact evV_ext (hg := hg) fun z => (red_smul (J ^ Λ.κ n) a (evV (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A M) from v) z)).trans
      (evV_scalar_smul a (show IwahoriPowerInvariantValues 𝒬 J Z hg n (ModuleCat.of A M) from v) z).symm
  exact n M N L _ _ _ _ _ _ φ ψ hfin hJ hφ hψ hex := exactV 𝒬 J Γ Z hg n M N L φ ψ hJ hφ hψ hex

end NormFunctor.PrimeToPLevelFunctor
end
end
section

open CategoryTheory IsDedekindDomain NumberField
open ArithmeticGroupCohomology (Level)
open Classicality (trZ subZ EquivariantFunctions AuxiliaryLocalData GlobalLevelData CoefficientReduction moduleReductionFunctor PrimeToPFunctor IsC)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.LevelFunctorEvaluationHom
open NormFunctor.TranslationFunctionRepresentation NormFunctor.FunctionHeckeValues NormFunctor.LevelFunctorAction NormFunctor.LevelFunctionEvaluation NormFunctor.PrimeToPLevelFunctor NormFunctor.IwahoriPowerInvariants NormFunctor.UnitOperatorAction

theorem trZ_opS_eq_sum {S ℋ Z X : Type} [CommRing S] [Group ℋ] [MulAction ℋ Z] [AddCommGroup X] [Module S X] (Y : Multiset ℋ)
    (f : Z → X) (z : Z) : trZ Z X (NormFunctor.opS S Y) f z = (Y.map fun h => f (h⁻¹ • z)).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons y s ih =>
    simp only [NormFunctor.opS, Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, Pi.add_apply, Classicality.translate_single₂,
      one_smul] at ih ⊢
    rw [ih]

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
  (Γ Z : Type) [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z] [Fact l.Prime] (hg : Good 𝒬 J)

def evHom (n : ℕ) (X : ModuleCat.{0} A) : ((lvF 𝒬 J Γ Z hg n).obj X).V →+ (Z → CoefficientReduction Λ J n X) where
  toFun v := evV (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isCLev : IsC 𝒬 J Γ Z (primeToPFunctorIwahoriPowerLevel 𝒬 J Γ Z hg) (evHom 𝒬 J Γ Z hg) where
  I := rfl
  κ := rfl
  s _ := rfl
  inj n X v v' h := evV_ext (hg := hg) (congrFun h)
  rng n X f := ⟨by rintro ⟨v, rfl⟩; exact evV_smul_of_mem_lev (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from v), fun hf => ⟨mkVal hg f hf, rfl⟩⟩
  nat n X Y φ x z := rfl
  act n X γ x z := rfl
  operatorDatum n X i x z := by
    change evV (diamondLaurentAction (hypL_levelTranslationRep 𝒬 J Z hg n X) (algebraMap (𝒬.T J n) (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))
      (MvPolynomial.X i)) (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x))) z = _
    rw [phi_alg, Module.algebraMap_end_apply]
    change trZ Z _ ((heckeActionAwayFromQ 𝒬 J n).op (MvPolynomial.X i)) (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x)).1.val z = _
    erw [Classicality.translate_congr_of_sub_mem (hsSys 𝒬 J n i) (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x)).1.2]
    exact trZ_opS_eq_sum _ _ z
  dia n X y x z := by
    change evV (diamondLaurentAction (hypL_levelTranslationRep 𝒬 J Z hg n X) (NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit y : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))ˣ)
      (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x))) z = _
    rw [phi_del]
    exact congrArg (fun f : FnX 𝒬 J Z n X => f.val z) (diamondOperator_apply (hypL_levelTranslationRep 𝒬 J Z hg n X) y (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x)))
  upOperator n X y x z Y hD := by
    have H := hypL_levelTranslationRep 𝒬 J Z hg n X
    change evV (diamondLaurentAction H (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1),
      ((NormFunctor.DiamondLaurentRing.tUnit (y.1, i) : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n))ˣ) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Fin q × Fin m) (l ^ n)))
      (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x))) z = _
    rw [NormFunctor.DiamondAlgebraGeneratorsFreeness.map_prod_units_telescope H y.1 (y.2.val + 1) y.2.isLt, uUnit_val]
    have hfin := (H.exact.1 (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp)
      (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1)))).1
    exact hkG_equivariantTranslationRep_val_eq_sum (𝒬.D n) (heckeActionAwayFromQ 𝒬 J n) (hsSys 𝒬 J n) (𝒬.away n) _ _ Y hD hfin (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x)).1
      (toInvariantVector (show IwahoriPowerInvariantValues 𝒬 J Z hg n X from x)).2 z

end NormFunctor.LevelFunctorEvaluationHom

namespace NormFunctor.C
open NormFunctor.LevelFunctorAction NormFunctor.PrimeToPLevelFunctor NormFunctor.LevelFunctorEvaluationHom

theorem cEx_holds : Classicality.T.CEx := by
  unfold Classicality.T.CEx Classicality.T.ForallFunctionSpaceSetting
  intro l _ h
  refine ⟨id, ?_⟩
  intro E hfd A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ _ 𝒬 hη hO hm hslow htame
  have hlJ : ((l : ℕ) : A) ∈ J := by
    have := hO ((l : ℕ) : LocalLiftingRing.OE E) (by rw [Subring.coe_natCast]; exact LocalLiftingRing.B.norm_p)
    rwa [map_natCast] at this
  have hlp : ∀ n, ((l ^ n : ℕ) : A) ∈ J ^ Λ.κ n := by
    intro n
    rw [Nat.cast_pow]
    rcases hslow n with h0 | hle
    · rw [h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · have e : (l : A) ^ n = (l : A) ^ Λ.κ n * (l : A) ^ (n - Λ.κ n) := by
        rw [← pow_add, Nat.add_sub_cancel' (show Λ.κ n ≤ n from hle)]
      rw [e]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hlJ _)
  have hg : Good 𝒬 J := ⟨hm, fun n => by
    have e : ((l ^ n : ℕ) : 𝒬.T J n) = MvPolynomial.C (Ideal.Quotient.mk (J ^ Λ.κ n) ((l ^ n : ℕ) : A)) := by
      rw [map_natCast, map_natCast]
    rw [e, Ideal.Quotient.eq_zero_iff_mem.2 (hlp n), map_zero]⟩
  exact ⟨primeToPFunctorIwahoriPowerLevel 𝒬 J Γ Z hg, evHom 𝒬 J Γ Z hg, isCLev 𝒬 J Γ Z hg⟩

end NormFunctor.C
end
end
