import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.TraceKernelWeylAction
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence DeepLevelModule TraceToIwahoriLevel SphericalLevelModule LevelModuleComparison

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
  {A : Type} [CommRing A] {a : A →+* T} (HC : CoinductionHypotheses ρ M u a)
include H HC

theorem tr_ker (v : IwahoriPowerFixed ρ M) (hv : (v : N) ∈ kerS ρ M u) : traceToIwahori v = 0 := by
  have := HC.kerT ⊥ v v.2
  rw [Ideal.map_bot, Submodule.bot_smul, Submodule.bot_smul, bot_sup_eq, Submodule.mem_bot] at this
  exact this.2 hv

theorem sphericalModuleEquiv_symm_smul (c : T) (v : fixedVectors₂ ρ (MaximalCompactAtQ w m)) :
    (sphericalModuleEquiv H HC).symm (c • v) = (C c : MvPolynomial (Fin q × Fin m) T) • (sphericalModuleEquiv H HC).symm v := by
  apply (sphericalModuleEquiv H HC).injective
  rw [sphericalModuleEquiv_smul, psi_C, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Module.algebraMap_end_apply]

theorem mk_cRid (𝔠 : Ideal A) :
    (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriLevelQuotient H)) =
      (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)).map (dSub H).mkQ := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]

theorem inc_inj (𝔠 : Ideal A) (y : SphericalModule H HC)
    (hy : sphericalToIwahoriQuotient H HC y ∈ (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriLevelQuotient H))) :
    y ∈ (𝔠.map ((C : T →+* MvPolynomial (Fin q × Fin m) T).comp a) • ⊤ : Submodule (MvPolynomial (Fin q × Fin m) T) (SphericalModule H HC)) := by
  rw [mk_cRid H HC] at hy
  obtain ⟨x₀, hx₀, e0⟩ := hy
  obtain ⟨x, hx⟩ := ex_pre H HC y
  rw [inc_mk H HC y x hx] at e0
  have e1 := (quotient_mk_eq_iff_trace_eq H HC x₀ x).1 e0
  have h1 := traceToSpherical_mem_of_mem_extendedIdeal_smul H 𝔠 x₀ hx₀
  rw [e1, hx] at h1
  have h2 := mem_sub (𝔠.map a) _ (HC.satK 𝔠 _ (sphericalModuleEquiv H HC y).2 h1)
  have : y = (sphericalModuleEquiv H HC).symm (sphericalModuleEquiv H HC y) := by simp
  rw [this]
  refine Submodule.smul_induction_on (p := fun v => (sphericalModuleEquiv H HC).symm v ∈ (𝔠.map ((C : T →+* MvPolynomial (Fin q × Fin m) T).comp a) • ⊤ :
    Submodule (MvPolynomial (Fin q × Fin m) T) (SphericalModule H HC))) h2 ?_ ?_
  · intro r hr n _
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨c, hc, rfl⟩ := hr
      rw [sphericalModuleEquiv_symm_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem ((C : T →+* MvPolynomial (Fin q × Fin m) T).comp a) hc) Submodule.mem_top
    | zero => rw [zero_smul, map_zero]; exact Submodule.zero_mem _
    | add r s _ _ hr hs => rw [add_smul, map_add]; exact Submodule.add_mem _ hr hs
    | smul c r _ hr => rw [smul_eq_mul, mul_smul, sphericalModuleEquiv_symm_smul]; exact Submodule.smul_mem _ _ hr
  · intro x y hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
theorem inv_ex (𝔠 𝔠' : Ideal A) (h2 : ∀ c, 2 * c ∈ 𝔠 → c ∈ 𝔠') (x : IwahoriPowerModule H)
    (hx : ∀ σ : WQ q m, sMap H σ x - x ∈ ((diamondAugmentationIdeal (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) ⊔
      cRid (M := M) (q := q) (m := m) (a := a) 𝔠) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H))) :
    ∃ y, (Submodule.Quotient.mk x : IwahoriLevelQuotient H) - sphericalToIwahoriQuotient H HC y ∈
      (cRid (M := M) (q := q) (m := m) (a := a) 𝔠' • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriLevelQuotient H)) := by
  have hX : ∀ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) - traceToIwahori (iwahoriPowerModuleEquiv H x) ∈
      𝔠.map a • fixedVectors₂ ρ (IwQ w m) := by
    intro σ
    have h := hx σ
    rw [Submodule.sup_smul, Submodule.mem_sup] at h
    obtain ⟨p, hp, r, hr, e⟩ := h
    have hp0 : traceToIwahori (iwahoriPowerModuleEquiv H p) = 0 := (ker_iff H HC p).1 hp
    have hr1 := traceToSpherical_mem_of_mem_extendedIdeal_smul H 𝔠 r hr
    have : hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) - traceToIwahori (iwahoriPowerModuleEquiv H x) = traceToIwahori (iwahoriPowerModuleEquiv H p) + traceToIwahori (iwahoriPowerModuleEquiv H r) := by
      rw [← map_add, ← map_add, e, map_sub, map_sub]
      rw [show traceToIwahori (iwahoriPowerModuleEquiv H (sMap H σ x)) = hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) from
        tr_op H _ (DiagonalPermutationIdentities.mon_permElementPi σ) _]
    rw [this, hp0, zero_add]
    exact hr1
  obtain ⟨y, hy, hxy⟩ := HC.invK 𝔠 𝔠' h2 _ (tr_mem H _) hX
  set y' : SphericalModule H HC := (sphericalModuleEquiv H HC).symm ⟨y, hy⟩
  obtain ⟨x₀, hx₀⟩ := ex_pre H HC y'
  refine ⟨y', ?_⟩
  rw [inc_mk H HC y' x₀ hx₀, ← Submodule.Quotient.mk_sub]
  have hd : traceToIwahori (iwahoriPowerModuleEquiv H (x - x₀)) ∈ 𝔠'.map a • fixedVectors₂ ρ (IwQ w m) := by
    rw [map_sub, map_sub, hx₀]; exact hxy
  have hk := (HC.kerT 𝔠' _ (iwahoriPowerModuleEquiv H (x - x₀)).2).1 hd
  obtain ⟨p, hp, k, hk, e⟩ := Submodule.mem_sup.1 hk
  have hpV : p ∈ IwahoriPowerFixed ρ M := Submodule.smul_le_right hp
  have hkV : k ∈ IwahoriPowerFixed ρ M := kerS_le H hk
  have e2 : (Submodule.Quotient.mk (x - x₀) : IwahoriLevelQuotient H) = Submodule.Quotient.mk ((iwahoriPowerModuleEquiv H).symm ⟨p, hpV⟩) := by
    rw [quotient_mk_eq_iff_trace_eq H HC, AddEquiv.apply_symm_apply]
    have : iwahoriPowerModuleEquiv H (x - x₀) = ⟨p, hpV⟩ + ⟨k, hkV⟩ := Subtype.ext e.symm
    rw [this, map_add, tr_ker H HC ⟨k, hkV⟩ hk, add_zero]
  rw [e2, mk_cRid H HC]
  exact Submodule.mem_map_of_mem (iwahoriPowerModuleEquiv_symm_mem_of_mem_smul H 𝔠' ⟨p, hpV⟩ hp)

attribute [local instance] DiamondLaurentRing.weylPositionAction

omit HC in
theorem s_smul (σ : WQ q m) (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (x : IwahoriPowerModule H) :
    letI := DiamondLaurentRing.rAct (T := T) (ι := Fin q × Fin m) (M := M) (WQ q m)
    sMap H σ (r • x) - (σ • r) • sMap H σ x ∈
      (ratioNormIdeal M (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)) :=
  nrm_le H _ (s_phi H σ r (iwahoriPowerModuleEquiv H x))

omit HC in
theorem s_mul (σ τ : WQ q m) (x : IwahoriPowerModule H) :
    sMap H σ (sMap H τ x) - sMap H (σ * τ) x ∈
      (ratioNormIdeal M (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)) :=
  nrm_le H _ (weylOperator_mul_sub_mem_diamondNormRange H σ τ (iwahoriPowerModuleEquiv H x))

omit HC in
theorem s_one (x : IwahoriPowerModule H) : sMap H 1 x = x := weylOperator_one_apply H x
end NormFunctor.TraceKernelWeylAction
end
end
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.FixedVectorHeckeCommutation
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence DeepLevelModule TraceToIwahoriLevel SphericalLevelModule LevelModuleComparison

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
  {A : Type} [CommRing A] {a : A →+* T} (HC : CoinductionHypotheses ρ M u a)
  {Γ : Type} [Group Γ] {ρΓ : Representation T Γ N} (hc : ∀ γ g x, ρΓ γ (ρ g x) = ρ g (ρΓ γ x))

include hc in
theorem fix_pres (J : Subgroup (GQ w m)) (γ : Γ) (x : N) (hx : x ∈ fixedVectors₂ ρ J) : ρΓ γ x ∈ fixedVectors₂ ρ J := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero] at hx ⊢
  intro g hg
  rw [← hc, hx g hg]

include H hc in
theorem action_hkG_comm_of_mem_levels (J J' : Subgroup (GQ w m)) (hJ : J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _))
    (hJ' : J' ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _)) (g : GQ w m) (γ : Γ) (x : N) :
    ρΓ γ (hkG ρ J J' g x) = hkG ρ J J' g (ρΓ γ x) := by
  haveI := (H.exact.1 J hJ J' hJ' g).1
  letI := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J' g)
  simp only [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, hc]

def rVec (γ : Γ) : Module.End T (IwahoriPowerFixed ρ M) := (ρΓ γ).restrict (fix_pres hc _ γ)

include H in
theorem commute_rVec_iwahoriPowerHeckeOp (γ : Γ) (g : GQ w m) : Commute (rVec hc γ) (iwahoriPowerHeckeOp H g) := by
  ext x
  exact action_hkG_comm_of_mem_levels H hc _ _ (by simp) (by simp) g γ x

include H in
theorem commute_rVec_phiR (γ : Γ) (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) : Commute (rVec hc γ) (diamondLaurentAction H r) := by
  haveI : NeZero M := ⟨H.posM.ne'⟩
  let S : Subalgebra T (DiamondLaurentAlgebra T (Fin q × Fin m) M) :=
    { carrier := {r | Commute (rVec hc γ) (diamondLaurentAction H r)}
      mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact ha.mul_right hb
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact ha.add_right hb
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, phi_alg]; exact Algebra.commutes c _ |>.symm }
  have hd : ∀ z, ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) ∈ S := fun z => by
    show Commute _ (diamondLaurentAction H _); rw [phi_del]; exact commute_rVec_iwahoriPowerHeckeOp H hc γ _
  have hu : ∀ i j, Commute (rVec hc γ) (uUnit H i j : Module.End T (IwahoriPowerFixed ρ M)) := fun i j => commute_rVec_iwahoriPowerHeckeOp H hc γ _
  have ht : ∀ z, ((tUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) ∈ S := fun z => by
    show Commute _ (diamondLaurentAction H _); rw [phi_t, tEnd, Units.val_mul]
    exact (hu _ _).mul_right (hu _ _).units_inv_right
  have hi : ∀ z, ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val ∈ S := fun z => by
    show Commute _ (diamondLaurentAction H _); rw [diamondLaurentAction_tUnit_inv, tEnd, mul_inv_rev, Units.val_mul, inv_inv]
    exact (hu _ _).mul_right (hu _ _).units_inv_right
  have hS := sub_top S hd ht hi
  have : r ∈ S := hS ▸ Algebra.mem_top
  exact this

def iwahoriPowerModuleRep : Representation (DiamondLaurentAlgebra T (Fin q × Fin m) M) Γ (IwahoriPowerModule H) where
  toFun γ :=
    { toFun := fun x => (iwahoriPowerModuleEquiv H).symm (rVec hc γ (iwahoriPowerModuleEquiv H x))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        apply (iwahoriPowerModuleEquiv H).injective
        simp only [AddEquiv.apply_symm_apply, iwahoriPowerModuleEquiv_smul, RingHom.id_apply]
        rw [← Module.End.mul_apply, (commute_rVec_phiR H hc γ r).eq, Module.End.mul_apply] }
  map_one' := by ext x; apply (iwahoriPowerModuleEquiv H).injective; apply Subtype.ext; simp [rVec, LinearMap.restrict_apply]
  map_mul' γ γ' := by ext x; apply (iwahoriPowerModuleEquiv H).injective; apply Subtype.ext; simp [rVec, LinearMap.restrict_apply]

theorem iwahoriPowerModuleRep_apply (γ : Γ) (x : IwahoriPowerModule H) : iwahoriPowerModuleEquiv H (iwahoriPowerModuleRep H hc γ x) = rVec hc γ (iwahoriPowerModuleEquiv H x) := rfl

def actionOnLevelInvariants (γ : Γ) : Module.End T (fixedVectors₂ ρ (MaximalCompactAtQ w m)) := (ρΓ γ).restrict (fix_pres hc _ γ)

include H HC in
theorem rK_psi (γ : Γ) (f : MvPolynomial (Fin q × Fin m) T) : Commute (actionOnLevelInvariants hc γ) (sphericalPolynomialAction H HC f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [psi_C]; exact (Algebra.commutes c _).symm
  | add p p' hp hp' => rw [map_add]; exact hp.add_right hp'
  | mul_X p z hp =>
    rw [map_mul, psi_X]
    refine hp.mul_right ?_
    ext x
    exact action_hkG_comm_of_mem_levels H hc _ _ (by simp) (by simp) _ γ x

def sphericalModuleRep : Representation (MvPolynomial (Fin q × Fin m) T) Γ (SphericalModule H HC) where
  toFun γ :=
    { toFun := fun y => (sphericalModuleEquiv H HC).symm (actionOnLevelInvariants hc γ (sphericalModuleEquiv H HC y))
      map_add' := fun x y => by simp
      map_smul' := fun f y => by
        apply (sphericalModuleEquiv H HC).injective
        simp only [AddEquiv.apply_symm_apply, sphericalModuleEquiv_smul, RingHom.id_apply]
        rw [← Module.End.mul_apply, (rK_psi H HC hc γ f).eq, Module.End.mul_apply] }
  map_one' := by ext x; apply (sphericalModuleEquiv H HC).injective; apply Subtype.ext; simp [actionOnLevelInvariants, LinearMap.restrict_apply]
  map_mul' γ γ' := by ext x; apply (sphericalModuleEquiv H HC).injective; apply Subtype.ext; simp [actionOnLevelInvariants, LinearMap.restrict_apply]

theorem sphericalModuleRep_apply (γ : Γ) (y : SphericalModule H HC) : sphericalModuleEquiv H HC (sphericalModuleRep H HC hc γ y) = actionOnLevelInvariants hc γ (sphericalModuleEquiv H HC y) := rfl

theorem inc_rho (γ : Γ) (y : SphericalModule H HC) (x : IwahoriPowerModule H) (h : sphericalToIwahoriQuotient H HC y = Submodule.Quotient.mk x) :
    sphericalToIwahoriQuotient H HC (sphericalModuleRep H HC hc γ y) = Submodule.Quotient.mk (iwahoriPowerModuleRep H hc γ x) := by
  have e := (inc_spec H HC y x).1 h
  apply inc_mk
  rw [iwahoriPowerModuleRep_apply, sphericalModuleRep_apply]
  show traceToIwahori (rVec hc γ (iwahoriPowerModuleEquiv H x)) = ρΓ γ (sphericalModuleEquiv H HC y)
  rw [← e]
  exact (action_hkG_comm_of_mem_levels H hc _ _ (by simp) (by simp) 1 γ _).symm

theorem s_rho (σ : WQ q m) (γ : Γ) (x : IwahoriPowerModule H) : sMap H σ (iwahoriPowerModuleRep H hc γ x) = iwahoriPowerModuleRep H hc γ (sMap H σ x) := by
  apply (iwahoriPowerModuleEquiv H).injective
  show weylOperator₂ H σ (rVec hc γ (iwahoriPowerModuleEquiv H x)) = rVec hc γ (weylOperator₂ H σ (iwahoriPowerModuleEquiv H x))
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, weylOperator₂, (commute_rVec_iwahoriPowerHeckeOp H hc γ _).eq]
end NormFunctor.FixedVectorHeckeCommutation
end
end
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.DiamondAlgebraGeneratorsFreeness
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence DeepLevelModule TraceToIwahoriLevel SphericalLevelModule LevelModuleComparison

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)

include H in
theorem map_prod_units_telescope (i0 : Fin q) (k : ℕ) (hk : k ≤ m) :
    diamondLaurentAction H (∏ i ∈ firstS m k, ((tUnit (i0, i) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M)) =
      uUnit H i0 k := by
  induction k with
  | zero =>
    have : firstS m 0 = ∅ := by ext i; simp [firstS]
    rw [this, Finset.prod_empty, map_one, uUnit_val, this, DiagonalPermutationIdentities.uniformizerElement_empty, op_one]
  | succ k ih =>
    rw [DiagonalPermutationIdentities.firstS_succ k (by omega), Finset.prod_insert (DiagonalPermutationIdentities.notMem_firstS k (by omega)), map_mul,
      ih (by omega), phi_t, tEnd]
    simp

def diamondLaurentGenerator (p : Fin 3 × (Fin q × Fin m)) : DiamondLaurentAlgebra T (Fin q × Fin m) M :=
  if p.1 = 0 then (diamondLaurentDeltaUnit p.2 : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) else if p.1 = 1 then (tUnit p.2 : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ)
    else ((tUnit p.2)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val

theorem gens_top [NeZero M] : ∃ x : Fin (3 * q * m) → DiamondLaurentAlgebra T (Fin q × Fin m) M, Algebra.adjoin T (Set.range x) = ⊤ := by
  have hc : Fintype.card (Fin 3 × (Fin q × Fin m)) = 3 * q * m := by simp [mul_assoc]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun k => diamondLaurentGenerator (e.symm k), ?_⟩
  have hr : Set.range (fun k => diamondLaurentGenerator (T := T) (M := M) (e.symm k)) = Set.range diamondLaurentGenerator := e.symm.surjective.range_comp (diamondLaurentGenerator (T := T) (M := M))
  rw [hr]
  refine sub_top _ (fun z => Algebra.subset_adjoin ⟨(0, z), by simp [diamondLaurentGenerator]⟩)
    (fun z => Algebra.subset_adjoin ⟨(1, z), by simp [diamondLaurentGenerator]⟩) (fun z => Algebra.subset_adjoin ⟨(2, z), by simp [diamondLaurentGenerator]⟩)

theorem iwahoriPowerModule_free_over_group_algebra {A : Type} [CommRing A] (a : A →+* T) {κ : Type}
    (e : fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) ≃+ (κ → AddMonoidAlgebra A (Fin q × Fin m → ZMod M)))
    (he1 : ∀ c x, e (a c • x) = c • e x)
    (he2 : ∀ z (x x' : fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)), (x' : N) = ρ (diamondElementPi u z) x →
      e x' = (AddMonoidAlgebra.single (Pi.single z 1) 1 : AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) • e x)
    (r : AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) (v : IwahoriPowerModule H) :
    e (iwahoriPowerModuleEquiv H (sHom A a r • v)) = r • e (iwahoriPowerModuleEquiv H v) := by
  haveI : NeZero M := ⟨H.posM.ne'⟩
  let S : Subalgebra A (AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) :=
    { carrier := {r | ∀ v : IwahoriPowerModule H, e (iwahoriPowerModuleEquiv H (sHom A a r • v)) = r • e (iwahoriPowerModuleEquiv H v)}
      mul_mem' := fun {r r'} hr hr' v => by
        simp only [Set.mem_ofPred_eq] at hr hr' ⊢
        rw [map_mul, mul_smul, hr, hr', mul_smul]
      add_mem' := fun {r r'} hr hr' v => by
        simp only [Set.mem_ofPred_eq] at hr hr' ⊢
        rw [map_add, add_smul, map_add, map_add, hr, hr', add_smul]
      algebraMap_mem' := fun c v => by
        rw [sHom_alg, iwahoriPowerModuleEquiv_smul, phi_alg, Module.algebraMap_end_apply, he1, algebraMap_smul] }
  have hs : ∀ z, (AddMonoidAlgebra.single (Pi.single z 1) 1 : AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) ∈ S := by
    intro z v
    have hsd : sHom A a (AddMonoidAlgebra.single (Pi.single z 1) 1 : AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) =
        ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) := by
      convert sHom_del (T := T) (ι := Fin q × Fin m) (M := M) A a z using 4
    rw [hsd, iwahoriPowerModuleEquiv_smul, phi_del]
    exact he2 z _ _ (diamondOperator_apply H z _)
  let P : AddSubmonoid (Fin q × Fin m → ZMod M) :=
    { carrier := {p | AddMonoidAlgebra.single p (1 : A) ∈ S}
      add_mem' := fun {p p'} hp hp' => by
        have := S.mul_mem hp hp'
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
      zero_mem' := S.one_mem }
  have hall : ∀ p, p ∈ P := by
    intro p
    have e2 : ∀ z, (Pi.single z (p z) : Fin q × Fin m → ZMod M) = (p z).val • (Pi.single z (1 : ZMod M) : Fin q × Fin m → ZMod M) := by
      intro z; ext y
      by_cases h : y = z
      · subst h; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
      · simp [h]
    have e1 : p = ∑ z, (p z).val • (Pi.single z (1 : ZMod M) : Fin q × Fin m → ZMod M) := by
      conv_lhs => rw [← Finset.univ_sum_single p]
      exact Finset.sum_congr rfl fun z _ => e2 z
    rw [e1]
    exact AddSubmonoid.sum_mem _ fun z _ => AddSubmonoid.nsmul_mem _ (hs z) _
  have htop : ∀ r, r ∈ S := by
    intro r
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => exact S.zero_mem
    | add f g hf hg => exact S.add_mem hf hg
    | single p c =>
      have : AddMonoidAlgebra.single p c = algebraMap A _ c * AddMonoidAlgebra.single p 1 := by
        rw [show algebraMap A (AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) c = AddMonoidAlgebra.single 0 c from rfl,
          AddMonoidAlgebra.single_mul_single]
        simp
      rw [this]
      exact S.mul_mem (S.algebraMap_mem c) (hall p)
  exact htop r v
end NormFunctor.DiamondAlgebraGeneratorsFreeness
end
end
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.C

set_option maxHeartbeats 1000000 in
theorem hAsm_of_hMany_of_hExact_of_hLevel_of_hCoind (h1 : NormFunctor.C.ProPIwahoriHeckeModNormsManyPlaces) (h2 : NormFunctor.C.HExact) (h3 : NormFunctor.C.HLevel) (h4 : NormFunctor.C.HCoind) : NormFunctor.C.LevelDiamondHeckeModule := by
  intro q m
  refine ⟨Fintype.card (WQ q m) ^ (3 * q * m), ?_⟩
  intro F _ _ w l n ϖ u T N _ _ _ ρ Γ _ ρΓ A _ _ a hl htw hm hA hco hc
  letI := weylProductAction q m
  have hpos : 0 < l ^ n := pow_pos hl.pos n
  have hzero : ((l ^ n : ℕ) : T) = 0 := by
    have : ((l ^ n : ℕ) : T) = a ((l : A) ^ n) := by simp
    rw [this, hA, map_zero]
  have hnorm : ∀ i, (Ideal.absNorm (w i).asIdeal : T) = 1 := by
    intro i
    obtain ⟨k, hk⟩ := (htw i).dvd
    have hne : Ideal.absNorm (w i).asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (w i).ne_bot
    have e : Ideal.absNorm (w i).asIdeal = l ^ n * k + 1 := by omega
    rw [e, Nat.cast_add, Nat.cast_mul, hzero, zero_mul, zero_add, Nat.cast_one]
  have H : IwahoriPowerInvariants.IwahoriLevelHypotheses ρ (l ^ n) ϖ u :=
    ⟨h1 F q w m (l ^ n) ϖ u T N ρ htw hm, h2 F q w m (l ^ n) ϖ u T N ρ htw hm,
      h3 F q w m (l ^ n) ϖ u T N ρ htw hm, hzero, hpos, hnorm⟩
  obtain ⟨⟨κ, e, he1, he2⟩, hproF, onI, onK, ker, sat, inv⟩ := h4 F q w m (l ^ n) ϖ u T N ρ htw hm A a hco
  have HC : DeepLevelModule.CoinductionHypotheses ρ (l ^ n) u a := ⟨onI, onK, ker, sat, inv⟩
  haveI : NeZero (l ^ n) := ⟨hpos.ne'⟩
  letI : MulSemiringAction (WQ q m) (DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) (l ^ n)) := DiamondLaurentRing.rAct (WQ q m)
  obtain ⟨x, hx⟩ := DiamondAlgebraGeneratorsFreeness.gens_top (T := T) (q := q) (m := m) (M := l ^ n)
  obtain ⟨γ, hγ⟩ := FixedSpanFiniteness.span_fin T (fun c g => DiamondLaurentRing.smul_alg (WQ q m) g c) x hx
  obtain ⟨κ0, u0, hu0⟩ := hproF
  refine ⟨DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) (l ^ n), inferInstance, DiamondLaurentRing.rAct (WQ q m), DiamondLaurentRing.alpha q m, DiamondLaurentRing.diamondLaurentDeltaUnit, DiamondLaurentRing.tUnit,
    { M₁ := DeepLevelModule.IwahoriPowerModule H
      M₀ := SphericalLevelModule.SphericalModule H HC
      ρ₁ := FixedVectorHeckeCommutation.iwahoriPowerModuleRep H hc
      ρ₀ := FixedVectorHeckeCommutation.sphericalModuleRep H HC hc
      s := SphericalLevelModule.sMap H
      inc := SphericalLevelModule.sphericalToIwahoriQuotient H HC
      pr := SphericalLevelModule.traceToSpherical H HC
      fix := fun σ f => DiamondLaurentRing.alpha_fix q m σ f
      perm := fun σ z => DiamondLaurentRing.smul_del (WQ q m) σ z
      free₁ := ⟨DiamondLaurentRing.sHom A a, fun c => by rw [DiamondLaurentRing.sHom_alg]; simp [DiamondLaurentRing.alpha_C], DiamondLaurentRing.sHom_del A a,
        ⟨κ, (DeepLevelModule.iwahoriPowerModuleEquiv H).trans e, fun r v => DiamondAlgebraGeneratorsFreeness.iwahoriPowerModule_free_over_group_algebra H a e he1 he2 r v⟩⟩
      free₀ := ⟨κ0, (SphericalLevelModule.sphericalModuleEquiv H HC).trans u0, fun c v => by
        show u0 (SphericalLevelModule.sphericalModuleEquiv H HC (((C : T →+* MvPolynomial (Fin q × Fin m) T).comp a) c • v)) = c • u0 (SphericalLevelModule.sphericalModuleEquiv H HC v)
        rw [SphericalLevelModule.sphericalModuleEquiv_smul, RingHom.comp_apply, TraceToIwahoriLevel.psi_C, Module.algebraMap_end_apply, hu0]⟩
      s_ρ := fun σ g y => FixedVectorHeckeCommutation.s_rho H hc σ g y
      s_smul := fun σ r y => TraceKernelWeylAction.s_smul H σ r y
      s_one := TraceKernelWeylAction.s_one H
      s_mul := TraceKernelWeylAction.s_mul H
      inc_ρ := fun g y y' h => FixedVectorHeckeCommutation.inc_rho H HC hc g y y' h
      inc_smul := SphericalLevelModule.inc_smul H HC
      moduleProjectionSurjective := SphericalLevelModule.traceToSpherical_surjective H HC
      incModuleProjectionEqSum := SphericalLevelModule.sphericalToIwahoriQuotient_traceToSpherical H HC
      inc_inj := TraceKernelWeylAction.inc_inj H HC
      inv := fun 𝔠 𝔠' h2 y hy => TraceKernelWeylAction.inv_ex H HC 𝔠 𝔠' h2 y hy },
    DeepLevelModule.iwahoriPowerModuleEquiv H, SphericalLevelModule.sphericalModuleEquiv H HC, γ, hγ, fun σ z => DiamondLaurentRing.smul_t (WQ q m) σ z, fun z => DiamondLaurentRing.alpha_X q m z, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro c y
    show DeepLevelModule.iwahoriPowerModuleEquiv H (DiamondLaurentRing.alpha q m (C c) • y) = c • DeepLevelModule.iwahoriPowerModuleEquiv H y
    rw [DeepLevelModule.iwahoriPowerModuleEquiv_smul, DiamondLaurentRing.alpha_C, UnitOperatorAction.phi_alg, Module.algebraMap_end_apply]
  · intro z y
    rw [DeepLevelModule.iwahoriPowerModuleEquiv_smul, UnitOperatorAction.phi_del]
    exact IwahoriPowerInvariants.diamondOperator_apply H z _
  · intro z y
    rw [DeepLevelModule.iwahoriPowerModuleEquiv_smul, DiamondAlgebraGeneratorsFreeness.map_prod_units_telescope H z.1 (z.2.val + 1) z.2.isLt, UnitOperatorAction.uUnit_val]
    exact IwahoriPowerInvariants.op_apply H _ _
  · intro g y; rfl
  · intro c y
    show SphericalLevelModule.sphericalModuleEquiv H HC ((C c : MvPolynomial (Fin q × Fin m) T) • y) = c • SphericalLevelModule.sphericalModuleEquiv H HC y
    rw [SphericalLevelModule.sphericalModuleEquiv_smul, TraceToIwahoriLevel.psi_C, Module.algebraMap_end_apply]
  · intro z y
    show ((SphericalLevelModule.sphericalModuleEquiv H HC ((X z : MvPolynomial (Fin q × Fin m) T) • y)) : N) = _
    rw [SphericalLevelModule.sphericalModuleEquiv_smul, TraceToIwahoriLevel.psi_X]; rfl
  · intro g y; rfl
end NormFunctor.C
end
end
section

open scoped NumberField
open IsDedekindDomain
open ArithmeticGroupCohomology (Level Fn)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.FixedFunctionCosets
open NormFunctor.TaylorWilesProductRep

variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]
  {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K)

theorem out_mem (g : 𝒢) : (QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g ∈ K := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [hh, mul_inv_rev, inv_mul_cancel_right]; exact inv_mem h.2

theorem fK {N : Type} [AddCommGroup N] [Module S N] {f : 𝒢 → N}
    (hf : f ∈ (Level.triv S (D.lev ⊥)).sub N) {k : 𝒢} (hk : k ∈ K) (y : 𝒢) :
    f (y * k) = f (y * D.j (D.p k)) := by
  have h0 : k * (D.j (D.p k))⁻¹ ∈ D.lev ⊥ := by
    simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot, map_mul, map_inv, D.pj,
      mul_inv_cancel, and_true]
    exact mul_mem hk (inv_mem (D.jK _ (D.pK k hk)))
  have hc : Commute (k * (D.j (D.p k))⁻¹) (D.j (D.p k)) := D.cm _ _ (by simp [map_mul, map_inv, D.pj])
  calc f (y * k) = f (y * (k * (D.j (D.p k))⁻¹ * D.j (D.p k))) := by rw [inv_mul_cancel_right]
    _ = f (y * D.j (D.p k) * (k * (D.j (D.p k))⁻¹)) := by rw [hc.eq]; simp only [mul_assoc]
    _ = _ := (mem_triv.1 hf) _ h0 _

def componentInKQ (g : 𝒢) : MaximalCompactAtQ w m := ⟨D.p ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g), D.pK _ (out_mem g)⟩

variable {I : Type} {X : I → Multiset 𝒢} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
  (hs : IsSys a X) (hX : ∀ i, ∀ x ∈ X i, D.p x = 1) (d : ℕ)

def coindE : Fn a (Fin d → S) ≃+ (MaximalCompactAtQ w m → (𝒢 ⧸ K) × Fin d → S) where
  toFun v k z := v.val (z.1.out * D.j k) z.2
  invFun Φ := ⟨fun g i => Φ (componentInKQ D g) (QuotientGroup.mk g, i), by
    rw [mem_triv]
    intro k hk g
    have hkK : k ∈ K := (Subgroup.mem_inf.1 hk).1
    have hp : D.p k = 1 := by
      simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot] at hk
      exact hk.2
    have e : (QuotientGroup.mk (g * k) : 𝒢 ⧸ K) = QuotientGroup.mk g := QuotientGroup.mk_mul_of_mem g hkK
    have e2 : componentInKQ D (g * k) = componentInKQ D g := Subtype.ext (by
      show D.p ((QuotientGroup.mk (g * k) : 𝒢 ⧸ K).out⁻¹ * (g * k)) = D.p ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g)
      rw [e, ← mul_assoc, map_mul, hp, mul_one])
    funext i
    show Φ (componentInKQ D (g * k)) (QuotientGroup.mk (g * k), i) = Φ (componentInKQ D g) (QuotientGroup.mk g, i)
    rw [e2, e]⟩
  left_inv v := ArithmeticGroupCohomology.Fn.ext fun g => by
    show (fun i => v.val ((QuotientGroup.mk g : 𝒢 ⧸ K).out *
      D.j (D.p ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g))) i) = v.val g
    have := fK D v.2 (out_mem (K := K) g) (QuotientGroup.mk g : 𝒢 ⧸ K).out
    rw [mul_inv_cancel_left] at this
    exact this.symm
  right_inv Φ := by
    funext k z
    obtain ⟨x, i⟩ := z
    have e : (QuotientGroup.mk (x.out * D.j k) : 𝒢 ⧸ K) = x :=
      (QuotientGroup.mk_mul_of_mem x.out (D.jK k k.2)).trans (QuotientGroup.out_eq' x)
    have e2 : componentInKQ D (x.out * D.j k) = k := Subtype.ext (by
      show D.p ((QuotientGroup.mk (x.out * D.j k) : 𝒢 ⧸ K).out⁻¹ * (x.out * D.j k)) = k
      rw [e, inv_mul_cancel_left, D.pj])
    show Φ (componentInKQ D (x.out * D.j k)) (QuotientGroup.mk (x.out * D.j k), i) = Φ k (x, i)
    rw [e2, e]
  map_add' _ _ := rfl

theorem C_smul_fn_eq {N : Type} [AddCommGroup N] [Module S N] (x : S) (v : Fn a N) :
    (MvPolynomial.C (σ := I) x • v).val = x • v.val := by
  have := a.alg x
  rw [MvPolynomial.algebraMap_eq] at this
  rw [ArithmeticGroupCohomology.Fn.smul_val]
  exact (ArithmeticGroupCohomology.Level.Act.congr N this v.2).trans (by rw [AlgHom.commutes]; rfl)

theorem mem_fix {N : Type} [AddCommGroup N] [Module S N] (J : Subgroup (GQ w m)) (f : Fn a N) :
    f ∈ fixedVectors₂ (rightTranslationRep₂ D a hs hX N) J ↔ ∀ u ∈ J, ∀ x, f.val (x * D.j u) = f.val x := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h u hu x; exact congrArg (fun f' : Fn a N => f'.val x) (h u hu)
  · intro h u hu; exact ArithmeticGroupCohomology.Fn.ext fun x => h u hu x

end NormFunctor.FixedFunctionCosets

end
end
section

open scoped NumberField
open IsDedekindDomain
open ArithmeticGroupCohomology (Level Fn)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.HeckeOperatorValueSum
open NormFunctor.TaylorWilesProductRep NormFunctor.FixedFunctionCosets

theorem cap_of {G : Type} [Group G] {J : Subgroup G} {g z : G} {o1 o2 : J} (h1 : z⁻¹ * ((o1 : G) * g) ∈ J)
    (h2 : z⁻¹ * ((o2 : G) * g) ∈ J) : o1⁻¹ * o2 ∈ TameTaylorWilesSystems.cap J J g := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  refine ⟨(z⁻¹ * ((o1 : G) * g))⁻¹ * (z⁻¹ * ((o2 : G) * g)), mul_mem (inv_mem h1) h2, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]
  {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K)
  {I : Type} {X : I → Multiset 𝒢} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
  (hs : IsSys a X) (hX : ∀ i, ∀ x ∈ X i, D.p x = 1)

theorem val_sum {N : Type} [AddCommGroup N] [Module S N] {ι : Type} (s : Finset ι) (φ : ι → Fn a N) :
    (∑ c ∈ s, φ c).val = ∑ c ∈ s, (φ c).val :=
  Submodule.coe_sum _ _ _

theorem hk_eq {N : Type} [AddCommGroup N] [Module S N] (J : Subgroup (GQ w m)) (g : GQ w m) (Z : Multiset 𝒢)
    (hD : D.IsDoubleCosetList J g Z) (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) (f : Fn a N) (hf : f ∈ fixedVectors₂ (rightTranslationRep₂ D a hs hX N) J) :
    (hkG (rightTranslationRep₂ D a hs hX N) J J g f).val = ArithmeticGroupCohomology.transl _ (opS S Z) f.val := by
  obtain ⟨Z', rfl, h1, h2⟩ := hD
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  rw [mem_fix] at hf
  have hex : ∀ c : J ⧸ TameTaylorWilesSystems.cap J J g, ∃ z, z ∈ Z' ∧ z⁻¹ * (((c.out : J) : GQ w m) * g) ∈ J :=
    fun c => (h2 _ c.out.2).exists
  have eZ : opS S (Z'.val.map D.j) = ∑ z ∈ Z', MonoidAlgebra.single (D.j z) (1 : S) := by
    simp only [opS, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
  funext x
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply, val_sum, Finset.sum_apply, eZ,
    map_sum, LinearMap.sum_apply, Finset.sum_apply]
  simp only [ArithmeticGroupCohomology.transl_single, one_smul, rightTranslationRep_val]
  apply Finset.sum_bij (fun c _ => (hex c).choose)
  · intro c _; exact (hex c).choose_spec.1
  · intro c1 _ c2 _ he
    have s1 := (hex c1).choose_spec.2
    have s2 := (hex c2).choose_spec.2
    rw [he] at s1
    exact (QuotientGroup.out_eq' c1).symm.trans ((QuotientGroup.eq.2 (cap_of s1 s2)).trans (QuotientGroup.out_eq' c2))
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
    rw [← hf _ s (x * D.j (hex c).choose), mul_assoc, ← map_mul, mul_inv_cancel_left]

end NormFunctor.HeckeOperatorValueSum

namespace NormFunctor.C
open NormFunctor.TaylorWilesProductRep NormFunctor.FixedFunctionCosets NormFunctor.HeckeOperatorValueSum

theorem invariantsModuloIdeals_holds : FnQ := by
  intro F _ _ q w m 𝒢 _ K D S I _ X a d hs hX
  refine ⟨rightTranslationRep₂ D a hs hX (Fin d → S), fun g f x => rfl, ?_, ?_, ?_⟩
  · refine ⟨(𝒢 ⧸ K) × Fin d, coindE D a d, ?_, ?_⟩
    · intro x v
      funext k z
      exact congrFun (congrFun (C_smul_fn_eq D a x v) (z.1.out * D.j k)) z.2
    · intro k v y
      funext z
      show v.val (z.1.out * D.j y * D.j k) z.2 = v.val (z.1.out * D.j ((y * k : MaximalCompactAtQ w m) : GQ w m)) z.2
      rw [Subgroup.coe_mul, map_mul, mul_assoc]
  · intro J hJ f
    constructor
    · intro hf
      have hsub : f ∈ (Level.triv S (D.lev ⊥)).sub (Fin d → S) := by
        rw [mem_triv]
        intro k hk g
        refine hf k ?_ g
        have hk' := Subgroup.mem_inf.1 hk
        refine Subgroup.mem_inf.2 ⟨hk'.1, ?_⟩
        have := Subgroup.mem_comap.1 hk'.2
        rw [Subgroup.mem_bot] at this
        exact Subgroup.mem_comap.2 (this ▸ J.one_mem)
      refine ⟨(⟨f, hsub⟩ : Fn a (Fin d → S)), (mem_fix D a hs hX J _).2 fun u hu x => hf _ ?_ x, rfl⟩
      refine Subgroup.mem_inf.2 ⟨D.jK u (hJ hu), Subgroup.mem_comap.2 ?_⟩
      rw [D.pj]; exact hu
    · rintro ⟨f', hf', rfl⟩ k hk x
      have hk' := Subgroup.mem_inf.1 hk
      exact (fK D f'.2 hk'.1 x).trans <| (mem_fix D a hs hX J f').1 hf' _ (Subgroup.mem_comap.1 hk'.2) x
  · intro J g Z hJ hD hfin f hf
    exact hk_eq D a hs hX J g Z hD hfin f hf

end NormFunctor.C

end
end
section

open ArithmeticGroupCohomology (Level Fn transl)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.InvariantVectorLiftKernel
variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {L : Level A 𝒢} {T : Type} [CommRing T] [Algebra A T]

theorem transl_mem {N : Type} [AddCommGroup N] [Module A N] (P : Submodule A N) (x : MonoidAlgebra A 𝒢)
    {f : 𝒢 → N} (hf : ∀ g, f g ∈ P) (g : 𝒢) : transl N x f g ∈ P := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [P.zero_mem]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, Pi.add_apply]; exact P.add_mem hs ht
  | single h c => rw [ArithmeticGroupCohomology.transl_single]; exact P.smul_mem c (hf _)

theorem transl_opS_eq_sum₂ {N : Type} [AddCommGroup N] [Module A N] (Z : Multiset 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    transl N (opS A Z) f g = (Z.map fun z => f (g * z)).sum := by
  induction Z using Multiset.induction_on with
  | empty => simp [opS]
  | cons z Z ih =>
    rw [opS, Multiset.map_cons, Multiset.sum_cons, ← opS, map_add, LinearMap.add_apply, Pi.add_apply,
      ArithmeticGroupCohomology.transl_single, ih, one_smul, Multiset.map_cons, Multiset.sum_cons]

variable (a : L.Act T) {N : Type} [AddCommGroup N] [Module A N]

theorem smul_alg (c : A) (f : Fn a N) (g : 𝒢) : ((algebraMap A T c) • f).val g = c • f.val g := by
  rw [ArithmeticGroupCohomology.Fn.smul_val]
  refine (congrFun (Level.Act.congr N (a.alg c) f.2) g).trans ?_
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, ArithmeticGroupCohomology.transl_single, mul_one]
  simp
  rfl

def fnValAddHom : Fn a N →+ (𝒢 → N) where
  toFun := Fn.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_sum {ι : Type} (s : Finset ι) (f : ι → Fn a N) (g : 𝒢) : (∑ i ∈ s, f i).val g = ∑ i ∈ s, (f i).val g := by
  have := congrFun (map_sum (fnValAddHom a) f s) g
  rw [Finset.sum_apply] at this
  exact this

variable {G' : Type} [Group G'] {d : ℕ} (ρ : Representation T G' (Fn a (Fin d → A))) (J : Subgroup G') (H : Subgroup 𝒢)

def InvariantsAreSubgroupInvariantFunctions : Prop := ∀ f : 𝒢 → Fin d → A, (∀ k ∈ H, ∀ x, f (x * k) = f x) ↔ ∃ f' ∈ fixedVectors₂ ρ J, f'.val = f

variable {a ρ J H}

theorem inv_of (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) {y : Fn a (Fin d → A)} (hy : y ∈ fixedVectors₂ ρ J) : ∀ k ∈ H, ∀ x, y.val (x * k) = y.val x :=
  (hfix _).2 ⟨y, hy, rfl⟩

theorem lift_ex (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) {B : Type} (φ : A → B) (hφ : Function.Surjective φ) (fb : 𝒢 → Fin d → B)
    (hfb : ∀ k ∈ H, ∀ x, fb (x * k) = fb x) : ∃ y ∈ fixedVectors₂ ρ J, ∀ g i, φ (y.val g i) = fb g i := by
  obtain ⟨y, hy, e⟩ := (hfix fun g i => Function.surjInv hφ (fb g i)).1 fun k hk x => by rw [hfb k hk x]
  exact ⟨y, hy, fun g i => by rw [e]; exact Function.surjInv_eq hφ _⟩

theorem ker_mem [IsNoetherianRing A] (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (𝔠 : Ideal A) {y : Fn a (Fin d → A)} (hy : y ∈ fixedVectors₂ ρ J) :
    (∀ g i, y.val g i ∈ 𝔠) ↔ y ∈ 𝔠.map (algebraMap A T) • fixedVectors₂ ρ J := by
  constructor
  · intro hv
    obtain ⟨n, m, hm⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔠)
    have ex : ∀ v : A, ∃ c : Fin n → A, v ∈ 𝔠 → ∑ j, c j • m j = v := fun v => by
      by_cases h : v ∈ 𝔠
      · rw [← hm] at h
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose co hco using ex
    have hj : ∀ j, ∃ y' ∈ fixedVectors₂ ρ J, y'.val = fun g i => co (y.val g i) j := fun j =>
      (hfix _).1 fun k hk x => by rw [inv_of hfix hy k hk x]
    choose y' hy' hv' using hj
    have e : y = ∑ j, algebraMap A T (m j) • y' j := ArithmeticGroupCohomology.Fn.ext fun g => by
      rw [val_sum]
      funext i
      simp only [smul_alg, Finset.sum_apply, Pi.smul_apply, hv', smul_eq_mul]
      exact (hco _ (hv g i)).symm.trans (Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm])
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ?_) (hy' j)
    rw [← hm]; exact Submodule.subset_span ⟨j, rfl⟩
  · intro h
    let S' : Submodule T (Fn a (Fin d → A)) :=
      { carrier := {f | ∀ g i, f.val g i ∈ 𝔠}
        add_mem' := fun ha hb g i => 𝔠.add_mem (ha g i) (hb g i)
        zero_mem' := fun g i => 𝔠.zero_mem
        smul_mem' := fun t f hf g i => by
          have := transl_mem (Submodule.pi Set.univ fun _ : Fin d => 𝔠) (a.op t) (f := f.val)
            (fun g' => Submodule.mem_pi.2 fun i _ => hf g' i) g
          exact (Submodule.mem_pi.1 this) i (Set.mem_univ _) }
    have hle : 𝔠.map (algebraMap A T) ≤ S'.colon ⊤ := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      refine Submodule.mem_colon.2 fun f _ g i => ?_
      show ((algebraMap A T c • f).val g i) ∈ 𝔠
      rw [smul_alg]
      exact 𝔠.mul_mem_right _ hc
    have : 𝔠.map (algebraMap A T) • fixedVectors₂ ρ J ≤ S' :=
      Submodule.smul_le.2 fun r hr n _ => Submodule.mem_colon.1 (hle hr) n (Submodule.mem_top (R := T))
    exact this h

end NormFunctor.InvariantVectorLiftKernel

end
end
section

open ArithmeticGroupCohomology (Level Fn transl)
open NormFunctor.InvariantVectorLiftKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.FunctionReductionMap
variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {d : ℕ}
  {S : Type} [CommRing S] {T' : Type} [CommRing T'] [Algebra S T'] {K' : Subgroup 𝒢} (a' : (Level.triv S K').Act T')
  {B : Type} [AddCommGroup B] [Module S B]

def postcomposeInvariantFn (φ : A → B) (f : 𝒢 → Fin d → A) (hf : ∀ k ∈ K', ∀ x, f (x * k) = f x) : Fn a' (Fin d → B) :=
  ⟨fun g i => φ (f g i), fun k g => by
    show (fun i => φ (f (g * k) i)) = _
    rw [hf k k.2]; exact (one_smul S _).symm⟩

theorem postcomposeInvariantFn_val (φ : A → B) (f : 𝒢 → Fin d → A) (hf : ∀ k ∈ K', ∀ x, f (x * k) = f x) (g : 𝒢) (i : Fin d) :
    (postcomposeInvariantFn a' φ f hf).val g i = φ (f g i) := rfl

variable {L : Level A 𝒢} {T : Type} [CommRing T] [Algebra A T] {a : L.Act T}
  {G' : Type} [Group G'] {ρ : Representation T G' (Fn a (Fin d → A))} {J : Subgroup G'} {H : Subgroup 𝒢}

def invariantVectorReduction (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (hK : ∀ k ∈ K', k ∈ H) (φ : A →+ B) : fixedVectors₂ ρ J →+ Fn a' (Fin d → B) where
  toFun y := postcomposeInvariantFn a' φ y.1.val fun k hk x => inv_of hfix y.2 k (hK k hk) x
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => by funext i; exact φ.map_zero
  map_add' y z := ArithmeticGroupCohomology.Fn.ext fun g => by funext i; exact φ.map_add _ _

theorem invariantVectorReduction_val (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (hK : ∀ k ∈ K', k ∈ H) (φ : A →+ B) (y : fixedVectors₂ ρ J) (g : 𝒢) (i : Fin d) :
    (invariantVectorReduction a' hfix hK φ y).val g i = φ ((y : Fn a (Fin d → A)).val g i) := rfl

theorem invariantVectorReduction_surjective (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (hK : ∀ k ∈ K', k ∈ H) (hK' : ∀ k ∈ H, k ∈ K') (φ : A →+ B)
    (hφ : Function.Surjective φ) : Function.Surjective (invariantVectorReduction a' hfix hK φ) := fun f => by
  obtain ⟨y, hy, e⟩ := lift_ex hfix φ hφ f.val fun k hk x => by
    exact (f.2 ⟨k, hK' k hk⟩ x).trans (one_smul S _)
  exact ⟨⟨y, hy⟩, ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => e g i⟩

def wMat (S A : Type) [CommRing S] [CommRing A] [Algebra S A] {Γ : Type} [Group Γ] {d : ℕ}
    (W : Γ →* Matrix (Fin d) (Fin d) S) : Γ →* Matrix (Fin d) (Fin d) A :=
  (RingHom.mapMatrix (algebraMap S A)).toMonoidHom.comp W

theorem map_repA_wMat_apply {Γ : Type} [Group Γ] (W : Γ →* Matrix (Fin d) (Fin d) S) [Algebra S A] {B : Type} [CommRing B]
    [Algebra S B] (φ : A →+ B) (hφ : ∀ (o : S) x, φ (algebraMap S A o * x) = o • φ x) (γ : Γ) (v : Fin d → A)
    (i : Fin d) : φ (latticeRepBaseChange (wMat S A W) A γ v i) = latticeRepBaseChange W B γ (fun j => φ (v j)) i := by
  simp [latticeRepBaseChange, wMat, Matrix.mulVec, dotProduct, map_sum, hφ, Algebra.smul_def]

theorem transp {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M] {N' : Type} [AddCommGroup N'] [Module T N']
    (P : Submodule T N') (e : M ≃+ P) (σ : T →+* R') (he : ∀ c x, (e (σ c • x) : N') = c • (e x : N'))
    {ι : Type} (gg : ι → R') (hh : ι → N' →ₗ[T] N') (hg : ∀ i x, (e (gg i • x) : N') = hh i (e x))
    (𝔡 : Ideal T) (x : M) :
    x ∈ ((𝔡.map σ ⊔ Ideal.span (Set.range gg)) • ⊤ : Submodule R' M) ↔
      (e x : N') ∈ 𝔡 • P ⊔ ⨆ i, P.map (hh i) := by
  set I := 𝔡.map σ ⊔ Ideal.span (Set.range gg)
  set Q := 𝔡 • P ⊔ ⨆ i, P.map (hh i)
  constructor
  · intro hx
    let 𝔍 : Ideal R' :=
      { carrier := {r | ∀ x, (e (r • x) : N') ∈ Q}
        add_mem' := fun {r s} hr hs x => by rw [add_smul, map_add, Submodule.coe_add]; exact Q.add_mem (hr x) (hs x)
        zero_mem' := fun x => by rw [zero_smul, map_zero]; exact Q.zero_mem
        smul_mem' := fun c r hr x => by rw [smul_eq_mul, mul_comm, mul_smul]; exact hr _ }
    have hI : I ≤ 𝔍 := sup_le (Ideal.map_le_iff_le_comap.2 fun c hc x => by
        show (e (σ c • x) : N') ∈ Q
        rw [he]; exact Submodule.mem_sup_left (Submodule.smul_mem_smul hc (e x).2))
      (Ideal.span_le.2 <| by
        rintro _ ⟨i, rfl⟩ x
        show (e (gg i • x) : N') ∈ Q
        rw [hg]
        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (e x).2)))
    refine Submodule.smul_induction_on hx (fun r hr n _ => hI hr n) fun y z hy hz => ?_
    rw [map_add, Submodule.coe_add]; exact Q.add_mem hy hz
  · intro hx
    have hs : ∀ (c : T) (y : P), e.symm ⟨c • (y : N'), P.smul_mem c y.2⟩ = σ c • e.symm y := fun c y => by
      apply e.injective; apply Subtype.ext
      rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]
    let Q' : Submodule T N' :=
      { carrier := {y | ∃ h : y ∈ P, e.symm ⟨y, h⟩ ∈ (I • ⊤ : Submodule R' M)}
        add_mem' := fun {y z} ⟨hy, hy'⟩ ⟨hz, hz'⟩ => ⟨P.add_mem hy hz, by
          have : (⟨y + z, P.add_mem hy hz⟩ : P) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
          rw [this, map_add]; exact Submodule.add_mem _ hy' hz'⟩
        zero_mem' := ⟨P.zero_mem, by
          have : (⟨0, P.zero_mem⟩ : P) = 0 := rfl
          rw [this, map_zero]; exact Submodule.zero_mem _⟩
        smul_mem' := fun c y ⟨hy, hy'⟩ => ⟨P.smul_mem c hy, by
          rw [hs c ⟨y, hy⟩]; exact Submodule.smul_mem _ _ hy'⟩ }
    have hQ : Q ≤ Q' := sup_le (Submodule.smul_le.2 fun r hr n hn => ⟨P.smul_mem r hn, by
        rw [hs r ⟨n, hn⟩]
        exact Submodule.smul_mem_smul (Submodule.mem_sup_left (Ideal.mem_map_of_mem σ hr)) Submodule.mem_top⟩)
      (iSup_le fun i => by
        rintro _ ⟨n, hn, rfl⟩
        have h1 := hg i (e.symm ⟨n, hn⟩)
        rw [AddEquiv.apply_symm_apply] at h1
        refine ⟨h1 ▸ (e (gg i • e.symm ⟨n, hn⟩)).2, ?_⟩
        have h2 : (⟨hh i n, h1 ▸ (e (gg i • e.symm ⟨n, hn⟩)).2⟩ : P) = e (gg i • e.symm ⟨n, hn⟩) :=
          Subtype.ext h1.symm
        rw [h2, AddEquiv.symm_apply_apply]
        exact Submodule.smul_mem_smul (Submodule.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)) Submodule.mem_top)
    obtain ⟨h, h'⟩ := hQ hx
    simpa using h'

end NormFunctor.FunctionReductionMap

end
end
section

open ArithmeticGroupCohomology (Level Fn transl)
open DerivedPatching (Cx)
open NormFunctor.InvariantVectorLiftKernel NormFunctor.FunctionReductionMap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.CochainReductionKernel

section
variable {S : Type} [CommRing S] {A : Type} [CommRing A] [Algebra S A] {𝒢 Γ : Type} [Group 𝒢] [Group Γ] {d : ℕ}
  {L : Level A 𝒢} {T : Type} [CommRing T] [Algebra A T] {a : L.Act T} {G' : Type} [Group G']
  {ρ : Representation T G' (Fn a (Fin d → A))} {J : Subgroup G'} {H : Subgroup 𝒢}
  (W : Γ →* Matrix (Fin d) (Fin d) S) (ι : Γ →* 𝒢)
  {T' : Type} [CommRing T'] [Algebra S T'] {K' : Subgroup 𝒢} (a' : (Level.triv S K').Act T')
  {B : Type} [CommRing B] [Algebra S B]

theorem fn_eq_zero {N : Type} [AddCommGroup N] [Module S N] {f : Fn a' N} : f = 0 ↔ ∀ g, f.val g = 0 :=
  ⟨fun h g => by rw [h]; rfl, fun h => ArithmeticGroupCohomology.Fn.ext fun g => h g⟩

theorem coRedApp (hcr : NormFunctor.C.CoRed) (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (hK : ∀ k ∈ K', k ∈ H) (hK' : ∀ k ∈ H, k ∈ K')
    (φ : A →+* B) (hφs : Function.Surjective φ) (hφ : ∀ o : S, φ (algebraMap S A o) = algebraMap S B o)
    {R'' M : Type} [CommRing R''] [AddCommGroup M] [Module R'' M] (ρM : Representation R'' Γ M) (𝔟 : Ideal R'')
    (h𝔟 : 𝔟.FG) (V : M →+ fixedVectors₂ ρ J) (hVs : Function.Surjective V)
    (hV : ∀ γ x, ((V (ρM γ x) : fixedVectors₂ ρ J) : Fn a (Fin d → A)) = AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange (wMat S A W) A) ι γ (V x))
    (hker : ∀ x, (∀ g i, φ ((V x : Fn a (Fin d → A)).val g i) = 0) ↔ x ∈ (𝔟 • ⊤ : Submodule R'' M)) (j : ℕ) :
    Nonempty ((inhomogeneousCochainComplex ρM).H 𝔟 j ≃ groupCohomology (Rep.of (AutomorphicCohomology.coefficientRepresentation a' (latticeRepBaseChange W B) ι)) j) ∧
      ∀ (f : R'') (f' : T'), (∀ x, invariantVectorReduction a' hfix hK φ.toAddMonoidHom (V (f • x)) =
          f' • invariantVectorReduction a' hfix hK φ.toAddMonoidHom (V x)) →
        (f ∈ (inhomogeneousCochainComplex ρM).QuotientCohomologyAnnihilator 𝔟 j ↔ ∀ y : groupCohomology (Rep.of (AutomorphicCohomology.coefficientRepresentation a' (latticeRepBaseChange W B) ι)) j, f' • y = 0) := by
  have hφ' : ∀ (o : S) x, φ.toAddMonoidHom (algebraMap S A o * x) = o • φ.toAddMonoidHom x := fun o x => by
    simp [hφ, Algebra.smul_def]
  refine hcr R'' T' Γ M (Fn a' (Fin d → B)) ρM (AutomorphicCohomology.coefficientRepresentation a' (latticeRepBaseChange W B) ι) 𝔟
    ((invariantVectorReduction a' hfix hK φ.toAddMonoidHom).comp V) h𝔟
    ((invariantVectorReduction_surjective a' hfix hK hK' φ.toAddMonoidHom hφs).comp hVs) (fun x => ?_) (fun γ x => ?_) j
  · rw [← hker, AddMonoidHom.comp_apply, fn_eq_zero]
    exact ⟨fun h g i => congrFun (h g) i, fun h g => funext fun i => h g i⟩
  · refine ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => ?_
    rw [AddMonoidHom.comp_apply, invariantVectorReduction_val, hV]
    exact map_repA_wMat_apply W φ.toAddMonoidHom hφ' γ _ i

end

section
theorem smul_compat_mvPolynomial_induction {σv R₁ R₀ T' M N' : Type} [CommRing R₁] [CommRing R₀] [CommRing T'] [AddCommGroup M] [Module R₀ M]
    [AddCommGroup N'] [Module T' N'] (Ψ : MvPolynomial σv R₁ →+* R₀) (β : MvPolynomial σv R₁ →+* T') (U : M →+ N')
    (hC : ∀ c x, U (Ψ (MvPolynomial.C c) • x) = β (MvPolynomial.C c) • U x)
    (hX : ∀ v x, U (Ψ (MvPolynomial.X v) • x) = β (MvPolynomial.X v) • U x) (f : MvPolynomial σv R₁) (x : M) :
    U (Ψ f • x) = β f • U x := by
  induction f using MvPolynomial.induction_on generalizing x
  · exact hC _ x
  · rename_i p q hp hq
    rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  · rename_i p v hp
    rw [map_mul, map_mul, mul_smul, mul_smul, hp, hX]

variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {d : ℕ}

theorem transl_opS_apply_eq_sum (Z : Multiset 𝒢) (f : 𝒢 → Fin d → A) (g : 𝒢) (i : Fin d) :
    transl (Fin d → A) (opS A Z) f g i = (Z.map fun z => f (g * z) i).sum := by
  rw [transl_opS_eq_sum₂]
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih => simp [Multiset.map_cons, Multiset.sum_cons, ih]

theorem red_transl {S B : Type} [CommRing S] [AddCommGroup B] [Module S B] (φ : A →+ B) (Z : Multiset 𝒢)
    (f : 𝒢 → Fin d → A) (g : 𝒢) (i : Fin d) :
    φ (transl (Fin d → A) (opS A Z) f g i) = transl (Fin d → B) (opS S Z) (fun g' j => φ (f g' j)) g i := by
  rw [transl_opS_apply_eq_sum, transl_opS_eq_sum₂, map_multiset_sum, Multiset.map_map]
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Pi.add_apply, ← ih]; rfl

theorem right_translate_eq_transl_opS_singleton {N : Type} [AddCommGroup N] [Module A N] (y : 𝒢) (f : 𝒢 → N) :
    (fun x => f (x * y)) = transl N (opS A {y}) f := by
  funext x; rw [transl_opS_eq_sum₂]; simp

theorem hkG_equivariant {T G Γ N : Type} [CommRing T] [Group G] [Group Γ] [AddCommGroup N] [Module T N]
    (ρ : Representation T G N) (ρΓ : Representation T Γ N) (hc : ∀ γ g x, ρΓ γ (ρ g x) = ρ g (ρΓ γ x))
    (U V : Subgroup G) (g : G) (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) (γ : Γ) (x : N) :
    hkG ρ U V g (ρΓ γ x) = ρΓ γ (hkG ρ U V g x) := by
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  simp only [hkG, finsum_eq_sum_of_fintype]
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  simp only [hc]

end

section
variable {A 𝒢 : Type} [CommRing A] [Group 𝒢] {d : ℕ}
  {S : Type} [CommRing S] {T' : Type} [CommRing T'] [Algebra S T'] {K' : Subgroup 𝒢} (a' : (Level.triv S K').Act T')
  {L : Level A 𝒢} {T : Type} [CommRing T] [Algebra A T] {a : L.Act T}
  {G' : Type} [Group G'] {ρ : Representation T G' (Fn a (Fin d → A))} {J : Subgroup G'} {H : Subgroup 𝒢}

theorem red_gen {B : Type} [AddCommGroup B] [Module S B] (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (hK : ∀ k ∈ K', k ∈ H) (φ : A →+ B)
    {y y' : fixedVectors₂ ρ J} (Z : Multiset 𝒢)
    (hy : (y' : Fn a (Fin d → A)).val = transl _ (opS A Z) (y : Fn a (Fin d → A)).val) (f' : T')
    (hf' : a'.op f' - opS S Z ∈ (Level.triv S K').ideal) :
    invariantVectorReduction a' hfix hK φ y' = f' • invariantVectorReduction a' hfix hK φ y := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => ?_
  rw [invariantVectorReduction_val, hy, red_transl (S := S), ArithmeticGroupCohomology.Fn.smul_val]
  exact (congrFun (congrFun (Level.Act.congr _ hf' (invariantVectorReduction a' hfix hK φ y).2) g) i).symm

theorem red_const {B : Type} [CommRing B] [Algebra S B] (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) (hK : ∀ k ∈ K', k ∈ H) (φ : A →+* B)
    {y y' : fixedVectors₂ ρ J} (c : A) (hy : ∀ g, (y' : Fn a (Fin d → A)).val g = c • (y : Fn a (Fin d → A)).val g)
    (o : S) (ho : φ c = algebraMap S B o) :
    invariantVectorReduction a' hfix hK φ.toAddMonoidHom y' = (algebraMap S T' o) • invariantVectorReduction a' hfix hK φ.toAddMonoidHom y := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => ?_
  rw [smul_alg, invariantVectorReduction_val, hy, Pi.smul_apply, Pi.smul_apply, invariantVectorReduction_val]
  simp [ho, Algebra.smul_def]

theorem forall_map_val_eq_zero_iff_mem_ker_smul_top [IsNoetherianRing A] (hfix : InvariantsAreSubgroupInvariantFunctions a ρ J H) {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M]
    (e : M ≃+ fixedVectors₂ ρ J) (σ : T →+* R') (he : ∀ c x, (e (σ c • x) : Fn a (Fin d → A)) = c • (e x : Fn a (Fin d → A)))
    {B : Type} [CommRing B] (φ : A →+* B) (x : M) :
    (∀ g i, φ ((e x : Fn a (Fin d → A)).val g i) = 0) ↔
      x ∈ (((RingHom.ker φ).map (algebraMap A T)).map σ • ⊤ : Submodule R' M) := by
  have h1 := ker_mem hfix (RingHom.ker φ) (e x).2
  have h2 := transp (fixedVectors₂ ρ J) e σ he (Empty.elim : Empty → R') (Empty.elim : Empty → _ →ₗ[T] _)
    (fun i => i.elim) ((RingHom.ker φ).map (algebraMap A T)) x
  simp only [Set.range_eq_empty, Ideal.span_empty, sup_bot_eq, iSup_of_empty] at h2
  rw [h2, ← h1]
  simp [RingHom.mem_ker]

end

end NormFunctor.CochainReductionKernel

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open TameTaylorWilesSystems (Fv Gv firstS)
open ArithmeticGroupCohomology (Level Fn transl)
open DerivedPatching (Cx)
open MvPolynomial
open NormFunctor.InvariantVectorLiftKernel NormFunctor.FunctionReductionMap NormFunctor.CochainReductionKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.InvariantsLevelComparison
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q n : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : TaylorWilesLevelData E F m q n 𝒢 K X₀}
  {A : Type} [CommRing A] [Algebra (OE E) A] [IsNoetherianRing A] {d : ℕ}
  {aA : (Level.triv A (Y.D.lev ⊥)).Act (MvPolynomial Y.I A)}
  {ρ : Representation (MvPolynomial Y.I A) (GQ Y.w m) (Fn aA (Fin d → A))}
  (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
  {M₀ : Type} [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) M₀]
  (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) Γ M₀) (e₀ : M₀ ≃+ fixedVectors₂ ρ (MaximalCompactAtQ Y.w m))
  {B : Type} [CommRing B] [Algebra (OE E) B] (φ : A →+* B)

theorem lev_le : ∀ k ∈ K, k ∈ Y.D.lev (MaximalCompactAtQ Y.w m) := fun k hk => ⟨hk, Y.D.pK k hk⟩
theorem lev_ge : ∀ k ∈ Y.D.lev (MaximalCompactAtQ Y.w m), k ∈ K := fun k hk => hk.1

theorem equiv_C_smul_eq_smul (he₀C : ∀ (c : MvPolynomial Y.I A) y,
    e₀ ((C c : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) • y) = c • e₀ y) : ∀ (c : MvPolynomial Y.I A) x,
    (e₀ ((C c : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) • x) : Fn aA (Fin d → A)) = c • (e₀ x : Fn aA (Fin d → A)) :=
  fun c x => by rw [he₀C]; rfl

theorem kerK0 (hfix : InvariantsAreSubgroupInvariantFunctions aA ρ (MaximalCompactAtQ Y.w m) (Y.D.lev (MaximalCompactAtQ Y.w m)))
    (he₀C : ∀ (c : MvPolynomial Y.I A) y,
    e₀ ((C c : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) • y) = c • e₀ y) (x : M₀) : (∀ g i, φ ((e₀.toAddMonoidHom x : Fn aA (Fin d → A)).val g i) = 0) ↔
    x ∈ ((((RingHom.ker φ).map C).map C : Ideal (MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A))) • ⊤ :
      Submodule (MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) M₀) := by
  have := forall_map_val_eq_zero_iff_mem_ker_smul_top (R' := MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) hfix e₀ C
    (equiv_C_smul_eq_smul e₀ he₀C) φ x
  rw [MvPolynomial.algebraMap_eq] at this
  exact this

theorem fg_ker : (((RingHom.ker φ).map C).map C : Ideal (MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A))).FG :=
  Ideal.FG.map (Ideal.FG.map (IsNoetherian.noetherian (RingHom.ker φ)) C) C

theorem kLev (hcr : NormFunctor.C.CoRed) (hfix : InvariantsAreSubgroupInvariantFunctions aA ρ (MaximalCompactAtQ Y.w m) (Y.D.lev (MaximalCompactAtQ Y.w m)))
    (he₀C : ∀ (c : MvPolynomial Y.I A) y,
      e₀ ((C c : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) • y) = c • e₀ y)
    (he₀ρ : ∀ g y, (e₀ (ρ₀ g y) : Fn aA (Fin d → A)) = AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι g (e₀ y))
    (hφs : Function.Surjective φ) (hφ : ∀ o, φ (algebraMap (OE E) A o) = algebraMap (OE E) B o) (j : ℕ) : Nonempty ((inhomogeneousCochainComplex ρ₀).H (((RingHom.ker φ).map C).map C) j ≃
    AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W B) ι j) :=
  (coRedApp W ι (Level.triv (OE E) K).scalarHeckeAction hcr hfix lev_le lev_ge φ hφs hφ ρ₀ _ (fg_ker φ) e₀.toAddMonoidHom
    e₀.surjective he₀ρ (kerK0 e₀ φ hfix he₀C) j).1

theorem level_invariants_annihilator (hcr : NormFunctor.C.CoRed) (hfix : InvariantsAreSubgroupInvariantFunctions aA ρ (MaximalCompactAtQ Y.w m) (Y.D.lev (MaximalCompactAtQ Y.w m)))
    (hsysA : IsSys aA (X₀ ∘ Y.inj))
    (hhk : ∀ f ∈ fixedVectors₂ ρ (MaximalCompactAtQ Y.w m), ∀ z, (hkG ρ (MaximalCompactAtQ Y.w m) (MaximalCompactAtQ Y.w m) (piQ Y.ϖ z.1 (firstS m (z.2.val + 1))) f).val =
      transl _ (opS A (X₀ (Y.sph z))) f.val)
    (he₀C : ∀ (c : MvPolynomial Y.I A) y,
      e₀ ((C c : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) • y) = c • e₀ y)
    (he₀X : ∀ z y, (e₀ ((X z : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)) • y) : Fn aA (Fin d → A)) =
      hkG ρ (MaximalCompactAtQ Y.w m) (MaximalCompactAtQ Y.w m) (piQ Y.ϖ z.1 (firstS m (z.2.val + 1))) (e₀ y))
    (he₀ρ : ∀ g y, (e₀ (ρ₀ g y) : Fn aA (Fin d → A)) = AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι g (e₀ y))
    (hφs : Function.Surjective φ) (hφ : ∀ o, φ (algebraMap (OE E) A o) = algebraMap (OE E) B o)
    (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (hsys : IsSys a₀ X₀)
    (σA : PS E (q * 1) →+* A) (hσ : ∀ c, φ (σA c) = algebraMap (OE E) B (DerivedPatching.cc E (q * 1) c)) (j : ℕ) (f : Y.PP) :
    eval₂Hom ((C : MvPolynomial Y.I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)).comp
        ((C : A →+* MvPolynomial Y.I A).comp σA)) (Sum.elim (fun i => C (X i)) X) f ∈
      (inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((RingHom.ker φ).map C).map C) j ↔ AnnihilatesLatticeCohomology a₀ ι W B j (Y.β f) := by
  have h2 := (coRedApp W ι a₀ hcr hfix lev_le lev_ge φ hφs hφ ρ₀ _ (fg_ker φ) e₀.toAddMonoidHom e₀.surjective he₀ρ
    (kerK0 e₀ φ hfix he₀C) j).2
  refine h2 _ (Y.β f) fun x => ?_
  refine smul_compat_mvPolynomial_induction _ Y.β ((invariantVectorReduction a₀ hfix lev_le φ.toAddMonoidHom).comp e₀.toAddMonoidHom) (fun c x => ?_) (fun v x => ?_) f x
  · have e1 : eval₂Hom ((C : MvPolynomial Y.I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)).comp
        ((C : A →+* MvPolynomial Y.I A).comp σA)) (Sum.elim (fun i => C (X i)) X) (C c) = C (C (σA c)) := by simp
    have e2 : Y.β (C c) = algebraMap (OE E) (MvPolynomial I₀ (OE E)) (DerivedPatching.cc E (q * 1) c) := by
      simp [TaylorWilesLevelData.β, MvPolynomial.algebraMap_eq]
    rw [e1, e2]
    exact red_const a₀ hfix lev_le φ (y := e₀ x) (y' := e₀ (C (C (σA c)) • x)) (σA c)
      (fun g => by rw [he₀C]; exact smul_alg aA (σA c) (e₀ x : Fn aA (Fin d → A)) g) _ (hσ c)
  · rcases v with i | z
    · have e1 : eval₂Hom ((C : MvPolynomial Y.I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)).comp
          ((C : A →+* MvPolynomial Y.I A).comp σA)) (Sum.elim (fun i => C (X i)) X) (X (Sum.inl i)) = C (X i) := by
        simp
      have e2 : Y.β (X (Sum.inl i)) = X (Y.inj i) := by simp [TaylorWilesLevelData.β]
      rw [e1, e2]
      refine red_gen a₀ hfix lev_le φ.toAddMonoidHom (y := e₀ x) (y' := e₀ (C (X i) • x)) (X₀ (Y.inj i)) ?_ _ (hsys _)
      rw [equiv_C_smul_eq_smul e₀ he₀C, ArithmeticGroupCohomology.Fn.smul_val]
      exact Level.Act.congr _ (hsysA i) (e₀ x : Fn aA (Fin d → A)).2
    · have e1 : eval₂Hom ((C : MvPolynomial Y.I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)).comp
          ((C : A →+* MvPolynomial Y.I A).comp σA)) (Sum.elim (fun i => C (X i)) X) (X (Sum.inr z)) = X z := by
        simp
      have e2 : Y.β (X (Sum.inr z)) = X (Y.sph z) := by simp [TaylorWilesLevelData.β]
      rw [e1, e2]
      refine red_gen a₀ hfix lev_le φ.toAddMonoidHom (y := e₀ x) (y' := e₀ (X z • x)) (X₀ (Y.sph z)) ?_ _ (hsys _)
      rw [he₀X]
      exact hhk _ (e₀ x).2 z

end NormFunctor.InvariantsLevelComparison

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open TameTaylorWilesSystems (Fv Gv firstS)
open ArithmeticGroupCohomology (Level Fn transl)
open DerivedPatching (Cx)
open MvPolynomial
open NormFunctor.InvariantVectorLiftKernel NormFunctor.FunctionReductionMap NormFunctor.CochainReductionKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.IwahoriLevelTrace

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q n : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : TaylorWilesLevelData E F m q n 𝒢 K X₀}
  {A : Type} [CommRing A] [Algebra (OE E) A] [IsNoetherianRing A] {d : ℕ}
  {aA : (Level.triv A (Y.D.lev ⊥)).Act (MvPolynomial Y.I A)}
  {ρ : Representation (MvPolynomial Y.I A) (GQ Y.w m) (Fn aA (Fin d → A))}
  (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
  {R : Type} [CommRing R] {M₁ : Type} [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R Γ M₁)
  {M : ℕ} (e₁ : M₁ ≃+ fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M))
  (α : MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A) →+* R) (δ : Fin q × Fin m → Rˣ)

def traceToIwahori₂ (htr : ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M), hkG ρ (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1 x ∈ fixedVectors₂ ρ (IwQ Y.w m)) :
    fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M) →+ fixedVectors₂ ρ (IwQ Y.w m) where
  toFun y := ⟨hkG ρ (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1 y, htr y y.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' y z := Subtype.ext (map_add _ _ _)

theorem iwahori_level_invariants (hcr : NormFunctor.C.CoRed) (hfixI : InvariantsAreSubgroupInvariantFunctions aA ρ (IwQ Y.w m) (Y.D.lev (IwQ Y.w m)))
    (htr : ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M), hkG ρ (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1 x ∈ fixedVectors₂ ρ (IwQ Y.w m))
    (hfinIK : Finite (IwQ Y.w m ⧸ TameTaylorWilesSystems.cap (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1))
    (htrsurj : ∀ y ∈ fixedVectors₂ ρ (IwQ Y.w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M), hkG ρ (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1 x = y)
    (htrker : ∀ (𝔠 : Ideal A), ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M),
      hkG ρ (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1 x ∈ 𝔠.map (C : A →+* MvPolynomial Y.I A) • fixedVectors₂ ρ (IwQ Y.w m) ↔
        x ∈ 𝔠.map (C : A →+* MvPolynomial Y.I A) • fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M) ⊔
          ⨆ z, (fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M)).map (ρ (diamondElementPi Y.u z) - 1))
    (hcomm : ∀ γ g x, AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι γ (ρ g x) =
      ρ g (AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι γ x))
    (he₁C : ∀ c x, e₁ (α (C c) • x) = c • e₁ x)
    (he₁δ : ∀ z x, (e₁ ((δ z : R) • x) : Fn aA (Fin d → A)) = ρ (diamondElementPi Y.u z) (e₁ x))
    (he₁ρ : ∀ g x, (e₁ (ρ₁ g x) : Fn aA (Fin d → A)) = AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι g (e₁ x))
    {B : Type} [CommRing B] [Algebra (OE E) B] (φ : A →+* B) (hφs : Function.Surjective φ)
    (hφ : ∀ o, φ (algebraMap (OE E) A o) = algebraMap (OE E) B o) (j : ℕ) :
    Nonempty ((inhomogeneousCochainComplex ρ₁).H (diamondAugmentationIdeal δ ⊔ (RingHom.ker φ).map (α.comp ((C : _ →+* MvPolynomial (Fin q × Fin m) _).comp
      (C : A →+* MvPolynomial Y.I A)))) j ≃ AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) (Y.D.lev (IwQ Y.w m))).scalarHeckeAction (latticeRepBaseChange W B) ι j) := by
  have hfg : (diamondAugmentationIdeal δ ⊔ (RingHom.ker φ).map (α.comp ((C : _ →+* MvPolynomial (Fin q × Fin m) _).comp
      (C : A →+* MvPolynomial Y.I A)))).FG :=
    Submodule.FG.sup (Submodule.fg_span (Set.finite_range _))
      (Ideal.FG.map (IsNoetherian.noetherian (RingHom.ker φ)) _)
  refine (coRedApp W ι (Level.triv (OE E) (Y.D.lev (IwQ Y.w m))).scalarHeckeAction hcr hfixI (fun k hk => hk) (fun k hk => hk)
    φ hφs hφ ρ₁ _ hfg ((traceToIwahori₂ htr).comp e₁.toAddMonoidHom) (fun y => ?_) (fun γ x => ?_) (fun x => ?_) j).1
  · obtain ⟨x, hx, e⟩ := htrsurj y y.2
    exact ⟨e₁.symm ⟨x, hx⟩, Subtype.ext (by simp [traceToIwahori₂, e])⟩
  · show hkG ρ (IwQ Y.w m) (IwahoriPowerSubgroupPi Y.w m M) 1 (e₁ (ρ₁ γ x)) = _
    rw [he₁ρ, CochainReductionKernel.hkG_equivariant ρ _ hcomm _ _ _ hfinIK]
    rfl
  · have h1 := ker_mem hfixI (RingHom.ker φ) ((traceToIwahori₂ htr).comp e₁.toAddMonoidHom x).2
    rw [MvPolynomial.algebraMap_eq] at h1
    have h2 := htrker (RingHom.ker φ) _ (e₁ x).2
    have h3 := transp (fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m M)) e₁ (α.comp C) (fun c x => by rw [RingHom.comp_apply, he₁C]; rfl)
      (fun z => (δ z : R) - 1) (fun z => ρ (diamondElementPi Y.u z) - 1)
      (fun z x => by rw [sub_smul, one_smul, map_sub, AddSubgroupClass.coe_sub, he₁δ]; rfl)
      ((RingHom.ker φ).map C) x
    simp only [RingHom.mem_ker] at h1
    refine h1.trans (h2.trans (h3.symm.trans ?_))
    rw [Ideal.map_map, sup_comm]; rfl

end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q n : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : TaylorWilesLevelData E F m q n 𝒢 K X₀}
  {A : Type} [CommRing A] [Algebra (OE E) A] {d : ℕ}
  {aA : (Level.triv A (Y.D.lev ⊥)).Act (MvPolynomial Y.I A)}
  {ρ : Representation (MvPolynomial Y.I A) (GQ Y.w m) (Fn aA (Fin d → A))}
  (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
  {R : Type} [CommRing R] {M₁ : Type} [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R Γ M₁)
  (e₁ : M₁ ≃+ fixedVectors₂ ρ (IwahoriPowerSubgroupPi Y.w m (l ^ n)))

theorem k1Kill (hcs : NormFunctor.C.CoSum) (hfix1 : InvariantsAreSubgroupInvariantFunctions aA ρ (IwahoriPowerSubgroupPi Y.w m (l ^ n)) (Y.D.lev (IwahoriPowerSubgroupPi Y.w m (l ^ n))))
    {N b : ℕ} (ν : A ≃+ (Fin N → IntegersModPrimePow E b)) (hν : ∀ o x, ν (algebraMap (OE E) A o * x) = o • ν x)
    (he₁ρ : ∀ g x, (e₁ (ρ₁ g x) : Fn aA (Fin d → A)) = AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι g (e₁ x))
    (ψ : Y.T₁ →+* R)
    (hψC : ∀ o x g, (e₁ (ψ (C o) • x) : Fn aA (Fin d → A)).val g = algebraMap (OE E) A o • (e₁ x : Fn aA (Fin d → A)).val g)
    (hψX : ∀ v x, (e₁ (ψ (X v) • x) : Fn aA (Fin d → A)).val =
      transl _ (opS A (Sum.elim (X₀ ∘ Y.inj) (Sum.elim (fun z => {Y.D.j (diamondElementPi Y.u z)}) Y.XU) v))
        (e₁ x : Fn aA (Fin d → A)).val)
    (f : Y.T₁) (hf : ∀ j, AnnihilatesLatticeCohomology Y.a₁ ι W (IntegersModPrimePow E b) j f) (j : ℕ) : ψ f ∈ (inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j := by
  let φi : Fin N → (A →+ IntegersModPrimePow E b) := fun i => (Pi.evalAddMonoidHom _ i).comp ν.toAddMonoidHom
  have hφi : ∀ i (o : OE E) x, φi i (algebraMap (OE E) A o * x) = o • φi i x := fun i o x => by
    simp only [φi, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
    exact congrFun (hν o x) i
  let ui : Fin N → (M₁ →+ Fn Y.a₁ (Fin d → IntegersModPrimePow E b)) := fun i =>
    (invariantVectorReduction Y.a₁ hfix1 (fun k hk => hk) (φi i)).comp e₁.toAddMonoidHom
  let u : M₁ →+ (Fin N → Fn Y.a₁ (Fin d → IntegersModPrimePow E b)) := AddMonoidHom.pi ui
  have hinj : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ∀ g k, (e₁ x : Fn aA (Fin d → A)).val g k = 0 := fun g k => by
      apply ν.injective
      funext i
      have := congrArg (fun F => (F i).val g k) hx
      rw [map_zero]
      exact this
    have : e₁ x = 0 := Subtype.ext (ArithmeticGroupCohomology.Fn.ext fun g => funext fun k => h1 g k)
    simpa using this
  have hsurj : Function.Surjective u := fun Fa => by
    obtain ⟨y, hy, e⟩ := (hfix1 fun g k => ν.symm fun i => (Fa i).val g k).1 fun c hc x => by
      have h : ∀ i, (Fa i).val (x * c) = (Fa i).val x := fun i => ((Fa i).2 ⟨c, hc⟩ x).trans (one_smul _ _)
      simp only [h]
    refine ⟨e₁.symm ⟨y, hy⟩, funext fun i => ArithmeticGroupCohomology.Fn.ext fun g => funext fun k => ?_⟩
    simp [u, ui, φi, invariantVectorReduction_val, e]
  let ε : M₁ ≃+ (Fin N → Fn Y.a₁ (Fin d → IntegersModPrimePow E b)) := AddEquiv.ofBijective u ⟨hinj, hsurj⟩
  refine hcs R Y.T₁ Γ M₁ (Fn Y.a₁ (Fin d → IntegersModPrimePow E b)) ρ₁ (AutomorphicCohomology.coefficientRepresentation Y.a₁ (latticeRepBaseChange W (IntegersModPrimePow E b)) ι) N ε (ψ f) f
    (fun γ x i => ?_) (fun x i => ?_) j (hf j)
  · refine ArithmeticGroupCohomology.Fn.ext fun g => funext fun k => ?_
    show φi i ((e₁ (ρ₁ γ x) : Fn aA (Fin d → A)).val g k) = _
    rw [he₁ρ]
    exact map_repA_wMat_apply W (φi i) (hφi i) γ _ k
  · show ui i (ψ f • x) = f • ui i x
    refine smul_compat_mvPolynomial_induction ψ (RingHom.id _) (ui i) (fun c x => ?_) (fun v x => ?_) f x
    · refine ArithmeticGroupCohomology.Fn.ext fun g => funext fun k => ?_
      show φi i ((e₁ (ψ (C c) • x) : Fn aA (Fin d → A)).val g k) = ((C c : Y.T₁) • ui i x).val g k
      rw [hψC, ← MvPolynomial.algebraMap_eq, InvariantVectorLiftKernel.smul_alg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hφi]
      rfl
    · exact red_gen Y.a₁ hfix1 (fun k hk => hk) (φi i) _ (hψX v x) (X v) (Y.sys₁ v)

end

end NormFunctor.IwahoriLevelTrace

end
end
