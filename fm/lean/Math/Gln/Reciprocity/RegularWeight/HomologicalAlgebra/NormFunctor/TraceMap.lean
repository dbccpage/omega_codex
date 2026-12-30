import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.TorsionModules

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ WQ ratioNormIdeal diamondEliminationIdeal diamondAugmentationIdeal)
open Classicality NormFunctor.DoubleCosetFunctionSum NormFunctor.NormSubfunctorInclusion NormFunctor.NormsAsLevelFunctions CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.NormsToLevelFunctions
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  [Fact l.Prime] [SMulCommClass Γ ℋ Z] (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J)
  {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (h1 : NormFunctor.HSetFunctionStatements.TameC1) (ht : 𝒬.Tame Z)

include h1 ht in
theorem trace_surjective_and_kernel_of_tame (n : ℕ) (X : ModuleCat.{0} A) :
    (∀ f ∈ fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m), ∃ y, hkG (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1
      (eFun hC hg n X y) = f) ∧
    ∀ x ∈ fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)),
      hkG (zmodFunctionRep (Z := Z) hg n X) (IwQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 x = 0 ↔
      x ∈ ⨆ z, (fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))).map (zmodFunctionRep (Z := Z) hg n X (diamondElementPi (Λ.u n) z) - 1) := by
  let _ := coefficientZModModule hg n X
  have hpow : ((l : ZMod (l ^ n))) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, honK, hker, -⟩ := h1 F q m (Λ.w n) l n (Λ.π n) (Λ.u n) ℋ Z 𝒬.K (𝒬.D n) (ZMod (l ^ n)) (CoefficientReduction Λ J n X)
    Fact.out (Λ.tw n) hg.1 hpow (fun z k hk x hx he => ht n z k hk x hx he)
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := honK f hf
    obtain ⟨y, rfl⟩ := eFun_surj hC hg n X x hx
    exact ⟨y, rfl⟩
  · have := hker ⊥ x hx
    rw [Submodule.bot_smul, Submodule.bot_smul, bot_sup_eq, Submodule.mem_bot] at this
    exact this

theorem iSup_elim (n : ℕ) (X : ModuleCat.{0} A) (hη : ∀ a (v : X), η a • v = 0) (x)
    (hx : x ∈ ⨆ z, (fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))).map (zmodFunctionRep (Z := Z) hg n X (diamondElementPi (Λ.u n) z) - 1)) :
    ∃ y, eFun hC hg n X y = x ∧
      y ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := by
  let _ := coefficientZModModule hg n X
  induction hx using Submodule.iSup_induction' with
  | mem z x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := eFun_surj hC hg n X f hf
    refine ⟨(𝒬.δ J n z : 𝒬.R J n) • w - w, ?_, ?_⟩
    · rw [eFun_sub, eFun_delta_smul]; rfl
    · have : (𝒬.δ J n z : 𝒬.R J n) • w - w =
          ((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z) • w := by
        rw [sub_smul, sub_smul, P_zero hC n X hη, sub_zero, one_smul]
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨z, rfl⟩) trivial
  | zero => exact ⟨0, Subtype.ext (map_zero (e n X)), zero_mem _⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y, rfl, hy⟩ := hx
    obtain ⟨y', rfl, hy'⟩ := hx'
    exact ⟨y + y', eFun_add hC hg n X y y', add_mem hy hy'⟩

def trFun (n : ℕ) (X : ModuleCat.{0} A) (y : ((𝒞.F n).obj X).V) : Z → CoefficientReduction Λ J n X :=
  (hkG (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 (eFun hC hg n X y)).1

theorem trFun_sub (n : ℕ) (X : ModuleCat.{0} A) (y y' : ((𝒞.F n).obj X).V) :
    trFun hC hg n X (y - y') = trFun hC hg n X y - trFun hC hg n X y' := by
  unfold trFun; rw [eFun_sub, map_sub]; rfl

include h1 ht in
theorem trFun_wd (n : ℕ) (X : ModuleCat.{0} A) (hη : ∀ a (v : X), η a • v = 0) (y y' : ((𝒞.F n).obj X).V)
    (hyy : (levelWithWeylOperators hC hg n).nrm X y - (levelWithWeylOperators hC hg n).nrm X y' ∈
      (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) :
    trFun hC hg n X y = trFun hC hg n X y' := by
  rw [← sub_eq_zero, ← trFun_sub]
  unfold trFun
  rw [trace_eq_hkG_norm]
  erw [map_sub ((levelWithWeylOperators hC hg n).nrm X) y y']
  exact congrArg Subtype.val ((trace_surjective_and_kernel_of_tame hC hg h1 ht n X).2 _ (eFun_fix hC hg n X _) |>.2 (elim_iSup hC hg n X hη _ hyy))

theorem trFun_add (n : ℕ) (X : ModuleCat.{0} A) (y y' : ((𝒞.F n).obj X).V) :
    trFun hC hg n X (y + y') = trFun hC hg n X y + trFun hC hg n X y' := by
  unfold trFun; rw [eFun_add, map_add]; rfl

theorem kInv (n : ℕ) (X : ModuleCat.{0} A) (f) (hf : f ∈ fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m)) :
    ∀ k ∈ 𝒬.K, ∀ z, f.1 (k • z) = f.1 z := by
  let _ := coefficientZModModule hg n X
  intro k hk z
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hf
  set g := (𝒬.D n).p k
  have hgK : g ∈ MaximalCompactAtQ (Λ.w n) m := (𝒬.D n).pK k hk
  have h1 : k * ((𝒬.D n).j g)⁻¹ ∈ 𝒬.K := mul_mem hk (inv_mem ((𝒬.D n).jK _ hgK))
  have h2 : (𝒬.D n).p (k * ((𝒬.D n).j g)⁻¹) = 1 := by simp [g, (𝒬.D n).pj]
  have e1 := congrArg (fun v => v.1 z) (hf g⁻¹ (inv_mem hgK))
  simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_inv, inv_inv,
    Module.End.one_apply] at e1
  have e2 := f.2 _ h1 h2 ((𝒬.D n).j g • z)
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] at e2
  rw [e2, e1]

theorem kInv' (n : ℕ) (X : ModuleCat.{0} A) (f : Z → CoefficientReduction Λ J n X) (hf : ∀ k ∈ 𝒬.K, ∀ z, f (k • z) = f z) :
    ∃ F ∈ fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m), F.1 = f := by
  let _ := coefficientZModModule hg n X
  refine ⟨⟨f, fun k hk _ z => hf k hk z⟩, ?_, rfl⟩
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  intro g hg'
  apply Subtype.ext; funext z
  exact hf _ (inv_mem ((𝒬.D n).jK _ hg')) z

theorem hkG_zmodFunctionRep_mem_fixS (n : ℕ) (X : ModuleCat.{0} A) (y : ((𝒞.F n).obj X).V) :
    hkG (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 (eFun hC hg n X y) ∈
      fixedVectors₂ (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m) := by
  let _ := coefficientZModModule hg n X
  exact ((NormFunctor.C.hExactM _ q (Λ.w n) m (l ^ n) (Λ.π n) (Λ.u n) (ZMod (l ^ n)) _ (zmodFunctionRep (Z := Z) hg n X) (Λ.tw n) hg.1).1
    _ (by simp) _ (by simp) 1).2 _ (eFun_fix hC hg n X y)

include hg in
theorem finite_maximalCompactAtQ_quotient_cap (n : ℕ) : Finite (MaximalCompactAtQ (Λ.w n) m ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1) :=
  ((NormFunctor.C.hExactM _ q (Λ.w n) m (l ^ n) (Λ.π n) (Λ.u n) ℤ ℤ (Representation.trivial ℤ (GQ (Λ.w n) m) ℤ) (Λ.tw n)
    hg.1).1 _ (by simp) _ (by simp) 1).1

section g
variable (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))

def pick {n : ℕ} {X : ModuleCat.{0} A} (v : ((normFunctorAtLevel hC hg hN n).obj X).V) : ((𝒞.F n).obj X).V := Classical.choose v.2

theorem pick_spec {n : ℕ} {X : ModuleCat.{0} A} (v : ((normFunctorAtLevel hC hg hN n).obj X).V) :
    Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).nrm X (pick hC hg hN v)) = v.1 := Classical.choose_spec v.2


include h1 ht in
theorem trFun_pick {n : ℕ} {X : ModuleCat.{0} A} (hη : ∀ a (v : X), η a • v = 0) (v : ((normFunctorAtLevel hC hg hN n).obj X).V)
    (y : ((𝒞.F n).obj X).V)
    (hy : (Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).nrm X y) :
      ((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = v.1) :
    trFun hC hg n X (pick hC hg hN v) = trFun hC hg n X y :=
  trFun_wd hC hg h1 ht n X hη _ _ ((Submodule.Quotient.eq _).1 ((pick_spec hC hg hN v).trans hy.symm))

def gMap (n : ℕ) (X : ModuleCat.{0} A) : ((normFunctorAtLevel hC hg hN n).obj X).V →+ (Z → CoefficientReduction Λ J n X) :=
  if hX : ∀ a (v : X), η a • v = 0 then
    AddMonoidHom.mk' (fun v => trFun hC hg n X (pick hC hg hN v)) fun v w => by
      rw [← trFun_add]
      apply trFun_pick hC hg h1 ht hN hX (v + w)
      show Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).nrm X (pick hC hg hN v + pick hC hg hN w)) = v.1 + w.1
      erw [map_add]
      rw [Submodule.Quotient.mk_add, pick_spec, pick_spec]
      rfl
  else 0

include h1 ht in
theorem gMap_inj (n : ℕ) (X : ModuleCat.{0} A) (hη : ∀ a (v : X), η a • v = 0) :
    Function.Injective (gMap hC hg h1 ht hN n X) ∧
      ∀ f, f ∈ Set.range (gMap hC hg h1 ht hN n X) ↔ ∀ k ∈ 𝒬.K, ∀ z, f (k • z) = f z := by
  let _ := coefficientZModModule hg n X
  unfold gMap
  rw [dif_pos hη]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun f => ⟨?_, fun hf => ?_⟩⟩
  · have h0 : hkG (zmodFunctionRep (Z := Z) hg n X) (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 (eFun hC hg n X (pick hC hg hN v)) = 0 :=
      Subtype.ext hv
    rw [trace_eq_hkG_norm] at h0
    obtain ⟨y', hy', hy'e⟩ := iSup_elim (c := c) hC hg n X hη _ ((trace_surjective_and_kernel_of_tame hC hg h1 ht n X).2 _ (eFun_fix hC hg n X _) |>.1 h0)
    have := eFun_inj hC hg n X hy'
    apply Subtype.ext
    rw [← pick_spec hC hg hN v, ← this]
    exact (Submodule.Quotient.mk_eq_zero _).2 hy'e
  · rintro ⟨v, rfl⟩
    exact kInv hg n X _ (hkG_zmodFunctionRep_mem_fixS hC hg n X _)
  · obtain ⟨F', hF, rfl⟩ := kInv' hg n X f hf
    obtain ⟨y, hy⟩ := (trace_surjective_and_kernel_of_tame hC hg h1 ht n X).1 F' hF
    refine ⟨⟨(levelWithWeylOperators hC hg n).mkE _ X ((levelWithWeylOperators hC hg n).nrm X y), ⟨y, rfl⟩⟩, ?_⟩
    show trFun hC hg n X (pick hC hg hN _) = F'.1
    exact (trFun_pick hC hg h1 ht hN hη _ y rfl).trans (by unfold trFun; rw [hy])

include h1 ht in
theorem gMap_val (n : ℕ) (X : ModuleCat.{0} A) (hη : ∀ a (v : X), η a • v = 0) (v : ((normFunctorAtLevel hC hg hN n).obj X).V)
    (x : ((𝒞.F n).obj X).V) (Y : Finset (GQ (Λ.w n) m))
    (hY : ∀ k ∈ MaximalCompactAtQ (Λ.w n) m, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (hYK : ∀ y ∈ Y, y ∈ MaximalCompactAtQ (Λ.w n) m)
    (hv : (Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).nrm X x) :
      ((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = v.1) (z : Z) :
    gMap hC hg h1 ht hN n X v z = ∑ y ∈ Y, e n X x (((𝒬.D n).j y)⁻¹ • z) := by
  let _ := coefficientZModModule hg n X
  unfold gMap
  rw [dif_pos hη]
  show trFun hC hg n X (pick hC hg hN v) z = _
  rw [trFun_pick hC hg h1 ht hN hη v x hv]
  exact repSum (𝒬.D n) Z _ _ Y hY hYK (finite_maximalCompactAtQ_quotient_cap hg n) _ (eFun_fix hC hg n X x) z
end g

end NormFunctor.NormsToLevelFunctions

end
