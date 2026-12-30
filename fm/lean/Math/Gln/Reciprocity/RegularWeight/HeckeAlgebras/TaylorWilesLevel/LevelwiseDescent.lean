import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.CoefficientBaseChange
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial IsDedekindDomain NumberField
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseMaps
open T CoeffBaseChangeDefs LevelwiseBaseChange
section
variable {O A A' Γ F ℋ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Group Γ] [Field F]
  [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ}
  {J : Ideal A} {J' : Ideal A'} {η : Fin h → A} {η' : Fin h → A'} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
def IsCompatibleLevelRingMap (η : Fin h → A) (η' : Fin h → A') (ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n) (ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n) : Prop :=
  (∀ n x, InvariantRing.val _ _ (ρ n x) = ρ' n (InvariantRing.val _ _ x)) ∧ (∀ n z, ρ' n (𝒬.δ J n z : 𝒬.R J n) = (𝒬.δ J' n z : 𝒬.R J' n)) ∧
    ∀ n z, ρ' n (𝒬.P J η c n z) = 𝒬.P J' η' c n z
def PreservesWeylRelations (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ)
    (M' : ProfiniteCoefficientModule A' P.Δ) (φ : ∀ n i, DepthQuotientValues Pk.𝒞 P M n i →+ DepthQuotientValues Pk'.𝒞 P M' n i) : Prop :=
  ∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x x',
    (∀ z, Pk.e n _ x' z = (Y.map fun g => Pk.e n _ x (g⁻¹ • z)).sum) →
    ∀ z, Pk'.e n _ (φ n i x') z = (Y.map fun g => Pk'.e n _ (φ n i x) (g⁻¹ • z)).sum
end
def LevelwiseMapsExist : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (A' : Type) [CommRing A'] [Algebra O A']
  (J' : Ideal A') (f : A →ₐ[O] A') (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c), J ≤ J'.comap f → ∀ ρ, 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ →
    ∀ (𝒢 σ : Type) [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (e : M.X ≃+ M'.X),
      IsTopologicallyNilpotentOn J' M' → (∀ x v, e (x • v) = f x • e v) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) → (∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i) →
      ∃ (ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n) (L : LevelwiseSemilinearMaps Pk.𝒞 Pk'.𝒞 ρ' P M M'), IsCompatibleLevelRingMap (c := c) η (f ∘ η) ρ ρ' ∧
        PreservesWeylRelations Pk Pk' P M M' L.φ ∧ PreservesWeylRelations Pk' Pk P M' M L.ψ
def LevelwiseMapsDescend : Prop := ∀ (O A A' Γ F ℋ Z : Type) [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Group Γ]
  [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] (l q m h : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U)
  (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (J' : Ideal A') (η : Fin h → A) (η' : Fin h → A') (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
  (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) (ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n) (ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n)
  (𝒢 σ : Type) [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (L : LevelwiseSemilinearMaps Pk.𝒞 Pk'.𝒞 ρ' P M M'),
  IsCompatibleLevelRingMap (c := c) η η' ρ ρ' → PreservesWeylRelations Pk Pk' P M M' L.φ → PreservesWeylRelations Pk' Pk P M' M L.ψ → Nonempty (LevelwiseSemilinearMaps Pk.𝒟 Pk'.𝒟 ρ P M M')
theorem asm (h₁ : LevelwiseMapsExist) (h₂ : LevelwiseMapsDescend) : BaseChangeLevelwiseMaps := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A' _ _ J' f Pk' hJ ρ hρ 𝒢 σ _ P M M' e hN he hδ hF
  obtain ⟨ρ', L, hR, hW, hW'⟩ := h₁ O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A' J' f Pk' hJ ρ hρ 𝒢 σ P M M' e hN he hδ hF
  exact h₂ O A A' Γ F ℋ Z l q m h U Λ 𝒬 J J' η (f ∘ η) c Pk Pk' ρ ρ' 𝒢 σ P M M' L hR hW hW'
end LevelwiseMaps
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace QuotientDescent
variable {A A' X X' : Type} [CommRing A] [CommRing A'] [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A' X']
  (f : A →+* A') (u : X →+ X') (hu : ∀ (a : A) v, u (a • v) = f a • u v) {K : Ideal A} {K' : Ideal A'} (hK : K ≤ K'.comap f)
include hu hK in
theorem u_mem (v : X) (hv : v ∈ (K • ⊤ : Submodule A X)) : u v ∈ (K' • ⊤ : Submodule A' X') := by
  refine Submodule.smul_induction_on hv (fun a ha w _ => ?_) fun x y hx hy => ?_
  · rw [hu]; exact Submodule.smul_mem_smul (hK ha) trivial
  · rw [map_add]; exact add_mem hx hy
def bar : X ⧸ (K • ⊤ : Submodule A X) →+ X' ⧸ (K' • ⊤ : Submodule A' X') :=
  QuotientAddGroup.lift (K • ⊤ : Submodule A X).toAddSubgroup ((K' • ⊤ : Submodule A' X').mkQ.toAddMonoidHom.comp u)
    fun v hv => by
      show Submodule.Quotient.mk (u v) = (0 : X' ⧸ (K' • ⊤ : Submodule A' X'))
      exact (Submodule.Quotient.mk_eq_zero _).2 (u_mem f u hu hK v hv)
theorem bar_mk (v : X) : bar f u hu hK (Submodule.Quotient.mk v) = Submodule.Quotient.mk (u v) := rfl
theorem bar_smul (a : A) (y : X ⧸ (K • ⊤ : Submodule A X)) : bar f u hu hK (a • y) = f a • bar f u hu hK y := by
  induction y using Submodule.Quotient.induction_on with
  | H v => rw [← Submodule.Quotient.mk_smul, bar_mk, bar_mk, hu, Submodule.Quotient.mk_smul]
theorem bar_bij (hb : Function.Bijective u) (h0 : (K' • ⊤ : Submodule A' X') = ⊥) : Function.Bijective (bar f u hu hK) := by
  refine ⟨fun y y' hy => ?_, fun y' => ?_⟩
  · induction y using Submodule.Quotient.induction_on with
    | H v => induction y' using Submodule.Quotient.induction_on with
      | H v' =>
        rw [bar_mk, bar_mk, Submodule.Quotient.eq, h0, Submodule.mem_bot, ← map_sub] at hy
        have h1 : v - v' = 0 := hb.1 (hy.trans (map_zero u).symm)
        exact (Submodule.Quotient.eq _).2 (h1 ▸ zero_mem _)
  · induction y' using Submodule.Quotient.induction_on with
    | H v' => obtain ⟨v, rfl⟩ := hb.2 v'; exact ⟨_, bar_mk f u hu hK v⟩
end QuotientDescent
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseLift
variable {A A' Γ F ℋ Z : Type} [CommRing A] [CommRing A'] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z]
  [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {J' : Ideal A'}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A' Γ U (𝒬.R J')} {e' : ∀ n (X : ModuleCat.{0} A'), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J' n X)}
  (hC' : IsC 𝒬 J' Γ Z 𝒞' e') (n : ℕ)
include hC hC' in
theorem ex (X : ModuleCat.{0} A) (X' : ModuleCat.{0} A') (θ : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J' n X') (x : ((𝒞.F n).obj X).V) :
    ∃ y, e' n X' y = fun z => θ (e n X x z) :=
  (hC'.rng n X' _).2 fun k hk z => congrArg θ (((hC.rng n X (e n X x)).1 ⟨x, rfl⟩) k hk z)
def lift (X : ModuleCat.{0} A) (X' : ModuleCat.{0} A') (θ : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J' n X') :
    ((𝒞.F n).obj X).V →+ ((𝒞'.F n).obj X').V where
  toFun x := Classical.choose (ex hC hC' n X X' θ x)
  map_zero' := hC'.inj n X' (by
    rw [Classical.choose_spec (ex hC hC' n X X' θ 0), map_zero]; funext z; simp)
  map_add' x y := hC'.inj n X' (by
    rw [Classical.choose_spec (ex hC hC' n X X' θ (x + y)), map_add (e' n X'), Classical.choose_spec (ex hC hC' n X X' θ x),
      Classical.choose_spec (ex hC hC' n X X' θ y)]
    funext z; simp)
variable {X : ModuleCat.{0} A} {X' : ModuleCat.{0} A'} (θ : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J' n X')
theorem lift_val (x : ((𝒞.F n).obj X).V) (z : Z) : e' n X' (lift hC hC' n X X' θ x) z = θ (e n X x z) :=
  congrFun (Classical.choose_spec (ex hC hC' n X X' θ x)) z
theorem lift_eq (x : ((𝒞.F n).obj X).V) (y : ((𝒞'.F n).obj X').V) (h : ∀ z, e' n X' y z = θ (e n X x z)) :
    lift hC hC' n X X' θ x = y :=
  hC'.inj n X' (funext fun z => (lift_val hC hC' n θ x z).trans (h z).symm)
theorem lift_rho (γ : Γ) (x : ((𝒞.F n).obj X).V) :
    lift hC hC' n X X' θ (((𝒞.F n).obj X).ρ γ x) = ((𝒞'.F n).obj X').ρ γ (lift hC hC' n X X' θ x) :=
  (lift_eq hC hC' n θ _ _ fun z => by rw [hC'.act, lift_val, hC.act]).symm.symm
theorem lift_zero (h0 : θ = 0) (x : ((𝒞.F n).obj X).V) : lift hC hC' n X X' θ x = 0 :=
  lift_eq hC hC' n θ x 0 fun z => by rw [map_zero, h0]; rfl
theorem weyl_lift_translate_sum (Y : Multiset ℋ) (x x' : ((𝒞.F n).obj X).V) (h : ∀ z, e n X x' z = (Y.map fun g => e n X x (g⁻¹ • z)).sum)
    (z : Z) : e' n X' (lift hC hC' n X X' θ x') z = (Y.map fun g => e' n X' (lift hC hC' n X X' θ x) (g⁻¹ • z)).sum := by
  rw [lift_val, h, map_multiset_sum, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro g _; rw [Function.comp_apply, lift_val]
theorem lift_nat {X₂ : ModuleCat.{0} A} {X₂' : ModuleCat.{0} A'} (θ₂ : CoefficientReduction Λ J n X₂ →+ CoefficientReduction Λ J' n X₂') (g : X ⟶ X₂) (g' : X' ⟶ X₂')
    (hθ : ∀ y, θ₂ (((moduleReductionFunctor _).map g).hom y) = ((moduleReductionFunctor _).map g').hom (θ y)) (x : ((𝒞.F n).obj X).V) :
    lift hC hC' n X₂ X₂' θ₂ (((𝒞.F n).map g).hom x) = ((𝒞'.F n).map g').hom (lift hC hC' n X X' θ x) :=
  lift_eq hC hC' n θ₂ _ _ fun z => by rw [hC'.nat, lift_val, hC.nat, hθ]
theorem lift_inv (θ' : CoefficientReduction Λ J' n X' →+ CoefficientReduction Λ J n X) (h : ∀ y, θ' (θ y) = y) (x : ((𝒞.F n).obj X).V) :
    lift hC' hC n X' X θ' (lift hC hC' n X X' θ x) = x :=
  lift_eq hC' hC n θ' _ _ fun z => by rw [lift_val]; exact (h _).symm
end LevelwiseLift
end Classicality
end
end
section

open NormFunctor.DiamondLaurentRing
open scoped Classical

noncomputable section
namespace Classicality
namespace DiamondLaurentGeneration
variable {T ι : Type} [CommRing T] {M : ℕ}
theorem subAll [Fintype ι] (S : Subalgebra T (DiamondLaurentAlgebra T ι M)) (hd : ∀ z, ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) ∈ S)
    (hdi : ∀ z, ((diamondLaurentDeltaUnit z)⁻¹ : (DiamondLaurentAlgebra T ι M)ˣ).val ∈ S)
    (ht : ∀ z, ((tUnit z : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) ∈ S) (hi : ∀ z, ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T ι M)ˣ).val ∈ S) : S = ⊤ := by
  let P : AddSubmonoid (DiamondLaurentExponent ι M) :=
    { carrier := {p | AddMonoidAlgebra.single p (1 : T) ∈ S}
      add_mem' := fun {p p'} hp hp' => by
        simp only [Set.mem_ofPred_eq] at hp hp' ⊢
        have := S.mul_mem hp hp'
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        exact S.one_mem }
  have h1 : ∀ z (c : ZMod M), ((Pi.single z c, 0) : DiamondLaurentExponent ι M) ∈ P := by
    intro z c
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, (b : ZMod M) = c := ⟨_, ZMod.intCast_zmod_cast c⟩
    have e : ((Pi.single z (b : ZMod M), 0) : DiamondLaurentExponent ι M) = b.toNat • (Pi.single z 1, 0) + (-b).toNat • (-Pi.single z 1, 0) := by
      ext y
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply]
        split_ifs
        · simp only [nsmul_eq_mul, mul_one, smul_neg]
          have hb : (b : ZMod M) = ((b.toNat : ℤ) : ZMod M) - (((-b).toNat : ℤ) : ZMod M) := by
            rw [← Int.cast_sub]; congr 1; omega
          rw [hb]; push_cast; ring
        · simp
      · simp
    rw [e]
    exact P.add_mem (AddSubmonoid.nsmul_mem _ (hd z) _) (AddSubmonoid.nsmul_mem _ (hdi z) _)
  have h2 : ∀ z (b : ℤ), ((0, Pi.single z b) : DiamondLaurentExponent ι M) ∈ P := by
    intro z b
    have e : ((0, Pi.single z b) : DiamondLaurentExponent ι M) = b.toNat • (0, Pi.single z 1) + (-b).toNat • (0, -Pi.single z 1) := by
      ext y
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply]
        split_ifs <;> simp <;> omega
    rw [e]
    exact P.add_mem (AddSubmonoid.nsmul_mem _ (ht z) _) (AddSubmonoid.nsmul_mem _ (hi z) _)
  have hall : ∀ p : DiamondLaurentExponent ι M, p ∈ P := by
    intro p
    have e : p = ∑ z, (((Pi.single z (p.1 z), 0) : DiamondLaurentExponent ι M) + (0, Pi.single z (p.2 z))) := by
      rw [Finset.sum_add_distrib]
      ext y
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact AddSubmonoid.sum_mem _ fun z _ => P.add_mem (h1 z _) (h2 z _)
  suffices hx : ∀ x, x ∈ S from eq_top_iff.2 fun x _ => hx x
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add f g hf hg => exact S.add_mem hf hg
  | single p c =>
    have e : AddMonoidAlgebra.single p c = algebraMap T _ c * AddMonoidAlgebra.single p 1 := by
      rw [show algebraMap T (DiamondLaurentAlgebra T ι M) c = AddMonoidAlgebra.single 0 c from rfl,
        AddMonoidAlgebra.single_mul_single]
      simp
    rw [e]
    exact S.mul_mem (S.algebraMap_mem c) (hall p)
end DiamondLaurentGeneration
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NormFunctor.DiamondLaurentRing
open NormFunctor (IwahoriPowerSubgroupPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseCompatibleAction
open LevelwiseLift
variable {A A' Γ F ℋ Z : Type} [CommRing A] [CommRing A'] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z]
  [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {J' : Ideal A'}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A' Γ U (𝒬.R J')} {e' : ∀ n (X : ModuleCat.{0} A'), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J' n X)}
  (hC' : IsC 𝒬 J' Γ Z 𝒞' e') (n : ℕ) {X : ModuleCat.{0} A} {X' : ModuleCat.{0} A'} (θ : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J' n X')
  (ρ' : 𝒬.R J n →+* 𝒬.R J' n)
def G (r : 𝒬.R J n) : Prop := ∀ x, lift hC hC' n X X' θ (r • x) = ρ' r • lift hC hC' n X X' θ x
theorem g_add {r s : 𝒬.R J n} (hr : G hC hC' n θ ρ' r) (hs : G hC hC' n θ ρ' s) : G hC hC' n θ ρ' (r + s) := fun x => by
  rw [add_smul, map_add, hr, hs, map_add, add_smul]
theorem g_mul {r s : 𝒬.R J n} (hr : G hC hC' n θ ρ' r) (hs : G hC hC' n θ ρ' s) : G hC hC' n θ ρ' (r * s) := fun x => by
  rw [mul_smul, hr, hs, map_mul, mul_smul]
theorem g_one : G hC hC' n θ ρ' 1 := fun x => by rw [one_smul, map_one, one_smul]
theorem g_zero : G hC hC' n θ ρ' 0 := fun x => by rw [zero_smul, map_zero, map_zero, zero_smul]
theorem g_neg {r : 𝒬.R J n} (hr : G hC hC' n θ ρ' r) : G hC hC' n θ ρ' (-r) := fun x => by
  rw [neg_smul, map_neg, hr, map_neg, neg_smul]
theorem g_inv (v : (𝒬.R J n)ˣ) (hv : G hC hC' n θ ρ' v.val) : G hC hC' n θ ρ' (v⁻¹).val := fun x => by
  have h1 := hv ((v⁻¹).val • x)
  rw [← mul_smul, v.mul_inv, one_smul] at h1
  have h2 : ρ' (v⁻¹).val * ρ' v.val = 1 := by rw [← map_mul, v.inv_mul, map_one]
  rw [h1, ← mul_smul, h2, one_smul]
theorem g_tr (r : 𝒬.R J n) (Y : Multiset ℋ) (hr : ∀ x z, e n X (r • x) z = (Y.map fun g => e n X x (g⁻¹ • z)).sum)
    (hr' : ∀ x z, e' n X' (ρ' r • x) z = (Y.map fun g => e' n X' x (g⁻¹ • z)).sum) : G hC hC' n θ ρ' r := fun x =>
  lift_eq hC hC' n θ (r • x) (ρ' r • lift hC hC' n X X' θ x) fun z => by
    rw [hr', hr, map_multiset_sum θ, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro g _; rw [Function.comp_apply, lift_val hC hC' n θ]
end LevelwiseCompatibleAction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NormFunctor.DiamondLaurentRing
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseMapOperatorCompat
open LevelwiseLift LevelwiseCompatibleAction
variable {A A' Γ F ℋ Z : Type} [CommRing A] [CommRing A'] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z]
  [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {J' : Ideal A'}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A' Γ U (𝒬.R J')} {e' : ∀ n (X : ModuleCat.{0} A'), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J' n X)}
  (hC' : IsC 𝒬 J' Γ Z 𝒞' e') (n : ℕ) {X : ModuleCat.{0} A} {X' : ModuleCat.{0} A'} (θ : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J' n X')
  (ρ' : 𝒬.R J n →+* 𝒬.R J' n)
theorem g_op (i : 𝒬.I n) (h : ρ' (𝒬.op J n i) = 𝒬.op J' n i) : G hC hC' n θ ρ' (𝒬.op J n i) :=
  g_tr hC hC' n θ ρ' _ (𝒬.X n i) (fun x z => hC.operatorDatum n X i x z) fun x z => by rw [h]; exact hC'.operatorDatum n X' i x z
theorem g_del (y : PlaceRankIndex q m) (h : ρ' (𝒬.δ J n y : 𝒬.R J n) = (𝒬.δ J' n y : 𝒬.R J' n)) : G hC hC' n θ ρ' (𝒬.δ J n y : 𝒬.R J n) :=
  g_tr hC hC' n θ ρ' _ {(𝒬.D n).j (diamondElementPi (Λ.u n) y)} (fun x z => by rw [hC.dia]; simp) fun x z => by
    rw [h, hC'.dia]; simp
theorem levelwise_prod_torus_operator (y : PlaceRankIndex q m) (h : ∀ i, ρ' (𝒬.t J n i : 𝒬.R J n) = (𝒬.t J' n i : 𝒬.R J' n)) :
    G hC hC' n θ ρ' (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t J n (y.1, i) : 𝒬.R J n)) := by
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1)))
    (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  refine g_tr hC hC' n θ ρ' _ Y (fun x z => hC.upOperator n X y x z Y hY) fun x z => ?_
  rw [map_prod]; simp only [h]; exact hC'.upOperator n X' y x z Y hY
end LevelwiseMapOperatorCompat
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NormFunctor.DiamondLaurentRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseMapSemilinear
open LevelwiseLift LevelwiseCompatibleAction LevelwiseMapOperatorCompat
variable {A A' Γ F ℋ Z : Type} [CommRing A] [CommRing A'] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z]
  [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A} {J' : Ideal A'}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A' Γ U (𝒬.R J')} {e' : ∀ n (X : ModuleCat.{0} A'), ((𝒞'.F n).obj X).V →+ (Z → CoefficientReduction Λ J' n X)}
  (hC' : IsC 𝒬 J' Γ Z 𝒞' e') (n : ℕ) {Y Y' : Type} [AddCommGroup Y] [Module A Y] [AddCommGroup Y'] [Module A' Y']
  (θ : CoefficientReduction Λ J n (ModuleCat.of A Y) →+ CoefficientReduction Λ J' n (ModuleCat.of A' Y')) (ρ' : 𝒬.R J n →+* 𝒬.R J' n) (f : A →+* A')
theorem g_o (a : A) (h : ρ' (𝒬.o J n a) = 𝒬.o J' n (f a))
    (hθ : ∀ y, θ (((moduleReductionFunctor _).map (ModuleCat.ofHom (a • LinearMap.id : Y →ₗ[A] Y))).hom y) =
      ((moduleReductionFunctor _).map (ModuleCat.ofHom (f a • LinearMap.id : Y' →ₗ[A'] Y'))).hom (θ y)) : G hC hC' n θ ρ' (𝒬.o J n a) := fun x => by
  have h1 := 𝒞.smul n Y a x
  have h2 := 𝒞'.smul n Y' (f a) (lift hC hC' n _ _ θ x)
  rw [hC.s] at h1
  rw [hC'.s] at h2
  rw [← h1, h, ← h2]
  exact lift_nat hC hC' n θ θ _ _ hθ x
theorem semi (hθ : ∀ (a : A) y, θ (((moduleReductionFunctor _).map (ModuleCat.ofHom (a • LinearMap.id : Y →ₗ[A] Y))).hom y) =
      ((moduleReductionFunctor _).map (ModuleCat.ofHom (f a • LinearMap.id : Y' →ₗ[A'] Y'))).hom (θ y))
    (ho : ∀ a, ρ' (𝒬.o J n a) = 𝒬.o J' n (f a)) (hi : ∀ i, ρ' (𝒬.op J n i) = 𝒬.op J' n i)
    (hd : ∀ y, ρ' (𝒬.δ J n y : 𝒬.R J n) = (𝒬.δ J' n y : 𝒬.R J' n))
    (ht : ∀ i, ρ' (𝒬.t J n i : 𝒬.R J n) = (𝒬.t J' n i : 𝒬.R J' n)) (r : 𝒬.R J n) : G hC hC' n θ ρ' r := by
  let S : Subalgebra (𝒬.T J n) (DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) :=
    { carrier := {r | G hC hC' n θ ρ' (show 𝒬.R J n from r)}
      mul_mem' := fun {r s} hr hs => g_mul hC hC' n θ ρ' hr hs
      add_mem' := fun {r s} hr hs => g_add hC hC' n θ ρ' hr hs
      algebraMap_mem' := fun c => by
        show G hC hC' n θ ρ' (algebraMap (𝒬.T J n) (𝒬.R J n) c)
        induction c using MvPolynomial.induction_on with
        | C b =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
          exact g_o hC hC' n θ ρ' f a (ho a) (hθ a)
        | add p p' hp hp' => rw [map_add]; exact g_add hC hC' n θ ρ' hp hp'
        | mul_X p i hp => rw [map_mul]; exact g_mul hC hC' n θ ρ' hp (g_op hC hC' n θ ρ' i (hi i)) }
  have hU : ∀ (i : Fin q) (k : ℕ), k ≤ m →
      G hC hC' n θ ρ' ((∏ a ∈ TameTaylorWilesSystems.firstS m k, 𝒬.t J n (i, a) : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
    intro i k hk
    rw [Units.coe_prod]
    cases k with
    | zero =>
      have : TameTaylorWilesSystems.firstS m 0 = ∅ := by ext i; simp [TameTaylorWilesSystems.firstS]
      rw [this, Finset.prod_empty]; exact g_one hC hC' n θ ρ'
    | succ k => exact levelwise_prod_torus_operator hC hC' n θ ρ' (i, ⟨k, hk⟩) ht
  have htu : ∀ z, G hC hC' n θ ρ' (𝒬.t J n z : 𝒬.R J n) := fun z => by
    have h1 := g_mul hC hC' n θ ρ' (hU z.1 (z.2.val + 1) z.2.2) (g_inv hC hC' n θ ρ' _ (hU z.1 z.2.val z.2.2.le))
    rwa [← Units.val_mul, NormFunctor.DiagonalPermutationIdentities.firstS_succ _ z.2.2, Finset.prod_insert (NormFunctor.DiagonalPermutationIdentities.notMem_firstS _ z.2.2),
      mul_inv_cancel_right] at h1
  have hS : S = ⊤ := DiamondLaurentGeneration.subAll S (fun y => g_del hC hC' n θ ρ' y (hd y))
    (fun y => g_inv hC hC' n θ ρ' _ (g_del hC hC' n θ ρ' y (hd y))) htu (fun z => g_inv hC hC' n θ ρ' _ (htu z))
  have : (show DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n) from r) ∈ S := hS ▸ Algebra.mem_top
  exact this
end LevelwiseMapSemilinear
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DepthQuotientMaps
section
variable {O A A' F ℋ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Field F] [NumberField F]
  [Group ℋ] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (J' : Ideal A') (n : ℕ)
theorem laurentMap_single₃ (J : Ideal A) (e : PlaceRankIndex q m → ℤ) (o : O) : 𝒬.laurentToHecke J n (AddMonoidAlgebra.single e o) =
    𝒬.o J n (algebraMap O A o) * ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _
theorem map_lau_eq_lau (f : A →ₐ[O] A') (ρ' : 𝒬.R J n →+* 𝒬.R J' n) (ho : ∀ a, ρ' (𝒬.o J n a) = 𝒬.o J' n (f a))
    (ht : ∀ z, ρ' (𝒬.t J n z : 𝒬.R J n) = (𝒬.t J' n z : 𝒬.R J' n)) (x : LaurentRingAtQ O q m) : ρ' (𝒬.laurentToHecke J n x) = 𝒬.laurentToHecke J' n x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single e o =>
    rw [laurentMap_single₃, laurentMap_single₃, map_mul, ho, f.commutes]
    congr 1
    have hu : ∀ z, Units.map (ρ' : 𝒬.R J n →* 𝒬.R J' n) (𝒬.t J n z) = 𝒬.t J' n z := fun z => Units.ext (ht z)
    refine (Units.coe_map (ρ' : 𝒬.R J n →* 𝒬.R J' n) _).symm.trans ?_
    rw [map_prod]
    simp only [map_zpow, hu]
end
section
variable {A A' Δ : Type} [CommRing A] [CommRing A'] [Monoid Δ] (f : A →+* A') (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule A' Δ) (e : M.X ≃+ M'.X)
  (hF : ∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i)
def uq (i : ℕ) : (M.q i).X →+ (M'.q i).X :=
  QuotientAddGroup.lift (M.F i).toAddSubgroup ((M'.F i).mkQ.toAddMonoidHom.comp e.toAddMonoidHom) fun v hv => by
    show Submodule.Quotient.mk (e v) = (0 : M'.X ⧸ M'.F i)
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hF i v).1 hv)
theorem uq_quotient_mk (i : ℕ) (v : M.X) : uq M M' e hF i (Submodule.Quotient.mk v) = Submodule.Quotient.mk (e v) := rfl
theorem uq_map_smul (he : ∀ (x : A) v, e (x • v) = f x • e v) (i : ℕ) (a : A) (y : (M.q i).X) :
    uq M M' e hF i (a • y) = f a • uq M M' e hF i y := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    show uq M M' e hF i (Submodule.Quotient.mk (a • v)) = f a • (Submodule.Quotient.mk (e v) : M'.X ⧸ M'.F i)
    rw [uq_quotient_mk, he]; rfl
theorem uq_bijective (i : ℕ) : Function.Bijective (uq M M' e hF i) := by
  refine ⟨fun y y' hy => ?_, fun y' => ?_⟩
  · induction y using Submodule.Quotient.induction_on with
    | H v => induction y' using Submodule.Quotient.induction_on with
      | H v' =>
        change (Submodule.Quotient.mk (e v) : M'.X ⧸ M'.F i) = Submodule.Quotient.mk (e v') at hy
        rw [Submodule.Quotient.eq, ← map_sub, ← hF] at hy
        exact (Submodule.Quotient.eq _).2 hy
  · induction y' using Submodule.Quotient.induction_on with
    | H v' => exact ⟨Submodule.Quotient.mk (e.symm v'), by rw [uq_quotient_mk, e.apply_symm_apply]⟩
theorem uq_act_comm (hδ : ∀ δ v, e (M.act δ v) = M'.act δ (e v)) (i : ℕ) (δ : Δ) (y : (M.q i).X) :
    uq M M' e hF i ((M.q i).act δ y) = (M'.q i).act δ (uq M M' e hF i y) := by
  induction y using Submodule.Quotient.induction_on with
  | H v => show Submodule.Quotient.mk (e (M.act δ v)) = Submodule.Quotient.mk (M'.act δ (e v)); rw [hδ]
theorem uq_qTr_comm {i i' : ℕ} (h : i ≤ i') (y : (M.q i').X) :
    uq M M' e hF i ((quotientTransition M h).1 y) = (quotientTransition M' h).1 (uq M M' e hF i' y) := by
  induction y using Submodule.Quotient.induction_on with
  | H v => rfl
end
end DepthQuotientMaps
end Classicality
end
end
