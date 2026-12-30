import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelwiseDescent
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.QuotientMaps
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelwiseMapInverse
open LevelwiseMaps QuotientDescent LevelwiseLift LevelwiseCompatibleAction LevelwiseMapSemilinear DepthQuotientMaps T CoeffBaseChangeDefs LevelwiseBaseChange
section
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (θ : P →+ Q)
def inv : Q →+ P := if hb : Function.Bijective θ then (AddEquiv.ofBijective θ hb).symm.toAddMonoidHom else 0
theorem inv_left (hb : Function.Bijective θ) (y : P) : inv θ (θ y) = y := by
  rw [inv, dif_pos hb]; exact (AddEquiv.ofBijective θ hb).symm_apply_apply y
theorem inv_right (hb : Function.Bijective θ) (y : Q) : θ (inv θ y) = y := by
  rw [inv, dif_pos hb]; exact (AddEquiv.ofBijective θ hb).apply_symm_apply y
theorem inv_zero (hb : ¬ Function.Bijective θ) : inv θ = 0 := by rw [inv, dif_neg hb]
theorem inv_comm (g : P → P) (g' : Q → Q) (hg : g 0 = 0) (h : ∀ y, θ (g y) = g' (θ y)) (y : Q) : inv θ (g' y) = g (inv θ y) := by
  by_cases hb : Function.Bijective θ
  · apply hb.1; rw [inv_right θ hb, h, inv_right θ hb]
  · rw [inv_zero θ hb]; simp [hg]
end
theorem hK {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') {J : Ideal A} {J' : Ideal A'} (hJ : J ≤ J'.comap f) (k : ℕ) :
    J ^ k ≤ (J' ^ k).comap f :=
  Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hJ) k)
theorem h0 {A' Δ : Type} [CommRing A'] [Monoid Δ] {J' : Ideal A'} (M' : ProfiniteCoefficientModule A' Δ) (i k κ : ℕ)
    (hk : (J' ^ k • ⊤ : Submodule A' M'.X) ≤ M'.F i) (hn : k ≤ κ) : (J' ^ κ • ⊤ : Submodule A' (M'.q i).X) = ⊥ := by
  rw [eq_bot_iff]; intro y hy
  refine Submodule.smul_induction_on hy (fun a ha w _ => ?_) fun x y hx hy => ?_
  · induction w using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.mem_bot]
      show (Submodule.Quotient.mk (a • v) : M'.X ⧸ M'.F i) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hk (Submodule.smul_mem_smul (Ideal.pow_le_pow_right hn ha) trivial)
  · rw [Submodule.mem_bot] at hx hy ⊢; rw [hx, hy, add_zero]
end LevelwiseMapInverse
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelFunctorLevelwiseMaps
open LevelwiseMaps QuotientDescent LevelwiseLift LevelwiseCompatibleAction LevelwiseMapSemilinear DepthQuotientMaps LevelwiseMapInverse T CoeffBaseChangeDefs LevelwiseBaseChange
theorem levelwiseMaps_holds : LevelwiseMapsExist := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A' _ _ J' f Pk' hJ ρ hρ 𝒢 σ _ P M M' e hN he hδ hF
  choose ρ' hv ho hi hdt using hρ
  have hu : ∀ i (a : A) y, uq M M' e hF i (a • y) = (f : A →+* A') a • uq M M' e hF i y :=
    fun i => uq_map_smul (f : A →+* A') M M' e hF he i
  let θ : ∀ n i, CoefficientReduction Λ J n (ModuleCat.of A (M.q i).X) →+ CoefficientReduction Λ J' n (ModuleCat.of A' (M'.q i).X) := fun n i =>
    bar (f : A →+* A') (uq M M' e hF i) (hu i) (hK (f : A →+* A') hJ (Λ.κ n))
  have hθa : ∀ n i (a : A) y, θ n i (((moduleReductionFunctor _).map (ModuleCat.ofHom (a • LinearMap.id : (M.q i).X →ₗ[A] (M.q i).X))).hom y) =
      ((moduleReductionFunctor _).map (ModuleCat.ofHom ((f : A →+* A') a • LinearMap.id : (M'.q i).X →ₗ[A'] (M'.q i).X))).hom (θ n i y) := by
    intro n i a y
    induction y using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (hu i a v)
  have hθd : ∀ n i (δ : P.Δ) y, θ n i (((moduleReductionFunctor _).map (ModuleCat.ofHom ((M.q i).act δ))).hom y) =
      ((moduleReductionFunctor _).map (ModuleCat.ofHom ((M'.q i).act δ))).hom (θ n i y) := by
    intro n i δ y
    induction y using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (uq_act_comm M M' e hF hδ i δ v)
  have hsemi : ∀ n i (r : 𝒬.R J n) x, lift Pk.hC Pk'.hC n _ _ (θ n i) (r • x) = ρ' n r • lift Pk.hC Pk'.hC n _ _ (θ n i) x :=
    fun n i => LevelwiseMapSemilinear.semi Pk.hC Pk'.hC n (θ n i) (ρ' n) (f : A →+* A') (hθa n i) (ho n) (hi n) (fun y => (hdt n y).1)
      (fun y => (hdt n y).2)
  have hbij : ∀ i, ∀ᶠ n in (U : Filter ℕ), Function.Bijective (θ n i) := fun i => by
    obtain ⟨k, hk⟩ := hN i
    exact (Λ.lim.eventually (eventually_ge_atTop k)).mono fun n hn =>
      bar_bij (f : A →+* A') (uq M M' e hF i) (hu i) (hK (f : A →+* A') hJ (Λ.κ n)) (uq_bijective M M' e hF i) (h0 M' i k _ hk hn)
  have hψs : ∀ n i (c : 𝒬.R J n) v, lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) (ρ' n c • v) =
      c • lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) v := by
    intro n i c v
    by_cases hb : Function.Bijective (θ n i)
    · have h1 : lift Pk.hC Pk'.hC n _ _ (θ n i) (lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) v) = v :=
        lift_inv Pk'.hC Pk.hC n (inv (θ n i)) (θ n i) (inv_right _ hb) v
      calc lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) (ρ' n c • v)
          = lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) (ρ' n c • lift Pk.hC Pk'.hC n _ _ (θ n i)
              (lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) v)) := by rw [h1]
        _ = lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) (lift Pk.hC Pk'.hC n _ _ (θ n i)
              (c • lift Pk'.hC Pk.hC n _ _ (inv (θ n i)) v)) := by rw [hsemi]
        _ = _ := lift_inv Pk.hC Pk'.hC n (θ n i) (inv (θ n i)) (inv_left _ hb) _
    · rw [lift_zero Pk'.hC Pk.hC n _ (inv_zero _ hb), lift_zero Pk'.hC Pk.hC n _ (inv_zero _ hb), smul_zero]
  have htr : ∀ n i i' (hii : i ≤ i') y, θ n i (((moduleReductionFunctor _).map (ModuleCat.ofHom (quotientTransition M hii).1)).hom y) =
      ((moduleReductionFunctor _).map (ModuleCat.ofHom (quotientTransition M' hii).1)).hom (θ n i' y) := by
    intro n i i' hii y
    induction y using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (uq_qTr_comm M M' e hF hii v)
  refine ⟨ρ', { φ := fun n i => lift Pk.hC Pk'.hC n _ _ (θ n i)
                ψ := fun n i => lift Pk'.hC Pk.hC n _ _ (inv (θ n i))
                φρ := fun n i γ v => lift_rho Pk.hC Pk'.hC n (θ n i) γ v
                ψρ := fun n i γ v => lift_rho Pk'.hC Pk.hC n (inv (θ n i)) γ v
                φs := fun n i c v => hsemi n i c v
                ψs := fun n i c v => hψs n i c v
                φδ := fun n i δ v => lift_nat Pk.hC Pk'.hC n (θ n i) (θ n i) _ _ (hθd n i δ) v
                ψδ := fun n i δ v => lift_nat Pk'.hC Pk.hC n (inv (θ n i)) (inv (θ n i)) _ _
                  (inv_comm (θ n i) _ _ (map_zero _) (hθd n i δ)) v
                tr := fun i i' hii => Eventually.of_forall fun n v =>
                  lift_nat Pk.hC Pk'.hC n (θ n i') (θ n i) _ _ (htr n i i' hii) v
                inv := fun i => (hbij i).mono fun n hb =>
                  ⟨fun v => lift_inv Pk.hC Pk'.hC n (θ n i) (inv (θ n i)) (inv_left _ hb) v,
                    fun v => lift_inv Pk'.hC Pk.hC n (inv (θ n i)) (θ n i) (inv_right _ hb) v⟩ },
    ⟨hv, fun n z => (hdt n z).1, fun n z => ?_⟩,
    fun n i w Y hY x x' hx z => weyl_lift_translate_sum Pk.hC Pk'.hC n (θ n i) Y x x' hx z,
    fun n i w Y hY x x' hx z => weyl_lift_translate_sum Pk'.hC Pk.hC n (inv (θ n i)) Y x x' hx z⟩
  show ρ' n (∑ a, 𝒬.o J n (η a) * 𝒬.laurentToHecke J n (c n z a)) = ∑ a, 𝒬.o J' n ((f ∘ η) a) * 𝒬.laurentToHecke J' n (c n z a)
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, ho, map_lau_eq_lau 𝒬 J J' n f (ρ' n) (ho n) (fun z => (hdt n z).2)]; rfl
end LevelFunctorLevelwiseMaps
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem QuotientFunctorLifting.dLiftR_holds : QuotientFunctorLifting.DLiftR := by
  intro O A A' Γ F ℋ Z _ _ _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J J' η η' c Pk Pk' ρ ρ' 𝒢 σ _ P M M' L hR hW hW' hY hX hX'
  exact ⟨QuotientFunctorLevelMaps.lv L hR hW hW' hY hX hX'⟩
theorem LevelwiseMaps.dLift_holds : LevelwiseMaps.LevelwiseMapsDescend := by
  intro O A A' Γ F ℋ Z _ _ _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J J' η η' c Pk Pk' ρ ρ' 𝒢 σ _ P M M' L hR hW hW'
  exact QuotientFunctorLifting.dLiftR_holds O A A' Γ F ℋ Z l q m h U Λ 𝒬 J J' η η' c Pk Pk' ρ ρ' 𝒢 σ P M M' L hR hW hW' DoubleCosetTranslateSum.exists_doubleCosetSystem_permElementPi
    (fun n i w Y hY x => DoubleCosetTranslateSum.exists_eq_sum_translates Pk n _ _ Y hY x) (fun n i w Y hY x => DoubleCosetTranslateSum.exists_eq_sum_translates Pk' n _ _ Y hY x)
end Classicality
end
end
section

namespace Classicality
namespace LevelwiseMaps
theorem cLev_holds : LevelwiseMapsExist := LevelFunctorLevelwiseMaps.levelwiseMaps_holds
end LevelwiseMaps
namespace LevelwiseBaseChange
theorem baseChangeLevelMap_holds : BaseChangeLevelwiseMaps := LevelwiseMaps.asm LevelwiseMaps.cLev_holds LevelwiseMaps.dLift_holds
end LevelwiseBaseChange
end Classicality

end
