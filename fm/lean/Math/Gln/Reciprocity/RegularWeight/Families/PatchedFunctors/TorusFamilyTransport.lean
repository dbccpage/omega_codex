import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFibre
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.TorsionPoints
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteGenerationOfLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor IsLocalRing MvPolynomial

noncomputable section
namespace ChangeOfWeight
namespace T
namespace StandardLaurentFamily

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type}
  [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) {O : Type} [CommRing O] [Algebra O A]

theorem laurent_single_neg_one_eq_inv (n : ℕ) (z : PlaceRankIndex q m) :
    𝒬.laurentToHecke J n (AddMonoidAlgebra.single (Pi.single z (-1)) (1 : O)) = (((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
  unfold GlobalLevelData.laurentToHecke
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single (Pi.single z (-1)) (1 : O)) = _
  rw [AddMonoidAlgebra.liftNC_single]
  have h1 : ((((𝒬.o J n).comp (algebraMap O A)) : O →+ 𝒬.R J n) (1 : O)) = 1 :=
    map_one ((𝒬.o J n).comp (algebraMap O A))
  rw [h1, one_mul]
  show ((∏ z', 𝒬.t J n z' ^ (Pi.single z (-1) : PlaceRankIndex q m → ℤ) z' : (𝒬.R J n)ˣ) : 𝒬.R J n) = _
  congr 1
  rw [Finset.prod_eq_single z (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Pi.single_eq_same, zpow_neg_one]

theorem pStd (η : Fin q → A) (n : ℕ) (z : PlaceRankIndex q m) :
    𝒬.P J η (cStd O q m) n z = 𝒬.o J n (η z.1) * (((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
  unfold GlobalLevelData.P cStd
  rw [Finset.sum_eq_single z.1 (fun b _ hb => by rw [if_neg hb, map_zero, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [if_pos rfl, laurent_single_neg_one_eq_inv]

theorem elimMem (η : Fin q → A) (n : ℕ) (z : PlaceRankIndex q m) :
    ((𝒬.δ J n z : 𝒬.R J n)) - (1 + 𝒬.o J n (η z.1) * (((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n)) ∈
      diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η (cStd O q m) n) := by
  have h : (𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η (cStd O q m) n z ∈ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η (cStd O q m) n) :=
    Ideal.subset_span ⟨z, rfl⟩
  rw [pStd] at h
  convert h using 1
  ring
end
end StandardLaurentFamily
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality

noncomputable section
namespace ChangeOfWeight
namespace T
namespace LaurentGeneratorsAnnihilators

def LaurentRingUniformGenerators : Prop := ∀ q m : ℕ, ∃ k : ℕ, ∀ (T : Type) [CommRing T] (M : ℕ),
  ∃ x : Fin k → LevelLaurentRing T q m M, Algebra.adjoin T (Set.range x) = ⊤

def TowerAnnihilatorKillsPatched : Prop := ∀ (A Γ 𝒢 Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [One Tp] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (𝔇 : PatchedFunctor A P.Δ Tp U) φ ε (V : ProfiniteCoefficientModule A P.Δ) (f : ∀ n, MvPolynomial Tp (R n)),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ (MulEquiv.refl _) 𝔇 φ ε → (∀ j, ((𝒳.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j f) →
  (fun n => φ n (f n)) ∈ 𝔇.PatchedCohomologyAnnihilator₂ V

def EvAnn : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (M : ProfiniteCoefficientModule A Δ) (f : ∀ n, 𝔇.H n), (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ 𝔇.PatchedCohomologyAnnihilator₂ M
end LaurentGeneratorsAnnihilators
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace T
namespace FinitenessIntegralityTransport

theorem evAnn : LaurentGeneratorsAnnihilators.EvAnn := by
  intro A Δ Tp _ _ _ U 𝔇 M f hf
  unfold PatchedFunctor.PatchedCohomologyAnnihilator₂
  refine Submodule.mem_iInf _ |>.2 fun j => ?_
  rw [Submodule.mem_annihilator]
  intro x _
  funext k
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x k)
  show f • x k = 0
  rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show ∀ᶠ n in (U : Filter ℕ), (f • w) n = 0
  filter_upwards [hf] with n hn
  simp [hn]

theorem vFin {A B X : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup X] [Module A X] {d : ℕ}
    (eV : X ≃ₗ[A] (Fin d → B)) (h : Function.Surjective (algebraMap A B)) : Module.Finite A X := by
  haveI : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) h
  exact Module.Finite.equiv eV.symm

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} [IsLocalRing (PS E h)] {H H' : ℕ → Type} [∀ n, CommRing (H n)]
  [∀ n, CommRing (H' n)] (φ : ∀ n, H' n ≃+* H n) (s : ∀ n, PS E h →+* H n) (𝔅 : Ideal (∀ n, H n))

def sT (n : ℕ) : PS E h →+* H' n := (φ n).symm.toRingHom.comp (s n)

theorem symmComp : ((RingEquiv.piCongrRight φ).symm.toRingHom).comp (RingHom.pi s) = RingHom.pi (sT φ s) := by
  apply RingHom.ext
  intro x
  rfl

theorem finite_quotient_comap_piCongrRight (hf : ((Ideal.Quotient.mk 𝔅).comp (RingHom.pi s)).Finite) :
    ((Ideal.Quotient.mk (𝔅.comap (RingEquiv.piCongrRight φ).toRingHom)).comp (RingHom.pi (sT φ s))).Finite := by
  have hm : 𝔅 = (𝔅.comap (RingEquiv.piCongrRight φ).toRingHom).map (RingEquiv.piCongrRight φ) :=
    (Ideal.map_comap_of_surjective _ (RingEquiv.piCongrRight φ).surjective 𝔅).symm
  let qe := Ideal.quotientEquiv _ 𝔅 (RingEquiv.piCongrRight φ) hm
  have e : (Ideal.Quotient.mk (𝔅.comap (RingEquiv.piCongrRight φ).toRingHom)).comp (RingHom.pi (sT φ s)) =
      qe.symm.toRingHom.comp ((Ideal.Quotient.mk 𝔅).comp (RingHom.pi s)) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, qe, Ideal.quotientEquiv_symm_mk]
    rfl
  rw [e]
  exact (RingHom.Finite.of_surjective _ qe.symm.surjective).comp hf

theorem intl_comap_piCongrRight (U : Ultrafilter ℕ) (hI : ∀ k, ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (H n)), (∀ n, Finite (H n ⧸ 𝔨 n) ∧
      Nat.card (H n ⧸ 𝔨 n) ≤ c) ∧ ∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔨 n) →
      f ∈ 𝔅 ⊔ (maximalIdeal (PS E h) ^ k).map (RingHom.pi s)) :
    NormFunctor.Intl U (sT φ s) (𝔅.comap (RingEquiv.piCongrRight φ).toRingHom) := by
  intro k
  obtain ⟨c, 𝔨, h1, h2⟩ := hI k
  refine ⟨c, fun n => (𝔨 n).comap (φ n).toRingHom, fun n => ?_, fun f hf => ?_⟩
  · have hm : 𝔨 n = ((𝔨 n).comap (φ n).toRingHom).map (φ n) :=
      (Ideal.map_comap_of_surjective _ (φ n).surjective _).symm
    let qe := Ideal.quotientEquiv _ (𝔨 n) (φ n) hm
    haveI := (h1 n).1
    exact ⟨Finite.of_equiv _ qe.symm.toEquiv, (Nat.card_congr qe.toEquiv).trans_le (h1 n).2⟩
  · have h3 := Ideal.mem_map_of_mem (RingEquiv.piCongrRight φ).symm (h2 (RingEquiv.piCongrRight φ f) hf)
    rw [RingEquiv.symm_apply_apply, Ideal.map_sup] at h3
    have e1 : Ideal.map (RingEquiv.piCongrRight φ).symm 𝔅 = 𝔅.comap (RingEquiv.piCongrRight φ).toRingHom :=
      Ideal.map_symm _
    have e2 : Ideal.map (RingEquiv.piCongrRight φ).symm (Ideal.map (RingHom.pi s) (maximalIdeal (PS E h) ^ k)) =
        (maximalIdeal (PS E h) ^ k).map (RingHom.pi (sT φ s)) := by
      rw [← symmComp φ s, ← Ideal.map_map]
      rfl
    rw [e1, e2] at h3
    exact h3
end
end FinitenessIntegralityTransport
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace ChangeOfWeight
namespace T
namespace TorusHeckeAssembly

theorem torHsAsm (hD : ShapiroGhostComparison) (hT : NormTowerSupportTorsionPoints) (hG : LaurentGeneratorsAnnihilators.LaurentRingUniformGenerators) (hK : LaurentGeneratorsAnnihilators.TowerAnnihilatorKillsPatched) : TorHs := by
  intro l _ E L _ _ m q d D hA s N₁ _ U Λ 𝒬 J S ix η Pk 𝒢 _ jp P 𝔇 φ ε Y Q Iw ιx W B _ _ V eV b g 𝔍 σ β z'
    hfd hm hJS hGL hAt hPat hDI hsurj hVF hact hDk hσ hY hb hAnn hz0 z hzg
  refine ⟨fun f hf => hAnn (FinitenessIntegralityTransport.evAnn _ _ _ U 𝔇 V _ (by filter_upwards [hf] with n hn; simp [hn])), ?_⟩
  let ψ : ∀ n, (Y n).T₁ →+* 𝒬.R (maximalIdeal (PS E hA)) n := fun n =>
    eval₂Hom ((𝒬.o (maximalIdeal (PS E hA)) n).comp (algebraMap (OE E) (PS E hA)))
      (Sum.elim (fun a => 𝒬.op (maximalIdeal (PS E hA)) n (ιx n a)) (Sum.elim
        (fun z => ((𝒬.δ (maximalIdeal (PS E hA)) n z : (𝒬.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬.R (maximalIdeal (PS E hA)) n))
        (fun z : Fin q × Fin m => ∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1),
          ((𝒬.t (maximalIdeal (PS E hA)) n (z.1, i) : (𝒬.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬.R (maximalIdeal (PS E hA)) n))))
  have hψC : ∀ n o, ψ n (C o) = 𝒬.o (maximalIdeal (PS E hA)) n (algebraMap (OE E) (PS E hA) o) := fun n o => eval₂Hom_C _ _ _
  have hψX : ∀ n a, ψ n (X (Sum.inl a)) = 𝒬.op (maximalIdeal (PS E hA)) n (ιx n a) := fun n a => eval₂Hom_X' _ _ _
  have hψD : ∀ n z, ψ n (X (Sum.inr (Sum.inl z))) = (𝒬.δ (maximalIdeal (PS E hA)) n z : 𝒬.R _ n) :=
    fun n z => eval₂Hom_X' _ _ _
  have hψT : ∀ n (z : Fin q × Fin m), ψ n (X (Sum.inr (Sum.inr z))) =
      ∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬.t (maximalIdeal (PS E hA)) n (z.1, i) : 𝒬.R _ n) := fun n z => eval₂Hom_X' _ _ _
  have hσC : ∀ o : OE E, σ (MvPowerSeries.C o) = algebraMap (OE E) (PS E hA) o := fun o => σ.commutes o
  have hup : ∀ n x, InvariantRing.val _ _ (β n ((Y n).up x)) = ψ n (rename Sum.inl x) := by
    intro n x
    have e : (InvariantRing.val _ _).comp ((β n).comp (Y n).up) = (ψ n).comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro o
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, TaylorWilesLevelData.up, eval₂Hom_C]
        rw [(hY n).2.2.2.2.2.1, hψC, hσC]
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, TaylorWilesLevelData.up, eval₂Hom_X']
        rw [(hY n).2.2.2.2.2.2.1, hψX]
    exact RingHom.congr_fun e x
  have hl : ((l : ℕ) : PS E hA) ∈ maximalIdeal (PS E hA) := by
    have h0 := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hfd (Fin hA)).lam (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rw [map_natCast] at h0
    exact h0
  let 𝔞 : ∀ n, Ideal (Y n).T₁ := fun n => (Ideal.span {rename Sum.inl (g n)} * ∏ i, 𝔍 n i) ^ N₁
  have hKC := hD l E L m q d D U Λ 𝒬 J S ix (PS E hA) B (maximalIdeal (PS E hA)) Pk.𝒞 Pk.e 𝒢 Unit jp P Y Q Iw ιx W V eV
    ψ b 𝔞 hfd hJS hGL Pk.hC hAt hl hVF hact (fun n => ⟨(hY n).1, (hY n).2.1, (hY n).2.2.1, (hY n).2.2.2.1,
      (hY n).2.2.2.2.1, hψC n, hψX n, hψD n, hψT n, (hY n).2.2.2.2.2.2.2.2.1, (hY n).2.2.2.2.2.2.2.2.2⟩) hb
  let gT : ∀ n, MvPolynomial Unit (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) := fun n => C (β n ((Y n).up (g n)))
  let 𝔍T : Fin (s + 1) → ∀ n, Ideal (MvPolynomial Unit (𝒬.R (maximalIdeal (PS E hA)) n)) := fun i n =>
    (𝔍 n i).map ((C : 𝒬.R (maximalIdeal (PS E hA)) n →+* _).comp (ψ n))
  have hupW : ∀ n, upW (NormFunctor.WQ q m) Unit (𝒬.R (maximalIdeal (PS E hA))) gT n =
      (C : 𝒬.R (maximalIdeal (PS E hA)) n →+* _) (ψ n (rename Sum.inl (g n))) := by
    intro n
    simp only [upW, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, gT, map_C]
    rw [hup]
  have hB : ∀ bb : ∀ n, MvPolynomial Unit (𝒬.R (maximalIdeal (PS E hA)) n),
      (∀ n, bb n ∈ (Ideal.span {upW (NormFunctor.WQ q m) Unit (𝒬.R (maximalIdeal (PS E hA))) gT n} * ∏ i, 𝔍T i n) ^ (N₁ * (D + 1))) →
      ∀ j, ((Pk.𝒞.tw P V).cy (Y := GLLines L m) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).KillsCohomology₂ U j bb := by
    intro bb hbb
    apply hKC
    intro n
    have e : ((𝔞 n).map ((C : 𝒬.R (maximalIdeal (PS E hA)) n →+* _).comp (ψ n))) =
        (Ideal.span {upW (NormFunctor.WQ q m) Unit (𝒬.R (maximalIdeal (PS E hA))) gT n} * ∏ i, 𝔍T i n) ^ N₁ := by
      simp only [𝔞, 𝔍T, Ideal.map_pow, Ideal.map_mul, Ideal.map_span, Set.image_singleton, hupW]
      congr 2
      exact map_prod (Ideal.mapHom ((C : 𝒬.R (maximalIdeal (PS E hA)) n →+* _).comp (ψ n))) _ _
    rw [e, ← pow_mul]
    exact hbb n
  have hSees : Pk.𝒞.Sees V := fun i => ⟨i, fun x hx v => by
    rw [Pk.hC.I] at hx
    rw [hVF]
    exact Submodule.smul_mem_smul hx Submodule.mem_top⟩
  haveI : IsNoetherianRing (PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hfd (Fin hA)).noeth
  haveI : IsAdicComplete (maximalIdeal (PS E hA)) (PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hfd (Fin hA)).complete
  have hAO := annihilator_condition_holds (PS E hA) P.Δ Unit U 𝔇 V (FinitenessIntegralityTransport.vFin eV hsurj) (fun k => by rw [hVF, hDI]) hDI
  obtain ⟨k₀, hk₀⟩ := hG q m
  have hγ0 : ∀ n, ∃ γ : Fin (Fintype.card (NormFunctor.WQ q m) ^ k₀) → 𝒬.R (maximalIdeal (PS E hA)) n,
      Submodule.span (FixedPoints.subring (𝒬.R (maximalIdeal (PS E hA)) n) (NormFunctor.WQ q m)) (Set.range γ) = ⊤ := by
    intro n
    obtain ⟨x, hx⟩ := hk₀ (𝒬.T (maximalIdeal (PS E hA)) n) (l ^ n)
    exact NormFunctor.FixedSpanFiniteness.span_fin (𝒬.T (maximalIdeal (PS E hA)) n) (fun c w => NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w c) x hx
  choose γ hγ using hγ0
  let zT := z'.comp (RingEquiv.piCongrRight φ).toRingHom
  obtain ⟨i, E', zz, hEE, fd', hzz, hx⟩ := hT l E hA (PS E hA) (GLq L m) 𝒢 Unit (GLLines L m) U (𝒬.R (maximalIdeal (PS E hA)))
    (NormFunctor.WQ q m) (PlaceRankIndex q m) Pk.𝒞 Pk.ℰ Pk.𝒟 (l ^ ·) (𝒬.δ (maximalIdeal (PS E hA)))
    (𝒬.P (maximalIdeal (PS E hA)) η (cStd (OE E) q m)) Pk.s Pk.i P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp V s (N₁ * (D + 1)) D gT 𝔍T
    (Fintype.card (NormFunctor.WQ q m) ^ k₀) γ (FinitenessIntegralityTransport.sT φ 𝔇.s) ((𝔇.PatchedCohomologyAnnihilator₂ V).comap (RingEquiv.piCongrRight φ).toRingHom) zT
    hfd Pk.hE Pk.hD hSees hDk hB
    (fun f hf => Ideal.le_radical (hK _ _ _ _ _ U _ Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp 𝔇 φ ε V f hPat hf))
    (FinitenessIntegralityTransport.finite_quotient_comap_piCongrRight φ 𝔇.s (𝔇.PatchedCohomologyAnnihilator₂ V) hAO.1) (FinitenessIntegralityTransport.intl_comap_piCongrRight φ 𝔇.s (𝔇.PatchedCohomologyAnnihilator₂ V) U hAO.2) hγ
    (fun o => by
      have h0 := hz0 o
      refine Eq.trans ?_ h0
      show z' _ = z' _
      congr 1
      funext n
      show φ n ((φ n).symm (𝔇.s n (MvPowerSeries.C o))) = _
      rw [RingEquiv.apply_symm_apply]
      rfl)
    (fun f hf => hAnn hf) hzg
  have hβC : ∀ n (x : PS E (q * 1)), InvariantRing.val _ _ (β n (C x)) = 𝒬.o (maximalIdeal (PS E hA)) n (σ x) :=
    fun n x => (hY n).2.2.2.2.2.1 x
  refine ⟨i, NormFunctor.IdealProductTorsionPoint.torPt (U := U) (R := 𝒬.R (maximalIdeal (PS E hA))) (fun n => β n) ψ hfd b (fun i n _ => 𝔍 n i)
    (fun n => 𝒬.t (maximalIdeal (PS E hA)) n)
    (fun n => diamondEliminationIdeal (𝒬.δ (maximalIdeal (PS E hA)) n) (𝒬.P (maximalIdeal (PS E hA)) η (cStd (OE E) q m) n))
    (fun n o => ?_) (fun n a => ?_) (fun n z0 => ?_) (fun n z0 => hψT n z0) (fun n z0 => (hY n).2.2.2.2.2.2.2.1 z0)
    z (fun o => ?_) i E' (zz.comp (RingHom.pi fun n => (C : 𝒬.R (maximalIdeal (PS E hA)) n →+* _).comp (Pi.evalRingHom _ n)))
    hEE fd' (fun f => ?_) (fun k => ?_)⟩
  · show _ = InvariantRing.val _ _ (β n (C (MvPowerSeries.C o)))
    rw [hψC, hβC, hσC]
  · show _ = InvariantRing.val _ _ (β n (X (Sum.inl a)))
    rw [hψX, (hY n).2.2.2.2.2.2.1]
  · have e : InvariantRing.val _ _ (β n (C (etaVariable E z0.1))) = 𝒬.o (maximalIdeal (PS E hA)) n (η z0.1) := by rw [hβC, hσ]
    rw [hψD]
    change _ - (1 + InvariantRing.val _ _ (β n (C (etaVariable E z0.1))) * _) ∈ _
    rw [e]
    exact StandardLaurentFamily.elimMem 𝒬 (maximalIdeal (PS E hA)) η n z0
  · rw [← hz0 o]
    show z' _ = z' _
    congr 1
    funext n
    show φ n (C (β n (C (MvPowerSeries.C o)))) = _
    rw [hPat.s]
    congr 2
    apply Subtype.ext
    show InvariantRing.val _ _ (β n (C (MvPowerSeries.C o))) = InvariantRing.val _ _ (Pk.𝒟.s n _)
    rw [hβC, hσC, Pk.hD.hs, Pk.hE.s, Pk.hC.s]
  · have h0 := hzz (fun n => C (β n (f n)))
    refine Eq.trans (congrArg (fun y => ((zz y : OE E') : Ql l)) ?_) h0
    funext n
    simp only [upW, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, map_C]
    rfl
  · obtain ⟨S', hS', x, hk1, hk2⟩ := hx k
    refine ⟨S', hS', fun n hn => (x n hn).comp C, fun n hn => sup_le ?_ ?_, fun f => hk2 (fun n => C (f n))⟩
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      exact hk1 n hn (Ideal.mem_sup_left (Ideal.mem_map_of_mem ((C : 𝒬.R (maximalIdeal (PS E hA)) n →+* _).comp (ψ n)) hy))
    · intro y hy
      exact hk1 n hn (Ideal.mem_sup_right (Ideal.mem_map_of_mem C hy))
end TorusHeckeAssembly
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality

noncomputable section
namespace ChangeOfWeight
namespace T
namespace LaurentRingGenerators

section
variable (T : Type) [CommRing T] (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ)

def ev (p : Fin 4 × ι) : (ι → ZMod M) × (ι → ℤ) :=
  ![(Pi.single p.2 1, 0), (-Pi.single p.2 1, 0), (0, Pi.single p.2 1), (0, -Pi.single p.2 1)] p.1

def gens (p : Fin 4 × ι) : AddMonoidAlgebra T ((ι → ZMod M) × (ι → ℤ)) := AddMonoidAlgebra.single (ev ι M p) 1

def grp : AddSubgroup ((ι → ZMod M) × (ι → ℤ)) where
  carrier := {e | AddMonoidAlgebra.single e (1 : T) ∈ Algebra.adjoin T (Set.range (gens T ι M)) ∧
    AddMonoidAlgebra.single (-e) (1 : T) ∈ Algebra.adjoin T (Set.range (gens T ι M))}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, neg_zero, and_self]
    rw [← AddMonoidAlgebra.one_def]
    exact Subalgebra.one_mem _
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · have h := Subalgebra.mul_mem _ ha.1 hb.1
      rwa [AddMonoidAlgebra.single_mul_single, mul_one] at h
    · have h := Subalgebra.mul_mem _ ha.2 hb.2
      rwa [AddMonoidAlgebra.single_mul_single, mul_one, ← neg_add] at h
  neg_mem' := by
    intro a ha
    exact ⟨ha.2, by rw [neg_neg]; exact ha.1⟩

theorem ev_mem (p : Fin 4 × ι) : ev ι M p ∈ grp T ι M := by
  have hg : ∀ p', AddMonoidAlgebra.single (ev ι M p') (1 : T) ∈ Algebra.adjoin T (Set.range (gens T ι M)) :=
    fun p' => Algebra.subset_adjoin ⟨p', rfl⟩
  obtain ⟨i, z⟩ := p
  fin_cases i
  · refine ⟨hg (0, z), ?_⟩
    have := hg (1, z)
    simpa [ev] using this
  · refine ⟨hg (1, z), ?_⟩
    have := hg (0, z)
    simpa [ev] using this
  · refine ⟨hg (2, z), ?_⟩
    have := hg (3, z)
    simpa [ev] using this
  · refine ⟨hg (3, z), ?_⟩
    have := hg (2, z)
    simpa [ev] using this

theorem grp_top (e : (ι → ZMod M) × (ι → ℤ)) : e ∈ grp T ι M := by
  have h1 : ∀ z (c : ℤ), ((Pi.single z (c : ZMod M), (0 : ι → ℤ)) : (ι → ZMod M) × (ι → ℤ)) ∈ grp T ι M := by
    intro z c
    have e1 : ((Pi.single z (c : ZMod M), (0 : ι → ℤ)) : (ι → ZMod M) × (ι → ℤ)) = c • ev ι M (0, z) := by
      ext i <;> simp [ev, Pi.single_apply]
    rw [e1]
    exact AddSubgroup.zsmul_mem _ (ev_mem T ι M (0, z)) c
  have h2 : ∀ z (c : ℤ), (((0 : ι → ZMod M), Pi.single z c) : (ι → ZMod M) × (ι → ℤ)) ∈ grp T ι M := by
    intro z c
    have e1 : (((0 : ι → ZMod M), Pi.single z c) : (ι → ZMod M) × (ι → ℤ)) = c • ev ι M (2, z) := by
      ext i <;> simp [ev, Pi.single_apply]
    rw [e1]
    exact AddSubgroup.zsmul_mem _ (ev_mem T ι M (2, z)) c
  have e2 : e = ∑ z, (((Pi.single z (((e.1 z).cast : ℤ) : ZMod M), (0 : ι → ℤ)) : (ι → ZMod M) × (ι → ℤ)) +
      ((0 : ι → ZMod M), Pi.single z (e.2 z))) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ZMod.intCast_cast]
  rw [e2]
  exact AddSubgroup.sum_mem _ fun z _ => AddSubgroup.add_mem _ (h1 z _) (h2 z _)

theorem memAll (f : AddMonoidAlgebra T ((ι → ZMod M) × (ι → ℤ))) : f ∈ Algebra.adjoin T (Set.range (gens T ι M)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact Subalgebra.zero_mem _
  | add f g hf hg => exact Subalgebra.add_mem _ hf hg
  | single e c =>
    have h : (AddMonoidAlgebra.single e c : AddMonoidAlgebra T ((ι → ZMod M) × (ι → ℤ))) =
        c • AddMonoidAlgebra.single e 1 := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Subalgebra.smul_mem _ (grp_top T ι M e).1 c

theorem adjoin_top : Algebra.adjoin T (Set.range (gens T ι M)) = ⊤ :=
  eq_top_iff.2 fun f _ => memAll T ι M f
end

theorem laurentRingUniformGenerators_holds : LaurentGeneratorsAnnihilators.LaurentRingUniformGenerators := by
  intro q m
  refine ⟨4 * (q * m), fun T _ M => ?_⟩
  let e : Fin (4 * (q * m)) ≃ Fin 4 × PlaceRankIndex q m :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  refine ⟨fun i => gens T (PlaceRankIndex q m) M (e i), ?_⟩
  have h := adjoin_top T (PlaceRankIndex q m) M
  rw [← e.surjective.range_comp (gens T (PlaceRankIndex q m) M)] at h
  exact h
end LaurentRingGenerators
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality

noncomputable section
namespace ChangeOfWeight
namespace T
namespace PatchedCohomologyAnnihilator

theorem bMem {R S : Type} [CommRing R] [CommRing S] (C : NonnegCochainComplex R) (D : NonnegCochainComplex S) (ρ : R →+* S)
    (e : ∀ j, C.X j →+ D.X j) (hd : ∀ j v, e (j + 1) (C.d j v) = D.d j (e j v))
    (hl : ∀ j (c : R) v, e j (c • v) = ρ c • e j v) (j : ℕ) (c : R) (u : C.X j) (hu : c • u ∈ C.B j) :
    ρ c • e j u ∈ D.B j := by
  rw [← hl]
  cases j with
  | zero =>
    have h0 : c • u = 0 := hu
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨w, hw⟩ := hu
    rw [← hw, hd]
    exact ⟨e j w, rfl⟩

theorem kilAnn : LaurentGeneratorsAnnihilators.TowerAnnihilatorKillsPatched := by
  intro A Γ 𝒢 Tp Y _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ 𝔇 φ ε V f hP hK
  unfold PatchedFunctor.PatchedCohomologyAnnihilator₂
  refine Submodule.mem_iInf _ |>.2 fun j => ?_
  rw [Submodule.mem_annihilator]
  intro x _
  funext k
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x k)
  show (fun n => φ n (f n)) • x k = 0
  rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show ∀ᶠ n in (U : Filter ℕ), ((fun n => φ n (f n)) • w) n = 0
  filter_upwards [hK j k] with n hn
  show φ n (f n) • w n = 0
  obtain ⟨⟨v, hv⟩, hvw⟩ := Submodule.Quotient.mk_surjective _ (w n)
  rw [← hvw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  let u := (ε n (V.q k) j).symm v
  have hεu : ε n (V.q k) j u = v := (ε n (V.q k) j).apply_symm_apply v
  have hu : u ∈ LinearMap.ker ((cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ (MulEquiv.refl P.Δ).toMonoidHom (V.q k)))).d j) := by
    rw [LinearMap.mem_ker]
    apply (ε n (V.q k) (j + 1)).injective
    rw [hP.dif, hεu, map_zero]
    exact hv
  have h0 := hn (Submodule.Quotient.mk ⟨u, hu⟩)
  have h1 : f n • u ∈ (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ (MulEquiv.refl P.Δ).toMonoidHom (V.q k)))).B j := by
    have h0' : (Submodule.Quotient.mk (f n • (⟨u, hu⟩ : LinearMap.ker ((cyC 𝒜 ℬ (indRep P (𝒳.F n)
        (restrictFiniteModule₂ (MulEquiv.refl P.Δ).toMonoidHom (V.q k)))).d j))) :
        (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ (MulEquiv.refl P.Δ).toMonoidHom (V.q k)))).H j) = 0 := h0
    have h3 := (Submodule.Quotient.mk_eq_zero _).1 h0'
    exact h3
  have h2 := bMem _ (𝔇.D n (V.q k)) (φ n).toRingHom (fun j => (ε n (V.q k) j).toAddMonoidHom)
    (fun j v => hP.dif n (V.q k) j v) (fun j c v => hP.lin n (V.q k) j c v) j (f n) u h1
  show φ n (f n) • v ∈ (𝔇.D n (V.q k)).B j
  rw [← hεu]
  exact h2
end PatchedCohomologyAnnihilator
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace T

theorem torHs_of (hD : ShapiroGhostComparison) (hT : NormTowerSupportTorsionPoints) : TorHs :=
  TorusHeckeAssembly.torHsAsm hD hT LaurentRingGenerators.laurentRingUniformGenerators_holds PatchedCohomologyAnnihilator.kilAnn

end T
end ChangeOfWeight

end
end
