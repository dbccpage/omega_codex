import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.RefinementSwap
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.IntegralMatrixMonoid
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.SatakeParametersFromU
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.AnnihilatorVanishing
import Gln.Reciprocity.RegularWeight.Families.Patching.DominantDoubleCosets
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.Intertwiner
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.LeadingMinors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.ShiftedKernel
import Gln.Reciprocity.RegularWeight.Families.Patching.GeneratingSets
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.IntegralShift
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsFromInvertibility
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.MultiplicityOneProduct
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.PatchingHypotheses
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FamilyFibre
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.TorusExponentClasses EichlerShimuraIwahori.IwahoriDoubleCosetExponent EichlerShimuraIwahori.TailSumExponent EichlerShimuraIwahori.HeckeOperatorSplitting EichlerShimuraIwahori.IntegralMatrixEmbedding EichlerShimuraIwahori.IntegralMonoidMembership
  EichlerShimuraIwahori.LocalMonoidAction EichlerShimuraIwahori.NormaliserOfExponent EichlerShimuraIwahori.DoubleCosetUniqueness

set_option maxHeartbeats 4000000 in
theorem raSet (hSE : ChangeOfWeight.T.StdExt) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (hUM : ChangeOfWeight.T.HeckeOperatorMul) :
    EichlerShimuraIwahori.LocalSettingAtPlace.IwahoriLocalSetting := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ LB 𝔇 W s ϖ _ I R _ Pd C hL lam hlam V v hN hF hl hC hStd
  have hq' : Nat.card (ResRing W.LA (C.pv v)) = l ^ Pd.f v := C.q v
  have hfin : Finite (ResRing W.LA (C.pv v)) :=
    Nat.finite_of_card_ne_zero (by rw [hq']; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  let _ : Fintype (ResRing W.LA (C.pv v)) := Fintype.ofFinite _
  obtain ⟨G, hg, hgK⟩ := emb_eq W
  obtain ⟨e0, w0, he0, hw0⟩ := hl
  obtain ⟨V', ev, nvS, -, hFe, hMi, hact, hinv, h1, hp, hdiag, hsc⟩ :=
    hSE _ O' LB s (W.D.oe ϖ) hL lam hlam (PS E hA) I V l e0 hN hF he0 ⟨w0, hw0⟩ hStd
  refine ⟨W.LA.K (C.pv v), GLAtOtherPlaces W.LA LB.m (C.pv v), inferInstance, inferInstance, localFieldDatum W.LA (C.pv v),
    iwahoriAtOtherPlaces W.LA LB.m (C.pv v), G.symm.trans (split W.LA LB.m (C.pv v)), dominantTorusClass W (C.pv v), IntegralMatrixMonoid W.D G, rhoAct W G V V' ev,
    classNormaliser (hA := hA) nvS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact map_eq W.LA LB.m (C.pv v) 𝔇.IwG G hgK
  · exact Nat.pos_of_ne_zero fun h => card_ne_one W.LA (C.pv v) (by rw [hq', h, pow_zero])
  · exact (localFieldDatum_q_eq_card W.LA (C.pv v)).trans hq'
  · exact fun e he g => mem_doubleCoset_dominantTorusClass W (C.pv v) G hg e he g
  · exact fun g h1 h2 => mem_integralMatrixMonoid_of_split W.D G (C.pv v) g h1 h2
  · exact rho_emb W G V V' ev hg hMi hact hinv
  · exact classNormaliser_one W hinv h1
  · exact classNormaliser_dvd_pow hp
  · exact rho_sc W G V V' ev (C.pv v) hsc
  · exact fun g k x hx => rho_F W G V V' ev hFe g k x hx
  · exact DoubleCosetProductUniqueness.emb_inj W
  · intro k δ' k' hk hk'
    rw [W.cls] at hk hk' ⊢
    rw [cls_mul_one W _ k' hk', cls_one_mul W δ' k hk]
  · exact fun t => (DoubleCosetFinitenessUProduct.finite_doubleCoset_image_quotient W hDc t).subset (by rintro x ⟨δ, h1, rfl⟩; exact ⟨_, ⟨δ, h1, rfl⟩, rfl⟩)
  · exact fun t => ut_factor_mem_iwahoriSubgroup W (C.pv v) G hg hUM hLP hDc t
  · exact fun k hk => dominantTorusClass_indicator_eq_tU W C v k hk
  · exact fun e he v' k => ex_dominantTorusClass W C v e he v' k
  · exact fun e he => classNormaliser_dominantTorusClass W lam hinv hdiag (C.pv v) e he
  · exact fun v' k hv hk δ' h => tU_mem_iwahoriSubgroup W G hg C v v' hv k hk δ' h

end EichlerShimuraIwahori

end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeMonomialProducts
open DoubleCosetUniqueness DoubleCosetFinitenessUProduct

theorem prod_pow_succ_at {ι H : Type} [Fintype ι] [DecidableEq ι] [CommMonoid H] (f : ι → H) (M M' : ι → ℕ) (x₀ : ι)
    (hM : ∀ x, M x = M' x + if x = x₀ then 1 else 0) : ∏ x, f x ^ M x = (∏ x, f x ^ M' x) * f x₀ := by
  simp_rw [hM, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ,
    if_true]

theorem exists_pred {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ℕ) (k : ℕ) (hM : ∑ x, M x = k + 1) :
    ∃ (x₀ : ι) (M' : ι → ℕ), (∀ x, M x = M' x + if x = x₀ then 1 else 0) ∧ ∑ x, M' x = k := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, M x₀ ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h; simp [h] at hM
  have hM' : ∀ x, M x = Function.update M x₀ (M x₀ - 1) x + if x = x₀ then 1 else 0 := fun x => by
    by_cases hx : x = x₀
    · subst hx; rw [Function.update_self, if_pos rfl]; omega
    · rw [Function.update_of_ne hx, if_neg hx, add_zero]
  refine ⟨x₀, _, hM', ?_⟩
  have := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hM' x
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hM] at this
  omega

theorem sum_succ_at {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℤ) (M M' : ι → ℕ) (x₀ : ι)
    (hM : ∀ x, M x = M' x + if x = x₀ then 1 else 0) : ∑ x, (M x : ℤ) * c x = ∑ x, (M' x : ℤ) * c x + c x₀ := by
  simp_rw [hM, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_ind {V V' : Type} [Fintype V] {n : ℕ} (pv : V ≃ V') (N : V → Fin (n + 1) → ℕ) (v' : V') (a : Fin n) :
    ∑ x : V × Fin (n + 1), (N x.1 x.2 : ℤ) * (if v' = pv x.1 ∧ a.val < x.2.val then 1 else 0) =
      ∑ i : Fin (n + 1), if a.val < i.val then (N (pv.symm v') i : ℤ) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : a.val < i.val
  · have h : ∀ v, (v' = pv v) ↔ (pv.symm v' = v) := fun v => by rw [Equiv.symm_apply_eq]
    simp only [ha, and_true, mul_ite, mul_one, mul_zero, if_true, h]
    rw [Finset.sum_ite_eq]; simp
  · simp [ha]

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {R : Type} [CommRing R] {Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃} (C : PlaceComparison W.D Pd)

def aM (M : Pd.V × Fin (LB.m + 1) → ℕ) : W.LA.V → Fin LB.m → ℤ := fun v' a =>
  ∑ x, (M x : ℤ) * (if v' = C.pv x.1 ∧ a.val < x.2.val then 1 else 0)

theorem mono (hUM : ChangeOfWeight.T.HeckeOperatorMul) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (k : ℕ) :
    ∀ M : Pd.V × Fin (LB.m + 1) → ℕ, ∑ x, M x = k → ∃ d : LB.IwahoriTorusMonoid, (W.D.φ d : W.LA.G LB.m) = W.LA.tor (aM W C M) ∧
      ∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (y : (𝔇.D n a).X j),
        𝔇.ut n (LB.cls d) • y = (∏ x, 𝔇.ut n (Pd.tU x.1 x.2) ^ M x) • y := by
  induction k with
  | zero =>
    intro M hM
    have h0 : ∀ x, M x = 0 := fun x => (Finset.sum_eq_zero_iff.1 hM) x (Finset.mem_univ _)
    refine ⟨1, ?_, fun n a j y => ?_⟩
    · have : aM W C M = 0 := funext fun v' => funext fun a => by simp [aM, h0]
      rw [this, ChangeOfWeight.LocalMatrixDictionary.tor_zero, map_one, Submonoid.coe_one]
    · simp only [h0, pow_zero, Finset.prod_const_one, one_smul]
      exact PatchedUnitActsTrivially.heckeOperator_one_smul W.pat (pt_one W) n a j y
  | succ k ih =>
    intro M hM
    obtain ⟨x₀, M', hM', hs⟩ := exists_pred M k hM
    refine (ih M' hs).elim fun d' hd' => ?_
    have hφ' := hd'.1
    have hU' := hd'.2
    have hx₀ : (x₀.2 : ℕ) ≤ LB.m := Nat.le_of_lt_succ x₀.2.isLt
    refine (C.tU x₀.1 x₀.2 hx₀).elim fun δ hδ' => ?_
    have hδ := hδ'.1
    have hφδ := hδ'.2
    refine (exists_ut_smul_eq_mul_smul W hUM hLP hDc (LB.cls d') (LB.cls δ)).elim fun t'' ht'' => ?_
    have hprod := ht''.1
    have hmul := ht''.2
    refine ⟨d' * δ, ?_, fun n a j y => ?_⟩
    · rw [map_mul, Submonoid.coe_mul, hφ', hφδ, ChangeOfWeight.LocalMatrixDictionary.tor_mul]
      congr 1
      funext v' a
      simp only [Pi.add_apply]
      unfold aM
      exact (sum_succ_at (fun x => if v' = C.pv x.1 ∧ a.val < x.2.val then 1 else 0) M M' x₀ hM').symm
    · have e1 : LB.cls (d' * δ) = t'' := hprod d' δ rfl rfl
      calc 𝔇.ut n (LB.cls (d' * δ)) • y = 𝔇.ut n t'' • y := congrArg (fun t => 𝔇.ut n t • y) e1
        _ = (𝔇.ut n (LB.cls d') * 𝔇.ut n (LB.cls δ)) • y := hmul n a j y
        _ = 𝔇.ut n (LB.cls d') • (𝔇.ut n (LB.cls δ) • y) := mul_smul _ _ _
        _ = (∏ x, 𝔇.ut n (Pd.tU x.1 x.2) ^ M' x) • (𝔇.ut n (LB.cls δ) • y) := hU' n a j _
        _ = ((∏ x, 𝔇.ut n (Pd.tU x.1 x.2) ^ M' x) * 𝔇.ut n (LB.cls δ)) • y := (mul_smul _ _ _).symm
        _ = (∏ x, 𝔇.ut n (Pd.tU x.1 x.2) ^ M x) • y := congrArg (fun c => c • y)
          ((congrArg (fun t => (∏ x, 𝔇.ut n (Pd.tU x.1 x.2) ^ M' x) * 𝔇.ut n t) hδ.symm).trans
            (prod_pow_succ_at (fun x => 𝔇.ut n (Pd.tU x.1 x.2)) M M' x₀ hM').symm)

include W C in
theorem utMon_W (hUM : ChangeOfWeight.T.HeckeOperatorMul) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (t : LB.IwahoriDoubleCoset₃) (n : ℕ)
    (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (j : ℕ) (y : (𝔇.D n a).X j) :
    𝔇.ut n t • y = (∏ v, ∏ i : Fin (LB.m + 1), 𝔇.ut n (Pd.tU v i) ^ Pd.ex t v i) • y := by
  refine (C.ex t).2.elim fun δ hδ' => ?_
  have hδ := hδ'.1
  have hφδ := hδ'.2
  refine (mono W C hUM hLP hDc _ (fun x => Pd.ex t x.1 x.2) rfl).elim fun d hd => ?_
  have hφd := hd.1
  have hU := hd.2
  have haM : aM W C (fun x => Pd.ex t x.1 x.2) = fun v' a =>
      ∑ i : Fin (LB.m + 1), if a.val < i.val then (Pd.ex t (C.pv.symm v') i : ℤ) else 0 :=
    funext fun v' => funext fun a => sum_ind C.pv (fun v i => Pd.ex t v i) v' a
  have hdδ : d = δ := ChangeOfWeight.LocalMatrixDictionary.phi_inj W.D (hφd.trans ((congrArg W.LA.tor haM).trans hφδ.symm))
  calc 𝔇.ut n t • y = 𝔇.ut n (LB.cls d) • y :=
        congrArg (fun t => 𝔇.ut n t • y) (hδ.symm.trans (congrArg LB.cls hdδ.symm))
    _ = (∏ x : Pd.V × Fin (LB.m + 1), 𝔇.ut n (Pd.tU x.1 x.2) ^ Pd.ex t x.1 x.2) • y := hU n a j y
    _ = _ := congrArg (fun c => c • y) (Fintype.prod_prod_type _)
end

end HeckeMonomialProducts
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight

namespace EichlerShimuraIwahori

theorem utMon (hUM : ChangeOfWeight.T.HeckeOperatorMul) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) : ChangeOfWeight.T.HeckeOperatorMonomial₂ := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' LB 𝔇 W R _ Pd C t n a j x
  exact HeckeMonomialProducts.utMon_W W C hUM hLP hDc t n a j x

end EichlerShimuraIwahori

theorem ChangeOfWeight.heckeOperatorMonomial_of_mul (hUM : ChangeOfWeight.T.HeckeOperatorMul) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) : ChangeOfWeight.T.HeckeOperatorMonomial₂ :=
  EichlerShimuraIwahori.utMon hUM hLP hDc

end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori

theorem unzC_of_anchoredAnnihilation (hUNz : ChangeOfWeight.T.UNz) (hRa : LocalSettingAtPlace.IwahoriLocalSetting) (hUM : ChangeOfWeight.T.HeckeOperatorMonomial₂) (hAK : ChangeOfWeight.T.AnchoredAnnihilation) :
    ChangeOfWeight.T.UValuesNonzeroAtSupport := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ LB 𝔇 W s ϖ _ I R _ Pd C hL lam hlam V 𝒦 z _ hN hFr he halg hStd hK
    hcl hFin hz hS
  have hone : ∀ j (v : 𝒦.K j V), 𝔇.utT l 1 • v = v := fun j v =>
    ValuesFromLevels.utT_one_smul 𝔇 l 𝒦 hAK hK V (fun n a j x => PatchedUnitActsTrivially.heckeOperator_one_smul W.pat (DoubleCosetUniqueness.pt_one W) n a j x) j v
  have hloc : ∀ v : Pd.V, (∀ j : Pd.V, ∀ i, Pd.ex (Pd.tU v 0) j i = 0) ∧
      ∀ k ≤ LB.m, z (𝔇.utT l (Pd.tU v k)) ≠ 0 := by
    intro v
    obtain ⟨K, Gp', _, _, Lc, IwG', ι, expT, Mo, ρ, nv, h1, hf, hq, hdc, hMo, hρ, hnv1, hnvd, hc, hF', hinj, hcls,
      hfin, hdec, hind, hex, -, -⟩ := hRa l E L q U Λ 𝒬 J hA O' LB 𝔇 W s ϖ I R Pd C hL lam hlam V v hN hFr he halg hStd
    have hanti : ∀ k : ℕ, Antitone (fun j : Fin LB.m => if j.val < k then 1 else 0) := by
      intro k a b hab
      have := Fin.le_iff_val_le_val.1 hab
      show (if b.val < k then 1 else 0) ≤ (if a.val < k then 1 else 0)
      split_ifs <;> omega
    refine ⟨fun j i => ?_, fun k hk => ?_⟩
    · have h2 := hex _ (hanti 0) j i
      rw [hind 0 (Nat.zero_le _)] at h2
      rw [h2]
      simp only [Nat.not_lt_zero, if_false, dite_eq_ite, ite_self]
    · have hdec' := NonvanishingValueProduct.dec_lift 𝔇 l 𝒦 hAK hK V expT
        (fun t' => ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m) hdec
      obtain ⟨y, hy⟩ := hUNz (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U 𝔇 l LB.m 𝒦 expT V Mo ρ nv K Gp' Lc IwG' ι h1
        ⟨Pd.f v, hf, hq⟩ hdc hMo hρ hnv1 hnvd hc hF' hinj hcls hfin hcl hone hFin hdec' hK _ (hanti k)
      rw [← hind k hk]
      exact NonvanishingValueProduct.val_ne_zero 𝒦 V z hS _ y hy
  have hMul : Pd.IsMultiplicativelyDetermined (fun t => z (𝔇.utT l t)) := by
    refine ⟨fun v => ?_, fun t => ?_⟩
    · refine NonvanishingValueProduct.val_eq_one 𝔇 l 𝒦 V z hAK hK hS _ fun n a j x => ?_
      rw [hUM l E L q U Λ 𝒬 J hA O' LB 𝔇 W R Pd C (Pd.tU v 0) n a j x]
      simp [(hloc v).1]
    · exact NonvanishingValueProduct.val_prod 𝔇 l 𝒦 V z hAK hK hS t (fun v (i : Fin (LB.m + 1)) => Pd.tU v i) (Pd.ex t)
        (hUM l E L q U Λ 𝒬 J hA O' LB 𝔇 W R Pd C t)
  refine ⟨hMul, fun t => ?_⟩
  rw [show z (𝔇.utT l t) = _ from hMul.2 t]
  exact Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ ((hloc v).2 i (Nat.lt_succ_iff.1 i.isLt))

end EichlerShimuraIwahori

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace AdjacentRelabelling

theorem adjacentRelabelling_of_relations_transfer (hP : ChangeOfWeight.T.IntertwinerRelations) (hR : ChangeOfWeight.T.IntertwinerTransfer) : ChangeOfWeight.T.AdjacentRelabellingPlainFunctor := by
  intro A Δ Tp _ _ _ U 𝔇 p m _ 𝒦 expT V Mo ρ nv z θ w i hi δ K Gp' _ _ L IwG' ι hIw hqp hdc hMo hρ hnv1
    hnvp hc hF hinj hcls hfinc hgen0 hU1 hFin hfac hanc hz hgenθ hGood
  obtain ⟨S, τ, hH0, hIwS, hπS, hSc, hgen, hU, hx, hτ2, ⟨y1, hy1⟩, ⟨y2, hy2⟩, hint⟩ :=
    hP A Δ Tp U 𝔇 p m 𝒦 expT V Mo ρ nv i hi K Gp' L IwG' ι hIw hqp hdc hMo hρ hnv1 hnvp hc hF hinj hcls hfinc hgen0
    hU1 hFin hfac hanc
  obtain ⟨ξ, hξ, hξz, hdim, hfin, hchi⟩ := hGood
  obtain ⟨j₀, hj₀⟩ := suppOfChi 𝒦 ξ V hchi
  set x := ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT (ChangeOfWeight.T.initialIndicator m (i + 1)) with hxd
  set u0 := ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT (ChangeOfWeight.T.initialIndicator m i) with hu0
  set u2 := ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT (ChangeOfWeight.T.initialIndicator m (i + 2)) with hu2
  set π := (L.q : 𝔇.Tr p) * u0 * u2 with hπd
  have hzx : z x ≠ 0 := zUnit (fun j => 𝒦.K j V) ξ z hξz j₀ hj₀ x y1 hy1
  have hzπ : z π ≠ 0 := zUnit (fun j => 𝒦.K j V) ξ z hξz j₀ hj₀ π y2 hy2
  set Θ : Fin m → Ql p := fun j => ((L.q : Ql p)⁻¹) ^ (j : ℕ) * θ (w j) with hΘ
  have hzU : ∀ e, Antitone e → z (ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT e) = ∏ j : Fin m, Θ j ^ e j := by
    intro e he
    rw [ChangeOfWeight.T.unnormalizedHeckeOp, hz e he, cstProd]
  set i1 : Fin m := ⟨i + 1, hi⟩ with hi1
  set q : Ql p := (L.q : Ql p) with hq
  set a := θ (w i) with ha
  set b := θ (w i1) with hb
  set r := (q⁻¹) ^ (i : ℕ) with hr
  set Pv := ∏ j : Fin m, Θ j ^ ChangeOfWeight.T.initialIndicator m i j with hPv
  have hΘi : Θ i = r * a := rfl
  have hΘi1 : Θ i1 = r * q⁻¹ * b := by
    show (q⁻¹) ^ ((i : ℕ) + 1) * b = _
    rw [pow_succ]
  have hzu0 : z u0 = Pv := hzU _ (indAnti m i)
  have hzx' : z x = Pv * (r * a) := by
    rw [hxd, hzU _ (indAnti _ _), prodInd Θ i i.isLt]
  have hzu2 : z u2 = Pv * (r * a) * (r * q⁻¹ * b) := by
    rw [hu2, hzU _ (indAnti _ _), show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, prodInd Θ (i + 1) hi,
      prodInd Θ i i.isLt, ← hΘi1]
  have hzπv : z π = q * Pv * (Pv * (r * a) * (r * q⁻¹ * b)) := by
    rw [hπd, map_mul, map_mul, map_natCast, hzu0, hzu2]
  have hq0 : q ≠ 0 := by
    intro h0; apply hzπ; rw [hzπv, h0]; ring
  have hP0 : Pv ≠ 0 := by
    intro h0; apply hzx; rw [hzx', h0, zero_mul]
  have ha0 : a ≠ 0 := by
    intro h0; apply hzx; rw [hzx', h0]; ring
  have hr0 : r ≠ 0 := pow_ne_zero _ (inv_ne_zero hq0)
  have hDξ : ((L.q : 𝔇.Tr p) * π - x ^ 2) * ((L.q : 𝔇.Tr p) * x ^ 2 - π) ∉ ξ := by
    intro hD
    have h1 := hξz hD
    rw [RingHom.mem_ker] at h1
    simp only [map_mul, map_sub, map_pow, map_natCast] at h1
    rw [← hq, hzπv, hzx'] at h1
    exact dNe q a b Pv r hq0 hr0 hP0 ha0 hgenθ.2.1 hgenθ.2.2 h1
  have := hξ
  obtain ⟨ξ', hξ', hlen, hdim', hchar⟩ := hR (𝔇.Tr p) (fun j => 𝒦.K j V) S τ x π (L.q : 𝔇.Tr p) ξ hπS
    (natCast_mem S L.q) hSc hgen hx hτ2 ⟨y1, hy1⟩ ⟨y2, hy2⟩ hint hDξ ⟨j₀, hj₀⟩
  have := hξ'
  have hlen' : ∀ j, lgP ξ' (𝒦.K j V) = lgP ξ (𝒦.K j V) := hlen
  obtain ⟨z', hker, hev⟩ := zPrime (fun j => 𝒦.K j V) S x π ξ ξ' z hgen hξz hzx hchar j₀
    (by rw [hlen']; exact hj₀)
  refine ⟨z', ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [hev f (Polynomial.C ⟨f, hH0 f hf⟩) (fun j v => by rw [Polynomial.aeval_C]; rfl), Polynomial.eval₂_C]
    rfl
  · intro t' ht'
    rw [hev _ (Polynomial.C ⟨_, hIwS t' ht'⟩) (fun j v => by rw [Polynomial.aeval_C]; rfl), Polynomial.eval₂_C]
    rfl
  · intro e he
    show z' (ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT e) = _
    obtain ⟨s, hs, hsU⟩ := hU e he
    rw [hev _ (Polynomial.C ⟨s, hs⟩ * Polynomial.X ^ (e i - e i1)) (fun j v => by
      rw [hsU, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl)]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have hzs : z (ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT e) = z s * z x ^ (e i - e i1) := by
      rw [zAct (fun j => 𝒦.K j V) ξ z hξz j₀ hj₀ _ _ hsU, map_mul, map_pow]
    have hle : e i1 ≤ e i := he (Fin.le_iff_val_le_val.mpr (Nat.le_succ _))
    have hzU' : z (ChangeOfWeight.T.unnormalizedHeckeOp 𝔇 p nv expT e) = ∏ j : Fin m, ((q⁻¹) ^ (j : ℕ) * θ (w j)) ^ e j := hzU e he
    rw [cstProd, swapProd q hq0 θ w i hi e hle ha0, ← hzU', hzs, mul_assoc, ← mul_pow]
    show z s * _ = z s * _
    congr 2
    rw [hzπv, hzx']
    field_simp
    exact (mul_div_cancel_left₀ b ha0).symm
  · refine ⟨ξ', hξ', hker, ?_, ?_, ?_⟩
    · rw [hdim']; exact hdim
    · intro j; rw [hlen']; exact hfin j
    · unfold DeltaFunctor.chi alternatingLength at hchi ⊢
      simp only [hlen']
      exact hchi

theorem adjacentRelabelling_of_intertwinerRelations (hP : ChangeOfWeight.T.IntertwinerRelations) : ChangeOfWeight.T.AdjacentRelabellingPlainFunctor := adjacentRelabelling_of_relations_transfer hP ChangeOfWeight.LengthDimensionTransfer.intertwinerTransfer_holds

end AdjacentRelabelling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace UnipotentRepresentatives
open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriLUDecomposition

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

def IsUpperUnipotentGL (g : GL (Fin m) K) : Prop := IsUni (g : Matrix (Fin m) (Fin m) K)

theorem isUpperUnipotentGL_mul {g h : GL (Fin m) K} (hg : IsUpperUnipotentGL g) (hh : IsUpperUnipotentGL h) : IsUpperUnipotentGL (g * h) := by
  unfold IsUpperUnipotentGL; rw [Units.val_mul]; exact ChangeOfWeight.LowerUpperIntegrality.uni_mul hg hh

theorem isUpperUnipotentGL_inv {g : GL (Fin m) K} (hg : IsUpperUnipotentGL g) : IsUpperUnipotentGL g⁻¹ := by
  unfold IsUpperUnipotentGL; rw [Matrix.coe_units_inv]; exact ChangeOfWeight.LowerUpperIntegrality.uni_inv hg

theorem conj_val (d : Fin m → Kˣ) (g : GL (Fin m) K) (a b : Fin m) :
    ((diagonalUnitGL m d * g * (diagonalUnitGL m d)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a b =
      (d a : K) * (g : Matrix (Fin m) (Fin m) K) a b * (((d b)⁻¹ : Kˣ) : K) := by
  rw [EichlerShimuraIwahori.DiagonalConjugationEntries.diagonalUnitGL_inv, Units.val_mul, Units.val_mul, EichlerShimuraIwahori.DiagonalConjugationEntries.diagonalUnitGL_val, EichlerShimuraIwahori.DiagonalConjugationEntries.diagonalUnitGL_val,
    Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl

theorem isUpperUnipotentGL_diag_conj (d : Fin m → Kˣ) {g : GL (Fin m) K} (hg : IsUpperUnipotentGL g) :
    IsUpperUnipotentGL (diagonalUnitGL m d * g * (diagonalUnitGL m d)⁻¹) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [conj_val, hg.1 hab, mul_zero, zero_mul]
  · rw [conj_val, hg.2 a, mul_one, Units.mul_inv]

def tE (L : DiscretelyValuedFieldData K) (m : ℕ) (e : Fin m → ℕ) : GL (Fin m) K := diagonalUnitGL m fun k => L.ϖ ^ e k

theorem uniformizer_pow_mul_mul_inv_mem_integers {i j : ℕ} (h : j ≤ i) {x : K} (hx : x ∈ L.O) :
    ((L.ϖ ^ i : Kˣ) : K) * x * (((L.ϖ ^ j)⁻¹ : Kˣ) : K) ∈ L.O := by
  have e : ((L.ϖ ^ i : Kˣ) : K) * x * (((L.ϖ ^ j)⁻¹ : Kˣ) : K) = x * ((L.ϖ ^ (i - j) : Kˣ) : K) := by
    rw [pow_sub _ h, Units.val_mul]; ring
  rw [e, Units.val_pow_eq_pow_val]
  exact Subring.mul_mem _ hx (Subring.pow_mem _ L.ϖ_mem _)

theorem int_conj {e : Fin m → ℕ} (he : Antitone e) {g : GL (Fin m) K} (hg : IsUpperUnipotentGL g)
    (hi : hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K)) :
    hasIntegralEntries₂ L m ((tE L m e * g * (tE L m e)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b => by
  unfold tE; rw [conj_val]
  rcases lt_trichotomy a b with h | h | h
  · exact uniformizer_pow_mul_mul_inv_mem_integers (he h.le) (hi a b)
  · subst h; rw [hg.2 a, mul_one, Units.mul_inv]; exact Subring.one_mem _
  · rw [hg.1 h, mul_zero, zero_mul]; exact Subring.zero_mem _

def UnO (L : DiscretelyValuedFieldData K) (m : ℕ) (g : GL (Fin m) K) : Prop := g ∈ iwahoriSubgroup L m ∧ IsUpperUnipotentGL g

theorem integralUnipotent_mul {g h : GL (Fin m) K} (hg : UnO L m g) (hh : UnO L m h) : UnO L m (g * h) :=
  ⟨(iwahoriSubgroup L m).mul_mem hg.1 hh.1, isUpperUnipotentGL_mul hg.2 hh.2⟩

theorem integralUnipotent_inv {g : GL (Fin m) K} (hg : UnO L m g) : UnO L m g⁻¹ :=
  ⟨(iwahoriSubgroup L m).inv_mem hg.1, isUpperUnipotentGL_inv hg.2⟩

theorem integralUnipotent_conj_dominant {e : Fin m → ℕ} (he : Antitone e) {g : GL (Fin m) K} (hg : UnO L m g) :
    UnO L m (tE L m e * g * (tE L m e)⁻¹) := by
  have hu : IsUpperUnipotentGL (tE L m e * g * (tE L m e)⁻¹) := isUpperUnipotentGL_diag_conj _ hg.2
  refine ⟨EichlerShimuraIwahori.ElementaryUnipotentIwahori.mem_iwahoriSubgroup_of_inv_integral _ (int_conj he hg.2 hg.1.1.1) ?_ ?_, hu⟩
  · have e1 : (tE L m e * g * (tE L m e)⁻¹)⁻¹ = tE L m e * g⁻¹ * (tE L m e)⁻¹ := by group
    rw [e1]; exact int_conj he (isUpperUnipotentGL_inv hg.2) ((iwahoriSubgroup L m).inv_mem hg.1).1.1
  · intro a b hab
    rw [hu.1 hab, zero_mul]; exact Subring.zero_mem _

end UnipotentRepresentatives
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace UnipotentRepresentatives
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.KernelConvolutionRepresentatives

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem isUpperUnipotentGL_diag_inv_conj (d : Fin m → Kˣ) {g : GL (Fin m) K} (hg : IsUpperUnipotentGL g) :
    IsUpperUnipotentGL ((diagonalUnitGL m d)⁻¹ * g * diagonalUnitGL m d) := by
  have h := isUpperUnipotentGL_diag_conj d⁻¹ hg
  rwa [← EichlerShimuraIwahori.DiagonalConjugationEntries.diagonalUnitGL_inv, inv_inv] at h

def RsU (L : DiscretelyValuedFieldData K) (m : ℕ) (t : GL (Fin m) K) {ι : Type} (r : ι → GL (Fin m) K) : Prop :=
  IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) t r ∧ ∀ c, ∃ n, UnO L m n ∧ r c = n * t

theorem unipotentCosetReps_mul {e e' : Fin m → ℕ} (he : Antitone e) (he' : Antitone e') {ι κ : Type}
    {r : ι → GL (Fin m) K} {r' : κ → GL (Fin m) K}
    (hr : RsU L m (tE L m e) r) (hr' : RsU L m (tE L m e') r') :
    RsU L m (tE L m e * tE L m e') (fun p : ι × κ => r p.1 * r' p.2) := by
  obtain ⟨hR, hF⟩ := hr
  obtain ⟨hR', hF'⟩ := hr'
  refine ⟨cosetRepresentatives_mul hR hR' (fun c c' => ?_) (fun c c' d d' h => ?_), fun p => ?_⟩
  · obtain ⟨n, hn, hc⟩ := hF c
    obtain ⟨n', hn', hc'⟩ := hF' c'
    refine ⟨n * (tE L m e * n' * (tE L m e)⁻¹), (integralUnipotent_mul hn (integralUnipotent_conj_dominant he hn')).1, 1,
      (iwahoriSubgroup L m).one_mem, ?_⟩
    rw [hc, hc']; group
  · obtain ⟨n1, hn1, hc⟩ := hF c
    obtain ⟨n1', hn1', hc'⟩ := hF' c'
    obtain ⟨n2, hn2, hd⟩ := hF d
    obtain ⟨n2', hn2', hd'⟩ := hF' d'
    have hu : IsUpperUnipotentGL ((tE L m e)⁻¹ * (n1⁻¹ * n2) * tE L m e) :=
      isUpperUnipotentGL_diag_inv_conj _ (isUpperUnipotentGL_mul (isUpperUnipotentGL_inv hn1.2) hn2.2)
    have hw : UnO L m ((tE L m e')⁻¹ * (n1'⁻¹ * ((tE L m e)⁻¹ * (n1⁻¹ * n2) * tE L m e) * n2') *
        tE L m e') := by
      refine ⟨?_, isUpperUnipotentGL_diag_inv_conj _ (isUpperUnipotentGL_mul (isUpperUnipotentGL_mul (isUpperUnipotentGL_inv hn1'.2) hu) hn2'.2)⟩
      have e1 : (tE L m e')⁻¹ * (n1'⁻¹ * ((tE L m e)⁻¹ * (n1⁻¹ * n2) * tE L m e) * n2') * tE L m e' =
          (r c * r' c')⁻¹ * (r d * r' d') := by
        rw [hc, hc', hd, hd']; group
      rw [e1]; exact h
    have hcd : c = d := by
      apply hR.inj
      have h4 := integralUnipotent_mul (integralUnipotent_mul hn1' (integralUnipotent_conj_dominant he' hw)) (integralUnipotent_inv hn2')
      have e2 : (r c)⁻¹ * r d = n1' * (tE L m e' * ((tE L m e')⁻¹ * (n1'⁻¹ * ((tE L m e)⁻¹ *
          (n1⁻¹ * n2) * tE L m e) * n2') * tE L m e') * (tE L m e')⁻¹) * n2'⁻¹ := by
        rw [hc, hd]; group
      rw [e2]; exact h4.1
    subst hcd
    refine ⟨rfl, hR'.inj _ _ ?_⟩
    have e3 : (r' c')⁻¹ * r' d' = (r c * r' c')⁻¹ * (r c * r' d') := by group
    rw [e3]; exact h
  · obtain ⟨n, hn, hc⟩ := hF p.1
    obtain ⟨n', hn', hc'⟩ := hF' p.2
    refine ⟨n * (tE L m e * n' * (tE L m e)⁻¹), integralUnipotent_mul hn (integralUnipotent_conj_dominant he hn'), ?_⟩
    show r p.1 * r' p.2 = _
    rw [hc, hc']; group

end UnipotentRepresentatives
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace UnipotentRepresentatives
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.KernelConvolutionRepresentatives

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem isUpperUnipotentGL_one : IsUpperUnipotentGL (1 : GL (Fin m) K) := by
  unfold IsUpperUnipotentGL; rw [Units.val_one]; exact ChangeOfWeight.LowerUpperIntegrality.uni_one

theorem unipotentCosetReps_one : RsU L m (1 : GL (Fin m) K) (fun _ : Unit => (1 : GL (Fin m) K)) :=
  ⟨⟨fun _ => ⟨1, (iwahoriSubgroup L m).one_mem, 1, (iwahoriSubgroup L m).one_mem, by group⟩, fun _ _ _ => rfl,
    fun a ha => ⟨(), by simpa using ha⟩⟩, fun _ => ⟨1, ⟨(iwahoriSubgroup L m).one_mem, isUpperUnipotentGL_one⟩, by group⟩⟩

theorem tE_zero_eq_one : tE L m (fun _ => 0) = 1 := by
  unfold tE; simp only [pow_zero]; exact EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_one (K := K) m

theorem isUpperUnipotentGL_upG (j : ℕ) (X : Fin m → Fin m → K) : IsUpperUnipotentGL (EichlerShimuraIwahori.DiagonalConjugationEntries.upG (m := m) j X) := by
  unfold IsUpperUnipotentGL; rw [EichlerShimuraIwahori.DiagonalConjugationEntries.blockUnipotent_val]
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hab' : b < a := hab
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab'), EichlerShimuraIwahori.ElementaryUnipotentIwahori.cut_low j X a b hab', add_zero]
  · rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [EichlerShimuraIwahori.DiagonalConjugationEntries.upperRightBlock₄, Matrix.of_apply]
    rw [if_neg (fun h => by omega), add_zero]

theorem unipotentCosetReps_lamD (j : ℕ) : RsU L m (uniformizerCocharacter L m j) (EichlerShimuraIwahori.DominantCosetRepresentatives.rL (m := m) L j) :=
  ⟨EichlerShimuraIwahori.DominantDoubleCosetCover.rsL j, fun X => ⟨_, ⟨EichlerShimuraIwahori.ElementaryUnipotentIwahori.blockUnipotent_mem_iwahoriSubgroup j (EichlerShimuraIwahori.DominantCosetRepresentatives.toM_representative_mem_integers X), isUpperUnipotentGL_upG _ _⟩, rfl⟩⟩

theorem lamD_eq_tE_indicator (j : ℕ) : uniformizerCocharacter L m j = tE L m (fun k => if (k : ℕ) < j then 1 else 0) := by
  unfold uniformizerCocharacter tE; congr 1; funext k; by_cases h : (k : ℕ) < j <;> simp [h]

theorem pos_iff {e : Fin m → ℕ} (he : Antitone e) (k : Fin m) :
    0 < e k ↔ (k : ℕ) < (Finset.univ.filter fun k => 0 < e k).card := by
  constructor
  · intro hk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun k => 0 < e k) := fun k' hk' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hk (he (Finset.mem_Iic.mp hk'))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro hk
    by_contra h
    have hsub : Finset.univ.filter (fun k => 0 < e k) ⊆ Finset.Iio k := fun k' hk' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      rw [Finset.mem_Iio]
      by_contra h2
      exact h (lt_of_lt_of_le hk' (he (not_lt.mp h2)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega

theorem anti_sub {e : Fin m → ℕ} (he : Antitone e) : Antitone fun k => e k - 1 :=
  fun _ _ hab => Nat.sub_le_sub_right (he hab) 1

theorem anti_ind (j : ℕ) : Antitone fun k : Fin m => if (k : ℕ) < j then 1 else 0 := fun a b hab => by
  have := Fin.le_iff_val_le_val.mp hab
  dsimp only; split_ifs <;> omega

theorem tE_eq_mul_of_antitone {e : Fin m → ℕ} (he : Antitone e) :
    tE L m e = tE L m (fun k => e k - 1) *
      tE L m (fun k => if (k : ℕ) < (Finset.univ.filter fun k => 0 < e k).card then 1 else 0) := by
  unfold tE; rw [← EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_mul]; congr 1; funext k
  simp only [Pi.mul_apply]; rw [← pow_add]; congr 1
  split_ifs with h
  · have := (pos_iff he k).mpr h; omega
  · have := mt (pos_iff he k).mp h; omega

theorem exists_unipotentCosetReps_of_le (n : ℕ) : ∀ e : Fin m → ℕ, Antitone e → (∀ k, e k ≤ n) →
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → GL (Fin m) K), RsU L m (tE L m e) r := by
  classical
  induction n with
  | zero =>
    intro e _ hn
    have : e = fun _ => 0 := funext fun k => Nat.le_zero.mp (hn k)
    subst this
    rw [tE_zero_eq_one]
    exact ⟨Unit, inferInstance, _, unipotentCosetReps_one⟩
  | succ n ih =>
    intro e he hn
    obtain ⟨ι, _, r, hr⟩ := ih (fun k => e k - 1) (anti_sub he) (fun k => by have := hn k; omega)
    have hl := unipotentCosetReps_lamD (L := L) (m := m) (Finset.univ.filter fun k => 0 < e k).card
    rw [lamD_eq_tE_indicator] at hl
    rw [tE_eq_mul_of_antitone he]
    exact ⟨_, inferInstance, _, unipotentCosetReps_mul (anti_sub he) (anti_ind _) hr hl⟩

theorem exists_unipotentCosetReps {e : Fin m → ℕ} (he : Antitone e) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → GL (Fin m) K), RsU L m (tE L m e) r :=
  exists_unipotentCosetReps_of_le (∑ k, e k) e he fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

end UnipotentRepresentatives
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open EichlerShimuraIwahori.IwahoriHeckeStatements

theorem rpDomHolds : ChangeOfWeight.T.DominantDoubleCosetMul := by
  intro K _ L m A _ e e' he he'
  obtain ⟨ι, _, r, hr⟩ := UnipotentRepresentatives.exists_unipotentCosetReps (L := L) he
  obtain ⟨κ, _, r', hr'⟩ := UnipotentRepresentatives.exists_unipotentCosetReps (L := L) he'
  have h := EichlerShimuraIwahori.HeckeQuadraticRelation.prod_ind (A := A) hr.1 hr'.1 (UnipotentRepresentatives.unipotentCosetReps_mul he he' hr hr').1
  have e2 : UnipotentRepresentatives.tE L m e * UnipotentRepresentatives.tE L m e' = diagonalUnitGL m fun k => L.ϖ ^ (e k + e' k) := by
    unfold UnipotentRepresentatives.tE; rw [← EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_mul]; congr 1; funext k; simp [pow_add]
  rw [e2] at h
  exact h

end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ)

theorem alg_eq (a : A) : 𝔇.alg p a = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n a) := rfl

theorem smul_mk' (c : ∀ n, 𝔇.H n) (x : Pk.PlainCohomologyLimit 𝔇 V j) (t : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c • (LocalizedModule.mk x t : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) = LocalizedModule.mk (c • x) t := by
  rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]

theorem mk_add' {R X : Type} [CommRing R] [AddCommMonoid X] [Module R X] {S : Submonoid R} (a b : X) (t : S) :
    LocalizedModule.mk (a + b) t = LocalizedModule.mk a t + LocalizedModule.mk b t := by
  rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left]

theorem opM_algebraMap_smul (κ : GL (Fin m) K → A) (k : ℕ) (g : ∀ n, 𝔇.H n) (hg : ∀ n, g n ∈ 𝔇.H0 n) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) g • y) =
      algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) g • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y := by
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold opM
    rw [smul_mk', IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, smul_mk']
    congr 1
    exact IwahoriHeckeAction.limitHecke_smul 𝔇 _ V Mo ρ hac _ _ j g hg x

theorem opM_alg_smul (κ : GL (Fin m) K → A) (k : ℕ) (a : A) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (𝔇.alg p a • y) = 𝔇.alg p a • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y :=
  opM_algebraMap_smul 𝔇 L m IwG' ι V Mo ρ hac p j κ k _ (fun n => 𝔇.s0 n a) y

variable (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
  (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
include hI hD hρ hnv

theorem opM_convolution (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) (k₁ k₂ : ℕ)
    (hv₁ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₁ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₁ * g ∈ Mo)
    (hv₂ : ∀ g, extendedKernel 𝔇 m IwG' ι κ₂ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k₂ * g ∈ Mo) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂) (k₁ + k₂) y =
      opM 𝔇 L m IwG' ι V Mo ρ hac p j κ₁ k₁ (opM 𝔇 L m IwG' ι V Mo ρ hac p j κ₂ k₂ y) := by
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold opM
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk,
      limitKernelOperator_convolution 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv κ₁ κ₂ g₁ g₂ k₁ k₂ hv₁ hv₂ x]

theorem opM_add (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) (k : ℕ)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j (κ₁ + κ₂) k y =
      opM 𝔇 L m IwG' ι V Mo ρ hac p j κ₁ k y + opM 𝔇 L m IwG' ι V Mo ρ hac p j κ₂ k y := by
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold opM
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk,
      limitKernelOperator_add 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv κ₁ κ₂ g₁ g₂ k x, mk_add']

theorem opM_smul (a : A) (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j (a • κ) k y = 𝔇.alg p a • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y := by
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold opM
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, limitKernelOperator_smul 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv a κ hg k x, alg_eq,
      smul_mk']

theorem opM_add_exponent (hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo) (c : A) (hzc : ∀ v, ρ ⟨_, hzM⟩ v = c • v) (κ : GL (Fin m) K → A)
    (hg : GoodK (iwahoriSubgroup L m) κ) (k r : ℕ) (hv : ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j κ (k + r) y = 𝔇.alg p (c ^ r) • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y := by
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold opM
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk,
      limitKernelOperator_shift 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv hzM c hzc κ hg k r hv x, alg_eq, smul_mk']

theorem opM_indicator_class (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (t : Tp)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ)
    (hκ : ∀ y, extendedKernel 𝔇 m IwG' ι κ y = open Classical in if ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y then 1 else 0)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j κ 0 y = (𝔇.alg p (nv t) * 𝔇.utT p t) • y := by
  have e : 𝔇.alg p (nv t) * 𝔇.utT p t = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n (nv t) * 𝔇.ut n t) := by
    rw [alg_eq, PatchedFunctor.utT, ← map_mul]; rfl
  induction y using LocalizedModule.induction_on with
  | h x t' =>
    unfold opM
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, limitKernelOperator_class_indicator 𝔇 L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv hinj hCls t hfin κ hg hκ x, e, smul_mk']

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem algebraMap_secN {A : Type} [CommRing A] (p N : ℕ) (y : IwahoriHeckeAction.Ap A p)
    (h : ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * y) :
    algebraMap A (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.invertPrimeNumerator p N y) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * y := by
  by_cases h0 : y = 0
  · subst h0; simp [IwahoriHeckeAction.invertPrimeNumerator]
  · rw [IwahoriHeckeAction.invertPrimeNumerator, if_neg h0, dif_pos h]
    exact h.choose_spec

theorem secN_zero {A : Type} [CommRing A] (p N : ℕ) : IwahoriHeckeAction.invertPrimeNumerator (A := A) p N 0 = 0 := by
  unfold IwahoriHeckeAction.invertPrimeNumerator; simp

theorem num_good {K A : Type} [Field K] [CommRing A] (L : DiscretelyValuedFieldData K) (m p N : ℕ) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p)
    (hf : GoodK (iwahoriSubgroup L m) f) : GoodK (iwahoriSubgroup L m) (fun x => IwahoriHeckeAction.invertPrimeNumerator p N (f x)) := by
  refine ⟨fun a ha b hb x => by simp only [hf.1 a ha b hb], ?_⟩
  obtain ⟨S, hS⟩ := hf.2
  exact ⟨S, fun x hx => hS x fun h => hx (by simp only [h, secN_zero])⟩

theorem num_ex {K A : Type} [Field K] [CommRing A] (L : DiscretelyValuedFieldData K) (m p : ℕ) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p)
    (hf : GoodK (iwahoriSubgroup L m) f) : ∃ N, ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.invertPrimeNumerator p N (f x)) =
      ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x := by
  obtain ⟨N, hN⟩ := Q.qNumHolds A p K L m f hf
  exact ⟨N, fun x => algebraMap_secN p N (f x) (hN x)⟩

theorem finite_support_leftCoset_iwahori (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite) {K A : Type} [Field K] [CommRing A] (L : DiscretelyValuedFieldData K) (m : ℕ) (κ : GL (Fin m) K → A)
    (hκ : GoodK (iwahoriSubgroup L m) κ) : {y : GL (Fin m) K ⧸ iwahoriSubgroup L m | κ y.out ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := hκ.2
  refine (S.finite_toSet.biUnion fun s _ => hD K L m s).subset fun y hy => ?_
  obtain ⟨s, hs, a, ha, b, hb, e⟩ := hS _ hy
  refine Set.mem_biUnion hs ⟨⟨a, ha⟩, ?_⟩
  show (QuotientGroup.mk (a * s) : GL (Fin m) K ⧸ iwahoriSubgroup L m) = y
  conv_rhs => rw [← QuotientGroup.out_eq' y]
  rw [QuotientGroup.eq, e]
  simpa [mul_assoc] using hb

theorem algebraMap_cosetKernelConvolution (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite) {K A : Type} [Field K] [CommRing A] (L : DiscretelyValuedFieldData K) (m p : ℕ)
    (f g : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (κ₁ κ₂ : GL (Fin m) K → A)
    (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (N₁ N₂ : ℕ)
    (e₁ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ₁ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N₁ * f x)
    (e₂ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ₂ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N₂ * g x) (x : GL (Fin m) K) :
    algebraMap A (IwahoriHeckeAction.Ap A p) (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂ x) =
      ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ (N₁ + N₂) * cosetKernelConvolution₂ (iwahoriSubgroup L m) f g x := by
  unfold cosetKernelConvolution₂
  rw [map_finsum _ ((finite_support_leftCoset_iwahori hD L m κ₁ g₁).subset fun y hy h0 => hy (by simp only [h0, zero_mul]))]
  simp_rw [map_mul, e₁, e₂]
  rw [mul_comm, finsum_mul' _ _ ((finite_support_leftCoset_iwahori hD L m f hf).subset fun y hy h0 => hy (by simp only [h0, zero_mul]))]
  refine finsum_congr fun y => ?_
  ring

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (Mo : Submonoid 𝔇.Gp)

def Vld (κ : GL (Fin m) K → A) (k : ℕ) : Prop := ∀ g, extendedKernel 𝔇 m IwG' ι κ g ≠ 0 → centralUniformizerElement 𝔇 L m ι ^ k * g ∈ Mo

theorem vld_add_right (hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo) {κ : GL (Fin m) K → A} {k : ℕ} (h : Vld 𝔇 L m IwG' ι Mo κ k) (r : ℕ) :
    Vld 𝔇 L m IwG' ι Mo κ (k + r) := fun g hg => by
  rw [add_comm, pow_add, mul_assoc]; exact Mo.mul_mem (Mo.pow_mem hzM r) (h g hg)

theorem vld_of_support_subset {κ κ' : GL (Fin m) K → A} {k : ℕ} (h : Vld 𝔇 L m IwG' ι Mo κ k)
    (hs : ∀ x, κ' x ≠ 0 → κ x ≠ 0) : Vld 𝔇 L m IwG' ι Mo κ' k := fun g hg => h g (by
  unfold extendedKernel at hg ⊢; split_ifs at hg ⊢
  · exact hs _ hg
  · exact hg)

theorem exists_vld (hMo : ∀ g : 𝔇.Gp, hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) : ∃ k, Vld 𝔇 L m IwG' ι Mo κ k :=
  Q.qShiftExHolds A Δ Tp U 𝔇 K Gp' L m IwG' ι Mo hMo κ hκ

theorem valid_convolution (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (κ₁ κ₂ : GL (Fin m) K → A)
    (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂) {k₁ k₂ : ℕ} (h₁ : Vld 𝔇 L m IwG' ι Mo κ₁ k₁)
    (h₂ : Vld 𝔇 L m IwG' ι Mo κ₂ k₂) : Vld 𝔇 L m IwG' ι Mo (cosetKernelConvolution₂ (iwahoriSubgroup L m) κ₁ κ₂) (k₁ + k₂) := by
  intro g hg
  rw [extendedKernel_convolution 𝔇 L m IwG' ι hI κ₁ κ₂ g₁.1 g₂.1] at hg
  obtain ⟨x, hx⟩ : ∃ x : 𝔇.Gp ⧸ 𝔇.IwG, extendedKernel 𝔇 m IwG' ι κ₁ x.out * extendedKernel 𝔇 m IwG' ι κ₂ (x.out⁻¹ * g) ≠ 0 := by
    by_contra h; push Not at h; exact hg (finsum_eq_zero_of_forall_eq_zero h)
  have m1 := h₁ _ (left_ne_zero_of_mul hx)
  have m2 := h₂ _ (right_ne_zero_of_mul hx)
  have he : centralUniformizerElement 𝔇 L m ι ^ (k₁ + k₂) * g = (centralUniformizerElement 𝔇 L m ι ^ k₁ * x.out) * (centralUniformizerElement 𝔇 L m ι ^ k₂ * (x.out⁻¹ * g)) := by
    rw [mul_assoc, ← mul_assoc x.out, ← zG_pow_mul_comm 𝔇 L m ι k₂ x.out, pow_add]
    group
  rw [he]; exact Mo.mul_mem m1 m2

end

theorem comm_inv {T X : Type} [CommRing T] [AddCommMonoid X] [Module T X] (F : X →+ X) (u v : T) (huv : v * u = 1)
    (hF : ∀ y, F (u • y) = u • F y) (y : X) : F (v • y) = v • F y := by
  calc F (v • y) = (v * u) • F (v • y) := by rw [huv, one_smul]
    _ = v • F (u • v • y) := by rw [mul_smul, hF]
    _ = v • F y := by rw [smul_smul, mul_comm, huv, one_smul]

theorem invPrimeTr_mul_alg {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) :
    invPrimeTr 𝔇 p * 𝔇.alg p p = 1 := by
  unfold invPrimeTr
  exact (IwahoriHeckeAction.alg_p_unit p 𝔇).val_inv_mul

end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem pow_cancel {T : Type} [CommRing T] (u v w : T) (h : u * v = 1) (a b : ℕ) :
    u ^ (a + b) * w * v ^ b = u ^ a * w := by
  have : u ^ (a + b) * w * v ^ b = u ^ a * w * (u * v) ^ b := by ring
  rw [this, h, one_pow, mul_one]

theorem comm_pow {T X : Type} [CommRing T] [AddCommMonoid X] [Module T X] (F : X →+ X) (v : T)
    (hF : ∀ y, F (v • y) = v • F y) (n : ℕ) (y : X) : F (v ^ n • y) = v ^ n • F y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ih, hF, ← mul_smul]

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)
  (hH : R.LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci) (hN : R.KernelActionNumeratorFormula 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci)
include hH hN

omit hN in
theorem opM_invPrimeTr_pow_smul (κ : GL (Fin m) K → A) (k a b : ℕ) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k ((invPrimeTr 𝔇 p ^ a * ci ^ b) • y) =
      (invPrimeTr 𝔇 p ^ a * ci ^ b) • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y := by
  obtain ⟨-, -, -, -, -, -, -, -, hci, -⟩ := hH
  have h1 := comm_inv (opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k) _ _ (invPrimeTr_mul_alg 𝔇 p)
    (opM_alg_smul 𝔇 L m IwG' ι V Mo ρ hac p j κ k ((p : ℕ) : A))
  have h2 := comm_inv (opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k) _ _ hci (opM_alg_smul 𝔇 L m IwG' ι V Mo ρ hac p j κ k c)
  rw [mul_smul, comm_pow _ _ h1, comm_pow _ _ h2, ← mul_smul]

theorem add_core (f g : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (hg : GoodK (iwahoriSubgroup L m) g)
    (N₁ N₂ : ℕ) (κ₁ κ₂ : GL (Fin m) K → A) (g₁ : GoodK (iwahoriSubgroup L m) κ₁) (g₂ : GoodK (iwahoriSubgroup L m) κ₂)
    (e₁ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ₁ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N₁ * f x)
    (e₂ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ₂ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N₂ * g x) (k : ℕ)
    (w₁ : Vld 𝔇 L m IwG' ι Mo κ₁ k) (w₂ : Vld 𝔇 L m IwG' ι Mo κ₂ k) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci (f + g) y =
      localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y + localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci g y := by
  have hH' := hH
  obtain ⟨hI, hD, hρ, hnv, -, -, -, -, -, -⟩ := hH'
  have gκ := goodKernel_add (goodKernel_smul g₁ (((p : ℕ) : A) ^ N₂)) (goodKernel_smul g₂ (((p : ℕ) : A) ^ N₁))
  have eκ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) ((((p : ℕ) : A) ^ N₂ • κ₁ + ((p : ℕ) : A) ^ N₁ • κ₂) x) =
      ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ (N₁ + N₂) * (f + g) x := by
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow, map_natCast, e₁, e₂]
    ring
  have vκ : Vld 𝔇 L m IwG' ι Mo (((p : ℕ) : A) ^ N₂ • κ₁ + ((p : ℕ) : A) ^ N₁ • κ₂) k := by
    intro x hx
    rw [extendedKernel_add, extendedKernel_smul, extendedKernel_smul] at hx
    by_cases h : extendedKernel 𝔇 m IwG' ι κ₁ x = 0
    · exact w₂ x fun h' => hx (by simp [h, h'])
    · exact w₁ x h
  have r1 := hN hH (f + g) (goodKernel_add hf hg) (N₁ + N₂) _ gκ eκ k vκ y
  have r2 := hN hH f hf N₁ κ₁ g₁ e₁ k w₁ y
  have r3 := hN hH g hg N₂ κ₂ g₂ e₂ k w₂ y
  have r4 := opM_add 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv _ _ (goodKernel_smul g₁ (((p : ℕ) : A) ^ N₂))
    (goodKernel_smul g₂ (((p : ℕ) : A) ^ N₁)) k y
  have r5 := opM_smul 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv (((p : ℕ) : A) ^ N₂) κ₁ g₁ k y
  have r6 := opM_smul 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv (((p : ℕ) : A) ^ N₁) κ₂ g₂ k y
  simp only [r1, r2, r3, r4, r5, r6, smul_add, smul_smul, map_pow]
  have hp := invPrimeTr_mul_alg 𝔇 p
  have c1 : invPrimeTr 𝔇 p ^ (N₁ + N₂) * ci ^ k * 𝔇.alg p ((p : ℕ) : A) ^ N₂ = invPrimeTr 𝔇 p ^ N₁ * ci ^ k := by
    exact pow_cancel _ _ _ hp N₁ N₂
  have c2 : invPrimeTr 𝔇 p ^ (N₁ + N₂) * ci ^ k * 𝔇.alg p ((p : ℕ) : A) ^ N₁ = invPrimeTr 𝔇 p ^ N₂ * ci ^ k := by
    rw [add_comm N₁ N₂]; exact pow_cancel _ _ _ hp N₂ N₁
  rw [c1, c2]

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)
  (hH : R.LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci) (hN : R.KernelActionNumeratorFormula 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci)

include hH in
theorem nf_ex (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) :
    ∃ (N : ℕ) (κ : GL (Fin m) K → A) (k : ℕ), GoodK (iwahoriSubgroup L m) κ ∧
      (∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x) ∧ Vld 𝔇 L m IwG' ι Mo κ k := by
  obtain ⟨-, -, -, -, -, -, hMo, -⟩ := hH
  obtain ⟨N, e⟩ := num_ex L m p f hf
  obtain ⟨k, v⟩ := exists_vld 𝔇 L m IwG' ι Mo hMo _ (num_good L m p N f hf)
  exact ⟨N, _, k, num_good L m p N f hf, e, v⟩

include hH hN

theorem rhoA_add (f g : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (hg : GoodK (iwahoriSubgroup L m) g)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci (f + g) y =
      localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y + localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci g y := by
  have hH' := hH
  obtain ⟨-, -, -, -, -, -, -, ⟨hzM, -⟩, -⟩ := hH'
  obtain ⟨N₁, κ₁, k₁, g₁, e₁, v₁⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH f hf
  obtain ⟨N₂, κ₂, k₂, g₂, e₂, v₂⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH g hg
  have w₂ : Vld 𝔇 L m IwG' ι Mo κ₂ (k₁ + k₂) := by rw [add_comm]; exact vld_add_right 𝔇 L m IwG' ι Mo hzM v₂ k₁
  exact add_core 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN f g hf hg N₁ N₂ κ₁ κ₂ g₁ g₂ e₁ e₂ _
    (vld_add_right 𝔇 L m IwG' ι Mo hzM v₁ k₂) w₂ y

theorem rhoA_smul (r : IwahoriHeckeAction.Ap A p) (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci (r • f) y =
      IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y := by
  have hH' := hH
  obtain ⟨hI, hD, hρ, hnv, -⟩ := hH'
  obtain ⟨N, κ, k, gκ, e, v⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH f hf
  obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((p : ℕ) : A)) r
  obtain ⟨_, j', rfl⟩ := s
  have key : r * algebraMap A (IwahoriHeckeAction.Ap A p) (((p : ℕ) : A) ^ j') = algebraMap A (IwahoriHeckeAction.Ap A p) a := by
    rw [← hr]; exact IsLocalization.mk'_spec _ _ _
  have gκ' := goodKernel_smul gκ a
  have eκ : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) ((a • κ) x) = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ (N + j') * (r • f) x := by
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, e, ← key, map_pow, map_natCast]
    ring
  have vκ : Vld 𝔇 L m IwG' ι Mo (a • κ) k :=
    vld_of_support_subset 𝔇 L m IwG' ι Mo v fun x hx h0 => hx (by simp [h0])
  have r1 := hN hH (r • f) (goodKernel_smul hf r) (N + j') _ gκ' eκ k vκ y
  have r2 := hN hH f hf N κ gκ e k v y
  have r3 := opM_smul 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv a κ gκ k y
  simp only [r1, r2, r3, smul_smul]
  have ha : 𝔇.alg p a = IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r * 𝔇.alg p ((p : ℕ) : A) ^ j' := by
    rw [← IntegralCentralShift.invertPrimeLift_algebraMap_iwahori p 𝔇 a, ← key, map_mul, IntegralCentralShift.invertPrimeLift_algebraMap_iwahori, map_pow]
  have hc := pow_cancel (invPrimeTr 𝔇 p) (𝔇.alg p ((p : ℕ) : A)) (ci ^ k * IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r)
    (invPrimeTr_mul_alg 𝔇 p) N j'
  rw [show invPrimeTr 𝔇 p ^ (N + j') * ci ^ k * 𝔇.alg p a =
      IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r * (invPrimeTr 𝔇 p ^ N * ci ^ k) by rw [ha]; linear_combination hc]

theorem rhoA_convolution (f g : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (hg : GoodK (iwahoriSubgroup L m) g)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci (cosetKernelConvolution₂ (iwahoriSubgroup L m) f g) y =
      localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f (localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci g y) := by
  have hH' := hH
  obtain ⟨hI, hD, hρ, hnv, -⟩ := hH'
  obtain ⟨N₁, κ₁, k₁, g₁, e₁, v₁⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH f hf
  obtain ⟨N₂, κ₂, k₂, g₂, e₂, v₂⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH g hg
  have r1 := hN hH _ (goodK_cosetKernelConvolution hD L m f g hf hg) (N₁ + N₂) _ (goodK_cosetKernelConvolution hD L m κ₁ κ₂ g₁ g₂)
    (algebraMap_cosetKernelConvolution hD L m p f g hf κ₁ κ₂ g₁ N₁ N₂ e₁ e₂) (k₁ + k₂) (valid_convolution 𝔇 L m IwG' ι Mo hI κ₁ κ₂ g₁ g₂ v₁ v₂) y
  have r2 := fun z => hN hH f hf N₁ κ₁ g₁ e₁ k₁ v₁ z
  have r3 := hN hH g hg N₂ κ₂ g₂ e₂ k₂ v₂ y
  have r4 := opM_convolution 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv κ₁ κ₂ g₁ g₂ k₁ k₂ v₁ v₂ y
  have r5 := opM_invPrimeTr_pow_smul 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH κ₁ k₁ N₂ k₂
    (opM 𝔇 L m IwG' ι V Mo ρ hac p j κ₂ k₂ y)
  simp only [r1, r2, r3, r4, r5, smul_smul]
  rw [show invPrimeTr 𝔇 p ^ N₁ * ci ^ k₁ * (invPrimeTr 𝔇 p ^ N₂ * ci ^ k₂) = invPrimeTr 𝔇 p ^ (N₁ + N₂) * ci ^ (k₁ + k₂) by ring]

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)

theorem kapG_indK (g₀ : GL (Fin m) K) (y : 𝔇.Gp) :
    extendedKernel 𝔇 m IwG' ι (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g₀) y = open Classical in
      if ∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, (ι y).1 = a * g₀ * b ∧ (ι y).2 ∈ IwG' then 1 else 0 := by
  classical
  unfold extendedKernel doubleCosetIndicator₃
  by_cases h2 : (ι y).2 ∈ IwG'
  · simp only [h2, if_true, and_true]
  · simp only [h2, if_false, and_false]; simp

variable (hH : R.LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci) (hN : R.KernelActionNumeratorFormula 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci)
include hH hN

theorem rhoA_cls (t : Tp)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (g₀ : GL (Fin m) K)
    (hκ : ∀ y, extendedKernel 𝔇 m IwG' ι (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g₀) y =
      open Classical in if ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = y then 1 else 0) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci (doubleCosetIndicator₃ (iwahoriSubgroup L m) g₀) y = (𝔇.alg p (nv t) * 𝔇.utT p t) • y := by
  have hH' := hH
  obtain ⟨hI, hD, hρ, hnv, hinj, hCls, -⟩ := hH'
  have e : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g₀ x) =
      ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ 0 * doubleCosetIndicator₃ (iwahoriSubgroup L m) g₀ x := by
    intro x; unfold doubleCosetIndicator₃; split_ifs <;> simp
  have v : Vld 𝔇 L m IwG' ι Mo (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g₀) 0 := by
    intro y hy
    rw [hκ] at hy
    split_ifs at hy with h
    · obtain ⟨δ, -, rfl⟩ := h
      rw [pow_zero, one_mul]; exact (hρ δ).1
    · exact absurd rfl hy
  have r1 := hN hH _ (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ g₀) 0 _ (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ g₀) e 0 v y
  have r2 := opM_indicator_class 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv hinj hCls t hfin _ (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ g₀) hκ y
  simp only [r1, r2, pow_zero, mul_one, one_smul]

theorem rhoA_H0 (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (h : 𝔇.Tr p) (hh : h ∈ T.PrimeToPHeckeImage 𝔇 p)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f (h • y) = h • localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y := by
  obtain ⟨g, hg, rfl⟩ := hh
  obtain ⟨N, κ, k, gκ, e, v⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH f hf
  have r1 := fun z => hN hH f hf N κ gκ e k v z
  have r2 := opM_algebraMap_smul 𝔇 L m IwG' ι V Mo ρ hac p j κ k g hg y
  simp only [r1, r2]
  exact smul_comm _ _ _

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)

theorem kap_one (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (y : 𝔇.Gp) :
    extendedKernel 𝔇 m IwG' ι (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1) y =
      open Classical in if ∃ δ, 𝔇.cls δ = 1 ∧ 𝔇.emb δ = y then 1 else 0 := by
  classical
  rw [kapG_indK]
  have hiff : (∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, (ι y).1 = a * 1 * b ∧ (ι y).2 ∈ IwG') ↔
      ∃ δ, 𝔇.cls δ = 1 ∧ 𝔇.emb δ = y := by
    constructor
    · rintro ⟨a, ha, b, hb, e, h2⟩
      have hy : y ∈ 𝔇.IwG := by
        rw [memIw 𝔇 L m IwG' ι hI, e, mul_one]
        exact ⟨(iwahoriSubgroup L m).mul_mem ha hb, h2⟩
      exact 𝔇.iwahori_surjective y hy
    · rintro ⟨δ, hδ, rfl⟩
      have := (memIw 𝔇 L m IwG' ι hI _).1 (𝔇.iwahori_emb_mem δ hδ)
      exact ⟨_, this.1, 1, (iwahoriSubgroup L m).one_mem, by simp, this.2⟩
  by_cases h : ∃ δ, 𝔇.cls δ = 1 ∧ 𝔇.emb δ = y
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

theorem rhoE_apply (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p)
    (hl : ∀ (r : IwahoriHeckeAction.Ap A p) y, localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f
      (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • y) =
      IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionEnd 𝔇 L m IwG' ι V Mo ρ hac p j ci f y = localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y := by
  unfold localizedKernelActionEnd
  rw [dif_pos hl]
  rfl

theorem operator_comm_heckeOperator (hI : 𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG') (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite)
    (hρ : ∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') (hnv : nv 1 = 1)
    (hinj : Function.Injective 𝔇.emb)
    (hCls : ∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') (t' : Tp)
    (ht' : ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t' ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (κ : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) κ) (k : ℕ) (hv : Vld 𝔇 L m IwG' ι Mo κ k)
    (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k ((𝔇.alg p (nv t') * 𝔇.utT p t') • y) =
      (𝔇.alg p (nv t') * 𝔇.utT p t') • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k y := by
  have e : 𝔇.alg p (nv t') * 𝔇.utT p t' =
      algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n (nv t') * 𝔇.ut n t') := by
    rw [alg_eq, PatchedFunctor.utT, ← map_mul]; rfl
  rw [e]
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold opM
    rw [smul_mk', IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, smul_mk']
    congr 1
    exact Q.qCommHolds A Δ Tp U 𝔇 K Gp' L m IwG' ι V Mo ρ hac nv j hI hD hρ hnv hinj hCls t' ht' hfin κ hg k hv x

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  {K Gp' : Type} [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (m : ℕ) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (V : ProfiniteCoefficientModule A Δ) (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X)
  (hac : ∀ (g : Mo) i, ∀ x ∈ V.F i, ρ g x ∈ V.F i) (nv : Tp → A) (p j : ℕ) (c : A) (ci : 𝔇.Tr p)
  (hH : R.LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci) (hN : R.KernelActionNumeratorFormula 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci)
include hH hN

theorem localizedKernelAction_heckeOperator_smul (t' : Tp) (ht' : ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m)
    (hfin : {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t' ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite)
    (hd : ∃ N : ℕ, nv t' ∣ ((p : ℕ) : A) ^ N)
    (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f (𝔇.utT p t' • y) = 𝔇.utT p t' • localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y := by
  have hH' := hH
  obtain ⟨hI, hD, hρ, hnv, hinj, hCls, -⟩ := hH'
  obtain ⟨N, κ, k, gκ, e, v⟩ := nf_ex 𝔇 L m IwG' ι V Mo ρ nv p c ci hH f hf
  obtain ⟨M, d, hdM⟩ := hd
  have hwu : (𝔇.alg p d * invPrimeTr 𝔇 p ^ M) * 𝔇.alg p (nv t') = 1 := by
    have h1 : 𝔇.alg p (nv t') * 𝔇.alg p d = 𝔇.alg p ((p : ℕ) : A) ^ M := by rw [← map_mul, ← hdM, map_pow]
    have h2 : 𝔇.alg p ((p : ℕ) : A) ^ M * invPrimeTr 𝔇 p ^ M = 1 := by
      rw [← mul_pow, mul_comm, invPrimeTr_mul_alg, one_pow]
    calc (𝔇.alg p d * invPrimeTr 𝔇 p ^ M) * 𝔇.alg p (nv t')
        = 𝔇.alg p (nv t') * 𝔇.alg p d * invPrimeTr 𝔇 p ^ M := by ring
      _ = 1 := by rw [h1, h2]
  have hop : ∀ z, opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (𝔇.utT p t' • z) =
      𝔇.utT p t' • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k z := by
    intro z
    have h3 := operator_comm_heckeOperator 𝔇 L m IwG' ι V Mo ρ hac nv p j hI hD hρ hnv hinj hCls t' ht' hfin κ gκ k v z
    have h4 := opM_alg_smul 𝔇 L m IwG' ι V Mo ρ hac p j κ k (nv t') (𝔇.utT p t' • z)
    calc opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (𝔇.utT p t' • z)
        = ((𝔇.alg p d * invPrimeTr 𝔇 p ^ M) * 𝔇.alg p (nv t')) •
            opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k (𝔇.utT p t' • z) := by rw [hwu, one_smul]
      _ = (𝔇.alg p d * invPrimeTr 𝔇 p ^ M) •
            opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k ((𝔇.alg p (nv t') * 𝔇.utT p t') • z) := by
          rw [mul_smul (𝔇.alg p d * invPrimeTr 𝔇 p ^ M), ← h4, smul_smul (𝔇.alg p (nv t')) (𝔇.utT p t') z]
      _ = (𝔇.alg p d * invPrimeTr 𝔇 p ^ M) • (𝔇.alg p (nv t') * 𝔇.utT p t') •
            opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k z := by rw [h3]
      _ = 𝔇.utT p t' • opM 𝔇 L m IwG' ι V Mo ρ hac p j κ k z := by rw [smul_smul, ← mul_assoc, hwu, one_mul]
  have r1 := fun z => hN hH f hf N κ gκ e k v z
  simp only [r1, hop]
  exact smul_comm _ _ _

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem diag_int {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) :
    hasIntegralEntries₂ L m ((diagonalUnitGL m fun _ => L.ϖ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  intro a b
  simp only [diagonalUnitGL]
  by_cases h : a = b
  · subst h; simp [L.ϖ_mem]
  · simpa [h] using L.O.zero_mem

end FinitelySupportedKernelOperator

open FinitelySupportedKernelOperator in
theorem iwahoriHeckeRepresentation_holds : ChangeOfWeight.T.IwahoriHeckeRepresentation := by
  intro A Δ Tp _ _ _ U 𝔇 p m _ expT V Mo ρ nv K Gp' _ _ L IwG' ι j hI hq hdc hMo hρ hnv hnvd hc hac hinj hCls hfin
    hD hut
  let _ : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
  letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :=
    Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
  obtain ⟨c, N, hcN, hcz⟩ := hc
  have hzM : centralUniformizerElement 𝔇 L m ι ∈ Mo := hMo _ (by simp only [centralUniformizerElement, MulEquiv.apply_symm_apply]; exact diag_int L m)
    (by simp only [centralUniformizerElement, MulEquiv.apply_symm_apply]; exact IwG'.one_mem)
  have hzc : ∀ v, ρ ⟨_, hzM⟩ v = c • v := hcz ⟨_, hzM⟩ (by simp only [centralUniformizerElement, MulEquiv.apply_symm_apply])
  obtain ⟨d, hd⟩ := hcN
  have hu : IsUnit (𝔇.alg p c) := isUnit_of_mul_isUnit_left (y := 𝔇.alg p d)
    (by rw [← map_mul, ← hd, map_pow]; exact (IwahoriHeckeAction.alg_p_unit p 𝔇).pow N)
  set ci : 𝔇.Tr p := ((hu.unit⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p) with hci_def
  have hci : ci * 𝔇.alg p c = 1 := hu.val_inv_mul
  have hH : R.LocalizedKernelActionHypotheses 𝔇 L m IwG' ι V Mo ρ nv p c ci :=
    ⟨hI, hD, hρ, hnv, hinj, hCls, hMo, ⟨hzM, hzc⟩, hci, Q.qShiftExHolds, Q.qTorsHolds, Q.qNumHolds, Q.qLinApHolds,
      Q.qCommHolds⟩
  have hN := R.rNormHolds 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci
  have hL := R.rLinHolds 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH
  have rE : ∀ f y, localizedKernelActionEnd 𝔇 L m IwG' ι V Mo ρ hac p j ci f y = localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f y :=
    fun f y => rhoE_apply 𝔇 L m IwG' ι V Mo ρ hac p j ci f (hL f) y
  have hκd : ∀ e, Antitone e → ∀ y, extendedKernel 𝔇 m IwG' ι (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ e k)) y =
      open Classical in if ∃ δ, 𝔇.cls δ = expT e ∧ 𝔇.emb δ = y then 1 else 0 := by
    intro e he y
    classical
    rw [kapG_indK]
    by_cases h : ∃ δ, 𝔇.cls δ = expT e ∧ 𝔇.emb δ = y
    · rw [if_pos h, if_pos ((hdc e he y).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hdc e he y).2 h'))]
  let Rr : HeckeRingModule (iwahoriSubgroup L m) (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :=
    { rho := localizedKernelActionEnd 𝔇 L m IwG' ι V Mo ρ hac p j ci
      one := LinearMap.ext fun y => by
        rw [rE, rhoA_cls 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN 1 (hfin 1) 1 (kap_one 𝔇 L m IwG' ι hI) y,
          hnv, map_one, one_mul, hut]
        rfl
      add := fun f g hf hg => LinearMap.ext fun y =>
        (rE _ y).trans ((rhoA_add 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN f g hf hg y).trans
          (congrArg₂ (· + ·) (rE f y).symm (rE g y).symm))
      smul := fun r f hf => LinearMap.ext fun y =>
        (rE _ y).trans ((rhoA_smul 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN r f hf y).trans
          (congrArg (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • ·) (rE f y).symm))
      mul := fun f g hf hg => LinearMap.ext fun y =>
        (rE _ y).trans ((rhoA_convolution 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN f g hf hg y).trans
          ((congrArg (localizedKernelActionAddHom 𝔇 L m IwG' ι V Mo ρ hac p j ci f) (rE g y).symm).trans (rE f _).symm)) }
  refine ⟨Rr, fun e he x => ?_, fun f hf h hh x => ?_, fun t' ht' f hf x => ?_⟩
  · exact (rE _ x).trans
      (rhoA_cls 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN (expT e) (hfin _) _ (hκd e he) x)
  · exact (rE f (h • x)).trans ((rhoA_H0 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN f hf h hh x).trans
      (congrArg (h • ·) (rE f x).symm))
  · exact (rE f _).trans ((localizedKernelAction_heckeOperator_smul 𝔇 L m IwG' ι V Mo ρ hac nv p j c ci hH hN t' ht' (hfin t') (hnvd t') f hf x).trans
      (congrArg (𝔇.utT p t' • ·) (rE f x).symm))

end ChangeOfWeight

end
end
section

namespace ChangeOfWeight
theorem intertwinerRelations_holds : T.IntertwinerRelations := IndicatorCocharacter.raPkgOf rpDomHolds iwahoriHeckeRepresentation_holds IwahoriDoubleCosetFiniteness.iwahori_doubleCoset_finite_holds EichlerShimuraIwahori.ihTau
theorem adjacentRelabelling_holds : T.AdjacentRelabellingPlainFunctor := AdjacentRelabelling.adjacentRelabelling_of_intertwinerRelations intertwinerRelations_holds
theorem heckeU_ne_zero_holds : T.UNz := IndicatorCocharacter.uNzOf rpDomHolds iwahoriHeckeRepresentation_holds IwahoriDoubleCosetFiniteness.iwahori_doubleCoset_finite_holds EichlerShimuraIwahori.ihTau
end ChangeOfWeight
end
section

namespace ChangeOfWeight
theorem heckeOperatorMonomial_holds : T.HeckeOperatorMonomial₂ := EichlerShimuraIwahori.utMon heckeOperator_mul_holds locPExHolds doubleCoset_hypotheses_hold
theorem iwahoriLocalSetting_holds : EichlerShimuraIwahori.LocalSettingAtPlace.IwahoriLocalSetting := EichlerShimuraIwahori.raSet stdExtHolds locPExHolds doubleCoset_hypotheses_hold heckeOperator_mul_holds
theorem localDatum_statement_holds : T.AdjacentSwapsPreserveGood := EichlerShimuraIwahori.refinementSwap_of_adjacentRelabelling adjacentRelabelling_holds iwahoriLocalSetting_holds heckeOperatorMonomial_holds anchored_killing_holds
theorem heckeU_ne_zero_concrete_holds : T.UValuesNonzeroAtSupport := EichlerShimuraIwahori.unzC_of_anchoredAnnihilation heckeU_ne_zero_holds iwahoriLocalSetting_holds heckeOperatorMonomial_holds anchored_killing_holds
end ChangeOfWeight
end
