import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TorusGenerators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.UProductsTraceRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalFactors
section

open scoped Classical NumberField BigOperators
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂ firstS)
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG ratioNormSpan piQ permElementPi diamondElementPi WQ)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriTraceMonomialOperators
variable {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m M : ℕ}
  {ϖ u : ∀ i, (Fv (w i))ˣ} {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T (GQ w m) N}

theorem permElementPi_piQ (σ : WQ q m) (i : Fin q) (S : Finset (Fin m)) :
    permElementPi (w := w) σ * piQ ϖ i S = piQ ϖ i (S.map (σ i).toEmbedding) * permElementPi σ := by
  funext i'
  simp only [Pi.mul_apply, piQ, permElementPi]
  by_cases h : i' = i
  · subst h
    simp only [Pi.mulSingle_eq_same]
    exact NormFunctor.DiagonalPermutationIdentities.prm_mul_diS _ _ _
  · simp only [Pi.mulSingle_eq_of_ne h, mul_one, one_mul]

theorem diag_pow {g : GQ w m} (hg : NormFunctor.DiagonalPermutationIdentities.IsDiagonalPi g) (k : ℕ) : NormFunctor.DiagonalPermutationIdentities.IsDiagonalPi (g ^ k) := by
  induction k with
  | zero =>
    intro i
    exact ⟨fun _ => 1, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul hg

theorem nz_self {𝒢 : Type} [Group 𝒢] {I : Subgroup 𝒢} {d : 𝒢} (hd : d ∈ I) : NormFunctor.HeckeCompositionNormalizer.NormalisesSubgroup I d :=
  ⟨fun v hv => I.mul_mem (I.mul_mem (I.inv_mem hd) hv) hd, fun v hv => I.mul_mem (I.mul_mem hd hv) (I.inv_mem hd)⟩

theorem sum_perm {V : Type} [AddCommMonoid V] (e : Equiv.Perm (Fin m)) (k : ℕ) (f : Finset (Fin m) → V) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f (S.map e.toEmbedding) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f S := by
  refine Finset.sum_equiv (e.finsetCongr) (fun S => ?_) (fun S _ => ?_)
  · simp [Finset.mem_powersetCard, Equiv.finsetCongr_apply, Finset.card_map]
  · simp [Equiv.finsetCongr_apply]

section tr
variable (hT : ∀ i, NormFunctor.TaylorWilesLocalData₂ M (ϖ i) (u i)) (hm : 0 < m)
include hT hm

theorem fixK₁ (J J' : Subgroup (GQ w m)) (hJ : J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _))
    (hJ' : J' ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _)) (g : GQ w m) {x : N} (hx : x ∈ fixedVectors₂ ρ J') :
    hkG ρ J J' g x ∈ fixedVectors₂ ρ J :=
  ((NormFunctor.C.hExactM F q w m M ϖ u T N ρ hT hm).1 J hJ J' hJ' g).2 x hx

theorem tr_nrm (hM : (M : T) = 0) {z : N} (hz : z ∈ ratioNormSpan ρ (IwahoriPowerSubgroupPi w m M) M (diamondElementPi u)) :
    hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 z = 0 := by
  have hE := NormFunctor.C.hExactM F q w m M ϖ u T N ρ hT hm
  have hL := NormFunctor.hLevel_holds F q w m M ϖ u T N ρ hT hm
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, l', y, hy, rfl⟩ := hz
    have hty : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 y ∈ fixedVectors₂ ρ (IwQ w m) := fixK₁ hT hm _ _ (by simp) (by simp) 1 hy
    have key : ∀ i : ℕ, hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (ρ ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) y) =
        hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 y := by
      intro i
      have hgI : (diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i ∈ IwQ w m :=
        (IwQ w m).pow_mem ((IwQ w m).mul_mem (hE.2.1 l).2 ((IwQ w m).inv_mem (hE.2.1 l').2)) i
      have hgD : NormFunctor.DiagonalPermutationIdentities.IsDiagonalPi ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) :=
        diag_pow ((NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u l).mul (NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u l').inv) i
      have e1 : ρ ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) y = hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) y :=
        (NormFunctor.HeckeCompositionNormalizer.heckeOperator_eq_of_normalisesSubgroup ρ (NormFunctor.AntitoneHeckeRelation.iwahori_normalizes_powerSubgroup (M := M) hgI) hy).symm
      rw [e1, (hL.1 y hy).1 _ hgD.mon, NormFunctor.HeckeCompositionNormalizer.heckeOperator_eq_of_normalisesSubgroup ρ (nz_self hgI) hty, (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ ρ).1 hty _ hgI]
    rw [map_sum, Finset.sum_congr rfl fun i _ => key i, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul T, hM,
      zero_smul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem tr_many (hM : (M : T) = 0) (g g' : GQ w m) (hg : ∀ j, Mon (g j)) (hg' : ∀ j, Mon (g' j)) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)) :
    hkG ρ (IwQ w m) (IwQ w m) g (hkG ρ (IwQ w m) (IwQ w m) g' (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) =
      hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (g * g') x) := by
  have hL := NormFunctor.hLevel_holds F q w m M ϖ u T N ρ hT hm
  have h0 := tr_nrm hT hm hM (NormFunctor.hMany_holds F q w m M ϖ u T N ρ hT hm g g' hg hg' x hx)
  rw [map_sub, sub_eq_zero] at h0
  rw [← (hL.1 x hx).1 g' hg', ← (hL.1 _ (fixK₁ hT hm _ _ (by simp) (by simp) g' hx)).1 g hg, h0]

theorem iwahori_hecke_perm_swap (hM : (M : T) = 0) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)) (σ : WQ q m) (i : Fin q) (S : Finset (Fin m)) :
    hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i S) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) =
      hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i (S.map (σ i).toEmbedding))
        (hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) := by
  rw [tr_many hT hm hM _ _ (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi σ) (NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i S).mon hx, permElementPi_piQ,
    tr_many hT hm hM _ _ (NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i _).mon (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi σ) hx]
end tr

end IwahoriTraceMonomialOperators
end Classicality
end
end
section

open scoped Classical NumberField BigOperators
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂ firstS)
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG ratioNormSpan piQ permElementPi diamondElementPi WQ)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriTraceDiamondNorm
open IwahoriTraceMonomialOperators NormFunctor.IwahoriPowerInvariants
variable {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m M : ℕ}
  {ϖ u : ∀ i, (Fv (w i))ˣ} {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T (GQ w m) N}

theorem tr_pow (H : IwahoriLevelHypotheses ρ M ϖ u) (l l' : Fin q × Fin m) (i : ℕ) (x : IwahoriPowerFixed ρ M) :
    hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 ((((diamondOperator H l * diamondOperator H l' ^ (M - 1)) ^ i) x : IwahoriPowerFixed ρ M) : N) =
      hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (x : N) := by
  rw [← rho_quot H l l' i x]
  have hgI : (diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i ∈ IwQ w m :=
    (IwQ w m).pow_mem ((IwQ w m).mul_mem (H.exact.2.1 l).2 ((IwQ w m).inv_mem (H.exact.2.1 l').2)) i
  have hgD : NormFunctor.DiagonalPermutationIdentities.IsDiagonalPi ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) :=
    diag_pow ((NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u l).mul (NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u l').inv) i
  have hty : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (x : N) ∈ fixedVectors₂ ρ (IwQ w m) := hk_mem H _ _ (by simp) (by simp) 1 x x.2
  have e1 : ρ ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) (x : N) =
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) (x : N) :=
    (NormFunctor.HeckeCompositionNormalizer.heckeOperator_eq_of_normalisesSubgroup ρ (NormFunctor.AntitoneHeckeRelation.iwahori_normalizes_powerSubgroup (M := M) hgI) x.2).symm
  rw [e1, (H.level.1 x x.2).1 _ hgD.mon, NormFunctor.HeckeCompositionNormalizer.heckeOperator_eq_of_normalisesSubgroup ρ (nz_self hgI) hty, (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ ρ).1 hty _ hgI]

theorem iwahori_trace_diamondNorm_eq_zero (H : IwahoriLevelHypotheses ρ M ϖ u) (l l' : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) :
    hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 ((diamondNormOperator H l l' x : IwahoriPowerFixed ρ M) : N) = 0 := by
  simp only [diamondNormOperator, LinearMap.sum_apply, Submodule.coe_sum, map_sum]
  rw [Finset.sum_congr rfl fun i _ => tr_pow H l l' i x, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul T, H.zero, zero_smul]

theorem iwahori_trace_eq_zero_of_mem_nrmV (H : IwahoriLevelHypotheses ρ M ϖ u) : ∀ v ∈ diamondNormRange H, hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (v : N) = 0 := by
  have hle : diamondNormRange H ≤ LinearMap.ker ((hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1).comp (IwahoriPowerFixed ρ M).subtype) := by
    refine iSup_le fun l => iSup_le fun l' => ?_
    rintro _ ⟨x, rfl⟩
    exact iwahori_trace_diamondNorm_eq_zero H l l' x
  exact fun v hv => hle hv

theorem maximalCompact_trace_eq_zero_of_mem_norm (H : IwahoriLevelHypotheses ρ M ϖ u) : ∀ v ∈ diamondNormRange H, hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 (v : N) = 0 := by
  intro v hv
  rw [(H.level.1 v v.2).2, iwahori_trace_eq_zero_of_mem_nrmV H v hv]
  simp
end IwahoriTraceDiamondNorm
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ fixedVectors₂ hkG piQ)
open scoped Classical

noncomputable section
namespace Classicality
namespace PrefixIndexProducts
open ConjugatePlaceHeckeData

theorem firstS_succ {m : ℕ} (a : Fin m) : TameTaylorWilesSystems.firstS m (a.val + 1) = insert a (TameTaylorWilesSystems.firstS m a.val) := by
  ext b; simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

theorem firstS_zero (m : ℕ) : TameTaylorWilesSystems.firstS m 0 = ∅ := by
  ext b; simp [TameTaylorWilesSystems.firstS]

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {A : Type} [CommRing A] {J : Ideal A} {𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬₂.R J)}
  {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X)} (hC : IsC 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) 𝒞 e)
  {n : ℕ} {X : ModuleCat.{0} A}

theorem norm_c (hz : ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0) (i : Fin q) :
    (Ideal.absNorm (wc Λ₂ n i).asIdeal : A ⧸ J ^ Λ₂.κ n) = 1 := by
  obtain ⟨b, hb⟩ := (Λ₂.tw n (Fin.natAdd q i)).dvd
  have hne : Ideal.absNorm (wc Λ₂ n i).asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (wc Λ₂ n i).ne_bot
  have e : Ideal.absNorm (wc Λ₂ n i).asIdeal = l ^ n * b + 1 := by simp only [wc] at hne ⊢; omega
  rw [e, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add, Nat.cast_one]

theorem hyp (hm : 0 < m) (hl : 0 < l) (hz : ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0) :
    NormFunctor.IwahoriPowerInvariants.IwahoriLevelHypotheses (conjugatePlacesFunctionRep 𝒬₂ J n X) (l ^ n) (pc Λ₂ n) (uc Λ₂ n) :=
  ⟨NormFunctor.hMany_holds _ q _ m _ _ _ _ _ _ (fun i => Λ₂.tw n (Fin.natAdd q i)) hm,
    NormFunctor.C.hExactM _ q _ m _ _ _ _ _ _ (fun i => Λ₂.tw n (Fin.natAdd q i)) hm,
    NormFunctor.hLevel_holds _ q _ m _ _ _ _ _ _ (fun i => Λ₂.tw n (Fin.natAdd q i)) hm, hz, pow_pos hl n, norm_c hz⟩

def fC (y : ((𝒞.F n).obj X).V) : NormFunctor.IwahoriPowerInvariants.IwahoriPowerFixed (conjugatePlacesFunctionRep 𝒬₂ J n X) (l ^ n) :=
  ⟨⟨e n X y, NormFunctor.DoubleCosetFunctionSum.e_K0 hC n X y⟩, fix_res (Λ₂ := Λ₂) (n := n) (𝒬₂ := 𝒬₂) (J := J) (X := X)
    (H := fun a => NormFunctor.IwahoriPowerSubgroup (Λ₂.w n a) m (l ^ n)) (NormFunctor.DoubleCosetFunctionSum.e_fix hC n X y)⟩

def uu (i : Fin q) (j : ℕ) : (𝒬₂.R J n)ˣ := ∏ b ∈ TameTaylorWilesSystems.firstS m j, 𝒬₂.t J n (Fin.natAdd q i, b)
end

section gen
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T (GQ w m) N} {M : ℕ}
  {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (H : NormFunctor.IwahoriPowerInvariants.IwahoriLevelHypotheses ρ M ϖ u)
theorem phi_insert_diamondLaurent_unit (i : Fin q) (a : Fin m) (S : Finset (Fin m)) (ha : a ∉ S) (v : NormFunctor.IwahoriPowerInvariants.IwahoriPowerFixed ρ M) :
    NormFunctor.UnitOperatorAction.diamondLaurentAction H (∏ k ∈ insert a S, ((NormFunctor.DiamondLaurentRing.tUnit (i, k) : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)) v =
      (NormFunctor.UnitOperatorAction.tEnd H (i, a)).val (NormFunctor.UnitOperatorAction.diamondLaurentAction H (∏ k ∈ S, ((NormFunctor.DiamondLaurentRing.tUnit (i, k) : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) :
        NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)) v) := by
  rw [Finset.prod_insert ha, map_mul, Module.End.mul_apply, NormFunctor.UnitOperatorAction.phi_t]
theorem phi_empty (i : Fin q) (v : NormFunctor.IwahoriPowerInvariants.IwahoriPowerFixed ρ M) :
    NormFunctor.UnitOperatorAction.diamondLaurentAction H (∏ k ∈ (∅ : Finset (Fin m)), ((NormFunctor.DiamondLaurentRing.tUnit (i, k) : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) :
      NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)) v = v := by
  rw [Finset.prod_empty, map_one, Module.End.one_apply]
end gen

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {A : Type} [CommRing A] {J : Ideal A} {𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬₂.R J)}
  {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X)} (hC : IsC 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) 𝒞 e)
  {n : ℕ} {X : ModuleCat.{0} A} (hU : UOperatorIsDoubleCoset) (hm : 0 < m) (hl : 0 < l) (hz : ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0)
include hU

theorem fC_uu_smul (i : Fin q) (j : ℕ) (hj : j ≤ m) (y : ((𝒞.F n).obj X).V) :
    fC hC (((uu i j : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) • y) = (NormFunctor.UnitOperatorAction.uUnit (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz) i j).val (fC hC y) := by
  rcases j with _ | a
  · simp only [uu, firstS_zero, Finset.prod_empty, Units.val_one, one_smul]
    rw [NormFunctor.UnitOperatorAction.uUnit_val, firstS_zero, NormFunctor.DiagonalPermutationIdentities.uniformizerElement_empty, NormFunctor.IwahoriPowerInvariants.op_one]; rfl
  · apply Subtype.ext; apply Subtype.ext; funext z
    have := hU L m l q U Λ₂ 𝒬₂ A J 𝒞 e hC hm n X i ⟨a, by omega⟩ y z
    simp only [uu, Units.coe_prod]
    rw [NormFunctor.UnitOperatorAction.uUnit_val]
    exact this

theorem fC_uu_inv_smul (i : Fin q) (j : ℕ) (hj : j ≤ m) (y : ((𝒞.F n).obj X).V) :
    fC hC ((((uu i j)⁻¹ : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) • y) =
      ((NormFunctor.UnitOperatorAction.uUnit (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz) i j)⁻¹).val (fC hC y) := by
  have h := fC_uu_smul hC hU hm hl hz i j hj ((((uu i j)⁻¹ : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) • y)
  rw [← mul_smul, Units.mul_inv, one_smul] at h
  rw [h, ← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]

theorem fC_t_smul (i : Fin q) (a : Fin m) (y : ((𝒞.F n).obj X).V) :
    fC hC (((𝒬₂.t J n (Fin.natAdd q i, a) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n) • y) =
      (NormFunctor.UnitOperatorAction.tEnd (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz) (i, a)).val (fC hC y) := by
  have hu : 𝒬₂.t J n (Fin.natAdd q i, a) = uu i (a.val + 1) * (uu i a.val)⁻¹ := by
    rw [uu, uu, firstS_succ, Finset.prod_insert (by simp [TameTaylorWilesSystems.firstS]), mul_inv_cancel_right]
  rw [hu, Units.val_mul, mul_smul, fC_uu_smul hC hU hm hl hz i (a.val + 1) (by omega), fC_uu_inv_smul hC hU hm hl hz i a.val (by omega)]
  simp only [NormFunctor.UnitOperatorAction.tEnd, Units.val_mul, Module.End.mul_apply]
end

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {A : Type} [CommRing A] {J : Ideal A} {𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬₂.R J)}
  {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X)} (hC : IsC 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) 𝒞 e)
  {n : ℕ} {X : ModuleCat.{0} A} (hU : UOperatorIsDoubleCoset) (hm : 0 < m) (hl : 0 < l) (hz : ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0)
include hU

theorem fC_prod_t_smul (i : Fin q) (S : Finset (Fin m)) (y : ((𝒞.F n).obj X).V) :
    fC hC ((∏ b ∈ S, ((𝒬₂.t J n (Fin.natAdd q i, b) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n)) • y) =
      NormFunctor.UnitOperatorAction.diamondLaurentAction (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz)
        (∏ k ∈ S, ((NormFunctor.DiamondLaurentRing.tUnit (i, k) : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (A ⧸ J ^ Λ₂.κ n) (Fin q × Fin m) (l ^ n))ˣ) :
          NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (A ⧸ J ^ Λ₂.κ n) (Fin q × Fin m) (l ^ n))) (fC hC y) := by
  induction S using Finset.induction_on generalizing y with
  | empty => rw [phi_empty, Finset.prod_empty, one_smul]
  | insert a S ha ih =>
    rw [phi_insert_diamondLaurent_unit _ i a S ha, Finset.prod_insert ha, mul_smul, fC_t_smul hC hU hm hl hz]
    exact congrArg _ (ih y)
end

theorem trT_of (hU : UOperatorIsDoubleCoset) : TrT := by
  intro L _ _ m l q U Λ₂ 𝒬₂ A _ J 𝒞 e hC hm hl n hz X i S x z
  have hP := fC_prod_t_smul hC hU hm hl hz i S x
  have hcong := NormFunctor.WeylOperatorCongruence.prod_cong (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz) i S (fC hC x)
  have h0 := IwahoriTraceDiamondNorm.maximalCompact_trace_eq_zero_of_mem_norm (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz) _ hcong
  rw [Submodule.coe_sub, map_sub, sub_eq_zero] at h0
  have e1 := congrArg Subtype.val hP
  have e2 : hkG (conjugatePlacesFunctionRep 𝒬₂ J n X) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (IwahoriPowerSubgroupPi (wc Λ₂ n) m (l ^ n)) (piQ (pc Λ₂ n) i S)
      ⟨e n X x, NormFunctor.DoubleCosetFunctionSum.e_K0 hC n X x⟩ = (NormFunctor.IwahoriPowerInvariants.iwahoriPowerHeckeOp (hyp (𝒬₂ := 𝒬₂) (X := X) hm hl hz) (piQ (pc Λ₂ n) i S) (fC hC x) :
        NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) := rfl
  have e3 : (⟨e n X ((∏ b ∈ S, ((𝒬₂.t J n (Fin.natAdd q i, b) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n)) • x), NormFunctor.DoubleCosetFunctionSum.e_K0 hC n X _⟩ :
      NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) =
      (fC hC ((∏ b ∈ S, ((𝒬₂.t J n (Fin.natAdd q i, b) : (𝒬₂.R J n)ˣ) : 𝒬₂.R J n)) • x) :
        NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬₂.D n) (AdelicGLBiSet L m) (A ⧸ J ^ Λ₂.κ n) (CoefficientReduction Λ₂ J n X)) := rfl
  rw [e3, e2, e1, h0]
end PrefixIndexProducts
end Classicality
end
end
section

open scoped Classical NumberField BigOperators
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂ firstS)
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG ratioNormSpan piQ permElementPi diamondElementPi WQ)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalTraceIdentityProof
open IwahoriTraceMonomialOperators

theorem key_loc : LocalTraceIdentities.KeyLoc := by
  intro F _ _ q w m M ϖ u T N _ _ _ ρ hT hm hM hN x hx i k hk
  have hL := NormFunctor.hLevel_holds F q w m M ϖ u T N ρ hT hm
  have htK : hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 x ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m) := fixK₁ hT hm _ _ (by simp) (by simp) 1 hx
  have e2 : ∀ S : Finset (Fin m), hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (piQ ϖ i S) x) =
      ∑ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i (S.map (σ i).toEmbedding))
        (hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) := by
    intro S
    rw [(hL.1 _ (fixK₁ hT hm _ _ (by simp) (by simp) (piQ ϖ i S) hx)).2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(hL.1 x hx).1 _ (NormFunctor.DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i S).mon, iwahori_hecke_perm_swap hT hm hM hx]
  rw [map_sum, Finset.sum_congr rfl fun S _ => e2 S, Finset.sum_comm,
    Finset.sum_congr rfl fun σ _ => sum_perm (σ i) k
      (fun S => hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i S) (hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x))),
    hL.2 hN _ htK i k hk, (hL.1 x hx).2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_sum]
end LocalTraceIdentityProof
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ConjugatePlaceLevelTrace
open T CoefficientCastHom BottomLevelComparison LocalTraceIdentities
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}

theorem mem_conjugateCompact_iff {n : ℕ} {a : GQ (Λ₂.w n) m} : a ∈ MaximalCompactAtConjugatePlaces Λ₂ m n ↔ a ∈ MaximalCompactAtQ (Λ₂.w n) m ∧ ∀ i, a (Fin.castAdd q i) = 1 := by
  unfold MaximalCompactAtConjugatePlaces
  rw [Subgroup.mem_inf, Subgroup.mem_pi]
  refine and_congr Iff.rfl ⟨fun h i => Subgroup.mem_bot.1 (h _ ⟨i, rfl⟩), ?_⟩
  rintro h _ ⟨i, rfl⟩
  exact Subgroup.mem_bot.2 (h i)

theorem one_mul_one {n : ℕ} {a b : GQ (Λ₂.w n) m} (ha : ∀ i, a (Fin.castAdd q i) = 1) (hb : ∀ i, b (Fin.castAdd q i) = 1) :
    ∀ i, (a * b) (Fin.castAdd q i) = 1 := fun i => by rw [Pi.mul_apply, ha, hb, one_mul]

theorem one_inv {n : ℕ} {a : GQ (Λ₂.w n) m} (ha : ∀ i, a (Fin.castAdd q i) = 1) : ∀ i, a⁻¹ (Fin.castAdd q i) = 1 :=
  fun i => by rw [Pi.inv_apply, ha, inv_one]

theorem rep_of {n : ℕ} {Y : Finset (GQ (Λ₂.w n) m)} (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) {k : GQ (Λ₂.w n) m}
    (hk : k ∈ MaximalCompactAtQ (Λ₂.w n) m) (h1 : ∀ i, k (Fin.castAdd q i) = 1) :
    ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := hY.2 k hk h1

theorem e_inv (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (X : ModuleCat.{0} A) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    {b : GQ (Λ₂.w n) m} (hb : b ∈ MaximalCompactAtQ (Λ₂.w n) m) (hb1 : b ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (g : GLa L m) :
    Pk₂.e n X x₂ (toZ (g * (𝒬₂.D n).j b)) = Pk₂.e n X x₂ (toZ g) := by
  have hk : ((𝒬₂.D n).j b)⁻¹ ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
    refine inv_mem (Subgroup.mem_inf.2 ⟨(𝒬₂.D n).jK b hb, ?_⟩)
    exact Subgroup.mem_comap.2 (by rw [(𝒬₂.D n).pj]; exact hb1)
  have e3 := (Pk₂.hC.rng n X (Pk₂.e n X x₂)).1 ⟨x₂, rfl⟩ _ hk (toZ g)
  rw [← inv_inv ((𝒬₂.D n).j b), smul_toZ, inv_inv] at e3
  exact e3

theorem traceFunction_mul_conjugateCompact (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (X : ModuleCat.{0} A) {Y : Finset (GQ (Λ₂.w n) m)}
    (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) (x₂ : ((Pk₂.𝒞.F n).obj X).V) {a : GQ (Λ₂.w n) m} (ha : a ∈ MaximalCompactAtConjugatePlaces Λ₂ m n) (g : GLa L m) :
    trF Pk₂ n X Y x₂ (g * (𝒬₂.D n).j a) = trF Pk₂ n X Y x₂ g := by
  obtain ⟨haK, ha1⟩ := mem_conjugateCompact_iff.1 ha
  have hex : ∀ y ∈ Y, ∃! y', y' ∈ Y ∧ y'⁻¹ * (a * y) ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := fun y hy =>
    rep_of hY (mul_mem haK (hY.1 y hy).1) (one_mul_one ha1 (hY.1 y hy).2)
  choose! φ hφ hu using hex
  unfold trF TraceMapCharacterisation.trZ
  simp only [smul_toZ]
  refine Finset.sum_nbij φ (fun y hy => (hφ y hy).1) ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ e
    have h1 := (hφ y₁ hy₁).2
    have h2 := (hφ y₂ hy₂).2
    rw [e] at h1
    have h3 : y₁⁻¹ * y₂ ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := by
      have := mul_mem (inv_mem h1) h2
      have e' : ((φ y₂)⁻¹ * (a * y₁))⁻¹ * ((φ y₂)⁻¹ * (a * y₂)) = y₁⁻¹ * y₂ := by group
      rwa [e'] at this
    exact (hY.2 y₂ (hY.1 y₂ hy₂).1 (hY.1 y₂ hy₂).2).unique ⟨hy₁, h3⟩ ⟨hy₂, by simp⟩
  · intro y' hy'
    obtain ⟨y, ⟨hy, hy2⟩, -⟩ := hY.2 (a⁻¹ * y') (mul_mem (inv_mem haK) (hY.1 y' hy').1) (one_mul_one (one_inv ha1) (hY.1 y' hy').2)
    refine ⟨y, hy, (hu y hy y' ⟨hy', ?_⟩).symm⟩
    have e' : y'⁻¹ * (a * y) = (y⁻¹ * (a⁻¹ * y'))⁻¹ := by group
    rw [e']; exact inv_mem hy2
  · intro y hy
    have hb := (hφ y hy).2
    have hbK : (φ y)⁻¹ * (a * y) ∈ MaximalCompactAtQ (Λ₂.w n) m :=
      mul_mem (inv_mem (hY.1 _ (hφ y hy).1).1) (mul_mem haK (hY.1 y hy).1)
    have e1 : g * (𝒬₂.D n).j a * (𝒬₂.D n).j y = g * (𝒬₂.D n).j (φ y) * (𝒬₂.D n).j ((φ y)⁻¹ * (a * y)) := by
      simp only [map_mul, map_inv]; group
    rw [e1, e_inv Pk₂ n X x₂ hbK hb]

theorem tr_bot {Jl : NormFunctor.LvJ L m} {ix ix₂} (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (hD : IsDbl Λ Λ₂)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (X : ModuleCat.{0} A) {Y : Finset (GQ (Λ₂.w n) m)}
    (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) (x₂ : ((Pk₂.𝒞.F n).obj X).V) :
    ∀ k ∈ (𝒬.D n).lev ⊥, ∀ g, trF Pk₂ n X Y x₂ (g * k) = trF Pk₂ n X Y x₂ g := by
  intro k hk g
  have hkK : k ∈ 𝒬₂.K := by rw [hG₂.K, ← hG.K]; exact (Subgroup.mem_inf.1 hk).1
  have ha : (𝒬₂.D n).p k ∈ MaximalCompactAtConjugatePlaces Λ₂ m n := by
    refine mem_conjugateCompact_iff.2 ⟨(𝒬₂.D n).pK k hkK, fun i => ?_⟩
    obtain ⟨e, -⟩ := hD.fst n i
    rw [hG₂.proj]
    rw [← e, ← hG.proj]
    exact congrFun (p_of_bot _ hk) i
  have hk2 : ((𝒬₂.D n).j ((𝒬₂.D n).p k))⁻¹ * k ∈ (𝒬₂.D n).lev ⊥ := by
    refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem ((𝒬₂.D n).jK _ (mem_conjugateCompact_iff.1 ha).1)) hkK, ?_⟩
    refine Subgroup.mem_comap.2 (Subgroup.mem_bot.2 ?_)
    rw [map_mul, map_inv, (𝒬₂.D n).pj, inv_mul_cancel]
  have e1 : g * k = g * (𝒬₂.D n).j ((𝒬₂.D n).p k) * (((𝒬₂.D n).j ((𝒬₂.D n).p k))⁻¹ * k) := by group
  rw [e1, inv2 Pk₂ n X Y x₂ _ hk2, traceFunction_mul_conjugateCompact Pk₂ n X hY x₂ ha]

end
end ConjugatePlaceLevelTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LocalComponentDiagonalElements
open T

theorem cmp_loc {L : Fld} [NumberField L] {m : ℕ} (w : AdelicSymplecticBasics.Pl L) (x : GL (Fin m) (AdelicSymplecticBasics.Fv L w)) :
    localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {L : Fld} [NumberField L] {m : ℕ} {w w' : AdelicSymplecticBasics.Pl L} (h : w' ≠ w) (x : GL (Fin m) (AdelicSymplecticBasics.Fv L w)) :
    localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem adelicGL_ext {L : Fld} [NumberField L] {m : ℕ} {x y : GLa L m} (h : ∀ w, localComponentGL w x = localComponentGL w y) : x = y :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => by
    have := congrArg (fun g : GL (Fin m) (AdelicSymplecticBasics.Fv L w) => g.val a b) (h w)
    exact this)

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l q U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)}

theorem j_single {Jl : LvJ L m} {ix₂} (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (a : Fin q) (x : TameTaylorWilesSystems.Gv (Λ₂.w n a) m) :
    (𝒬₂.D n).j (Pi.mulSingle a x) = localToAdelicGL (Λ₂.w n a) x := by
  refine adelicGL_ext fun w' => ?_
  by_cases hw : ∃ b, w' = Λ₂.w n b
  · obtain ⟨b, rfl⟩ := hw
    rw [← hG₂.proj, (𝒬₂.D n).pj]
    by_cases hb : b = a
    · subst hb
      rw [Pi.mulSingle_eq_same, cmp_loc]
    · rw [Pi.mulSingle_eq_of_ne hb, cmp_loc_ne fun e => hb (hG₂.inj n e)]
  · simp only [not_exists] at hw
    rw [hG₂.emb n _ w' fun i => hw i, cmp_loc_ne (hw a)]
end
section uni
variable {L : Fld} [NumberField L] {m : ℕ}

theorem norm_ratio {v : HeightOneSpectrum (𝓞 L)} (π : (AdelicSymplecticBasics.Fv L v)ˣ) (hπ : TameTaylorWilesSystems.Unif π) :
    ‖(((SymplecticTransfer.unif v)⁻¹ * π : (AdelicSymplecticBasics.Fv L v)ˣ) : AdelicSymplecticBasics.Fv L v)‖ = 1 := by
  have h1 : ‖(π : AdelicSymplecticBasics.Fv L v)‖ = SymplecticTransfer.qv v ^ (-1 : ℤ) := SymplecticTransfer.norm_of_val v hπ
  rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, h1, zpow_neg_one, inv_inv]
  exact mul_inv_cancel₀ (ne_of_gt (SymplecticTransfer.residueCard_pos₃ v))

theorem integralMatrix_diagonal {v : HeightOneSpectrum (𝓞 L)} (d : Fin m → AdelicSymplecticBasics.Fv L v) (hd : ∀ i, ‖d i‖ ≤ 1) :
    SymplecticTransfer.IsIntegralMatrix₃ v (Matrix.diagonal d) := fun r s => by
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact hd r
  · simp

theorem heckeDiagonal_inv_val {v : HeightOneSpectrum (𝓞 L)} (k : ℕ) :
    ((UnitaryTraceFormula.tk v m k)⁻¹ : GL (Fin m) (AdelicSymplecticBasics.Fv L v)).val =
      Matrix.diagonal fun i : Fin m => (((SymplecticTransfer.unif v) ^ (if (i : ℕ) < k then (1 : ℤ) else 0))⁻¹ : (AdelicSymplecticBasics.Fv L v)ˣ).val := rfl

theorem tk_val_eq_diagonal {v : HeightOneSpectrum (𝓞 L)} (k : ℕ) :
    (UnitaryTraceFormula.tk v m k : GL (Fin m) (AdelicSymplecticBasics.Fv L v)).val =
      Matrix.diagonal fun i : Fin m => (((SymplecticTransfer.unif v) ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) : (AdelicSymplecticBasics.Fv L v)ˣ).val := rfl

theorem diagonalPowerOnSet_inv_val {v : HeightOneSpectrum (𝓞 L)} (π : (AdelicSymplecticBasics.Fv L v)ˣ) (S : Finset (Fin m)) :
    ((TameTaylorWilesSystems.diagonalPowerOnSet (v := v) π S : GL (Fin m) (AdelicSymplecticBasics.Fv L v))⁻¹).val =
      Matrix.diagonal fun i : Fin m => ((π ^ (-(if i ∈ S then (1 : ℤ) else 0)) : (AdelicSymplecticBasics.Fv L v)ˣ) : AdelicSymplecticBasics.Fv L v) := rfl

theorem tk_inv_mul_diS_mem {v : HeightOneSpectrum (𝓞 L)} (π : (AdelicSymplecticBasics.Fv L v)ˣ) (hπ : TameTaylorWilesSystems.Unif π) (k : ℕ) :
    (UnitaryTraceFormula.tk v m k)⁻¹ * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) π (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := by
  have hr := norm_ratio π hπ
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  constructor
  · rw [Units.val_mul, heckeDiagonal_inv_val, TameTaylorWilesSystems.diagonalPowerOnSet, NormFunctor.DiagonalPermutationIdentities.diagonalElement_val, Matrix.diagonal_mul_diagonal]
    refine integralMatrix_diagonal _ fun i => ?_
    by_cases hi : (i : ℕ) < k
    · have : i ∈ TameTaylorWilesSystems.firstS m k := by simp [TameTaylorWilesSystems.firstS, hi]
      simp only [hi, this, if_true, zpow_one]
      rw [← Units.val_mul]; exact hr.le
    · have : i ∉ TameTaylorWilesSystems.firstS m k := by simp [TameTaylorWilesSystems.firstS, hi]
      simp [hi, this]
  · rw [mul_inv_rev, inv_inv, Units.val_mul, tk_val_eq_diagonal, diagonalPowerOnSet_inv_val, Matrix.diagonal_mul_diagonal]
    refine integralMatrix_diagonal _ fun i => ?_
    by_cases hi : (i : ℕ) < k
    · have : i ∈ TameTaylorWilesSystems.firstS m k := by simp [TameTaylorWilesSystems.firstS, hi]
      simp only [hi, this, if_true, zpow_one, zpow_neg]
      have e : (((π⁻¹ : (AdelicSymplecticBasics.Fv L v)ˣ) : AdelicSymplecticBasics.Fv L v) * ((SymplecticTransfer.unif v : (AdelicSymplecticBasics.Fv L v)ˣ) : AdelicSymplecticBasics.Fv L v)) =
          (((SymplecticTransfer.unif v)⁻¹ * π : (AdelicSymplecticBasics.Fv L v)ˣ)⁻¹ : (AdelicSymplecticBasics.Fv L v)ˣ) := by
        rw [mul_inv_rev, inv_inv, Units.val_mul]
      rw [e, Units.val_inv_eq_inv_val, norm_inv, hr, inv_one]
    · have : i ∉ TameTaylorWilesSystems.firstS m k := by simp [TameTaylorWilesSystems.firstS, hi]
      simp [hi, this]
end uni

end LocalComponentDiagonalElements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL)
open NormFunctor (LvJ MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData piQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ConjugatePlaceLevelQuotient
open T LocalTraceIdentities ConjugatePlaceLevelTrace

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}

theorem cast_ne (b i : Fin q) : Fin.castAdd q b ≠ Fin.natAdd q i := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem maximalCompact_eq_integralGL₂ {v : HeightOneSpectrum (𝓞 L)} : TameTaylorWilesSystems.Kx v m = SymplecticTransfer.IntegralGLSubgroup v (Fin m) := TameTaylorWilesSystems.UnitaryDatumConstruction₂.maximalCompact_eq₂

theorem mulSingle_mem_conjugateCompact (n : ℕ) (i : Fin q) {κ : TameTaylorWilesSystems.Gv (Λ₂.w n (Fin.natAdd q i)) m} (hκ : κ ∈ TameTaylorWilesSystems.Kx (Λ₂.w n (Fin.natAdd q i)) m) :
    Pi.mulSingle (Fin.natAdd q i) κ ∈ MaximalCompactAtConjugatePlaces Λ₂ m n := by
  refine mem_conjugateCompact_iff.2 ⟨(Subgroup.mem_pi _).2 fun b _ => ?_, fun b => by rw [Pi.mulSingle_eq_of_ne (cast_ne b i)]⟩
  by_cases hb : b = Fin.natAdd q i
  · subst hb; simpa using hκ
  · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _

theorem uniformizerDiagonal_apply_of_ne (n : ℕ) (i : Fin q) (S : Finset (Fin m)) {b : Fin (q + q)} (hb : b ≠ Fin.natAdd q i) :
    piQ (Λ₂.π n) (Fin.natAdd q i) S b = 1 := Pi.mulSingle_eq_of_ne hb _

theorem comp_of {n : ℕ} {i : Fin q} {S : Finset (Fin m)} {z : GQ (Λ₂.w n) m}
    (hz : ∃ c ∈ MaximalCompactAtConjugatePlaces Λ₂ m n, ∃ c' ∈ MaximalCompactAtConjugatePlaces Λ₂ m n, z = c * piQ (Λ₂.π n) (Fin.natAdd q i) S * c') :
    (∀ b, b ≠ Fin.natAdd q i → z b ∈ TameTaylorWilesSystems.Kx (Λ₂.w n b) m) ∧ ∀ b, z (Fin.castAdd q b) = 1 := by
  obtain ⟨c, hc, c', hc', rfl⟩ := hz
  obtain ⟨hcK, hc1⟩ := mem_conjugateCompact_iff.1 hc
  obtain ⟨hcK', hc1'⟩ := mem_conjugateCompact_iff.1 hc'
  refine ⟨fun b hb => ?_, fun b => ?_⟩
  · simp only [Pi.mul_apply, uniformizerDiagonal_apply_of_ne n i S hb, mul_one]
    exact mul_mem ((Subgroup.mem_pi _).1 hcK b (Set.mem_univ _)) ((Subgroup.mem_pi _).1 hcK' b (Set.mem_univ _))
  · simp only [Pi.mul_apply, uniformizerDiagonal_apply_of_ne n i S (cast_ne b i), hc1, hc1', mul_one]

theorem inv_mul_mem_conjugateCompact {n : ℕ} {i : Fin q} {z z' : GQ (Λ₂.w n) m}
    (h : ∀ b, b ≠ Fin.natAdd q i → z b ∈ TameTaylorWilesSystems.Kx (Λ₂.w n b) m) (h1 : ∀ b, z (Fin.castAdd q b) = 1)
    (h' : ∀ b, b ≠ Fin.natAdd q i → z' b ∈ TameTaylorWilesSystems.Kx (Λ₂.w n b) m) (h1' : ∀ b, z' (Fin.castAdd q b) = 1)
    (ha : (z (Fin.natAdd q i))⁻¹ * z' (Fin.natAdd q i) ∈ TameTaylorWilesSystems.Kx (Λ₂.w n (Fin.natAdd q i)) m) : z⁻¹ * z' ∈ MaximalCompactAtConjugatePlaces Λ₂ m n := by
  refine mem_conjugateCompact_iff.2 ⟨(Subgroup.mem_pi _).2 fun b _ => ?_, fun b => ?_⟩
  · by_cases hb : b = Fin.natAdd q i
    · subst hb; exact ha
    · exact mul_mem (inv_mem (h b hb)) (h' b hb)
  · simp only [Pi.mul_apply, Pi.inv_apply, h1, h1', inv_one, mul_one]
end
end ConjugatePlaceLevelQuotient
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL localComponentGL)
open NormFunctor (LvJ MaximalCompactAtQ IwahoriPowerSubgroupPi GQ HyperspecialFactorData piQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ConjugatePlaceHeckeSum
open T LocalTraceIdentities ConjugatePlaceLevelTrace LocalComponentDiagonalElements ConjugatePlaceLevelQuotient

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)}

theorem dbl_sum {Jl : LvJ L m} {ix₂} (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) (i : Fin q) (k : ℕ) {V : Type} [AddCommGroup V]
    (F : GLa L m → V) (hF : ∀ c ∈ MaximalCompactAtConjugatePlaces Λ₂ m n, ∀ g, F (g * (𝒬₂.D n).j c) = F g) {Xm : Multiset (GLa L m)}
    (hX : (𝒬₂.D n).IsDoubleCosetList (MaximalCompactAtConjugatePlaces Λ₂ m n) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS m k)) Xm) (g : GLa L m) :
    ArithmeticGroupCohomology.transl V (ArithmeticGroupCohomology.dbl ℤ (localToAdelicGL (Λ₂.w n (Fin.natAdd q i))) (SymplecticTransfer.IntegralGLSubgroup (Λ₂.w n (Fin.natAdd q i)) (Fin m))
      (UnitaryTraceFormula.tk (Λ₂.w n (Fin.natAdd q i)) m k)) F g = (Xm.map fun x => F (g * x)).sum := by
  obtain ⟨Zs, rfl, hZ1, hZ2⟩ := hX
  set a := Fin.natAdd q i with ha
  set v := Λ₂.w n a with hv
  have hu : (UnitaryTraceFormula.tk v m k)⁻¹ * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) (Λ₂.π n a) (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) ∈
      SymplecticTransfer.IntegralGLSubgroup v (Fin m) := tk_inv_mul_diS_mem _ (Λ₂.tw n a).unif k
  have hG1 : ∀ (y : GL (Fin m) (AdelicSymplecticBasics.Fv L v)), ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m),
      F (g * localToAdelicGL v (y * κ)) = F (g * localToAdelicGL v y) := by
    intro y κ hκ
    rw [map_mul, ← mul_assoc, ← j_single hG₂ n a κ]
    have hκ' : κ ∈ TameTaylorWilesSystems.Kx v m := by rw [maximalCompact_eq_integralGL₂]; exact hκ
    exact hF _ (mulSingle_mem_conjugateCompact (Λ₂ := Λ₂) n i hκ') _
  have hG2 : ∀ z ∈ Zs, F (g * (𝒬₂.D n).j z) = F (g * localToAdelicGL v (z a)) := by
    intro z hz
    obtain ⟨hb, h1⟩ := comp_of (hZ1 z hz)
    have hr : (Pi.mulSingle a (z a))⁻¹ * z ∈ MaximalCompactAtConjugatePlaces Λ₂ m n :=
      inv_mul_mem_conjugateCompact (z := Pi.mulSingle a (z a)) (z' := z) (fun b hb' => by rw [Pi.mulSingle_eq_of_ne hb']; exact one_mem _)
        (fun b => by rw [Pi.mulSingle_eq_of_ne (cast_ne b i)]) hb h1
        (by rw [Pi.mulSingle_eq_same, inv_mul_cancel]; exact one_mem _)
    have e : Pi.mulSingle a (z a) * ((Pi.mulSingle a (z a))⁻¹ * z) = z := by group
    have := hF _ hr (g * (𝒬₂.D n).j (Pi.mulSingle a (z a)))
    rw [mul_assoc, ← map_mul, e, j_single hG₂ n a] at this
    exact this
  have hca : ∀ c ∈ MaximalCompactAtConjugatePlaces Λ₂ m n, (c a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := fun c hc => by
    rw [← maximalCompact_eq_integralGL₂]; exact (Subgroup.mem_pi _).1 (mem_conjugateCompact_iff.1 hc).1 a (Set.mem_univ _)
  have hpa : ∀ c c' : GQ (Λ₂.w n) m, (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k) * c') a =
      c a * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) (Λ₂.π n a) (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) * c' a := fun c c' => by
    simp only [Pi.mul_apply, piQ, Pi.mulSingle_eq_same]
  have hmem : ∀ z ∈ Zs, ((z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) ∈
      MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) ((UnitaryTraceFormula.tk v m k : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) := by
    intro z hz
    obtain ⟨c, hc, c', hc', e⟩ := hZ1 z hz
    refine MulAction.mem_orbit_iff.2 ⟨⟨c a, hca c hc⟩, ?_⟩
    change (((c a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) * UnitaryTraceFormula.tk v m k : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) :
      GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) = _
    rw [QuotientGroup.eq, e, hpa]
    have e2 : ((c a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) * UnitaryTraceFormula.tk v m k)⁻¹ *
        ((c a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) (Λ₂.π n a) (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) * c' a) =
        ((UnitaryTraceFormula.tk v m k)⁻¹ * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) (Λ₂.π n a) (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v))) * c' a := by group
    rw [e2]; exact mul_mem hu (hca c' hc')
  have hsurj : ∀ o ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m))
      ((UnitaryTraceFormula.tk v m k : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)),
      ∃ z ∈ Zs, ((z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) = o := by
    intro o ho
    obtain ⟨⟨κ, hκ⟩, rfl⟩ := MulAction.mem_orbit_iff.1 ho
    have hκ' : κ ∈ TameTaylorWilesSystems.Kx v m := by rw [maximalCompact_eq_integralGL₂]; exact hκ
    obtain ⟨z, ⟨hz, hz2⟩, -⟩ := hZ2 _ (mulSingle_mem_conjugateCompact (Λ₂ := Λ₂) n i hκ')
    refine ⟨z, hz, ?_⟩
    change _ = ((κ * UnitaryTraceFormula.tk v m k : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))
    rw [QuotientGroup.eq]
    have h3 := hca _ hz2
    simp only [Pi.mul_apply, Pi.inv_apply, piQ, Pi.mulSingle_eq_same] at h3
    have hc_a : (Pi.mulSingle (Fin.natAdd q i) κ : GQ (Λ₂.w n) m) a = κ := Pi.mulSingle_eq_same _ _
    rw [hc_a] at h3
    have e2 : ((z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)))⁻¹ * (κ * UnitaryTraceFormula.tk v m k) =
        ((z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v))⁻¹ * (κ * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) (Λ₂.π n a) (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v)))) *
          ((UnitaryTraceFormula.tk v m k)⁻¹ * (TameTaylorWilesSystems.diagonalPowerOnSet (v := v) (Λ₂.π n a) (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (AdelicSymplecticBasics.Fv L v)))⁻¹ := by group
    rw [e2]; exact mul_mem h3 (inv_mem hu)
  have hinj : ∀ z₁ ∈ Zs, ∀ z₂ ∈ Zs,
      ((z₁ a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) =
        ((z₂ a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) → z₁ = z₂ := by
    intro z₁ h₁ z₂ h₂ e
    obtain ⟨c, hc, c', hc', e1⟩ := hZ1 z₁ h₁
    have hfirst : z₁⁻¹ * (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k)) ∈ MaximalCompactAtConjugatePlaces Λ₂ m n := by
      rw [e1]
      have : (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k) * c')⁻¹ * (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k)) = c'⁻¹ := by group
      rw [this]; exact inv_mem hc'
    obtain ⟨hb₁, h1₁⟩ := comp_of (hZ1 z₁ h₁)
    obtain ⟨hb₂, h1₂⟩ := comp_of (hZ1 z₂ h₂)
    have hq : z₂⁻¹ * z₁ ∈ MaximalCompactAtConjugatePlaces Λ₂ m n := by
      refine inv_mul_mem_conjugateCompact hb₂ h1₂ hb₁ h1₁ ?_
      rw [maximalCompact_eq_integralGL₂]; exact QuotientGroup.eq.1 e.symm
    have hsecond : z₂⁻¹ * (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k)) ∈ MaximalCompactAtConjugatePlaces Λ₂ m n := by
      have : z₂⁻¹ * (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k)) =
          (z₂⁻¹ * z₁) * (z₁⁻¹ * (c * piQ (Λ₂.π n) a (TameTaylorWilesSystems.firstS m k))) := by group
      rw [this]; exact mul_mem hq hfirst
    exact (hZ2 c hc).unique ⟨h₁, hfirst⟩ ⟨h₂, hsecond⟩
  have hf : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m))
      ((UnitaryTraceFormula.tk v m k : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))).Finite :=
    (Zs.finite_toSet.image fun z => ((z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))).subset
      fun o ho => by obtain ⟨z, hz, e⟩ := hsurj o ho; exact ⟨z, hz, e⟩
  have hR : (Multiset.map (fun x => F (g * x)) (Multiset.map (𝒬₂.D n).j Zs.val)).sum =
      ∑ z ∈ Zs, F (g * (𝒬₂.D n).j z) := by rw [Multiset.map_map]; rfl
  rw [hR, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  simp only [ArithmeticGroupCohomology.transl_single, one_smul]
  symm
  refine Finset.sum_nbij (fun z => ((z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v)) : GL (Fin m) (AdelicSymplecticBasics.Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)))
    (fun z hz => hf.mem_toFinset.2 (hmem z hz)) (fun z₁ h₁ z₂ h₂ e => hinj z₁ h₁ z₂ h₂ e)
    (fun o ho => by
      obtain ⟨z, hz, e⟩ := hsurj o (hf.mem_toFinset.1 (Finset.mem_coe.1 ho))
      exact ⟨z, hz, e⟩) (fun z hz => ?_)
  rw [hG2 z hz]
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (z a : GL (Fin m) (AdelicSymplecticBasics.Fv L v))
  rw [hκ, hG1 _ _ κ.2]
end
end ConjugatePlaceHeckeSum
end Classicality
end
end
