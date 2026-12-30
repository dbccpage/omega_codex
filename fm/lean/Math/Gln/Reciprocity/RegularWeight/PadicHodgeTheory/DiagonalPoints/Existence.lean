import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DiagonalWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.PeriodChangeOfBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.PlacesOverPrime
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.GlobalExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ConjugateEmbeddings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.CrystallineLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.Restriction
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.WeightZero
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.HodgeTateInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.CrystallineLocalFamily
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.HodgeTypeIntersection
section

open PadicHodge

namespace PeriodModule
namespace CharacterValueProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def toQ {E : PadicCoeffField p} (ψ : Γ p → (OE E)ˣ) : Γ p → (Qp p)ˣ := fun g => Units.map (OE E).val.toMonoidHom (ψ g)

theorem ch1_toQ {E : PadicCoeffField p} (ψ : Γ p → (OE E)ˣ) : SemistableCompatibility.ch1 (toQ ψ) = chL ψ := rfl

theorem exists_crystallineCharacter_pow_eq {H : Subgroup (Γ p)} {f : ℕ} (hf : RDx H f)
    {θ : Γ p → (Qp p)ˣ} (hc : Crys H (SemistableCompatibility.ch1 θ)) {x : Qp p} (hx : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 θ) f (Matrix.scalar (Fin 1) x))
    (x0 : x ≠ 0) {w : Γ p → ℤ} (hw : ∀ δ, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 θ) δ ![w δ]) :
    ∃ b : Qp p, b ^ f = x ∧ SemistableCompatibility.IsIntegralCrystallineCharacter H θ b w := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq x hf.1.1
  refine ⟨b, hb, hc, EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hc.1, ?_, hw, fun H' hH' ho f' hf' => ?_⟩
  · rintro rfl
    exact x0 (by rw [← hb, zero_pow hf.1.1.ne'])
  · obtain ⟨t, rfl⟩ := ResidueDegreeRestriction.least_residueDegree_dvd hH' hf hf'
    obtain ⟨W, hW, hφ⟩ := NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow hx t
    refine ⟨W, fun g hg => hW g (hH' hg), ?_⟩
    rw [pow_mul, hb]
    exact hφ

theorem crystallineCharacter_zpow {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ}
    (h : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b e) (n : ℤ) : SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ ^ n) (b ^ n) (n • e) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa only [zpow_natCast] using EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow h hH m
  · have := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_inv (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow h hH m)
    simpa only [zpow_neg, zpow_natCast, neg_smul] using this

theorem open_all {ι : Type} (s : Finset ι) (P : ι → Γ p → Prop)
    (h : ∀ i, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, P i g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ i ∈ s, ∀ g ∈ U, P i g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun i hi => by simp at hi⟩
  | insert j s hj ih =>
    obtain ⟨U, hU, hP⟩ := ih
    obtain ⟨V, hV, hQ⟩ := h j
    refine ⟨U ⊓ V, by rw [Subgroup.coe_inf]; exact hU.inter hV, fun i hi g hg => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hQ g (Subgroup.mem_inf.1 hg).2
    · exact hP i hi g (Subgroup.mem_inf.1 hg).1

theorem prod_val {E : PadicCoeffField p} {ι : Type} (s : Finset ι) (ψ : ι → Γ p → (OE E)ˣ) (n : ι → ℤ) (g : Γ p) :
    (((∏ i ∈ s, toQ (ψ i) ^ n i) g : (Qp p)ˣ) : Qp p) = UnitValueMap.unitValue ((∏ i ∈ s, ψ i ^ n i) g) := by
  rw [UnitValueMap.uval_prod_zpow, Finset.prod_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val]
  rfl

end
end CharacterValueProduct
end PeriodModule
end
section

open PadicHodge
open scoped Classical

namespace PeriodModule
namespace EmbeddingFiberProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def wI (H : Subgroup (Γ p)) (δ : Γ p) : Γ p → ℤ := fun γ => if Classicality.SameFixedFieldEmbedding H γ δ then 1 else 0

theorem sameEmbedding_symm_of {H : Subgroup (Γ p)} {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') : Classicality.SameFixedFieldEmbedding H δ' δ :=
  fun a ha => (h a ha).symm

theorem sameEmbedding_trans_of {H : Subgroup (Γ p)} {a b c : Γ p} (h : Classicality.SameFixedFieldEmbedding H a b) (h' : Classicality.SameFixedFieldEmbedding H b c) :
    Classicality.SameFixedFieldEmbedding H a c := fun x hx => (h x hx).trans (h' x hx)

theorem wI_eq_of_sameK {H H' : Subgroup (Γ p)} (hl : H' ≤ H) (δ : Γ p) {γ γ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H' γ γ') :
    wI H δ γ = wI H δ γ' := by
  have h1 : Classicality.SameFixedFieldEmbedding H γ γ' := fun a ha => h a fun g hg => ha g (hl hg)
  unfold wI
  by_cases k : Classicality.SameFixedFieldEmbedding H γ δ
  · rw [if_pos k, if_pos (sameEmbedding_trans_of (sameEmbedding_symm_of h1) k)]
  · rw [if_neg k, if_neg fun k' => k (sameEmbedding_trans_of h1 k')]

theorem sum_smul_coset_indicator {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {T₀ : Finset (Γ p)}
    (rep : ∀ δ, ∃! δ', δ' ∈ T₀ ∧ Classicality.SameFixedFieldEmbedding H δ δ') {d : Γ p → ℤ} (hd : ∀ δ, ∀ s ∈ H, d (δ * s) = d δ) :
    (∑ δ ∈ T₀, d δ • wI H δ) = d := by
  funext γ
  obtain ⟨δ₁, ⟨h1, h2⟩, hu⟩ := rep γ
  rw [Finset.sum_apply, Finset.sum_eq_single δ₁]
  · simp only [Pi.smul_apply, wI, if_pos h2, smul_eq_mul, mul_one]
    exact (ResidueDegreeRestriction.d_same hH hd h2).symm
  · intro δ hδ hne
    simp only [Pi.smul_apply, wI, smul_eq_mul]
    rw [if_neg fun k => hne (hu δ ⟨hδ, k⟩), mul_zero]
  · intro h; exact absurd h1 h

theorem fib_prod {T₀ T' : Finset (Γ p)} (cl : Γ p → Γ p) (hcl : ∀ δ' ∈ T', cl δ' ∈ T₀) (y : Γ p → Qp p)
    (e : Γ p → ℤ) : ∏ δ' ∈ T', y (cl δ') ^ e (cl δ') =
      ∏ δ ∈ T₀, (y δ ^ (T'.filter fun δ' => cl δ' = δ).card) ^ e δ := by
  rw [← Finset.prod_fiberwise_of_maps_to hcl]
  refine Finset.prod_congr rfl fun δ _ => ?_
  rw [Finset.prod_congr rfl fun δ' hδ' => by rw [(Finset.mem_filter.1 hδ').2], Finset.prod_const,
    ← zpow_natCast, ← zpow_natCast (y δ), ← zpow_mul, ← zpow_mul, mul_comm]

theorem base {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (T₀ : Finset (Γ p)) (f₀ : ℕ) (ψ : Γ p → Γ p → (OE E)ˣ)
      (x : Γ p → Qp p), RDx H f₀ ∧ (∀ δ, ∃! δ', δ' ∈ T₀ ∧ Classicality.SameFixedFieldEmbedding H δ δ') ∧ ∀ δ,
      Crys H (chL (ψ δ)) ∧ Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ δ h : (OE E)ˣ) : OE E)) ∧
      (∀ γ, PhiModuleTheory.T.DBs (chL (ψ δ)) γ ![wI H δ γ]) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (ψ δ)) f₀ (Matrix.scalar (Fin 1) (x δ)) ∧
      x δ ≠ 0 := by
  obtain ⟨E, fE, hB⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big hH
  obtain ⟨T₀, rep₀⟩ := ResidueDegreeRestriction.t_ex hH
  obtain ⟨f₀, hf₀⟩ := ResidueDegreeRestriction.exists_least_residueDegree hH
  choose ψ hψ using fun δ => CharacterWeightSlope.wt1 E H hH hB δ
  have hx : ∀ δ, ∃ x : Qp p, EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (ψ δ)) f₀ (Matrix.scalar (Fin 1) x) := fun δ => by
    obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex 1 H _ f₀ hf₀.1 (hψ δ).1
    exact ⟨A 0 0, UnramifiedPowerCharacter.m1_scal A ▸ hA⟩
  choose x hx using hx
  refine ⟨E, fE, T₀, f₀, ψ, x, hf₀, rep₀, fun δ => ⟨(hψ δ).1, (hψ δ).2.1, (hψ δ).2.2, hx δ, ?_⟩⟩
  intro x0
  have sl := CharacterWeightSlope.slope_w (EichlerShimuraIwahori.slope1T p) hH hf₀.1 (hψ δ).1 (hx δ) rep₀ (wI H δ)
    (fun γ γ' h => wI_eq_of_sameK le_rfl δ h) (hψ δ).2.2
  obtain ⟨δ₁, ⟨h1, -⟩, -⟩ := rep₀ 1
  have Tne : T₀.card ≠ 0 := Finset.card_ne_zero.2 ⟨δ₁, h1⟩
  rw [x0, norm_zero, zero_pow Tne] at sl
  exact (zpow_ne_zero _ PrincipalUnitRoots.norm_p_pos₃.ne') sl.symm

end
end EmbeddingFiberProduct
end PeriodModule
end
section

open PadicHodge
open scoped Classical

namespace PeriodModule
noncomputable section

theorem crystallineCharactersWithWeights_holds (p : ℕ) [Fact p.Prime] : CrystallineCharactersWithWeights p := by
  intro c r H d hH hd
  obtain ⟨E, fE, T₀, f₀, ψ, x, hf₀, rep₀, hψ⟩ := EmbeddingFiberProduct.base hH
  have hb : ∀ δ, ∃ b : Qp p, b ^ f₀ = x δ ∧ SemistableCompatibility.IsIntegralCrystallineCharacter H (CharacterValueProduct.toQ (ψ δ)) b (EmbeddingFiberProduct.wI H δ) := fun δ =>
    CharacterValueProduct.exists_crystallineCharacter_pow_eq hf₀ (hψ δ).1 (hψ δ).2.2.2.1 (hψ δ).2.2.2.2 (hψ δ).2.2.1
  choose b hbf hbB using hb
  have hθ : ∀ i, SemistableCompatibility.IsIntegralCrystallineCharacter H (∏ δ ∈ T₀, CharacterValueProduct.toQ (ψ δ) ^ d i δ) (∏ δ ∈ T₀, b δ ^ d i δ) (d i) := fun i => by
    have := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_prod T₀ hH (fun δ _ => CharacterValueProduct.crystallineCharacter_zpow hH (hbB δ) (d i δ))
    rwa [EmbeddingFiberProduct.sum_smul_coset_indicator hH rep₀ (hd i)] at this
  obtain ⟨U, hUo, hU⟩ := CharacterValueProduct.open_all (Finset.univ : Finset (Fin r))
    (fun i g => g ∈ H → ‖UnitValueMap.unitValue ((∏ δ ∈ T₀, ψ δ ^ d i δ) g) - 1‖ ≤ ‖(p : Qp p)‖ ^ (c + 2))
    fun i => UnitValueMap.exists_open_norm_unitValue_sub_one_le (UnitValueMap.isContinuousRep_char_prod hH T₀ (d i) fun δ => (hψ δ).2.1) (c + 2)
  have hH' : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := by rw [Subgroup.coe_inf]; exact hH.inter hUo
  have hle : H ⊓ U ≤ H := inf_le_left
  obtain ⟨f', hf'⟩ := ResidueDegreeRestriction.exists_least_residueDegree hH'
  obtain ⟨T', rep'⟩ := ResidueDegreeRestriction.t_ex hH'
  obtain ⟨t, ht⟩ := ResidueDegreeRestriction.least_residueDegree_dvd hle hf₀ hf'
  choose cl hcl using fun γ => (rep₀ γ).exists
  have cl_iff : ∀ δ ∈ T₀, ∀ γ, cl γ = δ ↔ Classicality.SameFixedFieldEmbedding H γ δ := fun δ hδ γ =>
    ⟨fun e => e ▸ (hcl γ).2, fun h => (rep₀ γ).unique (hcl γ) ⟨hδ, h⟩⟩
  have hy : ∀ δ, ∃ y : Qp p, δ ∈ T₀ → y ^ (T'.filter fun δ' => cl δ' = δ).card = x δ ^ t ∧
      ‖y‖ ^ T'.card = ‖(p : Qp p)‖ ^ f' := by
    intro δ
    by_cases hδ : δ ∈ T₀
    swap
    · exact ⟨0, fun h => absurd h hδ⟩
    set N := (T'.filter fun δ' => cl δ' = δ).card with hN
    have Npos : 0 < N := by
      obtain ⟨δ', ⟨h1, h2⟩, -⟩ := rep' δ
      refine Finset.card_pos.2 ⟨δ', Finset.mem_filter.2 ⟨h1, (cl_iff δ hδ δ').2 ?_⟩⟩
      exact EmbeddingFiberProduct.sameEmbedding_symm_of (fun a ha => h2 a fun g hg => ha g (hle hg))
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x δ ^ t) Npos
    refine ⟨y, fun _ => ⟨hy, ?_⟩⟩
    have fm' : EichlerShimuraIwahori.HasFrobeniusMatrix (H ⊓ U) (chL (ψ δ)) f' (Matrix.scalar (Fin 1) (x δ ^ t)) := by
      obtain ⟨W, hW, hφ⟩ := NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow (hψ δ).2.2.2.1 t
      exact ⟨W, fun g hg => hW g (hle hg), by rw [ht]; exact hφ⟩
    have cr' : Crys (H ⊓ U) (chL (ψ δ)) := (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hbB δ) hle hH').1
    have sl := CharacterWeightSlope.slope_w (EichlerShimuraIwahori.slope1T p) hH' hf'.1 cr' fm' rep' (EmbeddingFiberProduct.wI H δ)
      (fun γ γ' h => EmbeddingFiberProduct.wI_eq_of_sameK hle δ h) (hψ δ).2.2.1
    have hs : ∑ δ' ∈ T', EmbeddingFiberProduct.wI H δ δ' = (N : ℤ) := by
      simp only [EmbeddingFiberProduct.wI]
      rw [Finset.sum_boole, hN, Finset.filter_congr fun γ _ => (cl_iff δ hδ γ).symm]
    rw [hs] at sl
    refine (pow_left_inj₀ (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _) Npos.ne').1 ?_
    rw [← pow_mul, mul_comm, pow_mul, ← norm_pow, hy, sl, ← pow_mul, ← zpow_natCast]
    push_cast
    rfl
  choose y hy using hy
  refine ⟨H ⊓ U, f', T', fun γ => y (cl γ), fun i => ∏ δ ∈ T₀, CharacterValueProduct.toQ (ψ δ) ^ d i δ,
    fun i => ∏ δ ∈ T₀, b δ ^ d i δ, hle, ⟨hH', hf', rep', fun δ' _ => (hy (cl δ') (hcl δ').1).2⟩,
    fun i => ⟨EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hθ i) hle hH', fun h hh => ?_, ?_⟩⟩
  · rw [CharacterValueProduct.prod_val]
    exact (hU i (Finset.mem_univ _) h (Subgroup.mem_inf.1 hh).2 (Subgroup.mem_inf.1 hh).1).trans (ResidueDegreeRestriction.n4 c)
  · have e1 : (∏ δ ∈ T₀, b δ ^ d i δ) ^ f' = ∏ δ ∈ T₀, (x δ ^ t) ^ d i δ := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun δ _ => ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm (d i δ), zpow_mul, zpow_natCast, ht, pow_mul, hbf]
    have e2 : ∏ δ' ∈ T', y (cl δ') ^ d i δ' = ∏ δ ∈ T₀, (x δ ^ t) ^ d i δ := by
      rw [Finset.prod_congr rfl fun δ' _ => by rw [ResidueDegreeRestriction.d_same hH (hd i) (hcl δ').2],
        EmbeddingFiberProduct.fib_prod cl (fun δ' _ => (hcl δ').1)]
      exact Finset.prod_congr rfl fun δ hδ => by rw [(hy δ hδ).1]
    have ne : ∏ δ ∈ T₀, (x δ ^ t) ^ d i δ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun δ _ => zpow_ne_zero _ (pow_ne_zero _ (hψ δ).2.2.2.2)
    rw [e1, e2, div_self ne, sub_self, norm_zero]
    exact norm_nonneg _

end
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
noncomputable section

namespace InertiaElementExistence
variable {p : ℕ} [Fact p.Prime]

theorem small_lt {c : ℤ_[p]} (h : ‖c - 1‖ ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ)) : ‖c - 1‖ < ‖(p : ℤ_[p])‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine h.trans_lt ?_
  rw [PadicInt.norm_p, zpow_neg, zpow_natCast]
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

theorem eps_inf {σ : Γ p} (hs : ‖chi σ - 1‖ < ‖(p : ℤ_[p])‖) (h1 : chi σ ≠ 1) :
    ∀ i : ℕ, 0 < i → epsL σ ^ i ≠ 1 := by
  intro i hi he
  have h3 : algebraMap ℤ_[p] (Qp p) (chi σ ^ i - 1) = 0 := by
    rw [map_sub, map_pow, ← cyclotomicCharacter_val_eq_algebraMap, ← Units.val_pow_eq_pow_val, he]; simp
  have h4 := norm_algebraMap_padicInt₆ (chi σ ^ i - 1)
  rw [h3, norm_zero] at h4
  exact pow_ne_one' hs h1 hi.ne' (sub_eq_zero.1 (norm_eq_zero.1 h4.symm))

theorem inert_ex {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ σ ∈ H, Deg σ 0 0 ∧ ∀ i : ℕ, 0 < i → epsL σ ^ i ≠ 1 := by
  obtain ⟨σ, hσ, hd, h1⟩ := PhiModuleTheory.T.CyclotomicFixedFieldTower.ex_sigma (PhiModuleTheory.T.Hmm H 2) (PhiModuleTheory.T.CyclotomicGenerator.Hmm_open hH 2)
  have hm := Subgroup.mem_inf.1 hσ
  exact ⟨σ, hm.1, hd, eps_inf (small_lt (PhiModuleTheory.T.CyclotomicGenerator.mem_cyclotomicLevelSubgroup.1 hm.2)) h1⟩

end InertiaElementExistence

theorem epsDegHolds (p : ℕ) [Fact p.Prime] : EpsDeg p := by
  intro H hH
  obtain ⟨f, hf⟩ := SemistableCompatibility.ResidueDegreeFrobenius.exists_residueDegree hH
  obtain ⟨g₀, hg₀, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  obtain ⟨σ, hσ, hσd, hσi⟩ := InertiaElementExistence.inert_ex hH
  by_cases h : ∀ i : ℕ, 0 < i → epsL g₀ ^ i ≠ 1
  · exact ⟨g₀, hg₀, f, hf.1.1, hd, h⟩
  · push Not at h
    obtain ⟨i, hi, hgi⟩ := h
    refine ⟨σ * g₀, H.mul_mem hσ hg₀, f, hf.1.1, SemistableCompatibility.FrobeniusElementResidueDegree.deg_mul hσd hd, fun j hj he => ?_⟩
    refine hσi (j * i) (Nat.mul_pos hj hi) ?_
    have e1 : epsL (σ * g₀) ^ (j * i) = 1 := by rw [pow_mul, he, one_pow]
    rw [cyclotomicCharacter_map_mul, mul_pow, mul_comm j i, pow_mul (epsL g₀), hgi, one_pow, mul_one] at e1
    rwa [mul_comm i j] at e1

end
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace UnramifiedUnitCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots UnramifiedPowerCharacter

def unramifiedUnitChar {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) : Γ p → (Qp p)ˣ :=
  fun g => Units.map (OE (adjoinSingleField c)).val.toMonoidHom (unramifiedCharUnit hc g)

variable {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖)
include hc

theorem unramifiedUnitChar_val (g : Γ p) : ((unramifiedUnitChar hc g : (Qp p)ˣ) : Qp p) = unramifiedCharValue c g := unramifiedCharUnit_val hc g

theorem unramifiedUnitChar_rep_eq : SemistableCompatibility.ch1 (unramifiedUnitChar hc) = chL (unramifiedCharUnit hc) := rfl

theorem crystallineCharacter_unramifiedUnitChar {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : SemistableCompatibility.IsIntegralCrystallineCharacter H (unramifiedUnitChar hc) c⁻¹ 0 := by
  have c1 : ‖c‖ = 1 := nrm_eq (hc.trans_lt norm_p_lt_one₃)
  have cr := PadicHodge.crystalline_weight_zero_of_unramified p 1 H _ (isRep_unramifiedCharUnit hc hH) (unramifiedCharUnit_unramified hc H)
  unfold SemistableCompatibility.IsIntegralCrystallineCharacter; rw [unramifiedUnitChar_rep_eq]
  refine ⟨cr.1, fun g _ i j => ?_, inv_ne_zero (norm_ne_zero_iff.1 (by rw [c1]; exact one_ne_zero)),
    fun δ => by simpa using NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified cr.1 cr.2 δ, fun H' _ hH' f' hf' => ?_⟩
  · rw [CharacterGroupOperations.charRep_val, Subsingleton.elim i j, Matrix.diagonal_apply_eq, unramifiedCharUnit_val, norm_unramifiedCharValue hc]
  · obtain ⟨g₀, hg₀, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH' hf'
    have := (EichlerShimuraIwahori.laws_holds p).unr 1 H' _ f' g₀ hf'.1 (isRep_unramifiedCharUnit hc hH') (unramifiedCharUnit_unramified hc H') hg₀ hd
    convert this using 1
    rw [CharacterGroupOperations.charRep_val, unramifiedCharUnit_val, unramifiedCharValue_frobenius hc hd, inv_pow]
    rfl

theorem unramifiedUnitChar_eq_one_of_deg_zero (g : Γ p) (hd : Deg g 0 0) : unramifiedUnitChar hc g = 1 := Units.ext (by rw [unramifiedUnitChar_val, unramifiedCharValue_inertia hc hd]; rfl)

theorem norm_unramifiedUnitChar_sub_one_le (g : Γ p) : ‖((unramifiedUnitChar hc g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖c - 1‖ := by
  rw [unramifiedUnitChar_val]; exact norm_unramifiedCharValue_sub_one_le hc g

theorem unramifiedUnitChar_frobenius {g : Γ p} {d : ℕ} (hd : Deg g 0 d) : ((unramifiedUnitChar hc g : (Qp p)ˣ) : Qp p) = (c ^ d)⁻¹ := by
  rw [unramifiedUnitChar_val, unramifiedCharValue_frobenius hc hd]

end
end UnramifiedUnitCharacter
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace TwistCharacterBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots GenericElementsExistence UnramifiedUnitCharacter

theorem prod_two {n : ℕ} (cc : Fin n → Qp p) (h0 : ∀ x, cc x ≠ 0) (a a' : Fin n) (α β : ℤ) :
    ∏ z, cc z ^ ((if z = a then α else 0) + (if z = a' then β else 0)) = cc a ^ α * cc a' ^ β := by
  rw [Finset.prod_congr rfl fun z _ => zpow_add₀ (h0 z) _ _, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single a (fun z _ hz => by simp [hz]) (by simp)]; simp
  · rw [Finset.prod_eq_single a' (fun z _ hz => by simp [hz]) (by simp)]; simp

theorem p4_bound (c : ℕ) : ‖(p : Qp p)‖ ^ (c + 2) ≤ ‖(4 * (p : Qp p) ^ c)‖ := by
  have two : ‖(p : Qp p)‖ ≤ ‖((2 : ℕ) : Qp p)‖ := by
    by_cases h : p ∣ 2
    · have e := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h
      rw [congrArg (fun k : ℕ => (k : Qp p)) e.symm]
    · rw [DegreeNormPowers.nrm_cop h]; exact norm_p_lt_one₃.le
  calc ‖(p : Qp p)‖ ^ (c + 2) = ‖(p : Qp p)‖ ^ 2 * ‖(p : Qp p)‖ ^ c := by ring
    _ ≤ ‖((2 : ℕ) : Qp p)‖ ^ 2 * ‖(p : Qp p)‖ ^ c := by gcongr
    _ = ‖(4 * (p : Qp p) ^ c)‖ := by
      rw [norm_mul, norm_pow, show (4 : Qp p) = ((2 : ℕ) : Qp p) ^ 2 by norm_num, norm_pow]

theorem eps_mem (E : PadicCoeffField p) (g : Γ p) (e : ℤ) : ((epsL g ^ e : (Qp p)ˣ) : Qp p) ∈ E := by
  rw [Units.val_zpow_eq_zpow_val]
  refine zpow_mem ?_ e
  simp only [epsL, Units.coe_map]
  change algebraMap ℤ_[p] (Qp p) _ ∈ E
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact E.algebraMap_mem _

end
end TwistCharacterBound
end PeriodModule

namespace PeriodModule
open PrincipalUnitRoots GenericElementsExistence UnramifiedUnitCharacter TwistCharacterBound

theorem genericUnramifiedTwists_of_crystallineForms (p : ℕ) [Fact p.Prime] (hC : CrystallineFormsOverFiniteExtension p) : GenericUnramifiedTwists p := by
  intro M n f c H E₀ _ ψ b w hH hf hψ
  obtain ⟨E, fdE, ψE, -, -, hE⟩ := hC (M * n) H f E₀
    (fun k => ψ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) hH hf (fun k => hψ _ _)
  have memE : ∀ j x, ∀ h ∈ H, ((ψ j x h : (Qp p)ˣ) : Qp p) ∈ E := fun j x h hh => by
    have := (hE (finProdFinEquiv (j, x))).2 h hh
    simp only [Equiv.symm_apply_apply] at this
    rw [← this]; exact (((ψE _ h : (OE E)ˣ) : OE E)).2.1
  set A : PadicCoeffField p := IntermediateField.adjoin ℚ_[p] (Set.range fun jx : Fin M × Fin n => b jx.1 jx.2) with hA
  have fdA : FiniteDimensional ℚ_[p] A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set E' : PadicCoeffField p := E ⊔ E₀ ⊔ A with hE'
  have fd' : FiniteDimensional ℚ_[p] E' := inferInstance
  obtain ⟨cc, hcc, gen⟩ := exists_gen (p := p) n (Module.finrank ℚ_[p] E') c
  have gen' : ∀ m : Fin n → ℤ, m ≠ 0 → ∏ x, cc x ^ m x ∉ E' := fun m hm => gen E' fd' le_rfl m hm
  have pc : ‖(p : Qp p)‖ ^ (c + 2) ≤ ‖(p : Qp p)‖ :=
    (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le (by omega : 1 ≤ c + 2)).trans_eq (pow_one _)
  have hc : ∀ x, ‖cc x - 1‖ ≤ ‖(p : Qp p)‖ := fun x => (hcc x).trans pc
  have c0 : ∀ x, cc x ≠ 0 := fun x =>
    norm_ne_zero_iff.1 (by rw [nrm_eq ((hc x).trans_lt norm_p_lt_one₃)]; exact one_ne_zero)
  have inE : ∀ {t : Qp p}, t ∈ E → t ∈ E' := fun h => (le_sup_left.trans le_sup_left : E ≤ E') h
  have in0 : ∀ {t : Qp p}, t ∈ E₀ → t ∈ E' := fun h => (le_sup_right.trans le_sup_left : E₀ ≤ E') h
  have inB : ∀ j x, b j x ∈ E' := fun j x =>
    (le_sup_right : A ≤ E') (IntermediateField.subset_adjoin _ _ ⟨(j, x), rfl⟩)
  have uv : ∀ x {g : Γ p} {d : ℕ}, Deg g 0 d → ((unramifiedUnitChar (hc x) g : (Qp p)ˣ) : Qp p) = (cc x ^ d)⁻¹ :=
    fun x _ _ hd => unramifiedUnitChar_frobenius (hc x) hd
  refine ⟨fun x => (cc x)⁻¹, fun x => unramifiedUnitChar (hc x), fun x => ⟨crystallineCharacter_unramifiedUnitChar (hc x) hH, fun h _ hd => unramifiedUnitChar_eq_one_of_deg_zero (hc x) h hd,
    fun h _ => (norm_unramifiedUnitChar_sub_one_le (hc x) h).trans ((hcc x).trans (p4_bound c))⟩, fun j => ⟨?_, fun g hg d d0 hd => ⟨?_, fun x => ⟨?_, ?_⟩⟩⟩⟩
  · intro e k jj hk heq
    by_contra he
    obtain ⟨l, hl⟩ := Function.ne_iff.1 he
    have hm : (fun l => -(e l * (k : ℤ))) ≠ 0 := fun h => hl (by
      have := congrFun h l
      simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero] at this
      rcases this with h' | h'
      · simpa using h'
      · omega)
    apply gen' _ hm
    have hb0 : ∏ l, b j l ^ (e l * (k : ℤ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hψ j l).2.2.1
    have e1 : ∏ l, cc l ^ (-(e l * (k : ℤ))) = (p : Qp p) ^ jj * (∏ l, b j l ^ (e l * (k : ℤ)))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hb0, ← heq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [mul_zpow, inv_zpow', mul_comm]
    rw [e1]
    exact mul_mem (zpow_mem (natCast_mem E' p) _) (inv_mem (prod_mem fun l _ => zpow_mem (inB j l) _))
  · intro heps x y e hxy heq
    rcases eq_or_ne x y with rfl | hne
    · have he : e ≠ 0 := hxy.resolve_left (not_not.2 rfl)
      have h1 : epsL g ^ e = 1 := by
        have := congrArg (fun t => t * (ψ j x g * unramifiedUnitChar (hc x) g)⁻¹) heq
        simpa [mul_assoc] using this.symm
      apply heps e.natAbs (Int.natAbs_pos.2 he)
      rcases Int.natAbs_eq e with h | h
      · rw [h, zpow_natCast] at h1; exact h1
      · rw [h, zpow_neg, inv_eq_one, zpow_natCast] at h1; exact h1
    · apply gen' (fun z => (if z = y then (d : ℤ) else 0) + (if z = x then -(d : ℤ) else 0))
      · intro h
        have := congrFun h y
        simp [hne.symm] at this
        omega
      · rw [prod_two cc c0]
        have hq := congrArg Units.val heq
        simp only [Units.val_mul] at hq
        rw [uv x hd, uv y hd] at hq
        have hx0 := (ψ j x g).ne_zero
        have e1 : cc y ^ (d : ℤ) * cc x ^ (-(d : ℤ)) =
            ((epsL g ^ e : (Qp p)ˣ) : Qp p) * (ψ j y g : Qp p) * (ψ j x g : Qp p)⁻¹ := by
          rw [zpow_neg, zpow_natCast, zpow_natCast, eq_mul_inv_iff_mul_eq₀ hx0]
          calc cc y ^ d * (cc x ^ d)⁻¹ * (ψ j x g : Qp p) = cc y ^ d * ((ψ j x g : Qp p) * (cc x ^ d)⁻¹) := by ring
            _ = cc y ^ d * (((epsL g ^ e : (Qp p)ˣ) : Qp p) * ((ψ j y g : Qp p) * (cc y ^ d)⁻¹)) := by rw [hq]
            _ = ((epsL g ^ e : (Qp p)ˣ) : Qp p) * (ψ j y g : Qp p) * (cc y ^ d * (cc y ^ d)⁻¹) := by ring
            _ = ((epsL g ^ e : (Qp p)ˣ) : Qp p) * (ψ j y g : Qp p) := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ (c0 y)), mul_one]
        rw [e1]
        exact mul_mem (mul_mem (eps_mem E' g e) (inE (memE j y g hg))) (inv_mem (inE (memE j x g hg)))
  · intro hv
    apply gen' (fun z => (if z = x then -(d : ℤ) else 0) + (if z = x then 0 else 0))
    · intro h
      have := congrFun h x
      simp at this
      omega
    · rw [prod_two cc c0, zpow_zero, mul_one]
      have e1 : cc x ^ (-(d : ℤ)) = (((ψ j x g * unramifiedUnitChar (hc x) g : (Qp p)ˣ)) : Qp p) * (ψ j x g : Qp p)⁻¹ := by
        rw [Units.val_mul, uv x hd, zpow_neg, zpow_natCast, mul_comm, ← mul_assoc, inv_mul_cancel₀ (ψ j x g).ne_zero,
          one_mul]
      rw [e1]
      exact mul_mem (in0 hv) (inv_mem (inE (memE j x g hg)))
  · intro j' y d' g' hg' d'0 hd' hv
    apply gen' (fun z => (if z = x then -(d : ℤ) else 0) + (if z = y then -(d' : ℤ) else 0))
    · intro h
      have := congrFun h x
      by_cases hxy : x = y
      · subst hxy; simp at this; omega
      · simp [hxy] at this; omega
    · rw [prod_two cc c0]
      have e1 : cc x ^ (-(d : ℤ)) * cc y ^ (-(d' : ℤ)) =
          (((ψ j x g * unramifiedUnitChar (hc x) g * (ψ j' y g' * unramifiedUnitChar (hc y) g') : (Qp p)ˣ)) : Qp p) *
            ((ψ j x g : Qp p) * (ψ j' y g' : Qp p))⁻¹ := by
        rw [Units.val_mul, Units.val_mul, Units.val_mul, uv x hd, uv y hd', zpow_neg, zpow_natCast, zpow_neg,
          zpow_natCast]
        have h1 := (ψ j x g).ne_zero
        have h2 := (ψ j' y g').ne_zero
        field_simp
      rw [e1]
      exact mul_mem (in0 hv) (inv_mem (mul_mem (inE (memE j x g hg)) (inE (memE j' y g' hg'))))

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace DiagonalLawBasePoint
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem base (S : SemistableCompatibility.WeightChangeStepData p n 1) (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (hf0 : RDx H S.f) {b : Fin n → Qp p} {wa : Fin n → Γ p → ℤ} (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.χ a) (b a) (wa a))
    (hθ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a)) (hdθ : ∀ a δ, ¬ S.IsB δ → S.dθ a δ = 0)
    (hβ : ∀ l, S.β l = b (S.blk l)) (hw : ∀ δ l, S.w δ l = wa (S.blk l) δ)
    (hη : ∀ i h, S.η i h = ∏ l : Fin (n * 1), if l.val < i then S.χ (S.blk l) h else 1)
    (hew : ∀ i δ, S.ew i δ = partialWeightSum (S.w δ) i) (hkB : ∀ i δ, S.kB i δ = if S.IsB δ then S.g else 0)
    (hbox : ∀ δ l, ¬ S.IsB δ → S.lo δ ≤ S.w δ l ∧ S.w δ l ≤ S.hi δ)
    (hinvB : ∀ δ, ∀ s ∈ H, S.IsB (δ * s) ↔ S.IsB δ)
    (hmono : ∀ (e : ℕ) δ, e ≤ 1 → (S.IsB δ → StrictMono (S.wt e δ)) ∧ (¬ S.IsB δ → StrictAnti (S.wt e δ)))
    (hgen : ∀ e : ℕ, e ≤ 1 → IsGenericTuple (S.twistedFrobeniusEigenvalue e)) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k ≤ 1, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n * 1)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E →
    (∀ h ∈ H', toL ρ h = S.pt (fun _ => 1) k h) →
    (∀ i ≤ n * 1, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) → (∀ i, n * 1 < i → η i = 1) →
    (∀ h ∈ H', ∀ a b, (p : OE E) ∣ ((ρ h).val - 1) a b) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n * 1) S.g (fun σ => S.IsB (SemistableCompatibility.dOf σ)) (fun i σ => S.kB i (SemistableCompatibility.dOf σ)) (fun δ => ¬ S.IsB δ)
      S.lo S.hi ρ η (S.wt k) fun i => if i ≤ n * 1 then S.shiftedStepWeight k i else 0 := by
  refine ⟨⊥, inferInstance, fun k hk H' hle ho E _ ρ η _ hB hρ hηE hη1 hpρ hpc => ?_⟩
  obtain ⟨f', hf'⟩ := SemistableCompatibility.ResidueDegreeFrobenius.exists_residueDegree ho
  have hfp : 0 < f' := hf'.1.1
  have hchi := CrystallineCharacterProduct.crystallineCharacter_chi S hL hH hf0 hχ hθ k
  have hρ' : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x =>
      ((S.chi k (finProdFinEquiv.symm x).1 h : (Qp p)ˣ) : Qp p) := fun h hh => by
    rw [hρ h hh]; exact DiagonalRepresentationEntries.sumCharTensor_val _ h
  set χO : Fin (n * 1) → Γ p → (OE E)ˣ := fun l => DiagonalRepresentationEntries.dE ρ (BlockPositionProduct.pos S l) with hχO
  have hv : ∀ l, ∀ h ∈ H', (((χO l h : (OE E)ˣ) : OE E) : Qp p) = S.chi k (S.blk l) h := fun l h hh => by
    rw [hχO, DiagonalRepresentationEntries.coe_dE_eq_of_diagonal hρ' hh, BlockPositionProduct.blk_pos]
  have hcr : ∀ l, Crys H' (chL (χO l)) := fun l =>
    CrystallineRepresentationCongr.crys_congr (fun h hh => (CrystallineRepresentationCongr.character_rep_eq_of_coe_eq (hv l) h hh).symm) (CrystallineRepresentationCongr.crys_res (hchi _).1 hle ho)
  have hbet : ∀ l, S.twistedFrobeniusEigenvalue k l = b (S.blk l) * S.bθ (S.blk l) ^ k := fun l => by
    simp only [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue, hβ]
  have hne : ∀ l, S.twistedFrobeniusEigenvalue k l ≠ 0 := fun l => by rw [hbet]; exact (hchi _).2.2.1
  have hwt : ∀ δ l, S.wt k δ l = wa (S.blk l) δ + k * S.dθ (S.blk l) δ := fun δ l => by
    simp only [SemistableCompatibility.WeightChangeStepData.wt, hw]
  have c1 : ∀ l, Rp H' (fun h => (dgG χO h).val) ∧ Crys H' (chL (χO l)) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix H' (chL (χO l)) f' (Matrix.scalar (Fin 1) (S.twistedFrobeniusEigenvalue k l ^ f')) ∧
      ∀ δ, PhiModuleTheory.T.DBs (chL (χO l)) δ ![S.wt k δ l] := fun l => by
    refine ⟨EmbeddingClassBound.isContinuousRep_diagonal χO (fun l => CrystallineRepresentationCongr.rp1 (hcr l)) ho, hcr l, ?_, fun δ => ?_⟩
    · rw [hbet]
      exact CrystallineRepresentationCongr.frobeniusMatrix_congr₃ (fun h hh => (CrystallineRepresentationCongr.character_rep_eq_of_coe_eq (hv l) h hh).symm)
        ((hchi (S.blk l)).2.2.2.2 H' hle ho f' hf')
    · rw [hwt]
      exact WedgeCloseness.deRhamBasis_congr_of_eqOn ho (fun h hh => (CrystallineRepresentationCongr.character_rep_eq_of_coe_eq (hv l) h hh).symm) ((hchi (S.blk l)).2.2.2.1 δ)
  set η' : ℕ → Γ p → (OE E)ˣ := fun i => η (min i (n * 1)) with hη'
  set ew' : ℕ → Γ p → ℤ := fun i δ => ∑ l ∈ CrystallineCharacterProduct.initialPositions i, S.wt k δ l with hew'
  have hprod := fun i => CrystallineCharacterProduct.crystallineCharacter_prod hL hH hf0 (fun l => S.chi k (S.blk l))
    (fun l => b (S.blk l) * S.bθ (S.blk l) ^ k) (fun l δ => wa (S.blk l) δ + k * S.dθ (S.blk l) δ)
    (fun l => hchi _) (CrystallineCharacterProduct.initialPositions i)
  have hv' : ∀ i, ∀ h ∈ H', (((η' i h : (OE E)ˣ) : OE E) : Qp p) =
      (∏ l ∈ CrystallineCharacterProduct.initialPositions i, fun g => S.chi k (S.blk l) g) h := fun i h hh => by
    rw [hη', hηE _ (min_le_right _ _) h hh, BlockPositionProduct.eta_prod S hη, PermutationMatrixInitialSegment.initialSegment_min, Finset.prod_apply]
  have c2 : ∀ i, Crys H' (chL (η' i)) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H' (chL (η' i)) f'
      (Matrix.scalar (Fin 1) (∏ l : Fin (n * 1), if l.val < i then S.twistedFrobeniusEigenvalue k l ^ f' else 1)) ∧
      ∀ δ, PhiModuleTheory.T.DBs (chL (η' i)) δ ![ew' i δ] := fun i => by
    have he := fun h hh => (CrystallineRepresentationCongr.character_rep_eq_of_coe_eq (hv' i) h hh).symm
    refine ⟨CrystallineRepresentationCongr.crys_congr he (CrystallineRepresentationCongr.crys_res (hprod i).1 hle ho), ?_, fun δ => ?_⟩
    · have e : (∏ l : Fin (n * 1), if l.val < i then S.twistedFrobeniusEigenvalue k l ^ f' else 1) =
          (∏ l ∈ CrystallineCharacterProduct.initialPositions i, b (S.blk l) * S.bθ (S.blk l) ^ k) ^ f' := by
        rw [CrystallineCharacterProduct.prod_ite_lt_eq_prod_initialSegment, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun l _ => by rw [hbet]
      rw [e]
      exact CrystallineRepresentationCongr.frobeniusMatrix_congr₃ he ((hprod i).2.2.2.2 H' hle ho f' hf')
    · have e : ew' i δ = (∑ l ∈ CrystallineCharacterProduct.initialPositions i, fun δ => wa (S.blk l) δ + k * S.dθ (S.blk l) δ) δ := by
        rw [Finset.sum_apply, hew']
        exact Finset.sum_congr rfl fun l _ => hwt δ l
      rw [e]
      exact WedgeCloseness.deRhamBasis_congr_of_eqOn ho he ((hprod i).2.2.2.1 δ)
  have hQ : ∀ δ, ∀ s ∈ H', S.IsB (δ * s) ↔ S.IsB δ := fun δ s hs => hinvB δ s (hle hs)
  have hG := PeriodModule.genB_holds₂ p E H' (n * 1) S.g f' (fun σ => S.IsB (SemistableCompatibility.dOf σ)) (fun i σ => S.kB i (SemistableCompatibility.dOf σ))
    (fun δ => ¬ S.IsB δ) S.lo S.hi χO (fun l => S.twistedFrobeniusEigenvalue k l ^ f') η' (S.wt k) ew' hB ho hf' c1 c2
    (fun s t _ h => IndicatorProductGenericity.subset_eq (hgen k hk) hne hfp s t h)
    (fun a b' => IndicatorProductGenericity.isGenericTuple_pow_ne_p_pow_mul (hgen k hk) hne hfp a b')
    (fun h hh l => by
      have := hpρ h hh (BlockPositionProduct.pos S l) (BlockPositionProduct.pos S l)
      rwa [Matrix.sub_apply, Matrix.one_apply_eq, ← DiagonalRepresentationEntries.diagonalEntry_val hρ' hh] at this) hpc
    (fun δ σ hc => by
      have e := PermutationMatrixInitialSegment.invariant_iff_of_compatible_embedding ho hB hQ hc
      exact ⟨fun hb => (hmono k δ hk).1 (e.1 hb), fun hb => ((hmono k δ hk).2 fun h => hb (e.2 h)).injective⟩)
    (fun δ σ hc => not_congr (PermutationMatrixInitialSegment.invariant_iff_of_compatible_embedding ho hB hQ hc).symm)
    (fun δ hδ l => by
      have := hbox δ l hδ
      simp only [SemistableCompatibility.WeightChangeStepData.wt, hdθ _ δ hδ, mul_zero, add_zero]
      exact this)
    (fun i σ hb => by simp only [hkB, if_neg hb])
    (fun i δ σ _ _ _ hb => by simp only [hkB, if_pos hb, hew', PermutationMatrixInitialSegment.partialSum_eq_sum_initialSegment]; ring)
    (fun i δ _ _ => by
      simp only [hew', PermutationMatrixInitialSegment.partialSum_eq_sum_initialSegment]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hG2 := PermutationMatrixInitialSegment.baseOK_of_weights_eq (η₂ := η) (ew₂ := fun i => if i ≤ n * 1 then S.shiftedStepWeight k i else 0) hG
    (fun i _ hi => by show η i = η (min i (n * 1)); rw [min_eq_left hi])
    (fun i _ hi => by
      funext δ
      simp only [if_pos hi, hew']
      exact PermutationMatrixInitialSegment.ewt_eq_sum_initialSegment S hew k i δ)
    (fun i δ => by
      by_cases hi : i ≤ n * 1
      · have e := (c2 i).2.2 δ
        simp only [hη', min_eq_left hi, hew'] at e
        simp only [if_pos hi, PermutationMatrixInitialSegment.ewt_eq_sum_initialSegment S hew k i δ]
        exact e
      · simp only [if_neg hi]
        show PhiModuleTheory.T.DBs (chL (η i)) δ ![0]
        rw [hη1 i (not_le.1 hi)]
        exact (CharacterGroupOperations.chr_one (E := E) H' f' ho).2.2 δ)
  have hY : ∀ h ∈ H', ρ h = PermutationMatrixInitialSegment.pmR (OE E) (BlockPositionProduct.pos S) * dgG χO h *
      (PermutationMatrixInitialSegment.pmR (OE E) (BlockPositionProduct.pos S))⁻¹ := fun h hh => by
    rw [DiagonalRepresentationEntries.eq_diagonal_of_toL_diagonal hρ' hh]
    apply Units.ext
    simp only [Units.val_mul]
    exact (PermutationMatrixInitialSegment.permMatrix_mul_diagonal_comp_mul_inv (OE E) (BlockPositionProduct.pos S) fun x => ((DiagonalRepresentationEntries.dE ρ x h : (OE E)ˣ) : OE E)).symm
  exact (SemistableCompatibility.baseCj p E H' (n * 1) S.g (dgG χO) ρ _ hY).2 _ _ _ _ _ _ _ _ ho hG2

end
end DiagonalLawBasePoint
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace TrivialIntegralRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isIntegralRep_one (H : Subgroup (Γ p)) : IsIntegralRepOn H (1 : LRep p 1) := fun g _ i j => by
  fin_cases i; fin_cases j; simp

theorem isRepL_one (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) : IsRepL H (1 : LRep p 1) :=
  ⟨hH, fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩

end
end TrivialIntegralRepresentation

variable (p : ℕ) [Fact p.Prime]

theorem diagonalStepGenericFrobenius_of_characterProduct (hL : CharacterProductRestriction p) : DiagonalStepGenericFrobenius p := by
  intro n c S H b wa hH hE hχ hβ hw hθd hcong hη hew hkB hbox hpole hinv hmono hgen
  have hf0 : RDx H S.f := hE.rd
  have hθ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a) := fun a => (hθd a).1
  have hdθ : ∀ a δ, ¬ S.IsB δ → S.dθ a δ = 0 := fun a => (hθd a).2
  have hbox' : ∀ δ l, ¬ S.IsB δ → S.lo δ ≤ S.w δ l ∧ S.w δ l ≤ S.hi δ := fun δ l hδ => by
    have := hbox δ l hδ
    have h0 : (0 : ℤ) ≤ ((n * 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hinvB : ∀ δ, ∀ s ∈ H, S.IsB (δ * s) ↔ S.IsB δ := fun δ s hs => (hinv δ s hs).1
  have hne : ∀ k l, S.twistedFrobeniusEigenvalue k l ≠ 0 := fun k l => by
    simp only [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue, hβ]
    exact mul_ne_zero (hχ _).2.2.1 (pow_ne_zero _ (hθ _).2.2.1)
  have hwi : ∀ δ, ∀ s ∈ H, S.w (δ * s) = S.w δ := fun δ s hs => by
    funext l; rw [hw, hw, ((hinv δ s hs).2.1 _).1]
  exact {
    op := hH
    emb := hE
    cong := hcong
    inv := fun δ s hs => ⟨(hinv δ s hs).1, hwi δ s hs, fun a => ((hinv δ s hs).2.1 a).2,
      fun i => ⟨by rw [hew, hew, hwi δ s hs], by rw [hkB, hkB, if_congr (hinv δ s hs).1 rfl rfl]⟩,
      (hinv δ s hs).2.2.1, (hinv δ s hs).2.2.2⟩
    repC := fun _ => ⟨TrivialIntegralRepresentation.isRepL_one H hH, TrivialIntegralRepresentation.isIntegralRep_one H⟩
    repχ := fun a => ⟨(hχ a).1.1, (hχ a).2.1⟩
    th := hθd
    et := fun i _ => CrystallineCharacterProduct.crystallineCharacter_eta S hL hH hf0 hχ hβ hw hη hew i
    pole := hpole
    box := hbox
    gen := fun _ k hk f hf a b' _ => IndicatorProductGenericity.isGenericTuple_pow_ne_p_pow_mul (hgen k hk) (hne k) hf a b'
    base := DiagonalLawBasePoint.base S hL hH hf0 hχ hθ hdθ hβ hw hη hew hkB hbox' hinvB hmono hgen
    curveCondition := LocalRepresentationRestriction.curveCondition S hL hH hf0 hχ hθ hdθ hw hη hkB hbox'
    adm := fun k _ H' hle ho f hf => DiagonalAdmissibility.adm S hL hH hf0 hχ hθ hβ k hle ho hf }

end PeriodModule
end
section

open scoped NumberField Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace CharacterFrobeniusScalar
variable {p : ℕ} [Fact p.Prime] {x : Pt} {j : Qb →+* Ql p} {e : x.K →+* Ql p}

theorem cmap_frobenius_iterate (f : ℕ) (y : LocalCoefficients.Gal.TT p) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] y = LocalCoefficients.Gal.fr f y := by
  rw [LocalCoefficients.Gal.fr_eq]; rfl

theorem scal_eq {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {a b : Qp p} (hH : IsOpen (H : Set (Γ p))) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (ha : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) a)) (hb : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) b)) : a = b := by
  obtain ⟨X, hX⟩ := (EichlerShimuraIwahori.laws_holds p).uniq 1 H ρ f _ _ hH hf ha hb
  have e1 := congrFun (congrFun hX 0) 0
  simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at e1
  have x0 : X.val 0 0 ≠ 0 := by
    intro h0
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Qp p) => M 0 0) X.mul_inv
    simp [Matrix.mul_apply, h0] at this
  exact (mul_right_cancel₀ x0 (e1.trans (mul_comm _ _))).symm

section chi
variable (h : T.Emb x j e) {ψ : Γ p → x.K} (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) {E : PadicCoeffField p}
  (hB : Big (localGaloisComap j x.k x.P) E)
include h c hB

theorem frobeniusMatrix_chi_inv (δ₀ : Γ p) (w : (LocalCoefficients.Gal.TT p)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val) {f : ℕ} {π : x.K}
    (w1 : LocalCoefficients.Gal.fr f w.val = e π • w.val) :
    EichlerShimuraIwahori.HasFrobeniusMatrix (localGaloisComap j x.k x.P) (chL (CrystallineCharacterPower.chi h c hB δ₀)⁻¹) f (Matrix.scalar (Fin 1) (δ₀ (e π))) := by
  refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom (Units.map (LocalCoefficients.Gal.dT δ₀).toMonoidHom w),
    fun g hg => CharacterGroupOperations.m1_ext ?_, CharacterGroupOperations.m1_ext ?_⟩
  · rw [CharacterGroupOperations.act_00]
    have hv : ((((CrystallineCharacterPower.chi h c hB δ₀)⁻¹ g : (OE E)ˣ) : OE E) : Qp p) = (δ₀ (e (ψ g)))⁻¹ := by
      rw [Pi.inv_apply, CharacterGroupOperations.coe_inv, CrystallineCharacterPower.chi_val h c hB δ₀ hg]
    have ne : δ₀ (e (ψ g)) ≠ 0 := (c.gal δ₀).ne hg
    simp only [Units.coe_map, hv]
    change _ * algClosureTensorMap (σB g) (LocalCoefficients.Gal.dT δ₀ w.val) = LocalCoefficients.Gal.dT δ₀ w.val
    rw [LocalCoefficients.Gal.tmap_dT_comm, show algClosureTensorMap (σB g) w.val = _ from w2 g hg, LocalCoefficients.Gal.dT_smul_eq_semilinear, ← Algebra.smul_def,
      inv_smul_smul₀ ne]
  · simp only [Matrix.map_apply, CharacterGroupOperations.m1_mul, CharacterGroupOperations.scalar_fin_one_apply, Units.coe_map]
    change (coeffTensorMap (Qp p) (φB (p := p)))^[f] (LocalCoefficients.Gal.dT δ₀ w.val) = LocalCoefficients.Gal.dT δ₀ w.val * _
    rw [cmap_frobenius_iterate, LocalCoefficients.Gal.fr_dT_comm, w1, LocalCoefficients.Gal.dT_smul_eq_semilinear, Algebra.smul_def, mul_comm]

theorem chi_A (δ₀ : Γ p) (w : (LocalCoefficients.Gal.TT p)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val) {f : ℕ} {π : x.K}
    (w1 : LocalCoefficients.Gal.fr f w.val = e π • w.val) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides (localGaloisComap j x.k x.P) f) {A : Qp p} {wt : Γ p → ℤ}
    (hA : Classicality.IsCrystallineCharacter (localGaloisComap j x.k x.P) f (CrystallineCharacterPower.chi h c hB δ₀) A wt) : A = (δ₀ (e π))⁻¹ := by
  have F := CharacterGroupOperations.frobeniusMatrix_char_inv _ f _ _ (frobeniusMatrix_chi_inv h c hB δ₀ w w2 w1)
  rw [inv_inv] at F
  exact scal_eq (ClassFieldsTheory.LA.opH h) hf hA.2.2.1 F

end chi

end CharacterFrobeniusScalar
end PeriodModule

end
end
section

open scoped Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace PeriodModule.FinitePlacesField
variable {l : ℕ} [Fact l.Prime]

theorem places_fin (K : Fld) (fd : FiniteDimensional ℚ K) :
    ∃ (M : ℕ) (P : Fin M → Ideal Zb), (∀ w, (P w).IsMaximal ∧ (l : Zb) ∈ P w) ∧
      ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃! w, Same K (P w) P' := by
  obtain ⟨T, h1, h2, h3⟩ := EichlerShimuraIwahori.PlacesOverPrimeRepresentatives.places (Fact.out : l.Prime) K fd
  let e := T.equivFin
  refine ⟨T.card, fun w => (e.symm w).1, fun w => h1 _ (e.symm w).2, fun P' hP' hl' => ?_⟩
  obtain ⟨w0, hw0, hu⟩ := EichlerShimuraIwahori.PlacesOverPrimeRepresentatives.uniq h2 (h3 P' hP' hl')
  refine ⟨e w0, by simpa using hw0, fun w hw => e.symm.injective ?_⟩
  rw [e.symm_apply_apply]
  exact hu _ hw

theorem loc_anti {k k' : Fld} (le : k ≤ k') (P : Ideal Zb) : loc k' P ≤ loc k P := fun _ hg =>
  ⟨hg.1, fun x => hg.2 ⟨x, le x.2⟩⟩

theorem fld_N {M : ℕ} {P : Fin M → Ideal Zb} {j : Fin M → Qb →+* Ql l} (hj : ∀ w, Ind (j w) (P w))
    {H : Fin M → Subgroup (Γ l)} (oH : ∀ w, IsOpen (H w : Set (Γ l))) (K : Fld) [FiniteDimensional ℚ K]
    (kR : Fin M → Fld) (fR : ∀ w, FiniteDimensional ℚ (kR w)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ w, loc N (P w) ≤ loc K (P w) ∧ loc N (P w) ≤ loc (kR w) (P w) ∧
      localGaloisComap (j w) N (P w) ≤ H w := by
  have hs : ∀ w, ∃ k', K ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap (j w) k' (P w) ≤ H w := fun w =>
    PadicHodge.sub_fld (hj w) K (oH w)
  choose kH hKk fH hkH using hs
  have : ∀ w, FiniteDimensional ℚ ↥(kH w ⊔ kR w : Fld) := fun w => by
    have := fH w; have := fR w; exact IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ ↥(⨆ w, (kH w ⊔ kR w) : Fld) := IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨K ⊔ ⨆ w, (kH w ⊔ kR w), IntermediateField.finiteDimensional_sup _ _, fun w => ?_⟩
  have l1 : kH w ≤ K ⊔ ⨆ w, (kH w ⊔ kR w) :=
    le_sup_left.trans ((le_iSup (fun w => kH w ⊔ kR w) w).trans le_sup_right)
  have l2 : kR w ≤ K ⊔ ⨆ w, (kH w ⊔ kR w) :=
    le_sup_right.trans ((le_iSup (fun w => kH w ⊔ kR w) w).trans le_sup_right)
  exact ⟨loc_anti le_sup_left _, loc_anti l2 _, fun g hg => hkH w (loc_anti l1 _ hg)⟩

end PeriodModule.FinitePlacesField

end
end
section

open scoped Classical
open PadicHodge

noncomputable section
namespace PeriodModule.FiniteExtensionChain
variable {l : ℕ} [Fact l.Prime]

def accumulatedField {M : ℕ} {α : Type} (Good : Fin M → PadicCoeffField l → α → PadicCoeffField l → Prop)
    (h : ∀ i (E₀ : PadicCoeffField l), FiniteDimensional ℚ_[l] E₀ → ∃ (a : α) (E : PadicCoeffField l), FiniteDimensional ℚ_[l] E ∧ E₀ ≤ E ∧ Good i E₀ a E) :
    ℕ → {E : PadicCoeffField l // FiniteDimensional ℚ_[l] E}
  | 0 => ⟨⊥, inferInstance⟩
  | i + 1 => if hi : i < M then
      ⟨Classical.choose (Classical.choose_spec (h ⟨i, hi⟩ (accumulatedField Good h i).1 (accumulatedField Good h i).2)),
        (Classical.choose_spec (Classical.choose_spec (h ⟨i, hi⟩ (accumulatedField Good h i).1 (accumulatedField Good h i).2))).1⟩
    else accumulatedField Good h i

theorem chain {M : ℕ} {α : Type} (Good : Fin M → PadicCoeffField l → α → PadicCoeffField l → Prop)
    (h : ∀ i (E₀ : PadicCoeffField l), FiniteDimensional ℚ_[l] E₀ → ∃ (a : α) (E : PadicCoeffField l), FiniteDimensional ℚ_[l] E ∧ E₀ ≤ E ∧ Good i E₀ a E) :
    ∃ (a : Fin M → α) (E₀ E : Fin M → PadicCoeffField l), (∀ i, Good i (E₀ i) (a i) (E i)) ∧
      (∀ i, FiniteDimensional ℚ_[l] (E₀ i)) ∧ (∀ i, FiniteDimensional ℚ_[l] (E i)) ∧
      ∀ i i', i < i' → E i ≤ E₀ i' := by
  set F := accumulatedField Good h
  have hF : ∀ i : Fin M, F (i.1 + 1) =
      ⟨Classical.choose (Classical.choose_spec (h i (F i).1 (F i).2)),
        (Classical.choose_spec (Classical.choose_spec (h i (F i).1 (F i).2))).1⟩ := fun i => by
    show accumulatedField Good h (i.1 + 1) = _
    rw [accumulatedField, dif_pos i.2]
  have mono : Monotone fun i => (F i).1 := by
    refine monotone_nat_of_le_succ fun i => ?_
    show (accumulatedField Good h i).1 ≤ (accumulatedField Good h (i + 1)).1
    rw [accumulatedField]
    split_ifs with hi
    · exact (Classical.choose_spec (Classical.choose_spec (h ⟨i, hi⟩ (accumulatedField Good h i).1 (accumulatedField Good h i).2))).2.1
    · exact le_rfl
  refine ⟨fun i => Classical.choose (h i (F i).1 (F i).2), fun i => (F i).1, fun i => (F (i.1 + 1)).1,
    fun i => ?_, fun i => (F i).2, fun i => (F (i.1 + 1)).2, fun i i' hii => mono (Nat.succ_le_of_lt hii)⟩
  show Good i (F i).1 _ (F (i.1 + 1)).1
  rw [hF i]
  exact (Classical.choose_spec (Classical.choose_spec (h i (F i).1 (F i).2))).2.2

end PeriodModule.FiniteExtensionChain

end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData

noncomputable section
namespace PeriodModule.GlobalPointTriple
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {K : Fld} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l} {R R' : Rep (n * 1) (Ol l)} {c : ℕ}
  {P : Ideal Zb} {j : Qb →+* Ql l} {E₀ E : PadicHodge.PadicCoeffField l} {H : Subgroup (Γ l)} {S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1}

def xs (j : Qb →+* Ql l) (H : Subgroup (Γ l)) (S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) : Fin 3 → Rep (n * 1) (Ol l) :=
  ![glb j H ((S 0).pt (fun _ => 1) 0), glb j H ((S 0).pt (fun _ => 1) 1), glb j H ((S 1).pt (fun _ => 1) 1)]

def stp (s : Fin 3) : Fin 2 × ℕ := ![((0 : Fin 2), 0), ((0 : Fin 2), 1), ((1 : Fin 2), 1)] s

theorem diagonalPoint_eq_global (s : Fin 3) : xs j H S s = glb j H ((S (stp s).1).pt (fun _ => 1) (stp s).2) := by
  fin_cases s <;> rfl

theorem stp_snd_le_one (s : Fin 3) : (stp s).2 ≤ 1 := by fin_cases s <;> simp [stp]

theorem wt_inj (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) (k : Fin 2) (e : ℕ) (δ : Γ l) (he : e ≤ 1) :
    Function.Injective ((S k).wt e δ) := by
  by_cases hB : (S k).IsB δ
  · exact ((ok.body.2.2.1 k e δ he).1 hB).injective
  · exact ((ok.body.2.2.1 k e δ he).2 hB).injective

theorem wt_off {k : Fin 2} (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) {δ : Γ l} (hB : ¬ (S k).IsB δ) :
    (S k).wt 1 δ = (S k).wt 0 δ := by
  funext i
  simp [SemistableCompatibility.WeightChangeStepData.wt, ((ok.plc.ok k).th ((S k).blk i)).2 δ hB]

theorem w_cases (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) (s : Fin 3) (δ : Γ l) :
    Finset.univ.val.map ((S (stp s).1).wt (stp s).2 δ) = μ ((δ : Ql l →+* Ql l).comp j) ∨
      Finset.univ.val.map ((S (stp s).1).wt (stp s).2 δ) = μ' ((δ : Ql l →+* Ql l).comp j) := by
  fin_cases s
  · exact Or.inr (ok.wt0 δ)
  · show Finset.univ.val.map ((S 0).wt 1 δ) = _ ∨ Finset.univ.val.map ((S 0).wt 1 δ) = _
    by_cases hB : (S 0).IsB δ
    · left
      have h1 : ¬ (S 1).IsB δ := fun h => by
        have := (ok.plc.part δ).unique hB h
        exact absurd this (by decide)
      rw [← ok.mid δ, ← wt_off ok h1, ok.wt1 δ]
    · right
      rw [wt_off ok hB, ok.wt0 δ]
  · exact Or.inl (ok.wt1 δ)

theorem boxC_xs_and_tanAt (hBL : FramedDeformation.T.BoxLaw) (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) (hj : Ind j P) {lo hi : ℤ}
    (hlh : lo ≤ hi) (hb : ∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) {k : Fld} [FiniteDimensional ℚ k]
    (hk : localGaloisComap j k P ≤ H) (s : Fin 3) :
    IsRep (loc k P) (xs j H S s) ∧ FramedDeformation.crystallineBoxCondition l (n * 1) lo hi k P (xs j H S s) ∧
      (FramedDeformation.crystallineBoxCondition l (n * 1) lo hi).TanAt k P (xs j H S s) (PerfectRingCohomology.deg l k P * (n * 1 * (n * 1 - 1) / 2)) := by
  rw [diagonalPoint_eq_global]
  obtain ⟨i1, i2, i3, i4⟩ := ok.pt (stp s).1 (stp s).2 (stp_snd_le_one s)
  refine GlobalPointTangentBox.pt_glob hBL hj i1 i2 i3 _ i4 (fun δ => ⟨_, wt_inj ok _ _ δ (stp_snd_le_one s), rfl⟩) hlh
    (fun δ y hy => ?_) hk
  rcases w_cases ok s δ with e | e <;> rw [e] at hy
  · exact hb _ y (Multiset.mem_add.2 (Or.inl hy))
  · exact hb _ y (Multiset.mem_add.2 (Or.inr hy))

end PeriodModule.GlobalPointTriple

end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData PeriodModule.GlobalPointTriple

noncomputable section
namespace PeriodModule.GlobalPointRelations
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {K : Fld} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l} {R R' : Rep (n * 1) (Ol l)} {c : ℕ}
  {P : Ideal Zb} {j : Qb →+* Ql l} {E₀ E : PadicHodge.PadicCoeffField l} {H : Subgroup (Γ l)} {S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1}

theorem diagonalPoint_glob (hBL : FramedDeformation.T.BoxLaw) (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) (hj : Ind j P) {lo hi : ℤ}
    (hlh : lo ≤ hi) (hb : ∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) (pc : DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R')
    (rep : IsRep (Gal K) R') {k' : Fld} (cr : D.cris (n * 1) l k' P R') {k : Fld} [FiniteDimensional ℚ k]
    (hk1 : loc k P ≤ loc k' P) (hk2 : loc k P ≤ loc K P) :
    IsRep (loc k P) R' ∧ FramedDeformation.crystallineBoxCondition l (n * 1) lo hi k P R' ∧
      (FramedDeformation.crystallineBoxCondition l (n * 1) lo hi).TanAt k P R' (PerfectRingCohomology.deg l k P * (n * 1 * (n * 1 - 1) / 2)) := by
  refine ⟨LocalSubgroupRestriction.isRep_le rep (hk2.trans inf_le_right), GlobalPointTangentBox.box_tan hBL hlh (LocalSubgroupRestriction.cris_le hk1 cr)
    (LocalSubgroupRestriction.dR_of_loc_le hk2 (pc P hj.max (LarsenPink.Ind.mem hj)).2) (fun j' _ y hy => hb j' y (Multiset.mem_add.2 (Or.inr hy)))
    (fun j' hj' => ?_)⟩
  obtain ⟨γ, rfl⟩ := GlobalPointTangentBox.comp_of_ind hj hj'
  exact ⟨_, wt_inj ok 0 0 γ (by norm_num), (ok.wt0 γ).symm⟩

theorem point_one_integral (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) (s : Fin 3) :
    ∀ γ ∈ H, IsIntegralInvertible ((S (stp s).1).pt (fun _ => 1) (stp s).2 γ) := (ok.pt _ _ (stp_snd_le_one s)).1

theorem relA (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) : Rel (localPullbackRep j R') (localPullbackRep j (xs j H S 0)) :=
  ok.relA.trans (LocalSubgroupRestriction.rel_pullL_glb_right (ok.pt 0 0 (by norm_num)).1 (ok.pt 0 0 (by norm_num)).2.1)

theorem relB (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) : Rel (localPullbackRep j (xs j H S 2)) (localPullbackRep j R) :=
  (LocalSubgroupRestriction.rel_pullL_glb_left (ok.pt 1 1 le_rfl).1 (ok.pt 1 1 le_rfl).2.1).trans ok.relB

end PeriodModule.GlobalPointRelations

end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData PeriodModule.GlobalPointTriple

noncomputable section
namespace PeriodModule.PointEigenvalueCharpoly
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem conj_res {P₀ : Ideal Zb} (hP₀ : P₀.IsMaximal) {j₀ j : Qb →+* Ql l} (h₀ : Ind j₀ P₀) (γ : G)
    (hj : Ind j (γ • P₀)) : ∃ s : Γ l, ∀ δ : Γ l, res j (s * δ * s⁻¹) = γ * res j₀ δ * γ⁻¹ := by
  have h' : Ind (j₀.comp ((γ⁻¹ : G) : Qb →+* Qb)) (γ • P₀) := by
    simpa using LarsenPink.Ind.comp h₀ γ⁻¹
  obtain ⟨s, hs⟩ := exists_gal (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb γ)) h' hj
  refine ⟨s, fun δ => ?_⟩
  rw [res_conj hs, show s⁻¹ * (s * δ * s⁻¹) * s = δ by group, TotallyRealModularity.H.i.res_comp j₀ γ⁻¹ δ, inv_inv]

variable {K : Fld} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l} {R R' : Rep (n * 1) (Ol l)} {c : ℕ}
  {P : Ideal Zb} {j : Qb →+* Ql l} {E₀ E : PadicHodge.PadicCoeffField l} {H : Subgroup (Γ l)} {S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1}

def pointEigenvalue (S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) (s : Fin 3) (h : Γ l) (i : Fin (n * 1)) : Ql l :=
  (((S (stp s).1).chi (stp s).2 (TupleLocalPoint.ix i) h : (Qp l)ˣ) : Qp l)

theorem charpoly_eq_prod_pointEigenvalue (ok : PlaceHypotheses K μ μ' R R' c P j E₀ H S E) (s : Fin 3) {h : Γ l} (hh : h ∈ H) :
    (gen (xs j H S s) (res j h)).val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (pointEigenvalue S s h i)) := by
  have e : gen (xs j H S s) (res j h) = localPullbackRep j (xs j H S s) h := rfl
  rw [e, diagonalPoint_eq_global, pullL_glb (GlobalPointRelations.point_one_integral ok s) hh, SemistableCompatibility.WeightChangeStepData.pt, TupleLocalPoint.sumCharTensor_one]
  exact Matrix.charpoly_diagonal _

theorem root_prod {m : ℕ} {lam : Fin m → Ql l} {x : Ql l}
    (h : (∏ i, (Polynomial.X - Polynomial.C (lam i))).IsRoot x) : ∃ i, x = lam i := by
  obtain ⟨i, -, hi⟩ := (Polynomial.isRoot_prod _ _ x).1 h
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

end PeriodModule.PointEigenvalueCharpoly

end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData PeriodModule.GlobalPointTriple PeriodModule.PointEigenvalueCharpoly

noncomputable section
namespace PeriodModule.PointEigenvalueProducts
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {K : Fld} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l} {R R' : Rep (n * 1) (Ol l)} {c M : ℕ}
  {P : Fin M → Ideal Zb} {j : Fin M → Qb →+* Ql l} {E₀ E : Fin M → PadicHodge.PadicCoeffField l} {H : Fin M → Subgroup (Γ l)}
  {S : Fin M → Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1}

theorem ix_injective₃ : Function.Injective (TupleLocalPoint.ix (n := n)) := fun a b e => by
  apply finProdFinEquiv.symm.injective
  exact Prod.ext e (Subsingleton.elim _ _)

theorem not_mem_of {F : PadicHodge.PadicCoeffField l} {a x : Ql l} (ha : a ∈ F) (ha0 : a ≠ 0) (hx : x ∉ F) :
    a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  rintro ⟨q, hq⟩
  apply hx
  have : x = algebraMap ℚ_[l] (Ql l) q * a⁻¹ := by rw [hq]; field_simp
  rw [this]
  exact F.mul_mem (F.algebraMap_mem q) (F.inv_mem ha)

theorem lam_ne (S₀ : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) (s : Fin 3) (h : Γ l) (i : Fin (n * 1)) : pointEigenvalue S₀ s h i ≠ 0 :=
  Units.ne_zero _

theorem prod_two (ok : ∀ w, PlaceHypotheses K μ μ' R R' c (P w) (j w) (E₀ w) (H w) (S w) (E w))
    (mono : ∀ w w', w < w' → E w ≤ E₀ w') (w w' : Fin M) {h h' : Γ l} (hh : h ∈ H w) (hh' : h' ∈ H w')
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (dg : Deg h 0 d) (dg' : Deg h' 0 d') (s : Fin 3) (a b : Fin (n * 1)) :
    pointEigenvalue (S w) s h a * pointEigenvalue (S w') s h' b ∉ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  rcases lt_trichotomy w w' with hlt | rfl | hgt
  · exact not_mem_of (mono w w' hlt ((ok w).val _ _ (stp_snd_le_one s) _ h hh)) (lam_ne _ _ _ _)
      ((ok w').prod (stp s).1 (stp s).1 (stp s).2 (stp s).2 h' h' d' d' (stp_snd_le_one s) (stp_snd_le_one s) hh' hh' hd' hd' dg' dg'
        (TupleLocalPoint.ix b) (TupleLocalPoint.ix b)).1
  · rintro ⟨q, hq⟩
    apply ((ok w).prod (stp s).1 (stp s).1 (stp s).2 (stp s).2 h h' d d' (stp_snd_le_one s) (stp_snd_le_one s) hh hh' hd hd' dg dg'
      (TupleLocalPoint.ix a) (TupleLocalPoint.ix b)).2
    rw [Units.val_mul]
    show pointEigenvalue (S w) s h a * pointEigenvalue (S w) s h' b ∈ E₀ w
    rw [← hq]
    exact (E₀ w).algebraMap_mem q
  · rw [mul_comm]
    exact not_mem_of (mono w' w hgt ((ok w').val _ _ (stp_snd_le_one s) _ h' hh')) (lam_ne _ _ _ _)
      ((ok w).prod (stp s).1 (stp s).1 (stp s).2 (stp s).2 h h d d (stp_snd_le_one s) (stp_snd_le_one s) hh hh hd hd dg dg
        (TupleLocalPoint.ix a) (TupleLocalPoint.ix a)).1

end PeriodModule.PointEigenvalueProducts

end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData PeriodModule.GlobalPointTriple PeriodModule.PointEigenvalueCharpoly PeriodModule.PointEigenvalueProducts

noncomputable section
namespace PeriodModule.DiagonalGenericityClause
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {K : Fld} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l} {R R' : Rep (n * 1) (Ol l)} {c M : ℕ}
  {P : Fin M → Ideal Zb} {j : Fin M → Qb →+* Ql l} {E₀ E : Fin M → PadicHodge.PadicCoeffField l} {H : Fin M → Subgroup (Γ l)}
  {S : Fin M → Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1}

theorem gen_clause (hED : EpsDeg l) (ok : ∀ w, PlaceHypotheses K μ μ' R R' c (P w) (j w) (E₀ w) (H w) (S w) (E w))
    (mono : ∀ w w', w < w' → E w ≤ E₀ w') (hj : ∀ w, Ind (j w) (P w)) :
    ∀ (T : Type) [Fintype T] (v : T → Fin M) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, P (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N,
        (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t s, ∃ lam : Fin (n * 1) → Ql l,
          (gen (xs (j (v t)) (H (v t)) (S (v t)) s) (γ t * g * (γ t)⁻¹)).val.charpoly =
            ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n * 1) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, (gen (xs (j (v t')) (H (v t')) (S (v t')) s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  intro T _ v γ P₀ N fdN hP₀ hl₀ hv
  obtain ⟨j₀, h₀⟩ := LarsenPink.exists_ind hP₀ hl₀
  have hc : ∀ t, ∃ σ : Γ l, ∀ δ, res (j (v t)) (σ * δ * σ⁻¹) = γ t * res j₀ δ * (γ t)⁻¹ := fun t =>
    conj_res hP₀ h₀ (γ t) (by rw [← hv t]; exact hj (v t))
  choose σ hσ using hc
  let U : Subgroup (Γ l) := localGaloisComap j₀ N P₀ ⊓ ⨅ t, EichlerShimuraIwahori.LocalPropertyConjugation.cj (σ t) (H (v t))
  have oU : IsOpen (U : Set (Γ l)) := by
    show IsOpen ((localGaloisComap j₀ N P₀ : Set (Γ l)) ∩ ((⨅ t, EichlerShimuraIwahori.LocalPropertyConjugation.cj (σ t) (H (v t)) : Subgroup (Γ l)) : Set (Γ l)))
    rw [Subgroup.coe_iInf]
    exact (LarsenPink.isOpen_localGaloisSubgroup h₀ N).inter (isOpen_iInter_of_finite fun t => EichlerShimuraIwahori.LocalPropertyConjugation.isOpen_conjSubgroup_galois (ok (v t)).op)
  obtain ⟨δ₀, hU, d, hd, dg, he⟩ := hED U oU
  have hU1 : δ₀ ∈ localGaloisComap j₀ N P₀ := (Subgroup.mem_inf.1 hU).1
  have hU2 : ∀ t, σ t * δ₀ * (σ t)⁻¹ ∈ H (v t) := fun t =>
    EichlerShimuraIwahori.LocalPropertyConjugation.mem_conjSubgroup_galois_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hU).2 t)
  have epsg : eps l (res j₀ δ₀) = ((epsL δ₀ : (Qp l)ˣ) : Ql l) := PadicHodge.eps_res j₀ δ₀
  refine ⟨res j₀ δ₀, hU1, fun i hi e => he i hi (Units.ext (by rw [Units.val_pow_eq_pow_val, ← epsg, e]; rfl)),
    fun t s => ?_⟩
  have key : γ t * res j₀ δ₀ * (γ t)⁻¹ = res (j (v t)) (σ t * δ₀ * (σ t)⁻¹) := (hσ t δ₀).symm
  have dgh : Deg (σ t * δ₀ * (σ t)⁻¹) 0 d := EichlerShimuraIwahori.LocalPropertyConjugation.deg_conj.2 dg
  have eh : epsL (σ t * δ₀ * (σ t)⁻¹) = epsL δ₀ := SemistableCompatibility.CyclotomicModPSquared.epsL_conj _ _
  refine ⟨pointEigenvalue (S (v t)) s (σ t * δ₀ * (σ t)⁻¹), by rw [key]; exact charpoly_eq_prod_pointEigenvalue (ok (v t)) s (hU2 t), ?_, ?_⟩
  · intro a b e _ hab heq
    apply (ok (v t)).body.2.2.2.2.2.2.1 (stp s).1 (stp s).2 _ d (stp_snd_le_one s) (hU2 t) hd dgh (by rwa [eh])
      (TupleLocalPoint.ix a) (TupleLocalPoint.ix b) e (hab.imp (fun h' e' => h' (ix_injective₃ e')) id)
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, eh, ← epsg]
    exact heq
  · intro a t' x hx
    rw [(hσ t' δ₀).symm, charpoly_eq_prod_pointEigenvalue (ok (v t')) s (hU2 t')] at hx
    obtain ⟨b, rfl⟩ := root_prod hx
    exact prod_two ok mono (v t) (v t') (hU2 t) (hU2 t') hd hd dgh (EichlerShimuraIwahori.LocalPropertyConjugation.deg_conj.2 dg) s a b

end PeriodModule.DiagonalGenericityClause

end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData PeriodModule.GlobalPointTriple

noncomputable section
namespace PeriodModule

theorem dgGlob : DiagonalGlobalOfLocal := by
  intro hDL hED hFC hBL l n _ K μ μ' R R' lo hi hn fdK repR repR' pcR pcR' reg nbR nbR' hb c
  have := fdK
  obtain ⟨M, P, hP, hu⟩ := FinitePlacesField.places_fin (l := l) K fdK
  have hjx : ∀ w, ∃ j : Qb →+* Ql l, Ind j (P w) := fun w => LarsenPink.exists_ind (hP w).1 (hP w).2
  choose j hj using hjx
  obtain ⟨a, E₀, E, ok, -, -, mono⟩ := FiniteExtensionChain.chain (l := l) (α := Subgroup (Γ l) × (Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1))
    (fun w E₀ a E => PlaceHypotheses K μ μ' R R' c (P w) (j w) E₀ a.1 a.2 E)
    (fun w E₀ fd => by
      have := fd
      obtain ⟨H, S, E, fdE, le, ok⟩ := PlaceDataConstruction.place (hDL l) hn c pcR pcR' nbR nbR' (hj w) E₀
      exact ⟨(H, S), E, fdE, le, ok⟩)
  have hR : ∀ w, ∃ k', K ≤ k' ∧ FiniteDimensional ℚ k' ∧ D.cris (n * 1) l k' (P w) R' := fun w =>
    (pcR' (P w) (hP w).1 (hP w).2).1
  choose kR _ fR cR using hR
  obtain ⟨N, fdN, hN⟩ := FinitePlacesField.fld_N hj (fun w => (ok w).op) K kR fR
  have := fdN
  have hlh : lo ≤ hi := by
    obtain ⟨P0, hP0, hl0⟩ := EichlerShimuraIwahori.PlacesOverPrimeRepresentatives.max_over (Fact.out : l.Prime)
    obtain ⟨j0, -⟩ := LarsenPink.exists_ind hP0 hl0
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (μ j0).card by rw [(reg j0).2]; omega)
    obtain ⟨h1, h2⟩ := hb j0 x (Multiset.mem_add.2 (Or.inl hx))
    exact h1.trans h2
  have gc := DiagonalGenericityClause.gen_clause (hED l) (H := fun w => (a w).1) (S := fun w => (a w).2) ok mono hj
  refine ⟨Fin M, inferInstance, P, j, fun w => (a w).1, fun w => (a w).2, fun w => xs (j w) (a w).1 (a w).2,
    fun w => ⟨(hP w).1, hj w, (ok w).le, (ok w).plc⟩, hu, fun w => ⟨?_, ?_⟩, fun w δ => ⟨?_, ?_, ?_⟩, ?_, ?_,
    ⟨N, fdN, ?_⟩, ?_, ?_⟩
  · intro k hk
    obtain rfl : k = 0 := Fin.ext hk
    exact real_glb_of_itg ((ok w).pt 0 0 (by norm_num)).1
  · intro k
    fin_cases k
    · exact real_glb_of_itg ((ok w).pt 0 1 le_rfl).1
    · exact real_glb_of_itg ((ok w).pt 1 1 le_rfl).1
  · intro k hk
    obtain rfl : k = 0 := Fin.ext hk
    exact (ok w).wt0 δ
  · intro k hk
    obtain rfl : k = 1 := Fin.ext (by omega)
    exact (ok w).wt1 δ
  · intro k k' hk
    obtain rfl : k = 0 := Fin.ext (by have := k'.2; omega)
    obtain rfl : k' = 1 := Fin.ext (by omega)
    exact (ok w).mid δ
  · exact hFC l (n * 1) lo hi (Fin M) N P (fun _ => R') (fun w => xs (j w) (a w).1 (a w).2 0) hlh fun w =>
      ⟨(boxC_xs_and_tanAt hBL (ok w) (hj w) hlh hb (hN w).2.2 0).1,
        (GlobalPointRelations.diagonalPoint_glob hBL (ok w) (hj w) hlh hb pcR' repR' (cR w) (hN w).2.1 (hN w).1).2.1,
        ⟨fdN, (hP w).1, (hP w).2⟩,
        (GlobalPointRelations.diagonalPoint_glob hBL (ok w) (hj w) hlh hb pcR' repR' (cR w) (hN w).2.1 (hN w).1).1,
        ⟨j w, hj w, GlobalPointRelations.relA (ok w)⟩⟩
  · exact hFC l (n * 1) lo hi (Fin M) N P (fun w => xs (j w) (a w).1 (a w).2 2) (fun _ => R) hlh fun w =>
      ⟨LocalSubgroupRestriction.isRep_le repR ((hN w).1.trans inf_le_right),
        (boxC_xs_and_tanAt hBL (ok w) (hj w) hlh hb (hN w).2.2 2).2.1,
        ⟨fdN, (hP w).1, (hP w).2⟩,
        (boxC_xs_and_tanAt hBL (ok w) (hj w) hlh hb (hN w).2.2 2).1,
        ⟨j w, hj w, GlobalPointRelations.relB (ok w)⟩⟩
  · intro w k fdk hk σ hσ
    have := fdk
    have hkl : loc k (P w) ≤ loc N (P w) := fun g hg => ⟨hg.1, hk hg⟩
    rcases hσ with rfl | ⟨s, rfl⟩
    · exact GlobalPointRelations.diagonalPoint_glob hBL (ok w) (hj w) hlh hb pcR' repR' (cR w) (hkl.trans (hN w).2.1)
        (hkl.trans (hN w).1)
    · exact boxC_xs_and_tanAt hBL (ok w) (hj w) hlh hb (fun g hg => (hN w).2.2 (hkl hg)) s
  · intro T _ v γ P₀ N' fd hP₀ hl₀ hv
    exact gc T v γ P₀ N' fd hP₀ hl₀ hv
  · intro w
    exact (ok w).body

end PeriodModule

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace FrobeniusNormComputation
variable {p : ℕ} [Fact p.Prime]

theorem sum_ind {H : Subgroup (Γ p)} {T : Finset (Γ p)} (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') (δ₀ : Γ p) :
    ∑ δ ∈ T, (if Classicality.SameFixedFieldEmbedding H δ δ₀ then (-1 : ℤ) else 0) = -1 := by
  obtain ⟨r, ⟨hr, hs⟩, hu⟩ := hT δ₀
  rw [Finset.sum_eq_single r]
  · rw [if_pos (EmbeddingFiberProduct.sameEmbedding_symm_of hs)]
  · intro b hb hbr
    rw [if_neg (fun k => hbr (hu b ⟨hb, EmbeddingFiberProduct.sameEmbedding_symm_of k⟩))]
  · intro h'
    exact absurd hr h'

theorem norm_a {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    {T : Finset (Γ p)} (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') {δ₀ : Γ p} {η : Γ p → (OE E)ˣ} {a ϖ : Qp p}
    (hc : Classicality.IsCrystallineCharacter H f η a⁻¹ (fun δ => if Classicality.SameFixedFieldEmbedding H δ δ₀ then (-1 : ℤ) else 0))
    (hn : ‖ϖ‖ ^ T.card = ‖(p : Qp p)‖ ^ f) : ‖a‖ = ‖ϖ‖ := by
  have hw : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → (if Classicality.SameFixedFieldEmbedding H δ δ₀ then (-1 : ℤ) else 0) =
      (if Classicality.SameFixedFieldEmbedding H δ' δ₀ then (-1 : ℤ) else 0) := fun δ δ' hs => by
    by_cases k : Classicality.SameFixedFieldEmbedding H δ δ₀
    · rw [if_pos k, if_pos (EmbeddingFiberProduct.sameEmbedding_trans_of (EmbeddingFiberProduct.sameEmbedding_symm_of hs) k)]
    · rw [if_neg k, if_neg (fun k' => k (EmbeddingFiberProduct.sameEmbedding_trans_of hs k'))]
  have sl := CharacterWeightSlope.slope_w (EichlerShimuraIwahori.slope1T p) hH hf hc.2.1 hc.2.2.1 hT _ hw hc.2.2.2
  rw [sum_ind hT δ₀, mul_neg_one, zpow_neg, zpow_natCast, norm_inv, inv_pow, inv_inj] at sl
  obtain ⟨r, ⟨hr, -⟩, -⟩ := hT δ₀
  have N0 : T.card ≠ 0 := Finset.card_ne_zero.2 ⟨r, hr⟩
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) N0).1 (sl.trans hn.symm)

end FrobeniusNormComputation

theorem crystallineFrobeniusCongruence_of (p : ℕ) [Fact p.Prime] (hCr : CrystallineFormsOverFiniteExtension p) : CrystallineFrobeniusCongruence p := by
  intro c H θ bθ d hH hθ hc H'' f T ϖ hle hH'' hf hT hϖ hn
  obtain ⟨x, j, e, h, rfl⟩ := OpenSubgroupDecompositionGroup.setup H'' hH''
  obtain ⟨π, ψ, f₀, w, cc, rc, hq, w1, w2⟩ := LocalCoefficients.Gal.lt_char h
  obtain rfl := PlaceOverPointData.f_eq h hq hf
  have rc' := OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have o := ClassFieldsTheory.LA.opH h
  have hθ'' : SemistableCompatibility.IsIntegralCrystallineCharacter (localGaloisComap j x.k x.P) θ bθ d :=
    ⟨CrystallineDataRestriction.crys_res hθ.1 hle hH'', DeRhamReciprocity.F.BlockSumRelation.BlockSumAdditivity.integralLocalRep_mono hle hθ.2.1, hθ.2.2.1, hθ.2.2.2.1,
      fun H' hH' o' f' hf' => hθ.2.2.2.2 H' (hH'.trans hle) o' f' hf'⟩
  obtain ⟨E, fd, ψE, -, hB, hE⟩ := hCr 1 _ f₀ ⊥ (fun _ => θ) (fun _ => bθ) (fun _ => d) o hf (fun _ => hθ'')
  obtain ⟨h0, hv⟩ := hE 0
  choose A hA using WeightZeroCharacterProduct.crystalline_conjugate_weight_neg_one h cc hB w w2 rc' hf
  have hAv : ∀ δ, A δ = (δ (e π))⁻¹ := fun δ => CharacterFrobeniusScalar.chi_A h cc hB δ w w2 w1 hf.1 (hA δ)
  have hd : ∀ δ δ', Classicality.SameFixedFieldEmbedding (localGaloisComap j x.k x.P) δ δ' → d δ = d δ' := fun δ δ' hs =>
    SameEmbeddingWeights.weight_eq_of_sameEmbedding (PhiModuleTheory.T.deRhamBasis_laws p) (PhiModuleTheory.T.lawSMain p) o h0.2.1.1 h0.2.2.2 hs
  have P := WeightZeroCharacterProduct.crystalline_mul_prod_zpow d h0 hA T
  rw [WeightZeroCharacterProduct.wt_zero hT hd] at P
  obtain ⟨⟨u, hu, hPu⟩, -⟩ := crysUnr p hB o hf P
  have h1A := hA 1
  rw [hAv 1, AlgEquiv.one_apply] at h1A
  have nπ : ‖e π‖ = ‖ϖ‖ := FrobeniusNormComputation.norm_a o hf.1 hT h1A hn
  have π0 : e π ≠ 0 := (map_ne_zero e).2 π.ne_zero
  have ϖ0 : ϖ ≠ 0 := norm_ne_zero_iff.1 (by rw [← nπ]; exact norm_ne_zero_iff.2 π0)
  set v := ϖ / e π with hvdef
  have v0 : v ≠ 0 := div_ne_zero ϖ0 π0
  have vfix : ∀ g ∈ localGaloisComap j x.k x.P, g v = v := fun g hg => by
    rw [hvdef, map_div₀, hϖ g hg, (mem_decompositionSubgroup_iff_fixes h).1 hg π]
  have v1 : ‖v‖ = 1 := by rw [hvdef, norm_div, nπ, div_self (norm_ne_zero_iff.2 ϖ0)]
  obtain ⟨g₁, hg₁, dg₁⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex o hf
  have n1 : ‖e (ψ g₁)‖ = 1 := by simpa using (CrystallineCharacterPower.chi_hf h cc hB 1 g₁ hg₁).2
  have ψ0 : e (ψ g₁) ≠ 0 := cc.ne hg₁
  obtain ⟨γ, hγ, dγ, hψγ⟩ := UnitValueSurjectivity.exists_inertia_map_eq_unit h rc' (a := v * (e (ψ g₁))⁻¹)
    (fun g hg => by rw [map_mul, map_inv₀, vfix g hg, (mem_decompositionSubgroup_iff_fixes h).1 hg (ψ g₁)])
    (by rw [norm_mul, norm_inv, v1, n1]; norm_num)
  have hg : γ * g₁ ∈ localGaloisComap j x.k x.P := mul_mem hγ hg₁
  have dg : Deg (γ * g₁) 0 f₀ := SemistableCompatibility.FrobeniusElementResidueDegree.deg_mul dγ dg₁
  have ψg : e (ψ (γ * g₁)) = v := by rw [cc.mul γ hγ g₁ hg₁, hψγ, inv_mul_cancel_right₀ ψ0]
  let φ : (OE E)ˣ →* (Qp p)ˣ := Units.map (OE E).val.toMonoidHom
  have e1 := congrArg (fun u' => ((φ u' : (Qp p)ˣ) : Qp p)) (hPu _ hg)
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, map_mul, map_prod, map_zpow, Units.val_mul,
    Units.coe_prod, Units.val_zpow_eq_zpow_val] at e1
  have k1 : ((φ (ψE 0 (γ * g₁)) : (Qp p)ˣ) : Qp p) = θ (γ * g₁) := hv _ hg
  have k2 : ∀ δ, ((φ (CrystallineCharacterPower.chi h cc hB δ (γ * g₁)) : (Qp p)ˣ) : Qp p) = δ v := fun δ => by
    rw [← ψg]; exact CrystallineCharacterPower.chi_val h cc hB δ hg
  rw [k1, Finset.prod_congr rfl (fun δ _ => by rw [k2])] at e1
  have e2 : ((φ (u (γ * g₁)) : (Qp p)ˣ) : Qp p) = bθ ^ f₀ * ∏ δ ∈ T, A δ ^ d δ := hu.2.2 _ hg dg
  have K := e1.trans e2
  have hprod : ∏ δ ∈ T, A δ ^ d δ = (∏ δ ∈ T, (δ (e π)) ^ d δ)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun δ _ => by rw [hAv δ, inv_zpow]
  rw [hprod] at K
  have P1 : ∏ δ ∈ T, (δ (e π)) ^ d δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun δ _ => zpow_ne_zero _ ((map_ne_zero δ).2 π0)
  have P2 : ∏ δ ∈ T, (δ v) ^ d δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun δ _ => zpow_ne_zero _ ((map_ne_zero δ).2 v0)
  have K' := (mul_inv_eq_iff_eq_mul₀ P1).1 K.symm
  have eϖ : ϖ = e π * v := by rw [hvdef, mul_div_cancel₀ _ π0]
  have key : bθ ^ f₀ / ∏ δ ∈ T, (δ ϖ) ^ d δ = θ (γ * g₁) := by
    rw [eϖ]
    simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]
    rw [div_eq_iff (mul_ne_zero P1 P2), K']
    ring
  rw [key]
  exact hc _ (hle hg)

theorem crystallineFrobeniusCongruence_holds (p : ℕ) [Fact p.Prime] : CrystallineFrobeniusCongruence p := crystallineFrobeniusCongruence_of p (crystallineFormsOverFiniteExtension_holds p)
end PeriodModule

end
end
section

namespace PeriodModule

theorem diagLoc_of_diagonalStepGenericFrobenius (p : ℕ) [Fact p.Prime] (hOk : DiagonalStepGenericFrobenius p) : DiagLoc p :=
  DiagonalLocalAssembly.diagLoc_of (existsOpenSubgroupTwoEmbeddings_holds p) (sortingNoBreak_holds p) (crystallineCharactersWithWeights_holds p) (characterProductRestriction_holds p) (crystallineFormsOverFiniteExtension_holds p)
    (genericUnramifiedTwists_of_crystallineForms p (crystallineFormsOverFiniteExtension_holds p)) hOk (diagonalAdmissibleOrders_holds p) (diagonalPointsRelated_of_hodgeTate p (hodgeTateWeightsCharacterSum_holds p)) (crystallineCharacterUnitCongruence_holds p) (crystallineFrobeniusCongruence_holds p)
    (hodgeTateWeightsEmbeddingInvariant_holds p) (hodgeTateWeightsCharacterSum_holds p)

theorem diagLocHolds (p : ℕ) [Fact p.Prime] : DiagLoc p := diagLoc_of_diagonalStepGenericFrobenius p (diagonalStepGenericFrobenius_of_characterProduct p (characterProductRestriction_holds p))

end PeriodModule
end
section

namespace PeriodModule

theorem diagEx : DiagEx :=
  dgGlob (fun p _ => diagLocHolds p) (fun p _ => epsDegHolds p) FramedDeformation.famCr FramedDeformation.boxLaw_holds

theorem atPWCr_holds : SemistableCompatibility.T.CrystallineWeightChangeAtP := atPWCr_of_diagEx diagEx

end PeriodModule

end
