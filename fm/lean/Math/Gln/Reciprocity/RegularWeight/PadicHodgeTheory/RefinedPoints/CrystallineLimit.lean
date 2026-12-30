import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.TorsionLimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
section

open scoped Matrix Classical
open PadicHodge Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace LimitCrystallineDeterminant
variable {p : ℕ} [Fact p.Prime]
open MatrixUnitVectors DeterminantDeRhamWeights DeterminantRelationCoefficients DeterminantWeightBound

theorem exists_frobenius_matrix_det (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f N : ℕ} {σ : LRep p N} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hc : Crys H σ) :
    ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix H σ f A ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (detCharacter₂ σ) f (Matrix.scalar (Fin 1) A.det) ∧ Crys H (detCharacter₂ σ) := by
  obtain ⟨A, hA⟩ := hL.ex N H σ f hf hc
  have h1 := hL.det N H σ (detCharacter₂ σ) f A (fun g _ => detCharacter_val_zero_zero σ g) hA
  exact ⟨A, hA, h1, crystalline_of_frobeniusMatrix (isRep_detCharacter₂ hc.1) h1⟩

section
variable {H : Subgroup (Γ p)} {f N : ℕ} {ρ : LRep p N} {W : Γ p → Fin N → ℤ} {κ : Qp p} {a : ℕ → Qp p} {lo hi : ℤ}

theorem crystalline_weights_Icc_of_relations (hTL : FramedDeformation.CrystallineBox.TorsionCrystallineLiu p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hρ : Classicality.IsIntegralRepOverFiniteExt H ρ) (hlh : lo ≤ hi)
    (hW : ∀ δ l, lo ≤ W δ l ∧ W δ l ≤ hi) (hrel : Classicality.IsRelationLimit H ρ a (Classicality.IsCrystallineKilledByPolynomial H f W κ)) :
    PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi) := by
  refine hTL N lo hi H ρ hlh hρ.1 (fun g hg s t => (hρ.2.1 g hg s t).1) fun m s x hx => ?_
  obtain ⟨J, hJ, σ, b, hΦ, hr⟩ := GroupRingRelationBound.relations_as_finset_sums hrel m
  exact ⟨J × Fin s × Fin N, inferInstance, fun _ => N, fun j => σ j.1, fun j => slotBasisVector j, H, subset_rfl, subset_closure,
    fun j => ⟨⟨(hΦ j.1).2.1, wt_of hD (hΦ j.1).1.1 (hΦ j.1).2.2.1 fun δ l => hW δ l⟩,
      fun g hg s t => ((hΦ j.1).1.2.1 g hg s t).1, fun i l => norm_unitVector_le_one j i l⟩,
    fun c hc h0 => norm_sum_mulVec_le σ b ρ a m (fun S y hy => (hr S y hy).1) x hx c hc h0⟩

theorem limit_killed_by_frobenius_poly (hTLE : EichlerShimuraIwahori.TorsionLimitEigenvalues p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hf : PeriodModule.RDx H f) (hρ : Classicality.IsIntegralRepOverFiniteExt H ρ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (hlh : lo ≤ hi) (hW : ∀ δ l, lo ≤ W δ l ∧ W δ l ≤ hi) (hrel : Classicality.IsRelationLimit H ρ a (Classicality.IsCrystallineKilledByPolynomial H f W κ)) :
    EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f (N + 1) a := by
  refine hTLE N lo hi f (N + 1) H ρ a hlh hρ.1 (fun g hg s t => (hρ.2.1 g hg s t).1) hf.1 ha fun m s x hx => ?_
  obtain ⟨J, hJ, σ, b, hΦ, hr⟩ := GroupRingRelationBound.relations_as_finset_sums hrel m
  exact ⟨J × Fin s × Fin N, inferInstance, fun _ => N, fun j => σ j.1, fun j => slotBasisVector j, fun j => b j.1, H, subset_rfl,
    subset_closure, fun j => ⟨⟨(hΦ j.1).2.1, wt_of hD (hΦ j.1).1.1 (hΦ j.1).2.2.1 fun δ l => hW δ l⟩,
      fun g hg s t => ((hΦ j.1).1.2.1 g hg s t).1, fun i l => norm_unitVector_le_one j i l, (hΦ j.1).2.2.2.2.2.1,
      (hΦ j.1).2.2.2.1⟩,
    fun c hc h0 => norm_sum_monomial_smul_mulVec_le σ b ρ a m (fun S y hy => (hr S y hy).1) x hx c hc h0⟩

theorem norm_coefficient_le_one {N : ℕ} {c0 : Qp p} (hc : ‖c0‖ ≤ 1) {v : ℕ → Qp p} (hv : ∀ e, ‖v e‖ ≤ 1) (e : ℕ) :
    ‖coefD N c0 v e‖ ≤ 1 := by
  unfold coefD; split_ifs
  · rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hv 0)
  · exact hv N
  · simp

theorem mul_det_frobeniusMatrix_eq (hTLE : EichlerShimuraIwahori.TorsionLimitEigenvalues p) (hL : EichlerShimuraIwahori.Laws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hH : IsOpen (H : Set (Γ p))) (hf : PeriodModule.RDx H f)
    (hρ : Classicality.IsIntegralRepOverFiniteExt H ρ) (ha : ∀ e, ‖a e‖ ≤ 1) (haN : a N = κ)
    (hlh : lo ≤ hi) (hW : ∀ δ l, lo ≤ W δ l ∧ W δ l ≤ hi) (hrel : Classicality.IsRelationLimit H ρ a (Classicality.IsCrystallineKilledByPolynomial H f W κ))
    {A : Matrix (Fin N) (Fin N) (Qp p)} (hA : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : κ * A.det = (-1) ^ N * a 0 := by
  set c0 : Qp p := -(-1) ^ N with hc0d
  have hc0 : ‖c0‖ ≤ 1 := by simp [c0]
  have hlh' : (N : ℤ) * lo ≤ N * hi := mul_le_mul_of_nonneg_left hlh (Nat.cast_nonneg N)
  have kil : EichlerShimuraIwahori.ScalarFrobeniusSumKills H (detCharacter₂ ρ) f 2 (coefD N c0 a) := by
    refine hTLE 1 (N * lo) (N * hi) f 2 H (detCharacter₂ ρ) (coefD N c0 a) hlh' (isRep_detCharacter₂ hρ.1)
      (isIntegralRep_detCharacter fun g hg s t => (hρ.2.1 g hg s t).1) hf.1 (norm_coefficient_le_one hc0 ha) fun m s x hx => ?_
    obtain ⟨J, hJ, σ, b, hΦ, hr⟩ := GroupRingRelationBound.relations_as_finset_sums hrel m
    have hj : ∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (detCharacter₂ (σ j)) (Set.Icc (N * lo) (N * hi)) ∧ EichlerShimuraIwahori.ScalarFrobeniusSumKills H (detCharacter₂ (σ j)) f 2 (coefD N c0 (b j)) := by
      intro j
      obtain ⟨Aj, hAj, hFj, hCj⟩ := exists_frobenius_matrix_det hL hf.1 (hΦ j).2.1
      refine ⟨⟨hCj, wt_of hD (isRep_detCharacter₂ (hΦ j).1.1) (fun δ => deRhamBasis_det ((hΦ j).2.2.1 δ)) fun δ l => ?_⟩,
        (kilC_coefD_iff_linear_relation hL hH hf.1 hFj N c0 (b j)).2 ?_⟩
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        exact sum_bd _ (hW δ)
      · have e1 := (hΦ j).2.2.2.2.2.2 Aj hAj
        rw [(hΦ j).2.2.2.2.1, hc0d, mul_comm, e1]; ring
    exact ⟨J × Fin s × Fin 1, inferInstance, fun _ => 1, fun j => detCharacter₂ (σ j.1), fun j => slotBasisVector j,
      fun j => coefD N c0 (b j.1), H, subset_rfl, subset_closure,
      fun j => ⟨(hj j.1).1, isIntegralRep_detCharacter fun g hg s t => ((hΦ j.1).1.2.1 g hg s t).1, fun i l => norm_unitVector_le_one j i l,
        norm_coefficient_le_one hc0 (hΦ j.1).2.2.2.2.2.1, (hj j.1).2⟩,
      fun c hc h0 => norm_sum_monomial_smul_mulVec_le (fun j => detCharacter₂ (σ j)) (fun j => coefD N c0 (b j)) (detCharacter₂ ρ) (coefD N c0 a) m
        (detRel σ b ρ a m hc0 fun S y hy => (hr S y hy).2) x hx c hc h0⟩
  have hF := hL.det N H ρ (detCharacter₂ ρ) f A (fun g _ => detCharacter_val_zero_zero ρ g) hA
  have := (kilC_coefD_iff_linear_relation hL hH hf.1 hF N c0 a).1 kil
  rw [haN, hc0d] at this
  linear_combination this

end
end LimitCrystallineDeterminant
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace LimitWeightTwist
variable {p : ℕ} [Fact p.Prime]

theorem isHodgeTateLocal_of_crystalline₄ {H : Subgroup (Γ p)} {n : ℕ} {ρ : LRep p n} (h : Crys H ρ) : IsHodgeTateLocal H ρ :=
  (local_admissibility_laws p).hodgeTateOfDeRham n H ρ ((local_admissibility_laws p).cris_dR n H ρ h)

theorem crystalline_weights_twist {H : Subgroup (Γ p)} {n : ℕ} {ρ : LRep p n} {lo hi : ℤ} (hlh : lo ≤ hi)
    (h : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi)) : PerfectRingCohomology.IsCrystallineWithWeights H (twL lo ρ) (Set.Icc 0 ((hi - lo).toNat : ℤ)) := by
  have e := (local_admissibility_laws p).twist n H ρ (twL lo ρ) lo (fun g _ => tateTwist_val lo ρ g)
  refine ⟨e.1 h.1, fun γ i hi' => ?_⟩
  rw [e.2.2.2 γ i] at hi'
  have := h.2 γ (i + lo) hi'
  rw [Int.toNat_of_nonneg (by omega)]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem mem_weights_of_relations (hSet : NonPolarizableAndCovers.LimitWeightsInSet p) (hSen : NonPolarizableAndCovers.SenCrystallineLattices p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {n : ℕ}
    {ρ : LRep p n} {lo hi : ℤ} (hlh : lo ≤ hi) (hc : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi)) (hI : IsIntegralRepOn H ρ) {γ : Γ p}
    {M : Multiset ℤ} (hM : HasHT H ρ γ M) {Ws : Finset ℤ}
    (hrel : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (σ : J → LRep p n),
      (∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ ∃ M', HasHT H (σ j) γ M' ∧ ∀ x ∈ M', x ∈ Ws) ∧
      ∀ (S : Finset (Γ p)) (y : Γ p → Qp p), (∀ g ∈ S, g ∈ H ∧ ‖y g‖ ≤ 1) →
        (∀ j, ∑ g ∈ S, y g • (σ j g).val = 0) → ∀ s t, ‖(∑ g ∈ S, y g • (ρ g).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m) :
    ∀ x ∈ M, x ∈ Ws := by
  set h := (hi - lo).toNat
  obtain ⟨hC, hIn⟩ := hSen H h hH
  have tw_eq : ∀ (τ : LRep p n) (c : Γ p →₀ Qp p), (c.sum fun g a => a • (twL lo τ g).val) =
      ∑ g ∈ c.support, (c g * ((epsL g ^ lo : (Qp p)ˣ) : Qp p)) • (τ g).val := by
    intro τ c
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun g _ => by rw [tateTwist_val, smul_smul]
  have key := hSet n H (fun N ρ => BreuilKisin.IsCrystallineWithBasis H ρ h) (twL lo ρ) γ (M.map (· - lo)) (Ws.image (· - lo)) 1 hH hC
    (hIn n _ (hI.tw lo) (crystalline_weights_twist hlh hc)) (isHodgeTateLocal_of_crystalline₄ (crystalline_weights_twist hlh hc).1) (hasHT_of_epsL_zpow_twist (local_admissibility_laws p) lo (fun g _ => tateTwist_val lo ρ g) hM)
    one_ne_zero fun m => by
      obtain ⟨J, hJ, σ, hσ, hr⟩ := hrel m
      refine ⟨J, hJ, fun _ => n, fun j => twL lo (σ j), fun j => ?_, fun c hc h0 s t => ?_⟩
      · obtain ⟨h1, h2, M', h3, h4⟩ := hσ j
        refine ⟨hIn n _ (h2.tw lo) (crystalline_weights_twist hlh h1), isHodgeTateLocal_of_crystalline₄ (crystalline_weights_twist hlh h1).1, M'.map (· - lo),
          hasHT_of_epsL_zpow_twist (local_admissibility_laws p) lo (fun g _ => tateTwist_val lo (σ j) g) h3, fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact Finset.mem_image_of_mem _ (h4 y hy)
      · rw [one_smul, tw_eq]
        refine hr c.support _ (fun g hg => ⟨(hc g hg).1, ?_⟩) (fun j => ?_) s t
        · rw [norm_mul, norm_eps, mul_one]; exact (hc g hg).2
        · rw [← tw_eq]; exact h0 j
  intro x hx
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (key (x - lo) (Multiset.mem_map_of_mem _ hx))
  have : y = x := by linarith
  exact this ▸ hy

end LimitWeightTwist
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace LimitHodgeTateWeights
variable {p : ℕ} [Fact p.Prime]
open DeterminantDeRhamWeights DeterminantWeightBound LimitCrystallineDeterminant LimitWeightTwist WeightCountPermutation DeterminantGroupRingRelation

theorem limit_deRham_weights (hSet : NonPolarizableAndCovers.LimitWeightsInSet p) (hSen : NonPolarizableAndCovers.SenCrystallineLattices p) (hL : EichlerShimuraIwahori.Laws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {H : Subgroup (Γ p)}
    {f N : ℕ} {ρ : LRep p N} {W : Γ p → Fin N → ℤ} {κ : Qp p} {a : ℕ → Qp p} {lo hi : ℤ}
    (hH : IsOpen (H : Set (Γ p))) (hf : PeriodModule.RDx H f) (hρ : Classicality.IsIntegralRepOverFiniteExt H ρ) (hlh : lo ≤ hi)
    (hW : ∀ δ l, lo ≤ W δ l ∧ W δ l ≤ hi) (hrel : Classicality.IsRelationLimit H ρ a (Classicality.IsCrystallineKilledByPolynomial H f W κ))
    (hCW : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi)) (δ : Γ p)
    (hSid : StrictMono (W δ) ∧ ∀ n : Fin N → ℕ, ∑ l, n l = N → ∑ l, (n l : ℤ) * W δ l = ∑ l, W δ l → n = 1) :
    PhiModuleTheory.T.DBs ρ δ (W δ) := by
  have hI : IsIntegralRepOn H ρ := fun g hg s t => (hρ.2.1 g hg s t).1
  have hlh' : (N : ℤ) * lo ≤ N * hi := mul_le_mul_of_nonneg_left hlh (Nat.cast_nonneg N)
  choose ww hww using ((hD.dR N H ρ).1 ((local_admissibility_laws p).cris_dR N H ρ hCW.1)).2
  have bd : ∀ γ l, lo ≤ ww γ l ∧ ww γ l ≤ hi := fun γ l => by
    have hh := (hD.hb N ρ γ (ww γ) (hww γ)).has hρ.1
    have : Multiset.count (ww γ l) (Finset.univ.val.map (ww γ)) ≠ 0 :=
      Multiset.count_ne_zero.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ l))
    rw [hh] at this
    exact hCW.2 γ _ this
  have h1 : ∀ x ∈ Finset.univ.val.map (ww δ), x ∈ Finset.univ.image (W δ) :=
    mem_weights_of_relations hSet hSen hH hlh hCW hI ((hD.hb N ρ δ (ww δ) (hww δ)).has hρ.1) fun m => by
      obtain ⟨J, hJ, σ, b, hΦ, hr⟩ := GroupRingRelationBound.relations_as_finset_sums hrel m
      exact ⟨J, hJ, σ, fun j => ⟨⟨(hΦ j).2.1, wt_of hD (hΦ j).1.1 (hΦ j).2.2.1 fun δ l => hW δ l⟩,
        fun g hg s t => ((hΦ j).1.2.1 g hg s t).1, _, (hD.hb N (σ j) δ (W δ) ((hΦ j).2.2.1 δ)).has (hΦ j).1.1,
        fun x hx => by
          obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hx
          exact Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩, relG σ b ρ a m fun S y hy => (hr S y hy).1⟩
  have hCWd : PerfectRingCohomology.IsCrystallineWithWeights H (detCharacter₂ ρ) (Set.Icc (N * lo) (N * hi)) :=
    ⟨(exists_frobenius_matrix_det hL hf.1 hCW.1).choose_spec.2.2, wt_of hD (isRep_detCharacter₂ hρ.1) (fun γ => deRhamBasis_det (hww γ)) fun γ l => by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact sum_bd _ (bd γ)⟩
  have hHd : HasHT H (detCharacter₂ ρ) δ {∑ l, ww δ l} := by
    have := (hD.hb 1 (detCharacter₂ ρ) δ _ (deRhamBasis_det (hww δ))).has (isRep_detCharacter₂ hρ.1)
    rwa [multiset_map_vec_single] at this
  have h2 := mem_weights_of_relations hSet hSen hH hlh' hCWd (isIntegralRep_detCharacter hI) hHd (Ws := {∑ l, W δ l}) (fun m => by
      obtain ⟨J, hJ, σ, b, hΦ, hr⟩ := GroupRingRelationBound.relations_as_finset_sums hrel m
      refine ⟨J, hJ, fun j => detCharacter₂ (σ j), fun j => ⟨⟨(exists_frobenius_matrix_det hL hf.1 (hΦ j).2.1).choose_spec.2.2,
        wt_of hD (isRep_detCharacter₂ (hΦ j).1.1) (fun γ => deRhamBasis_det ((hΦ j).2.2.1 γ)) fun γ l => ?_⟩,
        isIntegralRep_detCharacter fun g hg s t => ((hΦ j).1.2.1 g hg s t).1, {∑ l, W δ l}, ?_, fun x hx => hx⟩,
        norm_sum_det_le_of_relation σ b ρ a m fun S y hy => (hr S y hy).2⟩
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        exact sum_bd _ (hW γ)
      · have := (hD.hb 1 (detCharacter₂ (σ j)) δ _ (deRhamBasis_det ((hΦ j).2.2.1 δ))).has (isRep_detCharacter₂ (hΦ j).1.1)
        rwa [multiset_map_vec_single] at this) _ (Multiset.mem_singleton_self _)
  have hs : ∑ l, ww δ l = ∑ l, W δ l := Finset.mem_singleton.1 h2
  have inj := hSid.1.injective
  set M := Finset.univ.val.map (ww δ) with hM
  have c1 : ∑ l, M.count (W δ l) = N := by rw [count_sum _ _ inj h1, hM]; simp
  have c2 : ∑ l, (M.count (W δ l) : ℤ) * W δ l = ∑ l, W δ l := by
    rw [← sum_count _ _ inj h1, hM, ← hs]; simp [Finset.sum_eq_multiset_sum]
  have c3 := hSid.2 _ c1 c2
  have c4 : M = Finset.univ.val.map (W δ) := eq_of_count _ _ inj h1 fun l => congrFun c3 l
  obtain ⟨π, hπ⟩ := perm_of (ww δ) (W δ) inj c4
  rw [← hπ]
  exact deRhamBasis_comp_equiv π (hww δ)

end LimitHodgeTateWeights
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace FrobeniusAnnihilatorPolynomial
variable {p : ℕ} [Fact p.Prime]
open LimitCrystallineDeterminant WeightCountPermutation LimitHodgeTateWeights

theorem coeff_sum_C_mul_X_pow (N : ℕ) (a : ℕ → Qp p) {k : ℕ} (hk : k ≤ N) :
    (∑ e ∈ Finset.range (N + 1), C (a e) * X ^ e).coeff k = a k := by
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_of_le hk]

theorem monic_P {N : ℕ} (α : Fin N → Qp p) : (∏ l, (X - C (α l))).Monic :=
  monic_prod_of_monic _ _ fun l _ => monic_X_sub_C (α l)

theorem deg_P {N : ℕ} (α : Fin N → Qp p) : (∏ l, (X - C (α l))).natDegree = N := by
  rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C (α l)]
  simp

theorem coeff0_P {N : ℕ} (α : Fin N → Qp p) : (∏ l, (X - C (α l))).coeff 0 = (-1) ^ N * ∏ l, α l := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp [Finset.prod_neg]

theorem prod_map_X_sub_C_eq {N : ℕ} (α : Fin N → Qp p) :
    ((Finset.univ.val.map α).map fun β => X - C β).prod = ∏ l, (X - C (α l)) := by
  rw [Multiset.map_map]; rfl

end FrobeniusAnnihilatorPolynomial

theorem locPer (p : ℕ) [Fact p.Prime] (hTL : FramedDeformation.CrystallineBox.TorsionCrystallineLiu p) (hTLE : EichlerShimuraIwahori.TorsionLimitEigenvalues p) (hCP : EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p) (hL : EichlerShimuraIwahori.Laws p)
    (hSet : NonPolarizableAndCovers.LimitWeightsInSet p) (hSen : NonPolarizableAndCovers.SenCrystallineLattices p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) : Classicality.T.LocPer p := by
  intro H f N ρ W κ a α hH hf hρ hκ ha hWK hSid hpoly hα hαS hrel
  obtain ⟨lo, hi, hlh, hW⟩ := GroupRingRelationBound.wBound hH W hWK
  have hCW := LimitCrystallineDeterminant.crystalline_weights_Icc_of_relations hTL hD hρ hlh hW hrel
  have kil := LimitCrystallineDeterminant.limit_killed_by_frobenius_poly hTLE hD hf hρ ha hlh hW hrel
  have haN : a N = κ := by
    have := congrArg (fun P => P.coeff N) hpoly
    simp only [FrobeniusAnnihilatorPolynomial.coeff_sum_C_mul_X_pow N a le_rfl, coeff_C_mul] at this
    have hc := (FrobeniusAnnihilatorPolynomial.monic_P α).coeff_natDegree
    rw [FrobeniusAnnihilatorPolynomial.deg_P] at hc
    rw [this, hc, mul_one]
  have ha0 : a 0 = κ * ((-1) ^ N * ∏ l, α l) := by
    have := congrArg (fun P => P.coeff 0) hpoly
    simp only [FrobeniusAnnihilatorPolynomial.coeff_sum_C_mul_X_pow N a (Nat.zero_le N), coeff_C_mul, FrobeniusAnnihilatorPolynomial.coeff0_P] at this
    exact this
  obtain ⟨A, hA⟩ := hL.ex N H ρ f hf.1 hCW.1
  have hdet : A.det = ∏ l, α l := by
    have e := LimitCrystallineDeterminant.mul_det_frobeniusMatrix_eq hTLE hL hD hH hf hρ ha haN hlh hW hrel hA
    have sq : ((-1 : Qp p) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
    refine mul_left_cancel₀ hκ ?_
    rw [e, ha0]
    linear_combination (κ * ∏ l, α l) * sq
  have hQ : ∑ e ∈ Finset.range (N + 1), monomial e (a e) = C κ * ∏ l, (X - C (α l)) := by
    rw [← hpoly]
    exact Finset.sum_congr rfl fun e _ => (C_mul_X_pow_eq_monomial).symm
  have hav : aeval A (∏ l, (X - C (α l))) = 0 := by
    have := (hL.iff N H ρ f A _ hH hf.1 hA).1 ((hL.poly N H ρ f (N + 1) a).1 kil)
    rw [hQ, map_mul, aeval_C, ← Algebra.smul_def] at this
    exact (smul_eq_zero.1 this).resolve_left hκ
  have mem : ∀ t : Multiset (Qp p), (∀ β ∈ t, β ∈ Finset.univ.val.map α) → ∀ β ∈ t, β ∈ Finset.univ.image α :=
    fun t ht β hβ => by
      obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 (ht β hβ)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hcp := hCP N A (Finset.univ.val.map α) (by simp) (by rw [FrobeniusAnnihilatorPolynomial.prod_map_X_sub_C_eq]; exact hav)
    (by rw [hdet]; rfl) fun t hc ht hp => by
      have m := mem t ht
      have c1 : ∑ l, t.count (α l) = N := by rw [WeightCountPermutation.count_sum _ _ hα m, hc]
      have c2 : ∏ l, α l ^ t.count (α l) = ∏ l, α l := by
        rw [← WeightCountPermutation.prod_count _ _ hα m, hp]; rfl
      exact WeightCountPermutation.eq_of_count _ _ hα m fun l => congrFun (hαS _ c1 c2) l
  rw [FrobeniusAnnihilatorPolynomial.prod_map_X_sub_C_eq] at hcp
  exact ⟨hρ, hCW.1, fun δ => ⟨(hSid δ).1, LimitHodgeTateWeights.limit_deRham_weights hSet hSen hL hD hH hf hρ hlh hW hrel hCW δ (hSid δ)⟩, hα, A, hA, hcp⟩

end PeriodModule
end
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.V IsDedekindDomain NumberField

namespace PeriodModule
namespace FixedRootsOfUnity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fix_roots {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) :
    ∀ g ∈ H, ∀ ζ : Qp p, ζ ^ (p ^ f) = ζ → g ζ = ζ := by
  open EichlerShimuraIwahori.EmbeddingPlaceFrobenius in
  obtain ⟨k, hk, e⟩ := ex_k H hH
  have : NumberField k := ⟨⟩
  have := (padicEmbeddingPlaceChoice p).max.isPrime
  have hpr : ((padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb)).IsPrime := Ideal.comap_isPrime _ _
  have hne : (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) ≠ ⊥ := fun h => by
    have : ((p : ℕ) : 𝓞 k) ∈ (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact (padicEmbeddingPlaceChoice p).mem
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero this
  let w : HeightOneSpectrum (𝓞 k) := ⟨_, hpr, hne⟩
  let v : UnitarySimilitudeShimura.Over k w := ⟨(padicEmbeddingPlaceChoice p).P, (padicEmbeddingPlaceChoice p).max, rfl⟩
  obtain ⟨⟨f₁, hf₁⟩, h⟩ := EichlerShimuraIwahori.rDw p k w v (padicEmbeddingPlaceChoice p).mem
  obtain ⟨h1, g, hg, d, -⟩ := h (padicEmbeddingPlaceChoice p).j (padicEmbeddingPlaceChoice p).ind f₁ hf₁
  have hD := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v (padicEmbeddingPlaceChoice p).ind hf₁ h1
  rw [e] at h1 hg hD
  have le1 : f₁ ≤ f := SemistableCompatibility.FrobeniusElementResidueDegree.sub_root hf.1 h1.1 fun ζ hζ g hg => hD.2 g hg ζ hζ
  have e2 : f = f₁ := le_antisymm (Nat.le_of_dvd h1.1 (hf.2 f₁ h1)) le1
  intro g hg ζ hζ
  rw [e2] at hζ
  exact hD.2 g hg ζ hζ

theorem fixed_of_pow_residue_degree_eq {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) {g : Γ p} (hg : g ∈ H)
    {x : Fl p} (hx : x ^ p ^ f = x) : σF g x = x := by
  have hFb : IsFrobeniusPeriodic x := ⟨f, hf.1.1, hx⟩
  refine IsFrobeniusPeriodic.eq (IsFrobeniusPeriodic.σ hFb g) hFb ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  obtain ⟨q, hq⟩ := exists_padicAlgClosure_norm_sub_lt (x.untilt : ℂ_[p]) one_pos
  have h1 : ‖(x.untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  have hc : (x.untilt : ℂ_[p]) ^ p ^ f = x.untilt := by
    have := congrArg (fun y : Fl p => ((PreTilt.untilt y : PadicComplexIntegers₃ p) : ℂ_[p])) hx
    simpa only [map_pow, SubmonoidClass.coe_pow] using this
  rw [untilt_σF]
  change ‖σC g (x.untilt : ℂ_[p]) - _‖ < 1
  generalize (x.untilt : ℂ_[p]) = c at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖q‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max c (-(c - q))).trans (max_le h1 (by rw [norm_neg]; exact hq.le))
    rwa [show c + -(c - (q : ℂ_[p])) = q by ring, PadicComplex.norm_extends] at this
  have hqf : ‖q ^ p ^ f - q‖ < 1 := by
    have n2 := UnramifiedPowerFrobenius.norm_pow_sub_pow_lt_one₅ (by rw [PadicComplex.norm_extends]; exact h2) h1
      (show ‖(q : ℂ_[p]) - c‖ < 1 by rw [norm_sub_rev]; exact hq) (p ^ f)
    have := U n2 hq
    have e : ((q ^ p ^ f - q : Qp p) : ℂ_[p]) = (q : ℂ_[p]) ^ p ^ f - c + (c - q) := by
      rw [PadicComplex.coe_eq, map_sub, map_pow, ← PadicComplex.coe_eq]; ring
    rw [hc, ← e, PadicComplex.norm_extends] at this
    exact this
  have q1 : 1 < p ^ f := Nat.one_lt_pow hf.1.1.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨r, hr, hqr⟩ := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.near_root q1 (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q hf.1.1) hqf
  have hgr : g r = r := fix_roots hH hf g hg r ((NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self q1).1 hr)
  have h3 : ‖g q - q‖ < 1 := by
    have : g q - q = g (q - r) + (r - q) := by rw [map_sub, hgr]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_gal]; exact hqr
    · rw [norm_sub_rev]; exact hqr
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq,
    ← PadicComplex.coe_eq, ← σC_coe] at h3
  have n1 : ‖σC g c - σC g (q : ℂ_[p])‖ < 1 := by rw [← map_sub, norm_σC]; exact hq
  have := U (U n1 h3) (show ‖(q : ℂ_[p]) - c‖ < 1 by rw [norm_sub_rev]; exact hq)
  rwa [show σC g c - σC g (q : ℂ_[p]) + (σC g (q : ℂ_[p]) - (q : ℂ_[p])) + ((q : ℂ_[p]) - c) =
    σC g c - c by ring] at this

end
end FixedRootsOfUnity
end PeriodModule
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory PadicHodge

namespace PeriodModule
namespace PlaceOverPointData
noncomputable section
variable {p : ℕ} [Fact p.Prime] {x : Pt} {j : Qb →+* Ql p} {e : x.K →+* Ql p}

def placeAbove₂ (x : Pt) : UnitarySimilitudeShimura.Over x.k x.v := ⟨x.P, x.max, x.ov.symm⟩

theorem residueCard_eq₂ (x : Pt) : UnitarySimilitudeShimura.qw x.v = x.q := by
  show Nat.card (𝓞 x.k ⧸ x.v.asIdeal) = Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k))
  rw [x.ov]

theorem p_mem (h : T.Emb x j e) : (p : Zb) ∈ x.P := by
  rw [h.1 (p : Zb)]
  have e1 : j ((p : Zb) : Qb) = (p : Ql p) := by
    rw [show ((p : Zb) : Qb) = (p : Qb) from map_natCast (algebraMap Zb Qb) p, map_natCast]
  rw [e1]
  exact PrincipalUnitRoots.norm_p_lt_one₃

theorem f_eq (h : T.Emb x j e) {f f'' : ℕ} (hq : x.q = p ^ f) (hf : RDx (localGaloisComap j x.k x.P) f'') : f = f'' := by
  have hq' : UnitarySimilitudeShimura.qw x.v = p ^ f := (residueCard_eq₂ x).trans hq
  obtain ⟨-, hR⟩ := EichlerShimuraIwahori.rDw p x.k x.v (placeAbove₂ x) (p_mem h)
  obtain ⟨h1, -⟩ := hR j h.1 f hq'
  have le1 : f ≤ f'' := SemistableCompatibility.FrobeniusElementResidueDegree.sub_root hf.1 h1.1 fun ζ hζ g hg =>
    NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_root (placeAbove₂ x) h.1 h1.1 hq' hg hζ
  exact le_antisymm le1 (Nat.le_of_dvd h1.1 (hf.2 f h1))

end
end PlaceOverPointData
end PeriodModule
end
