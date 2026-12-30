import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.KummerAtFrobenius
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.SignTwist
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.FieldTowerFirstClause
open FramedDeformation.LinearPaths FramedDeformation.LpTwSt

theorem towerKillsLocalExtensions₂ : FramedDeformation.LpTwSt.TowerKillsLocalExtensions := by
  intro L X N B hL hX hXg hN
  have hF : PolarisedDeformation.K.Fl := PolarisedDeformation.K.fl AutomorphicTensorProduct.quad'
  obtain ⟨N', hN', hNN', hnorm⟩ := CharactersWithLocalConditions.exists_normal N
  have hfd : FiniteDimensional ℚ (kp L) := hL.1.tr.1
  obtain ⟨T, -, hT, hTD, hcov⟩ := hF.2.2.1 {P | P.IsMaximal ∧ ¬ Off B P} (kp L) B ∅ hfd
    (fun P hP => hP) ⟨by simp, by simp⟩ (by simp)
  obtain ⟨K', hTw, hFd, hDj, -, hloc⟩ := hF.1 L X T (fun _ => N') hL hX hXg hT
    (fun P _ => ⟨hN', fun g _ h hh => hnorm g h hh.2⟩)
  refine ⟨K', hTw, hFd, hDj, fun P hPm hPB => ?_⟩
  have hc := hcov P ⟨hPm, hPB⟩
  simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hc
  obtain ⟨P', hP'T, g, hg, hPg⟩ := hc
  obtain ⟨hspl, hiff⟩ := hloc P' hP'T g hg
  rw [← hPg] at hspl hiff
  intro y hy
  have hyK : y ∈ Gal K' := hspl hy
  refine ⟨hyK, ?_⟩
  have hyl : g * (g⁻¹ * y * g) * g⁻¹ ∈ AutomorphyLiftingStatement.loc K' P := by
    have : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
    rw [this]; exact ⟨hy.1, hyK⟩
  have hx := ((hiff _).mp hyl).2
  have hy' := hnorm g _ hx
  have : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
  rw [this] at hy'
  exact Gal_anti hNN' hy'

end FramedDeformation.FieldTowerFirstClause
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace FramedDeformation.LieLimitPadicMultiples
open FramedDeformation.LpScSt FramedDeformation.LpScSt2

def binomialRemainder {R : Type} [Ring R] (u : R) : ℕ → R
  | 0 => 0
  | n + 1 => (1 + u) * binomialRemainder u n + n • (1 : R)

theorem pow_eq {R : Type} [Ring R] (u : R) (n : ℕ) :
    (1 + u) ^ n = 1 + n • u + u * u * binomialRemainder u n := by
  induction n with
  | zero => simp [binomialRemainder]
  | succ n ih =>
    rw [pow_succ', ih, binomialRemainder, succ_nsmul]
    noncomm_ring
    rw [smul_add]
    abel

variable {l : ℕ} [Fact l.Prime]

def IsIntegralMatrix₂ {d : ℕ} (M : Matrix (Fin d) (Fin d) (Ql l)) : Prop := ∀ s t, M s t ∈ Ol l

theorem isIntegralMatrix_mul₂ {d : ℕ} {M N : Matrix (Fin d) (Fin d) (Ql l)} (hM : IsIntegralMatrix₂ M) (hN : IsIntegralMatrix₂ N) :
    IsIntegralMatrix₂ (M * N) := fun s t => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM s j) (hN j t)

theorem isIntegralMatrix_one₂ {d : ℕ} : IsIntegralMatrix₂ (1 : Matrix (Fin d) (Fin d) (Ql l)) := fun s t => by
  rw [Matrix.one_apply]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem isIntegralMatrix_add {d : ℕ} {M N : Matrix (Fin d) (Fin d) (Ql l)} (hM : IsIntegralMatrix₂ M) (hN : IsIntegralMatrix₂ N) :
    IsIntegralMatrix₂ (M + N) := fun s t => Subring.add_mem _ (hM s t) (hN s t)

theorem isIntegralMatrix_sub {d : ℕ} {M N : Matrix (Fin d) (Fin d) (Ql l)} (hM : IsIntegralMatrix₂ M) (hN : IsIntegralMatrix₂ N) :
    IsIntegralMatrix₂ (M - N) := fun s t => Subring.sub_mem _ (hM s t) (hN s t)

theorem isIntegralMatrix_nsmul {d : ℕ} {M : Matrix (Fin d) (Fin d) (Ql l)} (hM : IsIntegralMatrix₂ M) (k : ℕ) :
    IsIntegralMatrix₂ (k • M) := fun s t => by
  rw [Matrix.smul_apply]; exact nsmul_mem (hM s t) k

theorem isIntegralMatrix_binomialRemainder {d : ℕ} {u : Matrix (Fin d) (Fin d) (Ql l)} (hu : IsIntegralMatrix₂ u) (k : ℕ) :
    IsIntegralMatrix₂ (binomialRemainder u k) := by
  induction k with
  | zero => intro s t; simp only [binomialRemainder, Matrix.zero_apply]; exact Subring.zero_mem _
  | succ k ih => exact isIntegralMatrix_add (isIntegralMatrix_mul₂ (isIntegralMatrix_add isIntegralMatrix_one₂ hu) ih) (isIntegralMatrix_nsmul isIntegralMatrix_one₂ k)

theorem key (c : Ql l) (hc : c ≠ 0) {d : ℕ} (A S : Matrix (Fin d) (Fin d) (Ql l)) (N : ℕ)
    (hA : A ^ N = 1 + N • (A - 1) + (A - 1) * (A - 1) * S) :
    c⁻¹ • (A ^ N - 1) = N • (c⁻¹ • (A - 1)) + c • ((c⁻¹ • (A - 1)) * (c⁻¹ • (A - 1)) * S) := by
  have h2 : A ^ N - 1 = N • (A - 1) + (A - 1) * (A - 1) * S := by rw [hA]; abel
  have h3 : c * (c⁻¹ * c⁻¹) = c⁻¹ := by field_simp
  rw [h2, smul_add, smul_comm c⁻¹ N]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3]

theorem small {d : ℕ} (P S : ℕ → Matrix (Fin d) (Fin d) (Ql l)) (Z : Matrix (Fin d) (Fin d) (Ql l))
    (hP : Tendsto P atTop (𝓝 Z)) (hS : ∀ m, IsIntegralMatrix₂ (S m)) :
    Tendsto (fun m => ((l : Ql l) ^ m) • (P m * S m)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun t => ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  refine squeeze_zero_norm (a := fun m => ‖(l : Ql l)‖ ^ m * ∑ j, ‖P m s j‖) (fun m => ?_) ?_
  · rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (hS m j t))
  · have h1 : Tendsto (fun m => ‖(l : Ql l)‖ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) LocalLiftingRing.norm_l
    have h2 : Tendsto (fun m => ∑ j, ‖P m s j‖) atTop (𝓝 (∑ j, ‖Z s j‖)) :=
      tendsto_finsetSum _ fun j _ => (((continuous_id.matrix_elem s j).tendsto Z).comp hP).norm
    simpa using h1.mul h2

theorem lieLimit_padicInt_smul_holds : FramedDeformation.LpScSt2.LieLimitPadicSmulClosed := by
  intro l _ E K _ _ _ _ ι _ n ρ hF X hX a
  obtain ⟨g, hg⟩ := hX
  obtain ⟨v, hv, hva⟩ := mem_closure_iff_seq_limit.1 (PadicInt.denseRange_natCast (p := l) a)
  choose N hN using hv
  have hNa : Tendsto (fun m => ((N m : ℚ_[l]))) atTop (𝓝 (a : ℚ_[l])) := by
    refine ((continuous_subtype_val.tendsto a).comp hva).congr fun m => ?_
    show ((v m : ℤ_[l]) : ℚ_[l]) = (N m : ℚ_[l])
    rw [← hN m, PadicInt.coe_natCast]
  have hu : ∀ m i, IsIntegralMatrix₂ (ρ i (g m) - 1) := fun m i =>
    isIntegralMatrix_sub (fun s t => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (LocalLiftingRing.mem_coefficientRing_iff.1 ((hF.2 i).2.1 (g m) s t)).2) isIntegralMatrix_one₂
  have hT : Tendsto (fun m => fun i => ((l : Ql l) ^ m) •
      (dq ρ m (g m) i * dq ρ m (g m) i * binomialRemainder (ρ i (g m) - 1) (N m))) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have hi : Tendsto (fun m => dq ρ m (g m) i) atTop (𝓝 (X i)) :=
      ((continuous_apply i).tendsto X).comp hg
    exact small (fun m => dq ρ m (g m) i * dq ρ m (g m) i) _ (X i * X i) (hi.mul hi)
      (fun m => isIntegralMatrix_binomialRemainder (hu m i) _)
  have hA : Tendsto (fun m => (N m : ℚ_[l]) • dq ρ m (g m)) atTop (𝓝 ((a : ℚ_[l]) • X)) := hNa.smul hg
  have := hA.add hT
  rw [add_zero] at this
  refine ⟨fun m => g m ^ N m, this.congr fun m => ?_⟩
  funext i
  have hpow : (ρ i (g m)) ^ N m = 1 + N m • (ρ i (g m) - 1) +
      (ρ i (g m) - 1) * (ρ i (g m) - 1) * binomialRemainder (ρ i (g m) - 1) (N m) := by
    have := pow_eq (ρ i (g m) - 1) (N m)
    rwa [add_sub_cancel] at this
  simp only [Pi.add_apply, Pi.smul_apply, dq, map_pow]
  rw [Nat.cast_smul_eq_nsmul ℚ_[l], key ((l : Ql l) ^ m) (pow_ne_zero _ LocalLiftingRing.l_ne) _ _ _ hpow]

end FramedDeformation.LieLimitPadicMultiples
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section

theorem FramedDeformation.LpTwSt.towerKillsLocalExtensions_holds : FramedDeformation.LpTwSt.TowerKillsLocalExtensions := FramedDeformation.FieldTowerFirstClause.towerKillsLocalExtensions₂

theorem FramedDeformation.LpTwSt.rInd_holds (hS : FramedDeformation.LpTwSt.MinimalKernelEmbeddingStep) (hE : FramedDeformation.LpTwSt.Elem) (hT : FramedDeformation.LinearPaths.Tower) :
    FramedDeformation.LpTwSt.EmbeddingProblemSolvable := FramedDeformation.FiniteGroupInduction.rInd hS hE hT

theorem FramedDeformation.LpTwSt.elem_holds : FramedDeformation.LpTwSt.Elem := fun p _ _ _ N hp hN hpg hmin =>
  FramedDeformation.ElementaryAbelianNormalSubgroup.elem p N hp hN hpg hmin

theorem FramedDeformation.LpScSt2.lieLimitEntriesMem_holds : FramedDeformation.LpScSt2.LieLimitEntriesMem := FramedDeformation.LieLimitClosure.llE

theorem FramedDeformation.LpScSt2.lieLimitAddClosed_holds : FramedDeformation.LpScSt2.LieLimitAddClosed := FramedDeformation.LieLimitClosure.lieLimit_add_closed_holds

theorem FramedDeformation.LpScSt2.lieLimitPadicSmulClosed_holds : FramedDeformation.LpScSt2.LieLimitPadicSmulClosed := FramedDeformation.LieLimitPadicMultiples.lieLimit_padicInt_smul_holds

theorem FramedDeformation.LpScSt2.lieLimitConjStable_holds : FramedDeformation.LpScSt2.LieLimitConjStable := FramedDeformation.LieLimitClosure.lieLimit_conj_stable_holds

end

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LinearPaths

theorem tower_holds : Tower :=
  FramedDeformation.LpTwSt.tower_of FramedDeformation.LpTwSt.towerKillsLocalExtensions_holds FramedDeformation.LpTwB.unramifiedOutsideFinite_holds FramedDeformation.LpTwE.towerInclusionProperties_holds FramedDeformation.LpTwC.openSubgroupGaloisCorrespondence_holds

theorem realise_of (hW : LiftOverSylowField) (hG : GaschutzLift) (hS : TwSign) (hO : TwOnto) (hT : Tower) : FramedDeformation.T.Realise :=
  FramedDeformation.LpTwSt.realise_of (FramedDeformation.LpTwSt.rInd_holds (FramedDeformation.LpTwR.rStep_holds hW hG hS hO hT) FramedDeformation.LpTwSt.elem_holds hT)

end FramedDeformation.LinearPaths

end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpHiD

theorem place : FramedDeformation.LpHiSt.Place := by
  intro p M N hp hM hN
  have : FiniteDimensional ℚ ↥(M ⊔ N) := AutomorphyLiftingStatement.fd_sup hM hN
  obtain ⟨L, hL, hLf, hLg⟩ := PolarisedDeformation.kb.gal_closure (M ⊔ N)
  obtain ⟨P, hP, hB, hI, φ, hφ, hφL⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ L hLf hLg 1 (AutomorphyLiftingStatement.Gal_bot 1) {p}
    (by simpa using hp)
  refine ⟨P, hP, fun h => hB p (Finset.mem_singleton_self p) h, fun g hg => ?_⟩
  have hbot : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  have hgl : g ∈ loc ⊥ P := ⟨hg, AutomorphyLiftingStatement.Gal_bot g⟩
  obtain ⟨a, σ, u, hσ, hu, huL, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hbot hP hφ L hLf g hgl
  have hφL' : φ ∈ Gal L := by
    rw [mul_one] at hφL
    exact inv_mem_iff.1 hφL
  have hm : σ * φ ^ a * u ∈ Gal L := mul_mem (mul_mem (hI hσ) (pow_mem hφL' a)) huL
  exact ⟨Gal_anti (le_sup_left.trans hL) hm, Gal_anti (le_sup_right.trans hL) hm⟩

lemma root_pow {M : Fld} {p : ℕ} {α : Qb} (hα0 : α ≠ 0) (hfix : ∀ g ∈ Gal M, g (α ^ p) = α ^ p)
    {g : G} (hg : g ∈ Gal M) : (g α / α) ^ p = 1 := by
  rw [div_pow, ← map_pow, hfix g hg, div_self (pow_ne_zero _ hα0)]

theorem kummer_character_holds : FramedDeformation.LpHiSt.Chi := by
  intro p M α hp hcyc hα0 hfix
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  have hζM : ∀ g ∈ Gal M, g ζ = ζ := fun g hg =>
    (mem_Gal.1 hg) ζ (hcyc (IntermediateField.subset_adjoin ℚ _ (show ζ ^ p = 1 from hζ.pow_eq_one)))
  have hk : ∀ g : G, ∃ k : ℕ, g ∈ Gal M → g α = ζ ^ k * α := by
    intro g
    by_cases hg : g ∈ Gal M
    · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (root_pow hα0 hfix hg)
      exact ⟨i, fun _ => by rw [hi, div_mul_cancel₀ _ hα0]⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose k hk using hk
  have hone : ∀ g ∈ Gal M, (((k g : ℕ) : ZMod p) = 0 ↔ g α = α) := by
    intro g hg
    rw [ZMod.natCast_eq_zero_iff, ← hζ.pow_eq_one_iff_dvd, hk g hg]
    constructor
    · intro h; rw [h, one_mul]
    · intro h; exact mul_eq_right₀ hα0 |>.1 h
  refine ⟨fun g => Multiplicative.ofAdd ((k g : ℕ) : ZMod p), ⟨?_, ?_⟩, fun g hg => ?_⟩
  · intro a ha b hb
    show Multiplicative.ofAdd ((k (a * b) : ℕ) : ZMod p) = _
    rw [← ofAdd_add, ← Nat.cast_add]
    congr 1
    rw [ZMod.natCast_eq_natCast_iff']
    apply hζ.pow_inj (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
    rw [FramedDeformation.LpHiA.pow_mod_eq hζ.pow_eq_one, FramedDeformation.LpHiA.pow_mod_eq hζ.pow_eq_one]
    apply mul_right_cancel₀ hα0
    rw [← hk _ (mul_mem ha hb), AlgEquiv.mul_apply, hk b hb, map_mul, map_pow, hζM a ha, hk a ha,
      pow_add]
    ring
  · have hi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    refine ⟨IntermediateField.adjoin ℚ {α}, IntermediateField.adjoin.finiteDimensional hi,
      fun g hg hgN => ?_⟩
    have e : g α = α := (IntermediateField.mem_fixingSubgroup_iff _ g).1 hgN α
      (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α))
    simp only
    rw [(hone g hg).2 e, ofAdd_zero]
  · show Multiplicative.ofAdd ((k g : ℕ) : ZMod p) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, hone g hg]

end FramedDeformation.LpHiD
end
end
section

theorem FramedDeformation.LinearPaths.smoothHilbert90_holds : FramedDeformation.LinearPaths.SmoothHilbert90 := FramedDeformation.LpHiB.smoothHilbert90₂
theorem FramedDeformation.LinearPaths.sign_holds : FramedDeformation.LinearPaths.Sign := FramedDeformation.LpHiC.sign
theorem FramedDeformation.LinearPaths.existsSeparatingCharacter_holds : FramedDeformation.LinearPaths.ExistsSeparatingCharacter :=
  FramedDeformation.LpHiSt.existsSeparatingCharacter_of FramedDeformation.LpHiD.place FramedDeformation.LpHiE.uniformiser FramedDeformation.LpHiR.ramInert FramedDeformation.LpHiD.kummer_character_holds
theorem FramedDeformation.LinearPaths.locLift_holds : FramedDeformation.LinearPaths.LocLift := FramedDeformation.LpHiA.locLift

end
