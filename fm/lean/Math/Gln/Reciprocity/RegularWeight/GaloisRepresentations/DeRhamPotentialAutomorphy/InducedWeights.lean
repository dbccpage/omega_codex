import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamInducedPairAssembly
open DeRhamInducedPairSetup

theorem nN_eq {p n : ℕ} [Fact p.Prime] (D : DeRhamFrameParameters p n) (m : ℕ) :
    nN D * m = 2 * m * (D.c * D.rk) * (D.c * D.rk) := by
  simp only [nN]; ring

theorem nodup_of_nodup_sumset (x y : Multiset ℤ) (hy : y ≠ 0) (h : (multisetSumset x y).Nodup) : x.Nodup := by
  obtain ⟨b₀, hb₀⟩ := Multiset.exists_mem_of_ne_zero hy
  induction x using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons a s ih =>
    simp only [multisetSumset, Multiset.cons_bind] at h
    obtain ⟨_, h2, h3⟩ := Multiset.nodup_add.1 h
    refine Multiset.nodup_cons.2 ⟨fun ha => ?_, ih h2⟩
    exact Multiset.disjoint_left.1 h3 (Multiset.mem_map_of_mem _ hb₀)
      (Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem _ hb₀⟩)

theorem oneFillerPreparation_of (hf : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.InducedPairFieldsExist) (hs : InducedPairNodupBase) (hR : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.DeRhamInducedRep) (hB : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.DeRhamInducedBlock) (hm : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.DeRhamInducedMonodromy) (hc : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.DeRhamInducedCongruence) (hw : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.DeRhamInducedWeights) :
    DeRhamInducedPairPreparation.OneFillerPreparation := by
  intro hin fu xl p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ hr fr av ht
  obtain ⟨Q, _, _, _, _, _, _, S, up⟩ := hf hin fu xl p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ hr fr av ht
  obtain ⟨a, b, e', norms_le_uniformBound, nod, hst⟩ := hs p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ Q S
  have hA : ∀ j, Q.νA j ≠ 0 := fun j h0 => by
    have := S.cA j; have := S.mb.1; rw [h0, Multiset.card_zero] at *; omega
  obtain ⟨ρ, hi, hrep, hunr, hdr, hirr, hrX, haX, hdX, hsX, hfr, hfX⟩ :=
    hR p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ Q a b e' S norms_le_uniformBound
      fun j => nodup_of_nodup_sumset _ _ (hA j) (nod j).1
  obtain ⟨B, hBi, hBr, hZr, haB, hdB, hpB, hreg, hirB, hgn⟩ :=
    hB p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ Q a b e' S norms_le_uniformBound
      fun j => nodup_of_nodup_sumset _ _ (hA j) (nod j).2
  have pr : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.DeRhamInducedPair r M Q a b e' ρ B := ⟨hi, hrep, hBi, hBr, hrX, hZr⟩
  have mo := hm p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ Q a b e' ρ B S norms_le_uniformBound pr
  have co := hc p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ Q a b e' ρ B S norms_le_uniformBound pr
  obtain ⟨n1, card, nodup_weights_tensor, gap⟩ := hw p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ Q a b e' S norms_le_uniformBound
  have sb := hst ρ B hi hBi hrep hBr
  let P : _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairPreparation.DeRhamInducedTensorData p n (_root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairPreparation.InductionIndex D) := ⟨nN D, Q.m, dX D, 2 * Q.m * (D.c * D.rk), D.c * D.rk, ρ, B, Q.A,
    _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.xTw Q a b e', Q.eN, _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.muRho μ Q a b e', _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.deRhamBlockWeights Q a b e', Q.νA, _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.nuTw Q a b e', _root_.DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup.deRhamExponentSum D, Q.u₀, Q.Yp⟩
  refine ⟨Q.L₂, inferInstance, inferInstance, inferInstance, Q.σ₁₂, Q.σ₂₂, P, S.e₂, S.mv, S.fr₂, ?_, up⟩
  exact {
    n1 := n1, m2 := S.mb.1, mr := S.mb.2.1, mτ := S.mb.2.2, av := S.yp.1, yle := S.yp.2, rep := hrep, unr := hunr,
    dr := hdr, card := card, autB := haB, drB := hdB, secondBlockPure := hpB,
    span := hin.old.spanD p _ Q.L₂ ρ B S.fd₂ hrep hBr hreg hirr hirB,
    mon := fun P' h1 h2 => ⟨mo P' h1 h2, hgn P' h1 h2⟩, sd := S.sd, cong := co, nod := nod,
    st := ⟨nN_eq D Q.m, sb _⟩, repX := hrX, ind := hi, wρ := rfl, autX := haX, drX := hdX, strX := hsX,
    freeXr := hfr, freeX := hfX, gap := gap, nodup_weights_tensor := nodup_weights_tensor }

end DeRhamInducedPairAssembly
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamPairWeightGap
open DeRhamInducedPairSetup

theorem sumset_card (s t : Multiset ℤ) : (multisetSumset s t).card = s.card * t.card := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSumset]
  | cons a s ih =>
    simp only [multisetSumset, Multiset.cons_bind, Multiset.card_add, Multiset.card_map, Multiset.card_cons] at ih ⊢
    rw [ih]; ring

theorem sumset_map_add_left₄ (s t : Multiset ℤ) (w : ℤ) : multisetSumset (s.map (· + w)) t = (multisetSumset s t).map (· + w) := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSumset]
  | cons a s ih =>
    simp only [multisetSumset, Multiset.map_cons, Multiset.cons_bind, Multiset.map_add, Multiset.map_map] at ih ⊢
    rw [ih]; congr 1
    apply Multiset.map_congr rfl
    intro x _; simp only [Function.comp]; ring

theorem gap_shift {p : ℕ} [Fact p.Prime] (κ : ℤ) (ν : HodgeTateWeightFamily p) (w : (Qb →+* Ql p) → ℤ) (h : Gap κ ν) :
    Gap κ fun j => (ν j).map (· + w j) := by
  intro j x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hy
  have h1 : x' ≠ y' := fun e => hxy (by rw [e])
  have := h j x' hx' y' hy' h1
  simpa using this

theorem deRhamInducedWeights_holds : DeRhamInducedWeights := by
  intro p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ Q _ _ _ _ _ _ a b e' S _
  have hsh : ∀ j, multisetSumset (nuTw Q a b e' j) (Q.νA j) = (multisetSumset Q.ν₀ (Q.νA j)).map (· + thetaCharacterWeight D a b e' j) := fun j =>
    sumset_map_add_left₄ _ _ _
  have hc := S.fr.c1
  have hn := S.hr.one
  have hrk : 0 < D.rk := by
    unfold DeRhamFrameParameters.rk
    exact Nat.mul_pos (by omega) (Finset.prod_pos fun t _ => Nat.succ_pos _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 < D.c * (2 * (D.c * D.rk)) * D.rk
    have h1 : D.c ≤ D.c * (2 * (D.c * D.rk)) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : D.c * (2 * (D.c * D.rk)) ≤ D.c * (2 * (D.c * D.rk)) * D.rk := Nat.le_mul_of_pos_right _ hrk
    omega
  · intro j
    simp only [muRho, inducedWeights, nuTw]
    rw [Multiset.card_sum]
    have : ∀ i : DeRhamInducedPairPreparation.InductionIndex D, Multiset.card (multisetSumset (μ (j.comp (prG Q.σ₁₂ Q.σ₂₂ i : Qb →+* Qb)))
        (Q.ν₀.map (· + thetaCharacterWeight D a b e' (j.comp (prG Q.σ₁₂ Q.σ₂₂ i : Qb →+* Qb))))) = D.rk := by
      intro i
      rw [sumset_card, Multiset.card_map, (S.hr.reg _).2, (S.rX j).2]
      rfl
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ]
    simp [DeRhamInducedPairPreparation.InductionIndex, nN, Fintype.card_prod, Fintype.card_fin]
  · intro j
    rw [hsh j]
    exact (S.nA j).map (add_left_injective _)
  · have := gap_shift κ (fun j => multisetSumset Q.ν₀ (Q.νA j)) (thetaCharacterWeight D a b e') S.gA
    simpa only [hsh] using this

end DeRhamPairWeightGap
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
