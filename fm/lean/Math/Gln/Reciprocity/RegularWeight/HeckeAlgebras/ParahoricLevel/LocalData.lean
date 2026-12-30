import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.FrobeniusFlagRoots
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GaloisDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ConjugatePartition
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.LocalChain
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace SemistableCompatibility
namespace GlobalPointsWithRows
open FramedDeformation FramedDeformation.LiftChainLocalSteps CoeffFieldChoiceStatements
variable {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ}

namespace T
def GlobalDataWithRows : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l) (Ks : ℕ) (ρ₀ : ℝ → ℝ) (Y Z L' M : Fld) (u : ℕ)
  (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₀ N₀' c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G) (Np No : Fld) (Eo : Cf l)
  (T : Finset (Ideal Zb)) (cc : InfinitePlace (kp L') → Gal (kp L')) (E : Cf l) (a' : G → OE E) (r r' : G → BlockMatrix₃ (n₀ * mC) (OE E))
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)),
  FramedDeformation.T.LocEx → GtSt.GoodDecompositionGroups → Pair False L B a R R' → 𝒞.Inv →
  FieldChoiceData L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc →
  FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal (kp L'), (a' g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r R →
  AgreesOn₂ (Gal (kp L')) r' R' →
  (∀ i, ∃ t : Fin (n₀ * mC) → OE E, Function.Injective t ∧
      (r' (h i)).toBlocks₁₁.charpoly = ∏ k, (Polynomial.X - Polynomial.C (t k))) →
  SemistableCompatibility.LocalRowStatements.LocalDataAtCoefficients L' a R R' 𝒞 ν ν' Ks c₁ Np E row →
  ∃ (D : GlobalLiftingData l E (n₀ * mC)) (y₀ y₁ : OPt D.R₀) (yk : Fin (Ks + 1) → OPt D.R₀) (Rp : CompleteNoetherianLocalAlgebra E)
    (ρp : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ (n₀ * mC) Rp.R) (f : Rp.R →ₐ[OE E] D.R₀.R) (Jp : Ideal Rp.R) (dp : ℕ),
    ¬ D.pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.T = T ∧ D.a = a' ∧ D.R' = r' ∧ D.Ok ∧
    IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) r ∧ UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) r ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
    (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → 𝒞.up2 L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y₀ = D.R' g ∧ (D.ρ v g).map y₁ = r g) ∧
    (∀ k v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map (yk k) = D.R' g) ∧
    D.AtL Rp ρp f ∧ D.J = Jp.map f ∧
    dp = Nat.card (Omg (n₀ * mC) False) * Nat.card D.PlacesAboveResidueChar₂ + ∑ P : D.PlacesAboveResidueChar₂, 2 * (PerfectRingCohomology.deg l L' P.1.1 * (n₀ * mC * (n₀ * mC - 1) / 2)) ∧
    TanLe Jp dp (y₀.comp f) ∧ (∀ k, TanLe Jp dp ((yk k).comp f)) ∧
    FamilyJoiningPoints Rp ρp (fun P => AutomorphyLiftingStatement.loc D.L P.1.1) Jp c₁ (y₀.comp f) ((yk 0).comp f) ∧
    FamilyJoiningPoints Rp ρp (fun P => AutomorphyLiftingStatement.loc D.L P.1.1) Jp c₁ ((yk (Fin.last Ks)).comp f) (y₁.comp f) ∧
    SemistableCompatibility.LocalRowStatements.StepsLocR L' (fun P : D.PlacesAboveResidueChar₂ => P.1.1) Rp ρp c₁ Ks (fun k => (yk k).comp f) ν ν' row ∧
    ∀ k (P : D.PlacesAboveResidueChar₂), ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1, ∀ s t, ((D.ρ (Sum.inl P.1) g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

end T

theorem globalDataWithRows_holds : T.GlobalDataWithRows := by
  intro l _ n₀ mC L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M u h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc E a' r r' row
    hLo hGd hP hI hF hE ha' hr hr' heig hAt
  have hI' : (𝒞.up2).Inv False := NormFunctor.BlockFrameInvariance.bothBlocks_invariant False 𝒞 hI
  have hLL' := GlobalDataDescent.le_of_tower₁₁ hF.twr
  have hG : Gal (kp L') ≤ Gal (kp L) := Gal_anti (GlobalDataDescent.plusSubfield_mono₂ hLL')
  have hNF : NumberField (kp L') := @NumberField.mk _ _ inferInstance hF.tr.1
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace (kp L')) := inferInstance
  have hiff : ∀ g ∈ Gal (kp L'), g ∈ Gal L' ↔ g ∈ Gal L := fun g hg =>
    GlobalDataDescent.gal_iff hP.fd.1 hF.cm hLL' (GlobalDataDescent.conj_of (hF.conj v₀)) hg
  obtain ⟨hl', hl⟩ := IntegralLiftCongruence.isIntegralLift_pair_of_agr hP hiff hG ha' hr hr'
  have hdg : ∀ v, dgp (kp L') T cc v ≤ Gal (kp L') := by
    rintro (P | v)
    · show AutomorphyLiftingStatement.loc (kp L') P.1 ≤ _; exact inf_le_right
    · show Subgroup.zpowers (cc v : G) ≤ _; exact (Subgroup.zpowers_le).2 (cc v).2
  obtain ⟨R₀, ρ, hR₀⟩ := hLo l E (n₀ * mC) False L' a' r' (FramedPlace (kp L') T) (dgp (kp L') T cc) hE
    (fun v => ⟨hGd l (kp L') T cc v hF.tr.1 hF.tr hF.max hF.conj, IntegralLiftCongruence.isIntegralLift_of_le hl' (hdg v)⟩)
  have hself : ∀ v, IsContinuousLift False L' a' r' (dgp (kp L') T cc v) (integersCompleteLocal E hE) r' := fun v =>
    IntegralLiftCongruence.isContinuousLift_of_isIntegralLift hE (IntegralLiftCongruence.isIntegralLift_of_le hl' (hdg v))
  obtain ⟨y₀, hy₀, -⟩ := hR₀.2 (integersCompleteLocal E hE) (fun _ => r') hself
  obtain ⟨y₁, hy₁, -⟩ := hR₀.2 (integersCompleteLocal E hE) (fun _ => r)
    (fun v => IntegralLiftCongruence.isContinuousLift_of_isIntegralLift hE (IntegralLiftCongruence.isIntegralLift_of_le hl (hdg v)))
  have hloc : ∀ P : T, AutomorphyLiftingStatement.loc L' P.1 = AutomorphyLiftingStatement.loc (kp L') P.1 := fun P => IntegralLiftCongruence.loc_eq (hF.split P.1 P.2)
  obtain ⟨Rp, ρp, hRp⟩ := hLo l E (n₀ * mC) False L' a' r' {P : T // (l : Zb) ∈ P.1}
    (fun P => AutomorphyLiftingStatement.loc L' P.1.1) hE
    (fun P => ⟨by rw [hloc]; exact hGd l (kp L') T cc (Sum.inl P.1) hF.tr.1 hF.tr hF.max hF.conj,
      IntegralLiftCongruence.isIntegralLift_of_le hl' (by rw [hloc]; exact inf_le_right)⟩)
  obtain ⟨f, hf, -⟩ := hRp.2 R₀ (fun P => ρ (Sum.inl P.1)) (fun P => by
    show IsContinuousLift False L' a' r' (AutomorphyLiftingStatement.loc L' P.1.1) R₀ (ρ (Sum.inl P.1)); rw [hloc]; exact hR₀.1 (Sum.inl P.1))
  have hnot : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P hlP hoff => hoff l hP.ell Fact.out hlP
  have hmap : ∀ (i : {P : T // (l : Zb) ∈ P.1}) (y : Pt R₀), ∀ g ∈ AutomorphyLiftingStatement.loc L' i.1.1,
      (ρp i g).map (y.comp f) = (ρ (Sum.inl i.1) g).map y := fun i y g hg => by
    rw [← hf i g hg, Matrix.map_map]; rfl
  have hin : ∀ (i : {P : T // (l : Zb) ∈ P.1}), ∀ g ∈ AutomorphyLiftingStatement.loc L' i.1.1, g ∈ dgp (kp L') T cc (Sum.inl i.1) :=
    fun i g hg => by show g ∈ AutomorphyLiftingStatement.loc (kp L') i.1.1; rw [← hloc]; exact hg
  have hmapO : ∀ (i : {P : T // (l : Zb) ∈ P.1}) (y : R₀.R →ₐ[OE E] (integersCompleteLocal E hE).R), ∀ g ∈ AutomorphyLiftingStatement.loc L' i.1.1,
      (ρp i g).map (y.comp f) = (ρ (Sum.inl i.1) g).map y := fun i y g hg => by
    rw [← hf i g hg, Matrix.map_map]; rfl
  obtain ⟨Jp, ykp, dp, hV, hdp, hTan, hTank, hF0, hF1, hSt⟩ := hAt {P : T // (l : Zb) ∈ P.1} (fun i => i.1.1)
    a' r r' Rp ρp (y₀.comp f) (y₁.comp f)
    (fun i => ⟨hF.max _ i.1.2, i.2, by
      have := hF.locZ _ (hF.max _ i.1.2) (hnot _ i.2)
      exact le_inf (this.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
        (this.trans (inf_le_left.trans inf_le_right))⟩)
    (fun i j hs => Subtype.ext (Subtype.ext (hF.reps.2 _ i.1.2 _ j.1.2 hs)))
    (fun P' hmax hlP' => by
      have h1 : ¬ GreenbergWilesCohomology.Out (kp L') T P' := fun ho => hnot P' hlP' ((hF.out P' hmax).1 ho)
      simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at h1
      obtain ⟨P, hPT, hs⟩ := h1
      exact ⟨⟨⟨P, hPT⟩, IntegralLiftCongruence.same_l hs hlP'⟩, hs⟩)
    ha' hr hr' hRp
    (fun i g hg => ⟨(hmapO i y₀ g hg).trans (hy₀ _ g (hin i g hg)),
      (hmapO i y₁ g hg).trans (hy₁ _ g (hin i g hg))⟩)
  have hlift := fun k => TwG0.lift_pt hE hR₀ hself hRp f hf (fun P => hloc P) (ykp k)
  choose yk hyk hykR using hlift
  have hin' : ∀ P : T, ∀ g ∈ AutomorphyLiftingStatement.loc L' P.1, g ∈ dgp (kp L') T cc (Sum.inl P) :=
    fun P g hg => by show g ∈ AutomorphyLiftingStatement.loc (kp L') P.1; rw [← hloc]; exact hg
  have hVJ : ∀ y : Pt R₀, y ∈ V R₀ (Jp.map f) ↔
      ∀ P : T, (l : Zb) ∈ P.1 → 𝒞.up2 L' P.1 fun g => (ρ (Sum.inl P) g).map y := by
    intro y
    have e1 : y ∈ V R₀ (Jp.map f) ↔ y.comp f ∈ V Rp Jp := by
      show Jp.map f ≤ RingHom.ker y ↔ Jp ≤ RingHom.ker (y.comp f)
      rw [Ideal.map_le_iff_le_comap]; rfl
    rw [e1, hV]
    constructor
    · intro H P hlP
      exact IntegralLiftCongruence.localCondition_congr hI' L' P.1 1 ⟨IntegralLiftCongruence.gzero_one False, isUnit_one⟩
        (fun g hg => by rw [mul_one, one_mul, hmap ⟨P, hlP⟩ y g hg])
        (fun g _ i j => IntegralLiftCongruence.pt_le hE y _) (H ⟨P, hlP⟩)
    · intro H i
      exact IntegralLiftCongruence.localCondition_congr hI' L' i.1.1 1 ⟨IntegralLiftCongruence.gzero_one False, isUnit_one⟩
        (fun g hg => by rw [mul_one, one_mul, hmap i y g hg])
        (fun g _ i' j => IntegralLiftCongruence.pt_le hE (y.comp f) _) (H i.1 i.2)
  have hinf : ∀ {g : G}, g ∈ CyclotomicTowerGroup l L' → g ∈ Gal L' := fun hg => (Subgroup.mem_inf.1 hg).1
  have hunr : ∀ (q : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Q : G → BlockMatrix₃ (n₀ * mC) (Ql l)), AgreesOn₂ (Gal (kp L')) q Q →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L), Q g = 1) →
      UnrO (kp L') T (Fin.elim0 : Fin 0 → Ideal Zb) q := fun q Q hq hQ P hmax hout _ g hg =>
    IntegralLiftCongruence.eq_one_of hq (Subgroup.mem_inf.1 hg).2 (hQ P hmax ((hF.out P hmax).1 hout) g
      (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hG (Subgroup.mem_inf.1 hg).2⟩))
  refine ⟨⟨False, kp L', L', T, cc, a', r', R₀, ρ, Jp.map f⟩, y₀, y₁, yk, Rp, ρp, f, Jp, dp, fun hp => hp,
    rfl, rfl, rfl, rfl, rfl,
    ⟨hE, hP.pos, hF.cm, hF.reps, hF.ne, fun P hmax hout => (hF.out P hmax).1 hout l hP.ell Fact.out, hF.split,
      hF.conj, hl', hunr r' R' hr' (fun P hm ho g hg => (hP.unr P hm ho g hg).2), fun hp => hp.elim, hR₀, ?_, ?_,
      ?_⟩,
    hl, hunr r R hr (fun P hm ho g hg => (hP.unr P hm ho g hg).1), hF.out, hVJ,
    fun v g hg => ⟨hy₀ v g hg, hy₁ v g hg⟩, fun k v hv g hg => hykR k v hv g hg, ⟨hRp, hf⟩, rfl, ?_, hTan,
    fun k => by rw [hyk k]; exact hTank k, by rw [hyk 0]; exact hF0, by rw [hyk (Fin.last Ks)]; exact hF1, ?_, ?_⟩
  · intro y y' α hα hcomm hy
    exact (hVJ y').2 fun P hlP => IntegralLiftCongruence.localCondition_congr hI' L' P.1 (α (Sum.inl P)) (hα _)
      (fun g hg => hcomm (Sum.inl P) g (hin' P g hg)) (fun g _ i j => IntegralLiftCongruence.pt_le hE y' _) ((hVJ y).1 hy P hlP)
  · refine eq_top_iff.2 (hF.spanR' ▸ Submodule.span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, hinf hg, ?_⟩
    ext i j
    simp [Matrix.toBlocks₁₁, IntegralLiftCongruence.coe_entry hr' (Gal_anti (IntegralLiftCongruence.plusSubfield_le_self₃ L') (hinf hg))]
  · exact ⟨h ⟨0, hF.upos⟩, hinf (hF.hinf _), heig ⟨0, hF.upos⟩⟩
  · rw [hdp]; simp only [Nat.card_eq_fintype_card]
  · have e : (fun k => (yk k).comp f) = ykp := funext hyk
    rw [e]; exact hSt.1
  · intro k P g hg s t
    have e2 : (ρ (Sum.inl P.1) g).map (yk k) = (ρp P g).map (ykp k) := by
      rw [← hyk k, ← hf P g hg, Matrix.map_map]; rfl
    show ((ρ (Sum.inl P.1) g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}
    rw [e2]; exact hSt.2 k P g hg s t

end GlobalPointsWithRows
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace SemistableCompatibility
namespace RowStepsAssembly
open FramedDeformation FramedDeformation.LiftChainLocalSteps
variable {l : ℕ} [Fact l.Prime]

section
variable {n₀ mC : ℕ}
theorem stepsR_of {E : Cf l} {D : GlobalLiftingData l E (n₀ * mC)} {Rp : CompleteNoetherianLocalAlgebra E} {ρp : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ (n₀ * mC) Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {c₁ c Ks : ℕ} {yk : Fin (Ks + 1) → OPt D.R₀} {ν ν' : HodgeTateWeightFamily l} {ϖ : OE E}
    {row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)}
    (hD : D.Ok) (hL : D.AtL Rp ρp f) (hF : D.F = kp D.L) (hdiv : ϖ ^ (c + 2) ∣ (l : OE E) ^ c₁)
    (hS : SemistableCompatibility.LocalRowStatements.StepsLocR D.L (fun P : D.PlacesAboveResidueChar₂ => P.1.1) Rp ρp c₁ Ks (fun k => (yk k).comp f) ν ν' row) :
    SemistableCompatibility.ParahoricLifting.StepsR D ϖ c Ks yk ν ν' row := by
  obtain ⟨c', W, hW, Pw, jw, H, C, S, cw, hcw, hcw', hw, hrow, -, hu, hre, norms_le_uniformBound, ⟨d, hd, hrdy⟩, hwt, hgen⟩ := hS
  have hcF : cw ∈ Gal D.F := hF ▸ hcw
  refine ⟨c', W, hW, fun w => ((Pw w).1.1, (Pw w).2), jw, H, C, S, cw, hcF, hcw',
    fun w => ⟨(Pw w).1.2, hw w⟩, fun w => hrow w, ?_, ?_, norms_le_uniformBound, ⟨d, c₁, hd, hdiv, hrdy⟩, hwt, ?_⟩
  · intro P s hP
    obtain ⟨w, hw1, hw2⟩ := hu ⟨P, hP⟩ s
    refine ⟨w, by simp only [hw1], fun w' h' => hw2 w' ?_⟩
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2
  · intro w
    obtain ⟨β, hβ⟩ := hre w
    refine ⟨β, fun k e γ hγ => ?_⟩
    have hm : (if (Pw w).2 then PadicHodge.res (jw w) γ else cw⁻¹ * PadicHodge.res (jw w) γ * cw) ∈
        AutomorphyLiftingStatement.loc D.L (Pw w).1.1.1 := by
      have h2 := hγ.2
      cases hs : (Pw w).2
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact TwA1.loc_conj (x := PadicHodge.res (jw w) γ) hD.cm hcF h2
      · simp only [hs, ↓reduceIte] at h2 ⊢; exact h2
    have hy : (if e = 0 then (⇑((yk k.castSucc).comp f) : Rp.R → OE E) else ⇑((yk k.succ).comp f)) =
        ⇑((if e = 0 then yk k.castSucc else yk k.succ).comp f) := by split_ifs <;> rfl
    have h3 := hβ k e γ hγ
    beta_reduce at h3
    have hy2 : (⇑(if e = 0 then yk k.castSucc else yk k.succ) : D.R₀.R → OE E) =
        if e = 0 then ⇑(yk k.castSucc) else ⇑(yk k.succ) := by split_ifs <;> rfl
    rw [hy, TwA1.key_if hL _ _ cw _ _ hm, hy2] at h3
    exact h3
  · intro T _ v γ P₀ N hN hP₀ hl hpl
    obtain ⟨g, hg, heps, hmem, hlam⟩ := hgen T v γ P₀ N hN hP₀ hl hpl
    refine ⟨g, hg, heps, fun t k => ?_⟩
    obtain ⟨lam, h1, h2, h3⟩ := hlam t k
    have conv : ∀ t', (if (Pw (v t')).2 then ((ρp (Pw (v t')).1 (γ t' * g * (γ t')⁻¹)).map ((yk k).comp f)).toBlocks₁₁
        else ((ρp (Pw (v t')).1 (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map ((yk k).comp f)).toBlocks₂₂) =
        (if (Pw (v t')).2 then ((D.ρ (Sum.inl (Pw (v t')).1.1) (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
        else ((D.ρ (Sum.inl (Pw (v t')).1.1) (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂) :=
      fun t' => TwA1.key_if hL _ _ cw _ _ (hmem t')
    beta_reduce at h1 h3
    refine ⟨lam, ?_, h2, fun a t' x hx => h3 a t' x ?_⟩
    · rw [← conv t]; exact h1
    · rw [conv t']; exact hx

end

theorem assembly_with_rows (hEX : CoeffFieldChoiceStatements.CoefficientFieldChoice) (hGX : SemistableCompatibility.GlobalPointsWithRows.T.GlobalDataWithRows) (hPX : CoeffFieldChoiceStatements.PathDataStatement) (hOX : CoeffFieldChoiceStatements.FamiliesAwayFromL) (hLX : CoeffFieldChoiceStatements.PrimePowMemUniformiserPow) (hAX : CoeffFieldChoiceStatements.UniformiserPowDivisibility)
    (hNX : CoeffFieldChoiceStatements.NormOfAssociatedUniformiserPow) (hCY : LiftChainLocalSteps.T.ChainY) (hLk : LiftChainLocalSteps.T.LinkOverEll) (hTB : FramedDeformation.T.TanBd) (hNS : LiftChainLocalSteps.T.PointNearStepPoints)
    (hLo : FramedDeformation.T.LocEx) (hGd : GtSt.GoodDecompositionGroups)
    {n₀ mC : ℕ} {L : Fld} {B : Finset ℕ} {a : G → Ql l} {R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)} {𝒞 : LocalRepCondition l (n₀ * mC)}
    {ν ν' : HodgeTateWeightFamily l} {Ks : ℕ} {ρ₀ : ℝ → ℝ} {Y Z L' M : Fld} {u : ℕ} {h : Fin u → G} {δ : ℝ} {x : Ql l}
    {a₀ s c₀ N₀' c₁ N₀ : ℕ} {E₀ : Cf l} {σ₀ : G} {Np No : Fld} {Eo : Cf l} {T : Finset (Ideal Zb)}
    {cc : InfinitePlace (kp L') → Gal (kp L')} {row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)} (hP : Pair False L B a R R') (hI : 𝒞.Inv)
    (hF : LiftChainLocalSteps.FieldChoiceData L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc)
    (hK : SemistableCompatibility.LocalRowStatements.LocalDataAtFinalField L a R R' 𝒞 ν ν' Ks c₁ Np row)
    (E₁ : Cf l) (hE₁ : FiniteDimensional ℚ_[l] E₁) :
    ∃ (E : Cf l) (D : GlobalLiftingData l E (n₀ * mC)) (rE : G → BlockMatrix₃ (n₀ * mC) (OE E)) (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E)
      (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ (n₀ * mC) Λ.R) (ε : G → Λ.R)
      (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G) (Ks : ℕ) (yk : Fin (Ks + 1) → OPt D.R₀),
      E₁ ≤ E ∧ D.F = kp L' ∧ D.L = L' ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
      FramedDeformation.AgreesOn₂ (Gal (kp L')) D.R' R' ∧ FramedDeformation.AgreesOn₂ (Gal (kp L')) rE R ∧
      (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
      ChangeOfWeight.WeightChangeGaloisSetting L' M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) h δ D rE ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β
        σ₀ 𝒞 Ks yk ν ν' ∧ SemistableCompatibility.ParahoricLifting.StepsR D ϖ c Ks yk ν ν' row ∧
      ‖((ϖ : OE E) : Ql l)‖ ^ (c - (Ks + 3) * b) ≤ ρ₀ δ := by
  obtain ⟨E₂, hE₂, hE₂'⟩ := hK L' hF.twr hF.fd
  have fdo := hF.finiteDimensionalPadic
  have fd0 := hF.fdE
  obtain ⟨E₃, hE3⟩ : ∃ E₃ : Cf l, E₃ = E₁ ⊔ E₀ ⊔ Eo ⊔ E₂ := ⟨_, rfl⟩
  have fd3 : FiniteDimensional ℚ_[l] E₃ := by rw [hE3]; infer_instance
  have l0 : E₀ ≤ E₃ := by rw [hE3]; exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have lo : Eo ≤ E₃ := by rw [hE3]; exact le_sup_right.trans le_sup_left
  have l1 : E₁ ≤ E₃ := by rw [hE3]; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  have l2 : E₂ ≤ E₃ := by rw [hE3]; exact le_sup_right
  have x3 : x ∈ E₃ := l0 hF.xE
  have hdi : ∀ i, (R' (h i)).toBlocks₁₁.charpoly.discr ≠ 0 := by
    intro i h0
    have := hF.disc i 1 (one_mem _)
    rw [mul_one, h0, norm_zero] at this
    exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 hF.xne) _))
  obtain ⟨E, ϖ, x', e, a', r, r', h3E, fdE, hϖ, he, hx', hxa, ha', hr, hr', hreg⟩ :=
    hEX l (n₀ * mC) False L B a R R' L' u h x _ hP hF.twr hF.hinf fd3 x3 hF.xne hF.xlt hdi
  have hAt := hE₂' E (l2.trans h3E) fdE
  obtain ⟨D, y₀, y₁, yk, Rp, ρp, f, Jp, dp, dpol, dF, dL, dT, da, dR', obj60, dliftR, dunrR, dout, dV, dpts, doff,
    dAtL, dJ, ddp, dtan, dtank, dfam0, dfam1, dsteps, dlk⟩ := hGX l n₀ mC L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M u h δ x
      a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc E a' r r' row hLo hGd hP hI hF fdE ha' hr hr' hreg hAt
  have E0E : E₀ ≤ E := l0.trans h3E
  have EoE : Eo ≤ E := lo.trans h3E
  have E1E : E₁ ≤ E := l1.trans h3E
  obtain ⟨A, Λ, t, j, a₀', a₁', rt, ε, hdisc, ha0, ha1, hfin, hchar, hlft, hrtM, hends, hcyc, hspan, hadS,
    hepS⟩ := hF.path E E0E fdE x' ϖ (e * N₀') a' r r' hx'
      (by rw [pow_mul]; exact (hxa.pow_pow).symm.dvd) ha' hr hr'
  rcases D with ⟨pol', F', L'', T', c', a'', R'', R₀, ρ, J⟩
  dsimp only at dpol dF dL dT da dR'
  have hpf : pol' = False := eq_false dpol
  subst hpf dF dL dT da dR'
  have kpL : kp L'' ≤ L'' := inf_le_left
  have hnx : ‖x‖ = ‖(ϖ : Ql l)‖ ^ e := hx' ▸ hNX l E ϖ x' e hxa
  have hϖ1 : ‖(ϖ : Ql l)‖ ≤ 1 := hϖ.1.le
  obtain ⟨bc, cN, bN, hc0, hdN'⟩ := TwAsm.arith (b₀ := 24 * s + 18 * a₀) he (by nlinarith [hF.cb]) hF.cN hF.bN
  have hcl1 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 2 * e) := by
    refine hF.cl.trans (le_of_eq ?_)
    rw [hnx, ← pow_mul]; congr 1; ring
  have hcl : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀) :=
    hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.le_add_right _ _))
  have hc2 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 2) :=
    hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.add_le_add_left (by omega) _))
  have hc1 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 1) :=
    hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.add_le_add_left (by omega) _))
  have hcl2 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖((ϖ ^ (e * c₀) * x' : OE E) : Ql l)‖ := by
    refine (hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1
      (show e * c₀ + e ≤ e * c₀ + 2 * e by omega))).trans (le_of_eq ?_)
    push_cast
    rw [norm_mul, norm_pow, hNX l E ϖ x' e hxa, ← pow_add]
  obtain ⟨x₀, hpath, hrtT, hpts, hgs⟩ := hPX l (n₀ * mC) E _ B M r ϖ _ N₀ A Λ j a₀' a₁' rt ε y₀ y₁ obj60 hF.tr hP.ell
    dout (fun P h1 h2 => hF.locM P h1 h2) hF.inertiaMem hfin hchar hlft hrtM hends dliftR dunrR hcyc dpts
  have hx0 : x' ≠ 0 := fun h0 => hF.xne (by rw [← hx', h0]; simp)
  have hdN : ϖ ^ (e * c₀) * x' ∣ ϖ ^ (e * N₀') := by
    refine (mul_dvd_mul_left _ hxa.dvd).trans ?_
    rw [← pow_add]
    exact pow_dvd_pow _ hdN'
  have hoff := hOX l (n₀ * mC) _ L B a R R' x c₁ No Eo E _ ϖ x' _ A t a₀' a₁' r hF.off EoE fdE obj60 rfl hF.twr hF.fd
    rfl dout (fun P h1 h2 => le_inf ((hF.locZ P h1 h2).trans (inf_le_left.trans (inf_le_left.trans
      inf_le_left))) ((hF.locZ P h1 h2).trans inf_le_right)) hx' ha' hr hr' hdisc ha0 ha1 hcl2
  have hlam : ∀ P : T', (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc (kp L'') P.1) (maximalIdealExtension E (OE E)) R'' := fun P hP' => by
    obtain ⟨σ, -, h1, h2, -⟩ := (hoff P hP').2
    exact TwAsm.lam_R (D := ⟨False, _, L'', T', c', a'', R'', R₀, ρ, J⟩) hϖ hc0 h1 h2
  have hfam : ∀ {y y' : OPt R₀}, FamilyJoiningPoints Rp ρp (fun P => AutomorphyLiftingStatement.loc L'' P.1.1) Jp c₁ (y.comp f) (y'.comp f) →
      ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
      (∀ P, OneMod (AutomorphyLiftingStatement.loc L'' P.1.1) (spanAlgebraMapPow ϖ (e * c₀) B.R) fun g => (ρp P g).map φ) ∧
      b.comp φ = y.comp f ∧ b'.comp φ = y'.comp f := fun hy => by
    obtain ⟨B', φ, b, b', hB', hJφ, hφ, hb, hb'⟩ := hy
    exact ⟨B', φ, b, b', hB', hJφ, fun P g hg s t => hLX l E ϖ _ c₁ B' hϖ hcl (hφ P g hg s t), hb, hb'⟩
  obtain ⟨htan0, hlink⟩ := hLk l E (n₀ * mC) _ ϖ (e * c₀) (e * N₀') dp c₁ r A Λ j a₀' a₁' rt x₀ y₀ (yk 0) Rp ρp f Jp
    obj60 hϖ cN hcl hpath hrtT (fun v g hg => (hpts v g hg).1)
    (fun v hv g hg => ⟨(hpts v g hg).2.1, doff 0 v hv g hg⟩)
    (fun P hP' => ⟨hlam P hP', (hoff P hP').1⟩) dAtL dJ dtan dfam0
  obtain ⟨-, hchain⟩ := hCY l E (n₀ * mC) _ ϖ x' (e * c₀) (e * N₀') dp r A Λ t j a₀' a₁' rt x₀ (yk (Fin.last Ks)) y₁
    Rp ρp f Jp obj60 hϖ hc0 hx0 hdN hdisc ha0 ha1 hpath hrtT (fun v g hg => ⟨(hpts v g hg).1, (hpts v g hg).2.2⟩)
    (fun v hv g hg => doff _ v hv g hg) dAtL dJ (dtank _) (hfam dfam1) hoff
  have htank : ∀ k, TanLe J (GlobalLiftingData.dim ⟨False, _, L'', T', c', a'', R'', R₀, ρ, J⟩ dp) (yk k) := fun k => by
    have h0 := hTB l E (n₀ * mC) _ Rp ρp f Jp dp (yk k) obj60 dAtL
      (fun P hP' => ⟨hlam P hP', ChainPointScalars.genB_congr (fun g hg => (doff k (Sum.inl P) (TwAsm.inl_off hP') g hg).symm)
        (hoff P hP').1⟩) (dtank k)
    rw [← dJ] at h0
    exact h0
  have hspl := TwAsm.mem_spanAlgebraMapPow_of_mem_span_prime_pow hLX fdE hϖ hc2
  have hsmall : ∀ g ∈ Gal M, ∀ s t, ‖(((R'' g - 1) s t : OE E) : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 1) := by
    intro g hg s t
    have hg' : g ∈ Gal (kp L'') := Gal_anti kpL (Gal_anti hF.LM hg)
    rw [TwAsm.coe_sub_one_apply_of_map_eq (hr' g hg')]
    refine (hF.small g hg s t).2.trans ?_
    rw [hnx, ← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (le_trans (Nat.add_le_add_left (by omega) _) hdN')
  obtain ⟨yS, hS1, hS2, hS3⟩ := hNS l E (n₀ * mC) ⟨False, _, L'', T', c', a'', R'', R₀, ρ, J⟩ B M ϖ (e * c₀ + 1) c₁
    Λ x₀ rt Ks yk obj60 dpol (Nat.succ_pos _) hϖ dout (fun P h1 h2 => hF.locM P h1 h2) hsmall hrtT
    (fun v g hg => (hpts v g hg).1) doff dlk hc1
  have hck : (Ks + 7) * (e * (24 * s + 18 * a₀)) + 4 ≤ e * c₀ := by
    have := Nat.mul_le_mul_left e hF.cb
    nlinarith
  refine ⟨E, _, r, ϖ, e * (24 * s + 18 * a₀), e * c₀, e * N₀', N₀, dp, A, Λ, t, j, a₀', a₁', rt, ε, x₀, y₀, y₁,
    algebraMap _ Λ.R x' ^ a₀, σ₀, Ks, yk, E1E, rfl, rfl, ha', hr', hr, dout,
    { ok := obj60, polarization_condition := dpol, hF := rfl, hL := rfl, unif := hϖ, isd := hdisc, bc := bc, cN := cN, bN := bN,
      ck := hck, rtT := hrtT, tangentBound_eq := ddp,
      real := fun v k g hg => doff k (Sum.inr v) (fun P e => (Sum.inr_ne_inl e).elim) g hg,
      oneMod_awayFromPrime := fun P hP' => ⟨hlam P hP', (hoff P hP').1⟩,
      near := fun k P hP' g hg s' t' => hspl _ (dlk k ⟨P, hP'⟩ g hg s' t'),
      nearS := ⟨yS, hS1, hS2, hS3⟩,
      path := hpath, char := hchar, cyc := hcyc,
      dvd := hAX l E ϖ x' e s a₀ Λ hxa (by rw [hx']; exact hF.two), pts := hpts,
      off := fun P k hP' g hg => doff k (Sum.inl P) (TwAsm.inl_off hP') g hg, mem_zeroLocus_iff₂ := dV,
      tan₀ := htan0, tangent_le₂ := htank, ch₀ := Relation.ReflTransGen.single ⟨htan0, hlink⟩, ch₁ := hchain,
      gset := hgs, fdM := hF.fdM, galM := hF.galM, LM := hF.LM,
      rtM := fun g hg => hrtM g (Gal_anti kpL (Gal_anti hF.LM hg)) hg,
      MF := fun g hg => Gal_anti kpL (Gal_anti hF.LM hg), LF := fun g hg => Gal_anti kpL hg,
      span := hspan, sig := hF.sig, comm := hF.comm, adS := hadS, epS := hepS,
      disc := fun i g hg => by
        have hg' : h i * g ∈ Gal (kp L'') :=
          Gal_anti kpL ((Gal L'').mul_mem (hF.hinf i).1 (Gal_anti hF.LM hg))
        show δ ≤ ‖((R'' (h i * g)).map ((↑) : OE E → Ql l)).toBlocks₁₁.charpoly.discr‖
        rw [hr' _ hg', hF.del]; exact hF.disc i g hg,
      card_infinitePlace₂ := hF.card_infinitePlace₂,
      steps := TwA2.steps_of obj60 dAtL rfl (TwAsm.dvd_of hspl) (SemistableCompatibility.LocalRowStatements.stepsLoc_of _ dsteps) },
    stepsR_of obj60 dAtL rfl (TwAsm.dvd_of hspl) dsteps, ?_⟩
  rw [TwAsm.rad_eq hnx]; exact hF.rad

end RowStepsAssembly
end SemistableCompatibility
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace SemistableCompatibility
namespace FieldChoiceWithRows
open FramedDeformation FramedDeformation.LiftChainLocalSteps CoeffFieldChoiceStatements

namespace T
def FinalFieldWithRows : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l) (Ks : ℕ) (ρ₀ : ℝ → ℝ) (Y Z : Fld)
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)),
  Pair False L B a R R' → InertiallyConjugateAwayFromEll L B R R' → FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z →
  DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → (∀ x : ℝ, 0 < x → 0 < ρ₀ x) →
  (∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  (∀ c₁ : ℕ, ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ SemistableCompatibility.LocalRowStatements.LocalDataAtFinalField L a R R' 𝒞 ν ν' Ks c₁ Nf row) →
  ∃ (L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₀ N₀' c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G)
    (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb)) (cc : InfinitePlace (kp L') → Gal (kp L')),
    FieldChoiceData L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc ∧
      SemistableCompatibility.LocalRowStatements.LocalDataAtFinalField L a R R' 𝒞 ν ν' Ks c₁ Np row
end T

theorem finalFieldWithRows_of (hP : FramedDeformation.T.PathEx) (hO : FramedDeformation.T.OffFam) (hT : LinearPaths.Tower) (hF : PolarisedDeformation.K.Fl) : T.FinalFieldWithRows := by
  intro l _ n₀ mC L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z row hPa hOP fY gY fZ hMu hρ hk1 hLoc
  obtain ⟨x, a₀, xne, xlt, near, hrest⟩ := hP l (n₀ * mC) False L B a R R' hPa
  obtain ⟨s, hs⟩ := PlacesAwayLemmas.two_pow xlt
  obtain ⟨k, hk⟩ := FramedDeformation.TwFMain.pow_below xlt (hρ _ (pow_pos (norm_pos_iff.2 xne) a₀))
  obtain ⟨c₁, hc⟩ := PlacesAwayLemmas.l_pow xne ((Ks + 7) * (24 * s + 18 * a₀) + 4 + k + 2)
  obtain ⟨Np, fNp, hNp⟩ := hLoc c₁
  obtain ⟨No, Eo, fNo, fEo, hNo⟩ := hO l (n₀ * mC) False L B a R R' x c₁ hPa hOP xne xlt near
  obtain ⟨L1, M, N₀, E₁, t1, fd1, dj1, fM, gM, -, fE1, xE1, small, hlast⟩ :=
    hrest ((Ks + 7) * (24 * s + 18 * a₀) + 4 + k + 6 * (24 * s + 18 * a₀) + 7) Y fY gY
  have fN : FiniteDimensional ℚ ((Z ⊔ Np ⊔ No : Fld)) := inferInstance
  obtain ⟨L', tw, fd', LL', djY, djM, kk, hloc, hine⟩ := FieldAndPlacesExistence.exL hT B hPa.fd t1 fd1 dj1 fM gM fY gY fN
  obtain ⟨u, h, σ₀, upos, hinf, sig, comm, disc, spR, spR', path⟩ := hlast L' LL' fd' djM
  obtain ⟨T, reps, ne, hTm, out⟩ := FieldAndPlacesExistence.exT hF (kp L') fd'.1.tr.1 B (Fact.out) hPa.ell
  have hcx : ∀ v : InfinitePlace (kp L'), ∃ c : Gal (kp L'), WeilDeligneTheory.IsConjAt (kp L') v c := fun v =>
    ⟨⟨_, AutomorphicRepresentationsGL.conjAt_mem (fd'.1.tr.2.isReal v) (AutomorphicRepresentationsGL.exists_conjAt _ v).choose_spec⟩,
      (AutomorphicRepresentationsGL.exists_conjAt _ v).choose_spec⟩
  choose cc hcc using hcx
  have fL' : FiniteDimensional ℚ L' := fd'.1.fd
  have hLL : L ≤ L' := PolarisedDeformation.hu.le_of_fieldTower₂ tw
  obtain ⟨k₁, hk₁, hdeg, hdec⟩ := hk1
  refine ⟨L', M ⊔ L', u, h, ‖x‖ ^ a₀, x, a₀, s, (Ks + 7) * (24 * s + 18 * a₀) + 4 + k,
    (Ks + 7) * (24 * s + 18 * a₀) + 4 + k + 6 * (24 * s + 18 * a₀) + 7,
    c₁, N₀, E₁, σ₀, Np, No, Eo, T, cc, ?_, hNp⟩
  exact
  { cb := by omega
    cN := by omega
    bN := by omega
    rad := (FramedDeformation.TwFMain.pow_anti xlt (by
      have : (Ks + 7) * (24 * s + 18 * a₀) = (Ks + 3) * (24 * s + 18 * a₀) + 4 * (24 * s + 18 * a₀) := by ring
      omega)).trans hk
    mu := fun z hz => hLL (hMu z hz)
    k1 := ⟨k₁, hk₁.trans (PolarisedDeformation.hu.totally_real_subfield_mono hLL), hdeg, hdec⟩
    twr := tw
    fd := fd'
    disj := djY
    locZ := fun P hP hO g hg => by
      have := hloc P hP hO hg
      simp only [Subgroup.mem_inf, Gal_sup] at this ⊢
      exact ⟨⟨⟨this.1.1, this.1.2.1.1⟩, this.1.2.1.2⟩, this.1.2.2⟩
    fdM := inferInstance
    locM := fun P hP hO g hg => by
      rw [Gal_sup]
      exact ⟨(hloc P hP hO hg).2, (hloc P hP hO hg).1.1⟩
    inertiaMem := fun P hP hO g hg => by
      rw [Gal_sup]
      exact hine P hP hO g hg
    hinf := hinf
    upos := upos
    del := rfl
    spanR := spR
    spanR' := spR'
    xne := xne
    xlt := xlt
    near := near
    two := hs
    cl := hc
    galM := ⟨fd'.1.le.trans le_sup_right, fun g hg k hk => by
      rw [Gal_sup] at hk ⊢
      exact ⟨gM.2 g (kk hg) k hk.1, PlacesAwayLemmas.cm_normal fd'.1 g hg k hk.2⟩⟩
    LM := le_sup_right
    fdE := fE1
    xE := xE1
    small := fun g hg => small g (by rw [Gal_sup] at hg; exact hg.1)
    sig := sig
    comm := fun g hg => by
      have hc : σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal L' := mul_mem (mul_mem (mul_mem sig hg) (inv_mem sig)) (inv_mem hg)
      rw [Gal_sup]
      exact Subgroup.mem_inf.2 ⟨comm g hg, hc⟩
    disc := fun i g hg => disc i g (by rw [Gal_sup] at hg; exact hg.1)
    path := PathCompositumRestriction.path_sup L' path
    finiteDimensionalRat := fNp
    holds_at_field := SemistableCompatibility.LocalRowStatements.locK_of_localDataAtFinalField hNp
    fdNo := fNo
    finiteDimensionalPadic := fEo
    off := hNo
    reps := reps
    ne := ne
    max := fun P hP => (hTm P hP).1
    out := out
    split := fun P hP => (hloc P (hTm P hP).1 (hTm P hP).2).trans (inf_le_left.trans inf_le_left)
    conj := hcc
    tr := fd'.1.tr
    cm := fd'.1
    card_infinitePlace₂ := PlacesAwayLemmas.card_infinitePlace_eq_finrank fd'.1.tr }

end FieldChoiceWithRows
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace SemistableCompatibility
namespace FrameExistenceWithRows
open FramedDeformation FramedDeformation.FrameDataStatements

namespace T
def FrmOfR : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC Ks : ℕ) (D : Dat l n₀ mC Ks) (L : Fld) (B : Finset ℕ)
  (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c₁ : ℕ) (Nf L' : Fld) (E : Cf l) (ι : Type) [Fintype ι] (P : ι → Ideal Zb)
  (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp)
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)), (∀ w, SemistableCompatibility.RowAt (row (D.Pw w)) (D.S w)) →
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  LiftChainLocalSteps.HodgeTateGaloisInvariant L ν → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' → FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2) →
  FiniteDimensional ℚ Nf → Deep D R' R 𝒞 c₁ Nf → FieldTower₃ L L' → Fd L' → FiniteDimensional ℚ_[l] E →
  Large D L R' R r r' 𝒞 c₁ Nf L' E →
  (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
  (∀ i j, Same (kp L') (P i) (P j) → i = j) →
  (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
  (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
  IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
  (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
  ∃ F : TwWSt1.Frm l n₀ mC ι E Ks, (∀ w, SemistableCompatibility.RowAt (row (F.Pw w)) (F.S w)) ∧ TwWSt1.Ok F L L' B a r r' R R' ν ν' 𝒞 (c₁ + 2) c₁ P a₀ rE rE' Rp ρ y₀ y₁

def FrmExR : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC))
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)),
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.LocalConditionsWithRows L R' R ν' ν 𝒞 row → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' → @PeriodModule.StepCongruentOnDeepGroups l _ →
  ∃ Ks : ℕ, ∀ (c₁ : ℕ) (N₀ : Fld), FiniteDimensional ℚ N₀ → ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧
    Gal Nf ≤ Gal N₀ ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∃ F : TwWSt1.Frm l n₀ mC ι E Ks, (∀ w, SemistableCompatibility.RowAt (row (F.Pw w)) (F.S w)) ∧ TwWSt1.Ok F L L' B a r r' R R' ν ν' 𝒞 (c₁ + 2) c₁ P a₀ rE rE' Rp ρ y₀ y₁

end T

theorem datExR {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {L : Fld} {R' R : Rep (n₀ * mC) (Ol l)} {ν' ν : HodgeTateWeightFamily l}
    {𝒞 : LocalRepCondition l (n₀ * mC)} {row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)} (h : SemistableCompatibility.LocalConditionsWithRows L R' R ν' ν 𝒞 row) :
    ∃ Ks : ℕ, ∀ c : ℕ, ∃ D : Dat l n₀ mC Ks, FrameDataValid D L R' R ν' ν 𝒞 c ∧ ∀ w, SemistableCompatibility.RowAt (row (D.Pw w)) (D.S w) := by
  obtain ⟨Ks, hK⟩ := h
  refine ⟨Ks, fun c => ?_⟩
  obtain ⟨W, fW, P, j, H, C, S, X, h1, h0, h2, h3, h4, h5, h6, h7, h8⟩ := hK c
  exact ⟨⟨W, fW, P, j, H, C, S, X⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h0⟩

theorem frmOfR_of (hCw : CMFieldGaloisLemmas.NormalisingElementExists) (hNr : CMFieldGaloisLemmas.GaloisNormalInRealSubfield) (hKk : CMFieldGaloisLemmas.ConjugateFieldExists) (hLT : CMFieldGaloisLemmas.LocTr)
    (hBe : CMFieldGaloisLemmas.BetaEx) (hMx : CMFieldGaloisLemmas.MemMaximalIdealOfNormLtOne) (hCg : CMFieldGaloisLemmas.ConjCongruentOne) (hFd : CMFieldGaloisLemmas.FdFin)
    (hSm : CMFieldGaloisLemmas.SmulMax) (hLi : CMFieldGaloisLemmas.InducedPlaceLiesOverEll) : T.FrmOfR := by
  intro l _ n₀ mC Ks D L B a r r' R R' ν ν' 𝒞 c₁ Nf L' E ι _ P a₀ rE rE' Rp ρ y₀ y₁ row hrow hPr hEx hEx' hR hInv hTr hCut
    hν hν' hDo fNf hDp hT hFL' fE hLg hP hd hcov ha hr hr' hloc hy
  haveI := D.fW
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8⟩ := hDo
  obtain ⟨hNn, hNH, hNR, hNX, hNF0, hNF1, hNT⟩ := hDp
  obtain ⟨hLB, hLθ, hLβ, hLR, hLX, hLr, hLF0, hLF1⟩ := hLg
  have fL' : FiniteDimensional ℚ L' := hFd L' hFL'
  obtain ⟨cw, hcw1, hcw2, hcw3, hcw4, hcw5⟩ := hCw L L' hPr.fd hFL' hT
  have hLL : Gal L' ≤ Gal L := GenericAtPFamily.gal_anti (GenericAtPFamily.le_of_tower₁₀ hT)
  have hkpL : Gal L ≤ Gal (kp L) := GenericAtPFamily.gal_anti inf_le_left
  have hkpL' : Gal L' ≤ Gal (kp L') := GenericAtPFamily.gal_anti inf_le_left
  have hmaxQ : ∀ i (s : Bool), (if s then P i else cw • P i).IsMaximal ∧
      (l : Zb) ∈ (if s then P i else cw • P i) := by
    intro i s
    cases s
    · exact hSm l cw (P i) (hP i).1 (hP i).2.1
    · exact ⟨(hP i).1, (hP i).2.1⟩
  choose w hw using fun (i : ι) (s : Bool) => (hD2 _ (hmaxQ i s).1 (hmaxQ i s).2).exists
  choose γ hγL hγP using hw
  let δ : ι → Bool → G := fun i s => if s then γ i s else cw⁻¹ * γ i s
  have hδ' : ∀ i (s : Bool), (if s then δ i s else cw * δ i s) = γ i s := by
    intro i s; cases s <;> simp [δ]
  have hPδ : ∀ i s, P i = δ i s • D.Pw (w i s) := by
    intro i s
    have h := hγP i s
    cases s
    · simp only [δ, Bool.false_eq_true, if_false] at h ⊢
      rw [mul_smul, ← h, inv_smul_smul]
    · simpa [δ] using h
  choose kk fkk hkk using fun i s => hKk (δ i s) L' fL'
  have hnL : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal L, g * h * g⁻¹ ∈ Gal L := hNr L hPr.fd
  have hδkp : ∀ i s, δ i s ∈ Gal (kp L) := by
    intro i s
    cases s
    · exact (Gal (kp L)).mul_mem ((Gal (kp L)).inv_mem hcw3) (hkpL (hγL i false))
    · exact hkpL (hγL i true)
  have hδL : ∀ i s, (δ i s ∈ Gal L ↔ s = true) := by
    intro i s
    cases s
    · refine ⟨fun h => absurd ?_ hcw4, fun h => absurd h (by simp)⟩
      have h2 : (cw⁻¹ * γ i false) * (γ i false)⁻¹ ∈ Gal L := (Gal L).mul_mem h ((Gal L).inv_mem (hγL i false))
      simpa using (Gal L).inv_mem h2
    · exact ⟨fun _ => rfl, fun _ => hγL i true⟩
  choose β hβ1 hβ2 using fun i s => hBe l (n₀ * mC) L E a r' R' hPr.gh' hEx'
    (fun g hg a b => (hLr g hg a b).2) hnL (δ i s) (hδkp i s)
  choose β₁ hβ₁1 hβ₁2 using fun i s => hBe l (n₀ * mC) L E a r R hPr.gh hEx
    (fun g hg a b => (hLr g hg a b).1) hnL (δ i s) (hδkp i s)

  have hkk' : ∀ i (s : Bool) g, g ∈ Gal (kk i s) ↔ γ i s * g * (γ i s)⁻¹ ∈ Gal L' := by
    intro i s g
    rw [hkk i s g]
    cases s
    · have e : γ i false * g * (γ i false)⁻¹ = cw * (δ i false * g * (δ i false)⁻¹) * cw⁻¹ := by
        simp [δ, mul_assoc]
      rw [e, ← hcw5]
    · simp [δ]
  have locEq : ∀ i (s : Bool), PadicHodge.localGaloisComap ((D.j (w i s)).comp
      (((if s then δ i s else cw * δ i s)⁻¹ : G) : Qb →+* Qb)) L' (if s then P i else cw • P i) =
      PadicHodge.localGaloisComap (D.j (w i s)) (kk i s) (D.Pw (w i s)) := by
    intro i s
    rw [hδ' i s, hγP i s]
    exact hLT l (D.j (w i s)) (γ i s) (kk i s) L' (D.Pw (w i s)) (hkk' i s)
  have locKk : ∀ i s, AutomorphyLiftingStatement.loc (kk i s) (D.Pw (w i s)) ≤ Gal Nf := by
    intro i s h hh
    have h1 : δ i s * h * (δ i s)⁻¹ ∈ AutomorphyLiftingStatement.loc (kp L') (P i) :=
      ⟨FramedDeformation.FrameOfConjugatedEmbedding.dec_conj' (hPδ i s) hh.1, hkpL' ((hkk i s h).1 hh.2)⟩
    have h2 := FramedDeformation.FrameOfConjugatedEmbedding.nrm_conj hNn (δ i s) ((hP i).2.2 h1).2
    simpa [mul_assoc] using h2
  have locHle : ∀ i s, PadicHodge.localGaloisComap (D.j (w i s)) (kk i s) (D.Pw (w i s)) ≤ PadicHodge.localGaloisComap (D.j (w i s)) Nf (D.Pw (w i s)) :=
    fun i s x hx => ⟨hx.1, locKk i s hx⟩
  have hlw : ∀ x, (l : Zb) ∈ D.Pw x := fun x => hLi l (D.j x) (D.Pw x) (hD1 x).2.1
  refine ⟨⟨D.W, D.Pw, D.j, D.H, D.C, D.S, D.X, cw, w, δ, kk, β, β₁⟩, hrow, ⟨hPr, hEx, hEx', hR, hInv, hTr, hCut, hν, hν', hT,
    hFL', fE, fun i => ⟨(hP i).1, (hP i).2.1, le_trans (hP i).2.2 inf_le_left⟩, hd, hcov, ha, hr, hr', hloc, hy⟩,
    rfl, hcw1, hcw2, fun x => ⟨(hD1 x).1, hlw x, (hD1 x).2.1, (hD1 x).2.2.1, (hD1 x).2.2.2⟩, hD3, hD4, hD8,
    ?_, ⟨c₁ + 2, le_of_eq (by rw [pow_add, mul_comm]), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s
    have hB := hLB (w i s) (kk i s) (fkk i s) ⟨γ i s, hkk' i s⟩
    rw [← locEq i s] at hB
    refine ⟨hPδ i s, ?_, (locEq i s).le.trans ((locHle i s).trans (hNH _)), hB, fun k a => hLθ _ k a,
      fun k i' => hLβ _ k i', fkk i s, hkk i s⟩
    show (if s then δ i s else cw * δ i s) ∈ Gal L
    rw [hδ' i s]; exact hγL i s
  · intro i s k
    haveI := fkk i s
    have h := hLR (w i s) k _ (locHle i s) (LarsenPink.isOpen_localGaloisSubgroup (hD1 (w i s)).2.1 (kk i s))
    rw [← locEq i s] at h
    exact h
  · intro i g hg
    obtain ⟨e1, e2⟩ := FramedDeformation.FrameOfConjugatedEmbedding.blk_map (hr' g (hkpL' hg.2))
    have ht := hβ2 i true g (hLL hg.2)
    have hf := hβ2 i false g (hLL hg.2)
    rw [if_pos ((hδL i true).2 rfl)] at ht
    rw [if_neg (fun h => by simpa using (hδL i false).1 h)] at hf
    exact ⟨by rw [e1]; exact ht, by rw [e2]; exact hf⟩
  · intro i g hg
    obtain ⟨e1, e2⟩ := FramedDeformation.FrameOfConjugatedEmbedding.blk_map (hr g (hkpL' hg.2))
    have ht := hβ₁2 i true g (hLL hg.2)
    have hf := hβ₁2 i false g (hLL hg.2)
    rw [if_pos ((hδL i true).2 rfl)] at ht
    rw [if_neg (fun h => by simpa using (hδL i false).1 h)] at hf
    exact ⟨by rw [e1]; exact ht, by rw [e2]; exact hf⟩
  · intro i s a' b'
    apply hMx l E
    have e1 := congrFun (congrFun (hβ₁1 i s) a') b'
    have e2 := congrFun (congrFun (hβ1 i s) a') b'
    simp only [Matrix.map_apply] at e1 e2
    show ‖((β₁ i s).val a' b' : Ql l) - ((β i s).val a' b' : Ql l)‖ < 1
    rw [e1, e2]
    split_ifs
    · exact hPr.cong _ (hδkp i s) _ _
    · exact hPr.cong _ (hδkp i s) _ _
  · obtain ⟨B', b, b', s, hdom, hs⟩ := hLF0 (ι × Bool) (fun p => w p.1 p.2) (fun p => kk p.1 p.2)
      (fun p => ⟨fkk p.1 p.2, δ p.1 p.2, hkk p.1 p.2⟩)
    exact ⟨B', b, b', fun i t => s (i, t), hdom, fun i t => hs (i, t)⟩
  · obtain ⟨B', b, b', s, hdom, hs⟩ := hLF1 (ι × Bool) (fun p => w p.1 p.2) (fun p => kk p.1 p.2)
      (fun p => ⟨fkk p.1 p.2, δ p.1 p.2, hkk p.1 p.2⟩)
    exact ⟨B', b, b', fun i t => s (i, t), hdom, fun i t => hs (i, t)⟩
  · intro i s
    exact hNT (w i s) (kk i s) (fkk i s) (locKk i s)
  · intro i s k g hg
    have hgN : g ∈ Gal Nf := ((hP i).2.2 ⟨hg.1, hkpL' hg.2⟩).2
    have hg' : (δ i s)⁻¹ * g * δ i s ∈ Dec (D.Pw (w i s)) ⊓ Gal Nf :=
      ⟨FramedDeformation.FrameOfConjugatedEmbedding.dec_conj (hPδ i s) hg.1, FramedDeformation.FrameOfConjugatedEmbedding.nrm_conj hNn (δ i s) hgN⟩
    exact hCg l (n₀ * mC) E (c₁ + 1) (β i s) _ (hLX (w i s) k _ hg') (hNX (w i s) k _ hg')


theorem frmExR_of (hN : FrameDataStatements.NfEx) (hE : FrameDataStatements.EEx) (hF : T.FrmOfR) : T.FrmExR := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 row hPr hEx hEx' hR hInv hTr hCut hAt hν hν' hRdy
  obtain ⟨Ks, hD⟩ := datExR hAt
  refine ⟨Ks, fun c₁ N₀ fN₀ => ?_⟩
  obtain ⟨D, hDo, hrow⟩ := hD (c₁ + 2)
  obtain ⟨Nf, fNf, hNf, hDp⟩ := hN l n₀ mC Ks D L R' R ν' ν 𝒞 c₁ N₀ hRdy hDo fN₀
  refine ⟨Nf, fNf, hNf, fun L' hT hFd E₀ fE₀ => ?_⟩
  by_cases hc : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → AutomorphyLiftingStatement.loc (kp L') P' ≤ Gal Nf
  · obtain ⟨E₁, fE₁, hle, hL⟩ := hE l n₀ mC Ks D L B a r r' R' R ν' ν 𝒞 c₁ Nf L' hDo hPr fNf hDp hT hFd hc E₀ fE₀
    exact ⟨E₁, fE₁, hle, fun E hE1 fE ι _ P a₀ rE rE' Rp ρ y₀ y₁ hP hd hcov ha hr hr' hloc hy =>
      hF l n₀ mC Ks D L B a r r' R R' ν ν' 𝒞 c₁ Nf L' E ι P a₀ rE rE' Rp ρ y₀ y₁ row hrow hPr hEx hEx' hR hInv hTr hCut hν hν'
        hDo fNf hDp hT hFd fE (hL E hE1 fE) hP hd hcov ha hr hr' hloc hy⟩
  · refine ⟨E₀, fE₀, le_rfl, fun E _ _ ι _ P a₀ rE rE' Rp ρ y₀ y₁ hP _ hcov _ _ _ _ _ => ?_⟩
    exact absurd (FrameDataStatements.loc_all hDp.1 (fun i => le_trans (hP i).2.2 inf_le_right) hcov) hc


theorem frmExR_holds : T.FrmExR :=
  frmExR_of FramedDeformation.nfEx_holds FramedDeformation.coefficientField_exists_of_frame (frmOfR_of FramedDeformation.exists_complex_conjugation_holds FramedDeformation.galoisNormalInRealSubfield_holds LocalFrameLemmas.conjugateFieldExists_holds LocalFrameLemmas.locTr_holds
    FramedDeformation.betaEx_holds LocalFrameLemmas.memMaximalIdealOfNormLtOne_holds FramedDeformation.conjCongruentOne_holds LocalFrameLemmas.fdFin_holds LocalFrameLemmas.smulMax_holds LocalFrameLemmas.inducedPlaceLiesOverEll_holds)

end FrameExistenceWithRows
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace SemistableCompatibility
namespace LocalRowStepsProof
open FramedDeformation FramedDeformation.TwWSt FramedDeformation.TwWSt1

theorem rowAt_block_place {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} (F : TwWSt1.Frm l n₀ mC ι E Ks)
    {P : ι → Ideal Zb} {L : Fld} {row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)} (hR : SemistableCompatibility.RowInv L row)
    (hrow : ∀ w, SemistableCompatibility.RowAt (row (F.Pw w)) (F.S w)) (w : ι × Bool) (hP : P w.1 = F.δ w.1 w.2 • F.Pw (F.w w.1 w.2))
    (hg : (if w.2 then F.δ w.1 w.2 else F.cw * F.δ w.1 w.2) ∈ Gal L) :
    SemistableCompatibility.RowAt (row (if w.2 then P w.1 else F.cw • P w.1)) (F.S (F.w w.1 w.2)) := by
  obtain ⟨i, s⟩ := w
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hg hP ⊢
    rw [hP, smul_smul, hR _ hg]
    exact hrow _
  · simp only [↓reduceIte] at hg hP ⊢
    rw [hP, hR _ hg]
    exact hrow _

namespace T
def ModelBlockSteps : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (ι : Type) [Fintype ι] (E : Cf l) (Ks : ℕ) (F : Frm l n₀ mC ι E Ks)
  (L L' : Fld) (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c c₁ : ℕ) (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
  (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp)
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)), SemistableCompatibility.RowInv L row → (∀ w, SemistableCompatibility.RowAt (row (F.Pw w)) (F.S w)) → Ok F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ →
  ∀ yk : Fin (Ks + 1) → OPt Rp, (∀ k, PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) (yk k)) →
    SemistableCompatibility.LocalRowStatements.StepsLocR L' P Rp ρ c₁ Ks yk ν ν' row

def StepPointsWithRows : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC))
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)), SemistableCompatibility.RowInv L row →
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.LocalConditionsWithRows L R' R ν' ν 𝒞 row → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' →
  ∃ Ks : ℕ, ∀ (c₁ : ℕ) (N₀ : Fld), FiniteDimensional ℚ N₀ → ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧
    Gal Nf ≤ Gal N₀ ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∀ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) →
      ∃ yk : Fin (Ks + 1) → OPt Rp,
        BlkTan L' P Rp ρ 𝒞 (fun i => PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) y₀ ∧
        (∀ k, BlkTan L' P Rp ρ 𝒞 (fun i => PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) (yk k)) ∧
        LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ (yk 0) ∧
        LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ (yk (Fin.last Ks)) y₁ ∧
        SemistableCompatibility.LocalRowStatements.StepsLocR L' P Rp ρ c₁ Ks yk ν ν' row ∧
        ∀ k i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

end T

theorem modelBlockSteps_holds : T.ModelBlockSteps := by
  intro l _ n₀ mC ι _ E Ks F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ row hRI hrowF hOk yk hM
  obtain ⟨⟨-, -, -, -, -, -, -, hν, hν', -, hFd, -⟩, hc, hcw, hcw', hW, hRe, hwt, hgen, hδ, ⟨d, hd1, hd2⟩, -⟩ := hOk
  refine ⟨c, ι × Bool, inferInstance, fun w => w, fun w => TwWSt1.blockEmbedding₂ F w.1 w.2, fun w => F.H (F.w w.1 w.2),
    fun w => F.C (F.w w.1 w.2), fun w => F.S (F.w w.1 w.2), F.cw, hcw, hcw', ?_,
    fun w => rowAt_block_place F hRI hrowF w (hδ w.1 w.2).1 (hδ w.1 w.2).2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    obtain ⟨hPδ, -, hle, -⟩ := hδ i s
    exact ⟨TwWdA.ind_conj _ (hW _).2.2.1 (TwWdB.framePrime_eq_smul F P i s hPδ), hle, (hW _).2.2.2.2⟩
  · exact le_of_eq (by rw [hc, pow_add, mul_comm])
  · intro i s
    exact ⟨(i, s), rfl, fun w h => h⟩
  · rintro ⟨i, s⟩
    refine ⟨F.β i s, fun k e γ hγ => ?_⟩
    obtain ⟨hH, hL⟩ := Subgroup.mem_inf.1 hγ
    have hr := TwWdMain.real_at (hW (F.w i s)).2.2.2.2 (hRe (F.w i s)) k e hH
    dsimp only at hL ⊢
    by_cases he : e = 0
    · simp only [he, ↓reduceIte] at hr ⊢
      exact TwWdB.block_mul_frame_eq hFd hcw (hM _) i s γ hL _ hr
    · simp only [he, ↓reduceIte] at hr ⊢
      exact TwWdB.block_mul_frame_eq hFd hcw (hM _) i s γ hL _ hr
  · rintro ⟨i, s⟩
    obtain ⟨-, -, -, hB, hb, hbe, -⟩ := hδ i s
    exact ⟨hB, hb, hbe⟩
  · exact ⟨d, hd1, fun w k => hd2 w.1 w.2 k⟩
  · rintro ⟨i, s⟩ δ
    obtain ⟨h1, h2, h3⟩ := hwt (F.w i s) δ
    have hinv := inv_mem (hδ i s).2.1
    exact ⟨fun k hk => (h1 k hk).trans (hν' _ _ hinv).symm, fun k hk => (h2 k hk).trans (hν _ _ hinv).symm, h3⟩
  · exact TwWdD.gen_cl hFd.1.fd hM (fun i s => (hδ i s).1) hgen


theorem stepPointsWithRows_of (hRdy : ∀ (l : ℕ) [Fact l.Prime], @PeriodModule.StepCongruentOnDeepGroups l _) (hX : SemistableCompatibility.FrameExistenceWithRows.T.FrmExR) (hM : TwWSt1.StepPointsExist)
    (hTn : TwWSt1.TangentBoundsAtStepPoints) (hF : TwWSt1.EndFamilies) (hS : T.ModelBlockSteps) : T.StepPointsWithRows := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 row hRI hPr hE hE' hR hInv hTr hCut hAt hν hν'
  obtain ⟨Ks, hK⟩ := hX l n₀ mC L B a r r' R R' ν ν' 𝒞 row hPr hE hE' hR hInv hTr hCut hAt hν hν' (hRdy l)
  refine ⟨Ks, fun c₁ N₀ fN₀ => ?_⟩
  obtain ⟨Nf, fNf, hNf, hL⟩ := hK c₁ N₀ fN₀
  refine ⟨Nf, fNf, hNf, fun L' hT hFd E₀ fE₀ => ?_⟩
  obtain ⟨E₁, fE₁, hle, hE1⟩ := hL L' hT hFd E₀ fE₀
  refine ⟨E₁, fE₁, hle, fun E hE1E fE ι _ P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy J hJV => ?_⟩
  obtain ⟨F, hrowF, hOk⟩ := hE1 E hE1E fE ι P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy
  choose yk hyk using hM l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk
  have ht := hTn l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk
  have hf := hF l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk J hJV
  exact ⟨yk, ht.1, fun k => ht.2 k (yk k) (hyk k).1, hf.1 _ (hyk 0).1, hf.2 _ (hyk _).1,
    hS l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ row hRI hrowF hOk yk fun k => (hyk k).1, fun k => (hyk k).2⟩


theorem localDataWithRows_of (hJ : TwWSt.LocalConditionIdealExists) (hP : T.StepPointsWithRows) : SemistableCompatibility.LocalRowStatements.T.LocalDataWithRows := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 row hRI hPr hE hE' hR hInv hTr hCut hAt hν hν'
  obtain ⟨Ks, hK⟩ := hP l n₀ mC L B a r r' R R' ν ν' 𝒞 row hRI hPr hE hE' hR hInv hTr hCut hAt hν hν'
  refine ⟨Ks, fun c₁ => ?_⟩
  obtain ⟨N₀, fN₀, hN₀⟩ := hPr.cont (1 / 2) (by norm_num)
  obtain ⟨Nf, fNf, hNf, hF⟩ := hK c₁ N₀ fN₀
  refine ⟨Nf, fNf, fun L' hT hFd => ?_⟩
  obtain ⟨E₀, fE₀, hE₀⟩ := KernelBoundLargeness.largeAll l L' hFd
  obtain ⟨E₁, fE₁, hle, hE1⟩ := hF L' hT hFd E₀ fE₀
  refine ⟨E₁, fE₁, fun E hE1E fE ι _ P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy => ?_⟩
  have hLL : Gal L' ≤ Gal L := GenericAtPFamily.gal_anti (GenericAtPFamily.le_of_tower₁₀ hT)
  have hkp : Gal L' ≤ Gal (kp L') := GenericAtPFamily.gal_anti inf_le_left
  have hkpL : Gal L ≤ Gal (kp L) := GenericAtPFamily.gal_anti inf_le_left
  obtain ⟨J, hJV, hJT⟩ := hJ l (n₀ * mC) L' r' 𝒞 E ι P a₀ rE' Rp ρ fE hFd (fun i => ⟨(hPi i).1, (hPi i).2.1,
    le_trans (hPi i).2.2 inf_le_left, fun j hj x hx => hE1E (hle (hE₀ (P i) j hj x hx)),
    fun g hg s u => lt_of_le_of_lt ((hN₀ g (hkpL (hLL hg.2)) (hNf ((hPi i).2.2 ⟨hg.1, hkp hg.2⟩).2) s u).2)
      (by norm_num)⟩) hr' hloc hInv hCut
  obtain ⟨yk, t0, tk, h1, h2, h3, h4⟩ :=
    hE1 E hE1E fE ι P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy J hJV
  exact ⟨J, yk, _, hJV, rfl, hJT _ _ t0, fun k => hJT _ _ (tk k), h1, h2, h3, h4⟩


theorem localDataWithRows_holds (hRdy : ∀ (l : ℕ) [Fact l.Prime], @PeriodModule.StepCongruentOnDeepGroups l _) : SemistableCompatibility.LocalRowStatements.T.LocalDataWithRows :=
  localDataWithRows_of LiftChainIdealCut.jCut_holds (stepPointsWithRows_of hRdy SemistableCompatibility.FrameExistenceWithRows.frmExR_holds MiddleFamilyExists.stepPointsExist_holds FrameTangentBound.tangentBoundsAtStepPoints_holds LiftFamilyExists.endFamilies_holds
    modelBlockSteps_holds)

end LocalRowStepsProof
end SemistableCompatibility
end
end
