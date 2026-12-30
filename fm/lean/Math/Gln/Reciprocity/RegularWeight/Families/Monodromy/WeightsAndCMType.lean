import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace WeightFamilyOverP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def ParallelSymmetricWeightsExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (κ : ℤ), 2 ≤ m →
  ∃ ν : HodgeTateWeightFamily p, DworkFamily.IsRegularHodgeTate m ν ∧ (∀ K : Fld, AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf m) ν) ∧ Gap κ ν
def CMTypeCharacterWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) (E : ℤ), Fd F →
  ∃ a : (Qb →+* Ql p) → ℤ, AutomorphyLifting.X.IsConjugateSymmetricWeights F E fun j => {a j}
def AbsCongP : Prop := ∀ (p m : ℕ) [Fact p.Prime] (K M L : Fld) (V A : Rep m (Ol p)),
  AbsorbsResidualReps K M L V → Cong L A V → AbsorbsResidualReps K M L A
def TwBigP : Prop := ∀ (p m : ℕ) [Fact p.Prime] (L : Fld) (A : Rep m (Ol p)) (θ : G → (Ol p)ˣ),
  HasBigAdjointImage L A → HasBigAdjointImage L (TensorProductLifting.tw A θ)
def TwPolP : Prop := ∀ (p m : ℕ) [Fact p.Prime] (L : Fld) (e e' : ℤ) (A : Rep m (Ol p)) (θ : G → (Ol p)ˣ),
  IsSymmetricallyPolarised L e A → IsSymmetricallyPolarised L e' (c1 θ) → IsSymmetricallyPolarised L (e + e') (TensorProductLifting.tw A θ)
def TwPureP : Prop := ∀ (p m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L : Fld) (P : Ideal Zb) (A : Rep m (Ol p))
  (θ : G → (Ol p)ˣ), P.IsMaximal → (p : Zb) ∉ P → FiniteDimensional ℚ L → IsRep (Gal L) A →
  IsRep (Gal L) (c1 θ) → IsPotentiallyUnramifiedPure ι L P A →
  IsPotentiallyUnramifiedPure ι L P (c1 θ) → IsPotentiallyUnramifiedPure ι L P (TensorProductLifting.tw A θ)
def UPureUpP : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L N N' : Fld) (P : Ideal Zb) (r : Rep n (Ol p)),
  IsRep (Gal L) r → L ≤ N → N ≤ N' → FiniteDimensional ℚ N → FiniteDimensional ℚ N' → P.IsMaximal → (p : Zb) ∉ P →
  Unram N P r → (∀ φ, IsFrob N P φ → ∀ α β, (gen r φ).val.charpoly.IsRoot α → (gen r φ).val.charpoly.IsRoot β →
    ‖ι α‖ = ‖ι β‖) →
  ∀ φ, IsFrob N' P φ → ∀ α β, (gen r φ).val.charpoly.IsRoot α → (gen r φ).val.charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖
def TwAbsP : Prop := ∀ (p m : ℕ) [Fact p.Prime] (K M L : Fld) (A : Rep m (Ol p)) (θ : G → (Ol p)ˣ),
  AbsorbsResidualReps K M L A → AbsorbsResidualReps K M L (TensorProductLifting.tw A θ)
def WeightsOfTwist : Prop := PotentiallyCrystallineLaws → ∀ (p m : ℕ) [Fact p.Prime] (L : Fld) (ν : HodgeTateWeightFamily p) (a : (Qb →+* Ql p) → ℤ)
  (A : Rep m (Ol p)) (θ : G → (Ol p)ˣ), Fd L → IsRep (Gal L) A → IsRep (Gal L) (c1 θ) →
  IsPotCrystallineWithWeights L ν A → IsPotCrystallineWithWeights L (fun j => {a j}) (c1 θ) → IsPotCrystallineWithWeights L (fun j => (ν j).map (· + a j)) (TensorProductLifting.tw A θ)
def WeightsOverPGlue : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)), FiniteDimensional ℚ K →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris n p K P r ∧ ∃ M : HodgeTateWeightFamily p, PadicHodge.D.dR n p K P r M) →
  ∃ ν, IsPotCrystallineWithWeights K ν r
def WeightAndCMTypeSubstatements : Prop := ParallelSymmetricWeightsExist ∧ CMTypeCharacterWeights ∧ AbsCongP ∧ TwBigP ∧ TwPolP ∧ TwPureP ∧ TwAbsP ∧ WeightsOfTwist ∧ WeightsOverPGlue

variable {p n m : ℕ} [Fact p.Prime]

theorem fd_fin {K : Fld} (h : Fd K) : FiniteDimensional ℚ K := h.1.fd

theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K :=
  IntermediateField.fixingSubgroup_antitone h

theorem plusSubfield_le_self₂ (K : Fld) : kp K ≤ K := inf_le_left

theorem galOver_plusField {K : Fld} (h : Fd K) : GalOver (kp K) K := by
  refine ⟨plusSubfield_le_self₂ K, fun g hg x hx => ?_⟩
  by_cases hgK : g ∈ Gal K
  · exact (Gal K).mul_mem ((Gal K).mul_mem hgK hx) ((Gal K).inv_mem hgK)
  · have hxk : x ∈ Gal (kp K) := gal_anti (plusSubfield_le_self₂ K) hx
    have h1 : g * x ∉ Gal K := fun h' => hgK (by simpa using (Gal K).mul_mem h' ((Gal K).inv_mem hx))
    have h2 : g⁻¹ ∉ Gal K := fun h' => hgK (by simpa using (Gal K).inv_mem h')
    exact h.1.two _ ((Gal (kp K)).mul_mem hg hxk) _ ((Gal (kp K)).inv_mem hg) h1 h2

theorem isRep_mono {H H' : Subgroup G} {r : Rep n (Ol p)} (hH : H ≤ H') (h : IsRep H' r) : IsRep H r :=
  ⟨fun a ha b hb => h.1 a (hH ha) b (hH hb), h.2.mono fun _ hx => hH hx⟩

theorem cong_mono {K L : Fld} {r r' : Rep n (Ol p)} (hKL : K ≤ L) (h : Cong K r r') : Cong L r r' :=
  fun g hg => h g (gal_anti hKL hg)

theorem absorbsResidualReps_mono {K M L L' : Fld} {V : Rep m (Ol p)} (hL : L ≤ L') (h : AbsorbsResidualReps K M L V) : AbsorbsResidualReps K M L' V :=
  fun n σ hσ hM g hg => h n σ hσ hM g (gal_anti hL hg)

theorem polS_mono {K L : Fld} {e : ℤ} {r : Rep n (Ol p)} (hKL : K ≤ L) (h : IsSymmetricallyPolarised K e r) : IsSymmetricallyPolarised L e r := by
  intro c hc
  obtain ⟨J, h1, h2, h3⟩ := h c hc
  exact ⟨J, h1, h2, fun g hg => h3 g (gal_anti hKL hg)⟩

theorem irr_one {A : Type} [Field A] (H : Subgroup G) (r : Rep 1 A) : Irr H r := by
  intro V _
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hc : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
    rw [eq_top_iff]
    intro w _
    have : w = (w 0 / v 0) • v := funext fun i => by
      rw [Subsingleton.elim i 0]; simp [div_mul_cancel₀ _ hc]
    rw [this]; exact V.smul_mem _ hv

theorem dv_emptyset {K : Fld} : IsSplitPlaceSetAwayFromEll p K (∅ : Set (Ideal Zb)) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, ⟨∅, fun _ h => h.elim⟩, fun _ h => h.elim⟩

theorem off_empty (P : Ideal Zb) : Off ∅ P := fun _ h => by simp at h

theorem pcr_of_crystalline {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (hK : FiniteDimensional ℚ K)
    (h : PadicHodge.D.cris n p K P r) : PadicHodge.D.IsPotentiallyCrystalline₂ K P r := ⟨K, le_rfl, hK, h⟩

theorem gap_shift {κ : ℤ} {ν : HodgeTateWeightFamily p} (a : (Qb →+* Ql p) → ℤ) (h : Gap κ ν) :
    Gap κ fun j => (ν j).map (· + a j) := by
  intro j x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hy
  have := h j x' hx' y' hy' (fun h' => hxy (by rw [h']))
  simpa using this

end WeightFamilyOverP
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace BaseCaseWeightStep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open WeightFamilyOverP

theorem exists_automorphic_change_of_weight (hyp197 : AvoidFieldsAndWitnesses) (hW2T : W2T) (hWB : BigImageHasWitnesses) (hWP : PolarisationSignInherited) (hFr : FrattiniAvoidFieldKeepsJointImage) (hJ0 : JointDensityDichotomy) (hJ1 : JointDensityByDimension)
    (hWts : ParallelSymmetricWeightsExist) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (κ : ℤ) (m : ℕ) (hm : 2 ≤ m) (L Y : Fld)
    [NumberField L] (π : Cusp L (Fin m)) (V : Rep m (Ol p)) (μ : HodgeTateWeightFamily p) (hL : Fd L)
    (hA : Aut L ι (AutomorphyLifting.E.hf m) μ V π) (hP : IsSymmetricallyPolarised L (AutomorphyLifting.E.hf m) V) (hB : HasBigAdjointImage L V) (hY : FiniteDimensional ℚ Y) :
    ∃ (ν : HodgeTateWeightFamily p) (F Yav : Fld) (_ : NumberField F) (A₀ : Rep m (Ol p)) (π₁ : Cusp F (Fin m)),
      DworkFamily.IsRegularHodgeTate m ν ∧ Gap κ ν ∧ Y ≤ Yav ∧ Ext L F Yav ∧ FiniteDimensional ℚ Yav ∧ Cong F A₀ V ∧
      IsRep (Gal F) A₀ ∧ HasBigAdjointImage F A₀ ∧ (IsPolarisedOnTraces F (AutomorphyLifting.E.hf m) A₀ → IsSymmetricallyPolarised F (AutomorphyLifting.E.hf m) A₀) ∧
      Aut F ι (AutomorphyLifting.E.hf m) ν A₀ π₁ ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph π₁ P := by
  have hfin := fd_fin hL
  have hRep : IsRep (Gal L) V := hA.att.1
  have hJ := hJ1 hJ0 p m m L V V hfin hRep hRep hB
  have hStr : StrIrr L V := hJ.2.1
  have hIrr : Irr (Gal L) (gen V) := hStr L le_rfl hfin
  have hU1 := hWB hFr p m L V hL hRep hB
  have hU2 := hWP hFr p m L (AutomorphyLifting.E.hf m) V (by omega) hL hRep hIrr hP
  obtain ⟨k, Y1, hAv1, hW⟩ := hyp197.2.2.2.2.2.2.1 p m L V _ _ hL hU1 hU2
  have := hAv1.fin
  obtain ⟨Yav, hAv, hXY⟩ := hyp197.1 L (Y ⊔ Y1) hL inferInstance
  obtain ⟨ν, hReg, hyp334, hGap⟩ := hWts p m κ hm
  obtain ⟨L0, hNF, -, -, hDj0, hTw, hFdF, -, J, hJf, ρ, hSmallSpreadSmallDefect, hρ⟩ :=
    hW2T p m k ι L L Yav π V μ ν ∅ ∅ (by omega) hL hL (galOver_plusField hL) Relation.ReflTransGen.refl hAv hAv.le hA
      hStr hReg (hyp334 L) (by simp) (fun P _ h => absurd (off_empty P) h) dv_emptyset (fun P h => h.elim)
      (fun P _ h _ => absurd (off_empty P) h)
  have hDjF : LinearlyDisjointFromGalois L (L ⊔ L0) Yav := hyp197.2.2.2.2.2.1 L L L0 Yav le_rfl hAv.le hDj0
  have hExt : Ext L (L ⊔ L0) Yav := hyp197.2.2.1 L (L ⊔ L0) Yav hL hTw hDjF
  have hDj1 : LinearlyDisjointFromGalois L (L ⊔ L0) Y1 := hyp197.2.2.2.2.1 L (L ⊔ L0) Y1 Yav hDjF (le_trans le_sup_right hXY)
  have hWit := hW (L ⊔ L0) le_sup_left hFdF hDj1
  have := hJf
  obtain ⟨j, hj⟩ := hyp197.2.2.2.2.2.2.2.1 p m k (L ⊔ L0) V _ J ρ hWit hSmallSpreadSmallDefect fun j => ⟨(hρ j).1, (hρ j).2.1⟩
  have hRepj := (hρ j).1
  have hJj := hJ1 hJ0 p m m (L ⊔ L0) (ρ j) (ρ j) (fd_fin hFdF) hRepj hRepj hj.1
  have hIrrj : Irr (Gal (L ⊔ L0)) (gen (ρ j)) := hJj.2.1 (L ⊔ L0) le_rfl (fd_fin hFdF)
  obtain ⟨π₁, hA1, hS1⟩ := (hρ j).2.2 hIrrj
  exact ⟨ν, L ⊔ L0, Yav, hNF, ρ j, π₁, hReg, hGap, le_trans le_sup_left hXY, hExt, hAv.fin, (hρ j).2.1, hRepj,
    hj.1, hj.2, hA1, fun P hP => hS1 P hP (by simp)⟩

theorem seedF_of (hS : WeightAndCMTypeSubstatements) : SeedF := by
  obtain ⟨hWts, hCM, hAC, hTB, hTP, hTU, hTA, hTC, hGl⟩ := hS
  intro T hyp197 hS0 hW2T hWB hWP hAP hTwX hChr hBc hLZ hCr hFr hJ0 hJ1 hRT hCE
  intro p _ ι K M Y m₀ κ e hK hMu hAvM hAvY
  obtain ⟨m, L, hNL, π, V, μ, hm, hExt0, hA, hP, hB, hAbs⟩ := hS0 p ι K M Y (max m₀ 1) hK hMu hAvM hAvY
  have hm2 : 2 ≤ m := by have := le_max_right m₀ 1; omega
  have hL := hExt0.fd
  obtain ⟨ν, F, Yav, hNF, A₀, π₁, hReg, hGap, hYY, hTopLevelFamilyCondition, hYfin, hCg, hRep0, hBig0, hPT, hA1, hS1⟩ :=
    BaseCaseWeightStep.exists_automorphic_change_of_weight hyp197 hW2T hWB hWP hFr hJ0 hJ1 hWts ι κ m hm2 L Y π V μ hL hA hP hB hAvY.fin
  have hFF : Fd F := hTopLevelFamilyCondition.fd
  have hLF : L ≤ F := hyp197.2.2.2.1 L F Yav hTopLevelFamilyCondition
  have hPol0 : IsSymmetricallyPolarised F (AutomorphyLifting.E.hf m) A₀ := hPT (hAP p m ι F (AutomorphyLifting.E.hf m) ν A₀ π₁ (by omega) hFF hA1).1
  obtain ⟨E, hEdef⟩ : ∃ E : ℤ, E = e m - AutomorphyLifting.E.hf m := ⟨_, rfl⟩
  have hE : AutomorphyLifting.E.hf m + E = e m := by rw [hEdef]; ring
  obtain ⟨a, ha⟩ := hCM p F E hFF
  obtain ⟨Y2, hAv2, hY2⟩ := hyp197.1 F Yav hFF hYfin
  obtain ⟨L2, hNL2, θ, χ, hTw2, hFd2, hDj2, hAχ, hSχ, hPχ, hCrχ⟩ := hChr p ι F Y2 E a hFF hAv2 ha
  have hExt2 : Ext F L2 Y2 := hyp197.2.2.1 F L2 Y2 hFF hTw2 hDj2
  have hFL2 : F ≤ L2 := hyp197.2.2.2.1 F L2 Y2 hExt2
  have hfin2 := fd_fin hFd2
  have hJ := hJ1 hJ0 p m m F A₀ A₀ (fd_fin hFF) hRep0 hRep0 hBig0
  have hEpsilonIrreducibleRankTwo : Irr (Gal L2) (gen A₀) := hJ.2.1 L2 hFL2 hfin2
  obtain ⟨π₂, hA2, hS2⟩ := hBc p m ι F L2 (AutomorphyLifting.E.hf m) ν A₀ π₁ (by omega) hFF hFd2 hFL2 hA1 hEpsilonIrreducibleRankTwo
  obtain ⟨π₃, hA3, hS3⟩ := hTwX p m ι L2 (AutomorphyLifting.E.hf m) E ν a A₀ θ π₂ χ (by omega) hFd2 hA2 hAχ hEpsilonIrreducibleRankTwo
  rw [hE] at hA3
  have hSph2 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₂ P := fun P hP => hS2 P hP (hS1 P hP)
  have hRep2 : IsRep (Gal L2) A₀ := isRep_mono (gal_anti hFL2) hRep0
  have hRepχ : IsRep (Gal L2) (c1 θ) := hAχ.att.1
  have hAdequacyOfBigResidualImage : HasBigAdjointImage L2 A₀ := (hJ.2.2.2 L2 hFL2 hfin2).2
  have hPcr0 : ∃ ν', IsPotCrystallineWithWeights L2 ν' A₀ ∧ (T → ν' = ν) := by
    by_cases hT : T
    · refine ⟨ν, fun P hP hpP => ?_, fun _ => rfl⟩
      have := hCE hT p m ι L2 ν A₀ π₂ trivial hFd2 hA2 hAdequacyOfBigResidualImage (fun P hP _ => hSph2 P hP) P hP hpP
      exact ⟨pcr_of_crystalline hfin2 this.1, this.2⟩
    · obtain ⟨ν', h'⟩ := hGl p m L2 A₀ hfin2 fun P hP hpP => by
        obtain ⟨h1, M', h2, -⟩ := hCr p m ι L2 ν A₀ π₂ (by omega) hFd2 hA2 hEpsilonIrreducibleRankTwo P hP hpP (hSph2 P hP)
        exact ⟨h1, M', h2⟩
      exact ⟨ν', h', fun h => absurd h hT⟩
  obtain ⟨ν', hPcr, hTν⟩ := hPcr0
  have hPcrχ : IsPotCrystallineWithWeights L2 (fun j => {a j}) (c1 θ) := fun P hP hpP =>
    ⟨pcr_of_crystalline hfin2 (hCrχ P hP hpP).1, (hCrχ P hP hpP).2⟩
  have hPol : IsSymmetricallyPolarised L2 (e m) (TensorProductLifting.tw A₀ θ) := by
    have := hTP p m L2 (AutomorphyLifting.E.hf m) E A₀ θ (polS_mono hFL2 hPol0) hPχ
    rwa [hE] at this
  refine ⟨m, L2, hNL2, π₃, TensorProductLifting.tw A₀ θ, fun j => (ν j).map (· + a j), lt_of_le_of_lt (le_max_left _ _) hm,
    hyp197.2.1 K L L2 Y Yav hExt0 (hyp197.2.1 L F L2 Yav Y2 hTopLevelFamilyCondition hExt2 hY2) hYY,
    ⟨hA3, fun P hP hpP => hS3 P hP (hSph2 P hP) (hSχ P hP hpP), hPol, hTB p m L2 A₀ θ hAdequacyOfBigResidualImage,
      fun P hP hpP => hTU p m ι L2 P A₀ θ hP hpP hfin2 hRep2 hRepχ
        ((hLZ p m ι L2 (AutomorphyLifting.E.hf m) ν A₀ π₂ (by omega) hFd2 hA2 hEpsilonIrreducibleRankTwo P hP hpP).1 rfl (hSph2 P hP)).2
        ((hLZ p 1 ι L2 E (fun j => {a j}) (c1 θ) χ one_pos hFd2 hAχ (irr_one _ _) P hP hpP).2 rfl),
      ⟨fun j => (ν' j).map (· + a j), hTC hRT p m L2 ν' a A₀ θ hFd2 hRep2 hRepχ hPcr hPcrχ,
        fun hT => by rw [hTν hT]⟩⟩,
    gap_shift a hGap,
    hTA p m K M L2 A₀ θ (hAC p m K M L2 V A₀ (absorbsResidualReps_mono (le_trans hLF hFL2) hAbs) (cong_mono hFL2 hCg))⟩

end BaseCaseWeightStep
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace TwistPolarisedPure
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem charpoly_unit_smul {R : Type} [CommRing R] {k : ℕ} (c : Rˣ) (M : Matrix (Fin k) (Fin k) R) :
    ((c : R) • M).charpoly = C ((c : R) ^ k) * M.charpoly.comp (C ((c⁻¹ : Rˣ) : R) * X) := by
  have hN : Matrix.charmatrix ((c : R) • M) = (C (c : R)) •
      (Polynomial.compRingHom (C ((c⁻¹ : Rˣ) : R) * X)).mapMatrix (Matrix.charmatrix M) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.coe_compRingHom_apply, Polynomial.sub_comp, X_comp, C_comp, smul_eq_mul, mul_sub, ← mul_assoc,
        ← C_mul, Units.mul_inv, C_1, one_mul]
    · simp only [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.coe_compRingHom_apply, neg_comp, C_comp, smul_eq_mul, mul_neg, ← C_mul]
  rw [Matrix.charpoly, hN, Matrix.det_smul, ← RingHom.map_det, Fintype.card_fin, ← C_pow]
  rfl

theorem charpoly_unit_smul_pow {R : Type} [CommRing R] {k : ℕ} (c : Rˣ) (M : Matrix (Fin k) (Fin k) R) (d : R)
    (h : M.charpoly = (X - C d) ^ k) : ((c : R) • M).charpoly = (X - C ((c : R) * d)) ^ k := by
  rw [charpoly_unit_smul, h, pow_comp, Polynomial.sub_comp, X_comp, C_comp, C_pow, ← mul_pow]
  congr 1
  rw [mul_sub, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul, ← C_mul]

variable {p : ℕ} [Fact p.Prime]

theorem eps_ne (g : G) : eps p g ≠ 0 := by
  unfold AutomorphyLiftingStatement.eps
  rw [_root_.map_ne_zero]
  exact fun h => (cyclotomicCharacter Qb p g.toRingEquiv).ne_zero (Subtype.ext h)

theorem map_tw_val {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {k : ℕ} (A : Rep k R) (θ : G → Rˣ)
    (g : G) : (Matrix.GeneralLinearGroup.map f (TensorProductLifting.tw A θ g)).val =
      f (θ g : R) • (Matrix.GeneralLinearGroup.map f (A g)).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

theorem map_tw_inv_val {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {k : ℕ} (A : Rep k R)
    (θ : G → Rˣ) (g : G) : (Matrix.GeneralLinearGroup.map f (TensorProductLifting.tw A θ g))⁻¹.val =
      f ((θ g)⁻¹ : Rˣ) • (Matrix.GeneralLinearGroup.map f (A g))⁻¹.val := by
  rw [← map_inv, ← map_inv]
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.mul_diagonal, mul_comm]

theorem conj_tw {k : ℕ} (A : Rep k (Ol p)) (θ : G → (Ol p)ˣ) (g : G) (Z : Matrix (Fin k) (Fin k) (Ql p)) :
    (gen (TensorProductLifting.tw A θ) g).val * Z * (gen (TensorProductLifting.tw A θ) g)⁻¹.val = (gen A g).val * Z * (gen A g)⁻¹.val := by
  have h1 := map_tw_val (algebraMap (Ol p) (Ql p)) A θ g
  have h2 := map_tw_inv_val (algebraMap (Ol p) (Ql p)) A θ g
  change (Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw A θ g)).val * Z *
    (Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw A θ g))⁻¹.val = _
  rw [h1, h2]
  have h3 : algebraMap (Ol p) (Ql p) (θ g : Ol p) * algebraMap (Ol p) (Ql p) ((θ g)⁻¹ : (Ol p)ˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3, one_smul]
  rfl

theorem twBig : WeightFamilyOverP.TwBigP := by
  intro p m _ L A θ ⟨h2, N, hLN, hfin, hAd, hSc⟩
  refine ⟨h2, N, hLN, hfin, fun W hW hst => hAd W hW fun g hg Z hZ => ?_, fun g hg => ?_⟩
  · rw [← conj_tw A θ g Z]; exact hst g hg Z hZ
  · obtain ⟨c, hc⟩ := hSc g hg
    refine ⟨IsLocalRing.residue (Ol p) (θ g : Ol p) * c, ?_⟩
    have h1 := map_tw_val (IsLocalRing.residue (Ol p)) A θ g
    change (Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw A θ g)).val.charpoly = _
    rw [h1]
    have := charpoly_unit_smul_pow (Units.map (IsLocalRing.residue (Ol p)).toMonoidHom (θ g)) _ c hc
    simp only [Units.coe_map, MonoidHom.coe_coe] at this
    exact this

theorem tn_val_eq_smul_of_right_eq_smul {R : Type} [CommRing R] {n k : ℕ} (σ : Rep n R) (w w' : Rep k R) (g : G) (u : R)
    (h : (w' g).val = u • (w g).val) : (tn σ w' g).val = u • (tn σ w g).val := by
  ext i j
  simp [PolarisedDeformation.tn, Matrix.GeneralLinearGroup.kronecker, Matrix.kroneckerMap_apply, h, Matrix.smul_apply, mul_left_comm]

theorem twAbs : WeightFamilyOverP.TwAbsP := by
  intro p m _ K M L A θ h n σ hσ hM g hg
  have h0 := h n σ hσ hM g hg
  set u : (kl p)ˣ := Units.map (IsLocalRing.residue (Ol p)).toMonoidHom (θ g) with hu
  have e1 : (red (TensorProductLifting.tw A θ) g).val = (u : kl p) • (red A g).val := by
    have := map_tw_val (IsLocalRing.residue (Ol p)) A θ g
    simp only [hu, Units.coe_map, MonoidHom.coe_coe]
    exact this
  have e2 := tn_val_eq_smul_of_right_eq_smul σ (red A) (red (TensorProductLifting.tw A θ)) g (u : kl p) e1
  rw [e2, e1, charpoly_unit_smul, charpoly_unit_smul, h0, pow_comp, mul_pow, ← C_pow, ← pow_mul, mul_comm m n]

theorem twPol : WeightFamilyOverP.TwPolP := by
  intro p m _ L e e' A θ hA hθ c hc
  have ex : ∀ (k : ℕ) (f : ℤ), (k : ℤ) - 1 - ((k : ℤ) - 1 - f) = f := fun _ _ => by ring
  obtain ⟨J, hs, hd, hJ⟩ := hA c hc
  obtain ⟨J1, -, hd1, hJ1⟩ := hθ c hc
  simp only [ex] at hJ hJ1 ⊢
  refine ⟨J, hs, hd, fun g hg => ?_⟩
  have hd1' : J1 0 0 ≠ 0 := by rwa [Matrix.det_unique] at hd1
  have k1 := congrFun (congrFun (hJ1 g hg) 0) 0
  simp [gen, TensorProductLifting.dg, Matrix.mul_apply] at k1
  have hk : eps p g ^ e' * (algebraMap (Ol p) (Ql p) (θ g : Ol p) *
      algebraMap (Ol p) (Ql p) (θ (c * g * c) : Ol p)) = 1 := by
    have ha : ∀ x : Ol p, algebraMap (Ol p) (Ql p) x = (x : Ql p) := fun _ => rfl
    apply mul_right_cancel₀ hd1'
    simp only [ha]
    linear_combination k1
  have h1 := map_tw_val (algebraMap (Ol p) (Ql p)) A θ g
  have h2 := map_tw_val (algebraMap (Ol p) (Ql p)) A θ (c * g * c)
  change eps p g ^ (e + e') • ((Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw A θ g)).valᵀ * J *
    (Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw A θ (c * g * c))).val) = J
  rw [h1, h2]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  convert hJ g hg using 2
  rw [zpow_add₀ (eps_ne g)]
  linear_combination (eps p g ^ e) * hk
  rfl

theorem twPure (hU : WeightFamilyOverP.UPureUpP) : WeightFamilyOverP.TwPureP := by
  rintro p m _ ι L P A θ hPm hpP hfin hA hθ ⟨N1, hLN1, hf1, hU1, hp1⟩ ⟨N2, hLN2, hf2, hU2, -⟩
  refine ⟨N1 ⊔ N2, le_trans hLN1 le_sup_left, inferInstance, fun g hg => ?_, fun φ hφ α β hα hβ => ?_⟩
  · have h1 : A g = 1 := hU1 g ⟨hg.1, WeightFamilyOverP.gal_anti le_sup_left hg.2⟩
    have h2 := hU2 g ⟨hg.1, WeightFamilyOverP.gal_anti le_sup_right hg.2⟩
    have hθ1 : (θ g : Ol p) = 1 := by
      have := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) h2
      simpa [TensorProductLifting.dg] using this
    simp only [TensorProductLifting.tw, h1, mul_one]
    ext i j
    simp [TensorProductLifting.dg, hθ1, Matrix.one_apply, Matrix.diagonal_apply]
  · have hp := hU p m ι L N1 (N1 ⊔ N2) P A hA hLN1 le_sup_left hf1 inferInstance hPm hpP hU1 hp1 φ hφ
    set u : (Ql p)ˣ := Units.map (algebraMap (Ol p) (Ql p) : Ol p →* Ql p) (θ φ) with hu
    have hv : (gen (TensorProductLifting.tw A θ) φ).val = (u : Ql p) • (gen A φ).val := by
      have := map_tw_val (algebraMap (Ol p) (Ql p)) A θ φ
      simp only [hu, Units.coe_map, MonoidHom.coe_coe]
      exact this
    have root : ∀ x, (gen (TensorProductLifting.tw A θ) φ).val.charpoly.IsRoot x →
        (gen A φ).val.charpoly.IsRoot (((u⁻¹ : (Ql p)ˣ) : Ql p) * x) := by
      intro x hx
      rw [hv, charpoly_unit_smul] at hx
      simp only [IsRoot, eval_mul, eval_C, eval_comp, eval_X] at hx
      exact (mul_eq_zero.1 hx).resolve_left (pow_ne_zero _ u.ne_zero)
    have := hp _ _ (root α hα) (root β hβ)
    rw [map_mul, map_mul, norm_mul, norm_mul] at this
    have hn : ‖ι ((u⁻¹ : (Ql p)ˣ) : Ql p)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, _root_.map_ne_zero]; exact Units.ne_zero _
    exact mul_left_cancel₀ hn this

end TwistPolarisedPure
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace SymmetricParallelWeights

def wl (m : ℕ) (t : ℤ) : Multiset ℤ := (Multiset.range m).map fun i : ℕ => -(((m : ℤ) - 1) * t) + (2 * t + 1) * i

theorem nodup_wl_of_nonneg (m : ℕ) {t : ℤ} (ht : 0 ≤ t) : (wl m t).Nodup := by
  refine Multiset.Nodup.map (fun x y h => ?_) (Multiset.nodup_range m)
  have hs : (2 * t + 1) ≠ 0 := by omega
  have : (2 * t + 1) * (x : ℤ) = (2 * t + 1) * y := by simpa using h
  exact_mod_cast mul_left_cancel₀ hs this

theorem map_hf_sub_wl_eq_self (m : ℕ) (hm : 1 ≤ m) {t : ℤ} (ht : 0 ≤ t) : (wl m t).map (AutomorphyLifting.E.hf m - ·) = wl m t := by
  have hnd := nodup_wl_of_nonneg m ht
  rw [Multiset.Nodup.ext (hnd.map (sub_right_injective)) hnd]
  intro x
  simp only [wl, Multiset.mem_map, Multiset.mem_range]
  have hf : AutomorphyLifting.E.hf m = (m : ℤ) - 1 := by simp only [AutomorphyLifting.E.hf]; omega
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨m - 1 - i, by omega, ?_⟩
    have hc : ((m - 1 - i : ℕ) : ℤ) = (m : ℤ) - 1 - i := by omega
    rw [hc, hf]; ring
  · rintro ⟨i, hi, rfl⟩
    refine ⟨_, ⟨m - 1 - i, by omega, rfl⟩, ?_⟩
    have hc : ((m - 1 - i : ℕ) : ℤ) = (m : ℤ) - 1 - i := by omega
    rw [hc, hf]; ring

theorem parallelSymmetricWeightsExist_holds : WeightFamilyOverP.ParallelSymmetricWeightsExist := by
  intro p _ m κ hm
  obtain ⟨t, ht, htκ⟩ : ∃ t : ℤ, 0 ≤ t ∧ κ ≤ t := ⟨|κ|, abs_nonneg _, le_abs_self _⟩
  refine ⟨fun _ => wl m t, fun _ => ⟨nodup_wl_of_nonneg m ht, by simp [wl]⟩,
    fun K τ => ⟨fun _ _ => rfl, fun _ _ _ => (map_hf_sub_wl_eq_self m (by omega) ht).symm⟩, ?_⟩
  intro j x hx y hy hxy
  simp only [wl, Multiset.mem_map, Multiset.mem_range] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨i', -, rfl⟩ := hy
  have hne : (i : ℤ) ≠ i' := fun h => hxy (by rw [h])
  rw [show -(((m : ℤ) - 1) * t) + (2 * t + 1) * (i : ℤ) - (-(((m : ℤ) - 1) * t) + (2 * t + 1) * (i' : ℤ)) =
    (2 * t + 1) * ((i : ℤ) - i') by ring, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * t + 1)]
  have : 1 ≤ |(i : ℤ) - i'| := Int.one_le_abs (sub_ne_zero.2 hne)
  nlinarith

end SymmetricParallelWeights
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace TwistPotentiallyCrystalline
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem pred_cast {A : Type} [CommRing A] {m n : ℕ} (e : m = n) (f : ∀ a : ℕ, Rep a A → Prop) {ρ : Rep m A}
    {ρ' : Rep n A} (h : ∀ g i j, (ρ g).val i j = (ρ' g).val (Fin.cast e i) (Fin.cast e j)) (hp : f m ρ) :
    f n ρ' := by
  subst e
  have : ρ = ρ' := funext fun g => Units.ext (Matrix.ext fun i j => h g i j)
  exact this ▸ hp

theorem tensor_character_entry_eq_twist {A : Type} [CommRing A] {n : ℕ} (R : Rep n A) (θ : G → Aˣ) (g : G) (i j : Fin (n * 1)) :
    (tn R (c1 θ) g).val i j = (TensorProductLifting.tw R θ g).val (Fin.cast (Nat.mul_one n) i) (Fin.cast (Nat.mul_one n) j) := by
  have key : ∀ i : Fin (n * 1), finProdFinEquiv.symm i = (Fin.cast (Nat.mul_one n) i, (0 : Fin 1)) := fun i => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [finProdFinEquiv])
  simp [PolarisedDeformation.tn, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.GeneralLinearGroup.kronecker, Matrix.reindex_apply, key,
    Matrix.diagonal_mul, mul_comm]

theorem weightsOfTwist_holds : WeightFamilyOverP.WeightsOfTwist := by
  intro hRT p m _ L ν a A θ hFd hA hθ hP hPθ
  have hRel : IsConnectedOverP A A := fun _ _ _ _ _ => Relation.ReflTransGen.refl
  have h := ((hRT p m L A A ν hFd hA hA hP hP hRel).2.1 1 (c1 θ) (fun j => {a j}) hθ hPθ).1
  have hw : (fun j => multisetSumset (ν j) ({a j} : Multiset ℤ)) = fun j => (ν j).map (· + a j) := by
    funext j
    simp [PolarisedDeformation.multisetSumset, Multiset.bind_singleton]
  rw [hw] at h
  intro P hPm hpP
  obtain ⟨h1, h2⟩ := h P hPm hpP
  exact ⟨pred_cast (Nat.mul_one m) (fun _ ρ => PadicHodge.D.IsPotentiallyCrystalline₂ L P ρ) (tensor_character_entry_eq_twist A θ) h1,
    pred_cast (Nat.mul_one m) (fun k ρ => PadicHodge.D.dR k p L P ρ fun j => (ν j).map (· + a j)) (tensor_character_entry_eq_twist A θ) h2⟩

end TwistPotentiallyCrystalline
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace PurityBaseChange

theorem upure_up : WeightFamilyOverP.UPureUpP := by
  intro p n _ ι L N N' P r hr hLN hNN' hfN hfN' hPm hpP hU hpure φ hφ α β hα hβ
  haveI := hPm
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob N P
  obtain ⟨f, hf0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hNN' P
  have hd : WeilDeligneTheory.IsDeg N P φ (f * 1) := WeilDeligneTheory.isDeg_sub hNN' hf (WeilDeligneTheory.frob_iff.1 hφ)
  rw [mul_one] at hd
  have hi : (ψ ^ (f : ℤ))⁻¹ * φ ∈ WeilDeligneTheory.LocalInertiaGroup N P := (WeilDeligneTheory.isDeg_iff hψ).1 hd
  have hφeq : φ = ψ ^ f * ((ψ ^ (f : ℤ))⁻¹ * φ) := by simp
  have hψL : ψ ∈ Gal L := WeightFamilyOverP.gal_anti hLN hψ.1
  have hiL : (ψ ^ (f : ℤ))⁻¹ * φ ∈ Gal L := WeightFamilyOverP.gal_anti hLN hi.2
  have hri : r ((ψ ^ (f : ℤ))⁻¹ * φ) = 1 := hU _ hi
  have hpow : ∀ k : ℕ, r (ψ ^ k) = r ψ ^ k := by
    intro k
    induction k with
    | zero =>
      have h1 := hr.1 1 (Gal L).one_mem 1 (Gal L).one_mem
      rw [mul_one] at h1
      simpa using (mul_eq_left.1 h1.symm)
    | succ k ih => rw [pow_succ, hr.1 _ (pow_mem hψL k) _ hψL, ih, pow_succ]
  have hrφ : r φ = r ψ ^ f := by
    rw [hφeq, hr.1 _ (pow_mem hψL f) _ hiL, hri, mul_one, hpow]
  have hgen : (gen r φ).val = (gen r ψ).val ^ f := by
    simp [AutomorphyLiftingStatement.gen, hrφ, map_pow, Units.val_pow_eq_pow_val]
  have key : ∀ x, (gen r φ).val.charpoly.IsRoot x → ∃ y, (gen r ψ).val.charpoly.IsRoot y ∧ x = y ^ f := by
    intro x hx
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, hgen, spectrum.map_pow_of_pos _ hf0] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, Matrix.mem_spectrum_iff_isRoot_charpoly.1 hy, rfl⟩
  obtain ⟨a, ha, rfl⟩ := key α hα
  obtain ⟨b, hb, rfl⟩ := key β hβ
  rw [map_pow, map_pow, norm_pow, norm_pow, hpure ψ hψ a b ha hb]

end PurityBaseChange
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def W2I : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K₀ K Y : Fld) [NumberField K] (π : Cusp K (Fin n))
  (r : Rep n (Ol p)) (μ ν : HodgeTateWeightFamily p) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)), 1 < n → Fd K₀ → Fd K → GalOver (kp K₀) K →
  FieldTower₃ K₀ K → IsAvoidField K₀ Y → K ≤ Y → Aut K ι (AutomorphyLifting.E.hf n) μ r π → StrIrr K r → DworkFamily.IsRegularHodgeTate n ν → AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) ν →
  p ∉ B₀ → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl K₀ P) → IsSplitPlaceSetAwayFromEll p K U₀ → (∀ P ∈ U₀, ¬ Off B₀ P ∧ HasIwahoriFixedVector π P) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∉ U₀ → Sph π P) → ContainsTwoPRootsOfUnity p K₀ →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc K₀ P ≤ Gal K) →
  ∃ Lz : Fld, FieldTower₃ K₀ Lz ∧ Fd Lz ∧ LinearlyDisjointFromGalois K₀ Lz Y ∧ FieldTower₃ K (K ⊔ Lz) ∧ Fd (K ⊔ Lz) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Ine P ⊓ Gal K₀ ≤ Gal Lz ∧ Spl Lz P) ∧
    ∀ (k : ℕ) (Y' : Fld), IsAvoidField Lz Y' → ∃ (L₁ L₀ : Fld) (_ : NumberField (K ⊔ L₀ : Fld)),
      FieldTower₃ Lz L₁ ∧ FieldTower₃ L₁ L₀ ∧ Fd L₁ ∧ Fd L₀ ∧ LinearlyDisjointFromGalois Lz L₀ Y' ∧ FieldTower₃ K (K ⊔ L₀) ∧ Fd (K ⊔ L₀) ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Ine P ⊓ Gal Lz ≤ Gal L₁ ∧
        ∀ g ∈ Gal (K ⊔ Lz), ∃ h ∈ Gal (K ⊔ L₁), h⁻¹ * g ∈ loc (K ⊔ Lz) P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L₁ P ≤ Gal L₀) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L₀ P) ∧
      ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep n (Ol p)), Near k (K ⊔ L₀) r ρ ∧
        ∀ j, IsRep (Gal (K ⊔ L₁)) (ρ j) ∧ Cong (K ⊔ L₀) (ρ j) r ∧ (Irr (Gal (K ⊔ L₀)) (gen (ρ j)) →
          ∃ π' : Cusp (K ⊔ L₀ : Fld) (Fin n), Aut (K ⊔ L₀) ι (AutomorphyLifting.E.hf n) ν (ρ j) π' ∧
            (∀ P : Ideal Zb, P.IsMaximal → P ∉ U₀ → Sph π' P) ∧ ∀ P ∈ U₀, HasIwahoriFixedVector π' P)
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.UnipotentOfCongruence

theorem zero_of_all {p : ℕ} [Fact p.Prime] (x : Ol p) (h : ∀ k : ℕ, x ∈ Ideal.span {((p : Ol p) ^ k)}) :
    x = 0 := by
  have hp : ‖((p : ℕ) : Ql p)‖ < 1 := by
    have h1 := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at h1
    rw [h1]
    exact Padic.norm_p_lt_one
  have hle : ∀ k : ℕ, ‖(x : Ql p)‖ ≤ ‖((p : ℕ) : Ql p)‖ ^ k := by
    intro k
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (h k)
    have h1 : (x : Ql p) = (a : Ql p) * ((p : ℕ) : Ql p) ^ k := by
      rw [← ha]; push_cast; rfl
    have h2 : ‖(a : Ql p)‖ ≤ 1 := by
      have h3 := (Valuation.mem_valuationSubring_iff _ _).1 a.2
      change ‖(a : Ql p)‖₊ ≤ 1 at h3
      exact_mod_cast h3
    rw [h1, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) h2
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp
  have h0 : ‖(x : Ql p)‖ ≤ 0 := ge_of_tendsto' ht hle
  exact Subtype.ext (norm_le_zero_iff.1 h0)

theorem sub_one_sq_eq_zero_of_trace_det {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (ht : M.trace = 2) (hd : M.det = 1) :
    (M - 1) ^ 2 = 0 := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  · linear_combination M 0 0 * ht - hd
  · linear_combination M 0 1 * ht
  · linear_combination M 1 0 * ht
  · linear_combination M 1 1 * ht - hd

theorem unip_of_cong {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) (g : G)
    (h : ∀ k : ℕ, (r g).val.trace - 2 ∈ Ideal.span {((p : Ol p) ^ k)} ∧
      (r g).val.det - 1 ∈ Ideal.span {((p : Ol p) ^ k)}) : ((gen r g).val - 1) ^ 2 = 0 := by
  have ht : (r g).val.trace = 2 := sub_eq_zero.1 (zero_of_all _ fun k => (h k).1)
  have hd : (r g).val.det = 1 := sub_eq_zero.1 (zero_of_all _ fun k => (h k).2)
  have he : (gen r g).val = (algebraMap (Ol p) (Ql p)).mapMatrix (r g).val := rfl
  rw [he, ← map_one (algebraMap (Ol p) (Ql p)).mapMatrix, ← map_sub, ← map_pow, sub_one_sq_eq_zero_of_trace_det _ ht hd, map_zero]

end DeRhamReciprocity.F.UnipotentOfCongruence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ResidualRamificationStatements.PotentiallyCrystallineWeightBox
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity

lemma card_deRham_weights_eq {p n : ℕ} [Fact p.Prime] (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {M : HodgeTateWeightFamily p}
    (h : PadicHodge.D.dR n p K P r M) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) : (M j).card = n := by
  obtain ⟨-, h2⟩ := h
  obtain ⟨hD, hH⟩ := h2 j hj
  obtain ⟨-, hE⟩ := hL.hodgeTateOfDeRham n _ _ hD
  obtain ⟨M', hc, hM'⟩ := hE 1
  have hMM : M j = M' := by
    ext i
    exact (hH i).trans (hM' i).symm
  rw [hMM, hc]

lemma ind_eq {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {P P' : Ideal Zb} (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j P') :
    P = P' :=
  Submodule.ext fun x => (h x).trans (h' x).symm

def nu {p : ℕ} [Fact p.Prime] (M : Ideal Zb → HodgeTateWeightFamily p) : HodgeTateWeightFamily p := fun j =>
  if h : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ PadicHodge.Ind j P then M h.choose j else {0, 0}

lemma nu_eq {p : ℕ} [Fact p.Prime] (M : Ideal Zb → HodgeTateWeightFamily p) {j : Qb →+* Ql p} {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) (hj : PadicHodge.Ind j P) : nu M j = M P j := by
  have hex : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ PadicHodge.Ind j P := ⟨P, hP, hp, hj⟩
  rw [nu, dif_pos hex, ind_eq hex.choose_spec.2.2 hj]

theorem isPotCrystallineWithWeights_box (hB : CrystallineOverP₂) {p : ℕ} [Fact p.Prime] (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K]
    {μ : HodgeTateWeightFamily p} {r : Rep 2 (Ol p)} {π : Cusp K (Fin 2)} (hK : Fd K) (hA : Aut K ι 1 μ r π)
    (hI : Irr (Gal K) (gen r)) (hS : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Sph π P) :
    ∃ ν : HodgeTateWeightFamily p, (∀ j, (ν j).card = 2) ∧ IsPotCrystallineWithWeights K ν r := by
  have h1 : ∀ P : Ideal Zb, ∃ M : HodgeTateWeightFamily p, P.IsMaximal → (p : Zb) ∈ P →
      PadicHodge.D.cris 2 p K P r ∧ PadicHodge.D.dR 2 p K P r M := by
    intro P
    by_cases h : P.IsMaximal ∧ (p : Zb) ∈ P
    · obtain ⟨hc, M, hM, -⟩ := hB p 2 ι K μ r π (by norm_num) hK hA hI P h.1 h.2 (hS P h.1 h.2)
      exact ⟨M, fun _ _ => ⟨hc, hM⟩⟩
    · exact ⟨fun _ => 0, fun a b => (h ⟨a, b⟩).elim⟩
  choose M hM using h1
  refine ⟨nu M, fun j => ?_, fun P hP hp => ⟨⟨K, le_rfl, inferInstance, (hM P hP hp).1⟩, ?_⟩⟩
  · unfold nu
    split_ifs with h
    · exact card_deRham_weights_eq hL (hM _ h.choose_spec.1 h.choose_spec.2.1).2 h.choose_spec.2.2
    · simp
  · obtain ⟨h0, h2⟩ := (hM P hP hp).2
    refine ⟨h0, fun j hj => ?_⟩
    rw [nu_eq M hP hp hj]
    exact h2 j hj

end DeRhamReciprocity.F.ResidualRamificationStatements.PotentiallyCrystallineWeightBox
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]
def IsBreakFreeDiagonalisable (r : Rep n (Ol p)) : Prop := ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ (H : Subgroup (PadicHodge.Γ p)) (χ : Fin n → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (a : PadicHodge.Γ p → Fin n → ℤ), PhiModuleTheory.P.Chr H χ a ∧
    (∀ γ, Function.Injective (a γ)) ∧ (∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk a k) ∧ PadicHodge.Rel (PadicHodge.localPullbackRep j r) (PadicHodge.dgL χ)
def AutomorphyLiftingUnitaryForm : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) R → AutomorphyLifting.UnrAe K R →
  IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf n) μ' R' π' → IsSphericalOverP p π' → (∀ g ∈ Gal K, red R g = red R' g) → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  IsPotCrystallineWithWeights K μ R → DworkFamily.IsRegularHodgeTate n μ → IsPotCrystallineWithWeights K μ' R' → IsBreakFreeDiagonalisable R → IsBreakFreeDiagonalisable R' →
  ∃ (L : Fld) (_ : NumberField L) (e : ℤ) (π : Cusp L (Fin n)), Ext K L Y ∧ IsAttachedToUnitaryCuspForm False L ι e μ R π ∧ IsSphericalOverP p π
end DeRhamReciprocity
end
end
