import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.SatakeParametersFromU
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.PatchingHypotheses
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.StandardBaseChoices
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeSubringExtension
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.GaloisCompositum
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.DegreeOneFrobenius
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.Patching.ShiftedVariables
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace FramedDeformation
namespace DoubleCosetFields

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

theorem dcW (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (t : LB.IwahoriDoubleCoset₃) :
    PhiModuleTheory.D.DcH 𝔇 t (W.e (W.P.t t)) ∧ (∀ δ : W.P.Δ, 𝔇.cls (W.e δ) = 1 ↔ (δ : W.LA.G LB.m) ∈ W.P.K) ∧
    (∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ) ∧
    {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite :=
  hDc (PS E hA) (ArithmeticGroupCohomology.GLq L Rank.r) (W.LA.G LB.m) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ (Classicality.GLLines L Rank.r) U _ W.Pk.𝒟 W.P IntegralDuality.InvariantDownwardFamily.all
    IntegralDuality.InvariantDownwardFamily.emp W.e 𝔇 W.φ W.ε t W.pat (EichlerShimuraIwahori.DoubleCosetUniqueness.pt_one W)

theorem phi_inj (x y : LB.IwahoriTorusMonoid) (h : (W.D.φ x : W.LA.G LB.m) = (W.D.φ y : W.LA.G LB.m)) : x = y := by
  have hx := W.he (W.e.symm x)
  have hy := W.he (W.e.symm y)
  rw [MulEquiv.apply_symm_apply] at hx hy
  have : W.e.symm x = W.e.symm y := by
    apply Subtype.ext
    rw [← hx, ← hy, h]
  simpa using congrArg W.e this

include W in
theorem iwS (hLP : ChangeOfWeight.T.LocPEx) (k : LB.IwahoriTorusMonoid) : 𝔇.cls k = 1 ↔ k.1 ∈ LB.IwahoriSet₂ := by
  rw [W.cls, EichlerShimuraIwahori.DoubleCosetUniqueness.cls_one_iff W]
  obtain ⟨P', e', -, hK, hφ, -, -, -, -, hIw, -⟩ := hLP l (OE E) E O' LB W.LA W.D (ArithmeticGroupCohomology.GLq L Rank.r) W.P.ι
  have h1 := hφ (e'.symm k)
  have h2 := hIw (e'.symm k)
  rw [MulEquiv.apply_symm_apply] at h1 h2
  rw [h1, ← h2, hK]

include W in
theorem dc0 (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (hLP : ChangeOfWeight.T.LocPEx) : PhiModuleTheory.D.DcH 𝔇 LB.t0c ⟨LB.t0, LB.t0_mem⟩ := by
  obtain ⟨P', e', -, hK, hφ, htor, -, hcls, -, -, ht0, -⟩ := hLP l (OE E) E O' LB W.LA W.D (ArithmeticGroupCohomology.GLq L Rank.r) W.P.ι
  obtain ⟨a, -, ha⟩ := htor LB.t0c
  have hφ0 : (W.D.φ ⟨LB.t0, LB.t0_mem⟩ : W.LA.G LB.m) = (P'.t LB.t0c : W.LA.G LB.m) := by
    rw [← ht0, hφ]
  have hc0 : LB.cls ⟨LB.t0, LB.t0_mem⟩ = LB.t0c := by
    rw [← ht0]
    exact (hcls (P'.t LB.t0c) LB.t0c).1 ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩
  have hW := W.tcl ⟨LB.t0, LB.t0_mem⟩ a (hφ0.trans ha)
  rw [hc0] at hW
  have heq : W.e (W.P.t LB.t0c) = ⟨LB.t0, LB.t0_mem⟩ := by
    apply phi_inj W
    rw [W.he, hW, hφ0, ha]
  have := (dcW W hDc LB.t0c).1
  rwa [heq] at this
end

end DoubleCosetFields
end FramedDeformation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace FramedDeformation.ChainLinkMonotone

theorem link_mono {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ : OE E} {c c' N : ℕ} (h : c' ≤ c) {R₀ A : CompleteNoetherianLocalAlgebra E}
    {J : Ideal R₀.R} {xb : R₀.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {y y' : OPt R₀ × OPt A}
    (hl : FramedDeformation.Link ϖ c N J xb y y') : FramedDeformation.Link ϖ c' N J xb y y' := by
  obtain ⟨B, φ, e, b, b', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  exact ⟨B, φ, e, b, b', h1, h2, h3,
    fun r a ha => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h) (h4 r a ha), h5, h6, h7, h8⟩

theorem chain_mono {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ : OE E} {c c' N : ℕ} (h : c' ≤ c) {R₀ A : CompleteNoetherianLocalAlgebra E}
    {J : Ideal R₀.R} {d : ℕ} {xb : R₀.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {y y' : OPt R₀ × OPt A}
    (hc : FramedDeformation.Chain ϖ c N J d xb y y') : FramedDeformation.Chain ϖ c' N J d xb y y' := by
  unfold FramedDeformation.Chain at hc ⊢
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact ih.tail ⟨hl.1, link_mono h hl.2⟩

theorem chain_tr {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ : OE E} {c c' N : ℕ} {R₀ A : CompleteNoetherianLocalAlgebra E}
    {J : Ideal R₀.R} {d : ℕ} {xb xb' : R₀.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {y y' z z' : OPt R₀ × OPt A}
    (hc : FramedDeformation.Chain ϖ c N J d xb y y') (h : c' ≤ c) (hx : xb' = xb) (hz : z = y) (hz' : z' = y') :
    FramedDeformation.Chain ϖ c' N J d xb' z z' := by
  subst hx hz hz'
  exact chain_mono h hc

theorem near_le {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
    {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] {F : ChangeOfWeight.FixedWeightSetting E m q k D U A Δ Tp}
    {a : OPt F.A₀} {c c' : ℕ} {ξ : OPt F.Z.R} (hn : F.Near a c ξ) (h : c' ≤ c) : F.Near a c' ξ :=
  fun r a' ha => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h) (hn r a' ha)

theorem admissible_update_independent_of_element {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
    {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : ChangeOfWeight.FixedWeightSetting E m q k D U A Δ Tp)
    (V : ChangeOfWeight.ProfiniteCoefficientModule A Δ) (J' : Ideal D.R₀.R) (c d : ℕ) (g g' : F.𝒜.𝔇.Tr l) {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}
    {Dn : ℕ → Set G} {δ : ℕ} {c₀ : G} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : (F.upd V J' c d g).Ok ex Q Dn δ c₀ a ε₀) : (F.upd V J' c d g').Ok ex Q Dn δ c₀ a ε₀ :=
  { h with }

end FramedDeformation.ChainLinkMonotone
end
end
section
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false

theorem ChangeOfWeight.galois_data_of_base : ChangeOfWeight.T.GalOfB := by
  intro L _ _ n₀ mC l _ ι E I Y s hR hS
  letI := I.rk
  intro gs ge
  have hK : 0 < I.Ks := hR.ring.pos
  have hck := hR.need.A.ck
  have hb : (Y.x.Kn + 6) * Y.x.bb = (Y.x.Kn + 2) * Y.x.bb + 4 * Y.x.bb := by ring
  have hc1 : 4 * Y.x.bb + 4 ≤ Y.x.c := by omega
  have hc2 : Y.x.c ≤ Y.x.N := hck.2
  have hm1 : 4 * Y.x.bb + 4 ≤ Y.x.cm := by unfold ChangeOfWeight.WeightChangeSteps.Cx.cm; omega
  have hm2 : Y.x.cm ≤ Y.x.c := by unfold ChangeOfWeight.WeightChangeSteps.Cx.cm; omega
  have ex : (ChangeOfWeight.WeightChangeSteps.PlainSetting Y.b Y.x).jΛ.comp ((ChangeOfWeight.WeightChangeSteps.PlainSetting Y.b Y.x).xΛ.comp (ChangeOfWeight.WeightChangeSteps.PlainSetting Y.b Y.x).Z.f) = I.j.comp I.x₀ := by
    rw [← hR.ring.x₀]; rfl
  have e0 : ((ChangeOfWeight.WeightChangeData.stX Y.b Y.x s 0).dg 0).comp (ChangeOfWeight.WeightChangeData.stX Y.b Y.x s 0).ιR = I.yk 0 := by
    have h := (hS.rings.ok 0).pt 0
    refine h.trans ?_
    show I.yk _ = I.yk 0
    congr 1
  have e1 : ((ChangeOfWeight.WeightChangeData.stX Y.b Y.x s (Fin.last _)).dg 1).comp (ChangeOfWeight.WeightChangeData.stX Y.b Y.x s (Fin.last _)).ιR =
      I.yk (Fin.last I.Ks) := by
    have h := (hS.rings.ok (Fin.last _)).pt 1
    refine h.trans ?_
    show I.yk _ = I.yk (Fin.last I.Ks)
    congr 1
    ext
    simp only [Fin.val_last, Fin.val_one]
    show min (I.Ks - 1 + 1) I.Ks = I.Ks
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FramedDeformation.ChainLinkMonotone.admissible_update_independent_of_element _ _ _ _ _ 1 _ (hR.need.H.fo ((s 0).R.lam 0) ((s 0).R.av 0) Y.x.c hc1 hc2)
  · exact FramedDeformation.ChainLinkMonotone.admissible_update_independent_of_element _ _ _ _ _ 1 _
      (hR.need.H.fo ((s (Fin.last _)).R.lam 1) ((s (Fin.last _)).R.av 1) Y.x.cm hm1 (hm2.trans hc2))
  · exact FramedDeformation.ChainLinkMonotone.chain_tr I.top.ch₀ le_rfl ex (Prod.ext hR.std.ok.ga.xs.2.2.2 rfl) (Prod.ext e0 rfl)
  · exact FramedDeformation.ChainLinkMonotone.near_le hR.ends.near.nearR (hm2.trans hc2)
  · exact FramedDeformation.ChainLinkMonotone.chain_tr I.top.ch₁ hm2 ex (Prod.ext e1 rfl) (Prod.ext hR.std.ok.ga.xR.2.2.2 rfl)
  · exact (hR.need.H.fo ((s 0).R.lam 0) ((s 0).R.av 0) Y.x.c hc1 hc2).sη
  · exact hR.std.ok.ga.xR.2.2.1

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.CharpolyTopCoefficient
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem card_complexPlaces_pos₃ : 0 < Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
  exact Fintype.card_pos_iff.mpr ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩

theorem q_pos (I : PatchingInputRecord L n₀ mC l ι E) : 0 < I.q := by
  have h1 := I.lq
  have h2 := I.one_lt
  have h3 := card_complexPlaces_pos₃ (L := L)
  unfold AutomorphicCohomology.lz at h1
  have h4 : n₀ * mC ≤ Fintype.card (AutomorphicRepresentationsGL.CP L) * (n₀ * mC) := Nat.le_mul_of_pos_left _ h3
  omega

theorem charpoly_coeff_top {R : Type} [CommRing R] [Nontrivial R] (m : ℕ) (M : Matrix (Fin m) (Fin m) R) (e : ℕ)
    (he : m ≤ e) : M.charpoly.coeff e = if e = m then 1 else 0 := by
  have hd : M.charpoly.natDegree = m := by simp [M.charpoly_natDegree_eq_dim]
  split_ifs with h
  · subst h
    have h1 := M.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hd] at h1
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem needH_of (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (e : ℕ) hc (hS : I.Std b e)
    (hF : letI := I.rk; ChangeOfWeight.WeightDescent₂.FoB b (I.x b e hc)) : letI := I.rk; AutomorphicDatumConditions b (I.x b e hc) := by
  let _ := I.rk
  have hk := hS.ok.hk
  refine
    { g1 := hk.t0.2
      hI := hk.idl
      datumShortExactIff := hk.k0.2.1
      th := hk.th
      hkQ := hk.thQ
      hkD := hk.thD
      hkA := hk.thA
      thOff := hk.thOff
      levelNonempty := ?_
      top := ?_
      dlp := hk.dlP
      box := ?_
      fo := hF }
  · intro n
    exact ⟨((I.Q n).φ ⟨0, q_pos I⟩)⁻¹, Or.inl ⟨⟨0, q_pos I⟩, rfl⟩⟩
  · intro γ e' hγ he'
    have hL : ∀ n, γ n ∈ Gal L := fun n => I.top.hL ▸ hS.ok.ga.den.1 n (hγ n)
    have ht := hk.th₀ γ hL e'
    have hc' : ∀ n, ((gen I.R' (γ n)).val.charpoly.coeff e' : Ql l) = if e' = n₀ * mC then 1 else 0 :=
      fun n => charpoly_coeff_top _ _ _ he'
    exact tendsto_nhds_unique (ht.congr hc') tendsto_const_nhds
  · intro μ hμ hB
    rw [(hS.ok.lo.bnd μ).2 hB]
    exact hS.ok.lo.jA₀

end ChangeOfWeight.CharpolyTopCoefficient
end
end
section

set_option linter.unusedVariables false
noncomputable section

theorem ChangeOfWeight.weight_chain_input_of_weightDescent (hSm : ChangeOfWeight.WeightDescent₂.T.SmallEx) (hFin : ChangeOfWeight.WeightDescent₂.T.FinOf) (hFo : ChangeOfWeight.WeightDescent₂.T.StandardFinitenessImplication) : ChangeOfWeight.T.NeedHOf := by
  intro n₀ mC l _ δ₁ δ₀ h1 h0
  by_cases hm : 0 < n₀ * mC
  · obtain ⟨ε₁, hε, hs⟩ := hSm l (n₀ * mC) δ₁ δ₀ hm h1 h0
    refine ⟨ε₁, hε, fun L _ _ ι E I hd1 hd0 hle => ⟨fun _ => 0, fun r b e hc hS _ => ?_⟩⟩
    let _ := I.rk
    have hpos : 0 < I.ε₀ := by
      have := hS.ok.hk.eps0.1
      rwa [hS.eq.2.2.2] at this
    have hsm : ChangeOfWeight.WeightDescent₂.Small I := by
      show ChangeOfWeight.WeightDescent₂.SmallN l (n₀ * mC) I.δ₁ I.δ₀ I.ε₀
      rw [hd1, hd0]; exact hs _ hpos hle
    exact ChangeOfWeight.CharpolyTopCoefficient.needH_of I b e hc hS (hFo I r b e hc hS hsm (hFin I r b e hc hS hsm))
  · refine ⟨1, one_pos, fun L _ _ ι E I hd1 hd0 hle => absurd I.one_lt (by omega)⟩

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight.GenericInitialElement

theorem genericInitialElementExists_holds : ChangeOfWeight.GenericElementStatements₂.GenericInitialElementExists := by
  intro L _ _ n₀ mC l _ ι E I
  obtain ⟨g, h1, h2⟩ := ChangeOfWeight.GenericElementNormBound.exists_generic_frobenius L I.K0 I.fdK0 I.S (n₀ * mC) (by have := I.one_lt; omega) I.R' ι
    (fun w hw P φ h hF α hα => I.pure w hw P φ h hF α hα)
  exact ⟨g, h1, h2⟩

end ChangeOfWeight.GenericInitialElement

theorem ChangeOfWeight.preliminary_existence_of_generic_step (hd : ChangeOfWeight.GenericElementStatements₂.GenericStepElementExists) : ChangeOfWeight.T.PreEx :=
  ChangeOfWeight.GenericElementStatements₂.assemble ChangeOfWeight.GenericInitialElement.genericInitialElementExists_holds hd

end
end
section

theorem ChangeOfWeight.preliminary_existence_holds : ChangeOfWeight.T.PreEx := ChangeOfWeight.preliminary_existence_of_generic_step ChangeOfWeight.GenericElementStatements₂.genericStepElementExists_holds

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.SmallnessCriterion

theorem small_of {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) {δ₁ δ₀ ε₁ : ℝ} (hsm : ∀ ε, 0 < ε → ε ≤ ε₁ → ChangeOfWeight.WeightDescent₂.SmallN l (n₀ * mC) δ₁ δ₀ ε)
    (hd₁ : I.δ₁ = δ₁) (hd₀ : I.δ₀ = δ₀) (hle : I.ε₀ ≤ ε₁) : ChangeOfWeight.WeightDescent₂.Small I := by
  show ChangeOfWeight.WeightDescent₂.SmallN l (n₀ * mC) I.δ₁ I.δ₀ I.ε₀
  rw [hd₁, hd₀]
  exact hsm I.ε₀ I.ε₀pos hle

end FramedDeformation.SmallnessCriterion

namespace ChangeOfWeight

theorem weight_chain_input_of_generic_point (hS : WeightDescent₂.T.SmallEx) (hF : WeightDescent₂.T.FinOf) (hN : WeightDescent₂.T.NearOf) (hG : WeightDescent₂.T.TestElementsNearPointHolds)
    (hI : WeightDescent₂.T.GaloisInputAtGenericPointHolds) : ChangeOfWeight.T.NeedEOf := by
  intro n₀ mC l _ δ₁ δ₀ h₁ h₀
  by_cases hm : 0 < n₀ * mC
  · obtain ⟨ε₁, hε₁, hsm⟩ := hS l (n₀ * mC) δ₁ δ₀ hm h₁ h₀
    refine ⟨ε₁, hε₁, ?_⟩
    intro L _ _ ι E I hd₁ hd₀ hle
    refine ⟨fun _ => 0, ?_⟩
    intro r b e hc hstd _ _ _
    have hs : WeightDescent₂.Small I := FramedDeformation.SmallnessCriterion.small_of I hsm hd₁ hd₀ hle
    let _ : Rank := I.rk
    exact ⟨hN I r b e hc hstd hs, hF I r b e hc hstd hs, hI I r b e hc hstd hs, hG I r b e hc hstd hs⟩
  · refine ⟨1, one_pos, ?_⟩
    intro L _ _ ι E I
    exact absurd (lt_trans Nat.zero_lt_one I.one_lt) hm

end ChangeOfWeight

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ExponentNormBound
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem exp_le {O' : Subring E} (oe : OE E ≃+* O') (ϖ : OE E) (hϖ : Irreducible ϖ) (e e₁ : ℕ) (w : (OE E)ˣ) (w₁ : O'ˣ)
    (h : ((l : ℕ) : OE E) = ϖ ^ e * w) (h₁ : ((l : ℕ) : O') = oe ϖ ^ e₁ * w₁) : e₁ ≤ e := by
  by_contra hlt
  push_neg at hlt
  have hp0 : oe ϖ ^ e ≠ 0 := pow_ne_zero _ (by simpa using hϖ.ne_zero)
  have h2 : ((l : ℕ) : O') = oe ϖ ^ e * oe w := by
    rw [← map_natCast oe, h, map_mul, map_pow]
  have h3 : oe ϖ ^ e * oe w = oe ϖ ^ e * (oe ϖ ^ (e₁ - e) * w₁) := by
    rw [← h2, h₁, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
  have h4 := mul_left_cancel₀ hp0 h3
  have hu : IsUnit (oe ϖ ^ (e₁ - e)) := by
    have : IsUnit (oe (w : OE E)) := (w.isUnit).map oe
    rw [h4] at this
    exact isUnit_of_mul_isUnit_left this
  rw [isUnit_pow_iff (by omega), isUnit_map_iff] at hu
  exact hϖ.not_isUnit hu


theorem norm_lt (I : PatchingInputRecord L n₀ mC l ι E) (sc : OE E) (hsc : sc = I.ϖ ^ (I.c + 2)) (h : ‖(sc : Ql l)‖ < 1) (n : ℕ) :
    ‖((I.ϖ ^ (I.c + 2) * ((n : ℕ) : OE E) : OE E) : Ql l)‖ < 1 := by
  rw [← hsc]
  push_cast
  rw [norm_mul]
  have h1 : ‖((n : ℕ) : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) n
  calc ‖(sc : Ql l)‖ * ‖((n : ℕ) : Ql l)‖ ≤ ‖(sc : Ql l)‖ * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact h

theorem core (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (e : ℕ) hc (hS : I.Std b e) :
    letI := I.rk; RingAndLocalBaseConditions b (I.x b e hc) := by
  letI := I.rk
  obtain ⟨ok, two, ram, ⟨hs, hsc, hcx, he0⟩, pre⟩ := hS
  have hsA : b.sA = ReciprocityAssembly.powerSeriesVariableInclusion (ReciprocityAssembly.PowerSeriesEnumeration.eY I.q r) := by
    ext s
    rw [ok.lo.sAr]
    simp only [ReciprocityAssembly.powerSeriesVariableInclusion]
    congr 1
  have hC : ∀ o : OE E, algebraMap (OE E) b.A.R o = MvPowerSeries.C o := fun o => rfl
  have hσs : ∀ (a : Fin r → ℕ) (i : Fin r), σs b (I.x b e hc) a i =
      MvPowerSeries.X (iσ I.q r i) - MvPowerSeries.C (I.ϖ ^ (I.c + 2) * ((a i : ℕ) : OE E)) := fun a i => rfl
  have hnorm : ∀ (a : Fin r → ℕ) (i : Fin r), ‖((I.ϖ ^ (I.c + 2) * ((a i : ℕ) : OE E) : OE E) : Ql l)‖ < 1 :=
    fun a i => norm_lt I b.sc hsc ok.lo.sc (a i)
  refine
    { fd := I.top.ok.fd, base := ⟨I.top.unif, _, _, _, _, _, _, _, _, _, _, _, _, ok.lv, ok.lo, ok.pl, ok.hk, ok.ga⟩,
      ipr := ?_, ck := ?_, rpos := (by omega), c₁ := ?_, hϖ := ok.lo.uni, alg := ?_, ram := ?_,
      sA := ok.lo.sA, coeff_free_of_variable := ?_, univ := ?_, adjoin_dense₂ := ?_, wη := fun i a => (ok.hk.eta i).2 a,
      dc := fun t => (DoubleCosetFields.dcW b.W ChangeOfWeight.doubleCoset_hypotheses_hold t).2.2.2, dc0 := DoubleCosetFields.dc0 b.W ChangeOfWeight.doubleCoset_hypotheses_hold ChangeOfWeight.locPExHolds,
      iwS := DoubleCosetFields.iwS b.W ChangeOfWeight.locPExHolds, bi := (DoubleCosetFields.dcW b.W ChangeOfWeight.doubleCoset_hypotheses_hold 1).2.2.1, std := ?_, pd := ?_,
      pπ := ok.pl.pi, tU := ok.pl.tU, ex := ok.pl.ex.1, ex0 := ok.pl.ex.2 }
  · intro a
    obtain ⟨hD, hO⟩ := ok.lo.dvr
    haveI := hD
    letI : Algebra b.O' (MvPowerSeries (Fin (I.q + r + 1)) (OE E)) := b.aO
    have hsymm : b.W.D.oe.symm b.ϖ' = I.ϖ := by rw [ok.lo.uni, RingEquiv.symm_apply_apply]
    have hϖm : b.W.D.oe.symm b.ϖ' ∈ maximalIdeal (OE E) := by
      rw [hsymm]; exact (mem_maximalIdeal _).2 ((mem_nonunits_iff).2 hO.irr.not_isUnit)
    have halg : ∀ y : b.O', algebraMap b.O' (MvPowerSeries (Fin (I.q + r + 1)) (OE E)) y =
        MvPowerSeries.C (b.W.D.oe.symm y) := fun y => by
      have := ok.lo.alg (b.W.D.oe.symm y); rwa [RingEquiv.apply_symm_apply] at this
    have hinj : Function.Injective (iσ I.q r) := fun i j h => by
      simpa [iσ, Fin.ext_iff] using congrArg Fin.val h
    obtain ⟨-, hiso⟩ := ChangeOfWeight.shiftedPowerSeries_holds (OE E) b.O' b.W.D.oe (I.q + r + 1) r (I.c + 2) b.ϖ' (iσ I.q r) (fun _ => 0)
      inferInstance hO.cpl hϖm (by omega) hinj (fun _ => zero_mem _) halg
    obtain ⟨φ⟩ := hiso a
    have hI : Iμ b (I.x b e hc) a false = parI (fun i => (MvPowerSeries.X (iσ I.q r i) : MvPowerSeries (Fin (I.q + r + 1)) (OE E)) -
        MvPowerSeries.C 0) r (parameterValues (MvPowerSeries (Fin (I.q + r + 1)) (OE E)) b.ϖ' (I.c + 2) a) := by
      show patchingVariableIdeal I.q r (I.ϖ ^ (I.c + 2)) a false = _
      simp only [patchingVariableIdeal, Bool.false_eq_true, ↓reduceIte, sup_bot_eq, parI, parameterValues]
      congr 1
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, i.2, ?_⟩
        rw [halg, map_mul, map_pow, map_natCast, hsymm, map_zero, sub_zero]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, ?_⟩
        rw [halg, map_mul, map_pow, map_natCast, hsymm, map_zero, sub_zero]
    rw [hI]
    haveI : IsDomain (MvPowerSeries (Fin (I.q + r + 1 - r)) (OE E)) := NoZeroDivisors.to_isDomain _
    refine ⟨(Ideal.Quotient.isDomain_iff_prime _).1 (MulEquiv.isDomain _ φ.toMulEquiv), ?_⟩
    intro y z hyz
    have h1 : ∀ w : b.O', φ (algebraMap b.O' _ w) = MvPowerSeries.C (b.W.D.oe.symm w) := fun w => by
      change φ (Ideal.Quotient.mk _ (algebraMap b.O' (MvPowerSeries (Fin (I.q + r + 1)) (OE E)) w)) = _
      rw [halg]
      exact φ.commutes (b.W.D.oe.symm w)
    have := congrArg (fun t => MvPowerSeries.constantCoeff (φ t)) hyz
    simp only [h1, MvPowerSeries.constantCoeff_C] at this
    exact b.W.D.oe.symm.injective this
  · have h1 := I.top.ck
    have h2 := I.top.cN
    refine ⟨?_, h2⟩
    show (I.Ks - 1 + 6) * I.b + 4 ≤ I.c
    have : (I.Ks - 1 + 6) * I.b ≤ (I.Ks + 7) * I.b := Nat.mul_le_mul_right _ (by omega)
    omega
  · show 1 ≤ I.c + 2 ∧ I.c + 2 + 2 + e ≤ b.s
    omega
  · intro o
    exact ok.lo.alg o
  · obtain ⟨e₁, w₁, he₁, hl₁, hB⟩ := ok.lo.ell.2
    refine ⟨e₁, w₁, he₁, hl₁, hB, ?_⟩
    show e₁ ≤ e * (l - 1)
    obtain ⟨w, hw⟩ := ram
    obtain ⟨_, hO⟩ := ok.lo.dvr
    have := exp_le b.W.D.oe I.ϖ hO.irr e e₁ w w₁ hw (by rw [← ok.lo.uni]; exact hl₁)
    have hl : 1 ≤ l - 1 := by have := (Fact.out : l.Prime).two_le; omega
    calc e₁ ≤ e := this
      _ ≤ e * (l - 1) := Nat.le_mul_of_pos_right _ hl
  · intro s d hd
    rw [ok.lo.sAr]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨y, rfl⟩
    apply hd
    apply Finsupp.mapDomain_notin_range
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last _).ne hi
  · intro a B φ σv yv hσ hy
    obtain ⟨ψ, h1, h2, h3⟩ := ReciprocityAssembly.T.powerSeries_universal_enumerated (q := I.q) (r := r) (fun i => I.ϖ ^ (I.c + 2) * ((a i : ℕ) : OE E))
      I.top.ok.fd (hnorm a) B φ σv yv hσ hy
    refine ⟨ψ, ?_, fun i => by rw [hσs]; exact h2 i, h3⟩
    rw [hsA]
    exact h1
  · intro a z K
    obtain ⟨z', hz', hzK⟩ := ReciprocityAssembly.T.powerSeries_dense_enumerated (q := I.q) (r := r) (fun i => I.ϖ ^ (I.c + 2) * ((a i : ℕ) : OE E))
      I.top.ok.fd (hnorm a) z K
    have h1 : (Set.range fun ib : Fin I.q × Fin 1 => b.𝒜.η ib.1 ib.2) =
        Set.range fun i => (MvPowerSeries.X (iη I.q r i) : MvPowerSeries (Fin (I.q + r + 1)) (OE E)) := by
      ext y
      constructor
      · rintro ⟨⟨i, j⟩, rfl⟩
        refine ⟨i, ?_⟩
        show MvPowerSeries.X (iη I.q r i) = b.𝒜.η i j
        rw [(ok.hk.eta i).2 j, (ok.hk.eta i).1]
      · rintro ⟨i, rfl⟩
        refine ⟨(i, 0), ?_⟩
        show b.𝒜.η i 0 = MvPowerSeries.X (iη I.q r i)
        rw [(ok.hk.eta i).2 0, (ok.hk.eta i).1]
    have h2 : Set.range (σs b (I.x b e hc) a) = Set.range (fun i => (MvPowerSeries.X (iσ I.q r i) -
        MvPowerSeries.C (I.ϖ ^ (I.c + 2) * ((a i : ℕ) : OE E)) : MvPowerSeries (Fin (I.q + r + 1)) (OE E))) := by
      congr 1
    refine ⟨z', ?_, hzK⟩
    rw [h1, h2]
    exact hz'
  · intro μ
    have := ok.lo.std μ
    rw [hsc] at this
    exact this
  · haveI := I.top.ok.fd
    exact ok.pl.ok

end ExponentNormBound
end FramedDeformation
end
end
