import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationConditions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem a2PerOf_holds : T.A2PerOf := by
  intro hZB hKE hCore hTw hDir hEmb hGTr hGal l q _
  obtain ⟨n₁, hn₁⟩ := hZB l q
  obtain ⟨n₂, hn₂⟩ := hKE l q
  obtain ⟨n₃, hn₃⟩ := hTw l q
  obtain ⟨n₄, hn₄⟩ := hGal l q
  refine ⟨fun k => max k (max (n₁ k) (max (n₂ k) (max (n₃ k) (n₄ k)))), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hSl hr hX hGL hGJ hS hΛ hix 𝒢 Θ N₀ M hU hUnr h2 hd hcard hJ hΛw hq2 hRes hΘ h𝒢
  have sl : ∀ n' : ℕ → ℕ, (∀ k, n' k ≤ max k (max (n₁ k) (max (n₂ k) (max (n₃ k) (n₄ k))))) → T.Slow Λ n' :=
    fun n' h n => (hSl n).imp_right fun h' => (h _).trans h'
  obtain ⟨E₁, hE₁f, hE₁⟩ := NonPolarizableAndCovers.RootsOfUnityFieldCounting.exists_mu l Θ.l₂ hΘ.pr.1.pos
  obtain ⟨E', _, 𝒬', ix', X', eV, eE, τ, τc, hle, hX', hζ', hGL', hix', hRel, hBig⟩ :=
    hn₁ E L U Λ 𝒬 X J S ix (sl _ fun k => by omega) hr hX hGL hGJ hS hΛ hix E₁ hE₁f
  obtain ⟨𝒢', h𝒢', hE0, hcx, hOut⟩ := hGTr l E E' L q U Λ 𝒬 𝒬' X X' ix ix' eV eE τ τc 𝒢 S Θ N₀
    (fun n i => (hGL'.ops n i).2.2.2.1) hRel hBig h𝒢
  apply hOut
  have hΘ' : Θ.Ok S N₀ M 𝒢'.E₀ 𝒢'.cx := by rw [hE0, hcx]; exact hΘ
  obtain ⟨M₀, hM₀, hKE'⟩ := hn₂ E' L U Λ 𝒬' X' J S ix' (sl _ fun k => by omega) hr hX' hGL' hGJ hS hΛ hix' τ τc hζ' hBig
  lift M₀ to ℕ using hM₀.le
  have hM₀' : 0 < M₀ := by exact_mod_cast hM₀
  obtain ⟨s, hsm, hsS, hsU⟩ := hDir Rank.r hr
  have hc' : Fintype.card X'.Lc.V = Fintype.card X.Lc.V := Fintype.card_congr eV
  have hd' : ∀ v, 0 < X'.Lc.d v := fun v => (hRel.d v) ▸ hd _
  have hcard' : ∀ v, (Rank.r ^ 2 + 4) * X'.Lc.d v ≤ ∑ v', X'.Lc.d v' := fun v => by
    rw [hRel.d v, Finset.sum_congr rfl fun v' _ => hRel.d v', Equiv.sum_comp eV (fun w => X.Lc.d w)]
    exact hcard _
  have hc3 : 3 ≤ Fintype.card X'.Lc.V := by
    have := NonPolarizableAndCovers.RootsOfUnityFieldCounting.card_ge _ _ X'.v₀ hd' hcard'
    nlinarith
  have hmu : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E' := fun z hz => hle (hE₁ _ (by
    have := congrArg (fun x : Ol l => (x : Ql l)) hz; simpa using this))
  have hcP : ∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j := fun n i =>
    ⟨(hΛ n i).1, fun h => (hΛ n i).1 (by simpa [AutomorphyLiftingStatement.cPl_cPl] using (hS _ h).2), (hΛ n i).2⟩
  have hκ : ∀ n, Λ.κ n = 0 ∨ (l : OE E') ^ n ∈ X'.I ^ Λ.κ n := fun n => by
    rcases hSl n with h | h
    · exact .inl h
    refine .inr (Ideal.pow_le_pow_right ((le_max_left _ _).trans h) (Ideal.pow_mem_pow ?_ n))
    rw [GLmLevelInput.I, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hX'.coefficientConditions.irr]
    exact hX'.coefficientConditions.pm
  have hτN := hRes E' q U Λ 𝒬' X' S ix' τ τc hr hX' hGL' hGJ hcP hκ hBig
  have hcx' : AutomorphicRepresentationsGL.IsCx 𝒢'.cx := h𝒢'.base.2.2.2
  have h1 : Θ.θ 1 = 1 := by
    have := hΘ.hom.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  have hinv : ∀ g ∈ Gal L, Θ.θ g⁻¹ = (Θ.θ g)⁻¹ := fun g hg => by
    have := hΘ.hom.1 g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have hconj : ∀ φ ∈ Gal L, 𝒢'.cx * φ * 𝒢'.cx⁻¹ ∈ Gal L := fun φ hφ => by
    have := Subgroup.smul_mem_pointwise_smul φ (MulAut.conj 𝒢'.cx) (Gal L) hφ
    rw [CMBaseChange.conj_smul_gal_of_isCx hcx' L] at this
    simpa [MulAut.smul_def] using this
  let j₀ : ℤ := -(∑ e, ∑ i, |X'.β e i|) - X'.h - Rank.r ^ 2 - 2 * Rank.r - 1
  have hgap : ∀ j ≤ j₀, ∀ (e : X'.Lc.Emb) (i k : Fin Rank.r), X'.β (e, false) i - shJ j (e, false) + (X'.h + 1) + Rank.r ^ 2 +
      2 * Rank.r < X'.β (e, true) k - shJ j (e, true) := by
    intro j hj e i k
    have b : ∀ e' i', |X'.β e' i'| ≤ ∑ e, ∑ i, |X'.β e i| := fun e' i' =>
      (Finset.single_le_sum (f := fun i => |X'.β e' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i')).trans
        (Finset.single_le_sum (f := fun e => ∑ i, |X'.β e i|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ e'))
    have b1 := b (e, false) i
    have b2 := b (e, true) k
    have hh : (0 : ℤ) ≤ X'.h := by positivity
    simp only [shJ, j₀] at hj ⊢
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [abs_le] at b1 b2
    nlinarith
  intro f em Tset hf hem
  have core : ∀ M₁ : ℕ, 0 < M₁ → ∀ j ≤ j₀, EmbeddingRepresentatives (PadicHodge.localGaloisComap 𝒢'.j L 𝒢'.V₀.P) f Tset (fun δ => piE X'.Lc (em δ)) ∧
      LimPts (PadicHodge.localGaloisComap 𝒢'.j L 𝒢'.V₀.P) f Tset (fun δ => piE X'.Lc (em δ)) Rank.r (M₁ * M₀) (fun g => 𝒢'.rj j (PadicHodge.res 𝒢'.j g))
        (fun δ => Fin.append (fun k => X'.β (em δ, false) k + j + Rank.r + k.val) fun k => X'.β (em δ, true) k - j + k.val)
        (fun _ i => s (i.cast (two_mul _).symm)) fun i => ((l : Ql l) ^ f) ^ (((Rank.r : ℤ) + j) * i) * X'.al f i := by
    intro M₁ hM₁ j hj
    obtain ⟨S', J', χ, χp, θ₀, θ₁, hTwC⟩ := hn₃ E' L U Λ 𝒬' X' J S ix' (sl _ fun k => by omega) hr hX' hGL' hGJ hS hΛ hix'
      𝒢' Θ N₀ M ix' j hc3 hmu hq2 hΘ' h𝒢'
    let η : X'.Lc.dbl.Emb → Fin Rank.r → ℤ := fun e i => if X'.Lc.pl e.1 = X'.v₀ then
      ((M₁ * M₀ : ℕ) : ℤ) * s ⟨if e.2 then i.val + Rank.r else i.val, by split_ifs <;> omega⟩ else 0
    have hunit : ∀ i a b, a ∈ firstBlock Rank.r → b ∉ firstBlock Rank.r →
        IsUnit ((blockRootsAtQ τ τc θ₀ θ₁ (i, a) : OE E') - blockRootsAtQ τ τc θ₀ θ₁ (i, b)) := by
      intro i a b ha hb
      have ha' : a.val < Rank.r := by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha; simp [posB]
      have hb' : ¬ b.val < Rank.r := fun h => hb (Finset.mem_image.2 ⟨⟨b.val, h⟩, Finset.mem_univ _, by simp [posB]⟩)
      obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ (Λ.w 0 i)
      have := hP.1
      obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
      have hFr : FrAt (Λ.w 0 i) φ := ⟨P, hP, hφ⟩
      obtain ⟨e0, e1⟩ := hTwC.atQ 0 i φ hFr
      obtain ⟨z₁, z₂, hz, hzz⟩ := h𝒢'.thetaFrobeniusValues i
      obtain ⟨hz₁, hz₂⟩ := hzz 0 φ hFr
      have hw : Θ.θ φ⁻¹ * Θ.θ (𝒢'.cx * φ⁻¹ * 𝒢'.cx⁻¹) = (z₁ * z₂)⁻¹ := by
        rw [show 𝒢'.cx * φ⁻¹ * 𝒢'.cx⁻¹ = (𝒢'.cx * φ * 𝒢'.cx⁻¹)⁻¹ by group, hinv _ hφ.1, hinv _ (hconj _ hφ.1), hz₁, hz₂,
          mul_inv]
      have hwp : ((z₁ * z₂)⁻¹) ^ Θ.l₂ = 1 := by
        rw [inv_pow, mul_pow, ← hz₁, ← hz₂, hΘ.hom.2.2 _ hφ.1, hΘ.hom.2.2 _ (hconj _ hφ.1), one_mul, inv_one]
      have hv : (((θ₀ i * θ₁ i : (OE E')ˣ) : OE E') : Ql l) = ((((z₁ * z₂)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := by
        rw [Units.val_mul, MulMemClass.coe_mul, e0, e1, ← MulMemClass.coe_mul, ← Units.val_mul, hw]
      simp only [blockRootsAtQ, dif_pos ha', dif_neg hb']
      refine NonPolarizableAndCovers.PadicUnitGap.unit_gap hΘ.pr.1 hΘ.pr.2.2.1 hΘ.pr.2.2.2 _ _ (θ₀ i) (θ₁ i) (hτN _).1 (hτN _).2 ?_ ?_
      · rw [hv, ← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, hwp]; rfl
      · rw [hv]
        intro h
        apply hz
        rw [← inv_eq_one]
        exact Units.ext (Subtype.ext h)
    obtain ⟨Jt, Λ₂, 𝒬t, 𝒬₂, twistedPlaceIndex, ix₂, Pt, Z, η', hF, hZ, hHM, hZη, hTR⟩ := hKE' S' J' χ χp (shJ j) θ₀ θ₁ η hU hUnr h2 hd'
      hcard' hTwC.sub.1 (fun w hw => ⟨(hTwC.sub.2.1 w hw).1, (hTwC.sub.2.1 w hw).2.1⟩) hTwC.sub.2.2.1
      hTwC.lev.1 hTwC.lev.2.1 (fun w hw => ⟨hJ w hw, hTwC.lev.2.2.1 w hw⟩) hTwC.deep hTwC.twd hunit h𝒢'.eta
      (fun e i => by
        dsimp only [η]; split_ifs <;>
          first | exact dvd_zero (M₀ : ℤ) | exact Dvd.dvd.mul_right (by exact_mod_cast dvd_mul_left M₀ M₁) _)
      (fun e he => by funext i; simp [η, he]) (fun e i k => hgap j hj e i k)
    obtain ⟨𝒢₂, h𝒢₂, hV, hjj, hf2, hem2, hT2, hr0⟩ := hn₄ E' L U Λ 𝒬' X' J S ix' (sl _ fun k => by omega) hr hX' hGL' hGJ hS
      hΛ hix' 𝒢' Θ N₀ M j τ τc S' J' χ χp θ₀ θ₁ Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt Z η' f em Tset hU hΛw hBig hτN hΘ' h𝒢' hTwC hF hZ hTR hf hem
    have hDO : ∀ o : X'.Lc.V → Bool, o X'.v₀ = true → IsSidonDirection (Z := Z) (o := o) (M₁ * M₀) s := by
      clear hn₁ hn₂ hn₃ hn₄ hKE' hZB hKE hCore hTw hGTr hGal hEmb hDir hRes hOut
      intro o ho
      refine ⟨Nat.mul_pos hM₁ hM₀', fun e he => ?_, hsm, hsS, hsU⟩
      have he' : X'.Lc.pl e = X'.v₀ := he
      funext x
      by_cases hx : x.val < Rank.r
      · simp [wtU, dif_pos hx, hZη, η, he', ho]
      · simp only [wtU, dif_neg hx, hZη, η, he', ho, if_true, sub_zero]
        congr 2
        exact Fin.ext (by simp only; omega)
    have hA := hCore l E' L q U _ Z hF hZ 𝒢₂ (M₁ * M₀) s h𝒢₂ hDO hHM
    rw [hV, hjj, hf2, hem2, hT2] at hA
    obtain ⟨hED, hLP⟩ := hA
    refine ⟨hED, NonPolarizableAndCovers.RootsOfUnityFieldCounting.limPts_congr hLP ?_ (fun g hg => hr0 _ hg) (fun i hi => ?_)⟩
    · funext δ
      congr 1 <;> funext k <;> (simp only [hTR.β, shJ, Bool.false_eq_true, if_false, if_true]; try ring)
    · clear hn₁ hn₂ hn₃ hn₄ hKE' hZB hKE hCore hTw hGTr hGal hEmb hDir hRes hOut hr0 hLP
      have hP : ∀ e ∈ Finset.univ.filter (X'.Lc.pl · = X'.v₀), piE X'.Lc e ≠ 0 := by
        intro e he h0
        obtain ⟨δ, hδ, rfl⟩ := hem.bij.surjOn (Finset.mem_filter.1 he).2
        have := hED.abs δ hδ
        rw [h0, norm_zero, zero_pow (Finset.card_ne_zero_of_mem hδ)] at this
        exact (pow_ne_zero _ (norm_ne_zero_iff.2 LocalLiftingRing.l_ne)) this.symm
      have hq : (Ideal.absNorm (X'.pv X'.v₀).asIdeal : Ql l) = (l : Ql l) ^ f := by
        have : Ideal.absNorm (X'.pv X'.v₀).asIdeal = l ^ f := by
          rw [← hf, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
        exact_mod_cast this
      have hβ : ∀ e, PeriodModule.partialWeightSum (Z.β (e, false)) i = PeriodModule.partialWeightSum (X'.β (e, false)) i + j * i := fun e => by
        have : Z.β (e, false) = fun k => X'.β (e, false) k + j := funext fun k => by rw [hTR.β]; simp [shJ]
        rw [this, NonPolarizableAndCovers.RootsOfUnityFieldCounting.partialWeightSum_add_const _ _ hi]
      have hK : ((l : Ql l) ^ f) ≠ 0 := pow_ne_zero _ LocalLiftingRing.l_ne
      have hP0 : ∏ e ∈ Finset.univ.filter (X'.Lc.pl · = X'.v₀), piE X'.Lc e ≠ 0 := Finset.prod_ne_zero_iff.2 hP
      rw [hTR.vU, hTwC.opU, hq]
      simp only [hβ]
      rw [Finset.prod_congr rfl fun e he => zpow_add₀ (hP e he) _ _, Finset.prod_mul_distrib, Finset.prod_zpow]
      simp only [GLmLevelInput.al, min_eq_left hi]
      rw [div_zpow, pow_add, show ((Rank.r : ℤ) + j) * i = ((Rank.r * i : ℕ) : ℤ) + j * i by push_cast; ring, zpow_add₀ hK,
        zpow_natCast]
      have := zpow_ne_zero (j * i) hP0
      field_simp
  exact ⟨(core 1 one_pos j₀ le_rfl).1, fun M₁ hM₁ => ⟨j₀, fun j hj => ⟨M₁ * M₀, fun i => s (i.cast (two_mul _).symm),
    Nat.mul_pos hM₁ hM₀', dvd_mul_right _ _, (core M₁ hM₁ j hj).2⟩⟩⟩
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GaloisInputTransport
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
def primeOverCast {w w' : Pl L} (h : w = w') (V : UnitarySimilitudeShimura.Over L w) : UnitarySimilitudeShimura.Over L w' := ⟨V.P, V.max, h ▸ V.ov⟩
lemma pv_v0_eq_of_zRel {X : GLmLevelInput l E L Λ 𝒬} {X' : GLmLevelInput l E' L Λ 𝒬'} {ix ix' eV eE} (hR : IsLevelInputExtension X X' ix ix' eV eE) :
    X.pv X.v₀ = X'.pv X'.v₀ := by
  obtain ⟨h, -⟩ := hR.pv X'.v₀
  rw [h, hR.v0]
def gInTr {X : GLmLevelInput l E L Λ 𝒬} {X' : GLmLevelInput l E' L Λ 𝒬'} {ix ix' eV eE} (hR : IsLevelInputExtension X X' ix ix' eV eE) (𝒢 : GaloisInput X) : GaloisInput X' :=
  ⟨𝒢.ι, 𝒢.E₀, 𝒢.cx, 𝒢.c, 𝒢.χ, 𝒢.χU, 𝒢.ρ, 𝒢.R', 𝒢.g₀, primeOverCast (pv_v0_eq_of_zRel hR) 𝒢.V₀, 𝒢.j⟩
end GaloisInputTransport
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GaloisInputTransport
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
theorem ok_gInTr_of_zRel {X : GLmLevelInput l E L Λ 𝒬} {X' : GLmLevelInput l E' L Λ 𝒬'} {ix ix' eV eE τ τc} {𝒢 : GaloisInput X} {S : Finset (Pl L)}
    {Θ : ThD l L Rank.r} {N₀ : ℕ} (hb : ∀ n i, (ix' n i).2.1 ≤ Rank.r) (hR : IsLevelInputExtension X X' ix ix' eV eE)
    (hB : HasAllSplitOperators X' ix' S τ τc) (h : 𝒢.Ok S ix Θ N₀) : (gInTr hR 𝒢).Ok S ix' Θ N₀ where
  base := h.base
  spl := h.spl
  chi := h.chi
  chU := h.chU
  big := h.big
  seq := h.seq
  irr := h.irr
  all := by
    intro n w hw k hk hk'
    simp only [WeightedShifting.ComparisonPlaces₃, Set.mem_ofPred_eq] at hw
    obtain ⟨hS, hc, -, -⟩ := hw
    exact hB.all n w k true (fun h' => hS (by simp [WeightedShifting.addTaylorWilesPlaces, h'])) hc
      (fun a h' => hS (by subst h'; simp [WeightedShifting.addTaylorWilesPlaces])) hk'
  hk := by
    intro w φ k i' hi hk
    have hkr : k ≤ Rank.r := by
      have := hb 0 (i' 0)
      rw [(hi 0).2.2] at this
      exact this
    choose i hi2 using fun n => h.all n (w n) (hi n).1 k hk hkr
    have hv := hR.vT i i' (fun n => (hi2 n).trans (hi n).2.2.symm)
    have h3 := h.hk w φ k i (fun n => ⟨(hi n).1, (hi n).2.1, hi2 n⟩) hk
    refine Eq.trans ?_ h3
    congr 1
  res := h.res
  det := by
    intro i φ x hx
    by_cases hE : ∃ y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n, ∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i Rank.r (y n)
    · obtain ⟨y, hy⟩ := hE
      have hV : X.IsElementarySymmetricValue i Rank.r (X.ζ (cR _ y)) := by
        intro y' hy'
        have : y' = y := funext fun n => by
          apply Subring.subtype_injective
          exact (hy' n).trans (hy n).symm
        rw [this]
        rfl
      have h2 : X'.ζ (cR _ x) = X.ζ (cR _ y) := hR.vE i Rank.r _ hV x (fun n => (hx n).2)
      have h3 := h.det i φ y (fun n => ⟨(hx n).1, hy n⟩)
      rw [h2]
      exact h3
    · exfalso
      have h0 := hR.vE i Rank.r 0 (fun y hy => (hE ⟨y, hy⟩).elim) x (fun n => (hx n).2)
      have h1 := hR.vE i Rank.r 1 (fun y hy => (hE ⟨y, hy⟩).elim) x (fun n => (hx n).2)
      exact zero_ne_one (h0.symm.trans h1)
  eta := fun i => by rw [hR.η i]; exact h.eta i
  thetaFrobeniusValues := h.thetaFrobeniusValues
  gen := h.gen
  fld := h.fld
  uu := fun a => by rw [hR.vU a]; exact h.uu _
  loc := h.loc
end GaloisInputTransport
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GaloisInputTransport
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
  {X : GLmLevelInput l E L Λ 𝒬} {X' : GLmLevelInput l E' L Λ 𝒬'} {ix ix' eV eE}
theorem place_eq_base_iff (hR : IsLevelInputExtension X X' ix ix' eV eE) (e : X'.Lc.Emb) : X.Lc.pl (eE e) = X.v₀ ↔ X'.Lc.pl e = X'.v₀ := by
  rw [hR.pl, ← hR.v0, eV.injective.eq_iff]
theorem embeddingMatch_transport (hR : IsLevelInputExtension X X' ix ix' eV eE) {j em T} (hM : PlaceEmbeddingRepresentatives X'.κ X'.v₀ j em T) :
    PlaceEmbeddingRepresentatives X.κ X.v₀ j (fun δ => eE (em δ)) T where
  pl δ := (place_eq_base_iff hR _).2 (hM.pl δ)
  val δ x := by
    rw [← hR.emb]
    exact hM.val δ x
  bij := by
    refine ⟨fun δ hδ => (place_eq_base_iff hR _).2 (hM.bij.mapsTo hδ), fun a ha b hb hab => hM.bij.injOn ha hb (eE.injective hab), ?_⟩
    intro e he
    obtain ⟨δ, hδ, hδe⟩ := hM.bij.surjOn (show eE.symm e ∈ {e | X'.Lc.pl e = X'.v₀} from
      (place_eq_base_iff hR _).1 (by rw [Equiv.apply_symm_apply]; exact he))
    exact ⟨δ, hδ, by simp only [hδe, Equiv.apply_symm_apply]⟩
theorem embeddingMatch_transport_symm (hR : IsLevelInputExtension X X' ix ix' eV eE) {j em T} (hM : PlaceEmbeddingRepresentatives X.κ X.v₀ j em T) :
    PlaceEmbeddingRepresentatives X'.κ X'.v₀ j (fun δ => eE.symm (em δ)) T where
  pl δ := (place_eq_base_iff hR _).1 (by rw [Equiv.apply_symm_apply]; exact hM.pl δ)
  val δ x := by
    rw [hR.emb, Equiv.apply_symm_apply]
    exact hM.val δ x
  bij := by
    refine ⟨fun δ hδ => (place_eq_base_iff hR _).1 (by rw [Equiv.apply_symm_apply]; exact hM.bij.mapsTo hδ),
      fun a ha b hb hab => hM.bij.injOn ha hb (eE.symm.injective hab), ?_⟩
    intro e he
    obtain ⟨δ, hδ, hδe⟩ := hM.bij.surjOn (show eE e ∈ {e | X.Lc.pl e = X.v₀} from (place_eq_base_iff hR _).2 he)
    exact ⟨δ, hδ, by simp only [hδe, Equiv.symm_apply_apply]⟩
theorem alpha_eq_of_rel (hR : IsLevelInputExtension X X' ix ix' eV eE) (f i : ℕ) : X'.al f i = X.al f i := by
  unfold GLmLevelInput.al
  rw [hR.vU]
  congr 1
  · simp only [indexMapOfEquiv, Sum.map_inr, Sum.map_inl, hR.v0]
  · rw [Finset.prod_filter, Finset.prod_filter]
    refine Fintype.prod_equiv eE _ _ fun e => ?_
    simp only [place_eq_base_iff hR, hR.pi, hR.β]
end GaloisInputTransport
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GaloisInputTransport
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
  {X : GLmLevelInput l E L Λ 𝒬} {X' : GLmLevelInput l E' L Λ 𝒬'} {ix ix' eV eE}
theorem gInTr_out (hR : IsLevelInputExtension X X' ix ix' eV eE) (𝒢 : GaloisInput X) : (gInTr hR 𝒢).Out → 𝒢.Out := by
  intro h f em T hq hM
  obtain ⟨hD, hL⟩ := h f (fun δ => eE.symm (em δ)) T (by rw [← pv_v0_eq_of_zRel hR]; exact hq) (embeddingMatch_transport_symm hR hM)
  simp only [hR.pi, hR.β, alpha_eq_of_rel hR, Equiv.apply_symm_apply] at hD hL
  exact ⟨hD, hL⟩
end GaloisInputTransport
theorem gTr_holds : T.GTr := by
  intro _ l _ E E' L _ _ q U Λ 𝒬 𝒬' X X' ix ix' eV eE τ τc 𝒢 S Θ N₀ hb hR hB h
  exact ⟨GaloisInputTransport.gInTr hR 𝒢, GaloisInputTransport.ok_gInTr_of_zRel hb hR hB h, rfl, rfl, GaloisInputTransport.gInTr_out hR 𝒢⟩
end Classicality
end
end
