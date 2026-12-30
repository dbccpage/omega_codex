import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.PointAtConstants
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedGaloisPoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.ResidualExponent
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RootGaps
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.GaloisDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChainOfCongruences
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

noncomputable section
namespace NormFunctor.ThetaFixedField
variable {l : ℕ} [Fact l.Prime]

theorem th_one {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) : θ 1 = 1 := by
  have e := h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at e
  exact mul_left_cancel (a := θ 1) (by rw [mul_one]; exact e.symm)

theorem th_inv {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) {g : G} (hg : g ∈ H) : θ g⁻¹ = (θ g)⁻¹ := by
  have e := h g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, th_one h] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem th_conj {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    θ (a * b * a⁻¹) = θ b := by
  rw [h _ (H.mul_mem ha hb) _ (H.inv_mem ha), h _ ha _ hb, th_inv h ha]
  rw [mul_comm (θ a), mul_assoc, mul_inv_cancel, mul_one]

theorem th_comm {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    θ (a * b * a⁻¹ * b⁻¹) = 1 := by
  rw [h _ (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) _ (H.inv_mem hb), th_conj h ha hb, th_inv h hb, mul_inv_cancel]

def kerTh (L : Fld) (θ : G → (Ol l)ˣ) (cx : G) (hθ : IsHom (Gal L) θ) (hc : ∀ g ∈ Gal L, cx * g * cx⁻¹ ∈ Gal L) :
    Subgroup G where
  carrier := {g | g ∈ Gal L ∧ θ g = 1 ∧ θ (cx * g * cx⁻¹) = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨mul_mem ha hb, by rw [hθ a ha b hb, ha1, hb1, mul_one], ?_⟩
    have e : cx * (a * b) * cx⁻¹ = (cx * a * cx⁻¹) * (cx * b * cx⁻¹) := by group
    rw [e, hθ _ (hc a ha) _ (hc b hb), ha2, hb2, mul_one]
  one_mem' := ⟨one_mem _, th_one hθ, by rw [mul_one, mul_inv_cancel]; exact th_one hθ⟩
  inv_mem' := by
    rintro a ⟨ha, ha1, ha2⟩
    refine ⟨inv_mem ha, by rw [th_inv hθ ha, ha1, inv_one], ?_⟩
    have e : cx * a⁻¹ * cx⁻¹ = (cx * a * cx⁻¹)⁻¹ := by group
    rw [e, th_inv hθ (hc a ha), ha2, inv_one]

section
variable {L : Fld} {θ : G → (Ol l)ˣ} {cx : G} (hθ : IsHom (Gal L) θ) (hc : ∀ g ∈ Gal L, cx * g * cx⁻¹ ∈ Gal L)
include hθ hc

theorem mem_kerTh {g : G} : g ∈ kerTh L θ cx hθ hc ↔ g ∈ Gal L ∧ θ g = 1 ∧ θ (cx * g * cx⁻¹) = 1 := Iff.rfl

theorem kerTh_le : kerTh L θ cx hθ hc ≤ Gal L := fun _ h => h.1

theorem conj_kerTh {a h : G} (ha : a ∈ Gal L) (hh : h ∈ kerTh L θ cx hθ hc) : a * h * a⁻¹ ∈ kerTh L θ cx hθ hc := by
  obtain ⟨h0, h1, h2⟩ := hh
  refine ⟨mul_mem (mul_mem ha h0) (inv_mem ha), by rw [th_conj hθ ha h0, h1], ?_⟩
  have e : cx * (a * h * a⁻¹) * cx⁻¹ = (cx * a * cx⁻¹) * (cx * h * cx⁻¹) * (cx * a * cx⁻¹)⁻¹ := by group
  rw [e, th_conj hθ (hc a ha) (hc h h0), h2]

theorem comm_kerTh {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L) : a * b * a⁻¹ * b⁻¹ ∈ kerTh L θ cx hθ hc := by
  refine ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), th_comm hθ ha hb, ?_⟩
  have e : cx * (a * b * a⁻¹ * b⁻¹) * cx⁻¹ =
      (cx * a * cx⁻¹) * (cx * b * cx⁻¹) * (cx * a * cx⁻¹)⁻¹ * (cx * b * cx⁻¹)⁻¹ := by group
  rw [e]
  exact th_comm hθ (hc a ha) (hc b hb)

theorem conj_mem_kerTh (hsq : cx * cx = 1) {h : G} (hh : h ∈ kerTh L θ cx hθ hc) : cx * h * cx⁻¹ ∈ kerTh L θ cx hθ hc := by
  obtain ⟨h0, h1, h2⟩ := hh
  have hi : cx⁻¹ = cx := inv_eq_of_mul_eq_one_right hsq
  refine ⟨hc h h0, h2, ?_⟩
  have e : cx * (cx * h * cx⁻¹) * cx⁻¹ = h := by
    rw [hi, ← mul_assoc, ← mul_assoc, hsq, one_mul, mul_assoc, hsq, mul_one]
  rw [e, h1]

theorem isOpen_kerTh [FiniteDimensional ℚ L] (hsm : LocalLiftingRing.Sm (Gal L) θ) : IsOpen (kerTh L θ cx hθ hc : Set G) := by
  obtain ⟨N, hN, hNθ⟩ := hsm
  have oS : IsOpen ((Gal L : Set G) ∩ (Gal N : Set G) ∩ (fun g => cx * g * cx⁻¹) ⁻¹' (Gal N : Set G)) :=
    ((isOpen_Gal L).inter (isOpen_Gal N)).inter
      ((isOpen_Gal N).preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have one : (1 : G) ∈ (Gal L : Set G) ∩ (Gal N : Set G) ∩ (fun g => cx * g * cx⁻¹) ⁻¹' (Gal N : Set G) := by
    refine ⟨⟨one_mem _, one_mem _⟩, ?_⟩
    show cx * 1 * cx⁻¹ ∈ Gal N
    rw [mul_one, mul_inv_cancel]; exact one_mem _
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (oS.mem_nhds one) ?_)
  rintro g ⟨⟨hL, hNg⟩, hc'⟩
  exact ⟨hL, hNθ g hL hNg, hNθ _ (hc g hL) hc'⟩
end

theorem kTheta {L : Fld} [FiniteDimensional ℚ L] (hL : Fd L) {θ : G → (Ol l)ˣ} {cx : G} (hθ : IsHom (Gal L) θ)
    (hsm : LocalLiftingRing.Sm (Gal L) θ) (hcx : GreenbergWilesCohomology.Conj cx) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ GalOver (kp L) K ∧ (∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal K) ∧
      ∀ g ∈ Gal L ⊓ Gal K, θ g = 1 ∧ θ (cx * g * cx⁻¹) = 1 := by
  have hk : cx ∈ Gal (kp L) := DeRhamReciprocity.F.InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.conj_mem_gal_realSubfield hcx L
  have hc : ∀ g ∈ Gal L, cx * g * cx⁻¹ ∈ Gal L := fun g hg => DeRhamReciprocity.F.ChainGaloisWeightsUp.conj_mem_gal_of_mem_gal_maxReal hL hk hg
  have hsq : cx * cx = 1 := NormFunctor.ConjugateBoxCondition.conj_sq hcx
  set H := kerTh L θ cx hθ hc with hH
  have hO : IsOpen (H : Set G) := isOpen_kerTh hθ hc hsm
  let Hc : ClosedSubgroup G := ⟨H, Subgroup.isClosed_of_isOpen _ hO⟩
  have hG : Gal (IntermediateField.fixedField H) = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  refine ⟨IntermediateField.fixedField H, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply (InfiniteGalois.isOpen_iff_finite _).1
    change IsOpen (Gal (IntermediateField.fixedField H) : Set G)
    rw [hG]; exact hO
  · intro x hx
    exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg =>
      mem_Gal.1 (Gal_anti inf_le_left (kerTh_le hθ hc hg)) x hx
  · intro s hs h hh
    rw [hG] at hh ⊢
    by_cases hsL : s ∈ Gal L
    · exact conj_kerTh hθ hc hsL hh
    · have ht : cx * s ∈ Gal L := hL.1.two cx hk s hs (hL.1.cx cx hcx) hsL
      have h1 := conj_mem_kerTh hθ hc hsq (conj_kerTh hθ hc ht hh)
      have hi : cx⁻¹ = cx := inv_eq_of_mul_eq_one_right hsq
      have e : cx * (cx * s * h * (cx * s)⁻¹) * cx⁻¹ = s * h * s⁻¹ := by
        rw [mul_inv_rev, hi]
        simp only [← mul_assoc, hsq, one_mul]
        rw [mul_assoc _ cx cx, hsq, mul_one]
      rw [e] at h1; exact h1
  · intro g hg g' hg'
    rw [hG]; exact comm_kerTh hθ hc hg hg'
  · intro g hg
    rw [hG] at hg
    exact ⟨hg.2.2.1, hg.2.2.2⟩
end NormFunctor.ThetaFixedField
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions WeilDeligneTheory NumberField
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false

namespace NormFunctor.PwD

theorem th_mul {l : ℕ} [Fact l.Prime] {H : Subgroup G} {θ : G → (Ol l)ˣ} (hom : IsHom H θ) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : θ (a * b) = θ a * θ b := hom a ha b hb

theorem th_conj {l : ℕ} [Fact l.Prime] {H : Subgroup G} {θ : G → (Ol l)ˣ} (hom : IsHom H θ) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : θ (a * b * a⁻¹) = θ b := by
  let f : H →* (Ol l)ˣ := MonoidHom.mk' (fun x => θ x) (fun x y => hom x x.2 y y.2)
  have e : a * b * a⁻¹ = ((⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : H)⁻¹ : H) : G) := by simp
  rw [e]
  show f _ = f ⟨b, hb⟩
  rw [map_mul, map_mul, map_inv, mul_comm (f ⟨a, ha⟩ * f ⟨b, hb⟩), ← mul_assoc, inv_mul_cancel, one_mul]

theorem frob_move {L : Fld} [NumberField L] {P : Ideal Zb} (hP : P.IsMaximal) {w : AdelicSymplecticBasics.Pl L}
    (hw : TameTaylorWilesSystems.Ov w P) {φ₀ : G} (h₀ : IsFrob L P φ₀) {φ : G} (hφ : Classicality.FrAt w φ) :
    ∃ g ∈ Gal L, g⁻¹ * φ * g ∈ φ₀ • (Ine P ⊓ Gal L : Set G) := by
  obtain ⟨P', hw', hF'⟩ := hφ
  have := hP.isPrime
  have := hw'.1.isPrime
  obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes L P P' (hw.2.trans hw'.2.symm)
  have hs : ∀ x, x ∈ Gal L ↔ g⁻¹ * x * g⁻¹⁻¹ ∈ Gal L := fun x =>
    ⟨fun hx => mul_mem (mul_mem (inv_mem hg) hx) (inv_mem (inv_mem hg)), fun hx => by
      simpa [mul_assoc] using mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  have h1 := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' inferInstance hs hw'.1 hF'
  rw [e, smul_smul, inv_mul_cancel, one_smul, inv_inv] at h1
  have hi := (WeilDeligneTheory.isDeg_iff h₀).1 (WeilDeligneTheory.frob_iff.1 h1)
  rw [zpow_one] at hi
  exact ⟨g, hg, φ₀⁻¹ * (g⁻¹ * φ * g), hi, by simp⟩

theorem isFrob_conj_complex_conjugation {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {P : Ideal Zb}
    (hP : P.IsMaximal) {ψ : G} (h : IsFrob L P ψ) : IsFrob L (cx • P) (cx * ψ * cx⁻¹) :=
  AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' inferInstance (Classicality.FrobeniusConjugacy.galIff hc L) hP h

end NormFunctor.PwD
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

theorem NormFunctor.C.frPreM (h1 : Classicality.T.ThetaV) (h2 : Classicality.T.ResEx) : ReciprocityAssembly.A.FrPre := by
  intro _ l _ L _ _ J S E₀ R' M N₁ hF hMu hUnr hr hM hN₁ hR
  obtain ⟨NR, hNR, hfl⟩ := NormFunctor.ResidualImageExponent.resExp hR
  have hl1 : 0 < l - 1 := Nat.sub_pos_of_lt (Fact.out : l.Prime).one_lt
  obtain ⟨N₀, hN₀, hd, hres⟩ := h2 l L (ReciprocityAssembly.A.iwahoriAtResidueCharLevel l J) (N₁ * (l - 1) * NR) (Nat.mul_pos (Nat.mul_pos hN₁ hl1) hNR)
  obtain ⟨cx, hcx⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  have hB : UnitarySimilitudeShimura.Base L E₀ := hF.bl.1
  have hE : FiniteDimensional ℚ E₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion hB.le).toLinearMap (IntermediateField.inclusion hB.le).injective
  have hcx' : AutomorphicRepresentationsGL.IsCx cx := hcx
  obtain ⟨Θ, hΘ⟩ := h1 l L IwahoriModel.Rank.r S N₀ M E₀ cx hN₀ hM hE hB hcx'
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ := NormFunctor.ThetaFixedField.kTheta hF.fd hΘ.hom.1 hΘ.hom.2.1 hcx
  have hc : ∀ g ∈ Gal L, cx * g * cx⁻¹ ∈ Gal L := fun g hg =>
    DeRhamReciprocity.F.ChainGaloisWeightsUp.conj_mem_gal_of_mem_gal_maxReal hF.fd (DeRhamReciprocity.F.InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.conj_mem_gal_realSubfield hcx L) hg
  refine ⟨Θ, N₀, M, K, cx, (dvd_mul_of_dvd_left (dvd_mul_right N₁ (l - 1)) NR).trans hd, le_rfl,
    ⟨hcx', hΘ, hres, ⟨hN₀, (dvd_mul_of_dvd_left (dvd_mul_left (l - 1) N₁) NR).trans hd⟩,
      fun g hg x hx => hfl N₀ ((dvd_mul_left NR _).trans hd) g hg x hx⟩, hK1, hK2, hK3, hK4, ?_⟩
  intro z₁ z₂ hz₁ hz₂ h hh
  have hhL : h ∈ Gal L := hh.1
  have ha := hΘ.hom.2.2 h hhL
  have hb := hΘ.hom.2.2 _ (hc h hhL)
  obtain ⟨g, hg, e1, e2⟩ := hΘ.onto (z₁ * (Θ.θ h)⁻¹) (z₂ * (Θ.θ (cx * h * cx⁻¹))⁻¹)
    (by rw [mul_pow, inv_pow, hz₁, ha, inv_one, one_mul]) (by rw [mul_pow, inv_pow, hz₂, hb, inv_one, one_mul])
  have hgH : g ∈ FramedDeformation.CyclotomicTowerGroup l L := hg.2
  have hgL : g ∈ Gal L := hg.2.1
  refine ⟨h * g, mul_mem hh hgH, by rw [inv_mul_cancel_left]; exact hg.1, ?_, ?_⟩
  · rw [hΘ.hom.1 h hhL g hgL, e1, mul_comm z₁, ← mul_assoc, mul_inv_cancel, one_mul]
  · have e : cx * (h * g) * cx⁻¹ = (cx * h * cx⁻¹) * (cx * g * cx⁻¹) := by group
    rw [e, hΘ.hom.1 _ (hc h hhL) _ (hc g hgL), e2, mul_comm z₂, ← mul_assoc, mul_inv_cancel, one_mul]
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

namespace NormFunctor.PwC

theorem emb_fin (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ (σ : K →+* Ql l) (x : K), σ x ∈ E := by
  let b := Module.finBasis ℚ K
  have hfin : (Set.range fun p : (K →+* Ql l) × Fin (Module.finrank ℚ K) => p.1 (b p.2)).Finite :=
    Set.finite_range _
  obtain ⟨E, hE, h⟩ := NormFunctor.PwA.fin_ext hfin.toFinset
  refine ⟨E, hE, fun σ x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_rat_smul, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem E _) (h _ (hfin.mem_toFinset.2 ⟨(σ, i), rfl⟩))

theorem seedP_mono {l m : ℕ} [Fact l.Prime] {L : Fld} {R' : Rep m (Ol l)} {iw : Prop} {E₃ E : Cf l}
    (h : ChangeOfWeight.IsSemistableInitialPoint L R' iw E₃) (hE : E₃ ≤ E) : ChangeOfWeight.IsSemistableInitialPoint L R' iw E := fun P j f h1 h2 h3 h4 =>
  ⟨(h P j f h1 h2 h3 h4).1, fun α hα => ⟨fun i => hE (((h P j f h1 h2 h3 h4).2 α hα).1 i),
    ((h P j f h1 h2 h3 h4).2 α hα).2⟩⟩

theorem gen_mul {l m : ℕ} [Fact l.Prime] {H : Subgroup G} {R' : Rep m (Ol l)} (hR : IsRep H R') {g g' : G}
    (hg : g ∈ H) (hg' : g' ∈ H) : (gen R' (g * g')).val = (gen R' g).val * (gen R' g').val := by
  simp only [gen, hR.1 g hg g' hg', map_mul, Units.val_mul]

theorem gram_of {l : ℕ} [Fact l.Prime] {E : Cf l} {N a : ℕ} {L' : Fld} {R' : Rep N (Ol l)}
    (DR' : G → BlockMatrix₃ N (OE E)) (hG : ChangeOfWeight.CyclotomicGramBound L' a R') (hR : IsRep (Gal L') R')
    (hblk : ∀ g ∈ Gal L', (DR' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) {δ₁ : ℝ}
    (hδ : δ₁ ≤ ‖(l : Ql l)‖ ^ a) :
    ∃ g : Fin N × Fin N → G, (∀ i, g i ∈ CyclotomicTowerGroup l L') ∧ δ₁ ≤ ‖(((Matrix.of fun i j =>
      ((DR' (g i)).toBlocks₁₁ * (DR' (g j)).toBlocks₁₁).trace).det : OE E) : Ql l)‖ := by
  obtain ⟨g, hg, hd⟩ := hG
  have hgL : ∀ k, g k ∈ Gal L' := fun k => (Subgroup.mem_inf.1 (hg k)).1
  refine ⟨g, hg, hδ.trans (hd.trans (le_of_eq ?_))⟩
  rw [NormFunctor.PwA.gram_coe (fun i => (DR' (g i)).toBlocks₁₁)]
  congr 2
  ext k k'
  simp only [Matrix.of_apply, hblk _ (hgL k), hblk _ (hgL k'), gen_mul hR (hgL k) (hgL k')]

theorem root_ne_one (l : ℕ) [Fact l.Prime] {n : ℕ} (hn : 2 ≤ n) : ∃ ζ : (Ol l)ˣ, ζ ^ n = 1 ∧ ζ ≠ 1 := by
  haveI : NeZero (n : Ql l) := ⟨by exact_mod_cast (show n ≠ 0 by omega)⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) n
  have hxn : x ^ n = 1 := hx.pow_eq_one
  have hx1 : x ≠ 1 := hx.ne_one (by omega)
  have hnx : ‖x‖ = 1 := by
    have h1 : ‖x‖ ^ n = 1 := by rw [← norm_pow, hxn, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) (by omega)).1 h1
  have hm : x ∈ Ol l := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 hnx.le
  let y : Ol l := ⟨x, hm⟩
  have hy : y * y ^ (n - 1) = 1 := by
    apply Subtype.ext
    show x * x ^ (n - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n), hxn]
  refine ⟨Units.mkOfMulEqOne y (y ^ (n - 1)) hy, ?_, fun h => hx1 ?_⟩
  · ext
    show ((y ^ n : Ol l) : Ql l) = 1
    simp [y, hxn]
  · have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) h
    simpa [y] using this

theorem prime_under {K : Fld} [NumberField K] (w : AdelicSymplecticBasics.Pl K) : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 K) ∈ w.asIdeal :=
  TameTaylorWilesSystems.ReducedTraces.exists_prime_mem w

end NormFunctor.PwC
end
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false

namespace NormFunctor.PwM
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem limitClosureCondition_false_congr {𝒯 : TorsionLocalCondition l (Fin m ⊕ Fin m)} {C : BlockLocalCondition l m} {F L : Fld} {a a' : G → Ql l}
    (h : LimitClosureCondition 𝒯 C False F L a) : LimitClosureCondition 𝒯 C False F L a' :=
  fun P E' σ h1 h2 h3 h4 hg hc hK => h P E' σ h1 h2 h3 h4 ⟨hg.hom, hg.one, hg.ev, hg.od, fun f => f.elim⟩ hc hK

omit [Fact l.Prime] in
theorem taylorWiles_condition_mono {q : ℕ} {Q : TaylorWilesPrimes q} {N₀ n : ℕ} {F L : Fld} {T : Finset (Ideal Zb)}
    (h : Q.Ok l (N₀ + n) F L T) : Q.Ok l n F L T :=
  ⟨h.max, h.out, h.inj, fun i g hg => ⟨(h.split i hg).1,
    Gal_anti (PolarisedDeformation.mk2.cyc_mono (pow_dvd_pow l (by omega))) (h.split i hg).2⟩, h.frob, h.tame⟩

end NormFunctor.PwM

namespace NormFunctor.C
open NormFunctor.PwM

theorem pTwoCM (hG : ChangeOfWeight.GaloisSetting.ChangeOfWeightGaloisSetting) (h1 : ChangeOfWeight.T.WeightChangeOverFinalField) (h2 : NormFunctor.C.LatExU) (h3 : NormFunctor.C.PsiEx) (h4 : WeightedShifting.TraceEqOfEqOffCharacterKernel)
    (h5 : ReciprocityAssembly.A.FrPre) : ChangeOfWeight.T.LiftingWithWeightChange := by
  intro l _ n₀ m ι L B a r r' R R' ν ν' 𝒞 box 𝒞A iw rad A₀ Y Z E₀ Φ hP hOff hExt hExt' hRep hInv hAt hReg hReg'
    hHI hHI' hTr hCut hCDR hCrys hDeR hYf hYg hZ hE₀ hE₀L hbox hrad hAinv hGram hClosA hClos0 hN hMu hk₁ hν hν' hSeed
  obtain ⟨aG, hGram⟩ := hGram
  have hl0 : 0 < ‖(l : Ql l)‖ := (NormFunctor.PwA.norm_l_lt l).2
  have hpos : 0 < n₀ * m := by omega
  have hcore : ∀ δ : ℝ, ∃ ε : ℝ, 0 < δ → 0 < ε ∧ ∀ (L₂ : Fld) [NumberField L₂] [IsCMField L₂] (E : Cf l)
      (I : ChangeOfWeight.PatchingInputRecord L₂ n₀ m l ι E), I.δ₁ = min δ (‖(l : Ql l)‖ ^ aG) → I.δ₀ = δ → I.ε₀ ≤ ε →
      ∃ (π : Cusp L₂ (Fin (n₀ * m))) (wt : (L₂ →+* ℂ) → Fin (n₀ * m) → ℤ), π.Wt wt ∧
        ChangeOfWeight.T.WeightMatchesHodgeTate ι L₂ (hf (n₀ * m)) I.ν wt ∧ HasLocalFixedVectors π I.J ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) I.R := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨ε, hε, hc⟩ := h1 n₀ m l (min δ (‖(l : Ql l)‖ ^ aG)) δ (lt_min hδ (pow_pos hl0 _)) hδ
      exact ⟨ε, fun _ => ⟨hε, fun L₂ _ _ E I => hc L₂ ι E I⟩⟩
    · exact ⟨1, fun h => absurd h hδ⟩
  choose ε₀ hε₀ using hcore
  set ρ₀ : ℝ → ℝ := fun δ => if 0 < δ then min (ε₀ δ) (rad δ (ε₀ δ)) else 1 with hρ₀def
  have hρ₀ : ∀ x : ℝ, 0 < x → 0 < ρ₀ x := fun x hx => by
    simp only [hρ₀def, hx, if_true]; exact lt_min (hε₀ x hx).1 (hrad x _ hx (hε₀ x hx).1)
  obtain ⟨L', M, _, _, u, h, δ, hTwr, hFd, hDisj, hloc, hMf, hMg, hLM, hM1, hh, hu, hδ, hsp, hsp', hMu', hUnr', hk₁',
    hrest⟩ := hG l n₀ m L B a r r' R R' ν ν' 𝒞 Y Z ρ₀ hP hOff hExt hExt' hRep hInv hTr hCut hAt
      (fun j g hg => ⟨hHI j g hg, hHI' j g hg⟩) hYf hYg hZ hMu hρ₀ hk₁
  have : FiniteDimensional ℚ (kp L') := PolarisedDeformation.hu.fd_le hFd.1.le
  have : NumberField (kp L') := @NumberField.mk _ _ inferInstance inferInstance
  have hLL : Gal L' ≤ Gal L := Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr)
  have hLk : Gal L' ≤ Gal (kp L') := Gal_anti hFd.1.le
  have hML : Gal M ≤ Gal L' := Gal_anti hLM
  have hHL : ∀ g ∈ CyclotomicTowerGroup l L', g ∈ Gal L' := fun g hg => (Subgroup.mem_inf.1 hg).1
  have hsR : Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L') = ⊤ := by
    rw [← hsp]; congr 1
    exact Set.image_congr fun g hg => (hExt g (hLL (hHL g hg))).symm
  have hsR' : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L') = ⊤ := by
    rw [← hsp']; congr 1
    exact Set.image_congr fun g hg => (hExt' g (hLL (hHL g hg))).symm
  obtain ⟨wt', π', J, S, hSA, hwt', hFO, hGH, hPure, ⟨E₃, hE₃, hSP⟩, hbdw, hJ, hOS, hDS, hΦ⟩ :=
    hSeed L' hTwr hFd hsR' hDisj hloc
  letI : IwahoriModel.Rank := ⟨n₀ * m, hpos⟩
  obtain ⟨Θ, Nθ, Mf, Kθ, cx, -, -, hZF, hKθf, hKθg, hKθc, hθK, hmove⟩ :=
    h5 l L' J S E₀ R' M 1 hFO hMu' hUnr' (by show 2 ≤ n₀ * m; omega) hMf one_pos hSA.rep
  obtain ⟨ζ, hζ, hζ1⟩ := NormFunctor.PwC.root_ne_one l (hZF.thd.pr.1.two_le)
  have hmv : ∀ i, ∃ h₁ ∈ CyclotomicTowerGroup l L', (h i)⁻¹ * h₁ ∈ Gal M ∧ Θ.θ h₁ = 1 ∧ Θ.θ (cx * h₁ * cx⁻¹) = ζ :=
    fun i => hmove 1 ζ (one_pow _) hζ (h i) (hh i)
  choose h₁ hh₁ hh₁M hθ₁ hθ₂ using hmv
  have hMK : Gal (M ⊔ Kθ) = Gal M ⊓ Gal Kθ := PolarisedDeformation.hu.gal_sup M Kθ
  obtain ⟨E₂, h', Kn, K0, c₀, hE₂, hK0, hh', hKn, hKc, hDrest⟩ := hDS δ hδ (M ⊔ Kθ) u h₁
    (by haveI := hMf; haveI := hKθf; infer_instance)
    ⟨hMg.1.trans le_sup_left, fun g hg x hx => by
      rw [hMK] at hx ⊢; exact ⟨hMg.2 g hg x hx.1, hKθg.2 g hg x hx.2⟩⟩ (hLM.trans le_sup_left)
    (fun g hg i j => by
      have hgM : g ∈ Gal M := (hMK ▸ hg : g ∈ Gal M ⊓ Gal Kθ).1
      have := hM1 g hgM (Sum.inl i) (Sum.inl j)
      rw [← hExt' g (hLL (hML hgM))]
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using this) hh₁
  obtain ⟨c₁, hc₁⟩ := h3 h4 L' (n₀ * m) l ι hpos E₀ hE₀ (hE₀L.trans (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr))
  obtain ⟨E₁, hE₁, hLat⟩ := h2 L' (n₀ * m) l ι hpos
  obtain ⟨E₅, hE₅, hroots⟩ := NormFunctor.PwA.roots_fin (r' (h ⟨0, hu⟩)).toBlocks₁₁
  obtain ⟨E₆, hE₆, hemb⟩ := NormFunctor.PwC.emb_fin l L'
  haveI := hE₁; haveI := hE₂; haveI := hE₃; haveI := hE₅; haveI := hE₆
  obtain ⟨E, D, rE, ϖ, b, c, N, N₀, dp, A, Λ, t, j, a₀, a₁, rt, ε, x₀, y₀, y₁, β, σ₀, Ks, yk, le_preimage_slice_box, hF, hL, ha,
    hAR', hAR, hOut, hW, hρ, hTW⟩ := hrest (E₁ ⊔ E₂ ⊔ E₃ ⊔ E₅ ⊔ E₆) inferInstance
  have hE : FiniteDimensional ℚ_[l] E := hW.ok.fd
  obtain ⟨rq, hrq, hrq2⟩ := NormFunctor.PwC.prime_under Θ.q₂
  obtain ⟨q, ιq, Q, hlq, hQ⟩ := hTW h' (fun n => Kn n ⊔ Kθ) {rq}
    (fun i => ⟨(hh' i).1, by
      have := mul_mem (hh₁M i) ((hMK ▸ (hh' i).2 : (h₁ i)⁻¹ * h' i ∈ Gal M ⊓ Gal Kθ).1)
      simpa [mul_assoc] using this⟩)
    (fun n => by haveI := hKn n; haveI := hKθf; infer_instance)
    (fun n g hg g' hg' => by rw [PolarisedDeformation.hu.gal_sup]; exact ⟨hKc n g hg g' hg', hKθc g hg g' hg'⟩)
  have hE6 : E₆ ≤ E := le_sup_right.trans le_preimage_slice_box
  have hE5 : E₅ ≤ E := (le_sup_right.trans le_sup_left).trans le_preimage_slice_box
  have hE3 : E₃ ≤ E := ((le_sup_right.trans le_sup_left).trans le_sup_left).trans le_preimage_slice_box
  have hE2 : E₂ ≤ E := (((le_sup_right.trans le_sup_left).trans le_sup_left).trans le_sup_left).trans le_preimage_slice_box
  have hE1 : E₁ ≤ E := (((le_sup_left.trans le_sup_left).trans le_sup_left).trans le_sup_left).trans le_preimage_slice_box
  have hblk : ∀ g ∈ Gal L', (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val ∧
      (rE g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val := fun g hg =>
    ⟨(congrArg Matrix.toBlocks₁₁ (hAR' g (hLk hg))).trans (hExt' g (hLL hg)),
      (congrArg Matrix.toBlocks₁₁ (hAR g (hLk hg))).trans (hExt g (hLL hg))⟩
  have hint : ∀ g ∈ Gal L', ∀ i j, (gen R' g).val i j ∈ OE E := fun g hg i j => by
    rw [← (hblk g hg).1]; exact (D.R' g (Sum.inl i) (Sum.inl j)).2
  have hOutS : ∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L') D.T P ↔ w ∉ S) := fun w P hw => by
    rw [← hF]; exact (hOut P hw.1).trans (hOS w P hw)
  have hφ : ∀ n i, (Q n).φ i ∈ Gal L' := fun n i => by
    have := (hQ n).2.1.max i
    have hfr := (hQ n).2.1.frob i
    rw [hF] at hfr
    exact ((hQ n).2.2.2 i).2.1 (CharactersWithLocalConditions.frob_Dec hfr)
  have hdis : ∀ n i, δ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖ := fun n i => by
    rw [← hExt' _ (hLL (hφ n i))]; exact ((hQ n).2.2.2 i).2.2.2
  have hh0 : h ⟨0, hu⟩ ∈ Gal L' := hHL _ (hh _)
  have hreg : ∃ t₁ : Fin (n₀ * m) → OE E,
      (D.R' (h ⟨0, hu⟩)).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t₁ i)) ∧
      ∀ i j, i ≠ j → min δ (‖(l : Ql l)‖ ^ aG) ≤ ‖((t₁ i - t₁ j : OE E) : Ql l)‖ := by
    have hm : (D.R' (h ⟨0, hu⟩)).toBlocks₁₁.map ((↑) : OE E → Ql l) = (r' (h ⟨0, hu⟩)).toBlocks₁₁ :=
      congrArg Matrix.toBlocks₁₁ (hAR' _ (hLk hh0))
    refine NormFunctor.PwA.reg_of _ (min_le_left _ _) ?_ fun x hx => hE5 (hroots x (hm ▸ hx))
    rw [hm]
    have := hW.disc ⟨0, hu⟩ 1 (one_mem _)
    rw [mul_one, Matrix.toBlocks₁₁] at this
    rw [← congrArg Matrix.toBlocks₁₁ (hAR' _ (hLk hh0))]
    simpa [Matrix.toBlocks₁₁] using this
  have hspl : ∀ n i (w : Pl L'), TameTaylorWilesSystems.Ov w ((Q n).P i) → UnitarySimilitudeShimura.SplitE E₀ w := by
    intro n i w hw
    have hP := (hQ n).2.1.max i
    have e : (UnitarySimilitudeShimura.FromSplitPrimes.pk L' ((Q n).P i) hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext hw.2
    rw [← e]
    have hE₀L' : E₀ ≤ L' := hE₀L.trans (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr)
    exact UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec hE₀ hE₀L' hP ((((hQ n).2.2.2 i).2.1).trans (Gal_anti hE₀L'))
  have hq2 : ∀ n i (w : Pl L') (r₂ : ℕ), TameTaylorWilesSystems.Ov w ((Q n).P i) → r₂.Prime → (r₂ : 𝓞 L') ∈ Θ.q₂.asIdeal →
      (r₂ : 𝓞 L') ∉ w.asIdeal := by
    intro n i w r₂ hw hr₂ hr₂q hr₂w
    obtain ⟨-, hOv2, -⟩ := hZF.thd.pl
    have h₁ : (rq : Zb) ∈ Θ.Q₂ := (CharactersWithLocalConditions.nat_mem_under L' Θ.Q₂ rq).1 (by rw [hOv2.2]; exact hrq2)
    have h₂ : (r₂ : Zb) ∈ Θ.Q₂ := (CharactersWithLocalConditions.nat_mem_under L' Θ.Q₂ r₂).1 (by rw [hOv2.2]; exact hr₂q)
    have e : r₂ = rq := by
      by_contra ne; exact TotallyRealModularity.SmoothingRotationAverages.two_primes hOv2.1 hr₂ hrq ne h₂ h₁
    subst e
    exact ((hQ n).2.2.2 i).1 r₂ (Finset.mem_singleton_self _) hr₂
      ((CharactersWithLocalConditions.nat_mem_under L' _ r₂).1 (by rw [hw.2]; exact hr₂w))
  have hcxN := Classicality.FrobeniusConjugacy.galIff hZF.isComplexConjugation₈ L'
  have hθhom : IsHom (Gal L') Θ.θ := hZF.thd.hom.1
  have hnat : ∀ (g : G) (k : ℕ), g • (k : Zb) = k := fun g k => map_natCast (MulSemiringAction.toRingHom G Zb g) k
  have hne : ∀ (w : Pl L') (P : Ideal Zb), TameTaylorWilesSystems.Ov w P → (rq : Zb) ∉ P → w ≠ Θ.q₂ := fun w P hw hP e => by
    apply hP; rw [← CharactersWithLocalConditions.nat_mem_under L' P rq, hw.2, e]; exact hrq2
  have hthq : ∀ i, ∃ z₁ z₂ : (Ol l)ˣ, z₁ * z₂ ≠ 1 ∧ ∀ n (w : Pl L') φ, TameTaylorWilesSystems.Ov w ((Q n).P i) → Classicality.FrAt w φ →
      Θ.θ φ = z₁ ∧ Θ.θ (cx * φ * cx⁻¹) = z₂ := by
    intro i
    refine ⟨1, ζ, by simpa using hζ1, fun n w φ hw hφ => ?_⟩
    have hP := (hQ n).2.1.max i
    have hbadP : (rq : Zb) ∉ (Q n).P i := ((hQ n).2.2.2 i).1 rq (Finset.mem_singleton_self _) hrq
    have hfr := (hQ n).2.1.frob i
    rw [hF] at hfr
    have hsplit := (hQ n).2.1.split i
    rw [hF, hL] at hsplit
    have h₀ : IsFrob L' ((Q n).P i) ((Q n).φ i) := EichlerShimuraIwahori.HeckeOperatorUniformizerChange.isFrob_up hP hLk (fun g hg => (hsplit hg).1) hfr
    obtain ⟨g, hg, hmem⟩ := NormFunctor.PwD.frob_move hP hw h₀ hφ
    obtain ⟨ι', hι', e⟩ := hmem
    have e : (Q n).φ i * ι' = g⁻¹ * φ * g := e
    have hφ₀ : (Q n).φ i ∈ Gal L' := h₀.1
    set z := (h₁ (ιq i))⁻¹ * (Q n).φ i with hzdef
    have hz : z ∈ Gal L' ⊓ Gal Kθ := by
      have a1 := (hMK ▸ (hh' (ιq i)).2 : (h₁ (ιq i))⁻¹ * h' (ιq i) ∈ Gal M ⊓ Gal Kθ)
      have a2 := ((hQ n).2.2.2 i).2.2.1
      rw [PolarisedDeformation.hu.gal_sup] at a2
      have a3 := mul_mem a1 (show (h' (ιq i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal Kθ from ⟨a2.1, a2.2.2⟩)
      rw [show (h₁ (ιq i))⁻¹ * h' (ιq i) * ((h' (ιq i))⁻¹ * (Q n).φ i) = z by rw [hzdef]; group] at a3
      exact ⟨hML a3.1, a3.2⟩
    have hh₁L : h₁ (ιq i) ∈ Gal L' := hHL _ (hh₁ _)
    have e0 : (Q n).φ i = h₁ (ιq i) * z := by rw [hzdef]; group
    have hθ0 : Θ.θ ((Q n).φ i) = 1 := by
      rw [e0, NormFunctor.PwD.th_mul hθhom hh₁L hz.1, hθ₁, (hθK _ hz).1, one_mul]
    have hθ0c : Θ.θ (cx * (Q n).φ i * cx⁻¹) = ζ := by
      rw [e0, show cx * (h₁ (ιq i) * z) * cx⁻¹ = (cx * h₁ (ιq i) * cx⁻¹) * (cx * z * cx⁻¹) by group,
        NormFunctor.PwD.th_mul hθhom ((hcxN _).1 hh₁L) ((hcxN _).1 hz.1), hθ₂, (hθK _ hz).2, mul_one]
    have hιL : ι' ∈ Gal L' := hι'.2
    have hθι : Θ.θ ι' = 1 := hZF.thd.unr w _ (hne w _ hw hbadP) hw ι' hι'
    have hmax' : (cx • (Q n).P i).IsMaximal := WeilDeligneTheory.max_smul _ hP
    have hw' : TameTaylorWilesSystems.Ov (UnitarySimilitudeShimura.FromSplitPrimes.pk L' (cx • (Q n).P i) hmax').v (cx • (Q n).P i) := ⟨hmax', rfl⟩
    have hbad' : (rq : Zb) ∉ cx • (Q n).P i := fun h => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hnat] at h; exact hbadP h
    have hθιc : Θ.θ (cx * ι' * cx⁻¹) = 1 :=
      hZF.thd.unr _ _ (hne _ _ hw' hbad') hw' _ ⟨PolarisedDeformation.hf.conj_mem_inertia_smul₁₀ hι'.1, (hcxN _).1 hιL⟩
    have eφ : φ = g * ((Q n).φ i * ι') * g⁻¹ := by rw [e]; group
    have hφι : (Q n).φ i * ι' ∈ Gal L' := mul_mem hφ₀ hιL
    constructor
    · rw [eφ, NormFunctor.PwD.th_conj hθhom hg hφι, NormFunctor.PwD.th_mul hθhom hφ₀ hιL, hθ0, hθι, one_mul]
    · rw [eφ, show cx * (g * ((Q n).φ i * ι') * g⁻¹) * cx⁻¹ =
          (cx * g * cx⁻¹) * ((cx * (Q n).φ i * cx⁻¹) * (cx * ι' * cx⁻¹)) * (cx * g * cx⁻¹)⁻¹ by group,
        NormFunctor.PwD.th_conj hθhom ((hcxN _).1 hg) (mul_mem ((hcxN _).1 hφ₀) ((hcxN _).1 hιL)),
        NormFunctor.PwD.th_mul hθhom ((hcxN _).1 hφ₀) ((hcxN _).1 hιL), hθ0c, hθιc, mul_one]
  obtain ⟨π, wt, hπW, hHT, hFix, hAtt⟩ := (hε₀ δ hδ).2 L' E
    { D := D, r := rE, R := R, R' := R', ν := ν, ν' := ν', 𝒞 := 𝒞, box := box, 𝒞A := 𝒞A, iw := iw, rad := rad,
      A₀ := A₀, wt' := wt', π' := π', J := J, S := S, E₀ := E₀, q := q, Q := Q, δ₀ := δ, M := M, u := u, h := h,
      δ := δ, ϖ := ϖ, b := b, c := c, N := N, N₀ := N₀, dp := dp, A := A, Λ := Λ, t := t, j := j, a₀ := a₀,
      a₁ := a₁, rt := rt, ε := ε, x₀ := x₀, y₀ := y₀, y₁ := y₁, β := β, σ₀ := σ₀, Ks := Ks, yk := yk, K0 := K0,
      δ₁ := min δ (‖(l : Ql l)‖ ^ aG), ε₀ := ε₀ δ, one_lt := hN, Θ := Θ, Nθ := Nθ, Mf := Mf, cx := cx,
      zf := hZF,
      zq := { dec := fun n i => ((hQ n).2.2.2 i).2.1, spl := hspl, q2 := hq2, thetaFrobeniusValues := hthq },
      emb := fun σ x => hE6 (hemb σ x),
      fd := hFd, top := hW, blk := hblk, rep := PolarisedDeformation.hu.isRep_mono hLL hRep, spanR := hsR, spanR' := hsR',
      reg := hReg, reg' := hReg', inv := ⟨fun j g hg => hHI j g (hLL hg), fun j g hg => hHI' j g (hLL hg)⟩,
      cond_deRham := hCDR, crys := hCrys, cnd := ⟨hInv, hTr, hCut⟩, cond_inv_tr_cut := hAinv, trT := hbox, deR := hDeR,
      lat := fun wt hwt => by
        obtain ⟨V', i1, i2, ρC', hWt', hL'⟩ := hLat wt hwt
        exact ⟨V', i1, i2, ρC', hWt', hL' E hE1 hE J hSA.good.lev⟩,
      closA := fun A' => by rw [hF, hL]; exact limitClosureCondition_false_congr (hClosA A' L' hTwr hFd),
      closureCondition := by rw [hF, hL]; exact limitClosureCondition_false_congr (hClos0 L' hTwr hFd),
      abs_weight_le₂ := hbdw, bdν := hν, bdν' := hν', seed := hSA, seedW := hwt', seedP := NormFunctor.PwC.seedP_mono hSP hE3,
      pure := hPure, fld := hFO, goodH := hGH, fdK0 := hK0, lev := hJ, out := hOutS, δ₀pos := hδ, radius_pos₂ := hrad,
      ds := ⟨max c₀ c₁, fun cP hcP => ⟨hc₁ cP (le_of_max_le_right hcP), by
        intro θ' hθ' dL cc A' wt V' _ _ ρC' d' W' hA hwt hWt' hLat'
        obtain ⟨s, N₁, Kf, 𝓔, Γ, hGam, h𝓔, hD⟩ := hDrest cP (le_of_max_le_left hcP) E hE2 hE hint θ' D.T q ιq
          dL cc hθ' hOutS A' wt V' ρC' d' W' hA hwt hWt' hLat'
        refine ⟨s, N₁, Kf, 𝓔, Γ, hGam, h𝓔, fun n b' Yl hb hTw => hD n b' (Q n) Yl hb ?_ ?_ hTw⟩
        · have := taylorWiles_condition_mono (hQ n).2.1; rw [hF, hL] at this; exact this
        · intro i
          have hm := ((hQ n).2.2.2 i).2.2.1
          rw [PolarisedDeformation.hu.gal_sup] at hm
          exact ⟨((hQ n).2.2.2 i).2.1, ⟨hMK ▸ ⟨hm.1, hm.2.2⟩, hm.2.1⟩, hdis n i⟩⟩⟩,
      ε₀pos := (hε₀ δ hδ).1,
      gram := NormFunctor.PwC.gram_of D.R' (hGram L' hTwr hFd hDisj) hSA.rep (fun g hg => (hblk g hg).1) (min_le_right _ _),
      exists_regular_element := ⟨h ⟨0, hu⟩, hL ▸ hh0, hreg⟩,
      ball := by
        have := hρ; simp only [hρ₀def, hδ, if_true] at this; exact this,
      lq := hlq, injφ := fun n => (hQ n).1,
      tw := fun n => ⟨(hQ n).2.1, (hQ n).2.2.1, fun i => ⟨((hQ n).2.2.2 i).2.1, hdis n i⟩⟩,
      mu := hMu', unr := hUnr', many := hk₁' } rfl rfl le_rfl
  exact ⟨L', inferInstance, π, wt, hTwr, hFd, hDisj, hAtt, hπW, hHT, hΦ wt hHT π hπW hFix⟩

end NormFunctor.C
end
