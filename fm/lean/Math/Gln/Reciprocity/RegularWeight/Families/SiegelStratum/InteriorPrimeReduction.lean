import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.UnitaryGroupSide

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointOutputAssembly
open T FamilyNonvanishingStatements InflationFiniteness
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U}
  {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
def cW (Φ : PowerSeriesCellFamily Z o) : ∀ n, IxU Rank.r → MvPolynomial (IxG F.Lc.V Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) :=
  fun n a => MvPolynomial.monomial (monomialImages F.v₀ o a) (Φ.𝒳₂.s n (algebraMap ℤ_[l] (PS E 2) (Φ.ε a)))

theorem zU_eq_ptU₂ (Φ : PowerSeriesCellFamily Z o) : Φ.pointOnThirdRing = ptU Z.ζ Φ.aug Z.ρW (cW Φ) := rfl

theorem outCon (Φ : PowerSeriesCellFamily Z o) (H : UnitarySideUnfolded.Con Φ.𝒳t F.Pt Φ.Mt (bdU L) (AutomorphicCohomology.middleDegree L) Φ.θU Φ.pointOnThirdRing) : Φ.Out := by
  unfold UnitarySideUnfolded.Con at H
  unfold PowerSeriesCellFamily.Out
  intro s
  convert H using 2

theorem cellFamily_element_ne_zero [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (Φ : PowerSeriesCellFamily Z o) : Φ.ut ≠ 0 := by
  unfold PowerSeriesCellFamily.ut
  refine mul_ne_zero (pow_ne_zero _ hF.coefficientConditions.irr.ne_zero) (mul_ne_zero ?_ (Units.ne_zero _))
  exact ((Φ.ε _).isUnit.map (algebraMap ℤ_[l] (OE E))).ne_zero

theorem con_of [IsDiscreteValuationRing (OE E)] (hZ : Z.Ok) (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) (x : OE E) :
    (Φ.pointOnThirdRing.comp (piPolynomialInclusion (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) (IxU Rank.r) (PS E 2))) (Z.Pkt.𝒟.al (IxU Rank.r) x) = x := by
  have e1 : Z.Pkt.𝒟.al (IxU Rank.r) x = cR _ (fun n => algebraMap (OE E) (F.𝒬t.WeylInvariantLevelRing F.I n) x) := by
    funext n
    show MvPolynomial.C (Z.Pkt.𝒟.s n x) = MvPolynomial.C _
    rw [hΦ.ext.1.s₀]
  have e2 : Z.Pk₂.𝒟.al (IxG F.Lc.V Rank.r) x = cR _ (fun n => algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) x) := by
    funext n
    show MvPolynomial.C (Z.Pk₂.𝒟.s n x) = MvPolynomial.C _
    rw [hΦ.ex₂.1.s₀]
  rw [RingHom.comp_apply, e1, zU_eq_ptU₂, pointHom_polyInl_const]
  simp only [AlgHom.commutes]
  rw [← e2]
  exact hZ.con x
end

theorem notKer {A K : Type} [CommRing A] [CommRing K] {f g : A →+* K} (h : f = g) {b : A} (hb : g b ≠ 0) :
    b ∉ RingHom.ker f := fun hm => hb (h ▸ hm)

set_option maxHeartbeats 1000000 in
theorem siegelToInteriorPrime_of_hypotheses (ma : MonomialModuleProperties) (liw : LocalIwahoriFactorisation) (pid : PtsId) : SiegelToInteriorPrime := by
  intro us ceb cf sa ze st ee eeb bce brf tm tof tles tl Rk l _ E L _ _ q U _ _ F Z hF hZ hB hgex hT o Φ hΦ hP
  obtain ⟨g, hg⟩ := hgex
  have hc := hB.cellCondition o hΦ.cl
  obtain ⟨⟨m, hφ, hstr, hle, hcov⟩, nYP, -, -, inf1, inf2, -⟩ :=
    st L F.Gl.π F.Gl.s (by have := hF.two; omega) F.Gl.hπ hc.sec
  have hI0 : Z.Pkt.𝒟.I = Ideal.span {F.ϖ} := by rw [Z.Pkt.hD.I, Z.Pkt.hE.I, Z.Pkt.hC.I]
  have hI2 : Z.Pk₂.𝒟.I = Ideal.span {F.ϖ} := by rw [Z.Pk₂.hD.I, Z.Pk₂.hE.I, Z.Pk₂.hC.I]
  obtain ⟨hext, hbij, hmax⟩ := hΦ.ext
  obtain ⟨hext2, hbij2, hmax2⟩ := hΦ.ex₂
  have nilT : IsTopologicallyNilpotentOn Φ.𝒳t.I Φ.Mt := hmax ▸ nilpotent_action_maximalIdeal_of_monomial hΦ.mt
  have nil2 : IsTopologicallyNilpotentOn (Φ.𝒳₂.inf F.Gl.π).I Φ.Mt := by
    show IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.Mt
    exact hmax2 ▸ nilpotent_action_maximalIdeal_of_monomial hΦ.mt
  obtain ⟨D, hD1, hD2⟩ := hB.uu
  obtain ⟨Dg, hg1, -⟩ := hB.gc
  have fin2 := fin_inf ceb ma hF.coefficientConditions hc Φ.𝔞 Z.𝔟 hΦ.pts hZ.pts hZ.gap Z.Pk₂.𝒟 hI2 inf2 hg1
  have fin1 := fin_inf ceb ma hF.coefficientConditions hc Φ.𝔞 Z.𝔟 hΦ.pts hZ.pts hZ.gap Z.Pk₂.𝒟 hI2 inf1 hB.g0
  have ext2 := isExt_inf hext2 F.Gl.π
  have b1 := bdd_of bce cf tl hext hbij F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) Φ.Mt nilT hD2
  have b2 := bdd_of bce cf tl hext hbij F.Pt IntegralDuality.InvariantDownwardFamily.all (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily _ (UnitaryLines L)) Φ.Mt nilT hD1
  have b3 := bdd_of bce cf tl ext2 hbij2 _ IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) Φ.Mt nil2 fin2
  have b4 := bdd_of bce cf tl ext2 hbij2 _ IntegralDuality.InvariantDownwardFamily.all (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily _ (SiegelLinesAndSubspaces F.Gl.π)) Φ.Mt nil2 fin1
  have hz := ze ee (OE E) (PS E 2) (UUq L) (siegel L) (F.Lc.G (2 * Rank.r)) (IxU Rank.r) (SiegelLinesAndSubspaces F.Gl.π) U _ _ (siegel L).subtype
    Z.Pkt.𝒟 (Z.Pk₂.𝒟.inf F.Gl.π) Z.ρW F.Pt (bdP F.Gl.π) Φ.𝒳t (Φ.𝒳₂.inf F.Gl.π) Φ.et Φ.e₂ hext ext2 hbij hbij2
    (hmax2.trans hmax.symm) hB.zig
  have hsd := siegA' sa tles tl tm m _ hφ Φ.𝒳t (Φ.𝒳₂.inf F.Gl.π) (fun n => TensorExtensionRing.tensorRightMap (PS E 2) (Z.ρW n)) F.Pt Φ.Mt Φ.θU Φ.θP
    (polyMap_tensorMapLeft_theta Φ.𝒳t (Φ.𝒳₂.inf F.Gl.π) Z.ρW hext.s₁ hext2.s₁ _ _) (AutomorphicCohomology.middleDegree L + 1) hstr hle hcov hz nilT b1 b2 b3 b4
  have hsd' : T.SiegelStratumModuleData (Nc' := ((Φ.𝒳t.cy F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) Φ.Mt).cone Φ.θU).L U (AutomorphicCohomology.middleDegree L + 2)) Φ.ρ₀
      (((Φ.𝒳t.int F.Pt (bdU L) Φ.Mt).cone Φ.θU).lm U (AutomorphicCohomology.middleDegree L + 1))
      (((Φ.SiegelParabolicTower.rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := bdP F.Gl.π) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
        fun _ _ x => False.elim x).cone Φ.θP).lm U (AutomorphicCohomology.middleDegree L + 1)) := hsd
  have hk : ((Φ.pointOnThirdRing.comp (piPolynomialInclusion (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) (IxU Rank.r) (PS E 2))).comp
      (piPolynomialAugmentation (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) (IxU Rank.r) Φ.aug)) = Φ.pointOnThirdRing := by rw [zU_eq_ptU₂]; exact pointHom_comp_polyInl_comp_polyAugmentation _ _ _ _
  have diag := diag_of liw pid hF.coefficientConditions F.Pt.Δ hF.kt.2 Φ.𝔞 hΦ.pts (F.Pt.t (.inl ())) (exU F.v₀ (.inl ())) (hF.tt _) hc.st
  have : (RingHom.ker Φ.pointOnSecondRing).IsPrime := RingHom.ker_isPrime _
  have hcz := con_of hZ Φ hΦ
  have hgz : (Φ.pointOnThirdRing.comp (piPolynomialInclusion (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) (IxU Rank.r) (PS E 2))) (cR (IxU Rank.r) g) ≠ 0 := by
    rw [RingHom.comp_apply, zU_eq_ptU₂, pointHom_polyInl_const]; exact hg.2.2
  obtain ⟨p1, p2⟩ := hP
  have H : UnitarySideUnfolded.Con Φ.𝒳t F.Pt Φ.Mt (bdU L) (AutomorphicCohomology.middleDegree L) Φ.θU Φ.pointOnThirdRing :=
    UnitarySideUnfolded.uS us hF.fd hF.coefficientConditions.irr hI0 hext hbij hmax hΦ.x0 hΦ.mt diag.1 diag.2 hcz hΦ.aug Φ.pointOnSecondRing Φ.θU rfl Φ.pointOnThirdRing hk rfl
      (cellFamily_element_ne_zero hF Φ) hD1 hD2 hg.1 hg.2.1 hgz hsd' (fun x => by
        obtain ⟨b, hb, i, hi⟩ := hT o Φ hΦ (AutomorphicCohomology.middleDegree L + 1) x
        exact ⟨b, hb, i, by convert hi using 2⟩) p1 p2
  exact outCon Φ H
end PointOutputAssembly
end Classicality
