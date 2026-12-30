import Gln.Reciprocity.RegularWeight.Families.WeightSteps.VanishingAtDiagonalPoints
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.IntegralHeckeOperators

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open ChangeOfWeight FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.IwahoriEndpointEigenvalues
open UnitaryCusps.StepLatticeTopCoefficient

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
set_option maxHeartbeats 400000 in
theorem atAnyO (hF : ChangeOfWeight.T.FixGalOf) (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hN : Need b x) (hiw : x.iw)
    (R : WeightChangeLocalGaloisData b) (k : ℕ) (hk : k ≤ x.Kn) (hR : R.Ok x k)
    (e : Fin 2) (c' : ℕ) (ξ : OPt b.Z.R) (z : Tr b →+* Ql l) (hc : x.cm ≤ c') (hξ : ξ.comp b.Z.f = (R.dg e).comp R.ιR)
    (hSmallSpreadSmallDefect : (PlainSetting b x).Near x.p₀ c' ξ) (hLk : (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ))
    (hE : ∀ t, z (b.𝒜.𝔇.utT l t) ∈ E) (hSup : b.𝒜.𝒦₀.Sup (RingHom.ker z) (R.EndCoefficientVariant e)) :
    ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).At (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ x.hc b.aG x.ε₀ z ξ x.p₀ := by
  have hpt : ξ.comp b.Z.f = x.yk (k + e) := hξ.trans (hR.pt e)
  have he2 := e.isLt
  have hNm : (PlainSetting b x).Near x.p₀ x.cm ξ := near_mono _ _ _ hSmallSpreadSmallDefect hc
  have hball := hN.G.ball ξ hNm
  obtain ⟨⟨hrig, hsp, hreg, hseed⟩, hwden, hηb, hthb⟩ := hball
  have hkc : 4 * x.bb + 4 ≤ x.c := by
    have h1 := hN.A.ck.1
    have h2 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hfo := hN.H.fo (R.lam e) (R.av e) x.c hkc hN.A.ck.2
  have hzS : ∀ s, z (b.𝒜.𝔇.alg l (b.sA s)) = ((ξ (b.sZ s) : OE E) : Ql l) := fun s => hLk.2 s
  have hkill : ∀ f : Tr b, (∀ j (v : b.𝒜.𝒦₀.K j (R.EndCoefficientVariant e)), f • v = 0) → z f = 0 :=
    ChangeOfWeight.SupportIntegralKilling.killOfSup b.𝒜.𝒦₀ (R.EndCoefficientVariant e) z hSup
  have hnorm : ∀ t, ‖z (b.𝒜.𝔇.utT l t)‖ ≤ 1 := fun t =>
    ChangeOfWeight.SupportIntegralKilling.genNorm b.sA b.sZ ξ (b.𝒜.𝔇.alg l)
      (Sum.elim (fun y : {γ : ℕ → G // ∀ n, γ n ∈ b.GaloisSubsetSequence n} × Fin Rank.r => b.𝒜.Th y.1.1 y.2) (b.𝒜.𝔇.utT l))
      (K := fun j => b.𝒜.𝒦₀.K j (R.EndCoefficientVariant e)) hfo.intF z hkill hzS (Sum.inr t)
  have hO : ∀ t, ∃ o : OE E, z (b.𝒜.𝔇.utT l t) = (o : Ql l) := fun t => ⟨⟨_, ⟨hE t, hnorm t⟩⟩, rfl⟩
  have hlin : Lin b z := fun o => linGen ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1) z ξ hLk.2 o
  have hηz : ∀ i a, ‖z (b.𝒜.𝔇.alg l (b.𝒜.η i a))‖ ≤ b.𝒜.rad x.ε₀ := by
    intro i a
    have e1 := hLk.2 (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).ηS i a)
    have e2 : ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).sA (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).ηS i a) = b.𝒜.η i a := (hfo.sη i a).2
    have e3 : ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).sZ (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).ηS i a) = b.Z.η i a := (hfo.sη i a).1
    have e4 : z (b.𝒜.𝔇.alg l (b.𝒜.η i a)) = ((ξ (b.Z.η i a) : OE E) : Ql l) :=
      (congrArg (fun s => z (b.𝒜.𝔇.alg l s)) e2).symm.trans
        (e1.trans (congrArg (fun s => ((ξ s : OE E) : Ql l)) e3))
    rw [e4]; exact hηb i a
  have hthz : ∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e' (he' : e' < Rank.r),
      z (b.𝒜.Th γ e') = ((ξ (cfZ b γ e') : OE E) : Ql l) := fun γ hγ e' he' => hLk.1 γ hγ ⟨e', he'⟩
  have hthr : ∀ (γ : ℕ → G), (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e' < Rank.r,
      ‖z (b.𝒜.Th γ e') - b.𝒜.th₀ γ e'‖ ≤ b.𝒜.rad x.ε₀ := by
    intro γ hγ e' he'
    rw [hthz γ hγ e' he']; exact hthb γ hγ e' he'
  have hG := hF E Rank.r q 1 D b.U (fun _ => 1) Q b.GaloisSubsetSequence b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ (ChangeOfWeight.PatchingLocalRings.ClassicalWeightIndex b.LM.Emb Rank.r r) b.Vμ
    (fun μ => b.JA (b.Aμ μ)) (fun _ _ _ => True) (fun _ => 0) ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1) b.𝒜 (R.lam e, R.av e, true) x.ε₀ z
    (fun p => z (((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).α b.GaloisSubsetSequence p)) (by rw [hN.H.g1]; rfl) (fun p => rfl) (fun i a => (hfo.sη i a).2)
    hfo.εpos hfo.εlt _root_.ChangeOfWeight.latIsoHolds (hN.H.box (R.lam e, R.av e, true) rfl (hR.bd e)).symm hN.H.datumShortExactIff
    (_root_.ChangeOfWeight.anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out b.𝒜.t b.𝒜.u b.𝒜.𝒦₀ (Or.inr b.𝒜.anchor₀)).2.1
    (latIn_self l _) hlin (fun γ e' he' hγ z' _ => topTh b x hN.H γ e' he' hγ z') hηz hthr
  have hgne := hN.G.gne (k + e) ξ ⟨by omega, hpt, hNm⟩
  obtain ⟨ε₂, hε₂, hg⟩ := hgne
  have htan : TanLe D.J x.dF (ξ.comp b.Z.f) :=
    (congrArg (TanLe D.J x.dF) hpt).mpr (hN.G.tan _ (by omega))
  have hz1 : z 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  refine
    { near := hSmallSpreadSmallDefect, lk := hLk, zO := hO, rig := hrig, spans := hsp, reg := hreg,
      seed := hseed, frobeniusDensity₆ := hwden, tan := htan, gne := hz1, gal := hG ?_ }
  refine ⟨ε₂, hε₂, fun z' hs hl hcl => ⟨?_, ?_⟩⟩
  · refine hg z' hl ?_ ?_ _
    · have hs' := hs
      obtain ⟨j, hj⟩ := hs'
      exact ⟨_, j, fun f hf => (RingHom.mem_ker).mp (NormFunctor.UltrametricNormEstimates.mem_of_lgP_ne_zero_of_smul_eq_zero _ _ _ (LinearEquiv.refl _ _) hj f hf)⟩
    · intro γ hγ e' he'
      have h1 := hcl (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨e', he'⟩)))
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl] at h1
      rw [hthz γ hγ e' he'] at h1
      exact h1
  · exact hN.H.dlp _ _ (Or.inl hiw)end
end SemistableCompatibility.IwahoriEndpointEigenvalues
