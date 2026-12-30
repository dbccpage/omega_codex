import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GaloisDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.DegreeOneFrobenius
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.DualModulePairing
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.Main
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.SahLemma
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.BlockFrameInvariance
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwAsm2

theorem disc_conv {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {L' M : Fld} {Rq : G → BlockMatrix₃ m (OE E)}
    {R' : G → BlockMatrix₃ m (Ql l)} (hR : AgreesOn₂ (Gal (kp L')) Rq R') (hLM : L' ≤ M) {h φ : G} (hh : h ∈ Gal L')
    (hφ : h⁻¹ * φ ∈ Gal M) {δ : ℝ} (hd : δ ≤ ‖((Rq φ).map ((↑) : OE E → Ql l)).toBlocks₁₁.charpoly.discr‖) :
    δ ≤ ‖(R' φ).toBlocks₁₁.charpoly.discr‖ := by
  have hk : Gal L' ≤ Gal (kp L') := Gal_anti inf_le_left
  have h1 : φ ∈ Gal (kp L') := by
    have := (Gal L').mul_mem hh (Gal_anti hLM hφ)
    rw [mul_inv_cancel_left] at this
    exact hk this
  rwa [hR φ h1] at hd

theorem small_lt {l : ℕ} [Fact l.Prime] {x : Ql l} {N₀' : ℕ} {y : ℝ} (hx : ‖x‖ < 1) (hN : 0 < N₀')
    (hy : y ≤ ‖x‖ ^ N₀') : y < 1 :=
  hy.trans_lt (pow_lt_one₀ (norm_nonneg _) hx hN.ne')

end TwAsm2

namespace LiftChainLocalSteps

theorem galoisSetting_of_parts (hLW : T.LocalDataOverEll) (hFl : T.FieldsAndDepthConstants) (hU : T.UnrFd) (hFin : T.TaylorWilesDataForChain)
    (hEX : CoeffFieldChoiceStatements.CoefficientFieldChoice) (hGX : LiftChainLocalSteps.T.GlobalDataPointsExist) (hPX : CoeffFieldChoiceStatements.PathDataStatement) (hOX : CoeffFieldChoiceStatements.FamiliesAwayFromL) (hLX : CoeffFieldChoiceStatements.PrimePowMemUniformiserPow) (hAX : CoeffFieldChoiceStatements.UniformiserPowDivisibility)
    (hNX : CoeffFieldChoiceStatements.NormOfAssociatedUniformiserPow) (hCY : LiftChainLocalSteps.T.ChainY) (hLk : LiftChainLocalSteps.T.LinkOverEll) (hTB : FramedDeformation.T.TanBd) (hNS : LiftChainLocalSteps.T.PointNearStepPoints)
    (hLo : FramedDeformation.T.LocEx) (hGd : GtSt.GoodDecompositionGroups) : ChangeOfWeight.GaloisSetting.ChangeOfWeightGaloisSetting := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 Y Z ρ₀ hP hOff hExt hExt' hRep hInv hTr hCut hAt hHT hY hYg hZ hMu hρ hk
  obtain ⟨Ks, hKs⟩ := hLW l n₀ mC L B a r r' R R' ν ν' 𝒞 hP hExt hExt' hRep hInv hTr hCut hAt
    (fun j g hg => (hHT j g hg).1) (fun j g hg => (hHT j g hg).2)
  obtain ⟨L', M, u, h, δ, x, a₀, s, c₀, N₀', c₁, N₀, E₀, σ₀, Np, No, Eo, T, cc, hF⟩ :=
    hFl l n₀ mC L B a r r' 𝒞 ν ν' Ks ρ₀ Y Z hP hOff hY hYg hZ hMu hρ hk hKs
  obtain ⟨hNF, hCM, hUnr⟩ := hU L' hF.fd
  have hN0 : 0 < N₀' := by have := hF.cN; omega
  refine ⟨L', M, hNF, hCM, u, h, δ, hF.twr, hF.fd, hF.disj,
    fun P h1 h2 => (hF.locZ P h1 h2).trans (inf_le_left.trans inf_le_left), hF.fdM, hF.galM, hF.LM,
    fun g hg i j => TwAsm2.small_lt hF.xlt hN0 ((hF.small g hg i j).2), hF.hinf, hF.upos,
    by rw [hF.del]; exact pow_pos (norm_pos_iff.2 hF.xne) _, hF.spanR, hF.spanR', hF.mu, hUnr, hF.k1, ?_⟩
  intro E₁ hE₁
  obtain ⟨E, D, rE, ϖ, b, c, N, N₀, dp, A, Λ, t, j, a₀, a₁, rt, ε, x₀, y₀, y₁, β, σ₀, Ks, yk, hE, hDF, hDL, ha,
    hR', hrE, hout, hW, hrad⟩ := galoisSetting_assembly hEX hGX hPX hOX hLX hAX hNX hCY hLk hTB hNS hLo hGd hP hInv hF E₁ hE₁
  refine ⟨E, D, rE, ϖ, b, c, N, N₀, dp, A, Λ, t, j, a₀, a₁, rt, ε, x₀, y₀, y₁, β, σ₀, Ks, yk, hE, hDF, hDL, ha,
    hR', hrE, hout, hW, hrad, ?_⟩
  intro h' K bad hh' hK hKc
  have hcm : CM D.F D.L := hW.ok.cm
  obtain ⟨q, ι, Q, hq, hQ⟩ := hFin l n₀ mC L' M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) u h δ E D rE ϖ b c N
    N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν' (AutomorphicCohomology.lz L' (n₀ * mC)) bad hW hcm hF.upos hF.hinf h' K hh' hK hKc
  refine ⟨q, ι, Q, hq, fun n => ⟨(hQ n).1, (hQ n).2.1, (hQ n).2.2.1, fun i =>
    ⟨((hQ n).2.2.2 i).2.2.2, ((hQ n).2.2.2 i).1, ((hQ n).2.2.2 i).2.1, ?_⟩⟩⟩
  exact TwAsm2.disc_conv hR' hF.LM (hh' (ι i)).1.1 ((hQ n).2.2.2 i).2.1.1 ((hQ n).2.2.2 i).2.2.1

end LiftChainLocalSteps
end FramedDeformation
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace FramedDeformation
namespace TwFMain

theorem pow_below {l : ℕ} [Fact l.Prime] {x : Ql l} (hx : ‖x‖ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, ‖x‖ ^ k ≤ r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  exact ⟨n, hn.le⟩

theorem pow_anti {l : ℕ} [Fact l.Prime] {x : Ql l} (hx : ‖x‖ < 1) {k k' : ℕ} (h : k ≤ k') :
    ‖x‖ ^ k' ≤ ‖x‖ ^ k :=
  pow_le_pow_of_le_one (norm_nonneg _) hx.le h

end TwFMain

theorem LiftChainLocalSteps.fieldsAndDepthConstants_of (hP : T.PathEx) (hO : T.OffFam) (hT : LinearPaths.Tower) (hF : PolarisedDeformation.K.Fl) : LiftChainLocalSteps.T.FieldsAndDepthConstants := by
  intro l _ n₀ mC L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z hPa hOP fY gY fZ hMu hρ hk1 hLoc
  obtain ⟨x, a₀, xne, xlt, near, hrest⟩ := hP l (n₀ * mC) False L B a R R' hPa
  obtain ⟨s, hs⟩ := PlacesAwayLemmas.two_pow xlt
  obtain ⟨k, hk⟩ := TwFMain.pow_below xlt (hρ _ (pow_pos (norm_pos_iff.2 xne) a₀))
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
    c₁, N₀, E₁, σ₀, Np, No, Eo, T, cc, ?_⟩
  exact
  { cb := by omega
    cN := by omega
    bN := by omega
    rad := (TwFMain.pow_anti xlt (by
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
    holds_at_field := hNp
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

end FramedDeformation

end
end
section

open NumberField

theorem FramedDeformation.LiftChainLocalSteps.unrFd_holds : FramedDeformation.LiftChainLocalSteps.T.UnrFd := fun L h => by
  obtain ⟨fd, -, cm⟩ := FramedDeformation.TwU1.cm_of h
  have nfL : NumberField L := CharactersWithLocalConditions.nf L
  exact ⟨nfL, cm, FramedDeformation.TwU2.unr_of fun P hP => h.1.unr P hP⟩

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField FramedDeformation.GreenbergWiles₄.CyclotomicNormalClosureAction

noncomputable section
namespace FramedDeformation.LiftChainLocalSteps.TwP2

theorem taylorWilesPrimesInjective_of (hE : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.EpsChar) (hL : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.LtEx) (hK : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.Kill)
    (hS : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.SelmerChebotarevTamePrimes) (hT : FramedDeformation.T.TameEx) : FramedDeformation.LiftChainLocalSteps.T.TaylorWilesPrimesInjective := by
  intro p N F L Λ ω _ _ _ a ε T c u k h e β σ₀ M K q₀ bad gs cm fM gM hLM haM fK hcomm hh hu hspan hσL hσc haσ hdiv
  classical
  obtain ⟨Lt, fLt, gLt, hMLt, hcLt, hxLt⟩ := hL p N F Λ ω a ε T c M gs fM gM haM
  have hp := gs.prime
  have hFL : Gal L ≤ Gal F := Gal_anti cm.le
  have hLMg : Gal M ≤ Gal L := Gal_anti hLM
  have hMLtg : Gal Lt ≤ Gal M := Gal_anti hMLt
  have hLF : ∀ γ ∈ Gal F, ∀ l ∈ Gal L, γ * l * γ⁻¹ ∈ Gal L := fun γ hγ l hl => by
    by_cases h1 : γ ∈ Gal L
    · exact mul_mem (mul_mem h1 hl) (inv_mem h1)
    · have h2 : γ * l ∉ Gal L := fun h3 => h1 (by simpa using mul_mem h3 (inv_mem hl))
      have h3 : γ⁻¹ ∉ Gal L := fun h4 => h1 (by simpa using inv_mem h4)
      exact cm.two _ (mul_mem hγ (hFL hl)) _ (inv_mem hγ) h2 h3
  have : (Gal Lt).FiniteIndex := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional Lt
  have : Finite (Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨q, ι, cl, hιcl, hq0⟩ : ∃ (q : ℕ) (ι : Fin q → Fin u) (cl : Fin q → Gal F ⧸ (Gal Lt).subgroupOf (Gal F)),
      (∀ i x, ∃ j, ι j = i ∧ cl j = x) ∧ q₀ ≤ q := by
    let eC := (Finite.equivFin (Gal F ⧸ (Gal Lt).subgroupOf (Gal F))).symm
    have hC : 0 < Nat.card (Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) := Nat.card_pos
    refine ⟨u * Nat.card (Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) * (q₀ + 1),
      fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1,
      fun j => eC (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2,
      fun i x => ⟨finProdFinEquiv (finProdFinEquiv (i, eC.symm x), 0), by simp, by simp⟩, ?_⟩
    have := Nat.mul_pos hu hC
    nlinarith
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Subgroup G, ∀ n g, g ∈ H n ↔ g ∈ Gal M ∧ g ∈ Gal (cyc (p ^ N)) ∧
      g ∈ Gal (cyc (p ^ (N + n + 2))) ∧ ∀ γ ∈ Gal F, γ * g * γ⁻¹ ∈ Gal (K n) :=
    ⟨fun n => GaloisCoreIntersection M (K n) (cyc (p ^ N)) (cyc (p ^ (N + n + 2))) F, fun _ _ => Iff.rfl⟩
  have hsel : ∀ n (j : Fin q), ∃ g' : Gal F, (g' : G) ∈ H n ∧
      ((∃ g : Gal F, (g : G) ∈ H n ∧ (g : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = cl j) →
        (g' : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = cl j) := by
    intro n j
    by_cases hx : ∃ g : Gal F, (g : G) ∈ H n ∧ (g : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = cl j
    · obtain ⟨g, h1, h2⟩ := hx; exact ⟨g, h1, fun _ => h2⟩
    · exact ⟨1, one_mem _, fun h => (hx h).elim⟩
  choose gsl hgsl using hsel
  have fc : ∀ m : ℕ, FiniteDimensional ℚ (cyc (p ^ m)) := fun m => AutomorphyLiftingStatement.fd_cyc (pow_pos hp.pos m)
  have hnf : ∀ n : ℕ, ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ GalOver ⊥ Nf ∧ Lt ≤ Nf ∧ K n ≤ Nf ∧
      L ⊔ cyc (p ^ (N + n + 2)) ≤ Nf := fun n => by
    have := fK n; have := fc (N + n + 2); have := cm.fd
    exact exists_nf ⊥ Lt (K n) (L ⊔ cyc (p ^ (N + n + 2))) bot_le
  choose Nf fNf gNf hNf1 hNf2 hNf3 using hnf
  have hrr : ∀ P : Ideal Zb, ∃ r : ℕ, P.IsMaximal → r.Prime ∧ (r : Zb) ∈ P := fun P => by
    by_cases hP : P.IsMaximal
    · obtain ⟨r, h1, h2⟩ := CharactersWithLocalConditions.exists_prime_under P; exact ⟨r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => (hP h).elim⟩
  choose rr hrr using hrr
  obtain ⟨B0, hB0, hpB0, hTB0, hbB0⟩ : ∃ B0 : Finset ℕ, (∀ r ∈ B0, r.Prime) ∧ p ∈ B0 ∧ (∀ P ∈ T, rr P ∈ B0) ∧
      ∀ p' ∈ bad, p'.Prime → p' ∈ B0 := by
    refine ⟨insert p (T.image rr) ∪ bad.filter Nat.Prime, fun r hr => ?_,
      Finset.mem_union_left _ (Finset.mem_insert_self _ _),
      fun P hP => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rr hP)),
      fun p' hp' hpr => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp', hpr⟩)⟩
    rcases Finset.mem_union.1 hr with hr | hr
    · rcases Finset.mem_insert.1 hr with rfl | hr
      · exact hp
      · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hr
        exact (hrr P' (gs.reps.1 P' hP')).1
    · exact (Finset.mem_filter.1 hr).2
  have hgF : ∀ n (j : Fin q), (gsl n j : G) ∈ Gal F := fun n j => (gsl n j).2
  have hhF : ∀ i, h i ∈ Gal F := fun i => hFL (hh i).1
  obtain ⟨tg, htgj, htgN1⟩ : ∃ tg : ℕ → ℕ → G, (∀ n (j : Fin q), tg n j = (gsl n j : G) * h (ι j)) ∧
      ∀ n m, tg n m ∈ Gal (L ⊔ cyc (p ^ (N + n + 2))) := by
    refine ⟨fun n m => if hm : m < q then (gsl n ⟨m, hm⟩ : G) * h (ι ⟨m, hm⟩) else 1,
      fun n j => by simp [j.2], fun n m => ?_⟩
    by_cases hm : m < q
    · simp only [dif_pos hm]
      obtain ⟨g1, -, g3, -⟩ := (hH n _).1 (hgsl n ⟨m, hm⟩).1
      exact mem_Gal_sup.2 ⟨mul_mem (hLMg g1) (hh _).1, mul_mem g3 ((hh _).2 _)⟩
    · simp only [dif_neg hm]; exact one_mem _
  have hpick : ∀ n (B : Finset ℕ) (g : G), ∃ (P : Ideal Zb) (φ τ : G), (∀ r ∈ B, r.Prime) → p ∈ B →
      g ∈ Gal (L ⊔ cyc (p ^ (N + n + 2))) → P.IsMaximal ∧ Off B P ∧
      Dec P ≤ Gal (L ⊔ cyc (p ^ (N + n + 2))) ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal (Nf n) ∧ TameGen p F P τ := by
    intro n B g
    by_cases hB : (∀ r ∈ B, r.Prime) ∧ p ∈ B ∧ g ∈ Gal (L ⊔ cyc (p ^ (N + n + 2)))
    · have := fc (N + n + 2); have := cm.fd
      obtain ⟨P, φ, τ, hh'⟩ := hS p F (L ⊔ cyc (p ^ (N + n + 2))) (Nf n) B g hp gs.tr inferInstance
        (fNf n) (gNf n) (cm.le.trans le_sup_left) (hNf3 n) hB.2.2 hB.1 hB.2.1 hT
      exact ⟨P, φ, τ, fun _ _ _ => hh'⟩
    · exact ⟨⊥, 1, 1, fun h1 h2 h3 => (hB ⟨h1, h2, h3⟩).elim⟩
  choose Pf φf τf hpf using hpick
  obtain ⟨Bs, hBs0, hBsS⟩ : ∃ Bs : ℕ → ℕ → Finset ℕ, (∀ n, Bs n 0 = B0) ∧
      ∀ n m, Bs n (m + 1) = insert (rr (Pf n (Bs n m) (tg n m))) (Bs n m) :=
    ⟨fun n m => Nat.rec (motive := fun _ => Finset ℕ) B0 (fun m B => insert (rr (Pf n B (tg n m))) B) m,
      fun _ => rfl, fun _ _ => rfl⟩
  have hgood : ∀ n m, (∀ r ∈ Bs n m, r.Prime) ∧ p ∈ Bs n m := by
    intro n m
    induction m with
    | zero => rw [hBs0]; exact ⟨hB0, hpB0⟩
    | succ m ih =>
      rw [hBsS]
      have := (hpf n (Bs n m) (tg n m) ih.1 ih.2 (htgN1 n m)).1
      refine ⟨fun r hr => ?_, Finset.mem_insert_of_mem ih.2⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact (hrr _ this).1
      · exact ih.1 r hr
  have hspec := fun n m => hpf n (Bs n m) (tg n m) (hgood n m).1 (hgood n m).2 (htgN1 n m)
  have hmono : ∀ n m m', m ≤ m' → Bs n m ⊆ Bs n m' := by
    intro n m m' hmm
    induction hmm with
    | refl => exact Finset.Subset.refl _
    | step _ ih => rw [hBsS]; exact ih.trans (Finset.subset_insert _ _)
  have hB0s : ∀ n m, B0 ⊆ Bs n m := fun n m => hBs0 n ▸ hmono n 0 m (Nat.zero_le _)
  refine ⟨q, ι, fun n => ⟨fun j => Pf n (Bs n j) (tg n j), fun j => φf n (Bs n j) (tg n j),
    fun j => τf n (Bs n j) (tg n j)⟩, hq0, fun n => ⟨?_, ⟨fun j => (hspec n j).1, ?_, ?_, ?_,
    fun j => (hspec n j).2.2.2.1, fun j => (hspec n j).2.2.2.2.2⟩, fun j => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro i j hij
    by_contra hne
    have key : ∀ i j : Fin q, (i : ℕ) < j → φf n (Bs n i) (tg n i) = φf n (Bs n j) (tg n j) → False :=
      fun i j hlt he => by
        have hr := hrr _ (hspec n i).1
        have hr2 := hrr _ (hspec n j).1
        have hmem : rr (Pf n (Bs n i) (tg n i)) ∈ Bs n j :=
          hmono n (i + 1) j hlt (by rw [hBsS]; exact Finset.mem_insert_self _ _)
        have hnot := (hspec n j).2.1 _ hmem hr.1
        exact TwP1.frob_ne (hspec n i).1 (hspec n j).1 hr.1 hr2.1 (fun h3 => hnot (by rw [h3]; exact hr2.2))
          hr.2 hr2.2 (hspec n i).2.2.2.1 (by rw [he]; exact (hspec n j).2.2.2.1)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  · intro j P' hP' hs
    have hm := hrr P' (gs.reps.1 P' hP')
    exact (hspec n j).2.1 (rr P') (hB0s n j (hTB0 P' hP')) hm.1 (same_nat hs hm.2)
  · intro i j hs
    by_contra hij
    have key : ∀ i j : Fin q, (i : ℕ) < j → Same F (Pf n (Bs n i) (tg n i)) (Pf n (Bs n j) (tg n j)) → False :=
      fun i j hlt hs => by
        have hr := hrr _ (hspec n i).1
        have hmem : rr (Pf n (Bs n i) (tg n i)) ∈ Bs n j :=
          hmono n (i + 1) j hlt (by rw [hBsS]; exact Finset.mem_insert_self _ _)
        exact (hspec n j).2.1 _ hmem hr.1 (same_nat hs hr.2)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact key i j hlt hs
    · exact key j i hlt hs.symm
  · intro j g hg
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 ((hspec n j).2.2.1 hg.1)
    exact Subgroup.mem_inf.2 ⟨h1, h2⟩
  · exact fun g hg => (mem_Gal_sup.1 ((hspec n j).2.2.1 hg)).1
  · have h1 : (φf n (Bs n j) (tg n j))⁻¹ * ((gsl n j : G) * h (ι j)) ∈ Gal (Nf n) := by
      have := (hspec n j).2.2.2.2.1; nth_rewrite 2 [htgj n j] at this; exact this
    have hr1 : _ ∈ Gal Lt := Gal_anti (hNf1 n) h1
    have hr2 : _ ∈ Gal (K n) := Gal_anti (hNf2 n) h1
    obtain ⟨g1, -, -, g4⟩ := (hH n _).1 (hgsl n j).1
    have e : (h (ι j))⁻¹ * φf n (Bs n j) (tg n j) = ((h (ι j))⁻¹ * (gsl n j : G) * (h (ι j))⁻¹⁻¹) *
        ((φf n (Bs n j) (tg n j))⁻¹ * ((gsl n j : G) * h (ι j)))⁻¹ := by group
    show (h (ι j))⁻¹ * φf n (Bs n j) (tg n j) ∈ Gal M ⊓ Gal (K n)
    rw [e]
    exact Subgroup.mem_inf.2 ⟨mul_mem (gM.2 _ (inv_mem (hhF _)) _ g1) (inv_mem (hMLtg hr1)),
      mul_mem (g4 _ (inv_mem (hhF _))) (inv_mem hr2)⟩
  · intro p' hp' hpr
    exact (hspec n j).2.1 p' (hB0s n j (hbB0 p' hp' hpr)) hpr
  · intro D _ _ _
    have hσF : σ₀ ∈ Gal F := hFL hσL
    have haσ' : a σ₀⁻¹ = 1 := by
      have := gs.hom σ₀ hσF σ₀⁻¹ (inv_mem hσF)
      rw [mul_inv_cancel, gs.one, haσ, one_mul] at this; exact this.symm
    refine ⟨fun m hm => ?_, fun x hx hvan => ?_⟩
    · have h1 := hm σ₀ hσF
      rw [twistedDualAction₂, haσ', Matrix.transpose_one, act_smul_one] at h1
      obtain ⟨t, ht⟩ := hdiv
      have h2 : β • m = 0 := by rw [ht, mul_comm, mul_smul, sub_smul, h1, one_smul, sub_self, smul_zero]
      rw [show (2 * β) ^ 3 = ((2 * β) ^ 2 * 2) * β by ring, mul_smul, h2, smul_zero]
    have hdm : ∀ g ∈ Gal F, ∀ g' ∈ Gal F, twistedDualAction₂ a ε (g * g') = twistedDualAction₂ a ε g * twistedDualAction₂ a ε g' := by
      intro g hg g' hg'
      simp only [twistedDualAction₂]
      rw [mul_inv_rev, gs.hom _ (inv_mem hg') _ (inv_mem hg), Matrix.transpose_mul,
        (hE p N F Λ ε hp gs.char gs.cyc g hg).2 g' hg', smul_mul_smul_comm]
    have hHd : ∀ g ∈ H n, twistedDualAction₂ a ε g = 1 := by
      intro g hg
      obtain ⟨g1, g2, -, -⟩ := (hH n g).1 hg
      have he : ε g = 1 := by
        have := gs.cyc g (hFL (hLMg g1)) 1 (fun ζ hζ => by rw [pow_one]; exact mem_Gal_cyc.1 g2 ζ hζ)
        rw [this, Nat.cast_one]
      simp only [twistedDualAction₂, he, haM _ (inv_mem g1), Matrix.transpose_one, one_smul]
    have hx0 : ∀ g : Gal F, (g : G) ∈ Gal Lt → x g = 0 := hxLt D x hx
    have hcoc := hx.1
    have hmulH : ∀ g g' : Gal F, (g : G) ∈ H n → x (g * g') = x g + x g' := fun g g' hg => by
      rw [hcoc, hHd _ hg, act_one]
    have hmul0 : ∀ g g' : Gal F, (g' : G) ∈ Gal Lt → x (g * g') = x g := fun g g' hg' => by
      rw [hcoc, hx0 _ hg']
      funext i; simp [act]
    refine hK F L Λ ω a ε u k e β σ₀ (H n) D x hcoc hdm hFL cm.two
      (fun g hg => hLMg ((hH n g).1 hg).1) ?_ hHd
      (fun γ hγ => (hE p N F Λ ε hp gs.char gs.cyc γ hγ).1) ?_ hspan hσL ?_ haσ' hdiv
    · intro γ hγ g hg
      obtain ⟨g1, g2, g3, g4⟩ := (hH n g).1 hg
      refine (hH n _).2 ⟨gM.2 γ hγ g g1, conj_mem_gal_cyclotomic₂ _ γ g g2, conj_mem_gal_cyclotomic₂ _ γ g g3, fun δ hδ => ?_⟩
      have := g4 (δ * γ) (mul_mem hδ hγ)
      convert this using 1; group
    · intro g hgH i b
      have key : ∀ (jj : Fin q) (φ' : Gal F), (φ' : G) = φf n (Bs n jj) (tg n jj) →
          x φ' = x (gsl n jj) + x ⟨h (ι jj), hhF _⟩ := by
        intro jj φ' hφ'
        have h1 : (φf n (Bs n jj) (tg n jj))⁻¹ * ((gsl n jj : G) * h (ι jj)) ∈ Gal (Nf n) := by
          have := (hspec n jj).2.2.2.2.1; nth_rewrite 2 [htgj n jj] at this; exact this
        have hr : (φf n (Bs n jj) (tg n jj))⁻¹ * ((gsl n jj : G) * h (ι jj)) ∈ Gal Lt :=
          Gal_anti (hNf1 n) h1
        let r : Gal F := ⟨_, mul_mem (inv_mem (φ'.2)) (mul_mem (hgF n jj) (hhF (ι jj)))⟩
        have e1 : φ' = gsl n jj * ⟨h (ι jj), hhF _⟩ * r⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, r, hφ']
          group
        have hr' : ((r⁻¹ : Gal F) : G) ∈ Gal Lt := inv_mem (by simpa [r, hφ'] using hr)
        rw [e1, hmul0 _ _ hr', hmulH _ _ (hgsl n jj).1]
      obtain ⟨j, hιj, hclj⟩ := hιcl i (g : Gal F ⧸ (Gal Lt).subgroupOf (Gal F))
      obtain ⟨j0, hιj0, hclj0⟩ := hιcl i ((1 : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F))
      have hc : ((gsl n j : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = g :=
        ((hgsl n j).2 ⟨g, hgH, hclj.symm⟩).trans hclj
      have hc0 : ((gsl n j0 : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = ((1 : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) :=
        ((hgsl n j0).2 ⟨1, one_mem _, hclj0.symm⟩).trans hclj0
      have hxg : x g = x (gsl n j) := by
        have hq := QuotientGroup.eq.1 hc
        rw [Subgroup.mem_subgroupOf] at hq
        have : g = gsl n j * ((gsl n j)⁻¹ * g) := by group
        rw [this, hmul0 _ _ hq]
      have hx00 : x (gsl n j0) = 0 := by
        have hq := QuotientGroup.eq.1 hc0
        rw [Subgroup.mem_subgroupOf] at hq
        exact hx0 _ (by simpa using inv_mem hq)
      have v1 := hvan j ⟨_, (hspec n j).2.2.2.1.1⟩ rfl b
      have v0 := hvan j0 ⟨_, (hspec n j0).2.2.2.1.1⟩ rfl b
      rw [key j _ rfl] at v1
      rw [key j0 _ rfl, hx00, zero_add] at v0
      simp only [hιj, hιj0, Pi.add_apply, smul_add, Finset.sum_add_distrib] at v1 v0
      rw [v0, add_zero] at v1
      rw [hxg]; exact v1
    · intro g hg
      refine (hH n _).2 ⟨hσc g hg, cyc_ab (pow_pos hp.pos _) _ _, cyc_ab (pow_pos hp.pos _) _ _,
        fun γ hγ => ?_⟩
      have := hcomm n (γ * σ₀ * γ⁻¹) (hLF γ hγ σ₀ hσL) (γ * g * γ⁻¹) (hLF γ hγ g hg)
      convert this using 1; group

end FramedDeformation.LiftChainLocalSteps.TwP2
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftChainLocalSteps

theorem taylorWilesDataForChain_of_injective (hTW : T.TaylorWilesPrimesInjective) : T.TaylorWilesDataForChain := by
  intro l _ n₀ mC L' M R' u h δ E D rt0 ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν' q₀ bad hD hcm hu _ h' K hh' hK hcomm
  have hhom : IsHom (Gal D.F) rt := hD.path.lift.gh.hom
  have h'L : ∀ i, h' i ∈ Gal D.L := fun i => by rw [hD.hL]; exact (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh' i).1).1
  have h'F : ∀ i, h' i ∈ Gal D.F := fun i => hD.LF _ (h'L i)
  have hF : ∀ i, h i ∈ Gal D.F := fun i => by
    have e : h i = h' i * ((h i)⁻¹ * h' i)⁻¹ := by group
    rw [e]; exact mul_mem (h'F i) (inv_mem (hD.MF _ (hh' i).2))
  have hrt : ∀ i, rt (h' i) = rt (h i) := fun i => by
    have e : h' i = h i * ((h i)⁻¹ * h' i) := by group
    rw [e]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (hF i) (hD.MF _ (hh' i).2) (hD.rtM _ (hh' i).2)
  have heW : ∀ i (b : Fin 1), eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b =
      eW D.pol (fun _ : Fin 1 => 1) rt (h i) b := fun i b => by unfold eW; rw [hrt]
  obtain ⟨q, ι, Q, hq0, hQ⟩ := hTW l N₀ D.F D.L Λ.R (Omg (n₀ * mC) D.pol) (adW D.pol rt) ε D.T D.c u 1 h'
    (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) β σ₀ M K q₀ bad hD.gset hcm hD.fdM hD.galM hD.LM
    (fun g hg => GlobalSetupCyclotomicLemmas.adjointMatrix_eq_one_of_eq_one _ _ _ (hD.rtM g hg) (hD.rtM _ (inv_mem hg))) hK
    (by rw [hD.hL]; exact hcomm) (fun i => ⟨h'L i, (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh' i).1).2⟩) hu
    (fun w => by simp only [heW]; exact hD.span w) hD.sig hD.comm hD.adS hD.epS
  have hφ : ∀ n i, (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M := fun n i =>
    (Subgroup.mem_inf.1 ((hQ n).2.2.1 i).2.1).1
  have hdk : ∀ n, DualKill D.F (adW D.pol rt) ε D.T (Q n)
      (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) ((2 * β) ^ 3) := fun n => by
    have e : (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) =
        fun i => (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) (ι i) := by
      funext i b
      have : rt ((Q n).φ i) = rt (h' (ι i)) := by
        have e2 : (Q n).φ i = h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i) := by group
        rw [e2]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (h'F _) (hD.MF _ (hφ n i)) (hD.rtM _ (hφ n i))
      simp only [eW, this]
    rw [e]; exact (hQ n).2.2.2
  refine ⟨q, ι, Q, hq0, fun n => ⟨(hQ n).1, (hQ n).2.1, hdk n, fun i => ⟨?_, ?_, ?_, ((hQ n).2.2.1 i).2.2⟩⟩⟩
  · rw [← hD.hL]; exact ((hQ n).2.2.1 i).1
  · exact ((hQ n).2.2.1 i).2.1
  · have hmM := (Subgroup.mem_inf.1 ((hQ n).2.2.1 i).2.1).1
    have hm : ((h (ι i))⁻¹ * h' (ι i)) * ((h' (ι i))⁻¹ * (Q n).φ i) ∈ Gal M :=
      mul_mem (hh' (ι i)).2 hmM
    have := hD.disc (ι i) _ hm
    rwa [show h (ι i) * ((h (ι i))⁻¹ * h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i)) = (Q n).φ i by group] at this

end LiftChainLocalSteps
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace LiftChainLocalSteps

theorem taylorWilesPrimesInjective_holds : T.TaylorWilesPrimesInjective :=
  TwP2.taylorWilesPrimesInjective_of GreenbergWiles₄.TaylorWilesSubstatementProofs.epsChar GreenbergWiles₄.ltEx_holds GreenbergWiles₄.kill_holds GreenbergWiles₄.TaylorWilesSubstatementProofs.sel FramedDeformation.tameEx_holds

theorem taylorWilesDataForChain_holds : T.TaylorWilesDataForChain := taylorWilesDataForChain_of_injective taylorWilesPrimesInjective_holds

end LiftChainLocalSteps
end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwG0
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem lift_pt (hE : FiniteDimensional ℚ_[l] E) {pol : Prop} {L F : Fld} {a : G → OE E} {r' : G → BlockMatrix₃ m (OE E)}
    {T : Finset (Ideal Zb)} {cc : InfinitePlace F → Gal F} {R₀ : CompleteNoetherianLocalAlgebra E} {ρ : FramedPlace F T → G → BlockMatrix₃ m R₀.R}
    (hR₀ : IsLoc pol L a r' (dgp F T cc) R₀ ρ)
    (hl' : ∀ v, IsContinuousLift pol L a r' (dgp F T cc v) (integersCompleteLocal E hE) r')
    {Rp : CompleteNoetherianLocalAlgebra E} {ρp : {P : T // (l : Zb) ∈ P.1} → G → BlockMatrix₃ m Rp.R}
    (hRp : IsLoc pol L a r' (fun P => AutomorphyLiftingStatement.loc L P.1.1) Rp ρp) (f : Rp.R →ₐ[OE E] R₀.R)
    (hf : ∀ P : {P : T // (l : Zb) ∈ P.1}, ∀ g ∈ AutomorphyLiftingStatement.loc L P.1.1, (ρp P g).map f = ρ (Sum.inl P.1) g)
    (hloc : ∀ P : T, AutomorphyLiftingStatement.loc L P.1 = dgp F T cc (Sum.inl P)) (z : OPt Rp) :
    ∃ y : OPt R₀, y.comp f = z ∧ ∀ v, (∀ P : T, v = Sum.inl P → (l : Zb) ∉ P.1) →
      ∀ g ∈ dgp F T cc v, (ρ v g).map y = r' g := by
  let z' : Rp.R →ₐ[OE E] (integersCompleteLocal E hE).R := z
  let σ : FramedPlace F T → G → BlockMatrix₃ m (integersCompleteLocal E hE).R := fun v =>
    Sum.elim (fun P => if hP : (l : Zb) ∈ P.1 then fun g => (ρp ⟨P, hP⟩ g).map z' else r') (fun _ => r') v
  have hσ : ∀ v, IsContinuousLift pol L a r' (dgp F T cc v) (integersCompleteLocal E hE) (σ v) := by
    rintro (P | w)
    · by_cases hP : (l : Zb) ∈ P.1
      · have e : σ (Sum.inl P) = fun g => (ρp ⟨P, hP⟩ g).map z' := by
          show (if hP' : (l : Zb) ∈ P.1 then (fun g => (ρp ⟨P, hP'⟩ g).map z') else r') = _
          exact dif_pos hP
        rw [e, ← hloc]; exact FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map (hRp.1 ⟨P, hP⟩) z'
      · have e : σ (Sum.inl P) = r' := by show (if hP' : (l : Zb) ∈ P.1 then (fun g => (ρp ⟨P, hP'⟩ g).map z') else r') = _; exact dif_neg hP
        rw [e]; exact hl' _
    · exact hl' _
  obtain ⟨y, hy, -⟩ := hR₀.2 _ σ hσ
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨_, -, hu⟩ := hRp.2 (integersCompleteLocal E hE) (fun i g => (ρp i g).map z')
      (fun i => FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map (hRp.1 i) z')
    have h1 := hu (y.comp f) (fun i g hg => by
      have hg' : g ∈ dgp F T cc (Sum.inl i.1) := hloc i.1 ▸ hg
      have e1 : (ρp i g).map (y.comp f) = (ρ (Sum.inl i.1) g).map y := by
        rw [← hf i g hg, Matrix.map_map]; rfl
      rw [e1, hy _ g hg']
      show (if hP' : (l : Zb) ∈ i.1.1 then (fun g => (ρp ⟨i.1, hP'⟩ g).map z') else r') g = _
      exact congrFun (dif_pos i.2) g)
    have h2 := hu z' (fun i g hg => rfl)
    exact h1.trans h2.symm
  · intro v hv g hg
    refine (hy v g hg).trans ?_
    rcases v with P | w
    · show (if hP' : (l : Zb) ∈ P.1 then (fun g => (ρp ⟨P, hP'⟩ g).map z') else r') g = _
      exact congrFun (dif_neg (hv P rfl)) g
    · rfl

end TwG0
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftChainLocalSteps

theorem globalDataPointsExist_holds : T.GlobalDataPointsExist := by
  intro l _ n₀ mC L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M u h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc E a' r r'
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

end LiftChainLocalSteps
end FramedDeformation

end
end
