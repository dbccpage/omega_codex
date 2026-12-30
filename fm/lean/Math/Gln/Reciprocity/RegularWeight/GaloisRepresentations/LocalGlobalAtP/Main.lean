import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.ParameterCentre
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.GeometricPieces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.RegularGeometric
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.FullCompatibilityAtP

theorem exists_off (l : ℕ) (hl0 : 0 < l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∉ P := by
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (l + 1)
  have : Fact q.Prime := ⟨qp⟩
  have : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hk : RingHom.ker (algebraMap ℤ Zb) ≤ Ideal.span {(q : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap ℤ Zb)).1 (RingHom.injective_int (algebraMap ℤ Zb))]
    exact bot_le
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)}) hk
  refine ⟨P, hP, fun c => ?_⟩
  have h1 : (l : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [← e, Ideal.mem_comap]
    simpa using c
  rw [Ideal.mem_span_singleton] at h1
  have hlq : l < q := by omega
  exact Nat.not_dvd_of_pos_of_lt hl0 hlq (by exact_mod_cast h1)

theorem piece (hL : SemistableCompatibility.Z.AllLoc) (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂) {l d : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.FC d)
    (σ : Rep d (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal) (j : Qb →+* Ql l) (hd : 0 < d) (hn : RegularReciprocity.Nice π'.k)
    (hra : π'.π.IsRegularAlgebraic) (hat : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π' l ι σ) (hj : PadicHodge.Ind j P)
    (hg : IsWeilDeligneGeneric (PadicHodge.localGaloisComap j (π'.pt P hP).k P) (PadicHodge.localPullbackRep j σ)) {c : ℝ}
    (hc : ∀ b ∈ π'.normalizedTwistParameter P hP, |b.2 - c| < 1 / 2) :
    ∃ V, SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP (π'.pt P hP) j ι σ V ∧ ∀ b ∈ V.par, |b.2 - c| < 1 / 2 := by
  obtain ⟨R, N, hW, htr⟩ := hS l d ι π' σ P hP j hd hn hra hat hj
  obtain ⟨V, hV⟩ := (hL l).ex d (π'.pt P hP) j ι σ R N hj hW
  have hpw : SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP (π'.pt P hP) j ι σ V := ⟨R, N, hW, hV⟩
  have hsup := (hL l).sup d (π'.pt P hP) j ι R N V (π'.normalizedTwistParameter P hP) hj hV htr
  have hu := (hL l).unl d (π'.pt P hP) j ι σ V hj hpw hg
  have e := RegularReciprocity.FullCompatibilityAwayFromP.eq_of_unlinked_of_cuspidalSupport_eq PhiModuleTheory.N.l10 (RegularReciprocity.FullCompatibilityAwayFromP.lawsLoc _) (RegularReciprocity.FullCompatibilityAwayFromP.segInj _)
    (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (RegularReciprocity.FullCompatibilityAwayFromP.lawsLoc _)) hsup hu (RegularReciprocity.FullCompatibilityAwayFromP.of_exponentsWithinHalf (RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds d π' P hP hd hra))
  exact ⟨V, hpw, e ▸ hc⟩

theorem clifford_decomposition_holds (k : RegularReciprocity.St.Kind) (h4 : RegularReciprocity.St.FontaineMazurIrreducible k) : RegularReciprocity.FullCompatibilityAwayFromP.CliffordDecompositionOverCM k :=
  RegularReciprocity.PureSummandDecomposition.cliffordDecompositionOverCM_of_L4 RegularReciprocity.basic RegularReciprocity.hodge RegularReciprocity.w0Laws RegularReciprocity.w0Calc RegularReciprocity.hPart
    (RegularReciprocity.World.brAut RegularReciprocity.W0 RegularReciprocity.basic RegularReciprocity.hodge RegularReciprocity.w0Laws RegularReciprocity.w0Calc)
    (RegularReciprocity.FullCompatibilityAwayFromP.attachedGivesMatchedMember_of_exUnit_infTw RegularReciprocity.BaseChangeMemberGaloisRep.exUnit RegularReciprocity.BaseChangeMemberGaloisRep.infTw RegularReciprocity.BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds) RegularReciprocity.SphericalLocalCompatibility.latSt k h4

theorem purity_of_weights_holds (k : RegularReciprocity.St.Kind) (h4 : RegularReciprocity.St.FontaineMazurIrreducible k) : RegularReciprocity.FullCompatibilityAwayFromP.AttachedWeightsPure k :=
  RegularReciprocity.FullCompatibilityAwayFromP.attachedWeightsPure_of_pureHodgeTateWeights RegularReciprocity.w0Skel.aut RegularReciprocity.w0Skel.irr RegularReciprocity.hPart RegularReciprocity.FullCompatibilityAwayFromP.attachedGivesMatchedMember_holds k h4 (RegularReciprocity.ReciprocityAssembly₂.purity h4)

theorem automorphy_of_pieces_holds (k : RegularReciprocity.St.Kind) (h4 : RegularReciprocity.St.FontaineMazurIrreducible k) : RegularReciprocity.FullCompatibilityAwayFromP.PiecesAutomorphicWithCentre k :=
  RegularReciprocity.FullCompatibilityAwayFromP.piecesAutomorphicWithCentre_of_L4 RegularReciprocity.w0Laws.down RegularReciprocity.RegularAlgebraicPatching.twistRegularAlgebraic_holds (RegularReciprocity.SphericalLocalCompatibility.attSt RegularReciprocity.RegularAlgebraicPatching.twAbsL) RegularReciprocity.w0Laws.ram
    RegularReciprocity.FullCompatibilityAwayFromP.centreU k h4

end SemistableCompatibility.FullCompatibilityAtP

open SemistableCompatibility.FullCompatibilityAtP in
theorem SemistableCompatibility.Z.fullpOf : SemistableCompatibility.Z.FullLocalGlobalOfGenericity := by
  intro hL h3 h4 hgeo hS hG l m _ ι π r P hP j hm hn hra hat hj
  have hlP : (l : Zb) ∈ P := RegularReciprocity.RamifiedCyclicExtension.ind_mem hj
  obtain ⟨P', hP', hl'⟩ := exists_off l (Fact.out : l.Prime).pos
  obtain ⟨μ, hreg⟩ := RegularReciprocity.FullCompatibilityAwayFromP.attachedSemisimpleRegularGeometric_holds .dR h3 hgeo l m ι π r P' hP' hm hn hra hat hl'
  have hpure := purity_of_weights_holds .dR h4 l m ι π r P' hP' hm hn hra hat hl' μ hreg
  obtain ⟨y', hle', hN, hNC, hmu, w, t, d, σ, μ', hsum, hi⟩ :=
    clifford_decomposition_holds .dR h4 l m ι π r P' hP' hm hn hra hat hl' μ hreg hpure
  let y : Pt := ptP y'.k y'.fd P hP
  have hle : (π.pt P hP).IsLocalExtension y := ⟨hle'.1, rfl⟩
  have hA : ∀ i, ∃ π'' : AutomorphicRepresentationsGL.FC (d i), π''.pt P hP = y ∧ π''.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π'' l ι (σ i) ∧
      ∀ b ∈ π''.normalizedTwistParameter P hP, |b.2 - (-(w : ℝ) / 2)| < 1 / 2 := fun i =>
    automorphy_of_pieces_holds .dR h4 l (d i) ι y P hP (σ i) (μ' i) w rfl (hi i).1 hN hNC (hi i).2.1 (hi i).2.2.1 (hi i).2.2.2.1
      (hi i).2.2.2.2.1 (hi i).2.2.2.2.2
  choose π' hπ' using hA
  have hk : ∀ i, (π' i).k = y.k := fun i => congrArg Pt.k (hπ' i).1
  have hgn : ∀ i, SemistableCompatibility.Z.GnP y.k P (σ i) := fun i => by
    by_cases h1 : d i = 1
    · exact (hL l).one (d i) y.k P (σ i) h1 y.fd
    · exact hG l (d i) y.k ι (μ' i) (σ i) P hNC hmu (by have := (hi i).1; omega) (hi i).2.1 (hi i).2.2.2.1
        (hi i).2.2.2.2.1 hP hlP
  have hVi : ∀ i, ∃ V, SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP y j ι (σ i) V ∧ ∀ b ∈ V.par, |b.2 - (-(w : ℝ) / 2)| < 1 / 2 := fun i => by
    have h := piece hL hS ι (π' i) (σ i) P hP j (hi i).1 (by rw [hk i]; exact hN) (hπ' i).2.1 (hπ' i).2.2.1 hj
      (by rw [(hπ' i).1]; exact hgn i j hj) (hπ' i).2.2.2
    rw [(hπ' i).1] at h
    exact h
  choose Vi hVi using hVi
  obtain ⟨R, N, hW, htr⟩ := hS l m ι π r P hP j hm hn hra hat hj
  obtain ⟨V, hV⟩ := (hL l).ex m (π.pt P hP) j ι r R N hj hW
  have hpw : SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP (π.pt P hP) j ι r V := ⟨R, N, hW, hV⟩
  obtain ⟨V', hpw', hres⟩ := (hL l).res m (π.pt P hP) y j ι r V hle hj hpw
  have hrep : IsRep (Gal y.k) r := RegularReciprocity.FullCompatibilityAwayFromP.isRep_mono hat.1.1 (Gal_anti hle.1)
  have hs := (hL l).sum m y j ι r t d σ V' Vi hj hrep (fun i => (hi i).2.1) hsum hpw' (fun i => (hVi i).1)
  have hE : RegularReciprocity.FullCompatibilityAwayFromP.ExponentsWithinHalf (l := WeilDeligneTheory.locOf (π.pt P hP)) V.par := ⟨-(w : ℝ) / 2, fun a ha => by
    obtain ⟨b, hb, e⟩ := hres a ha
    obtain ⟨i, c, hc, e'⟩ := hs b hb
    rw [← e, ← e']
    exact (hVi i).2 c hc⟩
  have hsup := (hL l).sup m (π.pt P hP) j ι R N V (π.normalizedTwistParameter P hP) hj hV htr
  exact ⟨V, hpw, RegularReciprocity.FullCompatibilityAwayFromP.eq_of_unlinked_of_cuspidalSupport_eq PhiModuleTheory.N.l10 (RegularReciprocity.FullCompatibilityAwayFromP.lawsLoc _) (RegularReciprocity.FullCompatibilityAwayFromP.segInj _)
    (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (RegularReciprocity.FullCompatibilityAwayFromP.lawsLoc _)) hsup (RegularReciprocity.FullCompatibilityAwayFromP.of_exponentsWithinHalf hE)
    (RegularReciprocity.FullCompatibilityAwayFromP.of_exponentsWithinHalf (RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds m π P hP hm hra))⟩

end
