import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStrong
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

namespace NormFunctor.NumericalInequalityLimitClosure
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem card_Omg_false_eq_two_mul_sq (m : ℕ) : Nat.card (FramedDeformation.Omg m False) = 2 * m ^ 2 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun x (h : False) => h.elim))]
  simp [Nat.card_eq_fintype_card]
  ring

theorem ineq {tp d q : ℕ} (hm : 0 < m) (hd : 0 < d) (ht : tp ≤ d * (m * (m - 1))) :
    tp + m ^ 2 * d + q + 1 ≤ q * 1 - (d * m - 1) + 2 * m ^ 2 * d := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : d * ((k + 1) * (k + 1 - 1)) + d * (k + 1) = (k + 1) ^ 2 * d := by
    simp only [Nat.add_sub_cancel]; ring
  have p : 1 ≤ d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
  have e2 : 2 * (k + 1) ^ 2 * d = (k + 1) ^ 2 * d + (k + 1) ^ 2 * d := by ring
  omega

theorem limitClosureCondition_false_change {𝒯 : TorsionLocalCondition l (Fin m ⊕ Fin m)} {C : BlockLocalCondition l m} {F L : Fld} {a a' : G → Ql l}
    (h : LimitClosureCondition 𝒯 C False F L a) : LimitClosureCondition 𝒯 C False F L a' :=
  fun P E' σ h1 h2 h3 h4 hg hc hK => h P E' σ h1 h2 h3 h4 ⟨hg.hom, hg.one, hg.ev, hg.od, fun f => f.elim⟩ hc hK

end NormFunctor.NumericalInequalityLimitClosure

namespace NormFunctor.C
open NormFunctor.NumericalInequalityLimitClosure

theorem pOneCM (hG : FramedDeformation.T.StrongGlobalData) (h1 : NormFunctor.C.CoreF) (h2 : NormFunctor.C.LatEx) (h3 : NormFunctor.C.PsiEx) (h4 : WeightedShifting.TraceEqOfEqOffCharacterKernel) :
    NormFunctor.C.POneC := by
  intro l _ m ι L B a r r' R R' C₀ 𝒯 tp Y Z E₀ Φ hP hOff hExt hExt' hRep hInv hAt htp hY hYg hZ hE₀ hE₀L hTrT
    hExistsGaloisClosureFrobenius hSeed
  obtain ⟨L', M, u, h, δ, hTwr, hFd, hDisj, hloc, hM, hMg, hML, hM1, hh, hδ, hsp, hsp', hrest⟩ :=
    hG l m False L B a r r' C₀ tp Y Z hP hOff hInv hAt hY hYg hZ
  have : NumberField L' := PolarisedDeformation.hu.nf hFd
  have : IsCMField L' := LocallySymmetricDeRham.HeckeIwahoriComparison.cm_of hFd.1
  have : FiniteDimensional ℚ (kp L') := PolarisedDeformation.hu.fd_le hFd.1.le
  have : NumberField (kp L') := @NumberField.mk _ _ inferInstance inferInstance
  have hLL : Gal L' ≤ Gal L := Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr)
  have hLk : Gal L' ≤ Gal (kp L') := Gal_anti hFd.1.le
  have hHL : ∀ g ∈ CyclotomicTowerGroup l L', g ∈ Gal L' := fun g hg => (Subgroup.mem_inf.1 hg).1
  have hsR : Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L') = ⊤ := by
    rw [← hsp]; congr 1
    exact Set.image_congr fun g hg => (hExt g (hLL (hHL g hg))).symm
  have hsR' : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L') = ⊤ := by
    rw [← hsp']; congr 1
    exact Set.image_congr fun g hg => (hExt' g (hLL (hHL g hg))).symm
  obtain ⟨wt, π', J, S, hSA, hOS, hDS, hΦ⟩ := hSeed L' hTwr hFd hsR' hDisj hloc
  obtain ⟨E₂, h', Kn, c₀, hE₂, hh', hKn, hKc, hDrest⟩ := hDS M u h δ hM hMg hML
    (fun g hg i j => by
      have := hM1 g hg (Sum.inl i) (Sum.inl j)
      rw [← hExt' g (hLL (Gal_anti hML hg))]
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using this) hh hδ
  obtain ⟨c₁, hc₁⟩ := h3 h4 L' m l ι hP.pos E₀ hE₀ (hE₀L.trans (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr))
  obtain ⟨L₁, hPsi⟩ := hc₁ (max c₀ c₁) (le_max_right _ _)
  obtain ⟨V, _, _, ρC, E₁, hWt, hE₁, hLat⟩ := h2 L' m l ι hP.pos wt (fun τ => (hSA.wt τ).1)
  obtain ⟨E, D, r₀, le_preimage_slice_box, polarization_condition, hF, hL, hOk, ha, hAR', hAR, hOut, hV, hfin⟩ := hrest (E₁ ⊔ E₂) inferInstance
  obtain ⟨q, ιq, Q, hQ, hAut⟩ := hfin h' Kn hh' hKn hKc
  have hE : FiniteDimensional ℚ_[l] E := hOk.fd
  obtain ⟨d, W, hLatW⟩ := hLat E (le_sup_left.trans le_preimage_slice_box) hE J hSA.good.lev
  have hblk : ∀ g ∈ Gal L', (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val ∧
      (r₀ g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val := fun g hg =>
    ⟨(congrArg Matrix.toBlocks₁₁ (hAR' g (hLk hg))).trans (hExt' g (hLL hg)),
      (congrArg Matrix.toBlocks₁₁ (hAR g (hLk hg))).trans (hExt g (hLL hg))⟩
  have hint : ∀ g ∈ Gal L', ∀ i j, (gen R' g).val i j ∈ OE E := fun g hg i j => by
    rw [← (hblk g hg).1]; exact (D.R' g (Sum.inl i) (Sum.inl j)).2
  have hOutS : ∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L') D.T P ↔ w ∉ S) := fun w P hw => by
    rw [← hF]; exact (hOut P hw.1).trans (hOS w P hw)
  have hφ : ∀ n i, (Q n).φ i ∈ Gal L' := fun n i => by
    have := ((hQ n).1.max i)
    have hfr := (hQ n).1.frob i
    rw [hF] at hfr
    exact ((hQ n).2 i).1 (CharactersWithLocalConditions.frob_Dec hfr)
  have hdis : ∀ n i, δ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖ := fun n i => by
    rw [← hExt' _ (hLL (hφ n i))]; exact ((hQ n).2 i).2.2
  obtain ⟨π, hπW, hπJ, hAtt⟩ := h1 L' m l ι E D r₀ R R' 𝒯 C₀ wt π' J S E₀ L₁ (max c₀ c₁) d q V ρC W Q δ hFd hOk
    (by rw [polarization_condition]; exact not_false) hL hF hblk (PolarisedDeformation.hu.isRep_mono hLL hRep) hsR hsR' hTrT
    (by rw [hF, hL]; exact limitClosureCondition_false_change (hExistsGaloisClosureFrobenius L' hTwr hFd))
    (by rw [hL]; exact hV) hSA hOutS hPsi hWt hLatW hδ (fun n => ⟨(hQ n).1, hdis n⟩)
    (fun θ' hθ' => by
      obtain ⟨s, N₁, cg, ε', Kf, hε', hD2⟩ := hDrest (max c₀ c₁) (le_max_left _ _) E (le_sup_right.trans le_preimage_slice_box) hE hint
        V ρC d W θ' D.T q ιq hWt hLatW hθ' hOutS
      refine ⟨s, N₁, cg, ε', Kf, hε', fun n b Y hb hTw => hD2 n b (Q n) Y hb ?_ ?_ hTw⟩
      · have := (hQ n).1; rw [hF, hL] at this; exact this
      · exact fun i => ⟨((hQ n).2 i).1, ((hQ n).2 i).2.1, hdis n i⟩)
    (fun U Dn B₀ η X z₀ hAI => by
      refine (hAut U Dn B₀ η X z₀ _ hAI).2 ?_
      have hd : 0 < Module.finrank ℚ (kp L') := Module.finrank_pos
      have key := ineq (tp := tp L') (q := q) hP.pos hd (htp L' hTwr hFd)
      rw [card_Omg_false_eq_two_mul_sq, AutomorphicCohomology.lz, ← LocallySymmetricDeRham.HeckeIwahoriComparison.rank_of hFd.1]
      simpa [FramedDeformation.omR, mul_comm] using key)
  exact ⟨L', inferInstance, π, hTwr, hFd, hDisj, hAtt, hΦ π hπW hπJ⟩

end NormFunctor.C
