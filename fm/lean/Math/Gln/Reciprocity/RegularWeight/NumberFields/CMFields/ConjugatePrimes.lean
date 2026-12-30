import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.GaloisBlock
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.HeckeData
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open scoped Classical Pointwise

noncomputable section
namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation.ConjugatePlacePrimes

variable {F L : Fld} [NumberField L] [IsCMField L]

theorem isConjugation_of_isComplexConj (hcm : PolarisedDeformation.CM F L) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : ModularityOverCMFields.InducesComplexConjugation L c :=
  ⟨(AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.complexConj_mem_gal_of_totallyReal₃ (DworkFamily.BrauerDescentConjugateFields.totallyReal_maximalRealSubfield L) hc).1, hcm.cx c hc⟩

theorem liesOver_conjPlace_complexConj_smul (hcm : PolarisedDeformation.CM F L) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) :
    TameTaylorWilesSystems.Ov (UnitaryLift.cP w) (c • P) :=
  LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace o (isConjugation_of_isComplexConj hcm hc)

theorem same_of_liesOver_conjPlace (hcm : PolarisedDeformation.CM F L) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {w : TameTaylorWilesSystems.Pl L} {P P0 : Ideal Zb}
    (h0 : TameTaylorWilesSystems.Ov w P0) (h : TameTaylorWilesSystems.Ov (UnitaryLift.cP w) P) : Same F P0 P := by
  have h1 := liesOver_conjPlace_complexConj_smul hcm hc h0
  have := h.1.isPrime; have := h1.1.isPrime
  obtain ⟨σ, hσ, e⟩ := trans_primes L (c • P0) P (h1.2.trans h.2.symm)
  refine ⟨σ * c, (Gal F).mul_mem (Gal_anti hcm.le hσ) (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.complexConj_mem_gal_of_totallyReal₃ hcm.tr hc).1, ?_⟩
  rw [e, mul_smul]

theorem out_of_liesOver_conjPlace (hcm : PolarisedDeformation.CM F L) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {T : Finset (Ideal Zb)} {w : TameTaylorWilesSystems.Pl L} {P P0 : Ideal Zb}
    (h0 : TameTaylorWilesSystems.Ov w P0) (h : TameTaylorWilesSystems.Ov (UnitaryLift.cP w) P) (hO : GreenbergWilesCohomology.Out F T P0) : GreenbergWilesCohomology.Out F T P :=
  fun P' hP' hs => hO P' hP' (hs.trans (same_of_liesOver_conjPlace hcm hc h0 h).symm)

end ReciprocityAssembly.A.BlockRestrictionDetPerturbation.ConjugatePlacePrimes
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical Pointwise

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.BlockSequenceApproximation
open ReciprocityAssembly.A.PatchedPointBlock
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L]

theorem blk_apply (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (a : ℕ → G) (i j : Fin Rank.r) :
    blk Z ψ hr a i j = ψ (Z.r a (Sum.inl (finCongr hr i)) (Sum.inl (finCongr hr j))) := by
  simp [blk, Matrix.reindex_apply, Matrix.toBlocks₁₁]

theorem seq_of [IsCMField D.L] (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m)
    (S : Finset (AdelicSymplecticBasics.Pl D.L)) (wq : ℕ → Fin q → AdelicSymplecticBasics.Pl D.L) (c : G) (hD : D.Ok) (hZ : Z.A U) (hc : AutomorphicRepresentationsGL.IsCx c)
    (hov : ∀ n i, TameTaylorWilesSystems.Ov (wq n i) ((Q n).P i))
    (hplacePrimeCompat : ∀ n (w : AdelicSymplecticBasics.Pl D.L) (P : Ideal Zb), w ∉ S → (∀ i, w ≠ wq n i ∧ w ≠ UnitaryLift.cP (wq n i)) → TameTaylorWilesSystems.Ov w P →
      P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ ∀ i, ¬ Same D.F ((Q n).P i) P)
    (hfin : ∃ E' : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ i j, ψ (Z.r a i j) ∈ LocalLiftingRing.OE E')
    (hint : ∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l),
      (∀ᶠ n in (U : Filter ℕ),
        (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal D.L, ∀ h ∈ Gal D.L ⊓ Gal M,
          FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
        (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal D.L,
          ∀ h ∈ Ine P ⊓ Gal D.L, FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
        ∀ i, ∀ g ∈ Gal D.L, ∀ h ∈ Ine (c • (Q n).P i) ⊓ Gal D.L,
          FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) -
        Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ) : Matrix _ _ (Ql l))) :
    IsInternalSequenceRep D.L U (fun n => {w | w ∈ S ∨ ∃ i, w = wq n i}) (ReciprocityAssembly.A.rhoP Z ψ hr) where
  mul a b ha hb := pointRep_mul hD Z hZ ψ hr ha hb
  fin := by
    obtain ⟨E', hE', hv⟩ := hfin
    refine ⟨E', hE', fun a ha i j => ?_⟩
    rw [pointRep_val_eq_block hD Z hZ ψ hr ha, blk_apply]
    exact hv a ha _ _
  int K := by
    obtain ⟨ρ, hev, hap⟩ := hint K
    obtain ⟨ρ0, -, hap0⟩ := hint 0
    have happ : ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ),
        FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (ReciprocityAssembly.A.rhoP Z ψ hr a).val : Matrix _ _ (Ql l)) := fun a ha => by
      filter_upwards [hap a ha] with n hn
      rw [pointRep_val_eq_block hD Z hZ ψ hr ha]
      exact hn
    have hint1 : ∀ a, IsSequenceInSubgroup (Gal D.L) a → IntegralMatrixNorm.HasEntriesNormLeOne (ReciprocityAssembly.A.rhoP Z ψ hr a).val := fun a ha => by
      refine IntegralConjugationApproximation.int_of_app (L := D.L) (U := U) (ρ := ρ0) ?_
      filter_upwards [hap0 a ha] with n hn
      rw [pointRep_val_eq_block hD Z hZ ψ hr ha]
      exact hn
    have hcj := IntegralConjugationApproximation.conj_ev (L := D.L) (fun a b ha hb => pointRep_mul hD Z hZ ψ hr ha hb) hint1 happ
      (fun n => {h | ∃ i, h ∈ Ine (c • (Q n).P i) ⊓ Gal D.L}) (fun n h ⟨i, hh⟩ => hh.2)
      (by
        filter_upwards [hev] with n hn
        rintro g hg h ⟨i, hh⟩
        exact hn.2.2 i g hg h hh)
    refine ⟨ρ, ?_, happ⟩
    filter_upwards [hev, hcj] with n hn hc2
    refine ⟨hn.1, fun w P hw hP g hg h hh => ?_⟩
    have hw' : w ∉ S ∧ ∀ i, w ≠ wq n i := by
      simp only [not_or, not_exists] at hw
      exact ⟨hw.1, fun i e => hw.2 i e⟩
    by_cases e : ∃ i, w = UnitaryLift.cP (wq n i)
    · obtain ⟨i, rfl⟩ := e
      have h1 := ReciprocityAssembly.A.BlockRestrictionDetPerturbation.ConjugatePlacePrimes.liesOver_conjPlace_complexConj_smul hD.cm hc (hov n i)
      have := hP.1.isPrime
      have := h1.1.isPrime
      obtain ⟨σ, hσ, eP⟩ := trans_primes D.L (c • (Q n).P i) P (h1.2.trans hP.2.symm)
      have h0 : σ⁻¹ * h * σ ∈ Ine (c • (Q n).P i) := by
        have hh1 := hh.1
        rw [eP] at hh1
        exact mem_Ine_smul.1 hh1
      have h0L : σ⁻¹ * h * σ ∈ Gal D.L := (Gal D.L).mul_mem ((Gal D.L).mul_mem ((Gal D.L).inv_mem hσ) hh.2) hσ
      have hs := hc2 g hg σ hσ (σ⁻¹ * h * σ) ⟨i, h0, h0L⟩
      have e' : σ * (σ⁻¹ * h * σ) * σ⁻¹ = h := by group
      rw [e'] at hs
      exact hs
    · push Not at e
      obtain ⟨h1, h2, h3⟩ := hplacePrimeCompat n w P hw'.1 (fun i => ⟨hw'.2 i, e i⟩) hP
      exact hn.2.1 P h1 h2 h3 g hg h hh

end ReciprocityAssembly.A.BlockSequenceApproximation
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.FrobeniusSequence
open ReciprocityAssembly.A.PatchedPointBlock ReciprocityAssembly.A.PatchedBlockUnramified
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] [IsCMField D.L]

theorem frob_seq (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (hD : D.Ok)
    (hZ : Z.A U) (hint : ∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l),
      (∀ᶠ n in (U : Filter ℕ),
        (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal D.L, ∀ h ∈ Gal D.L ⊓ Gal M,
          FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
        ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal D.L,
          ∀ h ∈ Ine P ⊓ Gal D.L, FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) -
        Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ) : Matrix _ _ (Ql l)))
    (S : Finset (AdelicSymplecticBasics.Pl D.L)) (wq : ℕ → Fin q → AdelicSymplecticBasics.Pl D.L)
    (hplacePrimeCompat : ∀ n (w : AdelicSymplecticBasics.Pl D.L) (P : Ideal Zb), w ∉ S → (∀ i, w ≠ wq n i ∧ w ≠ UnitaryLift.cP (wq n i)) → TameTaylorWilesSystems.Ov w P →
      P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ ∀ i, ¬ Same D.F ((Q n).P i) P)
    {w : ℕ → AdelicSymplecticBasics.Pl D.L} (hw : ∀ n, w n ∉ S ∧ ∀ i, w n ≠ wq n i ∧ w n ≠ UnitaryLift.cP (wq n i)) {φ φ0 : ℕ → G}
    (hφ : ∀ n, FrAt (w n) (φ n)) (hφ0 : ∀ n, FrAt (w n) (φ0 n)) :
    Classicality.eig (ReciprocityAssembly.A.rhoP Z ψ hr fun n => (φ n)⁻¹).val = Classicality.eig (ReciprocityAssembly.A.rhoP Z ψ hr fun n => (φ0 n)⁻¹).val := by
  choose P hPo hPf using hφ
  choose P0 hP0o hP0f using hφ0
  have hd := fun n => hplacePrimeCompat n (w n) (P0 n) (hw n).1 (hw n).2 (hP0o n)
  have hfr := fun n => ReciprocityAssembly.A.BlockRestrictionDetPerturbation.frobRel_holds D.L (P0 n) (P n) (φ0 n) (φ n) (hP0o n).1 (hPo n).1
    (by rw [(hP0o n).2, (hPo n).2]) (hP0f n) (hPf n)
  choose g hg h hh hrel using hfr
  have hg' : IsSequenceInSubgroup (Gal D.L) g := hg
  have ha : IsSequenceInSubgroup (Gal D.L) (fun n => (φ0 n)⁻¹) := fun n => (Gal D.L).inv_mem (hP0f n).1
  have hh' : ∀ n, h⁻¹ n ∈ Ine (P0 n) ⊓ Gal D.L := fun n => (Ine (P0 n) ⊓ Gal D.L).inv_mem (hh n)
  have hi : IsSequenceInSubgroup (Gal D.L) h⁻¹ := fun n => (hh' n).2
  have hinv : (fun n => (φ n)⁻¹) = g * ((fun n => (φ0 n)⁻¹) * h⁻¹) * g⁻¹ := by
    funext n
    simp only [Pi.mul_apply, Pi.inv_apply, hrel n]
    group
  have hu := unr_eq U Q Z ψ hr hD hZ hint ha hd hh'
  have hai : IsSequenceInSubgroup (Gal D.L) ((fun n => (φ0 n)⁻¹) * h⁻¹) := sequence_mul_mem_subgroup₂ ha hi
  rw [hinv, pointRep_mul hD Z hZ ψ hr (sequence_mul_mem_subgroup₂ hg' hai) (sequence_inv_mem_subgroup₂ hg'), pointRep_mul hD Z hZ ψ hr hg' hai, hu,
    pointRep_inv hD Z hZ ψ hr hg']
  unfold Classicality.eig
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem chi_seq (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (hD : D.Ok) (S : Finset (AdelicSymplecticBasics.Pl D.L))
    (wq : ℕ → Fin q → AdelicSymplecticBasics.Pl D.L)
    (hplacePrimeCompat : ∀ n (w : AdelicSymplecticBasics.Pl D.L) (P : Ideal Zb), w ∉ S → (∀ i, w ≠ wq n i ∧ w ≠ UnitaryLift.cP (wq n i)) → TameTaylorWilesSystems.Ov w P →
      P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ ∀ i, ¬ Same D.F ((Q n).P i) P)
    (χ : G → (Ol l)ˣ) (χU : (ℕ → G) → (Ql l)ˣ)
    (hchi : ∀ (w : AdelicSymplecticBasics.Pl D.L) φ, w ∉ UnitaryTraceFormula.ovP D.L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    (hchU : ∀ γ, IsGaloisSequence D.L γ → Tendsto (fun n => (((χ (γ n) : (Ol l)ˣ) : Ol l) : Ql l)) (U : Filter ℕ) (nhds (χU γ : Ql l)))
    {w : ℕ → AdelicSymplecticBasics.Pl D.L} (hw : ∀ n, w n ∉ S ∧ ∀ i, w n ≠ wq n i ∧ w n ≠ UnitaryLift.cP (wq n i)) {φ φ0 : ℕ → G}
    (hφ : ∀ n, FrAt (w n) (φ n)) (hφ0 : ∀ n, FrAt (w n) (φ0 n)) :
    (χU (fun n => (φ n)⁻¹) : Ql l) = χU (fun n => (φ0 n)⁻¹) := by
  have hnl : ∀ n, w n ∉ UnitaryTraceFormula.ovP D.L l := by
    intro n hm
    obtain ⟨P0, hP0o, -⟩ := hφ0 n
    obtain ⟨h1, h2, -⟩ := hplacePrimeCompat n (w n) P0 (hw n).1 (hw n).2 hP0o
    apply hD.ell P0 h1 h2
    have : ((l : 𝓞 D.L)) ∈ P0.under (𝓞 D.L) := by rw [hP0o.2]; exact hm
    simpa [Ideal.under] using this
  have e : (fun n => (((χ ((φ n)⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) =
      fun n => (((χ ((φ0 n)⁻¹) : (Ol l)ˣ) : Ol l) : Ql l) := by
    funext n
    rw [hchi _ _ (hnl n) (hφ n), hchi _ _ (hnl n) (hφ0 n)]
  have t1 := hchU (fun n => (φ n)⁻¹) (fun n => (Gal D.L).inv_mem (hφ n).choose_spec.2.1)
  have t2 := hchU (fun n => (φ0 n)⁻¹) (fun n => (Gal D.L).inv_mem (hφ0 n).choose_spec.2.1)
  have t1' : Tendsto (fun n => (((χ ((φ0 n)⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) (U : Filter ℕ)
      (nhds (χU (fun n => (φ n)⁻¹) : Ql l)) := by
    rw [← e]
    exact t1
  exact tendsto_nhds_unique t1' t2

end ReciprocityAssembly.A.FrobeniusSequence
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.DeterminantSequence
open ReciprocityAssembly.A.PatchedPointBlock ReciprocityAssembly.A.PatchedBlockUnramified
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L]

theorem det_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Ql l)) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine ReciprocityAssembly.A.BlockRestrictionDetPerturbation.UltrametricDetPerturbation.sum_le _ _ 1 zero_le_one fun σ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hp

theorem ent_le (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (hD : D.Ok) (hZ : Z.A U) (ε : ℝ)
    (e1 : ε < 1) (hcl : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε) {a : ℕ → G} (ha : IsSequenceInSubgroup (Gal D.L) a) (x y : Fin Rank.r) :
    ‖(ReciprocityAssembly.A.rhoP Z ψ hr a).val x y‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := ReciprocityAssembly.A.BlockRestrictionDetPerturbation.limEx_holds l E hD.fd U
    (fun n => D.R' (a n) (Sum.inl ((finCongr hr.symm).symm x)) (Sum.inl ((finCongr hr.symm).symm y)))
  have h1 := hcl a (seq_mem_gal_base_of_mem_gal hD ha) _ _ s hs
  rw [pointRep_val_eq_block hD Z hZ ψ hr ha]
  unfold blk
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply] at h1 ⊢
  exact ReciprocityAssembly.A.BlockRestrictionDetPerturbation.UltrametricDetPerturbation.norm_b_le e1 (LocalLiftingRing.nle s) h1

theorem det_seq (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (hD : D.Ok)
    (hZ : Z.A U) (ε : ℝ) (e0 : 0 ≤ ε) (e1 : ε < 1) (hcl : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T) (wq : ℕ → Fin q → AdelicSymplecticBasics.Pl D.L)
    (hov : ∀ n i, TameTaylorWilesSystems.Ov (wq n i) ((Q n).P i)) (i : Fin q) {φ : ℕ → G} (hφ : ∀ n, FrAt (wq n i) (φ n)) :
    ‖(ReciprocityAssembly.A.rhoP Z ψ hr fun n => (φ n)⁻¹).val.det - (ReciprocityAssembly.A.rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det‖ < 1 := by
  haveI : FiniteDimensional ℚ D.L := hD.cm.fd
  haveI : FiniteDimensional ℚ D.F := Module.Finite.of_injective (IntermediateField.inclusion hD.cm.le).toLinearMap
    (IntermediateField.inclusion hD.cm.le).injective
  have hQf : ∀ n, IsFrob D.L ((Q n).P i) ((Q n).φ i) := fun n => by
    haveI := (hQ n).max i
    exact PolarisedDeformation.hi.frob_up hD.cm.le (((hQ n).split i).trans inf_le_left) ((hQ n).frob i)
  choose P hPo hPf using hφ
  have hfr := fun n => ReciprocityAssembly.A.BlockRestrictionDetPerturbation.frobRel_holds D.L ((Q n).P i) (P n) ((Q n).φ i) (φ n) ((hQ n).max i) (hPo n).1
    (by rw [(hov n i).2, (hPo n).2]) (hQf n) (hPf n)
  choose g hg h hh hrel using hfr
  have ha : IsSequenceInSubgroup (Gal D.L) (fun n => ((Q n).φ i)⁻¹) := fun n => (Gal D.L).inv_mem (hQf n).1
  have hg' : IsSequenceInSubgroup (Gal D.L) g := hg
  have hi : IsSequenceInSubgroup (Gal D.L) h⁻¹ := fun n => (Gal D.L).inv_mem (hh n).2
  have hinv : (fun n => (φ n)⁻¹) = g * ((fun n => ((Q n).φ i)⁻¹) * h⁻¹) * g⁻¹ := by
    funext n
    simp only [Pi.mul_apply, Pi.inv_apply, hrel n]
    group
  have hai := sequence_mul_mem_subgroup₂ ha hi
  rw [hinv, pointRep_mul hD Z hZ ψ hr (sequence_mul_mem_subgroup₂ hg' hai) (sequence_inv_mem_subgroup₂ hg'), pointRep_mul hD Z hZ ψ hr hg' hai,
    pointRep_inv hD Z hZ ψ hr hg', Units.val_mul, Units.val_mul, Matrix.det_units_conj, pointRep_mul hD Z hZ ψ hr ha hi,
    Units.val_mul, Matrix.det_mul]
  have hunr : ∀ n, D.R' (h⁻¹ n) = 1 := fun n =>
    hD.unr ((Q n).P i) ((hQ n).max i) ((hQ n).out i) (fun j => j.elim0) _
      ⟨(Ine ((Q n).P i)).inv_mem (hh n).1, galLe hD ((Gal D.L).inv_mem (hh n).2)⟩
  have hc1 : ∀ x y : Fin Rank.r, ‖(ReciprocityAssembly.A.rhoP Z ψ hr h⁻¹).val x y - (1 : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l)) x y‖ ≤ ε := by
    intro x y
    have hl : IsUltrafilterLimit U (fun n => D.R' (h⁻¹ n) (Sum.inl ((finCongr hr.symm).symm x)) (Sum.inl ((finCongr hr.symm).symm y)))
        ((1 : BlockMatrix₃ m (OE E)) (Sum.inl ((finCongr hr.symm).symm x)) (Sum.inl ((finCongr hr.symm).symm y))) := by
      unfold IsUltrafilterLimit
      simp only [hunr]
      exact tendsto_const_nhds
    have h1 := hcl h⁻¹ (seq_mem_gal_base_of_mem_gal hD hi) _ _ _ hl
    have key : (((1 : BlockMatrix₃ m (OE E)) (Sum.inl ((finCongr hr.symm).symm x)) (Sum.inl ((finCongr hr.symm).symm y)) : OE E) : Ql l)
        = (1 : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l)) x y := by
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne (by simpa using hxy)]
        simp
    rw [← key, pointRep_val_eq_block hD Z hZ ψ hr hi]
    unfold blk
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply] at h1 ⊢
    exact h1
  have hd1 := ReciprocityAssembly.A.BlockRestrictionDetPerturbation.detClose_holds l (Fin Rank.r) 1 (ReciprocityAssembly.A.rhoP Z ψ hr h⁻¹).val ε e0 e1
    (fun x y => by by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]) hc1
  rw [Matrix.det_one] at hd1
  have hda := det_le_one _ (ent_le U Z ψ hr hD hZ ε e1 hcl ha)
  have e : (ReciprocityAssembly.A.rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det * (ReciprocityAssembly.A.rhoP Z ψ hr h⁻¹).val.det -
      (ReciprocityAssembly.A.rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det =
      (ReciprocityAssembly.A.rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det * ((ReciprocityAssembly.A.rhoP Z ψ hr h⁻¹).val.det - 1) := by ring
  rw [e, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hda |>.trans hd1) e1

end ReciprocityAssembly.A.DeterminantSequence
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open scoped Classical Pointwise

noncomputable section
namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation.BlockHomUnramified

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem blk_mul (X Y : FramedDeformation.BlockMatrix₃ m (OE E)) (h : X.toBlocks₁₂ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h, Matrix.zero_mul, add_zero]

theorem hom_of {r : ℕ} (hr : r = m) {H K : Subgroup G} (hK : K ≤ H) {pol : Prop} {L : Fld}
    {a : G → OE E} {R : G → FramedDeformation.BlockMatrix₃ m (OE E)} (hR : IsBlockInducedHom pol L H a R) (hKL : K ≤ Gal L)
    (R' : AutomorphyLiftingStatement.Rep r (Ol l))
    (hg : ∀ g ∈ K, (AutomorphyLiftingStatement.gen R' g).val = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm)
      (((R g).toBlocks₁₁).map ((↑) : OE E → Ql l))) : IsHom K R' := by
  intro x hx y hy
  refine gen_inj ?_
  rw [map_mul]
  apply Units.ext
  rw [Units.val_mul]
  show (gen R' (x * y)).val = (gen R' x).val * (gen R' y).val
  rw [hg _ (K.mul_mem hx hy), hg x hx, hg y hy, hR.hom x (hK hx) y (hK hy),
    blk_mul _ _ (hR.ev x (hK hx) (hKL hx)).1]
  have hm : (((R x).toBlocks₁₁ * (R y).toBlocks₁₁).map ((↑) : OE E → Ql l)) =
      (R x).toBlocks₁₁.map ((↑) : OE E → Ql l) * (R y).toBlocks₁₁.map ((↑) : OE E → Ql l) :=
    Matrix.map_mul (f := (OE E).subtype)
  rw [hm]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem cont_of {r : ℕ} (hr : r = m) {H K : Subgroup G} (hK : K ≤ H) {pol : Prop} {L : Fld}
    {a : G → OE E} {R₀ R : G → FramedDeformation.BlockMatrix₃ m (OE E)} (hR : IsIntegralLift pol L a R₀ H R) (R' : AutomorphyLiftingStatement.Rep r (Ol l))
    (hhom : IsHom K R')
    (hg : ∀ g ∈ K, (AutomorphyLiftingStatement.gen R' g).val = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm)
      (((R g).toBlocks₁₁).map ((↑) : OE E → Ql l))) :
    ContinuousOn (fun g => ((gen R' g).val : Matrix (Fin r) (Fin r) (Ql l))) K := by
  refine LocalLiftingRing.contOn_of hhom.gen fun ε hε => ?_
  obtain ⟨N, hN, hc⟩ := hR.cont (ε / 2) (by positivity)
  have := hN
  refine ⟨Gal N, (isOpen_Gal N).mem_nhds (Gal N).one_mem, fun g hgN hgK i j => ?_⟩
  have h1 := hc g (hK hgK) hgN (Sum.inl (finCongr hr i)) (Sum.inl (finCongr hr j))
  have e : ((gen R' g).val - 1) i j =
      (((R g - 1) (Sum.inl (finCongr hr i)) (Sum.inl (finCongr hr j)) : OE E) : Ql l) := by
    rw [Matrix.sub_apply, hg g hgK]
    simp only [Matrix.reindex_apply, Matrix.one_apply, Matrix.toBlocks₁₁, Matrix.submatrix_apply,
      Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply]
    split_ifs <;> simp_all
  rw [e]; linarith

theorem unr_of {r : ℕ} (hr : r = m) {F L : Fld} {T : Finset (Ideal Zb)} {R : G → FramedDeformation.BlockMatrix₃ m (OE E)}
    (hR : UnrO F T (Fin.elim0 : Fin 0 → Ideal Zb) R) (hLF : Gal L ≤ Gal F) (R' : AutomorphyLiftingStatement.Rep r (Ol l))
    (hg : ∀ g ∈ Gal L, (AutomorphyLiftingStatement.gen R' g).val = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm)
      (((R g).toBlocks₁₁).map ((↑) : OE E → Ql l)))
    {P : Ideal Zb} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) : Unram L P R' := by
  intro g hg'
  have h1 : R g = 1 := hR P hP hO (fun i => Fin.elim0 i) g ⟨hg'.1, hLF hg'.2⟩
  refine gen_inj ?_
  rw [map_one]
  apply Units.ext
  rw [Units.val_one]
  show (gen R' g).val = 1
  rw [hg g hg'.2, h1]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.one_apply, Matrix.toBlocks₁₁, Matrix.submatrix_apply,
    Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp_all

theorem out_of {F L : Fld} {T : Finset (Ideal Zb)} (hLF : Gal L ≤ Gal F) {w : TameTaylorWilesSystems.Pl L}
    {P P' : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) (h' : TameTaylorWilesSystems.Ov w P') (hO : GreenbergWilesCohomology.Out F T P') : GreenbergWilesCohomology.Out F T P := by
  have := h.1.isPrime; have := h'.1.isPrime
  obtain ⟨g, hg, e⟩ := trans_primes L P' P (h'.2.trans h.2.symm)
  rintro P'' hP'' ⟨k, hk, e'⟩
  apply hO P'' hP''
  refine ⟨g⁻¹ * k, (Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hk, ?_⟩
  rw [mul_smul, ← e', e, inv_smul_smul]

end ReciprocityAssembly.A.BlockRestrictionDetPerturbation.BlockHomUnramified
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation

theorem resOf_holds : ResOf := by
  intro _ l _ E m q D _ _ R' hr S wq Q c hD hc hQ hov hout hg
  have hLF : Gal D.L ≤ Gal D.F := Gal_anti hD.cm.le
  have hom := BlockHomUnramified.hom_of hr hLF hD.lift.gh le_rfl R' hg
  refine ⟨⟨hom, BlockHomUnramified.cont_of hr hLF hD.lift R' hom hg⟩, fun w P hw hP => ?_⟩
  have hO : GreenbergWilesCohomology.Out D.F D.T P := by
    by_cases hc' : ∃ n, ∀ i, w ≠ wq n i ∧ w ≠ UnitaryLift.cP (wq n i)
    · obtain ⟨n, hn⟩ := hc'
      exact (hout n w P hw hn hP).2.1
    · push Not at hc'
      obtain ⟨i, hi⟩ := hc' 0
      by_cases e : w = wq 0 i
      · subst e
        exact BlockHomUnramified.out_of hLF hP (hov 0 i) ((hQ 0).out i)
      · rw [hi e] at hP
        exact ConjugatePlacePrimes.out_of_liesOver_conjPlace hD.cm hc (hov 0 i) hP ((hQ 0).out i)
  exact BlockHomUnramified.unr_of hr hD.unr hLF R' hg hP.1 hO

end ReciprocityAssembly.A.BlockRestrictionDetPerturbation

end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A

theorem gInEx_holds : PatchedGaloisPointExistence := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W z Φ Θ N₀ m k D ex Q Z ψ hr ε hFr hD hZA hZC hQ hL hplacePrimeCompat hRR
    e0 e1 hgen hcl hov hhk hdet heta huu hb hfin hint
  subst hL
  have hW : ∀ (w : ℕ → AdelicSymplecticBasics.Pl D.L), (∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l Φ.c Φ.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n))) →
      ∀ n, w n ∉ S ∧ ∀ i, w n ≠ Λ.w n i ∧ w n ≠ UnitaryLift.cP (Λ.w n i) := by
    intro w hw n
    have h0 : w n ∉ WeightedShifting.addTaylorWilesPlaces S (Λ.w n) := (hw n).1
    exact ⟨fun hs => h0 (by simp [WeightedShifting.addTaylorWilesPlaces, hs]), fun i => ⟨fun e => h0 (by simp [WeightedShifting.addTaylorWilesPlaces, e]),
      fun e => h0 (by simp [WeightedShifting.addTaylorWilesPlaces, e])⟩⟩
  have hint' := fun K => (hint K).imp fun ρ h =>
    And.imp_left (fun h1 => Filter.Eventually.mono h1 fun n hn => And.imp_right And.left hn) h
  have hres := ReciprocityAssembly.A.BlockRestrictionDetPerturbation.resOf_holds l E m q D Φ.R' hr S Λ.w Q Φ.cx hD hFr.base.2.2.2 hQ hov hplacePrimeCompat hRR
  refine
    { base := hFr.base
      spl := hFr.spl
      chi := hFr.chi
      chU := hFr.chU
      big := hFr.big
      seq := BlockSequenceApproximation.seq_of U Q Z ψ hr S Λ.w Φ.cx hD hZA hFr.base.2.2.2 hov hplacePrimeCompat hfin hint
      irr := PatchedBlockIrreducible.irr_of U Z ψ hr Φ.R' ε hD hZA hRR hcl e0 e1 hb
      all := hFr.all
      hk := ?_
      res := ⟨hres.1, hres.2, PatchedBlockIrreducible.eventually_norm_rhoP_sub_gen_lt_one U Z ψ hr Φ.R' ε hD hZA hRR hcl e1⟩
      det := ?_
      eta := heta
      thetaFrobeniusValues := hFr.thetaFrobeniusValues
      gen := ⟨hFr.gen.1, hFr.gen.2.1, hFr.gen.2.2, hgen⟩
      fld := hFr.fld
      uu := huu }
  · intro w φ k' i hw hk0
    obtain ⟨φ0, hφ0, heq⟩ := hhk w k' i (fun n => ⟨(hw n).1, (hw n).2.2⟩) hk0
    have hw' := hW w (fun n => (hw n).1)
    rw [FrobeniusSequence.chi_seq U Q hD S Λ.w hplacePrimeCompat Φ.χ Φ.χU hFr.chi.2.2 hFr.chU hw' (fun n => (hw n).2.1) hφ0,
      FrobeniusSequence.frob_seq U Q Z ψ hr hD hZA hint' S Λ.w hplacePrimeCompat hw' (fun n => (hw n).2.1) hφ0]
    exact heq
  · intro i φ x hx
    have h1 := hdet i x (fun n => (hx n).2)
    have h2 := DeterminantSequence.det_seq U Q Z ψ hr hD hZA ε e0 e1 hcl hQ Λ.w hov i (fun n => (hx n).1)
    have h3 := IsUltrametricDist.norm_add_le_max
      (W.heckeRingValue z x - (rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det)
      ((rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det - (rhoP Z ψ hr fun n => (φ n)⁻¹).val.det)
    rw [sub_add_sub_cancel] at h3
    exact lt_of_le_of_lt h3 (max_lt h1 (by rw [norm_sub_rev]; exact h2))

end ReciprocityAssembly.A

end
end
