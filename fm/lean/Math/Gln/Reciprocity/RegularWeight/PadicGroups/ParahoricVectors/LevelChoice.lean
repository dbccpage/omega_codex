import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.UnipotentInertia
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.Statement

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.WeightlessDegreeShifting
open NormFunctor.GaleRyserInequalities NormFunctor.IwahoriParahoricFixedVectors NormFunctor.UnipotentInertiaParameter NormFunctor.MonodromyRankSemisimple NormFunctor.WeilDeligneMonodromyRank

theorem innerW (h3 : NormFunctor.C.DegreeShiftingAllWeightsFromSublevel) (h4 : NormFunctor.C.ExistsLevelWithGivenLocalSubgroup) (h5 : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) {p n : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ' : HodgeTateWeightFamily p) (R' : Rep n (Ol p)) (P₀ : Ideal Zb)
    (hP₀ : P₀.IsMaximal) (hp : (p : Zb) ∉ P₀) (l₀ : ℕ) (hl₀ : l₀.Prime) (hl₀P : (l₀ : Zb) ∈ P₀) (Z₀ : Fld)
    (hZ : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup K P₀, σ ∈ Gal Z₀ → IsNilpotent ((gen R' σ).val - 1)) (n1 : 1 < n) (mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p K)
    (repK : IsRep (Gal K) R') (gnr : DeRhamReciprocity.IsPotentiallyGenericAt K P₀ R') (lo hi : ℕ → ℤ) (rad : ℕ → ℝ → ℝ → ℝ)
    (hD : ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ) (J : LvJ L n) (S : Finset (Pl L)) (E₀ : Fld)
      (R' : Rep n (Ol p)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData p n L E₀ S → (∀ z : Qb, z ^ p = 1 → z ∈ L) → IsHyperspecialOutsideLevel p J S →
      (∀ w ∈ UnitaryTraceFormula.ovP L p, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) → IsPrincipalCongruenceLevel p J → IsRep (Gal L) R' →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' → 0 < δ₀ →
      ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBox p n (lo A) (hi A)) R' δ₀ (rad a δ₀)) :
    ∀ (L' : Fld) [NumberField L'] [IsCMField L'] (E₀ : Fld) (B : Finset ℕ) (π₁ : Cusp L' (Fin n))
    (wt : (L' →+* ℂ) → Fin n → ℤ) (S : Finset (Pl L')) (a : ℕ), K ≤ L' → {l₀} ⊆ B → p ∈ B →
    (∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ ({l₀} : Finset ℕ)) →
    DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf n) μ' R' π₁ → (∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (p : Zb) ∈ P → Sph π₁ P) → π₁.Wt wt →
    Irr (Gal L') (gen R') → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z₀) →
    (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) → AdmissibleFieldData p n L' E₀ S →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π₁.loc w)))) → ChangeOfWeight.CyclotomicGramBound L' a R' →
    ∃ J : LvJ L' n, IsHyperspecialOutsideLevel p J S ∧ HasLocalFixedVectors π₁ J ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' p, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBox p n (lo A) (hi A)) R' δ₀ (rad a δ₀)) ∧
      ∀ π : Cusp L' (Fin n), HasLocalFixedVectors π J → MonodromyRankBoundedBy ι R' P₀ L' π := by
  intro L' _ _ E₀ B π₁ wt S a hKL hB0 hpB hb aut1 sph1 wt1 irr1 hdec hS fld frob gram
  have hn : 0 < n := by omega
  have repL : IsRep (Gal L') R' := aut1.att.1
  have nOff : ¬ Off B P₀ := fun h => h l₀ (hB0 (Finset.mem_singleton_self l₀)) hl₀ hl₀P
  have hu : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup (PolarisedDeformation.pt L' P₀ hP₀).k (PolarisedDeformation.pt L' P₀ hP₀).P, IsNilpotent ((gen R' σ).val - 1) := by
    intro σ hσ
    have h1 : σ ∈ AutomorphyLiftingStatement.loc (kp L') P₀ := mem_decompositionGroup_of_mem_inertia hσ
    exact hZ σ ⟨hσ.1, Gal_anti hKL hσ.2⟩ (hdec P₀ hP₀ nOff h1).2
  have hunr := unr_sup_wd (PolarisedDeformation.pt L' P₀ hP₀) ι R' (repL.mono inf_le_right) hp hu
  have ss1 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L') (gen R') := DeRhamReciprocity.F.HeckePolynomialRoots₂.semisimple_of_irreducible₆ irr1
  have hsup := sup_eq h5 ι π₁ R' hn ⟨wt, wt1⟩ aut1.att ss1 P₀ hP₀ hp
  have hunl := unlinked_localWeilDeligneParameter_of_generic ι K L' hKL P₀ hP₀ hp R' repK gnr
  have h10 := PhiModuleTheory.N.l10 (WeilDeligneTheory.locOf (PolarisedDeformation.pt L' P₀ hP₀)) (AutomorphyLifting.MonodromyCompatibility.recT π₁ P₀ hP₀) (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L' P₀ hP₀ ι R')
    (lawsLoc _) (RegularReciprocity.FullCompatibilityAwayFromP.segInj _) (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (lawsLoc _)) hsup.symm hunl
  obtain ⟨-, hs, -⟩ := AutomorphyLifting.MonodromyCompatibility.galoisJordanTypeDominance_holds p n L' ι R' P₀ hP₀ hp repL
  have hunr1 : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphyLifting.MonodromyCompatibility.recT π₁ P₀ hP₀)) := hsup ▸ hunr
  obtain ⟨hP', β, hβr, hβsz, hfix⟩ := parahoricFixed_of_jordanTypePowerRank_le π₁ P₀ hP₀ hn _ hs hunr1 (fun k => by
    rw [← monodromyRank_eq_jordanTypePowerRank, ← monodromyRank_eq_jordanTypePowerRank]; exact h10.1 k)
  have w0S : (PolarisedDeformation.pt L' P₀ hP₀).v ∈ S := by
    by_contra h; exact nOff ((hS _ P₀ ⟨hP₀, (PolarisedDeformation.pt L' P₀ hP₀).ov⟩).2 h)
  have w0p : (PolarisedDeformation.pt L' P₀ hP₀).v ∉ UnitaryTraceFormula.ovP L' p := place_notMem_placesAbove hp
  have hbw : ∃ b ∈ B, b.Prime ∧ b ≠ p ∧ (b : 𝓞 L') ∉ (PolarisedDeformation.pt L' P₀ hP₀).v.asIdeal := by
    obtain ⟨b, hbB, hbp, hbne, hb0⟩ := hb
    exact ⟨b, hbB, hbp, hbne, prime_notMem_place_of_ne hl₀ hl₀P hbp (fun e => hb0 (e ▸ Finset.mem_singleton_self l₀))⟩
  obtain ⟨J, J', g, g', fx, fx', pr, eq, nrm, ovp⟩ := h4 L' n p ι hn π₁ B S (PolarisedDeformation.pt L' P₀ hP₀).v
    (AutomorphicTensorProduct.Par (PolarisedDeformation.pt L' P₀ hP₀).v β) hpB hbw sph1 hS w0S w0p (par_open _ _) (par_le _ _) hfix
  have mu' : ∀ z : Qb, z ^ p = 1 → z ∈ L' := fun z hz => hKL (mu z (by rw [pow_mul', hz, one_pow]))
  have unr : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L' P R' := fun w hw P hP => (frob w hw P hP).1
  refine ⟨J', g', fx', fun w hw => (ovp w hw).2, fun δ₀ hδ => ?_, fun π fxπ hP k => ?_⟩
  · have dJ := hD L' ι J S E₀ R' a δ₀ fld mu' g (fun w hw => (ovp w hw).1) pr repL unr gram hδ
    exact h3 L' n p ι hn J J' S E₀ (fun A => torBox p n (lo A) (hi A)) R' δ₀ (rad a δ₀) fld.fd g g' nrm
      (fun w hw => (ovp w hw).1.trans (ovp w hw).2.symm) dJ
  · obtain ⟨y, y0, hy⟩ := fxπ (PolarisedDeformation.pt L' P₀ hP₀).v
    rw [eq] at hy
    exact jordanTypePowerRank_le_of_parahoricFixed π P₀ hP hn _ hs ⟨hP₀, β, hβr, hβsz, y, y0, hy⟩ k

end NormFunctor.WeightlessDegreeShifting

end
