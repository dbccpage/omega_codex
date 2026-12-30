import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.EigensystemFrobeniusTraces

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

noncomputable section

theorem ChangeOfWeight.T.weightChange_end_holds : ChangeOfWeight.T.WeightChangeEndpoint := by
  intro hC h8 hO hG l _ E m q k D U Dn A Δ Tp _ _ _ _ F V ge P _ zR ξR L _ _ ι R ν J S wt E₀ L₁ c d V' _ _ ρC W
    a₀ aC Hs Tc hm hgood fd hlat ha₀ haC hsph hwt hwtH hPsi hR hspR hSup hge hPz hlk hsη hξη hjac hIw hocc hfr
  have hHsP : ∀ f ∈ Hs, f ∈ P := by
    intro f hf
    by_contra hfP
    have hmul : f * ge ∉ P := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hfP hge
    obtain ⟨z, hPz', hz⟩ := hjac _ hmul
    have hs := ChangeOfWeight.LocalizedSupportMonotone.sup_mono F.𝒜.𝒦 P (RingHom.ker z) hPz' V hSup
    have hzge : z ge ≠ 0 := fun h => hz (by rw [map_mul, h, mul_zero])
    have h0 := hIw z hs hzge f hf
    exact hz (by rw [map_mul, h0, zero_mul])
  have hkill : ∀ f ∈ Hs, zR f = 0 := fun f hf => hPz (hHsP f hf)
  have hη : ∀ i b, zR (F.𝒜.𝔇.alg l (F.𝒜.η i b)) = 0 := by
    intro i b
    rw [← (hsη i b).2, hlk.2 (F.ηS i b), (hsη i b).1]
    simp [OPt.pt, hξη i b]
  have hO' : ∀ o : OE E, zR (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l) := by
    intro o
    have e : algebraMap (OE E) A o = F.sA (algebraMap (OE E) F.S.R o) := (F.sA.commutes o).symm
    rw [e, hlk.2]
    simp [OPt.pt]
    rfl
  obtain ⟨j, θ, hθC, hθk, hθX⟩ := hocc zR hkill hη hO'
  have hirr := NormFunctor.IrreducibleSpanTraces.irr_span R (fun g hg => (Subgroup.mem_inf.1 hg).1) hspR
  have hfr' : ∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P₁ φ, TameTaylorWilesSystems.Ov w P₁ → IsFrob L P₁ φ →
      ∃ (i : IxS m S) (P₂ : Ideal Zb), i.2.val = 0 ∧ TameTaylorWilesSystems.Ov i.1.1 P₂ ∧ IsFrob L P₂ φ ∧
        (gen R φ⁻¹).val.trace = θ (X i) := by
    intro w hw hwS P₁ φ hov hfrob
    obtain ⟨i, P₂, h1, hic, h2, h3, h4⟩ := hfr zR hlk w hw hwS P₁ φ hov hfrob
    exact ⟨i, P₂, h1, h2, h3, by rw [h4, hθX i hic]⟩
  obtain ⟨π, hπw, hπJ, hπA⟩ := (NormFunctor.EigensystemFrobeniusTraces.endStep hC h8 hO hG ι hm W ρC a₀ aC wt R E₀ L₁ c j θ hgood fd hlat ha₀ haC
    hsph hwt hPsi hR hirr hθC hθk hfr').2
  exact ⟨π, wt, hπw, hwtH, hπJ, hπA⟩
