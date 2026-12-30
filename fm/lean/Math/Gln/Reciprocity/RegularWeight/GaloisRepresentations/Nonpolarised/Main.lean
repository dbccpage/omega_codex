import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.SymmetricPowerProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedForms
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.EigenspaceDimensions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.Nonpolarised
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.DecompositionRootsOfUnity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.PolynomialTruncation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.BigImageConjugation
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.CrystallineLine
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.Genericity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedPotentiallyCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AttachedWeights
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.FieldTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Flags
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Existence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.BlockKroneckerRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.CyclotomicSubfield
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PairConstruction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.ProductPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InductionStep
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SymmetricPowerCosetSpan
variable {p : ℕ} [Fact p.Prime]

theorem symMat_smul (k : ℕ) (t : Ql p) (x : Matrix (Fin 2) (Fin 2) (Ql p)) :
    symMat k (t • x) = t ^ k • symMat k x := by
  ext i j
  simp only [symMat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have h1 : ∀ a b : Ql p, (C (t * a) + C (t * b) * X : (Ql p)[X]) = C t * (C a + C b * X) := by
    intro a b
    simp only [C_mul]
    ring
  rw [h1, h1, mul_pow, mul_pow, mul_mul_mul_comm, ← C_pow, ← C_pow, ← C_mul, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.2), coeff_C_mul]

theorem sym_all (k : ℕ) (ψ : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p) →ₗ[Ql p] Ql p)
    (h : ∀ z : Matrix (Fin 2) (Fin 2) (Ql p), z.det ≠ 0 → ψ (symMat k z) = 0) (z : Matrix (Fin 2) (Fin 2) (Ql p)) :
    ψ (symMat k z) = 0 := by
  have : Infinite (Ql p) := Infinite.of_injective _ (Nat.cast_injective (R := Ql p))
  let Gm : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) (Ql p)) := KroneckerSpanIrreducible.gm fun i j => (i, j)
  let Q := KroneckerSpanIrreducible.lfp ψ (symMat k Gm)
  have hQ : ∀ z : Matrix (Fin 2) (Fin 2) (Ql p), MvPolynomial.eval (fun q => z q.1 q.2) Q = ψ (symMat k z) := by
    intro z
    rw [KroneckerSpanIrreducible.eval_lfp, ← DeRhamReciprocity.F.JordanTypeRanks.JordanTypeSymPower.symMat_map, KroneckerSpanIrreducible.gm_map]
    rfl
  have hDe : ∀ z : Matrix (Fin 2) (Fin 2) (Ql p), MvPolynomial.eval (fun q => z q.1 q.2) Gm.det = z.det := by
    intro z
    rw [RingHom.map_det, RingHom.mapMatrix_apply, KroneckerSpanIrreducible.gm_map]
    rfl
  have h0 : Q * Gm.det = 0 := by
    apply MvPolynomial.funext
    intro v
    have hv : v = fun q => (Matrix.of fun i j => v (i, j) : Matrix (Fin 2) (Fin 2) (Ql p)) q.1 q.2 := rfl
    rw [map_mul, map_zero, hv, hQ, hDe]
    by_cases hz : (Matrix.of fun i j => v (i, j) : Matrix (Fin 2) (Fin 2) (Ql p)).det = 0
    · rw [hz, mul_zero]
    · rw [h _ hz, zero_mul]
  have hd : Gm.det ≠ 0 := fun e => by
    have := hDe 1
    rw [e, map_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hQ0 : Q = 0 := (mul_eq_zero.1 h0).resolve_right hd
  rw [← hQ, hQ0, map_zero]

theorem sym_coset (k : ℕ) (ψ : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p) →ₗ[Ql p] Ql p)
    (a : Matrix (Fin 2) (Fin 2) (Ql p)) (ha : a.det ≠ 0)
    (h : ∀ s : Matrix (Fin 2) (Fin 2) (Ql p), s.det = 1 → ψ (symMat k (a * s)) = 0) : ψ = 0 := by
  have hall := sym_all k ψ fun z hz => by
    obtain ⟨t, s, ht, hs, hts⟩ := KroneckerSpanIrreducible.ex_scale (by norm_num : 0 < 2) z a hz ha
    have e := h s hs
    rw [← hts, symMat_smul, map_smul, smul_eq_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ ht)
  exact LinearMap.ext_on_range (DeRhamReciprocity.F.SymPowerTensorMap.symSpan1_holds (Ql p) k) fun z => by simp [hall z]

end SymmetricPowerCosetSpan
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SymmetricPowerStrongIrreducibility
variable {p : ℕ} [Fact p.Prime]

theorem free_of {N : Fld} {d k : ℕ} {Y : Rep 2 (Ol p)} {S : Rep (k + 1) (Ol p)} {σ : Rep d (Ol p)}
    (hS : ∀ g ∈ CyclotomicTowerGalois p N, (gen S g).val = symMat k (gen Y g).val) (hN : FiniteDimensional ℚ N)
    (hD : Dens N Y σ) (hI : IsIrreducibleOnCyclotomicTower N σ) : IsIrreducibleOnCyclotomicTower N (tn σ S) := by
  refine KroneckerSpanIrreducible.span_top _ fun φ hφ => KroneckerSpanIrreducible.eq_zero_of_forall_kronecker φ fun y x => ?_
  let P := KroneckerSpanIrreducible.lfp φ (KroneckerSpanIrreducible.kr (JointDensityTwoBlocks.secondBlockGenericMatrix p d 2) (symMat k (JointDensityTwoBlocks.firstBlockGenericMatrix p d 2)))
  have hP : ∀ a Y', MvPolynomial.eval (co2 a Y') P = φ (KroneckerSpanIrreducible.kr Y' (symMat k a)) := fun a Y' => by
    rw [KroneckerSpanIrreducible.eval_lfp, KroneckerSpanIrreducible.kronecker_map_ringHom, ← DeRhamReciprocity.F.JordanTypeRanks.JordanTypeSymPower.symMat_map, JointDensityTwoBlocks.gX_map_eval_co2, JointDensityTwoBlocks.genericMatrix_map_eval_snd]
  have hH : ∀ g ∈ CyclotomicTowerGalois p N, ∀ s : Matrix (Fin 2) (Fin 2) (Ql p), s.det = 1 →
      φ (KroneckerSpanIrreducible.kr (gen σ g).val (symMat k ((gen Y g).val * s))) = 0 := fun g hg s hs => by
    have := hD N hN 1 (one_mem _) P (fun g' hg' => by
      have hg'' : g' ∈ CyclotomicTowerGalois p N := sup_idem N ▸ hg'
      rw [one_mul, hP, ← hS g' hg'', ← TensorIrreducibleSpan.gen_tensorRep_val]
      exact hφ _ ⟨g', hg'', rfl⟩) g (by rwa [sup_idem]) s hs
    rwa [hP, one_mul] at this
  have hR : ∀ g ∈ CyclotomicTowerGalois p N, ∀ x, φ (KroneckerSpanIrreducible.kr (gen σ g).val x) = 0 := fun g hg x => by
    have h0 := SymmetricPowerCosetSpan.sym_coset k (φ ∘ₗ KroneckerSpanIrreducible.krL (gen σ g).val) (gen Y g).val (JointDensityTwoBlocks.det_gen Y g)
      fun s hs => hH g hg s hs
    exact LinearMap.congr_fun h0 x
  have hψ : φ ∘ₗ KroneckerSpanIrreducible.krR x = 0 := LinearMap.ext_on (s := (fun g => (gen σ g).val) '' CyclotomicTowerGalois p N) hI
    fun M ⟨g, hg, e⟩ => by
      rw [← e]
      exact hR g hg x
  exact LinearMap.congr_fun hψ y

theorem str_of {N : Fld} {d k : ℕ} {Y : Rep 2 (Ol p)} {S : Rep (k + 1) (Ol p)} {σ : Rep d (Ol p)}
    (hS : ∀ g ∈ CyclotomicTowerGalois p N, (gen S g).val = symMat k (gen Y g).val)
    (hN : FiniteDimensional ℚ N) (hD : Dens N Y σ) : IsIrreducibleOnCyclotomicTower N S := by
  refine KroneckerSpanIrreducible.span_top _ fun φ hφ => ?_
  let P := KroneckerSpanIrreducible.lfp φ (symMat k (JointDensityTwoBlocks.firstBlockGenericMatrix p d 2))
  have hP : ∀ a Y', MvPolynomial.eval (co2 a Y') P = φ (symMat k a) := fun a Y' => by
    rw [KroneckerSpanIrreducible.eval_lfp, ← DeRhamReciprocity.F.JordanTypeRanks.JordanTypeSymPower.symMat_map, JointDensityTwoBlocks.gX_map_eval_co2]
  refine SymmetricPowerCosetSpan.sym_coset k φ (gen Y 1).val (JointDensityTwoBlocks.det_gen Y 1) fun s hs => ?_
  have := hD N hN 1 (one_mem _) P (fun g' hg' => by
    have hg'' : g' ∈ CyclotomicTowerGalois p N := sup_idem N ▸ hg'
    rw [one_mul, hP, ← hS g' hg'']
    exact hφ _ ⟨g', hg'', rfl⟩) 1 (by rw [sup_idem]; exact JointDensityTwoBlocks.one_mem_cyclotomicTowerGalois N) s hs
  rwa [hP, one_mul] at this

theorem c5_holds : SeparationClauses.C5 := by
  intro _ _ _ p _ K hK d k Y S σ hY hσ hS hD
  have hDN : ∀ N : Fld, K ≤ N → FiniteDimensional ℚ N → Dens N Y σ := fun N hKN hN =>
    SeparationRestriction.c3_holds p K hK 2 d Y σ N hY hσ hKN hN hD
  have hSN : ∀ N : Fld, K ≤ N → ∀ g ∈ CyclotomicTowerGalois p N, (gen S g).val = symMat k (gen Y g).val := fun N hKN g hg =>
    DeRhamReciprocity.F.JordanTypeRanks.JordanTypeSymPower.gen_sym hS (SeparationRestriction.gal_anti hKN hg.1)
  refine ⟨fun N hKN hN hI => free_of (hSN N hKN) hN (hDN N hKN hN) hI, fun N hKN hN => ?_⟩
  exact str_of (hSN N hKN) hN (hDN N hKN hN)

end SymmetricPowerStrongIrreducibility
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N

theorem separationAndDensity_holds : SeparationAndDensity :=
  SeparationClauses.separation_of_five_clauses SeparationMonodromy.c1_holds SeparationPolynomial.c2_holds SeparationRestriction.c3_holds SeparationDirectSum.c4_holds SymmetricPowerStrongIrreducibility.c5_holds

end DeRhamReciprocity.N

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.SelfDualCalculation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open SeedBreakStatements
variable {p m : ℕ} [Fact p.Prime]

theorem pol_of {K : Fld} {e : ℤ} {A : Rep m (Ol p)} (h : IsSymmetricallyPolarised K e A) : RegularReciprocity.St.Pol K (gen A) := by
  refine ⟨fun g => (eps p g) ^ (-e), fun c hc => ?_⟩
  obtain ⟨J, hJs, hJd, hJ⟩ := h c hc
  refine ⟨Matrix.nonsingInvUnit J (isUnit_iff_ne_zero.2 hJd), hJs, fun g hg => ?_⟩
  have e1 := hJ g hg
  have he : (m : ℤ) - 1 - ((m : ℤ) - 1 - e) = e := by ring
  rw [he] at e1
  change (gen A g).valᵀ * J * (gen A (c * g * c)).val = (eps p g) ^ (-e) • J
  conv_rhs => rw [← e1]
  rw [smul_smul, ← zpow_add₀ (TwistPolarisedPure.eps_ne g), neg_add_cancel, zpow_zero, one_smul]


theorem sdCalc : SdCalc := by
  intro hT hL1 _ p _ ι K L Y _ m e ν ν' A π hm hK hMu hY hE hA hν' hreg
  have hFd : Fd L := hE.fd
  have hf : FiniteDimensional ℚ L := WeightFamilyOverP.fd_fin hFd
  have hN : RegularReciprocity.Nice L := DeRhamReciprocity.F.AutomorphyTransferEquivalence.nice_of hT.brG p L hFd
  have hB : IsAttachedToUnitaryCuspForm False L ι e ν A π := ⟨hA.aut.conjSelfDual₂.1, fun h => h.elim, hA.aut.att, hA.aut.reg, hA.aut.inf⟩
  have hn : 0 < m := by omega
  obtain ⟨hAr, hAu, hMt, hWt, -⟩ := AttachedFormTransport.isRep_unramified_matches_of_attached RegularReciprocity.w0Laws hT.brG hT.brA ι L e ν A π hn hFd hB
  have hg := (hT.brG p m L hf).1 A
  have hGeo : RegularReciprocity.Geo .pcr L ν' (gen A) := (hg.2.2.2.2.2.2.2.2.1 ν').1 ⟨hAr, hAu, hν', fun j => (hreg j).2⟩
  have hRG : RegularReciprocity.St.RegGeom .pcr L ν' (gen A) := ⟨hGeo.rep, hGeo.unr, hGeo.loc, hreg⟩
  have hJ := hT.jd1 hT.jd0 p m m L A A hf hAr hAr hA.big
  have hII : RegularReciprocity.St.IrrInf L (gen A) := (hg.2.2.2.2.1 (by omega) hAr).1 hJ.2.2.1
  obtain ⟨σ', w, hMt', hWt'⟩ := hL1 p m L ι ν' (gen A) hN (by omega) hRG ⟨hII, pol_of hA.pol⟩
  have hcal := RegularReciprocity.w0Calc.m L hN p ι m {RegularReciprocity.ofUnitaryCuspForm π hn hB.uni} e (gen A) (hg.1.1 hAr) (hg.2.1.1 hAu)
  have hm2 := (hcal.2 hMt).2.2.1 {σ'} w hMt'
  have t1 := (((RegularReciprocity.w0Calc.a L hN).1 {RegularReciprocity.ofUnitaryCuspForm π hn hB.uni}).2.2.2.2.2.1 e (DeRhamReciprocity.F.AutomorphyTransferEquivalence.alg_of_wt hWt)).1
  have t2 := (((RegularReciprocity.w0Calc.a L hN).1 {σ'}).2.2.2.2.2.1 w (DeRhamReciprocity.F.AutomorphyTransferEquivalence.alg_of_wt hWt')).1
  have hew : e = w := hm2.2 (by omega) t1 t2
  subst hew
  have hAA := hm2.1 rfl
  rw [← hAA] at hWt'
  funext j
  have h1 := (hWt j).symm.trans (hWt' j)
  have hinj : Function.Injective fun a : ℤ => (e : ℂ) / 2 - (a : ℂ) := fun a b h => by
    have : (a : ℂ) = b := by linear_combination -h
    exact_mod_cast this
  exact (Multiset.map_injective hinj h1).symm

end DeRhamReciprocity.N.SelfDualCalculation
end
end
section

noncomputable section
namespace DeRhamReciprocity.N.SelfDualRegularity

theorem sdReg_holds : SeedBreakStatements.SdReg :=
  SeedRegularity.sdReg_of GenericTwistedSeed.twSeed RegularElementsSpan.spanSelf GenericOfPureProof.gnrPure HodgeTateWeightUniqueness.pcrUniq

theorem sdT_of_calc (h : SeedBreakStatements.SdCalc) : SdT := SeedBreakAssembly.sdT_of sdReg_holds h

theorem sdCalc_holds : SeedBreakStatements.SdCalc := SelfDualCalculation.sdCalc

end DeRhamReciprocity.N.SelfDualRegularity

namespace DeRhamReciprocity.N

theorem sdT_holds : SdT := SelfDualRegularity.sdT_of_calc SelfDualCalculation.sdCalc

end DeRhamReciprocity.N

namespace DeRhamReciprocity.N.SelfDualRegularity

theorem noBreakOppositeClusters_of_localClusterBreak (h : SeedBreakStatements.LocalCrystallineClusterBreak) : NoBreakOppositeClusters := SeedBreakAssembly.noBreakOppositeClusters_of_localBreak h

end DeRhamReciprocity.N.SelfDualRegularity

end
end
section

namespace DeRhamReciprocity.N.SeedBreakStatements

theorem localCrystallineClusterBreak_holds (hS : ∀ (p : ℕ) [Fact p.Prime], DeRhamReciprocity.F.BlockSumRelation.SumLawP p) : LocalCrystallineClusterBreak :=
  WeightSumCastAssembly.localCrystallineClusterBreak_of LocalTensorBlocks.bkL_holds LocalTensorBlocks.bkS_holds LocalTensorBlocks.bkT_holds hS

end DeRhamReciprocity.N.SeedBreakStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.CurveDensityWitness
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.CurveTowerCMGalois DeRhamReciprocity.F.BlockInductionStep DeRhamReciprocity.GramTraceValuation DeRhamReciprocity.N.AdjointScalarTrace DeRhamReciprocity.N.AdjointTraceDensityWitness DeRhamReciprocity.N.AdjointTraceSpan

theorem curve_density_witness (hK : AvoidFieldsAndWitnesses) (hF : FrattiniAvoidFieldKeepsJointImage) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) {p s d : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
    {L M : Fld} {B₀ B₁ : Finset ℕ} {Un : Set (Ideal Zb)} {Y : Fin s → Rep 2 (Ol p)} {ρ0 : Rep d (Ol p)}
    (hρ : IsRep (Gal M) ρ0) (hB1 : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Unram M P ρ0) :
    UniformWitnessesForCurves ι L M B₀ B₁ Un Y fun F x => HasBigAdjointImage F x → Dens F x ρ0 := by
  intro K _ μ E πE hC hP
  obtain ⟨P₀, hPrv, hoff, huni⟩ := hP
  have hE : IsRep (Gal K) E := hC.aut.att.1
  have hMK : Gal K ≤ Gal M := Gal_anti hC.mle
  have hρK : IsRep (Gal K) ρ0 := ⟨fun a ha b hb => hρ.1 a (hMK ha) b (hMK hb), hρ.2.mono fun x hx => hMK hx⟩
  obtain ⟨N0, hN0, hkill⟩ := hK.2.2.2.2.2.2.2.2.1 p 2 K E hC.fd hE
  obtain ⟨τ, hτ, hτ1⟩ := hPrv.2.2.2.1 N0 hN0.fin
  obtain ⟨hτ', hτN⟩ := Subgroup.mem_inf.1 hτ
  obtain ⟨hτI, hτK⟩ := Subgroup.mem_inf.1 hτ'
  have hτρ : ρ0 τ = 1 := hB1 P₀ hPrv.1 hoff τ (Subgroup.mem_inf.2 ⟨hτI, hMK hτK⟩)
  obtain ⟨h, hhK, hne | hne⟩ := hSpan hE hC.big hτK hτ1 (huni τ hτ')
  · exact exists_adjoint_trace_density_witness hF h0 h1 hC.fd hE hρK hN0.fin hkill hτK hτN hτρ hhK hne
  · exact exists_adjoint_trace_density_witness hF h0 h1 hC.fd hE hρK hN0.fin hkill (mul_mem hτK hτK) (mul_mem hτN hτN)
      (by rw [hρK.1 τ hτK τ hτK, hτρ, one_mul]) hhK hne

end DeRhamReciprocity.N.CurveDensityWitness
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.SeparationTransport
open DeRhamReciprocity.GramTraceValuation DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem trConj {K : Fld} {Y : Rep 2 (Ol p)} (hY : IsHom (Gal K) Y) {m k : G} (hm : m ∈ Gal K) (hk : k ∈ Gal K) :
    (gen Y (m⁻¹ * k * m)).val.trace = (gen Y k).val.trace := by
  rw [gen_mul hY (mul_mem (inv_mem hm) hk) hm, gen_mul hY (inv_mem hm) hk, gen_inv hY hm, Units.val_mul,
    Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

theorem tauMove {K : Fld} {Y : Rep 2 (Ol p)} (hY : IsHom (Gal K) Y) {s m h : G} (hm : m ∈ Gal K)
    (hs : s⁻¹ * h * s ∈ Gal K) (hs' : s⁻¹ * h⁻¹ * s ∈ Gal K) : tau (cjR (s * m) Y) h = tau (cjR s Y) h := by
  have e1 : (s * m)⁻¹ * h * (s * m) = m⁻¹ * (s⁻¹ * h * s) * m := by group
  have e2 : (s * m)⁻¹ * h⁻¹ * (s * m) = m⁻¹ * (s⁻¹ * h⁻¹ * s) * m := by group
  show (gen Y ((s * m)⁻¹ * h * (s * m))).val.trace * (gen Y ((s * m)⁻¹ * h⁻¹ * (s * m))).val.trace =
    (gen Y (s⁻¹ * h * s)).val.trace * (gen Y (s⁻¹ * h⁻¹ * s)).val.trace
  rw [e1, e2, trConj hY hm hs, trConj hY hm hs']

theorem sepMove {K : Fld} {Y : Rep 2 (Ol p)} (hY : IsHom (Gal K) Y) {s s' m m' : G}
    (hs : ∀ h ∈ Gal K, s⁻¹ * h * s ∈ Gal K) (hs' : ∀ h ∈ Gal K, s'⁻¹ * h * s' ∈ Gal K) (hm : m ∈ Gal K)
    (hm' : m' ∈ Gal K) (H : Sep K (cjR s Y) (cjR s' Y)) : Sep K (cjR (s * m) Y) (cjR (s' * m') Y) := by
  intro N hN
  obtain ⟨h, hh, h1, h2⟩ := H N hN
  have hK : h ∈ Gal K := Gal_anti (le_sup_left : K ≤ K ⊔ N) hh
  refine ⟨h, hh, ?_, ?_⟩
  · rwa [tauMove hY hm (hs h hK) (hs _ (inv_mem hK))]
  · rwa [tauMove hY hm (hs h hK) (hs _ (inv_mem hK)), tauMove hY hm' (hs' h hK) (hs' _ (inv_mem hK))]

end DeRhamReciprocity.N.SeparationTransport
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.TowerWeightsRankTwo
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.GramTraceValuation

theorem galSupM {A B : Fld} {g : G} : g ∈ CharactersWithLocalConditions.Gal (A ⊔ B) ↔ g ∈ CharactersWithLocalConditions.Gal A ∧ g ∈ CharactersWithLocalConditions.Gal B := by
  unfold CharactersWithLocalConditions.Gal
  rw [IntermediateField.fixingSubgroup_sup]
  exact Subgroup.mem_inf

theorem le_of_tower₂ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨d, hd⟩ := hs
    exact ih.trans hd.2.2.2.1

theorem weightsAdmissible_pair {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : a + b = 1) (M : Fld) :
    AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun _ : Qb →+* Ql p => ({a, b} : Multiset ℤ)) := by
  intro τ
  refine ⟨fun _ _ => rfl, fun s _ _ => ?_⟩
  have e1 : (1 : ℤ) - a = b := by omega
  have e2 : (1 : ℤ) - b = a := by omega
  show ({a, b} : Multiset ℤ) = Multiset.map (fun x => 1 - x) {a, b}
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e1, e2, ← Multiset.insert_eq_cons,
    Multiset.pair_comm, Multiset.insert_eq_cons]

end DeRhamReciprocity.N.TowerWeightsRankTwo

namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.GramTraceValuation DeRhamReciprocity.N.TowerWeightsRankTwo DeRhamReciprocity.N.CurveDensityWitness DeRhamReciprocity.N.SeparationTransport

theorem yStepD_ofZ (hK : AvoidFieldsAndWitnesses) (hF : FrattiniAvoidFieldKeepsJointImage) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hY : DeRhamReciprocity.F.BlockInductionStep.YStepZ) : YStepD := by
  intro p d _ ι L M Yv _ _ I _ σ B₀ Un a b ρ₀ hL hM hmu hTw hGO hyp168 hσ hp hspl hDv hUn hab hsum hYv hMY hρ hUA
  obtain ⟨B₁, hB1⟩ := hUA
  have hne : (fun _ : Qb →+* Ql p => a) ≠ fun _ => b := fun h =>
    hab (congrFun h (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom)
  obtain ⟨L', iL', iML', σ', Yn, πn, -, hT, hF', hFM, hD, hR, -, -, -, hBn, hΦ, hS⟩ :=
    hY p 0 ι L M Yv I σ B₀ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Un (fun _ => a) (fun _ => b) B₁
      (fun F x => HasBigAdjointImage F x → Dens F x ρ₀) hL hmu hM hGO hyp168 hTw hσ hp hspl (fun t => t.elim0)
      (fun _ _ t => t.elim0) hDv hUn (fun t => t.elim0) hne (fun _ => hsum) (weightsAdmissible_pair hsum M) hYv hMY
      (curve_density_witness hK hF h0 h1 hρ hB1)
  refine ⟨L', iL', iML', Yn, πn, hT, hF', hFM, hD, hBn, hΦ hBn.big, ?_⟩
  have hLL : L ≤ L' := le_of_tower₂ hT
  have hnorm : ∀ x ∈ CharactersWithLocalConditions.Gal L', ∀ h ∈ CharactersWithLocalConditions.Gal (M ⊔ L'), x⁻¹ * h * x ∈ CharactersWithLocalConditions.Gal (M ⊔ L') := by
    intro x hx h hh
    obtain ⟨hhM, hhL⟩ := galSupM.1 hh
    have hxL : x⁻¹ ∈ CharactersWithLocalConditions.Gal L := Gal_anti hLL (inv_mem hx)
    have := hGO.2 x⁻¹ hxL h hhM
    rw [inv_inv] at this
    exact galSupM.2 ⟨this, mul_mem (mul_mem (inv_mem hx) hhL) hx⟩
  intro x hx x' hx' hxx
  obtain ⟨i, hi, -⟩ := hR.2 x hx
  obtain ⟨i', hi', -⟩ := hR.2 x' hx'
  have hii : i ≠ i' := by
    rintro rfl
    apply hxx
    have e : x⁻¹ * x' = ((σ' i)⁻¹ * x)⁻¹ * ((σ' i)⁻¹ * x') := by group
    rw [e]
    exact (galSupM.1 (mul_mem (inv_mem hi) hi')).1
  have key : Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yn) := hS i i' none none fun h => hii (congrArg Prod.fst h)
  have := sepMove hBn.aut.att.1.1 (hnorm _ (hR.1 i)) (hnorm _ (hR.1 i')) hi hi' key
  rwa [mul_inv_cancel_left, mul_inv_cancel_left] at this

end DeRhamReciprocity.N

end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace NonpolarisedMain₃

theorem frOf_of_ex (h : IrreducibleFrameExtension.FrameExistsOfAscent) : FrOf := IrreducibleFrameExtension.frOf_of frameAscends_holds h

theorem xLoopOf_of_steps (hF : AuxiliaryRepStatements.XStepF) (hA : AuxiliaryRepStatements.XStepA) : XLoopOf :=
  IrreducibleFrameExtension.xLoopOf_of (AuxiliaryRepIteration.auxiliaryRepExists_of_base_and_steps AuxiliaryRepBase.xBase hF hA)

theorem xLoopOf_of_stepF (hF : AuxiliaryRepStatements.XStepF) : XLoopOf := xLoopOf_of_steps hF AuxiliaryRepTensorStep.xStepA_holds

end NonpolarisedMain₃

theorem frOf_holds : FrOf := NonpolarisedMain₃.frOf_of_ex IrreducibleFrameExtension.frameExistsOfAscent_holds

theorem xLoopOf_holds : XLoopOf := NonpolarisedMain₃.xLoopOf_of_stepF AuxiliaryRepStatements.xStepF_holds

end DeRhamReciprocity.N

end
end
section

noncomputable section
namespace DeRhamReciprocity.N
open RegularReciprocity (W0)

namespace NonpolarisedMain₂

theorem trN (gal : W0.GaloisRepOfForms False) : TrN := nonpolarisedTransferImplication_holds DeRhamReciprocity.wIn F.galoisNotionsComparison_holds F.automorphicNotionsComparison_holds DeRhamReciprocity.InductionSymmetricPowerTransfer.symIn gal

theorem noBreakOppositeClusters_holds : NoBreakOppositeClusters :=
  SelfDualRegularity.noBreakOppositeClusters_of_localClusterBreak (SeedBreakStatements.localCrystallineClusterBreak_holds fun p _ => DeRhamReciprocity.F.BlockSumRelation.sumLawP_holds (PadicHodge.local_admissibility_laws p))

theorem seedT (l1 : L1W) (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) : InitialAutomorphicRepExists True :=
  sdT_holds DeRhamReciprocity.sharedTransferHypotheses_holds l1 (DeRhamReciprocity.bigAutomorphicHodgeTateRegular_of h0) DeRhamReciprocity.chrX DeRhamReciprocity.AutomorphicTransferProperties.trA.2.2.1 F.separable_charpoly_symProduct_holds DeRhamReciprocity.seedF0

theorem core (gal : W0.GaloisRepOfForms False) : NonpolarisedFillerCore :=
  coreNOf_holds DeRhamReciprocity.jd0 DeRhamReciprocity.jointDensityByDimension_holds F.jointDensityConjugation_holds F.cjL_holds F.separable_charpoly_symProduct_holds F.regM_holds F.symA_holds (trN gal)
    genericityFromPurityAnyMonodromy_holds DeRhamReciprocity.chPure weightsSymmetricTwistProductHyp_holds

end NonpolarisedMain₂

theorem inputs_of_purity_statements (gal : W0.GaloisRepOfForms False) (lift : LiftingChangeOfWeightPure) (l1 : L1W) (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) (geo : NonPolarizableAndCovers.GeoPol2)
    (yw : DeRhamReciprocity.F.BlockInductionStep.YStepZ) (pta : PairWithSeed₂) (secondBlockPure : InducedBlockPureOverP) (blkP : PolarisedBlockPureOverP) (ellP : ExistsEllipticBlockPureOverP) : In where
  sharedTransfer := DeRhamReciprocity.sharedTransferHypotheses_holds
  gal := gal
  unten := RegularReciprocity.w0Red.unten
  unind := RegularReciprocity.w0Red.unind
  seed := NonpolarisedMain₂.seedT l1 h0
  twistDatum₃ := DeRhamReciprocity.AutomorphicTransferProperties.trA.2.2.1
  symmetricPowerProperties₂ := DeRhamReciprocity.symmetricPowerTransfer_holds
  repC := F.symmetricPowerTensor_rep_exists
  jordanTypeFirst := F.jTa_holds
  conjugation_law := F.cjL_holds
  spanD := F.spanD_holds
  sepCj := F.BlockFamilyStatements.sepCj_holds
  jordanTypeHypothesis := jTt_holds
  lefschetzClebschGordan := unipotentClebschGordan_holds
  transferHypothesis := NonpolarisedMain₂.trN gal
  ell := existsEllipticBlockOverCMField_holds gal
  crystallineExactWeights₂ := crEx_two_of geo DeRhamReciprocity.crBox DeRhamReciprocity.jd0 DeRhamReciprocity.jointDensityByDimension_holds
  sphericalLocalCompatibility₃ := DeRhamReciprocity.locZ
  blkL := polarisedBlocks_holds
  ystep := yStepD_ofZ DeRhamReciprocity.avoidFieldsAndWitnesses_holds DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds DeRhamReciprocity.jd0 DeRhamReciprocity.jointDensityByDimension_holds yw
  symA := F.symA_holds
  sepL := separationAndDensity_holds
  chr0 := DeRhamReciprocity.algebraicCharactersSplitOverP_holds
  chp := DeRhamReciprocity.chPure
  fl := DeRhamReciprocity.kFl
  chrN := exists_crystallineCharacterFamily_holds
  indL := inducedRepProperties_holds
  weightsSymmetricTwistProductHyp := weightsSymmetricTwistProductHyp_holds
  localPotDiagonalizable₂ := CrystallinePotDiagonalizableInputs.localPotDiagonalizable_holds
  noBreakOppositeClusters₂ := NonpolarisedMain₂.noBreakOppositeClusters_holds
  core := NonpolarisedMain₂.core gal
  pta := pta
  liftY := lift
  ssl := DeRhamReciprocity.latticesWithEqualReductions_false
  comb := comb_holds
  cycF := F.exists_cyclotomic_subfield_of_degree
  preN := frattini_preN_of_avoidFieldKeepsJointImage DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds
  fldUp := fldUp_holds
  secondBlockPure := secondBlockPure
  ellP := ellP
  blkP := blkP

end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
open RegularReciprocity (W0)

namespace NonpolarisedMain

theorem oneOf : OneOf := OneFillerAssembly.oneOf_of InducedPairPreparation.oneFillerPreparation_holds (FillerDataStatements.auxiliaryFormFromTensorForm_of_uninducedWeightSum UninductionStatements.uninducedWeightSum_holds)

end NonpolarisedMain

theorem inN (gal : W0.GaloisRepOfForms False) (lift : LiftingChangeOfWeightPure) (l1 : L1W) (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) (geo : NonPolarizableAndCovers.GeoPol2)
    (yw : DeRhamReciprocity.F.BlockInductionStep.YStepZ) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (hE : SemistableCompatibility.I.T.EllipticBlockGeneral) : In :=
  inputs_of_purity_statements gal lift l1 h0 geo yw (exists_pair_with_initial_datum hL hX) (inducedBlockPureOverP_of_locS_matX hL hX) (blockProperties_of_jointDensity hL hX DeRhamReciprocity.jd0 DeRhamReciprocity.jointDensityByDimension_holds) (existsEllipticBlockPureOverP_of hE)

theorem potential_automorphy_potCrystalline_of_inputs (gal : W0.GaloisRepOfForms False) (lift : LiftingChangeOfWeightPure) (l1 : L1W) (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) (geo : NonPolarizableAndCovers.GeoPol2)
    (yw : DeRhamReciprocity.F.BlockInductionStep.YStepZ) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (hE : SemistableCompatibility.I.T.EllipticBlockGeneral) : W0.PotentialAutomorphyAll .pcr :=
  potentialAutomorphy_potCrystalline_of₂ (inN gal lift l1 h0 geo yw hL hX hE) DeRhamReciprocity.fdUp_holds frOf_holds xLoopOf_holds
    (NonpolarisedMain.oneOf) (potentialAutomorphyOf_of_addOneFiller UntensorStages.untensoringStep_holds) potCrystallineAutomorphyImplication_holds

end DeRhamReciprocity.N
end
end
