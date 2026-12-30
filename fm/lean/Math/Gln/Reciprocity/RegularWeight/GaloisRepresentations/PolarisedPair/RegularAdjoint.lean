import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Substatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.GluingWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TensorProductIrreducibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace SymmetricPowerFillerAssembly
open GrothendieckMonodromyStatements
variable {p n : ℕ} [Fact p.Prime]

theorem symP_of (du : DualUnip) (mo : GrothendieckMonodromyUnipotent) : PolarisedSymmetricTypes := by
  intro p n _ K e r hK hr polarization_condition c hc P hP hp
  obtain ⟨N, τ, hN, -, hnil, hY⟩ := mo p n K r hK hr P hP hp
  obtain ⟨Y, hY0⟩ := du p n (gen r τ) hnil
  obtain ⟨J, -, hJd, hJ⟩ := polarization_condition c hc
  let JG : GL (Fin n) (Ql p) := Matrix.GeneralLinearGroup.mkOfDetNeZero J hJd
  refine ⟨N, Y * JG, hN, fun g hg => ?_⟩
  have hgI : g ∈ Ine P := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).1
  have hgK : g ∈ Gal K := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).2
  have he : eps p g = 1 := DworkFamily.PolarisedTypeConjugation.cyclotomicChar_eq_one_of_mem_inertia₂ hP hp hgI
  have h1 : (gen r g).valᵀ * J * (gen r (c * g * c)).val = J := by
    have := hJ g hgK
    rwa [he, one_zpow, one_smul] at this
  have h2 := hY Y hY0 g hg
  have h3 : ((gen r g)⁻¹).valᵀ * (gen r g).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have key : (gen r g).val * Y.val * J = Y.val * J * (gen r (c * g * c)).val := by
    calc (gen r g).val * Y.val * J = Y.val * ((gen r g)⁻¹).valᵀ * J := by rw [h2]
      _ = Y.val * ((gen r g)⁻¹).valᵀ * ((gen r g).valᵀ * J * (gen r (c * g * c)).val) := by rw [h1]
      _ = Y.val * (((gen r g)⁻¹).valᵀ * (gen r g).valᵀ) * J * (gen r (c * g * c)).val := by
        simp only [Matrix.mul_assoc]
      _ = Y.val * J * (gen r (c * g * c)).val := by rw [h3, Matrix.mul_one]
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  simp only [Units.val_mul]
  show (gen r g).val * (Y.val * J) = Y.val * J * (gen r (c * g * c)).val
  rw [← Matrix.mul_assoc, key]

theorem potCrystallineClasses_of (geo : RegularPotCrystallineDictionary) (wpol : PolarisedClassCrystalline) (wsym : PureSymmetricMonodromyClass) : PotCrystallineClasses := by
  intro T sp fil
  constructor
  · intro p n _ ι μ K ρ r hn hK hMu hreg hirr hcls hr hiso
    obtain ⟨hu, hpc, hrh, hih⟩ := geo T p n μ K ρ r hn hK hreg hirr hr hiso
    obtain ⟨hw, hps⟩ := wpol T p n ι μ K ρ r hn hK hreg hirr hcls hr hiso
    have hs : ConjugateMonodromyAgrees K r := sp p n K _ r hK hr hps
    refine ⟨AutomorphyLifting.E.hf n, fun _ => hps, fun Y hY => ?_⟩
    obtain ⟨c, L, M, hL, hM, σ, θ, a, χ, W, ν, B, π, hc, e1, e2, hd, hm, hp⟩ :=
      fil p n ι K Y (AutomorphyLifting.E.hf n) μ r hn hK hMu hY hr hu hpc hrh hw hih hs
    exact ⟨c, L, M, hL, hM, σ, θ, a, χ, W, ν, B, π, hc, e1, e2, hd, hm.gen, fun _ => hp hps⟩
  · intro p n _ ι μ K ρ r hn hK hMu hreg hirr hcls hr hiso
    obtain ⟨hu, hpc, hrh, hih⟩ := geo T p n μ K ρ r hn hK hreg hirr hr hiso
    obtain ⟨e, hw, hs⟩ := wsym T p n ι μ K ρ r hn hK hreg hirr hcls hr hiso
    refine ⟨e, fun h => h.elim, fun Y hY => ?_⟩
    obtain ⟨c, L, M, hL, hM, σ, θ, a, χ, W, ν, B, π, hc, e1, e2, hd, hm, -⟩ :=
      fil p n ι K Y e μ r hn hK hMu hY hr hu hpc hrh hw hih hs
    exact ⟨c, L, M, hL, hM, σ, θ, a, χ, W, ν, B, π, hc, e1, e2, hd, hm.gen, fun h => h.elim⟩
end SymmetricPowerFillerAssembly
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace RegularWeightDescent
variable {p n : ℕ} [Fact p.Prime]

theorem exists_cuspidal_base_case_of_irreducible (T : SharedTransferHypotheses) {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] [NumberField L] {μ : HodgeTateWeightFamily p}
    {S : Rep n (Ol p)} {π : Cusp K (Fin n)} (hn : 1 < n) (hK : Fd K) (A : Aut K ι (AutomorphyLifting.E.hf n) μ S π)
    (sph : IsSphericalOverP p π) (hKL : K ≤ L) (hL : Fd L) (bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p n L) (irr : Irr (Gal L) (gen S)) :
    ∃ (wt : (L →+* ℂ) → Fin n → ℤ) (π' : Cusp L (Fin n)), FramedDeformation.Seed False L ι wt π' S := by
  obtain ⟨π', A', hsph⟩ := T.bc p n ι K L (AutomorphyLifting.E.hf n) μ S π (by omega) hK hL hKL A irr
  obtain ⟨wt, hwt⟩ := FramedDeformation.CrystallineLiftingExtension.ra hn ι A'
  exact ⟨wt, π', ⟨hn, bf, A'.conjSelfDual₂, hwt, A'.att, fun P hP hl => by simpa [FramedDeformation.Lvl] using hsph P hP (sph P hP hl)⟩⟩

theorem exists_regular_potCrystalline_weights_of_iso {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] {μ : HodgeTateWeightFamily p} {R S : Rep n (Ol p)} {π : Cusp K (Fin n)}
    (hn : 1 < n) (hK : Fd K) (cb : CrystallineOverP₂) (A : Aut K ι (AutomorphyLifting.E.hf n) μ R π) (sph : IsSphericalOverP p π)
    (irr : Irr (Gal K) (gen R)) (hS : IsRep (Gal K) S) (iso : Iso (Gal K) (gen R) (gen S)) (hKL : K ≤ L)
    (fL : FiniteDimensional ℚ L) (reg : FramedDeformation.RegAt L S) : ∃ ν, IsPotCrystallineWithWeights K ν R ∧ DworkFamily.IsRegularHodgeTate n ν := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have c := fun (P : Ideal Zb) (hP : P.IsMaximal) (hl : (p : Zb) ∈ P) =>
    cb p n ι K μ R π hn hK A irr P hP hl (sph P hP hl)
  obtain ⟨ν, hν⟩ := DeRhamReciprocity.WeightFamilyOverP.WeightsOverPGlue.x_holds p n K R fK fun P hP hl =>
    ⟨(c P hP hl).1, (c P hP hl).2.imp fun M h => h.1⟩
  refine ⟨ν, hν, fun j => ?_⟩
  obtain ⟨P, hP, hl, hj⟩ := (PadicHodge.trans p).ind j
  obtain ⟨h, hdr, hreg⟩ := reg P hP hl
  have atK : LocalLiftingRing.At p K P := ⟨fK, hP, hl⟩
  have atL : LocalLiftingRing.At p L P := ⟨fL, hP, hl⟩
  have le : loc L P ≤ loc K P := inf_le_inf_left _ (AutomorphicRepresentationsGL.gal_anti hKL)
  have kl : loc K P ≤ Gal K := fun g hg => (Subgroup.mem_inf.1 hg).2
  have repK : IsRep (loc K P) R :=
    ⟨fun a ha b hb => A.att.1.1 a (kl ha) b (kl hb), A.att.1.2.mono kl⟩
  have repL : IsRep (loc L P) S :=
    ⟨fun a ha b hb => hS.1 a (kl (le ha)) b (kl (le hb)), hS.2.mono (le.trans kl)⟩
  have isoL : Iso (loc L P) (gen R) (gen S) := iso.imp fun X hX g hg => hX g (kl (le hg))
  have d1 : PadicHodge.D.dR n p L P S ν := (PadicHodge.laws'.res n p K L P R S atK atL le repK repL isoL).2 ν (hν P hP hl).2
  have e := (PadicHodge.laws'.uniq n p L P S h ν atL repL hdr).1 d1 j hj
  rw [← e]
  exact hreg j hj

theorem regAd : RegAd := by
  intro T ssl cb h0 p n _ ι K _ μ R π hn hK A sph pol span gnr
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have hR : IsRep (Gal K) R := A.att.1
  obtain ⟨S, S', hS, hS', iS, iS', cg⟩ := ssl p n K (AutomorphyLifting.E.hf n) R R hK hR hR (fun _ => ⟨pol, pol⟩) (fun g _ => rfl)
  obtain ⟨uT, spT, -, gnT, polT, autT, unrA, -⟩ := T.isoL p n ι K R R S S (by omega) hS hS hR iS iS hK
  obtain ⟨c, X, -, cc, ip, -, -⟩ := cg.2 trivial
  have cgS : ResiduallyCongruentWithPairings True K (AutomorphyLifting.E.hf n) S S := ⟨fun g _ => rfl, fun _ => ⟨c, X, X, cc, ip, ip, rfl⟩⟩
  have off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P S S ∧ IsPotentiallyGenericAt K P S := fun P hP hp =>
    ⟨⟨K, 1, fK, fun g _ => by simp⟩, gnT P (gnr P hP hp)⟩
  obtain ⟨L, nfL, hKL, -, fdL, bf, kp⟩ := TowerKeepingPolarisation.exists_tower_keeping_pair T hK hS hS
  have fL : FiniteDimensional ℚ L := fdL.1.fd
  have p0 := TowerKeepingPolarisation.polarised_pair_of_tower_keeps hS hS (uT (unrA _ _ _ A)) cgS (spT span) off hKL fL kp
  have irr : Irr (Gal L) (gen S) := FramedDeformation.IrreducibleOfSpan.irr_of_span (fun h hh => (Subgroup.mem_inf.1 hh.1).1) p0.big'
  obtain ⟨wt, π', sd⟩ := exists_cuspidal_base_case_of_irreducible T hn hK (autT _ _ _ A) sph hKL fdL bf irr
  have rel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → FramedDeformation.RelAt P S S := fun P hP hl => by
    obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hl
    exact ⟨j, hj, Relation.ReflTransGen.refl⟩
  obtain ⟨-, rg⟩ := h0 p n L ι wt π' S S sd p0 rel
  have irrR : Irr (Gal K) (gen R) := FramedDeformation.IrreducibleOfSpan.irr_of_span (fun g hg => hg.1.1) span.1
  exact exists_regular_potCrystalline_weights_of_iso hn hK cb A sph irrR hS iS hKL fL rg
end RegularWeightDescent
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity

theorem symP_holds : PolarisedSymmetricTypes := SymmetricPowerFillerAssembly.symP_of GrothendieckMonodromyStatements.dualUnip_holds GrothendieckMonodromyStatements.grothendieckMonodromyUnipotent_holds

theorem potCrystallineClasses_holds : PotCrystallineClasses :=
  SymmetricPowerFillerAssembly.potCrystallineClasses_of RegularCrystallineDictionary.geoCr CrystallinePolarisedWeights.wPolCr CrystallineSymmetricMonodromy.wSymCr

theorem regAd_holds : RegAd := RegularWeightDescent.regAd

end DeRhamReciprocity

end
