import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.SchurNondegeneratePairing
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.SphericalGeneration
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
section
open scoped NumberField Classical Pointwise
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusPolynomialIso

theorem iso_of {k : Fld} [NumberField k] [IsCMField k] {N l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    {r r' : Rep N (Ol l)} (hr : IsRep (Gal k) r) (hr' : IsRep (Gal k) r') (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r))
    (s' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r'))
    (hR : ∃ R : Finset (AdelicSymplecticBasics.Pl k), ∀ w ∉ R, ∀ v : UnitarySimilitudeShimura.Over k w, (l : Zb) ∉ v.P →
      ∃ H, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r H ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r' H) : Iso (Gal k) (gen r) (gen r') := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨B, hB1, hB2, hB3⟩ := UnitarySimilitudeShimura.E.primes_of R {l}
  have hlB : l ∈ B := hB2 l (Finset.mem_singleton_self _) Fact.out
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have tr : ∀ g ∈ Gal k, (gen r g).val.trace = (gen r' g).val.trace := by
    intro g hg
    by_contra ne
    have h1 : ContinuousOn (fun g => (gen r g).val.trace) (Gal k) :=
      continuous_id.matrix_trace.comp_continuousOn hr.2
    have h2 : ContinuousOn (fun g => (gen r' g).val.trace) (Gal k) :=
      continuous_id.matrix_trace.comp_continuousOn hr'.2
    have o := (isOpen_Gal k).mem_nhds hg
    have := ((h1 g hg).continuousAt o).ne_iff_eventually_ne ((h2 g hg).continuousAt o) |>.1 ne
    have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
    have := c.tendsto (by rwa [one_mul])
    obtain ⟨Nn, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
    have := hN
    obtain ⟨M, fdM, hkM, hM⟩ := CharactersWithLocalConditions.exists_normal (k ⊔ Nn)
    obtain ⟨P, hP, hB, -, φ, hφ, hφg⟩ := hC k M fdM ⟨le_sup_left.trans hkM, fun x _ h hh => hM x h hh⟩
      g⁻¹ (inv_mem hg) B hB1
    have h3 := hs (Gal_anti (le_sup_right.trans hkM) hφg)
    simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_ofPred_eq] at h3
    apply h3
    have := hP
    obtain ⟨H, f1, f2⟩ := hR (placeUnderMaximalIdeal₃ k P) (hB3 P hB) ⟨P, hP, rfl⟩ (hB l hlB)
    have e := Polynomial.map_injective _ ι.toRingHom.injective ((f1.2 φ hφ).trans (f2.2 φ hφ).symm)
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  have hh : ∀ ρ : Rep N (Ol l), IsRep (Gal k) ρ → IsHom (Gal k) (gen ρ) := fun ρ h a ha b hb => by
    simp [gen, h.1 a ha b hb]
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ρ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hh r hr)) (ρ' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hh r' hr'))
    (fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (s' U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

end EichlerShimuraIwahori.FrobeniusPolynomialIso
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.ConjSelfDualApproximant

theorem csd_of_apx (hC : ConjugateSelfDualPolarisation) (hG : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {n : ℕ} {P : Cusp k (Fin (n + 1))} {r : Rep (n + 1) (Ol p)}
    (hA : IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r) : UnitarySimilitudeShimura.IsConjugateSelfDual k r := by
  obtain ⟨-, -, -, -, hP, hr1, hr2, hr3⟩ := hA
  have hN : 0 < n + 1 := n.succ_pos
  obtain ⟨r0, h1, h2, h3, h4⟩ := hG k p ι (n + 1) P hN hP
  have hs := (hC k p ι (n + 1) P r hN hP).1
  have fR := ((eventually_cofinite.1 hr3).union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).union (eventually_cofinite.1 hs)
  have iso : Iso (Gal k) (gen r) (gen r0) := FrobeniusPolynomialIso.iso_of ι hr1 h1 hr2 h2
    ⟨fR.toFinset, fun w hw v _ => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hw
      exact ⟨_, hw.1.1 v, h4 w v hw.1.2 hw.2⟩⟩
  exact (hC k p ι (n + 1) P r hN hP).2 hr1 hr2 fun w v hw hsp => HeckePolynomialLimits.frob_iso ι iso (h4 w v hw hsp)

end EichlerShimuraIwahori.ConjSelfDualApproximant
end
end
section
open scoped NumberField Matrix
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace EichlerShimuraIwahori.ComplexConjugationPairing
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem conj_gal {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal k) :
    c * g * c ∈ Gal k := by
  have cc : c * c = 1 := PolarisedDeformation.df3.conj_sq hc
  obtain ⟨φ, hφ⟩ := hc
  have hck : ∀ x ∈ k, c x ∈ k := by
    intro x hx
    rw [← UnitarySimilitudeShimura.E.cc_eq' hφ ⟨x, hx⟩]
    exact (IsCMField.complexConj k ⟨x, hx⟩).2
  refine mem_Gal.2 fun x hx => ?_
  have e1 : (c * g * c) x = c (g (c x)) := rfl
  rw [e1, mem_Gal.1 hg _ (hck x hx)]
  show (c * c) x = x
  rw [cc]
  rfl

theorem eps_conj_involution {c : G} (cc : c * c = 1) (g : G) : eps p (c * g * c) = eps p g := by
  have := GaloisComparison.eps_conj p c g
  rwa [inv_eq_of_mul_eq_one_right cc] at this

theorem pair_of {k : Fld} [NumberField k] [IsCMField k] {r : Rep N (Ol p)} (hI : Irr (Gal k) (gen r))
    (hodd : Odd N) (hcs : UnitarySimilitudeShimura.IsConjugateSelfDual k r) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) :
    ∃ J : Matrix (Fin N) (Fin N) (Ql p), Jᵀ = J ∧ J.det ≠ 0 ∧
      ∀ g ∈ Gal k, eps p g ^ AutomorphyLifting.E.hf N • ((gen r g).valᵀ * J * (gen r (c * g * c)).val) = J := by
  have cc : c * c = 1 := PolarisedDeformation.df3.conj_sq hc
  obtain ⟨X, hX⟩ := hcs c hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  simp only [hci] at hX
  have hXs : X.valᵀ = X.val := SchurSymmetricPairing.symPair hodd hI (fun g => c * g * c) (fun g hg => conj_gal hc hg)
    (fun g _ => by
      calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
        _ = g := by rw [cc, one_mul, mul_one])
    (fun g => eps p g ^ (N - 1)) (fun g _ => by simp only [eps_conj_involution cc])
    (fun g => pow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne g)) X hX
  have hXi : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨(X⁻¹).val, ?_, ((Matrix.isUnit_iff_isUnit_det _).1 (X⁻¹).isUnit).ne_zero, fun g hg => ?_⟩
  · rw [Matrix.coe_units_inv, Matrix.transpose_nonsing_inv, hXs]
  · have hU : IsUnit (X.val * (gen r g).valᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).mul ((Matrix.isUnit_iff_isUnit_det _).1 (gen r g).isUnit)
    apply hU.mul_right_cancel
    simp only [AutomorphyLifting.E.hf, zpow_natCast]
    calc eps p g ^ (N - 1) • ((gen r g).valᵀ * (X⁻¹).val * (gen r (c * g * c)).val) * (X.val * (gen r g).valᵀ)
        = (gen r g).valᵀ * (X⁻¹).val * (eps p g ^ (N - 1) • ((gen r (c * g * c)).val * X.val * (gen r g).valᵀ)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (gen r g).valᵀ := by rw [hX g hg, Matrix.mul_assoc, hXi, Matrix.mul_one]
      _ = (X⁻¹).val * (X.val * (gen r g).valᵀ) := by rw [← Matrix.mul_assoc, hXi, Matrix.one_mul]

end EichlerShimuraIwahori.ComplexConjugationPairing
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp Fixes)
noncomputable section
namespace EichlerShimuraIwahori.IwahoriConjugatePlace

abbrev triv0 {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 0) v) :=
  ⟨ℂ, 1⟩

theorem gl_fin_zero_eq_one {R : Type} [CommRing R] (g : GL (Fin 0) R) : g = 1 := Subsingleton.elim _ _

theorem isLoc0 {K : Fld} [NumberField K] (π : Cusp K (Fin 0)) (v : AdelicSymplecticBasics.Pl K) : π.IsLoc v (triv0 v) := by
  obtain ⟨-, μ, D, -, -, hC⟩ := π.2
  have hne : π.1 ≠ ⊥ := by
    intro h
    apply hC.2.1
    rw [h, Submodule.map_bot]
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hne
  refine ⟨⟨fun ξ => by simp, ?_⟩, ?_⟩
  · refine ⟨(inferInstance : Nontrivial ℂ), fun W _ => ?_⟩
    exact eq_bot_or_eq_top W
  · refine ⟨LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) f, ?_, fun y => ?_, fun g y => ?_⟩
    · intro h
      apply hf0
      have := LinearMap.congr_fun h (1 : ℂ)
      simpa using this
    · show y • f ∈ π.1
      exact π.1.smul_mem y hf
    · rw [gl_fin_zero_eq_one g, map_one, map_one]
      funext x
      simp [SymplecticTransfer.rt]

theorem fix0 {K : Fld} [NumberField K] (π : Cusp K (Fin 0)) (v : AdelicSymplecticBasics.Pl K) (J : Subgroup (AutomorphicComparison.GLv (Fin 0) v)) :
    Fixes (π.loc v) J := by
  have h := Classical.epsilon_spec (p := π.IsLoc v) ⟨_, isLoc0 π v⟩
  obtain ⟨-, j, hj, -, -⟩ := h
  obtain ⟨y, hy⟩ := not_forall.1 fun h' => hj (LinearMap.ext fun y => by simpa using h' y)
  refine ⟨y, fun e => hy (by rw [e]; exact j.map_zero), fun k _ => ?_⟩
  rw [gl_fin_zero_eq_one k]
  show (π.loc v).π 1 y = y
  rw [map_one]
  rfl

theorem iwahori_of_rank_zero {K : Fld} [NumberField K] (π : Cusp K (Fin 0)) {Q : Ideal Zb} (hQ : Q.IsMaximal) : PolarisedDeformation.HasIwahoriFixedVector π Q :=
  ⟨hQ, fix0 π _ _⟩

theorem solubleBaseChange_iwaC_holds : EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace := by
  intro K _ m π Q c conjSelfDual₂ hc hI
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact iwahori_of_rank_zero π (WeilDeligneTheory.max_smul c hI.1)
  · exact PolarisedDeformation.kb.iwa_smul AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂ hm conjSelfDual₂ (PolarisedDeformation.kb.conj_mem hc) hI

end EichlerShimuraIwahori.IwahoriConjugatePlace

end
end
section
open scoped NumberField
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace EichlerShimuraIwahori

theorem bcLat (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (hC : UnitaryTraceFormula.ConjugateSelfDualPolarisation) : EichlerShimuraIwahori.SolubleBaseChangeStatements.LatticeSymmetricPairingExists := by
  intro k _ _ p _ ι n P r hA hS
  have hcs := ConjSelfDualApproximant.csd_of_apx hC hG ι hA
  have hr : IsRep (Gal k) r := hA.2.2.2.2.2.1
  have hI : Irr (Gal k) (gen r) := hS k inferInstance le_rfl
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcC : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
  obtain ⟨J, hJs, hJd, hrel⟩ := ComplexConjugationPairing.pair_of hI hA.2.1 hcs hcC
  obtain ⟨S, X, C, hgen, hIP⟩ := SelfDualLatticeExistence.latSd r hr J hJs hJd (PolarisedDeformation.df3.conj_sq hcC)
    (fun g hg => ComplexConjugationPairing.conj_gal hcC hg) hrel
  exact ⟨S, X⁻¹, c, C⁻¹, fun g hg => by rw [hgen g hg, inv_inv], hcC, FramedDeformation.InversePolarization.isSymmetricPerfectPairing_inv le_rfl hIP⟩

theorem iwahoriCharpoly_holds : EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace := IwahoriConjugatePlace.solubleBaseChange_iwaC_holds

end EichlerShimuraIwahori

end
end
