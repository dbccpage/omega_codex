import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Main

open NumberField IsDedekindDomain

namespace ReciprocityAllWeights.GaloisConjugates

open SymmetricPowerDeduction.Loc FontaineMazurTheory.Automorphy.Parameters

section

variable {x : WeilDeligneTheory.Pt} {n : ℕ}

theorem Z_of_N (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (h : V.N = 0) (t) {g} (hg : g ∈ x.W) : WeilDeligneTheory.Z x V.par t g = (V.ρ ⟨g, hg⟩).trace := by
  rw [WeilDeligneTheory.P.par_N0 V h, WeilDeligneTheory.invariant_parameterOfCharacter WeilDeligneTheory.weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]

theorem unr_map (γ : ℂ ≃+* ℂ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (h : Unr (l := WeilDeligneTheory.locOf x) V.par) :
    Unr (l := WeilDeligneTheory.locOf x) (V.map γ.toRingHom).par ∧ sat (l := WeilDeligneTheory.locOf x) (V.map γ.toRingHom).par = (sat (l := WeilDeligneTheory.locOf x) V.par).map γ := by
  have zero : V.N = 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.N_iff V).2 fun a ha => (h a ha).1
  have zero' : (V.map γ.toRingHom).N = 0 := (congrArg (Matrix.map · γ.toRingHom) zero).trans (Matrix.map_zero _ γ.map_zero)
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of_Z (Multiset.forall_mem_map_iff.2 fun z hz => γ.map_ne_zero_iff.2 (AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_ne h z hz)) fun t g hg => ?_
  refine (Z_of_N _ zero' t hg).trans (.trans (b := γ (V.ρ ⟨g, hg⟩).trace) (by rw [AddMonoidHom.map_trace]; rfl) ?_)
  rw [(Z_of_N V zero t hg).symm.trans (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_unr h t hg), map_multiset_sum, Multiset.map_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => map_zpow₀ γ z _)

theorem unr_shift_map (γ : ℂ ≃+* ℂ) (m : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (h : Unr (shift (l := WeilDeligneTheory.locOf x) m V.par)) :
    Unr (shift (l := WeilDeligneTheory.locOf x) m (V.map γ.toRingHom).par) ∧
      sat (shift (l := WeilDeligneTheory.locOf x) m (V.map γ.toRingHom).par) = (sat (shift (l := WeilDeligneTheory.locOf x) m V.par)).map γ := by
  obtain ⟨a, b⟩ := unr_map γ V (SymmetricPowerDeduction.Loc.unr_shift.1 h)
  have q : (WeilDeligneTheory.locOf x).q ≠ 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos x).ne'
  refine ⟨SymmetricPowerDeduction.Loc.unr_shift.2 a, ?_⟩
  refine (SymmetricPowerDeduction.Loc.sat_shift q _ _).trans (((congrArg (Multiset.map _) b).trans ?_).trans (congrArg (Multiset.map γ) (SymmetricPowerDeduction.Loc.sat_shift q _ _).symm))
  refine (Multiset.map_map ..).trans (.trans ?_ (Multiset.map_map ..).symm)
  refine Multiset.map_congr rfl fun z _ => ?_
  change γ z * (((x.q : ℕ) : ℝ) : ℂ) ^ (-(((m : ℕ) : ℝ) : ℂ)) = γ (z * (((x.q : ℕ) : ℝ) : ℂ) ^ (-(((m : ℕ) : ℝ) : ℂ)))
  rw [Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast, map_mul, map_inv₀, map_pow, map_natCast]

theorem norm_of_mem_sat {φ : WeilDeligneTheory.Par x} (h : Unr φ) {s : ℝ} (exponent : ∀ a ∈ φ, a.2 = s) : ∀ z ∈ sat φ, ‖z‖ = (x.q : ℝ) ^ (-s) := by
  refine Multiset.forall_mem_map_iff.2 fun a ha => ?_
  have one : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := (h a ha).2.norm WeilDeligneTheory.weil x
  change ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * (((x.q : ℕ) : ℝ) : ℂ) ^ (-((a.2 : ℝ) : ℂ))‖ = _
  rw [norm_mul, one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos x), exponent a ha, Complex.neg_re, Complex.ofReal_re]

end

variable [Correspondence] {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}

theorem unr_of_hecke {α} (h : AutomorphicRepresentationsGL.HeckeM (P.loc v) α) : Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) ∧ sat (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) = AutomorphicRepresentationsGL.ms α :=
  AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP Correspondence.supercuspidal) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ P v).1.1 h

theorem hecke_of_unr (h : Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P)) : ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α :=
  RankinSelbergTheory.hecke_ex (LocalCoefficients.locF_holds _ _ P v).1.1 ((LocalCoefficients.Det.parOps Correspondence.supercuspidal r (WeilDeligneTheory.ptV F v) P).2.2.2.2.2.1.2 h)

end ReciprocityAllWeights.GaloisConjugates
