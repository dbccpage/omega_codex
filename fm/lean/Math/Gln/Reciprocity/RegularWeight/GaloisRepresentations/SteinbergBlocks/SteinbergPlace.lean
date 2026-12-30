import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.CyclotomicTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
section

open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.SteinbergPlacePurity
variable {p : ℕ} [Fact p.Prime]

theorem hp_coeff {k : Fld} [NumberField k] [IsCMField k] (w : Pl k) (α : Fin 2 → ℂ) (hq : (SymplecticTransfer.qv w : ℂ) ≠ 0) :
    (UnitaryTraceFormula.NormalizedHeckePolynomial 2 w (Finset.univ.val.map α)).coeff 0 = (SymplecticTransfer.qv w : ℂ) * (α 0 * α 1) := by
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Fin.univ_val_map]
  have e : (SymplecticTransfer.qv w : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) * (SymplecticTransfer.qv w : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) = SymplecticTransfer.qv w := by
    rw [← Complex.cpow_add _ _ hq]
    norm_num
  simp [List.ofFn_succ, Polynomial.coeff_zero_eq_eval_zero]
  linear_combination (α 0 * α 1) * e

omit [Fact p.Prime] in
theorem p_mem {k : Fld} [NumberField k] {w : Pl k} (hw : w ∈ ovP k p) (v : UnitarySimilitudeShimura.Over k w) : (p : Zb) ∈ v.P := by
  have h : (p : 𝓞 k) ∈ v.P.comap (algebraMap (𝓞 k) Zb) := v.ov ▸ hw
  simpa using h

theorem atW (hU : SemistableCompatibility.T.PurityLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hR : EichlerShimuraIwahori.RDw) {k : Fld} [NumberField k] [IsCMField k]
    {ι : Ql p ≃+* ℂ} {w : Pl k} {a : (k →+* ℂ) → Fin 2 → ℤ} {lam : Pl k → Multiset ℂ} {α : Fin 2 → ℂ}
    {r : Rep 2 (Ol p)} (hG : SemistableCompatibility.T.SteinbergPointRep ι w a lam α r) (hw : w ∈ ovP k p)
    (hN : ∀ (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p), PadicHodge.Ind j v.P →
      ∀ R N, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) R N → N ≠ 0)
    (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j v.P) :
    PadicHodge.SSt (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) ∧ SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) ∧
      SemistableCompatibility.IsWeilDelignePure ι 1 (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) := by
  have hs := (hG.sst v).1.2 j hj
  obtain ⟨⟨f, hf⟩, hRD⟩ := hR p k w v (p_mem hw v)
  obtain ⟨-, g₀, hg₀, hd₀, -⟩ := hRD j hj f hf
  obtain ⟨R, J, hWD⟩ := hW.ex 2 _ _ _ hs.1 le_rfl hs
  have hI := ((PadicHodge.weilDeligne_laws (p := p)).cris 2 _ _ R _ hWD).2.1 hs
  have hc := (hG.sst v).2 j hj f hf R _ g₀ hWD hg₀ hd₀
  have hq : (SymplecticTransfer.qv w : ℂ) = ((p : ℂ) ^ f) := by
    rw [PhiModuleTheory.G.ResidueFieldCardinality₂.residueCard_eq_cast, hf]; push_cast; rfl
  have hq0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
    rw [hq]; exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdet : ι (R g₀).det = (SymplecticTransfer.qv w : ℂ) * (α 0 * α 1) := by
    rw [← hp_coeff w α hq0, ← hc, Polynomial.coeff_map, Matrix.det_eq_sign_charpoly_coeff]
    simp
  have hn : ‖ι (R g₀).det‖ = ((p : ℝ) ^ f) ^ (1 : ℤ) := by
    rw [hdet, norm_mul, hG.cen, mul_one, hq, zpow_one, norm_pow, Complex.norm_natCast]
  obtain ⟨h1, h2⟩ := hU.two ι 1 _ _ R _ f g₀ hWD (hN v j hj R _ hWD) hI hg₀ (PhiModuleTheory.G.ResidueFieldCardinality₂.f_pos hf) hd₀ hn
  exact ⟨hs, h2, h1⟩

end SemistableCompatibility.SteinbergPlacePurity
end
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.DegreeOneDensityBrauerNesbitt

theorem spl_ne {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {P : Ideal Zb} {w : Pl k} (hov : TameTaylorWilesSystems.Ov w P)
    (hD : Dec P ≤ Gal k) : AutomorphyLiftingStatement.conjPlace k w ≠ w := by
  have h : PolarisedDeformation.Spl k P := fun g hg => hD (Subgroup.mem_inf.1 hg).1
  have := (PolarisedDeformation.ke.spl_iff k P hov.1).1 h
  rw [NormFunctor.SphericalLevelExistence.pt_v hov hov.1] at this
  exact fun e => this ((UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply _).trans e)

theorem off_fin {k : CharactersWithLocalConditions.Fld} [NumberField k] {E : Set (Pl k)} (hE : E.Finite) (p : ℕ) :
    ∃ B : Finset ℕ, p ∈ B ∧ ∀ (w : Pl k) (P : Ideal Zb), TameTaylorWilesSystems.Ov w P → Off B P → w ∉ E := by
  refine ⟨insert p (hE.toFinset.image fun w => Classical.choose (UnitarySimilitudeShimura.B1.exists_prime_mem w)),
    Finset.mem_insert_self _ _, fun w P hov hO hw => ?_⟩
  obtain ⟨hpr, hm⟩ := Classical.choose_spec (UnitarySimilitudeShimura.B1.exists_prime_mem w)
  exact hO _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, hE.mem_toFinset.2 hw, rfl⟩)) hpr
    ((NormFunctor.SphericalLevelExistence.natCast_mem_iff_of_liesOver₂ hov _).2 hm)

open AutomorphicRepresentationsGL.GaloisRepresentationBasics in
theorem dense1 {k : CharactersWithLocalConditions.Fld} (fd : FiniteDimensional ℚ k) {X : Type} [TopologicalSpace X]
    [T2Space X] {f f' : G → X} (h : ContinuousOn f (Gal k)) (h' : ContinuousOn f' (Gal k)) (B : Finset ℕ)
    (e : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Dec P ≤ Gal k → ∀ φ, IsFrob k P φ → f φ⁻¹ = f' φ⁻¹)
    {g : G} (hg : g ∈ Gal k) : f g = f' g := by
  by_contra ne
  have o := (isOpen_Gal k).mem_nhds hg
  have := ((h g hg).continuousAt o).ne_iff_eventually_ne ((h' g hg).continuousAt o) |>.1 ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  obtain ⟨P, p1, p2, p5, -, φ, p3, p4⟩ := TotallyRealModularity.ChebotarevDegreeOne₃.chebotarevDegreeOne_aux k M (le_sup_left.trans c2) c1 g⁻¹ (inv_mem hg) B
  have := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_ofPred_eq] at this
  exact this (e P p1 p2 p5 φ p3)

open AutomorphicRepresentationsGL.GaloisRepresentationBasics in
theorem iso_tr {k : CharactersWithLocalConditions.Fld} {n l : ℕ} [Fact l.Prime] {R R' : Rep n (Ql l)} (hR : AutomorphicRepresentationsGL.IsRepQ (Gal k) R)
    (hR' : AutomorphicRepresentationsGL.IsRepQ (Gal k) R') (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) R) (s' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) R')
    (tr : ∀ g ∈ Gal k, (R g).val.trace = (R' g).val.trace) : Iso (Gal k) R R' := by
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ (ρ := toH hR.1) (ρ' := toH hR'.1)
    (fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (s' U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

end SemistableCompatibility.DegreeOneDensityBrauerNesbitt

namespace SemistableCompatibility
open SemistableCompatibility.DegreeOneDensityBrauerNesbitt

theorem matchingOfSplitPlaces_of (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : SemistableCompatibility.T.MatchingOfSplitPlaces := by
  intro k _ _ p _ ι N P a r hN hC hS hr hss hsp
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hC.2.2⟩, hC.2.1⟩
  obtain ⟨r0, hr0, hss0, -, hfr⟩ := hG k p ι N P hN rc
  obtain ⟨B, hpB, hB⟩ := off_fin (eventually_cofinite.1 hsp) p
  have hpO : ∀ (w : Pl k) (Q : Ideal Zb), TameTaylorWilesSystems.Ov w Q → Off B Q → w ∉ ovP k p := fun w Q hov hO h =>
    hO p hpB Fact.out ((NormFunctor.SphericalLevelExistence.natCast_mem_iff_of_liesOver₂ hov p).2 h)
  have hsp' : ∀ (w : Pl k) (Q : Ideal Zb), TameTaylorWilesSystems.Ov w Q → Off B Q → cP w ≠ w →
      (P.loc w).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))) := by
    intro w Q hov hO hc
    by_contra hn
    exact hB w Q hov hO fun h => hn (h hc)
  have tr : ∀ g ∈ Gal k, (gen r0 g).val.trace = (gen r g).val.trace := fun g hg => by
    refine dense1 inferInstance (f := fun g => (gen r0 g).val.trace) (f' := fun g => (gen r g).val.trace)
      (continuous_id.matrix_trace.comp_continuousOn (NormFunctor.AutomorphyLiftingRepresentations.isRepQ_gen_of_isRep hr0).2)
      (continuous_id.matrix_trace.comp_continuousOn (NormFunctor.AutomorphyLiftingRepresentations.isRepQ_gen_of_isRep hr).2) B (fun Q hQ hO hD φ hφ => ?_) hg
    have hov : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt k Q hQ).v Q := ⟨hQ, rfl⟩
    obtain ⟨hs, hf⟩ := hsp' _ Q hov hO (spl_ne hov hD)
    have e1 := (hfr _ ⟨Q, hQ, hov.2.symm⟩ (hpO _ Q hov hO) hs).2 φ hφ
    have e2 := (hf ⟨Q, hQ, hov.2.symm⟩).2 φ hφ
    have := Polynomial.map_injective _ ι.toRingHom.injective (e1.trans e2.symm)
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, this]
  obtain ⟨X, hX⟩ := iso_tr (NormFunctor.AutomorphyLiftingRepresentations.isRepQ_gen_of_isRep hr0) (NormFunctor.AutomorphyLiftingRepresentations.isRepQ_gen_of_isRep hr) hss0 hss tr
  refine ⟨hr, B, fun Q hQ hO => ?_⟩
  let w : Pl k := (PolarisedDeformation.pt k Q hQ).v
  have hov : TameTaylorWilesSystems.Ov w Q := ⟨hQ, rfl⟩
  have hsw : (P.loc w).Sph := by
    by_cases hc : cP w = w
    · exact hS w hc
    · exact (hsp' w Q hov hO hc).1
  refine ⟨⟨hQ, hsw⟩, ?_⟩
  have := hfr w ⟨Q, hQ, hov.2.symm⟩ (hpO w Q hov hO) hsw
  rw [← NormFunctor.AutomorphyLiftingRepresentations.hp_eq hN P hov]
  exact DworkFamily.SatakeParameterLemmas.frobCharpoly_integral_lift ι hX (NormFunctor.AutomorphyLiftingRepresentations.unram_gen this.1) this.2
end SemistableCompatibility
end
end
