import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.AddingPlace
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace EigensystemDegree
open UnitaryHarmonicStatements LevelExtensionByPlace CohomologyTransport
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
def HasSphericalEigenvectorOfDegree (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) (S : Finset (Pl E)) (θ : T → ℂ) (y : M.Y) :
    Prop :=
  InV u L h k y ∧ y ≠ 0 ∧ ∀ t w n, w ∉ S → SphOp a w n t → M.π.asAlgebraHom (lift u (a.op t)) y = θ t • y
abbrev NoLowDegreeAtWeight (l : UnitaryWeight E) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (S : Finset (Pl E))
    (θ : T → ℂ) (v : Pl E) : Prop := NoLowF a (matRep l.ρ) S θ v
theorem noLowF_tr {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (UUq E) V) (hC : CohIso)
    (e : V ≃ₗ[ℂ] ((∀ i, Fin (l.d i)) → ℂ)) (he : ∀ γ v, e (ρ γ v) = l.ρ γ *ᵥ e v) {L : Level ℂ (UUa E)} {T : Type} [CommRing T]
    [Algebra ℂ T] {a : L.Act T} {S : Finset (Pl E)} {θ : T → ℂ} {v : Pl E} (nl : NoLowF a ρ S θ v) :
    NoLowDegreeAtWeight l a S θ v := by
  obtain ⟨L', T', i1, i2, a', hL, h1, h2, h3, I, pl, n, t, t', hp, hz⟩ := nl
  refine ⟨L', T', i1, i2, a', hL, h1, h2, h3, I, pl, n, t, t', hp, fun k hk x hx => ?_⟩
  obtain ⟨f⟩ := coh_tr hC a' ρ (matRep l.ρ) (rationalToAdelicUnitary₂ E) e he k
  have := hz k hk (f.symm x) fun p => by rw [← map_smul, hx p, map_smul]
  simpa using this
theorem coh_trW (hC : CohIso) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (UUq E) V)
    (e : V ≃ₗ[ℂ] ((∀ i, Fin (l.d i)) → ℂ)) (he : ∀ γ v, e (ρ γ v) = l.ρ γ *ᵥ e v) {L : Level ℂ (UUa E)} {T : Type} [CommRing T]
    [Algebra ℂ T] (a : L.Act T) (k : ℕ) : Nonempty (coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k ≃ₗ[T] coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) k) :=
  coh_tr hC a ρ (matRep l.ρ) (rationalToAdelicUnitary₂ E) e he k
variable {u : UnitaryGroupDatum l} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} {L : Level ℂ (UUa E)}
theorem low_absurd (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (md : IsDeRhamModel u h) {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T]
    {a : L.Act T} (hl : UnitaryProductLevel L S) (ty : ∃ w ∈ S, TypeAt L w) {k : ℕ} {θ : T → ℂ} {y : M.Y} (e : HasSphericalEigenvectorOfDegree u a h k S θ y)
    {v : Pl E} (hv : v ∉ S) (hs : cP v ≠ v) (nl : NoLowDegreeAtWeight l a S θ v)
    (hk : k < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) : False := by
  obtain ⟨L', T', _, _, a', hL, h1, h2, h3, I, pl, n, t, t', hp, hz⟩ := nl
  have hl' := lev_ext hO hl hv hs hL h1 h2 h3
  obtain ⟨w, hw, tw⟩ := ty
  have ty' := type_ext hl hw hv hL h1 h3 tw
  obtain ⟨ψ, hψ⟩ := md L' _ T' a' hl' ⟨w, by simp [hw], ty'⟩ k
  have iy := iso_res e.1.1 hL h3
  have vy : InV u L' h k y := ⟨iy, e.1.2⟩
  refine e.2.1 (hψ.inj y vy (hz k hk (ψ y) fun p => ?_))
  rw [← hψ.hk _ y vy, sph_same lu e.1.1 iy (hp p).2.2.2.1 (hp p).2.2.2.2, e.2.2 _ _ _ (hp p).1 (hp p).2.2.2.1, hψ.smul _ y vy]
theorem degQ (H : Hyps) (hB : UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r)) {i I} (hm : u.IsHarmonicModule M i I h) (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (md : IsDeRhamModel u h)
    {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} (hl : UnitaryProductLevel L S) (ty : ∃ w ∈ S, TypeAt L w)
    {k : ℕ} {θ : T → ℂ} {y : M.Y} (e : HasSphericalEigenvectorOfDegree u a h k S θ y) {v : Pl E} (hv : v ∉ S) (hs : cP v ≠ v)
    (nl : NoLowDegreeAtWeight l a S θ v) : k = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, in1, -, -, -, -, -, -, -, -, -, -, lu⟩ := H
  have hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics := in1.1.2.2.1
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact low_absurd hO lu md hl ty e hv hs nl lt
  obtain ⟨st, s, hst⟩ := LocallySymmetricDeRham.ConjugateHodgeStar.star_of LocallySymmetricDeRham.star_holds u.ι
  have hH := Harm.of u.w u.g hm.harm
  obtain ⟨P, pe, pi, pp⟩ := TensorStarDegree.star_end hst hH
  refine low_absurd hO lu md hl ty (k := Fintype.card u.ι - k) (y := P y)
    ⟨⟨LocallySymmetricDeRham.HarmonicModuleDecomposition.iso_eqv pe e.1.1, TensorStarDegree.star_phiModuleDegree hst hH hm.rep pp e.1.2⟩, fun z => e.2.1 (pi (by rw [z, map_zero])),
      fun t w n hw hsp => ?_⟩ hv hs nl (mid_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hB.2.2) u.dim gt)
  exact (LocallySymmetricDeRham.InertSplitComponents.alg_eq (ρ := M) (ρ' := M) P pe _ y).symm.trans (by rw [e.2.2 t w n hw hsp, map_smul])
end EigensystemDegree
end AutomorphicCohomology
