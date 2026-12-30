import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemDegree
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.Uniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.CohomologyComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Projection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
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
namespace SphericalEigensystemNoFixed
open UnitaryHarmonicStatements CohomologyTransport DegreeUniquenessProof EigensystemDegree UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.FixedVectorTrace₂ UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
open LocallySymmetricDeRham.LocalVectorLemma (LocalVectorStep exists_level_eigenvector_of_steps cstep exists_finset_fixed_of_split_components)
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem not_fixes_principalCongruence_of_local_component (H : Hyps) (hB : UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r)) (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i I}
    {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} (hm : u.IsHarmonicModule M i I h) (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (md : IsDeRhamModel u h)
    {L : Level ℂ (UUa E)} {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} (hl : UnitaryProductLevel L S)
    (ty : ∃ w ∈ S, TypeAt L w) {k : ℕ} {θ : T → ℂ} {y : M.Y} (e : HasSphericalEigenvectorOfDegree u a h k S θ y) {v : Pl E} (hv : v ∉ S) (hs : cP v ≠ v)
    (nl : NoLowDegreeAtWeight l a S θ v) {N : Submodule ℂ M.Y} {f : Module.End ℂ M.Y} {ρ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w)}
    (hN : IsIrreducibleSubrepresentation M N) (dN : ∀ z ∈ N, HasFormDegree k (h z)) (ef : UnitaryBaseChange.UnitaryDescentAscent.Eqv M f) (fy : f y ≠ 0) (fN : f y ∈ N)
    (lc : ∀ w, cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w (ρ w)) :
    ∀ N' k', IsIrreducibleSubrepresentation M N' → (∀ z ∈ N', HasFormDegree k' (h z)) → k' ≠ Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N' →
    (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → UnitaryTraceFormula.IsSplitLocalComponent u.q M N' w (ρ w)) →
    ∀ ρ', UnitaryTraceFormula.IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1) := by
  intro N' k' hN' dN' kne sp lc' ρ' l' fix
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, in1, -, -, -, -, -, -, -, -, -, -, lu⟩ := H
  have hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics := in1.1.2.2.1
  have hS : SimpleTraceFormula.Soft E (2 * Rank.r) := SphericalEigenvalues.soft_of in1 E
  have iz : IsIsotypicVector (u.lev L) M (f y) := LocallySymmetricDeRham.HarmonicModuleDecomposition.iso_eqv ef e.1.1
  have ez : ∀ t w n, w ∉ S → SphOp a w n t → M.π.asAlgebraHom (lift u (a.op t)) (f y) = θ t • f y := fun t w n hw hsp =>
    (LocallySymmetricDeRham.InertSplitComponents.alg_eq (ρ := M) (ρ' := M) f ef _ y).symm.trans (by rw [e.2.2 t w n hw hsp, map_smul])
  obtain ⟨L', T', _, _, a', hL, h1, h2, h3, Ix, pl, n, t, t', hp, hz⟩ := nl
  have hl' := LevelExtensionByPlace.lev_ext hO hl hv hs hL h1 h2 h3
  obtain ⟨w0, hw0, tw⟩ := ty
  have ty' := LevelExtensionByPlace.type_ext hl hw0 hv hL h1 h3 tw
  obtain ⟨J', lJ, eK, eJ⟩ := hl'.prod
  obtain ⟨J2, l2, e2, k2⟩ := hl.ker
  have izp := LevelExtensionByPlace.iso_res iz hL h3
  obtain ⟨x, xN, x0, hx⟩ := sp
  obtain ⟨W⟩ : Nonempty (_root_.UnitaryTraceComparison.Half E) := _root_.UnitaryTraceComparison.Gl.half_ex ..
  obtain ⟨P0, hP0⟩ := exists_finset_fixed_of_split_components u.q hS W hM.1 hx
  have cc := UnitaryLift.conjPlace_conjPlace₆ v
  have nc : cP v ∉ S := fun m => hv (by have := (hl.split _ m).2; rwa [cc] at this)
  obtain ⟨y', yN, y0, iy⟩ : ∃ y' ∈ N', y' ≠ 0 ∧ IsIsotypicVector (u.lev L') M y' := by
    let P := ((P0 ∪ S ∪ {v}).filter (fun w => cP w ≠ w)).erase (cP v)
    have mP : ∀ p, p ∈ P ↔ p ≠ cP v ∧ (p ∈ P0 ∪ S ∪ {v}) ∧ cP p ≠ p := fun p => by simp [P]
    refine exists_level_eigenvector_of_steps (Tr u) P (fun p hp' => ?_) x xN x0 (fun g tg => ?_)
    · obtain ⟨p1, -, p2⟩ := (mP p).1 hp'
      by_cases e' : p = v
      · subst e'
        refine step_v hS hM eK hN' hs l' fix h2 fun z hz' tz => ?_
        rw [h3]
        refine k2 ⟨z, hL hz'⟩ (LevelExtensionByPlace.mem_prod.2 fun r => ?_)
        have zc : unitaryLocalComponent r z ∈ J' r := LevelExtensionByPlace.mem_prod.1 (eK ▸ hz') r
        by_cases a1 : r = p
        · subst a1; rw [e2 r hv]; exact (lJ.1 r).2 zc
        by_cases a2 : r = cP p
        · subst a2; rw [e2 _ nc]; exact (lJ.1 _).2 zc
        · rw [tz r a1 a2]; exact one_mem _
      · exact step_split hS hM eK hN hN' p2 (lc p p2) (lc' p p2 e' p1) fN fy izp
    · have gm : u.ef g.1 ∈ L'.K := g.2
      have gc : ∀ w, unitaryLocalComponent w (u.ef g.1) ∈ J' w := LevelExtensionByPlace.mem_prod.1 (eK ▸ gm)
      have gK : ∀ w, PP u.q w g.1 ∈ Kw w (2 * Rank.r) := fun w => by
        have hX : cp w u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := u.x0 w
        rw [localProjection_eq, u.qe g.1 w]
        exact mul_mem (mul_mem hX ((lJ.1 w).2 (gc w))) (inv_mem hX)
      have tP : ∀ p, p ∈ P0 ∪ S ∪ {v} → cP p ≠ p → Tr u p g.1 := fun p m c => by
        by_cases e' : p = cP v
        · subst e'
          exact tr_c (tg v ((mP v).2 ⟨hs.symm, by simp, hs⟩))
        · exact tg p ((mP p).2 ⟨e', m, c⟩)
      have f1 := hP0 g.1 gK (fun w m c => tP w (by simp [m]) c)
      have χ1 : (u.lev L').χ g = 1 := by
        show L'.χ ⟨u.ef g.1, _⟩ = 1
        rw [h3]
        exact k2 ⟨_, hL gm⟩ (LevelExtensionByPlace.mem_prod.2 fun r => by
          by_cases m : r ∈ S
          · rw [cmp_one (tP r (by simp [m]) (hl.split r m).1)]; exact one_mem _
          · rw [e2 r m]; exact (lJ.1 r).2 (gc r))
      rw [f1, χ1, Units.val_one, one_smul]
  have hE : ∀ p, M.π.asAlgebraHom (lift u (a'.op (t' p))) y' = θ (t p) • y' := fun p => by
    obtain ⟨b1, b2, b3, s1, s2⟩ := hp p
    obtain ⟨c, hn, j, hj, d⟩ := s1
    obtain ⟨-, -, j', hj', d'⟩ := s2
    obtain rfl : j' = j := (lu E _ c).unique hj' hj
    have w1 : pl p ∉ insert v (insert (cP v) S) := by simp [b1, b2, b3]
    have ez1 := SphericalEigenvalues.sph_eig in1 u hM hN c (lc _ c) hj hn fN (SphericalEigenvalues.fix_lev u hl' c w1 hj izp)
    have ey1 := SphericalEigenvalues.sph_eig in1 u hM hN' c (lc' _ c b2 b3) hj hn yN (SphericalEigenvalues.fix_lev u hl' c w1 hj iy)
    have eq1 := smul_left_injective ℂ fy ((ez (t p) _ _ b1 (hp p).2.2.2.1).symm.trans ((SphericalEigenvalues.op_act u iz d).trans ez1))
    rw [SphericalEigenvalues.op_act u iy d', ey1, eq1]
  have close : ∀ k₀ y₀, k₀ < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) → y₀ ≠ 0 → IsIsotypicVector (u.lev L') M y₀ → HasFormDegree k₀ (h y₀) →
      (∀ p, M.π.asAlgebraHom (lift u (a'.op (t' p))) y₀ = θ (t p) • y₀) → False := by
    intro k₀ y₀ lt n0 i0 d0 e0
    obtain ⟨ψ, hψ⟩ := md L' _ T' a' hl' ⟨w0, by simp [hw0], ty'⟩ k₀
    have vy : InV u L' h k₀ y₀ := ⟨i0, d0⟩
    refine n0 (hψ.inj y₀ vy (hz k₀ lt (ψ y₀) fun p => ?_))
    rw [← hψ.hk _ y₀ vy, e0 p, hψ.smul _ y₀ vy]
  have dy := dN' y' yN
  rcases lt_or_gt_of_ne kne with lt | gt
  · exact close k' y' lt y0 iy dy hE
  obtain ⟨st, s, hst⟩ := LocallySymmetricDeRham.ConjugateHodgeStar.star_of LocallySymmetricDeRham.star_holds u.ι
  have hH := Harm.of u.w u.g hm.harm
  obtain ⟨P, pe, pi, pp⟩ := TensorStarDegree.star_end hst hH
  exact close _ (P y') (LevelExtensionByPlace.mid_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hB.2.2) u.dim gt) (fun z => y0 (pi (by rw [z, map_zero])))
    (LocallySymmetricDeRham.HarmonicModuleDecomposition.iso_eqv pe iy) (TensorStarDegree.star_phiModuleDegree hst hH hm.rep pp dy)
    fun p => (LocallySymmetricDeRham.InertSplitComponents.alg_eq (ρ := M) (ρ' := M) P pe _ y').symm.trans (by rw [hE p, map_smul])
end SphericalEigensystemNoFixed
end AutomorphicCohomology
end
end
section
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
namespace SphericalEigensystemConjugation
open UnitaryHarmonicStatements
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {w : Pl E}
def iJ (j : GLv (Fin (2 * Rank.r)) w →* UUa E) : GLv (Fin (2 * Rank.r)) w →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 :=
  (u.ef.symm.toMulEquiv.toMonoidHom).comp j
theorem intertwiner_asAlgebraHom₂ {Γ G : Type} [Group Γ] [Group G] {σ : Rp Γ} {M : Rp G} {i : Γ →* G} {f : σ.Y →ₗ[ℂ] M.Y}
    (hf : f ∈ UnitaryBaseChange.UnitaryDescentAscent.IntertwinersAlong σ M i) (T : MonoidAlgebra ℂ Γ) (v : σ.Y) :
    f (σ.π.asAlgebraHom T v) = M.π.asAlgebraHom (MonoidAlgebra.mapDomain i T) (f v) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g c =>
    rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    simp [hf g v]
theorem lift_mapDomain (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (T : MonoidAlgebra ℂ (GLv (Fin (2 * Rank.r)) w)) :
    lift u (MonoidAlgebra.mapDomain j T) = MonoidAlgebra.mapDomain (iJ u j) T :=
  by rw [lift, MonoidAlgebra.mapDomain, MonoidAlgebra.mapDomain, ← Finsupp.mapDomain_comp]; rfl
def isoSub (L : Level ℂ (UUa E)) (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (σ : Rp (GLv (Fin (2 * Rank.r)) w)) :
    Submodule ℂ σ.Y where
  carrier := {y | IsoAt L j σ y}
  zero_mem' := fun z h => by simp
  add_mem' := fun {a b} ha hb z h => by rw [map_add, ha z h, hb z h, smul_add]
  smul_mem' := fun c y hy z h => by rw [map_smul, hy z h, smul_comm]
variable {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {σ : Rp (GLv (Fin (2 * Rank.r)) w)} {j : GLv (Fin (2 * Rank.r)) w →* UUa E}
theorem iW_cW_conj (z : GLv (Fin (2 * Rank.r)) w) :
    SplitPairComponents.splitPlaceEmbedding₂ u j (SplitPairComponents.cW u w * z * (SplitPairComponents.cW u w)⁻¹) = u.ef.symm (j z) := by
  apply u.ef.injective
  rw [SplitPairComponents.localInclusion_eq_conj, ContinuousMulEquiv.apply_symm_apply]
  congr 1; group
theorem up_conj : UnitaryBaseChange.UnitaryDescentAscent.up M (SplitPairComponents.splitPlaceEmbedding₂ u j) (⊤ : Submodule ℂ σ.Y) ≤ UnitaryBaseChange.UnitaryDescentAscent.up M (iJ u j) (⊤ : Submodule ℂ σ.Y) :=
  UnitaryBaseChange.UnitaryDescentAscent.up_le fun g hg x _ => by
    have hg' : g ∘ₗ σ.π (SplitPairComponents.cW u w) ∈ UnitaryBaseChange.UnitaryDescentAscent.IntertwinersAlong σ M (iJ u j) := fun a y => by
      show g (σ.π (SplitPairComponents.cW u w) (σ.π a y)) = M.π (u.ef.symm (j a)) (g (σ.π (SplitPairComponents.cW u w) y))
      rw [← Module.End.mul_apply, ← map_mul,
        show SplitPairComponents.cW u w * a = (SplitPairComponents.cW u w * a * (SplitPairComponents.cW u w)⁻¹) * SplitPairComponents.cW u w by group,
        map_mul, Module.End.mul_apply, hg, iW_cW_conj]
    have := UnitaryBaseChange.UnitaryDescentAscent.mem_up hg' (Submodule.mem_top (x := σ.π (SplitPairComponents.cW u w)⁻¹ x))
    simpa [← Module.End.mul_apply, ← map_mul] using this
end SphericalEigensystemConjugation
end AutomorphicCohomology
end
end
section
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
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalEigensystemIsotypic
open UnitaryHarmonicStatements SphericalEigensystemConjugation
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} {u : UnitaryGroupDatum l} {w : Pl E}
  {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {σ : Rp (GLv (Fin (2 * Rank.r)) w)} {j : GLv (Fin (2 * Rank.r)) w →* UUa E}
theorem le_isotypic_of_localComponent (hj : IsLocalUnitaryEmbedding w j) {N : Submodule ℂ M.Y} (hl : UnitaryTraceFormula.IsSplitLocalComponent u.q M N w σ) (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) :
    N ≤ UnitaryBaseChange.UnitaryDescentAscent.up M (iJ u j) (⊤ : Submodule ℂ σ.Y) := by
  obtain ⟨-, f, f0, fN, fe⟩ := hl
  have hf : f ∈ UnitaryBaseChange.UnitaryDescentAscent.IntertwinersAlong σ M (SplitPairComponents.splitPlaceEmbedding₂ u j) := fun a v => by
    have := fe (SplitPairComponents.splitPlaceEmbedding₂ u j a) (fun t h h' => SplitPairComponents.localInclusion_component_eq_one u hj a t h h') v
    rwa [show SimpleTraceFormula.cp w (u.q.e (SplitPairComponents.splitPlaceEmbedding₂ u j a).1) = a from SplitPairComponents.localProjection_localInclusion₃ u hj a] at this
  exact (UnitaryBaseChange.UnitaryDescentAscent.le_up (SplitPairComponents.place_structure_top u hj) hN hf f0 fN).trans (up_conj u)
theorem mem_iso {L : Level ℂ (UUa E)} {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ M.Y} (hL : UnitaryBaseChange.UnitaryDescentAscent.Lift σ M (iJ u j) Λ) {y : M.Y}
    (hy : y ∈ UnitaryBaseChange.UnitaryDescentAscent.up M (iJ u j) (⊤ : Submodule ℂ σ.Y))
    (hχ : ∀ z (h : j z ∈ L.K), M.π (u.ef.symm (j z)) y = (L.χ ⟨j z, h⟩ : ℂ) • y) :
    y ∈ UnitaryBaseChange.UnitaryDescentAscent.up M (iJ u j) (isoSub L j σ) :=
  hL.mem_up hy fun v hv z h => by
    have := hv (σ.π z - (L.χ ⟨j z, h⟩ : ℂ) • 1) (by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hL.act _ _ hy, hL.one _ hy]
      exact sub_eq_zero.2 (hχ z h))
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    exact this
theorem scal {L : Level ℂ (UUa E)} {y : M.Y} (hy : y ∈ UnitaryBaseChange.UnitaryDescentAscent.up M (iJ u j) (isoSub L j σ)) {z} {c : ℂ}
    (hc : ∀ v, IsoAt L j σ v → σ.π.asAlgebraHom z v = c • v) :
    M.π.asAlgebraHom (MonoidAlgebra.mapDomain (iJ u j) z) y = c • y :=
  UnitaryBaseChange.UnitaryDescentAscent.up_ext (f := M.π.asAlgebraHom (MonoidAlgebra.mapDomain (iJ u j) z)) (g := c • LinearMap.id)
    (fun g hg v hv => by rw [← intertwiner_asAlgebraHom₂ hg, hc v hv, map_smul]; rfl) y hy
theorem iso_ne {D : Submodule ℂ σ.Y} {i : GLv (Fin (2 * Rank.r)) w →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {y : M.Y} (hy : y ∈ UnitaryBaseChange.UnitaryDescentAscent.up M i D)
    (y0 : y ≠ 0) : ∃ v ∈ D, v ≠ 0 := by
  by_contra! hc
  exact y0 ((Submodule.mem_bot ℂ).1 (UnitaryBaseChange.UnitaryDescentAscent.up_le (X := ⊥) (fun g _ v hv => by rw [hc v hv, map_zero]; exact zero_mem _) hy))
theorem loc_all (hj : IsLocalUnitaryEmbedding w j) {N : Submodule ℂ M.Y} (hl : UnitaryTraceFormula.IsSplitLocalComponent u.q M N w σ) (hS : UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible σ) (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N)
    {L : Level ℂ (UUa E)} {y : M.Y} (yN : y ∈ N) (y0 : y ≠ 0) (iso : LocallySymmetricDeRham.IsIsotypicVector (u.lev L) M y) {T : Type} [CommRing T] [Algebra ℂ T]
    (a : L.Act T) : (∃ v, v ≠ 0 ∧ IsoAt L j σ v) ∧ ∀ t z (c : ℂ), a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal →
      (∀ v, IsoAt L j σ v → σ.π.asAlgebraHom z v = c • v) → M.π.asAlgebraHom (lift u (a.op t)) y = c • y := by
  obtain ⟨Λ, hΛ⟩ := UnitaryBaseChange.UnitaryDescentAscent.lift (M := M) (i := iJ u j) hS
  have hy := mem_iso hΛ (le_isotypic_of_localComponent hj hl hN yN) fun z h => SplitPairComponents.isoK iso (j z) h
  refine ⟨?_, fun t z c hz hc => ?_⟩
  · obtain ⟨v, hv, v0⟩ := iso_ne hy y0
    exact ⟨v, v0, hv⟩
  · have k := SplitPairComponents.ideal_kill iso hz
    rw [SplitPairComponents.lift_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, lift_mapDomain] at k
    rw [k]; exact scal hy hc
end SphericalEigensystemIsotypic
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeSupportLevel
open HeckeProjectionAwayFactor CongruenceLevelGeometry
variable [Rank]
theorem support_mapDomain_subset_range {Λ G H : Type} [CommRing Λ] [Group G] [Group H] (j : G →* H) (z : MonoidAlgebra Λ G) :
    ∀ g ∈ (MonoidAlgebra.mapDomain j z).coeff.support, ∃ h, g = j h := by
  intro g hg
  rw [MonoidAlgebra.coeff_mapDomain] at hg
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact ⟨h, rfl⟩
theorem shrunkLevelAction_holds : CharZeroLiftStatements.ShrunkLevelAction := by
  intro hU E _ _ p S₀ S J v Λ T _ _ _ a h hv hs
  have hK := (UnitaryTraceFormula.os0 E v (2 * Rank.r)).2.2.2.2
  have k1 : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1 ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := (hK.2.1 0).2.1.trans hK.1.le
  have hle : ∀ w, Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1) w ≤ J w := fun w => by
    by_cases e : w = v
    · subst e; rw [Function.update_self, h.off _ hv]; exact k1
    · rw [Function.update_of_ne e]
  have hcj : ∀ w, cP w ∈ insert v (insert (cP v) S) ↔ w ∈ insert v (insert (cP v) S) := by
    have : ∀ w, w ∈ insert v (insert (cP v) S) → cP w ∈ insert v (insert (cP v) S) := fun w hw => by
      simp only [Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | hw
      · exact .inr (.inl rfl)
      · exact .inl (UnitaryLift.conjPlace_conjPlace₆ _)
      · exact .inr (.inr (h.split w hw).2)
    exact fun w => ⟨fun hw => by have := this _ hw; rwa [UnitaryLift.conjPlace_conjPlace₆] at this, this w⟩
  refine ⟨⟨⟨fun w => ⟨?_, (hle w).trans (h.lev.1 w).2⟩, (h.lev.2.insert v).subset fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ⟨?_, (hcj w).2 hw⟩,
    fun w hw => by simp [h.sub hw], h.cj, h.ov,
    fun g γ hg => h.neat g γ ((mem_prod _).2 fun w => hle w ((mem_prod _).1 hg w))⟩, hle, ?_⟩
  · by_cases e : w = v
    · subst e; rw [Function.update_self]; exact (hK.2.1 1).1
    · rw [Function.update_of_ne e]; exact (h.lev.1 w).1
  · by_cases e : w = v
    · exact .inl e
    · right
      have : Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1) w ≠ _ := hw
      rwa [Function.update_of_ne e] at this
  · simp only [Finset.mem_insert, not_or] at hw
    rw [Function.update_of_ne hw.1, h.off _ hw.2.2]
  · simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact hs
    · rw [UnitaryLift.conjPlace_conjPlace₆]; exact hs.symm
    · exact (h.split w hw).1
  have hc2 : ∀ w, cP w ∈ ({v, cP v} : Finset (Pl E)) ↔ w ∈ ({v, cP v} : Finset (Pl E)) := by
    have : ∀ w, w ∈ ({v, cP v} : Finset (Pl E)) → cP w ∈ ({v, cP v} : Finset (Pl E)) := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · exact .inr rfl
      · exact .inl (UnitaryLift.conjPlace_conjPlace₆ _)
    exact fun w => ⟨fun hw => by have := this _ hw; rwa [UnitaryLift.conjPlace_conjPlace₆] at this, this w⟩
  obtain ⟨e, he, h1, h2, -⟩ := hU E {v, cP v} hc2
  have id : Idem e := ⟨h1, h2⟩
  have hp : ∀ g w, unitaryLocalComponent w (proj id g) = if w ∈ ({v, cP v} : Finset (Pl E)) then 1 else unitaryLocalComponent w g := fun g w => by
    rw [proj_ap, map_mul, map_inv, he]; split_ifs <;> simp
  have fit : Fit id (unitaryLevelAwayFrom Λ S₀ J).K (unitaryLevelAwayFrom Λ S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1))) := by
    refine ⟨fun k hk => (mem_prod _).2 fun w => ?_, fun k hk => (mem_prod _).2 fun w => ?_, fun _ _ => rfl⟩
    · have := (mem_prod _).1 hk w
      rw [hp]
      by_cases hw : w ∈ ({v, cP v} : Finset (Pl E))
      · rw [if_pos hw]; exact one_mem _
      · rw [if_neg hw, Function.update_of_ne fun e => hw (by simp [e])]; exact this
    · have := (mem_prod _).1 hk w
      rw [hp]
      by_cases hw : w ∈ ({v, cP v} : Finset (Pl E))
      · rw [if_pos hw]; exact one_mem _
      · rw [if_neg hw]
        rwa [Function.update_of_ne fun e => hw (by simp [e])] at this
  refine ⟨projectedHeckeAction fit a, fun w z t hw ⟨s, j, hj, ho⟩ => ⟨s, j, hj, ?_⟩⟩
  have := phi_op (RingHom.id Λ) fit ho fun g hg => by
    obtain ⟨x, rfl⟩ := support_mapDomain_subset_range j z g hg
    refine SplitPairComponents.adelicUnitary_ext₂ fun u => ?_
    rw [he, map_one]
    split_ifs with hu
    · have hu' : u ∈ insert v (insert (cP v) S) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        tauto
      exact hj.other x u (fun e => hw (e ▸ hu')) fun e => hw ((hcj w).1 (e ▸ hu'))
    · rfl
  rw [MonoidAlgebra.mapRingHom_id] at this
  exact this
end HeckeSupportLevel
end AutomorphicCohomology
end
end
