import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.AddingPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.SplitPairComponents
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
namespace DegreeUniquenessProof
open UnitaryHarmonicStatements UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.FixedVectorTrace₂ UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
open LocallySymmetricDeRham.LocalVectorLemma (LocalVectorStep exists_level_eigenvector_of_steps cstep exists_finset_fixed_of_split_components)
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} {u : UnitaryGroupDatum l} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {w : Pl E} {L' : Level ℂ (UUa E)}
theorem cmp_of (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (t : Pl E) :
    unitaryLocalComponent t (u.ef g) = (cp t u.q.x₀)⁻¹ * PP u.q t g * cp t u.q.x₀ := by
  rw [localProjection_eq, u.qe g t]; group
theorem cmp_eq {g g' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {t : Pl E} (h : PP u.q t g = PP u.q t g') : unitaryLocalComponent t (u.ef g) = unitaryLocalComponent t (u.ef g') := by
  rw [cmp_of, cmp_of, h]
theorem cmp_one {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {t : Pl E} (h : PP u.q t g = 1) : unitaryLocalComponent t (u.ef g) = 1 := by
  rw [cmp_of, h]; simp
theorem localPart_mem_level {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J) (hw : cP w ≠ w) {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅}
    (hg : u.ef g ∈ L'.K) : u.ef (jj u.q hw (PP u.q w g)) ∈ L'.K := by
  rw [hK] at hg ⊢
  rw [LevelExtensionByPlace.mem_prod] at hg ⊢
  intro t
  by_cases e : t = w
  · subst e
    rw [cmp_eq (PP_jj_self u.q hw _)]; exact hg t
  by_cases e' : t = cP w
  · subst e'
    have : PP u.q (cP w) (jj u.q hw (PP u.q w g)) = PP u.q (cP w) g := by
      rw [PP_conjugate_place_eq_Jm u.q rfl, PP_conjugate_place_eq_Jm u.q rfl g, PP_jj_self]
    rw [cmp_eq this]; exact hg _
  · rw [cmp_one (PP_jj_eq_one_of_ne u.q hw _ e e')]; exact one_mem _
theorem place_structure_level (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J) (hw : cP w ≠ w) :
    InertHeckeOperators.IsLocalProductDecomposition (u.lev L').K ((u.lev L').K.comap (jj u.q hw)) (jj u.q hw) (PP u.q w) where
  pi := PP_jj_self u.q hw
  comm s c hc := (spl u.q hS hw).comm s c hc
  iJ s hs := hs
  pJ g hg := localPart_mem_level hK hw hg
def Tr (u : UnitaryGroupDatum l) (w : Pl E) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) : Prop := PP u.q w g = 1
theorem tr_c {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : Tr u w g) : Tr u (cP w) g := by
  show PP u.q (cP w) g = 1
  rw [PP_conjugate_place_eq_Jm u.q rfl, show PP u.q w g = 1 from h, map_one]
theorem tr_step (hw : cP w ≠ w) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (t : Pl E) (h : Tr u t g) :
    Tr u t ((jj u.q hw (PP u.q w g))⁻¹ * g) := by
  have a : Tr u w ((jj u.q hw (PP u.q w g))⁻¹ * g) := by
    show PP u.q w _ = 1
    rw [map_mul, map_inv, PP_jj_self]; simp
  by_cases e : t = w
  · subst e; exact a
  by_cases e' : t = cP w
  · subst e'; exact tr_c a
  · show PP u.q t _ = 1
    rw [map_mul, map_inv, PP_jj_eq_one_of_ne u.q hw _ e e', inv_one, one_mul]; exact h
theorem step_split (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) (hM : IsSmoothAdmissibleUnitarisable M) {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J)
    {N N' : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)}
    (l : IsSplitLocalComponent u.q M N w ρ) (l' : IsSplitLocalComponent u.q M N' w ρ) {z : M.Y} (zN : z ∈ N) (z0 : z ≠ 0) (iz : IsIsotypicVector (u.lev L') M z) :
    LocalVectorStep (Tr u) M N' (u.lev L') w := by
  have o := (loc_iff u.q M N hw ρ).1 l
  have o' := (loc_iff u.q M N' hw ρ).1 l'
  have sc := sch_of_occ (spl u.q hS hw) hM hN o
  have P := place_structure_level (u := u) hS hK hw
  obtain ⟨-, -, j, j0, jN, jh⟩ := o
  obtain ⟨u₀, u0, hu⟩ := LocallySymmetricDeRham.InertSplitComponents.locVec P sc hN (j := j) jh j0 jN zN z0
  refine cstep P (prj u.finiteAdelicUnitaryGroupData hM) hN'.2.1 (le_isotypic_top_of_occurs P hN' o') sc u0 (fun g hi => ?_) (fun c h => h) (tr_step hw)
  have e := iz ⟨_, hi⟩
  have := hu (MonoidAlgebra.single (PP u.q w g) 1) _ (by
    rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, one_smul]; exact e)
  rwa [Representation.asAlgebraHom_single, one_smul] at this
theorem step_v (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) (hM : IsSmoothAdmissibleUnitarisable M) {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J)
    {N' : Submodule ℂ M.Y} (hN' : IsIrreducibleSubrepresentation M N') (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} (l' : IsSplitLocalComponent u.q M N' w ρ)
    (fix : AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1)) (h2 : ∀ x ∈ L'.K, unitaryLocalComponent w x ∈ PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1)
    (c1 : ∀ x (hx : x ∈ L'.K), (∀ t, t ≠ w → t ≠ cP w → unitaryLocalComponent t x = 1) → L'.χ ⟨x, hx⟩ = 1) :
    LocalVectorStep (Tr u) M N' (u.lev L') w := by
  have o' := (loc_iff u.q M N' hw ρ).1 l'
  have sc := sch_of_occ (spl u.q hS hw) hM hN' o'
  have P := place_structure_level (u := u) hS hK hw
  obtain ⟨e, e0, he⟩ := fix
  have u0 : ρ.π (cp w u.q.x₀) e ≠ 0 := fun h => e0 (by
    have := congrArg (ρ.π (cp w u.q.x₀)⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul] at this
    simpa using this)
  refine cstep P (prj u.finiteAdelicUnitaryGroupData hM) hN'.2.1 (le_isotypic_top_of_occurs P hN' o') sc u0 (fun g hi => ?_) (fun c h => h) (tr_step hw)
  have m : unitaryLocalComponent w (u.ef (jj u.q hw (PP u.q w g))) ∈ PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1 := h2 _ hi
  have eb : unitaryLocalComponent w (u.ef (jj u.q hw (PP u.q w g))) = (cp w u.q.x₀)⁻¹ * PP u.q w g * cp w u.q.x₀ := by rw [cmp_of, PP_jj_self]
  have f := he _ m
  rw [eb] at f
  have ch : ((u.lev L').χ ⟨_, hi⟩ : ℂˣ) = 1 := c1 _ hi fun t a b => cmp_one (PP_jj_eq_one_of_ne u.q hw _ a b)
  rw [ch, Units.val_one, one_smul, ← Module.End.mul_apply, ← map_mul,
    show PP u.q w g * cp w u.q.x₀ = cp w u.q.x₀ * ((cp w u.q.x₀)⁻¹ * PP u.q w g * cp w u.q.x₀) by group,
    map_mul, Module.End.mul_apply, f]
abbrev NoL {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (l : UnitaryWeight E) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T]
    (a : L.Act T) (S : Finset (Pl E)) (θ : T →ₐ[ℂ] ℂ) (v : Pl E) : Prop := NoLow a (matRep l.ρ) S θ v
def DegreeUniqueness : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h,
  u.IsHarmonicModule M i I h → UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel u h → ∀ (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  UnitaryProductLevel L S → (∃ w ∈ S, TypeAt L w) → ∀ k θ y (v : Pl E), Eig u a h k θ y → v ∉ S → cP v ≠ v → NoLow a (matRep l.ρ) S θ v →
  ∀ (N : Submodule ℂ M.Y) (f : Module.End ℂ M.Y) (ρ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w)), IsIrreducibleSubrepresentation M N → (∀ z ∈ N, HasFormDegree k (h z)) →
    UnitaryBaseChange.UnitaryDescentAscent.Eqv M f → f y ≠ 0 → f y ∈ N → (∀ w, cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w (ρ w)) →
  ∀ N' k', IsIrreducibleSubrepresentation M N' → (∀ z ∈ N', HasFormDegree k' (h z)) → k' ≠ Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N' →
    (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → UnitaryTraceFormula.IsSplitLocalComponent u.q M N' w (ρ w)) →
    ∀ ρ', UnitaryTraceFormula.IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)
theorem degreeUniqueness_holds : DegreeUniqueness := by
  intro H E _ _ hB l u M i I h hm hM md L S T _ _ a hl ty k θ y v e hv hs nl N f ρ hN dN ef fy fN lc N' k' hN' dN' kne sp lc' ρ' l' fix
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, in1, -, -, -, -, -, -, -, -, -, -, lu⟩ := H
  have hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics := in1.1.2.2.1
  have hS : SimpleTraceFormula.Soft E (2 * Rank.r) := SphericalEigenvalues.soft_of in1 E
  have iz : IsIsotypicVector (u.lev L) M (f y) := LocallySymmetricDeRham.HarmonicModuleDecomposition.iso_eqv ef e.1.1
  have ez : ∀ t, M.π.asAlgebraHom (lift u (a.op t)) (f y) = θ t • f y := fun t =>
    (LocallySymmetricDeRham.InertSplitComponents.alg_eq (ρ := M) (ρ' := M) f ef _ y).symm.trans (by rw [e.2.2 t, map_smul])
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
    have eq1 := smul_left_injective ℂ fy ((ez (t p)).symm.trans ((SphericalEigenvalues.op_act u iz d).trans ez1))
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
end DegreeUniquenessProof
end AutomorphicCohomology
