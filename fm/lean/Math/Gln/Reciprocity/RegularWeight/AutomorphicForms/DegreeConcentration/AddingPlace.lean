import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.SplitPairComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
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
namespace LevelExtensionByPlace
open UnitaryHarmonicStatements
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
section lev
variable {L L' : Level ℂ (UUa E)} {S : Finset (Pl E)} {v : Pl E}
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {x : UUa E} : x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]
theorem lev_ext (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hl : UnitaryProductLevel L S) (hv : v ∉ S) (hs : cP v ≠ v) (hL : L'.K ≤ L.K)
    (h1 : ∀ x ∈ L.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1 → x ∈ L'.K) (h2 : ∀ x ∈ L'.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)
    (h3 : ∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) : UnitaryProductLevel L' (insert v (insert (cP v) S)) := by
  obtain ⟨J, ⟨lo, lf⟩, eK, eJ⟩ := hl.prod
  obtain ⟨J2, l2, e2, k2⟩ := hl.ker
  have nS : ∀ w, w ∉ insert v (insert (cP v) S) → w ≠ v ∧ w ∉ S := fun w hw => by
    simp only [Finset.mem_insert, not_or] at hw
    exact ⟨hw.1, hw.2.2⟩
  refine ⟨⟨Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1), ⟨fun w => ?_, ?_⟩, ?_, fun w hw => ?_⟩,
    ⟨J2, l2, fun w hw => e2 w (nS w hw).2, fun x hx => ?_⟩, fun w hw => ?_⟩
  · by_cases e : w = v
    · subst e
      rw [Function.update_self]
      exact ⟨UnitaryTraceFormula.LocalOperatorTraces.isOpen_principalCongruenceSubgroup₄ hO _ _ _, UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _⟩
    · rw [Function.update_of_ne e]; exact lo w
  · refine (lf.union (Set.finite_singleton v)).subset fun w hw => ?_
    by_cases e : w = v
    · exact Or.inr e
    · left; simpa [Function.update_of_ne e] using hw
  · ext x
    rw [mem_prod]
    constructor
    · intro hx w
      by_cases e : w = v
      · subst e
        rw [Function.update_self]; exact h2 x hx
      · rw [Function.update_of_ne e]
        have : x ∈ unitaryProductLevel₂ J := eK ▸ hL hx
        exact mem_prod.1 this w
    · intro hx
      refine h1 x (eK ▸ mem_prod.2 fun w => ?_) (by simpa using hx v)
      by_cases e : w = v
      · subst e
        rw [eJ w hv]
        have := hx w
        rw [Function.update_self] at this
        exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _ this
      · simpa [Function.update_of_ne e] using hx w
  · rw [Function.update_of_ne (nS w hw).1]; exact eJ w (nS w hw).2
  · rw [h3]; exact k2 ⟨x, hL x.2⟩ hx
  · have cc := UnitaryLift.conjPlace_conjPlace₆ v
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact ⟨hs, by simp⟩
    · exact ⟨by rw [cc]; exact hs.symm, by simp [cc]⟩
    · exact ⟨(hl.split w hw).1, by simp [(hl.split w hw).2]⟩
theorem type_ext {w : Pl E} (hl : UnitaryProductLevel L S) (hw : w ∈ S) (hv : v ∉ S) (hL : L'.K ≤ L.K)
    (h1 : ∀ x ∈ L.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1 → x ∈ L'.K) (h3 : ∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩)
    (t : TypeAt L w) : TypeAt L' w := by
  obtain ⟨j, hj, t⟩ := t
  refine ⟨j, hj, fun z c hc => ?_⟩
  obtain ⟨x, hx, a, b⟩ := t z c hc
  have n1 : v ≠ w := fun e => hv (e ▸ hw)
  have n2 : v ≠ cP w := fun e => hv (e ▸ (hl.split w hw).2)
  have m : j x ∈ L'.K := h1 _ hx (by rw [hj.other x v n1 n2]; exact one_mem _)
  exact ⟨x, m, a, by rw [h3 ⟨_, m⟩]; exact b⟩
end lev
section hecke
variable {u : UnitaryGroupDatum l} {L : Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
theorem lift_mul (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a * b) = lift u a * lift u b := by
  simp only [lift]
  exact map_mul (MonoidAlgebra.mapDomainRingHom ℂ (u.ef.symm.toMulEquiv.toMonoidHom)) a b
theorem lift_sub (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a - b) = lift u a - lift u b := by
  simp only [lift]
  exact map_sub (MonoidAlgebra.mapDomainRingHom ℂ (u.ef.symm.toMulEquiv.toMonoidHom)) a b
theorem lift_add (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a + b) = lift u a + lift u b := by
  simp only [lift]
  exact map_add (MonoidAlgebra.mapDomainRingHom ℂ (u.ef.symm.toMulEquiv.toMonoidHom)) a b
theorem lift_single (g : UUa E) (c : ℂ) : lift u (MonoidAlgebra.single g c) = MonoidAlgebra.single (u.ef.symm g) c := by
  simp [lift, MonoidAlgebra.mapDomain_single]
theorem ideal_kill {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) {x : MonoidAlgebra ℂ (UUa E)} (hx : x ∈ L.ideal) :
    M.π.asAlgebraHom (lift u x) y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have m : u.ef.symm k.1 ∈ (u.lev L).K := by
      show u.ef (u.ef.symm k.1) ∈ L.K
      simp
    have q := hy ⟨_, m⟩
    have e : (((u.lev L).χ ⟨_, m⟩ : ℂˣ) : ℂ) = (L.χ k : ℂˣ) := by
      show ((L.χ ⟨u.ef (u.ef.symm k.1), _⟩ : ℂˣ) : ℂ) = _
      congr 2
      exact Subtype.ext (by simp)
    rw [e] at q
    rw [lift_sub, map_sub, LinearMap.sub_apply, lift_single, lift_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, map_one]
    simp only [one_smul, LinearMap.smul_apply, map_one, Module.End.one_apply]
    rw [sub_eq_zero]
    exact q
  | zero => simp [lift]
  | add x z _ _ hx hz => rw [lift_add, map_add, LinearMap.add_apply, hx, hz, add_zero]
  | smul a x _ hx =>
    rw [smul_eq_mul, lift_mul, map_mul, Module.End.mul_apply, hx, map_zero]
theorem iso_res {L' : Level ℂ (UUa E)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) (hL : L'.K ≤ L.K)
    (h3 : ∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) : IsIsotypicVector (u.lev L') M y := fun x => by
  have q := hy ⟨x.1, hL x.2⟩
  have e : (((u.lev L').χ x : ℂˣ) : ℂ) = ((u.lev L).χ ⟨x.1, hL x.2⟩ : ℂˣ) := by
    show ((L'.χ ⟨u.ef x.1, _⟩ : ℂˣ) : ℂ) = ((L.χ ⟨u.ef x.1, _⟩ : ℂˣ) : ℂ)
    rw [h3]
  rw [e]; exact q
theorem sph_same (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {L' : Level ℂ (UUa E)} {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    {a : L.Act T} {a' : L'.Act T'} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) (hy' : IsIsotypicVector (u.lev L') M y) {w : Pl E} {n : ℕ} {t : T} {t' : T'}
    (s : SphOp a w n t) (s' : SphOp a' w n t') :
    M.π.asAlgebraHom (lift u (a'.op t')) y = M.π.asAlgebraHom (lift u (a.op t)) y := by
  obtain ⟨c, -, j, hj, d⟩ := s
  obtain ⟨-, -, j', hj', d'⟩ := s'
  obtain rfl : j' = j := (lu E w c).unique hj' hj
  have k1 := ideal_kill hy d
  have k2 := ideal_kill hy' d'
  rw [lift_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at k1 k2
  rw [k1, k2]
end hecke
section low
variable {u : UnitaryGroupDatum l} {L : Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ}
theorem low_absurd (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (md : IsDeRhamModel u h) {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T]
    {a : L.Act T} (hl : UnitaryProductLevel L S) (ty : ∃ w ∈ S, TypeAt L w) {k : ℕ} {θ : T →ₐ[ℂ] ℂ} {y : M.Y} (e : Eig u a h k θ y)
    {v : Pl E} (hv : v ∉ S) (hs : cP v ≠ v) (nl : NoLow a (matRep l.ρ) S θ v)
    (hk : k < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) : False := by
  obtain ⟨L', T', _, _, a', hL, h1, h2, h3, I, pl, n, t, t', hp, hz⟩ := nl
  have hl' := lev_ext hO hl hv hs hL h1 h2 h3
  obtain ⟨w, hw, tw⟩ := ty
  have ty' := type_ext hl hw hv hL h1 h3 tw
  obtain ⟨ψ, hψ⟩ := md L' _ T' a' hl' ⟨w, by simp [hw], ty'⟩ k
  have iy := iso_res e.1.1 hL h3
  have vy : InV u L' h k y := ⟨iy, e.1.2⟩
  refine e.2.1 (hψ.inj y vy (hz k hk (ψ y) fun p => ?_))
  rw [← hψ.hk _ y vy, sph_same lu e.1.1 iy (hp p).2.2.2.1 (hp p).2.2.2.2, e.2.2, hψ.smul _ y vy]
end low
theorem mid_lt (hc : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E)) {m k : ℕ} (hm : m = 2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E))
    (hk : Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) < k) : m - k < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  have hp : 0 < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.mul_pos (pow_pos Rank.pos 2) hc
  rw [hm, mul_assoc]
  omega
theorem eigensystemMiddleDegree_holds : EigensystemMiddleDegree := by
  intro H E _ _ hB l u M i I h hm hM md L S T _ _ a hl ty k θ y v e hv hs nl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, in1, -, -, -, -, -, -, -, -, -, -, lu⟩ := H
  have hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics := in1.1.2.2.1
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact low_absurd hO lu md hl ty e hv hs nl lt
  obtain ⟨st, s, hst⟩ := LocallySymmetricDeRham.ConjugateHodgeStar.star_of LocallySymmetricDeRham.star_holds u.ι
  have hH := Harm.of u.w u.g hm.harm
  obtain ⟨P, pe, pi, pp⟩ := TensorStarDegree.star_end hst hH
  refine low_absurd hO lu md hl ty (k := Fintype.card u.ι - k) (y := P y)
    ⟨⟨LocallySymmetricDeRham.HarmonicModuleDecomposition.iso_eqv pe e.1.1, TensorStarDegree.star_phiModuleDegree hst hH hm.rep pp e.1.2⟩, fun z => e.2.1 (pi (by rw [z, map_zero])), fun t => ?_⟩
    hv hs nl (mid_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hB.2.2) u.dim gt)
  exact (LocallySymmetricDeRham.InertSplitComponents.alg_eq (ρ := M) (ρ' := M) P pe _ y).symm.trans (by rw [e.2.2 t, map_smul])
end LevelExtensionByPlace
end AutomorphicCohomology
