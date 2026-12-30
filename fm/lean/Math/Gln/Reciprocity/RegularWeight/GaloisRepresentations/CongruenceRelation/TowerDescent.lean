import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CrystallineClause
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.AnyWeightTwist
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
namespace SphericalEichlerShimura
open UnitaryTraceFormula UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory UnitarySimilitudeShimura.HeckePolynomialTransfer Crystallinity.ShimuraVarietyDatum in
theorem crystalline_eichlerShimura_of_spherical (h : ShimuraGaloisCongruence) : AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)) (s : Pl k),
    UnitarySimilitudeShimura.Base k E₀ → UnitaryLift.Unr k → Odd N → 1 < N → Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) →
    ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → (P.loc w).Sph →
        UnitarySimilitudeShimura.CrisBox (N - 1) k v.P r ∧ PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))) := by
  intro k _ _ p _ ι E₀ N P s hB hU hO h1 hCoh hSph hs hSC
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have hN : 0 < N := by omega
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  let S : Finset (Pl k) := {s, conjPlace k s}
  have hS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hSC, hs, by simp [S]⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I cs hN hSC, ?_, by simp [S, cPl_cPl]⟩
      rw [cPl_cPl]; exact hs.symm
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := TameTaylorWilesSystems.exB k N C S hU hO h1 ⟨s, by simp [S]⟩ fun w hw => (hS w hw).2
  have soft := AutomorphicTensorProduct.ubsoft k B N C S A hU hO h1 hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (P.loc w).Sph → w ∉ S := fun w hsw hw =>
    UnitarySimilitudeShimura.SupercuspidalBaseChange.not_sph I.glob h1 (UnitarySimilitudeShimura.SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hsw
  obtain ⟨π', c1, c2, c3, c4⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent k B N C S A hU hO h1 hD (weightZero₃ A) P un cs w0 scS hSph
  have const := const_T H c1
  have mo := AutomorphicTensorProduct.TensorProductFromCohomology.unitary_multiplicity_one_holds k B N C S A hU hO h1 hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
    (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
  obtain ⟨r, r1, r2, r4⟩ := h k E₀ B N C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  refine ⟨r, ⟨r1, r2, fun w v hw hsp' => ?_⟩, fun w v hw hsp' hsph => ?_⟩
  · have hsph : (P.loc w).Sph := by
      by_contra h
      exact hw (Or.inr h)
    have hwp : (p : 𝓞 k) ∉ w.asIdeal := fun h => hw (Or.inl h)
    obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    have := (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).1
      fun h => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h)
    rw [← e] at this
    have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
      obtain ⟨m, hm⟩ := hO
      have e1 : (N - 1) / 2 = m := by omega
      have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
      rw [e1, e2, Complex.cpow_natCast]
    have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
        ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
      simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
    change UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
    rw [e']
    exact this
  · obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    have := (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).2 ((UnitarySimilitudeShimura.Cg.nat_over v p).1 hw)
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    rw [← e] at h2
    have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
      obtain ⟨m, hm⟩ := hO
      have e1 : (N - 1) / 2 = m := by omega
      have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
      rw [e1, e2, Complex.cpow_natCast]
    have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
        ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
      simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
    rw [e']
    exact h2
end SphericalEichlerShimura
end EichlerShimuraIwahori
end
end
section
noncomputable section
namespace EichlerShimuraIwahori
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E Crystallinity.ShimuraVarietyDatum

theorem shimuraGaloisImplication_holds : ShimuraGaloisImplication := fun hAE hD hPR hSh hR hLw =>
  GaloisCongruenceRelation.shimuraGaloisCongruence_of stSoft crystallineSemisimplificationTwist_holds hAE hD hPR hSh hR hLw eExtE' eHk (eEig stSoft) eSph eGal E.eSplit E.eIso

open UnitaryTraceFormula UnitaryBaseChange AutomorphicRepresentationsGL in
theorem cuspGaloisImplication_holds : CuspGaloisImplication := fun h k _ _ p _ ι E₀ n P s hB hU hE h0 hC hS hs hSC =>
  SphericalEichlerShimura.crystalline_eichlerShimura_of_spherical h k p ι E₀ (n + 1) P s hB hU hE.add_one (by omega) hC hS hs hSC

end EichlerShimuraIwahori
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
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraWeightStep
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
def EichlerShimuraAtPlace {N : ℕ} (ι : Ql p ≃+* ℂ) (k : Fld) (Q : Ideal Zb) (r : Rep N (Ol p)) (q₀ : ℕ) (H₀ : ℂ[X]) : Prop :=
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j Q → ∀ f, q₀ = p ^ f → PolynomialKillsDcris (PadicHodge.localGaloisComap j k Q) (PadicHodge.localPullbackRep j r) f (H₀.map ι.symm.toRingHom)
theorem eichlerShimuraAtPlace_of_polynomialKillsDcrisAt {N : ℕ} {ι : Ql p ≃+* ℂ} {k : Fld} [NumberField k] {w : Pl k} {v : UnitarySimilitudeShimura.Over k w} {r : Rep N (Ol p)}
    {H : ℂ[X]} {Q : Ideal Zb} {q₀ : ℕ} (h : PolynomialKillsDcrisAt ι v r H) (hv : v.P = Q) (hq : UnitarySimilitudeShimura.qw w = q₀) : EichlerShimuraAtPlace ι k Q r q₀ H := by
  intro j hj f hf
  subst hv hq
  exact h j hj f hf
theorem polynomialKillsDcrisAt_of_eichlerShimuraAtPlace {N : ℕ} {ι : Ql p ≃+* ℂ} {k : Fld} [NumberField k] {w : Pl k} {v : UnitarySimilitudeShimura.Over k w} {r : Rep N (Ol p)}
    {H : ℂ[X]} (h : EichlerShimuraAtPlace ι k v.P r (UnitarySimilitudeShimura.qw w) H) : PolynomialKillsDcrisAt ι v r H := fun j hj f hf => h j hj f hf
theorem eq_down {N : ℕ} {ι : Ql p ≃+* ℂ} {k k' : Fld} {Q : Ideal Zb} {r : Rep N (Ol p)} {q₀ : ℕ} {H₀ : ℂ[X]}
    (e : loc k Q = loc k' Q) (h : EichlerShimuraAtPlace ι k' Q r q₀ H₀) : EichlerShimuraAtPlace ι k Q r q₀ H₀ := by
  intro j hj f hf
  have := h j hj f hf
  unfold PadicHodge.localGaloisComap at this ⊢
  rwa [e]
structure TowerFieldData {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Q : Ideal Zb) (q₀ : ℕ) (H₀ : ℂ[X]) (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) : Prop where
  racsdc : Pi.IsRegularAlgebraicConjSelfDual
  weight : Pi.Wt a
  isrep : IsRep (Gal k) r
  semis : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  frob : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
  sphQ : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → (Pi.loc w).Sph
  polyQ : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)) = H₀ ∧ UnitarySimilitudeShimura.qw w = q₀
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb} {q₀ : ℕ} {H₀ : ℂ[X]}
theorem TowerFieldData.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a}
    (S : TowerFieldData ι n r T Q q₀ H₀ Pi a) (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.frob w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1
theorem exists_towerFieldData_baseChange (hL : PlaceSplittingProperties) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : TowerFieldData ι n r T Q q₀ H₀ Pi a) (q : IsQuadraticStep k R T X e k' m δ η) (sa : SplitAt Q k k') :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), TowerFieldData ι n r T Q q₀ H₀ Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := bcw q (Nat.succ_pos n) S.racsdc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.weight, rep_mono S.isrep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.isrep.1) S.semis, ?_, ?_, ?_⟩,
    fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.frob _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.isrep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sphQ _ u (hu.trans hv))).1
  · intro w v hv
    obtain ⟨⟨u, hu⟩, hs, -⟩ := hL.2.2.2 k k' h w v
    have uq : u.P = Q := hu.trans hv
    obtain ⟨fd1, qv1⟩ := hs (by rw [hv]; exact sa)
    obtain ⟨e1, e2⟩ := S.polyQ _ u uq
    obtain ⟨-, es⟩ := hbc w (S.sphQ _ u uq)
    refine ⟨?_, ?_⟩
    · rw [← e1, es, fd1]
      simp only [pow_one, Multiset.map_id']
      unfold UnitaryTraceFormula.NormalizedHeckePolynomial
      rw [qv1]
    · rw [← e2]
      have a1 := UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ w
      have a2 := UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ (AutomorphicTensorProduct.und h w)
      rw [qv1, ← a2] at a1
      exact_mod_cast a1
end
end EichlerShimuraIwahori.EichlerShimuraWeightStep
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
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraTower
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius EichlerShimuraIwahori.EichlerShimuraWeightStep
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb} {q₀ : ℕ} {H₀ : ℂ[X]}
theorem exists_split_real_quadratic_step {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : TowerFieldData ι n r T Q q₀ H₀ Pi a) (hG : UnitaryTraceFormula.Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerFieldData ι n r T Q q₀ H₀ Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ UnitaryTraceFormula.Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.isrep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  obtain ⟨hle, Pi', S', sp⟩ := exists_towerFieldData_baseChange hL hT S q hsa
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
theorem last (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hC : EichlerShimuraOverBaseFields) (hT : ∀ l ∈ T, l.Prime) {k₀ k₁ K E₀ : Fld} [NumberField k₀]
    [NumberField K] [IsCMField K] (h0 : k₀ ≤ k₁) (h1 : k₁ ≤ K) (hE : E₀ ≤ k₀) {M : ℕ} {Pi : Cusp K (Fin (n + 1))}
    {a : (K →+* ℂ) → Fin (n + 1) → ℤ} (S : TowerFieldData ι n r T Q q₀ H₀ Pi a) (hG : UnitaryTraceFormula.Gd K E₀ (M + 1) p) (hS : SphIn Pi)
    (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) (deg : 2 * (M + 1) + 8 ≤ Module.finrank ℚ K)
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (sa : SplitAt Q k₀ K) {σ₁ σ₂ : G} (s1 : σ₁ ∈ Gal k₀) (n1 : σ₁ ∉ Gal k₁)
    (s2 : σ₂ ∈ Gal k₁) (n2 : σ₂ ∉ Gal K) (ev : Even M) (pos : 0 < n)
    (bd : ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) : EichlerShimuraAtPlace ι K Q r q₀ H₀ := by
  have bl : IsLargeBaseField K E₀ (M + 1) p := hL.1 K E₀ (M + 1) p Fact.out hG rq deg
  have coh : Coh a Pi := ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.racsdc, S.racsdc.2, S.weight⟩
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have at' : AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.isrep, S.semis, fun w v hw hE => (S.frob w v (off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have hs : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), (p : Zb) ∈ v'.P → UnitarySimilitudeShimura.SplitE E₀ u := fun u v' h =>
    (hL.2.1 K E₀ u v' hG.iq hG.le).1 (hG.spl p Fact.out (Or.inr rfl) v'.P v'.max h)
  have wS := hs w v (hv ▸ hp)
  have wo : w ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w v p).2 (hv ▸ hp)
  have := hC K p ι E₀ M n Pi a _ r ev pos bl coh bd hS fS' at' w v wo (S.sphQ w v hv) wS
    (free_of_two_real_steps hL hP h0 h1 hE hQ sa s1 n1 s2 n2 hp ι v hv hs)
  obtain ⟨e1, e2⟩ := S.polyQ w v hv
  rw [e1] at this
  exact eichlerShimuraAtPlace_of_polynomialKillsDcrisAt this hv e2
theorem climb (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hQF : QuadraticStepExistence) (hC : EichlerShimuraOverBaseFields) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld} {M : ℕ}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even M) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      TowerFieldData ι n r T Q q₀ H₀ Pi a → UnitaryTraceFormula.Gd k E₀ (M + 1) p → SphIn Pi → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) →
      2 * (M + 1) + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → EichlerShimuraAtPlace ι k Q r q₀ H₀ := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁, σ₁, s1, n1⟩ := exists_split_real_quadratic_step hL hQF hT S hG hS hQ hp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂, σ₂, s2, n2⟩ := exists_split_real_quadratic_step hL hQF hT S₁ G₁ t₁ hQ hp
    have sa : SplitAt Q k k₂ := fun g hg => sa₂ ⟨hg.1, sa₁ hg⟩
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := last hL hP hC hT h h' hG.le S₂ G₂ t₂ rq (by rw [d₂, d₁]; omega) hQ hp sa s1 n1 s2 n2 ev pos (fun τ => bd _)
    exact eq_down (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa₁) (eq_down (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h' sa₂) this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa, -⟩ := exists_split_real_quadratic_step hL hQF hT S hG hS hQ hp
    have := ih k' Pi' _ S' G' s' (fun τ => bd _) (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact eq_down (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa) this
end
theorem eichlerShimuraRankGeTwoOfBaseField_holds : EichlerShimuraRankGeTwoOfBaseField := by
  intro hQF hL hCS hP hLw hC k _ _ p _ ι n Pi r rc rep ss fr w v hw hsph pos
  obtain ⟨a, wt⟩ := rc.1
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : TowerFieldData ι n r T v.P (UnitarySimilitudeShimura.qw w) (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w))) Pi a := by
    refine ⟨rc, wt, rep, ss, fun w' v' ho => ?_, fun w' v' e => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact ⟨rfl, rfl⟩
  obtain ⟨M, ev, bd⟩ : ∃ M : ℕ, Even M ∧ ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M := by
    obtain ⟨C, hC'⟩ := (Set.finite_range fun τ : k →+* ℂ => a τ 0 - a τ (Fin.last n) + n).bddAbove
    refine ⟨2 * C.toNat, even_two_mul _, fun τ => ?_⟩
    have : a τ 0 - a τ (Fin.last n) + n ≤ C := hC' (Set.mem_range_self τ)
    push_cast
    omega
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  obtain ⟨hle, Pi', S', sp⟩ := exists_towerFieldData_baseChange hL hT1 S q sa
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : UnitaryTraceFormula.Gd k' (IntermediateField.adjoin ℚ {δ}) (M + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * Module.finrank ℚ k' := by
    have h1 : 2 * (M + 1) + 8 < 2 ^ (2 * (M + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (M + 1) + 8) ≤ 2 ^ (2 * (M + 1) + 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact polynomialKillsDcrisAt_of_eichlerShimuraAtPlace (eq_down (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)
    (climb hL hP hQF hC hT1 v.max hpv ev pos (2 * (M + 1) + 8) k' Pi' _ S' gd sph (fun τ => bd _) hd))
end EichlerShimuraIwahori.EichlerShimuraTower
end
end
section
namespace EichlerShimuraIwahori
theorem eichlerShimuraBaseFieldOfInputs_holds₂ : EichlerShimuraBaseFieldOfInputs := CongruenceRelationAnyWeight.eichlerShimuraBaseFieldOfInputs_holds
theorem eichlerShimuraRankGeTwoOfBaseField_holds₂ : EichlerShimuraRankGeTwoOfBaseField := EichlerShimuraTower.eichlerShimuraRankGeTwoOfBaseField_holds
end EichlerShimuraIwahori
end
