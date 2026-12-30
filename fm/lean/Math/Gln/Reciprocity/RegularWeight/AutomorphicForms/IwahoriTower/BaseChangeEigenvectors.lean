import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.QuadraticSteps
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace IwahoriEigenvalueBaseChange
open AutomorphicTensorProduct (cf localComponentClass und fd)
variable {k k' : Fld} [NumberField k] [NumberField k'] {N : ℕ}
theorem exactBaseChange_of_weak₂ (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X : TotallyRealFunctoriality.X2) (h : k ≤ k') (tk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k')
    (hN : 0 < N) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (P' : AutomorphicRepresentationsGL.Cusp k' (Fin N)) (u : P.Unitary) (u' : P'.Unitary)
    (W : AutomorphicTensorProduct.WBC h {cf P hN} {cf P' hN}) : BaseChangeAndInduction.IsExactAtSplitPlaces h {cf P hN} {cf P' hN} := by
  have uA : AutomorphicTensorProduct.Unit {cf P hN} := fun _ m => Multiset.mem_singleton.1 m ▸ u
  have uA' : AutomorphicTensorProduct.Unit {cf P' hN} := fun _ m => Multiset.mem_singleton.1 m ▸ u'
  have res := (X k k' h tk tK _ _ uA uA').1 W
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨S, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  exact CMBaseChange.exact_baseChange_of_restriction hy T fun v w m => TotallyRealModularity.QuadraticExtensionCharacter.bcw S T res m
theorem hasIwahoriEigenvector_up (I : AutomorphicTensorProduct.In) {h : k ≤ k'} (hN : 0 < N) {P : AutomorphicRepresentationsGL.Cusp k (Fin N)} {P' : AutomorphicRepresentationsGL.Cusp k' (Fin N)}
    (ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {cf P hN} {cf P' hN}) {w : Pl k'} {e : (ptV k (und h w)).K ≃+* (ptV k' w).K}
    (hs : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) (und h w) w e) (hf : fd h w = 1) {α : Fin N → ℂ} (hα : HasIwahoriEigenvector (P.loc (und h w)) α) :
    HasIwahoriEigenvector (P'.loc w) α := by
  have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (BaseChangeAndInduction.splE_incl hs hf).symm
  have c1 := BaseChangeAndInduction.InductionLocalClassLemmas.cl_eq_pull I.glob hs hf P P' hN ex
  have c2 := c1.trans (BaseChangeAndInduction.pull_cl (x := ptV k (und h w)) (y := ptV k' w) e.symm.toRingHom (P.loc (und h w)))
  have g1 := (I.glob k' N P' w hN).1
  have g0 := (I.glob k N P (und h w) hN).1
  have g2 : (BaseChangeAndInduction.pR e.symm.toRingHom (P.loc (und h w))).Good := (BaseChangeAndInduction.good_pull_iff ts).2 g0
  exact IwahoriEigenvectorPullback.hasIwahoriEigenvector_iso (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k' w) g2 g1 c2.symm) (IwahoriEigenvectorPullback.hasIwahoriEigenvector_pull ts hα)
theorem place_of_over_eq {K : Fld} [NumberField K] {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) : TotallyRealModularity.pl K v.P v.max = w :=
  IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
theorem hasIwahoriEigenvector_split (I : AutomorphicTensorProduct.In) (hL : PlaceSplittingProperties) {h : k ≤ k'} (hN : 0 < N) {P : AutomorphicRepresentationsGL.Cusp k (Fin N)} {P' : AutomorphicRepresentationsGL.Cusp k' (Fin N)}
    (ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {cf P hN} {cf P' hN}) {w : Pl k'} (v : UnitarySimilitudeShimura.Over k' w) (s : loc k v.P ≤ Gal k') {α : Fin N → ℂ}
    (hα : HasIwahoriEigenvector (P.loc (und h w)) α) : HasIwahoriEigenvector (P'.loc w) α := by
  obtain ⟨⟨u, hu⟩, hs, -⟩ := hL.2.2.2 k k' h w v
  have hf := (hs s).1
  obtain ⟨e, he⟩ := TotallyRealModularity.SplitPlaceGoodReduction.exists_completion_equiv_of_split h v.max s
  have e1 : TotallyRealModularity.pl k v.P v.max = und h w := IsDedekindDomain.HeightOneSpectrum.ext (by rw [u.ov, hu]; rfl)
  have e2 : TotallyRealModularity.pl k' v.P v.max = w := place_of_over_eq v
  revert e he
  rw [e1, e2]
  intro e he
  exact hasIwahoriEigenvector_up I hN ex he hf hα
end IwahoriEigenvalueBaseChange
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Pointwise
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
namespace NonPolarizableAndCovers
namespace EmbeddingsOverPlaceAscent
variable {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
theorem exists_other_place_over_prime (hL : PlaceSplittingProperties) {K₀ K E₀ : Fld} [NumberField K₀] [NumberField K] [IsCMField K] {N : ℕ} (hG : Gd K E₀ N p)
    (hE : E₀ ≤ K₀) (h₀ : K₀ ≤ K) (sa : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q K₀ K) {σ : G}
    (hσ : σ ∈ Gal K₀) (nσ : σ ∉ Gal K) : ∀ w ∈ ovP K p, ∃ w₁ ∈ ovP K p, w₁ ≠ w ∧ w₁ ≠ cP w := by
  intro w hw
  let v : UnitarySimilitudeShimura.Over K w := Classical.choice ((hL.2.2.1 K).2.2.1 w)
  have hp : (p : Zb) ∈ v.P := ((hL.2.2.1 K).2.2.2.1 w v p).1 hw
  obtain ⟨w₀, v₀, e0⟩ := (hL.2.2.1 K).1 (σ • v.P) (EllipticTateModule.BigImagePersistence.max_smul v.max σ)
  have p0 : (p : Zb) ∈ v₀.P := e0 ▸ EllipticTateModule.BigImagePersistence.nat_smul hp σ
  have hs : UnitarySimilitudeShimura.SplitE E₀ w := (hL.2.1 K E₀ w v hG.iq hG.le).1 (hG.spl p Fact.out (Or.inr rfl) v.P v.max hp)
  exact ⟨w₀, ((hL.2.2.1 K).2.2.2.1 w₀ v₀ p).2 p0, Crystallinity.CrystallineTowerWeights.place_ne_of_smul_notMem_gal h₀ v.max (sa _ v.max hp) hσ nσ v v₀ rfl e0,
    Crystallinity.CrystallineTowerWeights.ne_c hE v v₀ hσ e0 hs⟩
theorem mem_iff_norm {K : Type} [Field K] [NumberField K] (w : Pl K) (x : 𝓞 K) :
    x ∈ w.asIdeal ↔ ‖algebraMap K (Fv K w) (x : K)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have h1 : Valued.v (algebraMap K (Fv K w) (x : K)) = w.intValuation x :=
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap (𝓞 K) K x)).trans
      (IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap w x)
  rw [h1, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
theorem degree_one_and_exists_completion_equiv (hL : PlaceSplittingProperties) {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {w : Pl K} (v : UnitarySimilitudeShimura.Over K w)
    (s : loc k v.P ≤ Gal K) :
    AutomorphicTensorProduct.fd h w = 1 ∧ ∃ e : (ptV k (AutomorphicTensorProduct.und h w)).K ≃+* (ptV K w).K, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) (AutomorphicTensorProduct.und h w) w e := by
  obtain ⟨⟨u, hu⟩, hs, -⟩ := hL.2.2.2 k K h w v
  refine ⟨(hs s).1, ?_⟩
  obtain ⟨e, he⟩ := TotallyRealModularity.SplitPlaceGoodReduction.exists_completion_equiv_of_split h v.max s
  have e1 : TotallyRealModularity.pl k v.P v.max = AutomorphicTensorProduct.und h w := IsDedekindDomain.HeightOneSpectrum.ext (by rw [u.ov, hu]; rfl)
  have e2 : TotallyRealModularity.pl K v.P v.max = w := IwahoriEigenvalueBaseChange.place_of_over_eq v
  revert e he
  rw [e1, e2]
  exact fun e he => ⟨e, he⟩
theorem exists_embedding_over_extension {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {w : Pl K}
    {c : (ptV k (AutomorphicTensorProduct.und h w)).K ≃+* (ptV K w).K} (hs : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) (AutomorphicTensorProduct.und h w) w c) (hf : AutomorphicTensorProduct.fd h w = 1)
    {τ : k →+* ℂ} (hτ : OvT ι τ (AutomorphicTensorProduct.und h w)) : ∃ τ' : K →+* ℂ, OvT ι τ' w ∧ τ'.comp (AutomorphicRepresentationsGL.incl h) = τ := by
  obtain ⟨e, ⟨ec, ea⟩, c3⟩ := UniformiserEmbeddings.ex_data ι hτ
  let c' : Fv k (AutomorphicTensorProduct.und h w) ≃+* Fv K w := c
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c'.symm := (BaseChangeAndInduction.splE_incl hs hf).symm
  have e2 : ∀ a : k, c'.symm (algebraMap K (Fv K w) (AutomorphicRepresentationsGL.incl h a)) = algebraMap k (Fv k (AutomorphicTensorProduct.und h w)) a := fun a =>
    c'.symm_apply_eq.2 (hs.2 a).symm
  refine ⟨ι.toRingHom.comp (e.comp (c'.symm.toRingHom.comp (algebraMap K (Fv K w)))), fun x => ?_, RingHom.ext fun a => ?_⟩
  · have e1 : ι.symm ((ι.toRingHom.comp (e.comp (c'.symm.toRingHom.comp (algebraMap K (Fv K w))))) (x : K)) =
        e (c'.symm (algebraMap K (Fv K w) (x : K))) := by simp
    rw [e1, UniformiserEmbeddings.e_lt e c3, tp.nrm, mem_iff_norm]
  · show ι (e (c'.symm (algebraMap K (Fv K w) (AutomorphicRepresentationsGL.incl h a)))) = τ a
    rw [e2, ea a, RingEquiv.apply_symm_apply]
theorem two_up (hL : PlaceSplittingProperties) {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K)
    (sp : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q k K)
    (H : ∀ u ∈ ovP k p, ∃ τ τ', τ ≠ τ' ∧ OvT ι τ u ∧ OvT ι τ' u) :
    ∀ w ∈ ovP K p, ∃ τ τ', τ ≠ τ' ∧ OvT ι τ w ∧ OvT ι τ' w := by
  intro w hw
  let v : UnitarySimilitudeShimura.Over K w := Classical.choice ((hL.2.2.1 K).2.2.1 w)
  have hp : (p : Zb) ∈ v.P := ((hL.2.2.1 K).2.2.2.1 w v p).1 hw
  obtain ⟨hf, c, hc⟩ := degree_one_and_exists_completion_equiv hL h v (sp v.P v.max hp)
  obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k K h w v
  have hu' : AutomorphicTensorProduct.und h w ∈ ovP k p := ((hL.2.2.1 k).2.2.2.1 _ u p).2 (hu ▸ hp)
  obtain ⟨τ, τ', ne, o, o'⟩ := H _ hu'
  obtain ⟨σ, so, sc⟩ := exists_embedding_over_extension h hc hf o
  obtain ⟨σ', so', sc'⟩ := exists_embedding_over_extension h hc hf o'
  exact ⟨σ, σ', fun e => ne (by rw [← sc, ← sc', e]), so, so'⟩
end EmbeddingsOverPlaceAscent
end NonPolarizableAndCovers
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
namespace NonPolarizableAndCovers
open _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius in
theorem splitBaseChangeRefinement_of_steps (hQF : QuadraticStepExistence) (hL : PlaceSplittingProperties) (hCS : ConjugateSelfDualPolarisation) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X : TotallyRealFunctoriality.X2) : SplitBaseChangeRefinement := by
  intro k _ _ p _ ι n P a r rc wt hr two
  obtain ⟨T₀, hT, k₁, i1, i2, E₀, P₁, h₁, S₁, R₁, G₁, s₁, sa₁⟩ := SatakeBaseChangeRelation.exists_imaginary_step_splitAt hL hQF hCS P a rc wt hr
  have W₁ : TowerInvariantIteration.TwInv ι n r T₀ P a h₁ P₁ := ⟨S₁, R₁, s₁, sa₁⟩
  have bd : 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * Module.finrank ℚ k₁ := by
    have h1 := Nat.lt_two_pow_self (n := 2 * (n + 1) + 8)
    have h2 := Module.finrank_pos (R := ℚ) (M := k₁)
    have h3 : 2 ^ (2 * (n + 1) + 8) ≤ 2 ^ (2 * (n + 1) + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  obtain ⟨K₀, K, i0, i3, i4, h, Pi, W, G, hE, h₀, rq, deg, sa, σ, hσ, nσ⟩ :=
    TowerInvariantIteration.loop hL hQF hT _ k₁ h₁ P₁ W₁ G₁ bd
  have bl : IsLargeBaseField K E₀ (n + 1) p := hL.1 K E₀ (n + 1) p Fact.out G rq deg
  have G' : Gd K E₀ n p := ⟨G.iq, G.le, G.two, G.unr, fun l hl hor => G.spl l hl (hor.imp_left fun e => by omega)⟩
  have bs : IsLargeCMField K (n + 1) := (hL.1 K E₀ n p Fact.out G' rq (by omega)).2.1
  have hfin := (hCS k p ι (n + 1) P (fun _ => 1) (Nat.succ_pos n) rc).1
  have ex := IwahoriEigenvalueBaseChange.exactBaseChange_of_weak₂ I S T X h (Or.inr inferInstance) (Or.inr inferInstance) (Nat.succ_pos n) P Pi
    (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc) (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC W.sv.rc) (SatakeBaseChangeRelation.weakBaseChange_of_isSatakeBaseChange (Nat.succ_pos n) hfin W.rel)
  refine ⟨K, i3, i4, h, Pi, ⟨⟨E₀, bl⟩, bs, bl.2.2, EmbeddingsOverPlaceAscent.exists_other_place_over_prime hL G hE h₀ sa hσ nσ,
    EmbeddingsOverPlaceAscent.two_up hL h W.sp two⟩, ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC W.sv.rc, W.sv.rc.2, W.sv.wt⟩, W.sph,
    ⟨W.sv.rep, W.sv.ss, Filter.eventually_cofinite.2 ((finite_places_over_primes (K := K) hT).subset fun w hw =>
      by_contra fun hc => hw fun v => (W.sv.fr w v (off_of hL v fun l hl hm => hc ⟨l, hl, hm⟩)).2)⟩, W.sp,
    fun w hw => ?_⟩
  let v : UnitarySimilitudeShimura.Over K w := Classical.choice ((hL.2.2.1 K).2.2.1 w)
  have hp : (p : Zb) ∈ v.P := ((hL.2.2.1 K).2.2.2.1 w v p).1 hw
  have hf := ((hL.2.2.2 k K h w v).2.1 (W.sp v.P v.max hp)).1
  refine ⟨fun α hα => IwahoriEigenvalueBaseChange.hasIwahoriEigenvector_split I hL (Nat.succ_pos n) ex v (W.sp v.P v.max hp) hα, fun s => ?_⟩
  obtain ⟨s1, e1⟩ := W.rel w s
  refine ⟨s1, ?_⟩
  rw [e1, hf]
  simp
end NonPolarizableAndCovers
end
end
