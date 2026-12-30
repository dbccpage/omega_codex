import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.SplitBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorsCommute
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRelationOfFrobenius
variable {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}

theorem iwahoriCongruence_of_frobeniusHecke {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} {H : ℂ[X]} (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r H) :
    EichlerShimuraIwahori.IwN ι k P r H := by
  refine ⟨fun φ hφ => ?_, fun s hs => ?_⟩
  · rw [← h.2 φ hφ, Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id,
      Matrix.aeval_self_charpoly]
    exact IsNilpotent.zero
  · have e : gen r s = 1 := by rw [gen, h.1 s hs, map_one]
    rw [e, Units.val_one, sub_self]
    exact IsNilpotent.zero

theorem iwahoriCongruence_congr {k : Fld} {P : Ideal Zb} {r r' : Rep N (Ol p)} {H : ℂ[X]} (e : ∀ g ∈ Gal k, gen r g = gen r' g)
    (h : EichlerShimuraIwahori.IwN ι k P r' H) : EichlerShimuraIwahori.IwN ι k P r H :=
  ⟨fun φ hφ => by rw [e _ (inv_mem hφ.1)]; exact h.1 φ hφ, fun s hs => by rw [e s hs.2]; exact h.2 s hs⟩

theorem iwahoriCongruence_descend_of_splitAt {k K : Fld} [NumberField k] {P : Ideal Zb} [P.IsMaximal] {r : Rep N (Ol p)} {H : ℂ[X]}
    (s : SplitAt P k K) (c : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card (𝓞 K ⧸ P.under (𝓞 K)))
    (h : EichlerShimuraIwahori.IwN ι K P r H) : EichlerShimuraIwahori.IwN ι k P r H :=
  ⟨fun φ hφ => h.1 φ ⟨s ⟨frob_Dec hφ, hφ.1⟩, by rw [← c]; exact hφ.2⟩,
    fun g hg => h.2 g ⟨hg.1, s ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩⟩⟩

theorem card_residueField_eq_residueCard {k : Fld} [NumberField k] {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) :
    (Nat.card (𝓞 k ⧸ v.P.under (𝓞 k)) : ℝ) = SymplecticTransfer.qv w := by
  have e : v.P.under (𝓞 k) = w.asIdeal := v.ov.symm
  rw [e, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem card_eq {k K : Fld} [NumberField k] [NumberField K] {w : Pl k} {w' : Pl K} (v : UnitarySimilitudeShimura.Over k w) (v' : UnitarySimilitudeShimura.Over K w') (hv : v.P = v'.P)
    (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv w') : Nat.card (𝓞 k ⧸ v.P.under (𝓞 k)) = Nat.card (𝓞 K ⧸ v.P.under (𝓞 K)) := by
  have a := card_residueField_eq_residueCard v
  have b := card_residueField_eq_residueCard v'
  rw [← hv] at b
  exact_mod_cast a.trans (hq.trans b.symm)

theorem charpoly_fin_one {R : Type} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) : A.charpoly = X - C (A 0 0) := by
  simp [Matrix.charpoly]

theorem eq_of_charpoly_eq_fin_one {R : Type} [CommRing R] [Nontrivial R] {A B : Matrix (Fin 1) (Fin 1) R} (h : A.charpoly = B.charpoly) :
    A = B := by
  rw [charpoly_fin_one, charpoly_fin_one] at h
  have := congrArg (Polynomial.coeff · 0) h
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_inj] at this
  ext i j
  fin_cases i; fin_cases j
  exact this

end EichlerShimuraIwahori.IwahoriRelationOfFrobenius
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
namespace EichlerShimuraIwahori.IwahoriTowerStepData
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
structure IwahoriTowerStep₂ {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Q : Ideal Zb) (q₀ : ℝ) (H₀ : ℂ[X]) (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) : Prop where
  racsdc : Pi.IsRegularAlgebraicConjSelfDual
  weight : Pi.Wt a
  isrep : IsRep (Gal k) r
  semis : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  frob : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
  iwQ : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q →
    (∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector (Pi.loc w) α ∧ UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (EichlerShimuraIwahori.ms α) = H₀) ∧ SymplecticTransfer.qv w = q₀

theorem heckePolynomial_eq_of_residueCard_eq {k k' : Fld} [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k'] {w : Pl k} {w' : Pl k'}
    (N : ℕ) (s : Multiset ℂ) (e : SymplecticTransfer.qv w = SymplecticTransfer.qv w') : UnitaryTraceFormula.NormalizedHeckePolynomial N w s = UnitaryTraceFormula.NormalizedHeckePolynomial N w' s := by
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial; rw [e]

def overPlaceUnderMaximalIdeal (K : Fld) [NumberField K] (Q : Ideal Zb) (hQ : Q.IsMaximal) : UnitarySimilitudeShimura.Over K (TotallyRealModularity.pl K Q hQ) :=
  ⟨Q, hQ, (PolarisedDeformation.pt K Q hQ).ov.symm⟩

section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb} {q₀ : ℝ} {H₀ : ℂ[X]}
theorem IwahoriTowerStep₂.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a}
    (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a) (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.frob w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1

theorem IwahoriTowerStep₂.card (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a}
    (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a) (hQ : Q.IsMaximal) : (Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) : ℝ) = q₀ := by
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 k).1 Q hQ
  have := EichlerShimuraIwahori.IwahoriRelationOfFrobenius.card_residueField_eq_residueCard v
  rw [hv] at this
  exact this.trans (S.iwQ w v hv).2

theorem exists_iwahoriTowerStep_baseChange (hL : PlaceSplittingProperties) (hLoc : NonPolarizableAndCovers.IwahoriRefinements) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k']
    [IsCMField k] [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k}
    {Pi : Cusp k (Fin (n + 1))} {a} (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a) (q : IsQuadraticStep k R T X e k' m δ η)
    (sa : SplitAt Q k k') (hQ : Q.IsMaximal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc, hex⟩ := EichlerShimuraIwahori.BaseChangeSatakeParameters.baseChange_satake_pow q (Nat.succ_pos n) S.racsdc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.weight, rep_mono S.isrep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.isrep.1) S.semis, ?_, ?_⟩,
    fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.frob _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.isrep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, hs, -⟩ := hL.2.2.2 k k' h w v
    have uq : u.P = Q := hu.trans hv
    obtain ⟨-, qv1⟩ := hs (by rw [hv]; exact sa)
    obtain ⟨-, q2⟩ := S.iwQ _ u uq
    refine ⟨?_, qv1.trans q2⟩
    have ew : w = TotallyRealModularity.pl k' Q hQ := (hL.2.2.1 k').2.1 w _ v (overPlaceUnderMaximalIdeal k' Q hQ) hv
    have eu : AutomorphicTensorProduct.und h w = TotallyRealModularity.pl k Q hQ := (hL.2.2.1 k).2.1 _ _ u (overPlaceUnderMaximalIdeal k Q hQ) uq
    obtain ⟨⟨α, hα, hH⟩, -⟩ := S.iwQ _ (overPlaceUnderMaximalIdeal k Q hQ) rfl
    obtain ⟨e0, he0⟩ := TotallyRealModularity.SplitPlaceGoodReduction.exists_completion_equiv_of_split h hQ sa
    obtain ⟨α', hα', hm⟩ := EichlerShimuraIwahori.IwahoriBaseChangeSplitPlace.hasIwahoriEigenvector_split_baseChange hLoc (Nat.succ_pos n) Pi Pi' hex he0 hα
    have qe : SymplecticTransfer.qv (TotallyRealModularity.pl k' Q hQ) = SymplecticTransfer.qv (TotallyRealModularity.pl k Q hQ) := by rw [← ew, ← eu]; exact qv1
    subst ew
    exact ⟨α', hα', by rw [hm, heckePolynomial_eq_of_residueCard_eq (n + 1) _ qe, hH]⟩
end
end EichlerShimuraIwahori.IwahoriTowerStepData
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRelationRankOne
open EichlerShimuraIwahori.IwahoriRelationOfFrobenius
variable {p : ℕ} [Fact p.Prime]

theorem unlinked_fin_one {E : Type} [Field E] [NumberField E] (w : AdelicSymplecticBasics.Pl E) {α : Fin 1 → ℂ} (h : ∀ i, α i ≠ 0) :
    SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w) α := fun i j => by
  fin_cases i; fin_cases j
  intro e
  have q1 : (SymplecticTransfer.qv w : ℂ) ≠ 1 := by
    have := SymplecticTransfer.one_lt_residueCard₇ w
    intro c
    have : SymplecticTransfer.qv w = 1 := by exact_mod_cast c
    linarith
  apply q1
  have := h 0
  have e' : (1 : ℂ) * α 0 = (SymplecticTransfer.qv w : ℂ) * α 0 := by simpa using e
  exact (mul_right_cancel₀ this e').symm

theorem zero_case (hG : WeakGaloisRepresentationsOfCuspForms) (hL : NonPolarizableAndCovers.IwahoriRefinements) (hCS : ConjugateSelfDualPolarisation) {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ)
    (P : Cusp k (Fin 1)) (r : Rep 1 (Ol p)) (rc : P.IsRegularAlgebraicConjSelfDual) (rep : IsRep (Gal k) r)
    (fr : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial 1 w (AutomorphicTensorProduct.sat (P.loc w))))
    (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (α : Fin 1 → ℂ) (hw : w ∉ ovP k p) (h : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) α) :
    EichlerShimuraIwahori.IwN ι k v.P r (NormalizedHeckePolynomial 1 w (EichlerShimuraIwahori.ms α)) := by
  have g := (BaseChangeAndInduction.Main.glob k 1 P w one_pos).1
  obtain ⟨hs, hsat, -⟩ := (hL k w 1 (P.loc w) one_pos g).2.2 α h
  have sph := hs (unlinked_fin_one w h.1)
  obtain ⟨r', rep', -, -, fr'⟩ := hG k p ι 1 P one_pos rc
  have h0 : ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r
      (∏ _i : Unit, NormalizedHeckePolynomial 1 u (AutomorphicTensorProduct.sat (P.loc u))) := by simpa using fr
  have h1 : ∀ _i : Unit, ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r'
      (NormalizedHeckePolynomial 1 u (AutomorphicTensorProduct.sat (P.loc u))) := fun _ => by
    have sf := (hCS k p ι 1 P r one_pos rc).1
    have of : ∀ᶠ u in cofinite, u ∉ ovP k p := (UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)).eventually_cofinite_notMem
    filter_upwards [sf, of] with u hs' ho v' using fr' u v' ho hs'
  have cp := RegularReciprocity.RestrictedParameterSupport.charpoly_eq_prod_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ι r (fun _ : Unit => r')
    (fun _ u => NormalizedHeckePolynomial 1 u (AutomorphicTensorProduct.sat (P.loc u))) rep (fun _ => rep') h0 h1
  have e : ∀ g ∈ Gal k, gen r g = gen r' g := fun g hg => Units.ext (eq_of_charpoly_eq_fin_one (by simpa using cp g hg))
  refine iwahoriCongruence_congr e ?_
  show EichlerShimuraIwahori.IwN ι k v.P r' (NormalizedHeckePolynomial 1 w (Finset.univ.val.map α))
  rw [← hsat sph]
  exact iwahoriCongruence_of_frobeniusHecke (fr' w v hw sph)

end EichlerShimuraIwahori.IwahoriRelationRankOne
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
namespace EichlerShimuraIwahori.IwahoriTowerDescent
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius EichlerShimuraIwahori.IwahoriTowerStepData EichlerShimuraIwahori.IwahoriRelationOfFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb} {q₀ : ℝ} {H₀ : ℂ[X]} {l : ℕ}

theorem down (hL : PlaceSplittingProperties) {k k' : Fld} [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k'] (hQ : Q.IsMaximal)
    {Pi : Cusp k (Fin (n + 1))} {a} {Pi' : Cusp k' (Fin (n + 1))} {a'} (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a)
    (S' : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi' a') (sa : SplitAt Q k k') (h : EichlerShimuraIwahori.IwN ι k' Q r H₀) : EichlerShimuraIwahori.IwN ι k Q r H₀ := by
  have : Q.IsMaximal := hQ
  have c1 := S.card hL hQ
  have c2 := S'.card hL hQ
  exact iwahoriCongruence_descend_of_splitAt sa (by exact_mod_cast c1.trans c2.symm) h

theorem exists_iwahoriTowerStep_real_quadratic {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hLoc : NonPolarizableAndCovers.IwahoriRefinements) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k]
    [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a} (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a) (hG : UnitaryTraceFormula.Gd k E₀ N p) (hS : SphIn Pi)
    (hQ : Q.IsMaximal) (hl : (l : Zb) ∈ Q) (hlp : l.Prime) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ UnitaryTraceFormula.Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.isrep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {l} T X fX gX hG.unr
  have hsa : SplitAt Q k k' := q.at' _ (q.spl l (by simp) hlp Q hQ hl)
  obtain ⟨hle, Pi', S', sp⟩ := exists_iwahoriTowerStep_baseChange hL hLoc hT S q hsa hQ
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa⟩
  exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))

theorem iwahoriCongruence_last_field (hL : PlaceSplittingProperties) (hB : IwB) (hT : ∀ l ∈ T, l.Prime) {K E₀ : Fld} [NumberField K] [IsCMField K]
    {Pi : Cusp K (Fin (n + 1))} {a : (K →+* ℂ) → Fin (n + 1) → ℤ} (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a)
    (hG : UnitaryTraceFormula.Gd K E₀ (n + 1) p) (hS : SphIn Pi) (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m)
    (deg : 2 * (n + 1) + 8 ≤ Module.finrank ℚ K) (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) (hD : Dec Q ≤ Gal E₀)
    (pos : 0 < n) : EichlerShimuraIwahori.IwN ι K Q r H₀ := by
  have bl : IsLargeBaseField K E₀ (n + 1) p := hL.1 K E₀ (n + 1) p Fact.out hG rq deg
  have coh : Coh a Pi := ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.racsdc, S.racsdc.2, S.weight⟩
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have at' : AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.isrep, S.semis, fun w v hw hE => (S.frob w v (off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have wS : UnitarySimilitudeShimura.SplitE E₀ w := (hL.2.1 K E₀ w v hG.iq hG.le).1 (hv ▸ hD)
  have wo : w ∉ ovP K p := fun h => hp (hv ▸ ((hL.2.2.1 K).2.2.2.1 w v p).1 h)
  obtain ⟨⟨α, hα, hH⟩, -⟩ := S.iwQ w v hv
  have := hB K p ι E₀ n Pi a _ r w v α pos bl coh hS fS' at' wo wS hα
  rw [hH, hv] at this
  exact this

theorem iwahoriRelation_of_tower_induction (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hLoc : NonPolarizableAndCovers.IwahoriRefinements) (hB : IwB) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) (hD : Dec Q ≤ Gal E₀) (hl : (l : Zb) ∈ Q) (hlp : l.Prime) (pos : 0 < n)
    (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a → UnitaryTraceFormula.Gd k E₀ (n + 1) p → SphIn Pi →
      2 * (n + 1) + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → EichlerShimuraIwahori.IwN ι k Q r H₀ := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁⟩ := exists_iwahoriTowerStep_real_quadratic hL hQF hLoc hT S hG hS hQ hl hlp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂⟩ := exists_iwahoriTowerStep_real_quadratic hL hQF hLoc hT S₁ G₁ t₁ hQ hl hlp
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := iwahoriCongruence_last_field hL hB hT S₂ G₂ t₂ rq (by rw [d₂, d₁]; omega) hQ hp hD pos
    exact down hL hQ S S₁ sa₁ (down hL hQ S₁ S₂ sa₂ this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa⟩ := exists_iwahoriTowerStep_real_quadratic hL hQF hLoc hT S hG hS hQ hl hlp
    have := ih k' Pi' _ S' G' s' (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact down hL hQ S S' sa this
end
end EichlerShimuraIwahori.IwahoriTowerDescent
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
namespace EichlerShimuraIwahori.IwahoriTowerAssembly
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius EichlerShimuraIwahori.IwahoriTowerStepData EichlerShimuraIwahori.IwahoriTowerDescent

theorem iwahoriTowerImplication_holds : EichlerShimuraIwahori.IwahoriTowerImplication := by
  intro hI hQF hL hCS hGW hIwS hLoc hB k _ _ p _ ι n Pi r rc rep ss fr w v α hw hcw hα
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact EichlerShimuraIwahori.IwahoriRelationRankOne.zero_case hGW hLoc hCS ι Pi r rc rep fr w v α hw hα
  obtain ⟨a, wt⟩ := rc.1
  have hfin := (hCS k p ι (n + 1) Pi r (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  obtain ⟨Tl, hTl1, hTl2, -⟩ := (hL.2.2.1 k).2.2.2.2 {w} (Set.finite_singleton w)
  obtain ⟨l, hlT, hlw⟩ := hTl2 w rfl
  have hlp := hTl1 l hlT
  have hlQ : (l : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v l).1 hlw
  have hpv : (p : Zb) ∉ v.P := fun h => hw (((hL.2.2.1 k).2.2.2.1 w v p).2 h)
  have S : IwahoriTowerStep₂ ι n r T v.P (SymplecticTransfer.qv w) (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (EichlerShimuraIwahori.ms α)) Pi a := by
    refine ⟨rc, wt, rep, ss, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact ⟨⟨α, hα, rfl⟩, rfl⟩
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (insert l (Finset.range (n + 4))) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  have hD0 := q.spl l (by simp) hlp v.P v.max hlQ
  have sa : SplitAt v.P k k' := q.at' _ hD0
  obtain ⟨hle, Pi', S', sp⟩ := exists_iwahoriTowerStep_baseChange hL hLoc hT1 S q sa v.max
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : UnitaryTraceFormula.Gd k' (IntermediateField.adjoin ℚ {δ}) (n + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l' hl' hor Q hQ' hlQ'
    refine q.spl l' ?_ hl' Q hQ' hlQ'
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l', hl', hlw'⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l' : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l').1 hlw'
    have h8 := q.spl l' (by simp [hl']) (hT1 l' hl') v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 2) * Module.finrank ℚ k' := by
    have h1 : 2 * (n + 1) + 8 < 2 ^ (2 * (n + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (n + 1) + 8) ≤ 2 ^ (2 * (n + 1) + 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact down hL v.max S S' sa
    (iwahoriRelation_of_tower_induction hL hQF hLoc hB hT1 v.max hpv hD0 hlQ hlp pos (2 * (n + 1) + 8) k' Pi' _ S' gd sph hd)

end EichlerShimuraIwahori.IwahoriTowerAssembly
end
end
section
namespace EichlerShimuraIwahori
theorem iwS : RefinementsAsMultisets := fun E _ w N ρ α hN g h =>
  ⟨fun _ h' => RefinementMultisetUniqueness.uniq g h h', fun u => RefinementConjugateUnitarity.unit hN g h u⟩
theorem towi_holds₂ : IwahoriTowerImplication := IwahoriTowerAssembly.iwahoriTowerImplication_holds
end EichlerShimuraIwahori
end
