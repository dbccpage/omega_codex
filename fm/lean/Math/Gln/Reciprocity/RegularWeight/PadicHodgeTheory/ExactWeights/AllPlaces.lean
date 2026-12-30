import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.MultisetEnumeration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.EigenvectorNorm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.EigenbasisMinors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.WeightGapEstimate
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AbstractSeparation
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ExactWeightsConjugation

theorem rev_map {n : ℕ} (f : Fin (n + 1) → ℤ) :
    Finset.univ.val.map (fun i : Fin (n + 1) => f i.rev) = Finset.univ.val.map f := by
  have h := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm : Equiv.Perm (Fin (n + 1))))
  rw [Finset.map_val] at h
  calc _ = (Finset.univ.val.map (Fin.revPerm : Equiv.Perm (Fin (n + 1))).toEmbedding).map f := by
        rw [Multiset.map_map]; rfl
    _ = _ := by rw [h]

theorem ex_conj {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (l : AlgebraicWeight₂ (A0 k n)) (τ : k →+* ℂ) :
    Finset.univ.val.map (fun i => (n : ℤ) - exW (l.a (ComplexEmbedding.conjugate τ)) i) =
      Finset.univ.val.map (exW (l.a τ)) := by
  rw [← rev_map (exW (l.a τ))]
  congr 1
  funext i
  simp only [exW, l.cj, Fin.val_rev]
  omega

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ}
  {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l} {S T : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ}
  {α : Pl k → Fin (n + 1) → ℂ} {r : Rep (n + 1) (Ol p)}

theorem exists_deRham_weights_eq (R : ℕ → Prop) (hL : PlaceSplittingProperties) (hGl : Glue) (hG : PointsDeRhamInBox) (hS : ExpectedSenPolynomials R) (gF : IsGoodField k p ι (n + 1))
    (pl : IwahoriPlaceSets p S T) (pg : PointWithGaloisRep ι D S T Y lam α r) (hR : R n) (hH : IsConjugatePlaceTransversal p T) (hn : 0 < n) {w : Pl k} (hw : w ∈ T)
    (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p) (hj : LocalLiftingRing.Induces j v.P) :
    ∃ wt, DRj j r wt ∧ Finset.univ.val.map (exW (l.a (emb ι k j))) = Finset.univ.val.map wt := by
  have hw0 : w ∈ ovP k p := (pl.iw w hw).1
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw0
  obtain ⟨M, hM, -⟩ := hG k p ι n l D S T Y lam α r w v hn gF.bs pl hw (gF.oth w hw0) (gF.two w hw0) pg
  have gl := hGl p (n + 1) k v.P r v.max hpv pg.att.1
  obtain ⟨wt, hwt, -⟩ := (gl.1 M).1 hM j hj
  have s1 := gl.2.1 j wt hj hwt
  have s2 := hS k p ι n l D S T Y lam α r gF pl pg hR hH w hw v j hj
  obtain ⟨Q, -, hQ⟩ := gl.2.2.1 j hj
  exact ⟨wt, hwt, (ConjugateEmbeddingsAndPlaces.polynomialUnipotentMatrix_inj ((hQ _ s1).trans (hQ _ s2).symm)).symm⟩

theorem exactWeightsForPoints_of_local_inputs (R : ℕ → Prop) (hL : PlaceSplittingProperties) (hLM : LocalDeRhamSenInputs) (hGl : Glue) (hG : PointsDeRhamInBox) (hDet : DeterminantWeightsAndFrobenius) (hS : ExpectedSenPolynomials R) :
    ExactWeightsForPoints R := by
  intro k _ _ p _ ι n l D S T Y lam α r gF pl pg hR hH w v hw
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact (hDet k p ι n l D S T Y lam α r gF pl pg w v hw).2.1 h0
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have gl := hGl p (n + 1) k v.P r v.max hpv pg.att.1
  show PadicHodge.D.dR (n + 1) p k v.P r _
  refine (gl.1 _).2 fun j hj => ?_
  by_cases hwT : w ∈ T
  · exact exists_deRham_weights_eq R hL hGl hG hS gF pl pg hR hH hn hwT v j hj
  have hcT : cP w ∈ T := (hH w hw).resolve_left hwT
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨P', hP', -, hj'⟩ := AutomorphyLifting.X.FillerWeightsOnCMType.exI (j.comp (c : Qb →+* Qb))
  obtain ⟨w'', v'', e⟩ := (hL.2.2.1 k).1 P' hP'
  have hj'' : LocalLiftingRing.Induces (j.comp (c : Qb →+* Qb)) v''.P := e ▸ hj'
  have hw'' : w'' = cP w := ConjugateEmbeddingsAndPlaces.over_conj hc v v'' hj hj''
  subst hw''
  obtain ⟨wt', hwt', hm⟩ := exists_deRham_weights_eq R hL hGl hG hS gF pl pg hR hH hn hcT v'' _ hj''
  obtain ⟨X, hX⟩ := pg.conjSelfDual₂ c hc
  refine ⟨_, DeRhamConjugateWeights.deRham_weights_of_conj_embedding (hLM p).1 pg.att.1 hX hj'' hwt', ?_⟩
  rw [ConjugateEmbeddingsAndPlaces.emb_conj ι hc] at hm
  rw [← ex_conj l (emb ι k j)]
  have := congrArg (Multiset.map (fun z : ℤ => (n : ℤ) - z)) hm
  simpa only [Multiset.map_map, Function.comp_def] using this
end NonPolarizableAndCovers.ExactWeightsConjugation
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.PointDataEmbeddingTransport
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) (S T : Finset (Pl k))

abbrev PtD : Type := {x : ((k →+* ℂ) → Fin (n + 1) → ℤ) × (Pl k → Fin (n + 1) → ℂ) × Rep (n + 1) (Ol p) //
  ∃ (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y) (lam : Pl k → Multiset ℂ), l.a = x.1 ∧ PointWithGaloisRep ι D S T Y lam x.2.1 x.2.2}

variable {ι n S T}

theorem exists_embedding_inducing_prime (τ : k →+* ℂ) : ∃ (j : Qb →+* Ql p) (P : Ideal Zb), emb ι k j = τ ∧ P.IsMaximal ∧ (p : Zb) ∈ P ∧
    LocalLiftingRing.Induces j P := by
  obtain ⟨j, hj⟩ := RegularReciprocity.ReciprocityStatementComparison.ext_emb k (ι.symm.toRingHom.comp τ)
  obtain ⟨P, h1, h2, h3⟩ := AutomorphyLifting.X.FillerWeightsOnCMType.exI j
  refine ⟨j, P, ?_, h1, h2, h3⟩
  ext x
  show ι (j (algebraMap k Qb x)) = τ x
  have := RingHom.congr_fun hj x
  simp only [RingHom.comp_apply] at this
  erw [this]; simp

theorem gen_one {N : ℕ} {H : Subgroup G} {r : Rep N (Ol p)} (h : IsRep H r) : gen r 1 = 1 := by
  have := GenericFibreOfIntegralRep.gen_mul h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem gen_inv {N : ℕ} {H : Subgroup G} {r : Rep N (Ol p)} (h : IsRep H r) {g : G} (hg : g ∈ H) :
    gen r g⁻¹ = (gen r g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← GenericFibreOfIntegralRep.gen_mul h _ (H.inv_mem hg) _ hg, inv_mul_cancel, gen_one h]

theorem tr_j (hGl : Glue) {N : ℕ} {r : Rep N (Ol p)} (hr : IsRep (Gal k) r) {j j' : Qb →+* Ql p} {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hj : LocalLiftingRing.Induces j P) (he : emb ι k j = emb ι k j') :
    (∀ w, DRj j r w → DRj j' r w) ∧ ∀ Q, HasSenPolynomialAt j r Q → HasSenPolynomialAt j' r Q := by
  obtain ⟨g, hg⟩ := PolarisedDeformation.th2.emb_conj j j'
  have hgk : g ∈ Gal k := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => j.injective <| by
    rw [hg x]
    have := RingHom.congr_fun he ⟨x, hx⟩
    exact (ι.injective this).symm
  have e : j' = j.comp (g : Qb →+* Qb) := RingHom.ext fun x => (hg x).symm
  let r' : Rep N (Ol p) := fun h => r (g⁻¹ * h * g)
  have hpull : PadicHodge.localPullbackRep j' r = PadicHodge.localPullbackRep j r' := funext fun γ => by
    rw [e]
    show gen r (PadicHodge.res (j.comp (g : Qb →+* Qb)) γ) = gen r (g⁻¹ * PadicHodge.res j γ * g)
    rw [DeRhamConjugateWeights.res_c]
  have hc : ∀ h ∈ Gal k, gen r' h = (gen r g)⁻¹ * gen r h * (gen r g)⁻¹⁻¹ := fun h hh => by
    show gen r (g⁻¹ * h * g) = _
    rw [inv_inv, GenericFibreOfIntegralRep.gen_mul hr _ (mul_mem (inv_mem hgk) hh) _ hgk,
      GenericFibreOfIntegralRep.gen_mul hr _ (inv_mem hgk) _ hh, gen_inv hr hgk]
  have := (hGl p N k P r hP hp hr).2.2.2 k r' (gen r g)⁻¹ inferInstance hc j hj
  exact ⟨fun w h => by unfold DRj; rw [hpull]; exact this.1 w h,
    fun Q h => by unfold HasSenPolynomialAt; rw [hpull]; exact this.2 Q h⟩
end NonPolarizableAndCovers.PointDataEmbeddingTransport
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions UnitaryBaseChange UnitaryTraceFormula PadicHodge
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SurjectiveEmbeddingMap
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (j0 : Qb →+* Ql p)

def eT (k : Fld) [NumberField k] (γ : Γ p) : k →+* ℂ := emb ι k ((γ : Qp p →+* Qp p).comp j0)

theorem eT_apply (γ : Γ p) (y : k) : eT ι j0 k γ y = ι (γ (j0 (algebraMap k Qb y))) := rfl

theorem eT_mul (g h h' : Γ p) (e : eT ι j0 k h = eT ι j0 k h') : eT ι j0 k (g * h) = eT ι j0 k (g * h') := by
  ext y
  have := ι.injective ((eT_apply ι j0 h y).symm.trans ((RingHom.congr_fun e y).trans (eT_apply ι j0 h' y)))
  rw [eT_apply, eT_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]

theorem eT_res (γ γ' : Γ p) (h : ∀ y : k, γ (j0 (algebraMap k Qb y)) = γ' (j0 (algebraMap k Qb y))) :
    eT ι j0 k γ = eT ι j0 k γ' := by
  ext y; rw [eT_apply, eT_apply, h]

variable {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hj : PadicHodge.Ind j0 v.P)
include hj

theorem embedding_liesOver (γ : Γ p) : OvT ι (eT ι j0 k γ) w :=
  NonPolarizableAndCovers.WeightGapFrobenius.ovT_of_induces (ι := ι) v (NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj γ fun x => hj x)

theorem eT_surj [IsCMField k] {τ : k →+* ℂ} (h : OvT ι τ w) : ∃ γ : Γ p, eT ι j0 k γ = τ := by
  obtain ⟨j, Q, hjτ, hQ, hpQ, hjQ⟩ := NonPolarizableAndCovers.PointDataEmbeddingTransport.exists_embedding_inducing_prime (ι := ι) τ
  have hu : v.P.under (𝓞 k) = Q.under (𝓞 k) := by
    ext x
    change x ∈ v.P.comap _ ↔ x ∈ Q.comap _
    rw [← v.ov, Ideal.mem_comap, hjQ, h x, ← hjτ]
    simp only [emb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    rfl
  have := v.max.isPrime
  have := hQ.isPrime
  obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes k v.P Q hu
  have h1 : PadicHodge.Ind (j.comp (g : Qb →+* Qb)) v.P := PadicHodge.Ind.smul (by rw [← e]; exact fun x => hjQ x)
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans p).conj v.P j0 _ hj h1
  refine ⟨γ, ?_⟩
  ext y
  have hfix : (g : Qb →+* Qb) (algebraMap k Qb y) = algebraMap k Qb y := (mem_fixingSubgroup_iff _).1 hg _ y.2
  calc eT ι j0 k γ y = ι (γ (j0 (algebraMap k Qb y))) := rfl
    _ = ι (j ((g : Qb →+* Qb) (algebraMap k Qb y))) := by rw [← hγ]; rfl
    _ = τ y := by rw [hfix, ← hjτ]; rfl
omit hj in
theorem exE (b : Ql p) : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ IsGalois ℚ_[p] E ∧ b ∈ E ∧
    ∀ y : k, j0 (algebraMap k Qb y) ∈ E := by
  let B := Module.finBasis ℚ k
  let S : Set (Qp p) := insert b (Set.range fun i => j0 (algebraMap k Qb (B i)))
  have : Finite S := ((Set.finite_range _).insert b).to_subtype
  let F := IntermediateField.adjoin ℚ_[p] S
  have : FiniteDimensional ℚ_[p] F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hF : F ≤ IntermediateField.normalClosure ℚ_[p] F (Qp p) := IntermediateField.le_normalClosure F
  refine ⟨IntermediateField.normalClosure ℚ_[p] F (Qp p), inferInstance, inferInstance,
    hF (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)), fun y => ?_⟩
  rw [← B.sum_repr y, map_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_rat_smul, map_rat_smul, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem _ _)
    (hF (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))

end NonPolarizableAndCovers.SurjectiveEmbeddingMap
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge PadicHodge.Z PadicHodge.W
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.NewtonHodgeFinalInequality

theorem final_ineq {B P U X : ℝ} (hB : 0 ≤ B) (hP : 0 < P) (hU : 0 < U) {f d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {C S : ℤ} (h1 : B ^ d ≤ P ^ C) (h2 : (t : ℤ) * C = d * S) (h3 : U ^ t = P ^ f) (hX : X = B ^ f) :
    X ≤ U ^ S := by
  have hX0 : 0 ≤ X := hX ▸ pow_nonneg hB f
  have htd : t * d ≠ 0 := (Nat.mul_pos ht hd).ne'
  refine (pow_le_pow_iff_left₀ hX0 (zpow_nonneg hU.le S) htd).1 ?_
  have e1 : X ^ (t * d) = (B ^ d) ^ (f * t) := by rw [hX, ← pow_mul, ← pow_mul]; ring_nf
  have e2 : (U ^ S) ^ (t * d) = P ^ ((f : ℤ) * t * C) := by
    rw [← zpow_natCast, ← zpow_mul, show S * ((t * d : ℕ) : ℤ) = (t : ℤ) * (d * S) by push_cast; ring, ← h2,
      zpow_mul, zpow_natCast, h3, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  rw [e1, e2]
  calc (B ^ d) ^ (f * t) ≤ (P ^ C) ^ (f * t) := pow_le_pow_left₀ (pow_nonneg hB d) h1 _
    _ = P ^ ((f : ℤ) * t * C) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem core {N : ℕ} {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) {r : Rep N (Ol p)} {A : Matrix (Fin N) (Fin N) (Ql p)}
    {β : Fin N → Ql p} {W : (k →+* ℂ) → Fin N → ℤ} {τ₀ : k →+* ℂ} (hLM : LocalDeRhamSenInputs) (hLF : LocalCrystallineInputs) (hw : w ∈ ovP k p)
    (h₀ : OvT ι τ₀ w) (hr : IsRep (Gal k) r) (hcris : PadicHodge.D.cris N p k v.P r) (hFM : EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A)
    (hch : A.charpoly = ∏ i, (X - C (β i))) (hinj : Function.Injective β)
    (hW : ∀ j, LocalLiftingRing.Induces j v.P → DRj j r (W (emb ι k j))) (J : Finset (Fin N)) :
    ‖∏ i ∈ J, β i‖ ≤ ‖uniformiserImage ι τ₀ w‖ ^ (∑ τ with OvT ι τ w, lowS (Finset.univ.val.map (W τ)) J.card) := by
  have hp : (p : Zb) ∈ v.P := by
    have : ((p : ℕ) : 𝓞 k) ∈ v.P.comap (algebraMap (𝓞 k) Zb) := v.ov ▸ hw
    simpa using this
  obtain ⟨j0, hj⟩ := (PadicHodge.trans p).ex v.P v.max hp
  have hjD : LocalLiftingRing.Induces j0 v.P := fun x => hj x
  have hρ : IsRepL (localGaloisComap j0 k v.P) (localPullbackRep j0 r) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isRep_local_pullback hjD hr
  have hH : IsOpen (localGaloisComap j0 k v.P : Set (Γ p)) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hjD
  obtain ⟨⟨f, hqf⟩, hRD⟩ := hLF.1 p k w v hp
  obtain ⟨hRDf, -⟩ := hRD j0 hj f hqf
  have hExD : SemistableCompatibility.ExD (localGaloisComap j0 k v.P) f := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v hj hqf hRDf
  have hf0 : 0 < f := hRDf.1
  have hCrys : Crys (localGaloisComap j0 k v.P) (localPullbackRep j0 r) := hcris.2 j0 hj
  have hFm : EichlerShimuraIwahori.HasFrobeniusMatrix (localGaloisComap j0 k v.P) (localPullbackRep j0 r) f A := hFM j0 hj f hqf
  choose β' hβ' using fun l => IsAlgClosed.exists_pow_nat_eq (β l) hf0
  obtain ⟨d, hdinv, hdφ⟩ := (hLF.2 p).2.2.2.1 N f _ _ A β β' hH hExD hCrys hFm hch hinj hβ'
  have hD := (hLM p).1
  have hDBs : ∀ δ : Γ p, PhiModuleTheory.T.DBs (localPullbackRep j0 r) δ (W (NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k δ)) := fun δ =>
    NonPolarizableAndCovers.GenericFibreOfIntegralRep.deRhamBasis_conj_embedding hD δ (NonPolarizableAndCovers.GenericFibreOfIntegralRep.isRep_local_pullback (NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj δ hjD) hr) (hW _ (NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj δ hjD))
  have hHT : ∀ δ, HasHT (localGaloisComap j0 k v.P) (localPullbackRep j0 r) δ (Finset.univ.val.map (W (NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k δ))) :=
    fun δ => (hD.hb N _ δ _ (hDBs δ)).has hρ
  have hDeR : DeR (localGaloisComap j0 k v.P) (localPullbackRep j0 r) := (hD.dR N _ _).2 ⟨hρ, fun δ => ⟨_, hDBs δ⟩⟩
  have hFil := (hLF.2 p).2.2.2.2 N _ _ _ d hH hDeR hHT hdinv
  set k0 := J.card with hk0
  set c : Fin k0 → Fin N := fun i => J.orderEmbOfFin rfl i with hcd
  have hc : Function.Injective c := (J.orderEmbOfFin rfl).injective
  set b : Ql p := ∏ i, β' (c i) with hbd
  obtain ⟨E, hE1, hE2, hbE, hjE⟩ := NonPolarizableAndCovers.SurjectiveEmbeddingMap.exE (k := k) j0 b
  set ℓ : (k →+* ℂ) → ℤ := fun τ => lowS (Finset.univ.val.map (W τ)) k0 with hℓ
  set cc : Γ p → ℤ := fun δ => SemistableCompatibility.lowSum (Finset.univ.val.map (W (NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k δ⁻¹))) k0 with hccd
  have stab : ∀ (g : Γ p) (x : Qp p), x ∈ E → g x ∈ E := fun g x hx => by
    rw [← NonPolarizableAndCovers.FrobeniusEigenvectorNorm.res_spec E g ⟨x, hx⟩]; exact Subtype.prop _
  have hinvE : ∀ g g' : Γ p, (∀ x ∈ E, g x = g' x) → ∀ x ∈ E, g⁻¹ x = g'⁻¹ x := fun g g' h x hx => by
    have h1 : g' (g⁻¹ x) = x := by
      rw [← h _ (stab g⁻¹ x hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    calc g⁻¹ x = g'⁻¹ (g' (g⁻¹ x)) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      _ = g'⁻¹ x := by rw [h1]
  have hcE : ∀ g g' : Γ p, (∀ x ∈ E, g x = g' x) → cc g = cc g' := fun g g' h => by
    simp only [hccd]
    rw [NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_res ι j0 g⁻¹ g'⁻¹ fun y => hinvE g g' h _ (hjE y)]
  have key := NonPolarizableAndCovers.FrobeniusEigenvectorNorm.key E hbE (fun R : Fin k0 → Fin N => (d.val.submatrix R c).det)
    (fun R => NonPolarizableAndCovers.InvariantEigenbasisMinors.minor_phi d β' hdφ R c) cc hcE (fun R δ => hFil k0 R c δ)
    (fun δ => NonPolarizableAndCovers.InvariantEigenbasisMinors.minor_ne d δ c hc)
  have hLS : ∀ (M : Multiset ℤ) (i : ℕ), SemistableCompatibility.lowSum M i = lowS M i := fun _ _ => rfl
  have hsum : ∑ s : E ≃ₐ[ℚ_[p]] E, cc (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s) =
      ∑ s : E ≃ₐ[ℚ_[p]] E, ℓ (NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s)) := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun s => ?_
    simp only [hccd, hℓ, Equiv.inv_apply, hLS]
    rw [NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_res ι j0 (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s)⁻¹ (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s⁻¹) fun y => ?_]
    have e1 := NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift_res E s⁻¹ ⟨_, hjE y⟩
    have e2 : NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s ((s⁻¹ ⟨_, hjE y⟩ : E) : Qp p) = j0 (algebraMap k Qb y) := by
      rw [NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift_res]; simp
    rw [e1]
    apply (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s).injective
    rw [e2, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hmul : ∀ g h : E ≃ₐ[ℚ_[p]] E, NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E (g * h)) =
      NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E g * NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E h) := fun g h =>
    NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_res ι j0 _ _ fun y => by
      rw [AlgEquiv.mul_apply, NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift_res E h ⟨_, hjE y⟩, NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift_res E g,
        NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift_res E (g * h) ⟨_, hjE y⟩]
      rfl
  have havg := NonPolarizableAndCovers.WeightAverage.avg (fun s : E ≃ₐ[ℚ_[p]] E => NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j0 k (NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift E s))
    (Finset.univ.filter fun τ => OvT ι τ w)
    (fun τ hτ => by
      obtain ⟨γ, hγ⟩ := NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_surj ι j0 v hj (Finset.mem_filter.1 hτ).2
      refine ⟨γ.restrictNormal E, ?_⟩
      rw [← hγ]
      refine NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_res ι j0 _ _ fun y => ?_
      rw [NonPolarizableAndCovers.FrobeniusEigenvectorNorm.lift_res E _ ⟨_, hjE y⟩, NonPolarizableAndCovers.FrobeniusEigenvectorNorm.res_spec])
    (fun s => Finset.mem_filter.2 ⟨Finset.mem_univ _, NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j0 v hj _⟩)
    (fun g h h' e => by rw [hmul, hmul]; exact NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_mul ι j0 _ _ _ e) ℓ
  have hcard : Fintype.card (E ≃ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] E := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hT0 : 0 < (Finset.univ.filter fun τ => OvT ι τ w).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j0 v hj 1⟩⟩
  have hβJ : ∏ i ∈ J, β i = b ^ f := by
    rw [hbd, ← Finset.prod_pow]
    simp only [hβ']
    rw [← Finset.map_orderEmbOfFin_univ J rfl, Finset.prod_map]
    rfl
  have hU : 0 < ‖uniformiserImage ι τ₀ w‖ := norm_pos_iff.2 (NonPolarizableAndCovers.UniformiserEmbeddings.norm_uniformiserImage_lt_one_and_eq ι h₀).2.1
  have hP : 0 < ‖((p : ℕ) : Ql p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine final_ineq (norm_nonneg b) hP hU Module.finrank_pos hT0 key ?_ (NonPolarizableAndCovers.UniformiserPowerNorm.unif_pow ι hqf h₀)
    (by rw [hβJ, norm_pow])
  rw [hsum, havg, hcard]

end NonPolarizableAndCovers.NewtonHodgeFinalInequality
end
end
section
namespace NonPolarizableAndCovers

theorem newtonHodgeImplication_holds : NewtonHodgeImplication := fun hLM hLF _ _ k _ _ p _ ι N w v r A β W τ₀ hw h₀ hr hcris hFM hch hinj hW J =>
  NonPolarizableAndCovers.NewtonHodgeFinalInequality.core ι v hLM hLF hw h₀ hr hcris hFM hch hinj hW J

end NonPolarizableAndCovers
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def IsSeparatedProgressionFree (M : Multiset ℤ) : Prop := IsSeparatedMultiset M ∧ ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a + b = 2 * c → a = b
def HasDistinctDifferences (M : Multiset ℤ) : Prop := M.Nodup ∧ ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∀ d ∈ M, a ≠ b → a - b = c - d → a = c
structure Fam.SeparatedFamilyCondition {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T) : Prop where
  anti : ∀ x τ, StrictAnti (F.H x τ)
  mv : ∀ τ₀, ∃ Q : ℕ, 0 < Q ∧ ∀ x (ε : ℝ), 0 < ε → ∃ M : ℕ, ∀ h : Fin (n + 1) → ℤ, StrictAnti h →
    (∀ i, ((Q * p ^ M : ℕ) : ℤ) ∣ h i - F.H x τ₀ i) → ∃ y, F.H y = Function.update (F.H x) τ₀ h ∧ F.sl y = F.sl x ∧ F.near y x ε
  lim : ∀ x (y : ℕ → X) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) → (∀ m, F.near (y m) x (ε m)) →
    ∀ τ i, Tendsto (fun m => (F.sen (y m) τ).coeff i) atTop (𝓝 ((F.sen x τ).coeff i))
  good : ∀ s, ∃ g : ℕ, ∀ x w, F.sl x = s → F.Gap x w g → IsSidon (F.val x w) → ∃ W : E → Fin (n + 1) → ℤ,
    (∀ τ, F.pl τ = w → F.sen x τ = weightPolynomial p (W τ) ∧ (∀ i, F.H x τ (Fin.last n) ≤ W τ i ∧ W τ i ≤ F.H x τ 0) ∧
      ∑ i, W τ i = ∑ i, F.H x τ i) ∧
    ∀ J : Finset (Fin (n + 1)), (∑ τ with F.pl τ = w, (lowS (Finset.univ.val.map (W τ)) J.card : ℝ)) ≤ ∑ j ∈ J, F.val x w j
  fin : ∀ s, ∃ g : ℕ, ∀ x (W : E → Fin (n + 1) → ℤ), F.sl x = s → (∀ τ, F.Gap x (F.pl τ) g) →
    (∀ τ, F.sen x τ = weightPolynomial p (W τ) ∧ IsSeparatedProgressionFree (Finset.univ.val.map (W τ))) → ∀ τ, F.sen x τ = weightPolynomial p (F.H x τ)
def Sep2 : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X E T : Type) [Fintype E] (F : Fam p n X E T), F.SeparatedFamilyCondition → ∀ x τ, F.sen x τ = weightPolynomial p (F.H x τ)
def ExactWeightsOfProgressionFree : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => IsConjugatePlaceTransversal p T →
  (∀ w ∈ T, ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) →
  (∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) j wt, LocalLiftingRing.Induces j v.P → DRj j r wt → IsSeparatedProgressionFree (Finset.univ.val.map wt)) →
  ∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) j wt, LocalLiftingRing.Induces j v.P → DRj j r wt →
    Finset.univ.val.map wt = Finset.univ.val.map (exW (l.a (emb ι k j)))
def SenWeightsImplicationVariant : Prop := SpectralInputs → PlaceSplittingProperties → LocalCrystallineInputs → IwahoriRefinements → Slp → GaloisWeightInterpolation → Glue → LimitsOfPoints → SphericalPointProperty → NewtonAboveHodge₂ → Sep2 → ExactWeightsOfProgressionFree → ExpectedSenPolynomials fun _ => True
section alg
variable {R : Type} [CommRing R] {n : ℕ}
abbrev ILe (n : ℕ) : Type := {q : Fin n × Fin n // q.1 ≤ q.2}
abbrev ILt (n : ℕ) : Type := {q : Fin n × Fin n // q.1 < q.2}
def symM (M : Matrix (Fin n) (Fin n) R) : Matrix (ILe n) (ILe n) R := fun a b =>
  M a.1.1 b.1.1 * M a.1.2 b.1.2 + if b.1.1 = b.1.2 then 0 else M a.1.1 b.1.2 * M a.1.2 b.1.1
def altSquareMatrix (M : Matrix (Fin n) (Fin n) R) : Matrix (ILt n) (ILt n) R := fun a b =>
  M a.1.1 b.1.1 * M a.1.2 b.1.2 - M a.1.1 b.1.2 * M a.1.2 b.1.1
end alg
section world
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
variable {p n m : ℕ} [Fact p.Prime]
def IsSym (H : Subgroup G) (ρ : DworkFamily.St.Rep p n) (S : DworkFamily.St.Rep p m) : Prop :=
  ∃ e : ILe n ≃ Fin m, ∀ g ∈ H, (S g).val = Matrix.reindex e e (symM (ρ g).val)
def IsAlt (H : Subgroup G) (ρ : DworkFamily.St.Rep p n) (A : DworkFamily.St.Rep p m) : Prop :=
  ∃ e : ILt n ≃ Fin m, ∀ g ∈ H, (A g).val = Matrix.reindex e e (altSquareMatrix (ρ g).val)
def IsPolarisedOfSign (K : Fld) (s : Ql p) (χ : G → Ql p) (ρ : DworkFamily.St.Rep p n) : Prop := ∀ c, IsComplexConjugationElement c → ∃ X : GL (Fin n) (Ql p), X.valᵀ = s • X.val ∧
  ∀ g ∈ Gal K, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val
def PureC2 : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (K : Fld) (ι : Ql p ≃+* ℂ) (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ql p)ˣ), IsFiniteOverRat K →
  Geo .dR K (fun j => {a j}) (chRep θ) → ∃ w₀ : ℤ, (∀ c, IsComplexConjugationElement c → ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = w₀ - a j) ∧
    AEv fun P => ∀ f, DworkFamily.St.IsFrob K P f → ‖ι (θ f⁻¹ : Ql p)‖ = Real.sqrt (DworkFamily.St.qN K P) ^ w₀
def StronglyIrreduciblePolarisedSum : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (ι : Ql p ≃+* ℂ) (w : ℤ) η (μ : HTw p) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F → IsSemisimpleOver F ρ →
  Geo .dR F μ ρ → (∀ j, IsSeparatedMultiset (μ j)) → IsConstantSignCharacter F η → PolTr F ι w η ρ →
  (AEv fun P => ∀ f, DworkFamily.St.IsFrob F P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (DworkFamily.St.qN F P) ^ w) →
  ∃ (K : Fld) (r : ℕ) (d : Fin r → ℕ) (σ : ∀ i, DworkFamily.St.Rep p (d i)), IsCMNumberField₂ K ∧ F ≤ K ∧ IsSum (Gal K) ρ σ ∧
    ∀ i, 0 < d i ∧ DworkFamily.St.IsRep K (σ i) ∧ StrIrr K (σ i) ∧ PolTr K ι w η (σ i)
def SignIndependentOfConjugation : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (K : Fld) (ι : Ql p ≃+* ℂ) (w : ℤ) η (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ K → DworkFamily.St.IsRep K ρ →
  St.Irr K ρ → IsConstantSignCharacter K η → PolTr K ι w η ρ → ∃ s : Ql p, (s = 1 ∨ s = -1) ∧ IsPolarisedOfSign K s (fun g => DworkFamily.St.eps p g ^ (-w) * ι.symm (η g)) ρ
def SqA : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (K : Fld) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ K → DworkFamily.St.IsRep K ρ →
  (∃ (a b : ℕ) (S : DworkFamily.St.Rep p a) (A : DworkFamily.St.Rep p b), IsSym (Gal K) ρ S ∧ IsAlt (Gal K) ρ A ∧ DworkFamily.St.IsRep K S ∧ DworkFamily.St.IsRep K A ∧
    (∀ τ, IsTens (Gal K) ρ ρ τ → IsSum (I := Bool) (d := fun x => cond x a b) (Gal K) τ fun x => match x with | true => S | false => A) ∧
    (∀ s χ, (s = 1 ∨ s = -1) → IsPolarisedOfSign K s χ ρ → IsPolarisedOfSign K 1 (fun g => χ g ^ 2) S ∧ IsPolarisedOfSign K 1 (fun g => χ g ^ 2) A) ∧
    ∀ μ ν ν' : HTw p, Geo .dR K μ ρ → (∀ j, HasDistinctDifferences (μ j)) → Geo .dR K ν S → Geo .dR K ν' A → ∀ j, (ν j).Nodup ∧ (ν' j).Nodup) ∧
  ∀ (m : ℕ) (σ : DworkFamily.St.Rep p m) τ s χ, IsTens (Gal K) ρ σ τ → (s = 1 ∨ s = -1) → IsPolarisedOfSign K s χ ρ → IsPolarisedOfSign K s χ σ → IsPolarisedOfSign K 1 (fun g => χ g ^ 2) τ
def TensorIrreducibility : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (K : Fld) (ρ : DworkFamily.St.Rep p n) (μ : HTw p) (j : Qb →+* Ql p), IsFiniteOverRat K → Geo .dR K μ ρ → StrIrr K ρ →
  (HasDistinctDifferences (μ j) → (∀ (a : ℕ) (S : DworkFamily.St.Rep p a), IsSym (Gal K) ρ S → StrIrr K S) ∧ ∀ (b : ℕ) (A : DworkFamily.St.Rep p b), IsAlt (Gal K) ρ A → 0 < b → StrIrr K A) ∧
  ∀ (m : ℕ) (σ : DworkFamily.St.Rep p m) (ν : HTw p) τ, Geo .dR K ν σ → StrIrr K σ → HasDistinctDifferences (μ j + ν j) → IsTens (Gal K) ρ σ τ → StrIrr K τ
def PolarisedWeightsProgressionFree (W : World) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (μ : HTw p)
  (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F → W.rk π = n → Alg {π} w → Reg {π} → IsPolarisedIf (W := W) True {π} → IsSemisimpleOver F ρ → FrobeniusSatakeMatch ι {π} w ρ → Geo .pcr F μ ρ →
  (∀ c, IsComplexConjugationElement c → ∀ j, IsSeparatedProgressionFree (μ j) ∨ IsSeparatedProgressionFree (μ (j.comp (c : Qb →+* Qb)))) → WtI ι {π} w μ
def ExactWeightsAuxiliary : Prop := Basic → Hodge → PureC2 → StronglyIrreduciblePolarisedSum
def EndWeightsImplication : Prop := ∀ W : World, WorldLaws W → StronglyIrreduciblePolarisedSum → SignIndependentOfConjugation → SqA → TensorIrreducibility →
  (W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => IrrInf F ρ ∧ Pol F ρ) → PolarisedWeightsProgressionFree W
def EndGaloisImplication : Prop := PlaceSplittingProperties → ConjugatePlaceComponent → WorldLaws W0 → Glue → SphericalPointProperty → UpW → PolarisedWeightsProgressionFree W0 → ExactWeightsOfProgressionFree
end world
end NonPolarizableAndCovers
end
end
section
noncomputable section

namespace NonPolarizableAndCovers.SeparationInduction
open NonPolarizableAndCovers.LowSubsetCombinatorics

theorem isSeparatedProgressionFree_zero : IsSeparatedProgressionFree (0 : Multiset ℤ) :=
  ⟨⟨Multiset.nodup_zero, fun A B hA hB _ _ => by
    rw [Multiset.le_zero.1 hA, Multiset.le_zero.1 hB]⟩, fun a ha => by simp at ha⟩

theorem isSeparatedProgressionFree_cons {L : Multiset ℤ} {a m : ℤ} {N : ℕ} (hs : IsSeparatedProgressionFree L) (hN : L.card < N)
    (hm : ∀ l ∈ L, m ≤ l) (hfar : ∀ l ∈ L, (N : ℤ) * (l - m) < a - m) : IsSeparatedProgressionFree (a ::ₘ L) := by
  refine ⟨isSeparatedMultiset_cons hs.1 hN hm hfar, ?_⟩
  have hNp : (1 : ℤ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlt : ∀ l ∈ L, l < a := by
    intro l hl; have h1 := hfar l hl; have h2 := hm l hl; nlinarith
  have hN2 : L ≠ 0 → (2 : ℤ) ≤ N := by
    intro h0
    have : 0 < L.card := Multiset.card_pos.2 h0
    exact_mod_cast (show 2 ≤ N by omega)
  have hend : ∀ y ∈ L, ∀ z ∈ L, a + y ≠ 2 * z := by
    intro y hy z hz he
    have h2 := hN2 (by rintro rfl; simp at hz)
    have h1 := hfar z hz; have h3 := hm y hy; have h4 := hm z hz
    nlinarith
  intro x hx y hy z hz hxyz
  rw [Multiset.mem_cons] at hx hy hz
  rcases hz with rfl | hz
  · rcases hx with rfl | hx
    · rcases hy with rfl | hy; · rfl
      have := hlt y hy; omega
    · rcases hy with rfl | hy
      · have := hlt x hx; omega
      · have := hlt x hx; have := hlt y hy; omega
  · rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · rfl
      · exact absurd hxyz (hend y hy z hz)
    · rcases hy with rfl | hy
      · exact absurd (by rw [add_comm]; exact hxyz) (hend x hx z hz)
      · exact hs.2 x hx y hy z hz hxyz

end NonPolarizableAndCovers.SeparationInduction
end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.ExactGapUpdate
open NonPolarizableAndCovers.PolynomialRigidity

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def Exact (x : X) : Prop := ∀ τ, F.sen x τ = weightPolynomial p (F.H x τ)

theorem mover (hF : F.SeparatedFamilyCondition) (τ0 : E) (x : X) (c : Fin (n + 1) → ℕ) (hc : Antitone c) :
    ∃ (y : ℕ → X) (D : ℕ → ℕ), ∀ m, 0 < D m ∧ p ^ m ∣ D m ∧ F.near (y m) x (1 / ((m : ℝ) + 1)) ∧
      F.H (y m) = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D m * c i : ℕ) : ℤ)) ∧
      F.sl (y m) = F.sl x := by
  obtain ⟨Q, hQ, hmv⟩ := hF.mv τ0
  have : ∀ m : ℕ, ∃ (y : X) (D : ℕ), 0 < D ∧ p ^ m ∣ D ∧ F.near y x (1 / ((m : ℝ) + 1)) ∧
      F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)) ∧
      F.sl y = F.sl x := by
    intro m
    obtain ⟨M, hM⟩ := hmv x (1 / ((m : ℝ) + 1)) (by positivity)
    have hp : 0 < p := (Fact.out : p.Prime).pos
    set D := Q * p ^ (max M m) with hD
    have hsa : StrictAnti (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)) := by
      intro i j hij
      have h1 := hF.anti x τ0 hij
      have h2 : D * c j ≤ D * c i := Nat.mul_le_mul_left _ (hc hij.le)
      have h3 : ((D * c j : ℕ) : ℤ) ≤ ((D * c i : ℕ) : ℤ) := by exact_mod_cast h2
      simp only; omega
    have hdv : ∀ i, ((Q * p ^ M : ℕ) : ℤ) ∣ (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)) i - F.H x τ0 i := by
      intro i
      simp only [add_sub_cancel_left]
      refine Int.natCast_dvd_natCast.2 (Dvd.dvd.mul_right ?_ _)
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (le_max_left _ _))
    obtain ⟨y, hy1, hy2, hy3⟩ := hM _ hsa hdv
    refine ⟨y, D, by positivity, Dvd.dvd.mul_left (Nat.pow_dvd_pow _ (le_max_right _ _)) _, hy3, hy1, hy2⟩
  choose y D hyD using this
  exact ⟨y, D, hyD⟩

theorem map_pair_fst {N : ℕ} (a b : Fin N → ℤ) :
    (Finset.univ.val.map (fun j => (a j, b j))).map Prod.fst = Finset.univ.val.map a := by
  rw [Multiset.map_map]; rfl

theorem map_pair_snd {N : ℕ} (a b : Fin N → ℤ) :
    (Finset.univ.val.map (fun j => (a j, b j))).map Prod.snd = Finset.univ.val.map b := by
  rw [Multiset.map_map]; rfl

theorem tend_eps : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem back (hF : F.SeparatedFamilyCondition) (x : X) (y : ℕ → X) (hnear : ∀ m, F.near (y m) x (1 / ((m : ℝ) + 1)))
    (hcong : ∀ m τ i, (p : ℤ) ^ m ∣ F.H (y m) τ i - F.H x τ i) (hP : ∀ᶠ m in atTop, Exact F (y m)) :
    Exact F x := by
  intro τ
  ext i
  have h1 := hF.lim x y _ tend_eps hnear τ i
  have h2 := coeff_conv (p := p) (fun m => Finset.univ.val.map (fun j => (F.H (y m) τ j, F.H x τ j)))
    (by intro m q hq; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hq; exact hcong m τ j) i
  simp only [map_pair_fst, map_pair_snd, ← weightPolynomial_eq_multisetPolynomial] at h2
  have h3 : Tendsto (fun m => (weightPolynomial p (F.H (y m) τ)).coeff i) atTop (𝓝 ((weightPolynomial p (F.H x τ)).coeff i)) := by
    have := h2.add_const ((weightPolynomial p (F.H x τ)).coeff i)
    simpa using this
  have h4 : Tendsto (fun m => (F.sen (y m) τ).coeff i) atTop (𝓝 ((weightPolynomial p (F.H x τ)).coeff i)) := by
    refine h3.congr' ?_
    filter_upwards [hP] with m hm
    rw [hm τ]
  exact tendsto_nhds_unique h1 h4

theorem rigid_seq (hF : F.SeparatedFamilyCondition) (x : X) (y : ℕ → X) (hnear : ∀ m, F.near (y m) x (1 / ((m : ℝ) + 1)))
    (τ : E) (W : Multiset ℤ) (hx : F.sen x τ = polM p W) (A B : ℕ → Multiset ℤ) (t : ℕ → ℤ)
    (ht : ∀ m, (p : ℤ) ^ m ∣ t m) (a b : ℤ) (N0 : ℕ)
    (hy : ∀ᶠ m in atTop, F.sen (y m) τ = polM p (A m + (B m).map (· + t m)) ∧
      (A m + B m).card = N0 ∧ ∀ z ∈ A m + B m, a ≤ z ∧ z ≤ b) :
    ∀ᶠ m in atTop, A m + B m = W := by
  refine eventually_eq_of_multisetPolynomial_tendsto (p := p) (fun m => A m + B m) W a b N0 ?_ ?_
  · filter_upwards [hy] with m hm; exact hm.2
  · intro i
    have h1 := hF.lim x y _ tend_eps hnear τ i
    rw [hx] at h1
    have h2 := coeff_conv (p := p) (fun m => (A m).map (fun z => (z, z)) + (B m).map (fun z => (z + t m, z)))
      (by
        intro m q hq
        rcases Multiset.mem_add.1 hq with hq | hq
        · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hq; simp
        · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hq; simpa using ht m) i
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Multiset.map_id'] at h2
    have h3 : Tendsto (fun m => (polM p (A m + (B m).map (· + t m))).coeff i) atTop (𝓝 ((polM p W).coeff i)) := by
      refine h1.congr' ?_
      filter_upwards [hy] with m hm
      rw [hm.1]
    have := h3.sub h2
    simp only [sub_sub_cancel, sub_zero] at this
    exact this

end NonPolarizableAndCovers.ExactGapUpdate

namespace NonPolarizableAndCovers.ExactGapUpdate
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.SeparationInduction

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

theorem weight_update_of_ne₂ {x y : X} {τ0 τ : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h)
    (hτ : τ ≠ τ0) : F.H y τ = F.H x τ := by
  rw [hH, Function.update_of_ne hτ]

theorem weight_update_self₂ {x y : X} {τ0 : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h) :
    F.H y τ0 = h := by
  rw [hH, Function.update_self]

theorem val_update {x y : X} {τ0 : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h)
    (hs : F.sl y = F.sl x) (w : T) (j : Fin (n + 1)) :
    F.val y w j = F.val x w j + (if F.pl τ0 = w then ((h j.rev - F.H x τ0 j.rev : ℤ) : ℝ) else 0) := by
  have e : ∀ τ, ((F.H y τ j.rev : ℤ) : ℝ) =
      (F.H x τ j.rev : ℝ) + if τ = τ0 then ((h j.rev - F.H x τ0 j.rev : ℤ) : ℝ) else 0 := by
    intro τ
    by_cases hτ : τ = τ0
    · subst hτ; rw [weight_update_self₂ F hH]; simp
    · rw [weight_update_of_ne₂ F hH hτ]; simp [hτ]
  simp only [Fam.val, hs, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]
  ring

theorem val_update_of_place_ne {x y : X} {τ0 : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h)
    (hs : F.sl y = F.sl x) (w : T) (hw : F.pl τ0 ≠ w) : F.val y w = F.val x w := by
  funext j; rw [val_update F hH hs w j, if_neg hw, add_zero]

theorem gap_update_of_antitone {x y : X} {τ0 : E} {D : ℕ} {c : Fin (n + 1) → ℕ} (hc : Antitone c)
    (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)))
    {w : T} {g : ℕ} (hg : F.Gap x w g) : F.Gap y w g := by
  obtain ⟨τ, hτ, hgap⟩ := hg
  refine ⟨τ, hτ, fun i j hij => ?_⟩
  by_cases h0 : τ = τ0
  · subst h0
    rw [weight_update_self₂ F hH]
    have h1 := hgap i j hij
    have h2 : D * c j ≤ D * c i := Nat.mul_le_mul_left _ (hc hij.le)
    have h3 : ((D * c j : ℕ) : ℤ) ≤ ((D * c i : ℕ) : ℤ) := by exact_mod_cast h2
    simp only; omega
  · rw [weight_update_of_ne₂ F hH h0]; exact hgap i j hij

theorem gap_mono {x : X} {w : T} {g g' : ℕ} (hg : g ≤ g') (h : F.Gap x w g') : F.Gap x w g := by
  obtain ⟨τ, hτ, hgap⟩ := h
  exact ⟨τ, hτ, fun i j hij => by have := hgap i j hij; omega⟩

theorem pow_dvd_weight_sub_of_update {x y : X} {τ0 : E} {D m : ℕ} {c : Fin (n + 1) → ℕ} (hD : p ^ m ∣ D)
    (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ))) (τ : E) (i : Fin (n + 1)) :
    (p : ℤ) ^ m ∣ F.H y τ i - F.H x τ i := by
  by_cases h0 : τ = τ0
  · subst h0; rw [weight_update_self₂ F hH]; simp only [add_sub_cancel_left]
    exact_mod_cast Dvd.dvd.mul_right hD _
  · rw [weight_update_of_ne₂ F hH h0]; simp

end NonPolarizableAndCovers.ExactGapUpdate

end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.SidonSlopeWeightShift
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.SeparationInduction

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def LargeGapsSidonSlopesOn (s : T → Fin (n + 1) → ℝ) (g : ℕ) (U : Finset T) (x : X) : Prop :=
  F.sl x = s ∧ ∀ τ, F.pl τ ∈ U → F.Gap x (F.pl τ) g ∧ IsSidon (F.val x (F.pl τ))

theorem stage1_step (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (U : Finset T) (τw : E)
    (hw : F.pl τw ∉ U) (ih : ∀ y, LargeGapsSidonSlopesOn F s g (insert (F.pl τw) U) y → Exact F y)
    (x : X) (hx : LargeGapsSidonSlopesOn F s g U x) : Exact F x := by
  set w := F.pl τw with hwdef
  set R : ℝ := (((n + 1 : ℕ) : ℝ) + 1) * ∑ j, |F.val x w j| with hR
  set c0 : ℕ := ⌈R⌉₊ + 1 + g with hc0
  set c : Fin (n + 1) → ℕ := fun i => c0 * (n + 2) ^ (i.rev : ℕ) with hcdef
  have hc : Antitone c := by
    intro i j hij
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Fin.rev_le_rev.2 hij))
  obtain ⟨y, D, hy⟩ := mover F hF τw x c hc
  refine back F hF x y (fun m => (hy m).2.2.1) (fun m τ i => pow_dvd_weight_sub_of_update F (hy m).2.1 (hy m).2.2.2.1 τ i)
    (Filter.Eventually.of_forall fun m => ih _ ?_)
  obtain ⟨hD0, _, _, hH, hsl⟩ := hy m
  refine ⟨hsl.trans hx.1, fun τ hτ => ?_⟩
  rcases Finset.mem_insert.1 hτ with h1 | h1
  · rw [h1]
    constructor
    · refine ⟨τw, rfl, fun i j hij => ?_⟩
      rw [weight_update_self₂ F hH]
      have h1 := hF.anti x τw hij
      have hp : (n + 2) ^ (j.rev : ℕ) < (n + 2) ^ (i.rev : ℕ) :=
        Nat.pow_lt_pow_right (by omega) (Fin.rev_lt_rev.2 hij)
      have h2 : D m * c j + g ≤ D m * c i := by
        simp only [hcdef]
        have h3 : c0 * (n + 2) ^ (j.rev : ℕ) + c0 ≤ c0 * (n + 2) ^ (i.rev : ℕ) := by nlinarith
        have h4 : g ≤ c0 := by omega
        nlinarith [hD0]
      have h3 : ((D m * c j : ℕ) : ℤ) + g ≤ ((D m * c i : ℕ) : ℤ) := by exact_mod_cast h2
      simp only; omega
    · have hv : F.val (y m) w = fun j => F.val x w j +
          ((D m * c0 : ℕ) : ℝ) * ((((n + 1) + 1) ^ (j : ℕ) : ℕ) : ℝ) := by
        funext j
        rw [val_update F hH hsl w j, if_pos rfl]
        simp only [hcdef, Fin.rev_rev, add_sub_cancel_left]
        push_cast; ring
      rw [hv]
      apply sidon_digits
      have h5 : R < (c0 : ℝ) := by
        have := Nat.le_ceil R
        rw [hc0]; push_cast; have : (0 : ℝ) ≤ g := Nat.cast_nonneg g; linarith
      have h6 : (c0 : ℝ) ≤ ((D m * c0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left c0 hD0
      show R < _
      linarith
  · have hne : F.pl τw ≠ F.pl τ := fun h => hw (by rw [hwdef, h]; exact h1)
    obtain ⟨hg, hsd⟩ := hx.2 τ h1
    exact ⟨gap_update_of_antitone F hc hH hg, by rw [val_update_of_place_ne F hH hsl _ hne]; exact hsd⟩

theorem stage1_aux (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (V : Finset T) :
    V ⊆ Finset.univ.image F.pl → ∀ U : Finset T, Disjoint V U →
      (∀ y, LargeGapsSidonSlopesOn F s g (V ∪ U) y → Exact F y) → ∀ x, LargeGapsSidonSlopesOn F s g U x → Exact F x := by
  induction V using Finset.induction_on with
  | empty => intro _ U _ h x hx; exact h x (by simpa using hx)
  | insert w V hwV ih =>
    intro hsub U hdis h x hx
    obtain ⟨τw, _, hτw⟩ := Finset.mem_image.1 (hsub (Finset.mem_insert_self w V))
    have hwU : w ∉ U := Finset.disjoint_left.1 hdis (Finset.mem_insert_self w V)
    have ih' := ih ((Finset.subset_insert w V).trans hsub) (insert w U)
      (Finset.disjoint_insert_right.2 ⟨hwV, Finset.disjoint_of_subset_left (Finset.subset_insert w V) hdis⟩)
      (by
        intro y hy; apply h y
        have e : V ∪ insert w U = insert w V ∪ U := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rwa [← e])
    exact stage1_step F hF s g U τw (by rw [hτw]; exact hwU) (by rw [hτw]; exact ih') x hx

theorem stage1 (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
    (h : ∀ y, LargeGapsSidonSlopesOn F s g (Finset.univ.image F.pl) y → Exact F y) (x : X) (hx : F.sl x = s) : Exact F x :=
  stage1_aux F hF s g _ le_rfl ∅ (Finset.disjoint_empty_right _) (by simpa using h) x
    ⟨hx, fun τ hτ => by simp at hτ⟩

end NonPolarizableAndCovers.SidonSlopeWeightShift

namespace NonPolarizableAndCovers.SidonSlopeWeightShift
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.SeparationInduction NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.SidonSlopeWeightShift

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def LargeGapsSidonSlopes (s : T → Fin (n + 1) → ℝ) (g : ℕ) (x : X) : Prop :=
  F.sl x = s ∧ ∀ τ, F.Gap x (F.pl τ) g ∧ IsSidon (F.val x (F.pl τ))

theorem largeGapsSidonSlopes_of_on_image {s : T → Fin (n + 1) → ℝ} {g : ℕ} {x : X}
    (h : LargeGapsSidonSlopesOn F s g (Finset.univ.image F.pl) x) : LargeGapsSidonSlopes F s g x :=
  ⟨h.1, fun τ => h.2 τ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))⟩

theorem largeGapsSidonSlopesOn_image {s : T → Fin (n + 1) → ℝ} {g : ℕ} {x : X}
    (h : LargeGapsSidonSlopes F s g x) : LargeGapsSidonSlopesOn F s g (Finset.univ.image F.pl) x :=
  ⟨h.1, fun τ _ => h.2 τ⟩

theorem sum_lowest_le_sum_val (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (hgG : Classical.choose (hF.good s) ≤ g)
    (x : X) (hx : LargeGapsSidonSlopes F s g x) :
    ∃ Mo : E → Multiset ℤ, (∀ τ, F.sen x τ = polM p (Mo τ) ∧ (Mo τ).card = n + 1 ∧
      (∀ z ∈ Mo τ, F.H x τ (Fin.last n) ≤ z ∧ z ≤ F.H x τ 0) ∧ (Mo τ).sum = ∑ i, F.H x τ i) ∧
      ∀ τ0 (J : Finset (Fin (n + 1))),
        ∑ τ with F.pl τ = F.pl τ0, (lowS (Mo τ) J.card : ℝ) ≤ ∑ j ∈ J, F.val x (F.pl τ0) j := by
  have hsp := Classical.choose_spec (hF.good s)
  have hW := fun τ => hsp x (F.pl τ) hx.1 (gap_mono F hgG (hx.2 τ).1) (hx.2 τ).2
  choose Wf hWf using hW
  refine ⟨fun τ => Finset.univ.val.map (Wf τ τ), fun τ => ?_, fun τ0 J => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hWf τ).1 τ rfl
    refine ⟨by rw [h1, weightPolynomial_eq_multisetPolynomial], by simp, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hz
      exact h2 i
    · rw [← h3, Finset.sum_eq_multiset_sum]
  · have h := (hWf τ0).2 J
    refine le_of_eq_of_le (Finset.sum_congr rfl fun τ hτ => ?_) h
    have hτ' : F.pl τ = F.pl τ0 := (Finset.mem_filter.1 hτ).2
    have e : Finset.univ.val.map (Wf τ0 τ) = Finset.univ.val.map (Wf τ τ) := by
      apply multisetPolynomial_injective (p := p)
      rw [← weightPolynomial_eq_multisetPolynomial, ← weightPolynomial_eq_multisetPolynomial, ← ((hWf τ0).1 τ hτ').1, ((hWf τ).1 τ rfl).1]
    rw [e]

def SmallestSenWeightsBound (x : X) (Mo : E → Multiset ℤ) (τ0 : E) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k), F.val x (F.pl τ0) j -
    ∑ τ with F.pl τ = F.pl τ0, (if τ = τ0 then 0 else (lowS (Mo τ) k : ℝ))

theorem low_bound {x : X} {Mo : E → Multiset ℤ} {τ0 : E} {k : ℕ} (hk : k ≤ n + 1)
    (h : ∀ J : Finset (Fin (n + 1)),
      ∑ τ with F.pl τ = F.pl τ0, (lowS (Mo τ) J.card : ℝ) ≤ ∑ j ∈ J, F.val x (F.pl τ0) j) :
    (lowS (Mo τ0) k : ℝ) ≤ SmallestSenWeightsBound F x Mo τ0 k := by
  have h1 := h (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k))
  rw [card_filter_lt _ _ hk] at h1
  have e : ∀ τ, (lowS (Mo τ) k : ℝ) = (if τ = τ0 then (lowS (Mo τ0) k : ℝ) else 0) +
      (if τ = τ0 then 0 else (lowS (Mo τ) k : ℝ)) := by
    intro τ; by_cases hτ : τ = τ0
    · subst hτ; simp
    · simp [hτ]
  rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1
  rw [if_pos (by simp)] at h1
  unfold SmallestSenWeightsBound
  linarith

def StepInv (x : X) (Mo : E → Multiset ℤ) (τ0 : E) (k : ℕ) : Prop :=
  ∃ L U : Multiset ℤ, Mo τ0 = L + U ∧ L.card = k ∧ IsSeparatedProgressionFree L ∧ (∀ l ∈ L, F.H x τ0 (Fin.last n) ≤ l) ∧
    (∀ l ∈ L, ∀ u ∈ U, ((n + 1 : ℕ) : ℤ) * (l - F.H x τ0 (Fin.last n)) < u - F.H x τ0 (Fin.last n)) ∧
    ∀ u ∈ U, ∀ S' : Multiset ℤ, S'.card + 1 = k → (∀ z ∈ S', F.H x τ0 (Fin.last n) ≤ z) →
      SmallestSenWeightsBound F x Mo τ0 k < (S'.sum : ℝ) + u

def StageCls (s : T → Fin (n + 1) → ℝ) (g : ℕ) (S : Finset E) (τ0 : E) (k : ℕ) (x : X) : Prop :=
  LargeGapsSidonSlopes F s g x ∧ ∃ Mo : E → Multiset ℤ, (∀ τ, F.sen x τ = polM p (Mo τ)) ∧ (∀ τ ∈ S, IsSeparatedProgressionFree (Mo τ)) ∧
    StepInv F x Mo τ0 k

def topWeightShift (k c0 : ℕ) : Fin (n + 1) → ℕ := fun i => if (i : ℕ) + k < n then c0 else 0

theorem shiftv_anti (k c0 : ℕ) : Antitone (topWeightShift (n := n) k c0) := by
  intro i j hij
  simp only [topWeightShift]
  have : (i : ℕ) ≤ j := hij
  split_ifs <;> omega

theorem shiftv_rev (k c0 : ℕ) (j : Fin (n + 1)) :
    topWeightShift (n := n) k c0 j.rev = if k < (j : ℕ) then c0 else 0 := by
  simp only [topWeightShift, Fin.val_rev]
  have := j.2
  split_ifs <;> omega

theorem largeGapsSidonSlopes_topWeightShift {s : T → Fin (n + 1) → ℝ} {g : ℕ} {x y : X} (hx : LargeGapsSidonSlopes F s g x) (τ0 : E) (k D c0 : ℕ)
    (hD : 0 < D)
    (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * topWeightShift k c0 i : ℕ) : ℤ)))
    (hsl : F.sl y = F.sl x) (ht : (((n + 1 : ℕ) : ℝ) + 1) * ∑ j, |F.val x (F.pl τ0) j| < c0) :
    LargeGapsSidonSlopes F s g y := by
  refine ⟨hsl.trans hx.1, fun τ => ⟨gap_update_of_antitone F (shiftv_anti k c0) hH (hx.2 τ).1, ?_⟩⟩
  by_cases hw : F.pl τ0 = F.pl τ
  · have hv : F.val y (F.pl τ) = fun j => F.val x (F.pl τ) j +
        ((D * c0 : ℕ) : ℝ) * (((if k < (j : ℕ) then 1 else 0 : ℕ)) : ℝ) := by
      funext j
      rw [val_update F hH hsl _ j, if_pos hw]
      simp only [add_sub_cancel_left, shiftv_rev]
      split_ifs <;> push_cast <;> ring
    rw [hv]
    refine sidon_shift (hx.2 τ).2 _ _ ?_
    have h6 : (c0 : ℝ) ≤ ((D * c0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left c0 hD
    rw [← hw]; linarith
  · rw [val_update_of_place_ne F hH hsl _ hw]; exact (hx.2 τ).2

end NonPolarizableAndCovers.SidonSlopeWeightShift

end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.PlaceEmbeddingLimit
open PointDataEmbeddingTransport
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) (S T : Finset (Pl k))

def EmT : Type := {τ : k →+* ℂ // ∃ w ∈ T, OvT ι τ w}
instance : Fintype (EmT ι T) := Subtype.fintype _
def placeUnderEmbedding₂ (τ : EmT ι T) : T := ⟨Classical.choose τ.2, (Classical.choose_spec τ.2).1⟩
def chosenEmbeddingOver (τ : k →+* ℂ) : Qb →+* Ql p := Classical.choose (exists_embedding_inducing_prime (ι := ι) τ)
def PEm (τ : k →+* ℂ) : Ideal Zb := Classical.choose (Classical.choose_spec (exists_embedding_inducing_prime (ι := ι) τ))
def uNorm (w : Pl k) : ℝ := ‖uniformiserImage ι (Classical.epsilon fun τ => OvT ι τ w) w‖
def cWt (w : T) : ℕ := (Finset.univ.filter fun τ : EmT ι T => placeUnderEmbedding₂ ι T τ = w).card
def logNormRatio (w : Pl k) : ℝ := Real.log ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql p)‖ / Real.log (uNorm ι w)

def pointFamily₂ : Fam p n (PtD ι n S T) (EmT ι T) T where
  pl := placeUnderEmbedding₂ ι T
  H x τ := exW (x.1.1 τ.1)
  sl x w j := Real.log ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖ / Real.log (uNorm ι w.1) + (j : ℝ) * (logNormRatio ι w.1 - cWt ι T w)
  sen x τ := Classical.epsilon fun Q => HasSenPolynomialAt (chosenEmbeddingOver ι τ.1) x.1.2.2 Q
  near y x ε := ∀ g ∈ Gal k, ‖(gen y.1.2.2 g).val.trace - (gen x.1.2.2 g).val.trace‖ ≤ ε

variable {ι n S T}

theorem over_placeOfEmbedding (τ : EmT ι T) : OvT ι τ.1 (placeUnderEmbedding₂ ι T τ) := (Classical.choose_spec τ.2).2

theorem chosenEmbeddingOver_spec (τ : k →+* ℂ) : emb ι k (chosenEmbeddingOver ι τ) = τ ∧ (PEm ι τ).IsMaximal ∧ (p : Zb) ∈ PEm ι τ ∧
    LocalLiftingRing.Induces (chosenEmbeddingOver ι τ) (PEm ι τ) := Classical.choose_spec (Classical.choose_spec (exists_embedding_inducing_prime (ι := ι) τ))

theorem pt_rep (x : PtD ι n S T) : IsRep (Gal k) x.1.2.2 ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen x.1.2.2) := by
  obtain ⟨l, D, Y, lam, -, pg⟩ := x.2
  exact ⟨pg.att.1, pg.att.2.1⟩

theorem sen_spec (hGl : Glue) (x : PtD ι n S T) (τ : k →+* ℂ) :
    HasSenPolynomialAt (chosenEmbeddingOver ι τ) x.1.2.2 (Classical.epsilon fun Q => HasSenPolynomialAt (chosenEmbeddingOver ι τ) x.1.2.2 Q) := by
  obtain ⟨-, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ
  obtain ⟨Q, hQ, -⟩ := (hGl p (n + 1) k _ _ h1 h2 (pt_rep x).1).2.2.1 _ h3
  exact Classical.epsilon_spec ⟨Q, hQ⟩

theorem anti (x : PtD ι n S T) (τ : EmT ι T) : StrictAnti ((pointFamily₂ ι n S T).H x τ) := by
  obtain ⟨l, D, Y, lam, e, -⟩ := x.2
  intro i j hij
  show exW (x.1.1 τ.1) j < exW (x.1.1 τ.1) i
  rw [← e]
  have := l.anti τ.1 hij.le
  have : (j : ℕ) > i := hij
  unfold exW
  omega

theorem tendsto_coeff_sen_of_near (hGl : Glue) (hL : LimitsOfPoints) : ∀ x (y : ℕ → PtD ι n S T) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) →
    (∀ m, (pointFamily₂ ι n S T).near (y m) x (ε m)) → ∀ τ i,
    Tendsto (fun m => ((pointFamily₂ ι n S T).sen (y m) τ).coeff i) atTop (𝓝 (((pointFamily₂ ι n S T).sen x τ).coeff i)) := by
  intro x y ε hε hn τ i
  obtain ⟨-, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ.1
  exact (hL p (n + 1) k x.1.2.2 (fun m => (y m).1.2.2) ε (pt_rep x).1 (pt_rep x).2 (fun m => (pt_rep (y m)).1) hε hn
    _ _ h1 h3).2 _ _ (sen_spec hGl x τ.1) (fun m => sen_spec hGl (y m) τ.1) i
end NonPolarizableAndCovers.PlaceEmbeddingLimit
end
end
