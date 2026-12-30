import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.RankTwoDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.FrobeniusWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Purity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Levels
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityFromGenericity
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AttachedRepresentations
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PureSummandDecomposition
open St

theorem decAbs (B : Basic) (H : Hodge) {k : Kind} (hP : GeometricSummands k) {p n : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F)
    {μ : HTw p} {ρ : Rep p n} (hreg : RegGeom k F μ ρ) (hss : IsSemisimpleOver F ρ) :
    ∃ K : Fld, IsCMNumberField₂ K ∧ IsFiniteOverRat K ∧ F ≤ K ∧ (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ K) ∧
      ∃ (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep p (d i)) (ν : Fin t → HTw p), IsSum (Gal K) ρ σ ∧
        ∀ i, 0 < d i ∧ IsRep K (σ i) ∧ RegGeom k K (ν i) (σ i) ∧ IrrInf K (σ i) := by
  obtain ⟨hNC1, hfd1, hle1, hz1, hker1, -, hN1⟩ := CyclotomicIrreducibleReduction.cycUp B p hF
  have hfF := CyclotomicIrreducibleReduction.finiteDimensional_field_of_nice hF
  have hrep1 : IsRep (F ⊔ cyc (2 * p)) ρ := ((B.ops p n F ρ hfF hreg.rep).2.2.2.2.2 _ hfd1 hle1).1
  have hss1 : IsSemisimpleOver (F ⊔ cyc (2 * p)) ρ := (B.bn p n F ρ hfF hreg.rep).2.2.1 _ hfd1 hle1 hss
  obtain ⟨K, hfK, hle, hker, I, _, d, σ, hsum, hσ⟩ := NonPolarizableAndCovers.CliffordDecomposition.cliffDec B hN1 hrep1 hss1
  have hKF1 : Gal K ≤ Gal (F ⊔ cyc (2 * p)) := ((B.gal.1 _ K).1).2 hle
  have cmK := B.cm.2.2.2.2 K hfK
  have cm1 := B.cm.2.2.2.2 _ hfd1
  have hNK : Nice K := cmK.1.2 fun c c' hc hc' => hker _ (cm1.1.1 hN1 c c' hc hc') (by
    rw [((B.ab.2 p).2.2.2.1 c c').1, B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc']; norm_num)
  have hNCK : IsCMNumberField₂ K := cmK.2.2.1.2 ⟨hNK, fun c hc hcK => ((cm1.2.2.1.1 hNC1).2 c hc) (hKF1 hcK)⟩
  have hFK : F ≤ K := le_trans hle1 hle
  have hgeo : Geo k K μ ρ := H.res p n k F K μ ρ hfK hFK (regGeom_iff.1 hreg).1
  obtain ⟨ν, hν⟩ := hP p n K I d μ ρ σ hfK hsum hgeo
  have hμ : μ = fun j => ∑ i, ν i j := (H.uniq p n k k K μ _ ρ hfK hgeo (H.sum p n k K I d ν ρ σ hfK hsum hν)).1
  let e := (Fintype.equivFin I).symm
  refine ⟨K, hNCK, hfK, hFK, fun z hz => hle (hz1 z hz), Fintype.card I, fun j => d (e j), fun j => σ (e j),
    fun j => ν (e j), NonPolarizableAndCovers.MaximalDecomposition.isSum_equiv hsum e, fun j => ⟨(hσ (e j)).1, (hσ (e j)).2.1,
      regGeom_iff.2 ⟨hν (e j), fun jj => ?_⟩, (hσ (e j)).2.2⟩⟩
  have h1 := (regGeom_iff.1 hreg).2 jj
  rw [hμ] at h1
  exact Multiset.nodup_of_le (Finset.single_le_sum (f := fun i => ν i jj) (fun i _ => Multiset.zero_le _)
    (Finset.mem_univ (e j))) h1

end RegularReciprocity.PureSummandDecomposition
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PureSummandDecomposition
open St World RegularReciprocity.AlmostEverywhereDual
variable {W : World}

theorem exists_decomposition_pure_of_one_weight (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) {k : Kind} (hP : GeometricSummands k)
    (hFM : W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => St.Irr F ρ) {p n : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F)
    (ι : Ql p ≃+* ℂ) {μ : HTw p} {ρ : Rep p n} (hreg : RegGeom k F μ ρ) (hss : IsSemisimpleOver F ρ) {π0 : W.C F} {w : ℤ}
    (ha : Alg {π0} w) (hmt : FrobeniusSatakeMatch ι {π0} w ρ) :
    ∃ K : Fld, IsCMNumberField₂ K ∧ IsFiniteOverRat K ∧ F ≤ K ∧ (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ K) ∧
      ∃ (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep p (d i)) (ν : Fin t → HTw p), IsSum (Gal K) ρ σ ∧
        ∀ i, 0 < d i ∧ IsRep K (σ i) ∧ RegGeom k K (ν i) (σ i) ∧ IrrInf K (σ i) ∧
          ∀ j j' : Qb →+* Ql p, (∀ x, ι (j' x) = star (ι (j x))) → ν i j' = (ν i j).map (w - ·) := by
  obtain ⟨Kf, hNC, hfK, hFK, hz, t, d, σ, ν, hsum, hσ⟩ := decAbs B H hP hF hreg hss
  have hfF := isFiniteOverRat_of_nice hF
  have hNK : Nice Kf := by
    obtain ⟨_, hc⟩ := hNC
    exact ⟨inferInstance, Or.inr hc⟩
  have hpurF := frobAbs K hF ι ha hmt
  have hpurK := NonPolarizableAndCovers.PureSummands.frobenius_purity_of_finite_extension B hfF hfK hFK hreg.rep hreg.unr hpurF
  have hrepK : IsRep Kf ρ := ((B.ops p n F ρ hfF hreg.rep).2.2.2.2.2 _ hfK hFK).1
  refine ⟨Kf, hNC, hfK, hFK, hz, t, d, σ, ν, hsum, fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.1, (hσ i).2.2.2, ?_⟩⟩
  obtain ⟨πi, wi, hmti, hwti⟩ := hFM p (d i) Kf ι (ν i) (σ i) hNK (hσ i).1 (hσ i).2.2.1
    (CyclotomicIrreducibleReduction.irr_of_irrInf (hσ i).2.2.2)
  have he := wtEq B L K hNK ι hsum hrepK hpurK i hmti (QuadraticBaseChangeMembers.alg_of_wt ι hwti)
  rw [← he]
  exact hodgeTateWeights_pure L hNK ι hwti

end RegularReciprocity.PureSummandDecomposition
end
end
section
open scoped NumberField Classical Matrix
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PureSummandDecomposition

theorem isSum_iso {p n : ℕ} [Fact p.Prime] {K : Fld} {ρ : DworkFamily.St.Rep p n} {t : ℕ} {d : Fin t → ℕ}
    {σ σ' : ∀ i, DworkFamily.St.Rep p (d i)} (h : RegularReciprocity.IsSum (DworkFamily.St.Gal K) ρ σ) (hi : ∀ i, St.Iso K (σ i) (σ' i)) :
    RegularReciprocity.IsSum (DworkFamily.St.Gal K) ρ σ' := by
  obtain ⟨e, he⟩ := h
  choose X hX using hi
  let E : ∀ i, (Fin (d i) → Ql p) ≃ₗ[Ql p] (Fin (d i) → Ql p) := fun i =>
    LinearEquiv.ofLinearMap (Matrix.mulVecLin (X i).val) (Matrix.mulVecLin (X i)⁻¹.val)
      (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
      (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
  refine ⟨e.trans (LinearEquiv.piCongrRight E), fun g hg v i => ?_⟩
  show (X i).val *ᵥ e ((ρ g).val *ᵥ v) i = (σ' i g).val *ᵥ ((X i).val *ᵥ e v i)
  rw [he g hg v i, hX i g hg, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc ((X i).val * (σ i g).val), Units.inv_mul, Matrix.mul_one]

theorem cliffordDecompositionOverCM_of_L4 (B : Basic) (H : Hodge) (L : W0.Laws) (K : W0.Calc) (hP : ∀ k, GeometricSummands k) (hA : W0.AutomorphyComparison)
    (hM : FullCompatibilityAwayFromP.AttachedGivesMatchedMember) (hLat : SphericalLocalCompatibility.LatSt) (k : RegularReciprocity.St.Kind) (h4 : St.FontaineMazurIrreducible k) : FullCompatibilityAwayFromP.CliffordDecompositionOverCM k := by
  intro l m _ ι π r P hP' hm hn hra hat hl μ hreg hpure
  obtain ⟨π0, w, halg, hmt⟩ := hM l m ι π r P hP' hm hn hra hat hl
  have hss : St.IsSemisimpleOver π.k (gen r) := fun V hV => hat.2 V hV
  obtain ⟨Kf, hNC, hfK, hFK, hz, t, d, σ, ν, hsum, hσ⟩ :=
    exists_decomposition_pure_of_one_weight B H L K (hP k) (FullCompatibilityAwayFromP.fontaineMazur_irreducible_of_L4 hA h4) hn ι hreg hss halg hmt
  have nfK : NumberField Kf := @NumberField.mk Kf _ _ hfK
  have hlat : ∀ i, ∃ s : AutomorphyLiftingStatement.Rep (d i) (AutomorphyLiftingStatement.Ol l), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal Kf) s ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal Kf) (AutomorphyLiftingStatement.gen s) ∧
      St.Iso Kf (σ i) (AutomorphyLiftingStatement.gen s) :=
    fun i => hLat l (d i) Kf (σ i) (hσ i).2.1 (NonPolarizableAndCovers.MaximalDecomposition.semisimple_of_irreducible_over (CyclotomicIrreducibleReduction.irr_of_irrInf (hσ i).2.2.2.1))
  choose s hs using hlat
  refine ⟨ptP Kf hfK P hP', ⟨hFK, rfl⟩, ?_, hNC, hz, w, t, d, s, ν, isSum_iso hsum fun i => (hs i).2.2,
    fun i => ⟨(hσ i).1, (hs i).1, (hs i).2.1, ?_, ?_, (hσ i).2.2.2.2⟩⟩
  · obtain ⟨_, hc⟩ := hNC
    exact ⟨inferInstance, Or.inr hc⟩
  · exact regGeom_iff.2 ⟨H.iso l (d i) k Kf (ν i) (σ i) (gen (s i)) hfK (hs i).2.2 (regGeom_iff.1 (hσ i).2.2.1).1,
      (regGeom_iff.1 (hσ i).2.2.1).2⟩
  · exact ((B.ops l (d i) Kf (σ i) hfK (hσ i).2.1).2.2.2.2.1 _ (hs i).2.2).2.2.2.1 (hσ i).2.2.2.1

end RegularReciprocity.PureSummandDecomposition
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PureSummandDecomposition

theorem cliffordDecompositionOverCM_of_genericity : ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → LocalGlobal₂.LocalGlobalSemisimple₂ → LocalGlobal₂.GnC k → FullCompatibilityAwayFromP.CliffordDecompositionOverCM k := fun k _ h4 _ _ =>
  cliffordDecompositionOverCM_of_L4 RegularReciprocity.basic RegularReciprocity.hodge RegularReciprocity.w0Laws RegularReciprocity.w0Calc RegularReciprocity.hPart (RegularReciprocity.World.brAut W0 RegularReciprocity.basic RegularReciprocity.hodge RegularReciprocity.w0Laws RegularReciprocity.w0Calc)
    (FullCompatibilityAwayFromP.attachedGivesMatchedMember_of_exUnit_infTw RegularReciprocity.BaseChangeMemberGaloisRep.exUnit RegularReciprocity.BaseChangeMemberGaloisRep.infTw RegularReciprocity.BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds) RegularReciprocity.SphericalLocalCompatibility.latSt k h4

end RegularReciprocity.PureSummandDecomposition

end
end
