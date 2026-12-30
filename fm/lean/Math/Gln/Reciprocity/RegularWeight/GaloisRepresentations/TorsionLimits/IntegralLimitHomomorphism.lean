import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.UltralimitUniformity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitsOfTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.BoundaryAnnihilators
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.IdeleCharacter
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace IntegralHomFiniteExtension
open T LimitRepCharacterStatements LimitCharacterMultiplicative
variable {l : ℕ} [Fact l.Prime] [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}

theorem R0_mul (hOk : 𝒢.Ok) {a b : ℕ → G} (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) : R0 𝒢 (a * b) = R0 𝒢 a * R0 𝒢 b := by
  apply Units.ext
  rw [Units.val_mul, R0_val, R0_val, R0_val]
  have hcj : (fun n => 𝒢.cx * (a * b) n * 𝒢.cx⁻¹) =
      (fun n => 𝒢.cx * a n * 𝒢.cx⁻¹) * (fun n => 𝒢.cx * b n * 𝒢.cx⁻¹) := by
    funext n; simp only [Pi.mul_apply]; group
  unfold PointGaloisData.r₀
  rw [hcj, hOk.seq.mul a b ha hb, hOk.seq.mul _ _ (isGaloisSequence_conj hOk ha) (isGaloisSequence_conj hOk hb), chiU_mul hOk ha hb,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_rev, Units.val_mul, Matrix.transpose_mul, mul_pow, smul_zero]
  rw [mul_comm ((𝒢.χU b ^ Rank.r : (Ql l)ˣ) : Ql l), mul_comm ((𝒢.χU b ^ (Rank.r - 1) : (Ql l)ˣ) : Ql l)]

theorem R0_fin (hOk : 𝒢.Ok) (hchi : ∀ γ, IsGaloisSequence L γ → ∀ E' : Cf l, (𝒢.χU γ : Ql l) ∈ OE E') :
    ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (R0 𝒢 a).val i j ∈ OE E' := by
  obtain ⟨E', hfd, hE⟩ := hOk.seq.fin
  refine ⟨E', hfd, fun a ha i j => ?_⟩
  have hc := hchi a ha E'
  have hρ' : ∀ i j, (((𝒢.ρ fun n => 𝒢.cx * a n * 𝒢.cx⁻¹)⁻¹ : GL _ _).val i j) ∈ OE E' := by
    rw [SequenceRepInverseIntegrality.r_inv hOk.seq.mul (isGaloisSequence_conj hOk ha)]
    exact hE _ fun n => (Gal L).inv_mem (isGaloisSequence_conj hOk ha n)
  rw [R0_val]
  unfold PointGaloisData.r₀
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = i'
  generalize finSumFinEquiv.symm j = j'
  rcases i' with i' | i' <;> rcases j' with j' | j'
  · rw [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val]
    exact (OE E').mul_mem ((OE E').pow_mem hc _) (hE a ha i' j')
  · rw [Matrix.fromBlocks_apply₁₂]; exact (OE E').zero_mem
  · rw [Matrix.fromBlocks_apply₂₁]; exact (OE E').zero_mem
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val, Matrix.transpose_apply]
    exact (OE E').mul_mem ((OE E').pow_mem hc _) (hρ' j' i')

omit [Rank] in
theorem limitRepSemisimpleOfRayClass_of_parts (hC : RChiOf) (hI : RIntOf) (hS : SemisimpleOnSequencesStatement) : PointReducibility.LimitRepSemisimpleOfRayClass := by
  intro hPr hRay _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hOk
  obtain ⟨S', hS'⟩ := hI hPr hRay l E L q U F Z hF hZ hB 𝒢 hOk
  exact ⟨R0 𝒢, S', fun γ _ => R0_val 𝒢 γ,
    ⟨fun a b ha hb => R0_mul hOk ha hb, R0_fin hOk (hC hPr hRay l E L q U F Z hF hZ hB 𝒢 hOk), hS'⟩,
    hS l E L q U F Z hF hZ hB 𝒢 hOk⟩
end IntegralHomFiniteExtension
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField Topology
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace PadicRationalCharacterValues
open T LimitRepCharacterStatements
variable {l : ℕ} [Fact l.Prime]

theorem isClosed_range_algebraMap_padic₃ : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l))) := by
  have hi : Isometry (algebraMap ℚ_[l] (Ql l)) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => PadicAlgCl.norm_extends (p := l) x
  exact hi.isUniformInducing.isComplete_range.isClosed

section
variable [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}

theorem chi_one (hOk : 𝒢.Ok) : 𝒢.χ 1 = 1 := by
  have h := hOk.chi.1 1 (Gal L).one_mem 1 (Gal L).one_mem
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem chi_mem (hPr : PrincipalSplitPrimeExists) (hRay : RayClassFieldExists) (hOk : 𝒢.Ok) {g : G} (hg : g ∈ Gal L) :
    (((𝒢.χ g : (Ol l)ˣ) : Ol l) : Ql l) ∈ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  rw [← isClosed_range_algebraMap_padic₃.closure_eq, mem_closure_iff_nhds]
  intro V hV
  obtain ⟨u, hu, hgu, huV⟩ := mem_nhdsWithin.1 ((hOk.chi.2.1 g hg).preimage_mem_nhdsWithin hV)
  have h1 : (g * ·) ⁻¹' u ∈ 𝓝 (1 : G) := by
    have hu' : u ∈ 𝓝 g := hu.mem_nhds hgu
    rw [← map_mul_left_nhds_one g, Filter.mem_map] at hu'
    exact hu'
  obtain ⟨M, hM, hMu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  obtain ⟨w, φ, hwZ, -, -, -, hfr, hgφ⟩ :=
    (hPr hRay L 𝒢.E₀ hOk.base.1).1 (UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := L) (p := l)).toFinset g hg M hM
  have hφL : φ ∈ Gal L := by obtain ⟨P, -, hP⟩ := hfr; exact hP.1
  have hφu : φ ∈ u := by
    have h2 := hMu hgφ
    simpa using h2
  refine ⟨_, huV ⟨hφu, hφL⟩, ?_⟩
  have hw : w ∉ UnitaryTraceFormula.ovP L l := fun h => hwZ ((Set.Finite.mem_toFinset _).2 h)
  have hN := hOk.chi.2.2 w φ hw hfr
  have hmul := hOk.chi.1 φ hφL φ⁻¹ ((Gal L).inv_mem hφL)
  rw [mul_inv_cancel, chi_one hOk] at hmul
  have h3 : (((𝒢.χ φ : (Ol l)ˣ) : Ol l) : Ql l) * (Ideal.absNorm w.asIdeal : Ql l) = 1 := by
    have h4 := congrArg (fun x : (Ol l)ˣ => ((x : Ol l) : Ql l)) hmul
    simp only [Units.val_mul, Units.val_one] at h4
    rw [hN] at h4
    push_cast at h4
    exact h4.symm
  refine ⟨((Ideal.absNorm w.asIdeal : ℚ_[l]))⁻¹, ?_⟩
  rw [map_inv₀, map_natCast]
  exact (eq_inv_of_mul_eq_one_left h3).symm
end

theorem rChiOf : RChiOf := by
  intro hPr hRay _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hOk γ hγ E'
  have hK : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l)) ∩ {x : Ql l | ‖x‖ ≤ 1}) :=
    isClosed_range_algebraMap_padic₃.inter (isClosed_le continuous_norm continuous_const)
  have hm := hK.mem_of_tendsto (hOk.chU γ hγ) (Eventually.of_forall fun n =>
    ⟨chi_mem hPr hRay hOk (hγ n), SequenceHomSemisimple.int_norm.1 (SetLike.coe_mem _)⟩)
  obtain ⟨⟨y, hy⟩, hn⟩ := hm
  refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, hn⟩
  rw [← hy]
  exact E'.algebraMap_mem y
end PadicRationalCharacterValues
end Classicality
end
end
section

namespace Classicality
theorem limitRepresentationOfRayClass_holds (hT : PointReducibility.LimitRepFrobeniusTraces) (hP : PointReducibility.ComparisonCharacterOfRayClass) (hI : LimitRepCharacterStatements.RIntOf) (hS : LimitRepCharacterStatements.SemisimpleOnSequencesStatement) :
    LimitRepresentationStatements.LimitRepresentationOfRayClass :=
  LimitRepresentationAssembly.limitRepresentationOfRayClass_of_parts (IntegralHomFiniteExtension.limitRepSemisimpleOfRayClass_of_parts PadicRationalCharacterValues.rChiOf hI hS) hT hP
end Classicality

end
section

namespace Classicality
namespace UnitTorsionInputs
theorem bdZ_of (hK : BoundaryPointStatements.BdKill) (hP : BoundaryPointStatements.BdPt) : T.BdZ := by
  intro Rk l _ E L _ _ q U _ _ F Z hFo hZ hB 𝒢 h𝒢
  obtain ⟨N, e, he, hk⟩ := hK l E L q U F Z hFo hZ hB 𝒢 h𝒢
  obtain ⟨t, ht, hz⟩ := hP l E L q U F Z hFo hZ hB 𝒢 h𝒢 N e he
  exact ⟨_, hz, hk t ht⟩
theorem bdZ (hA : T.BdAnn) (hP : BoundaryPointStatements.BdPt) : T.BdZ := bdZ_of (boundary_annihilated_of_annihilators hA) hP
end UnitTorsionInputs
end Classicality
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RealUnitGroupData
open T UnitTorsionStatements CentralUnitDefs RealUnitChoiceDefs ScalarUnitMatrixComponents
section
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E)
theorem exU (hO : Function.Injective (algebraMap O E)) (e' : Lc.Emb) (y : (Lc.K (Lc.pl e'))ˣ) (h₁ : y.val ∈ Lc.Ov _)
    (h₂ : (y⁻¹).val ∈ Lc.Ov _) : ∃ u : Oˣ, algebraMap O E u = Lc.τ e' y := by
  obtain ⟨a, ha⟩ := Lc.τint e' _ h₁
  obtain ⟨b, hb⟩ := Lc.τint e' _ h₂
  have hab : a * b = 1 := hO (by rw [map_mul, map_one, ha, hb, ← map_mul, Units.mul_inv, map_one])
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
end
section
set_option linter.unusedSectionVars false
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]
theorem fix_Y (e : Lˣ) (y : GLLines L Rank.r) : scE e • y = y := by
  induction y using Projectivization.ind with
  | h v hv =>
    show Projectivization.map _ _ _ = _
    rw [Projectivization.map_mk]
    refine (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨e, ?_⟩
    funext i
    show (e • v) i = Matrix.toLinAlgEquiv' (scE e : ArithmeticGroupCohomology.GLq L Rank.r).val v i
    rw [Matrix.toLinAlgEquiv'_apply, val_scE_eq_scalar, Matrix.scalar_apply, Matrix.mulVec_diagonal, Units.smul_def]; rfl
end
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)
def limitUnitTuple (e : Lˣ) : ∀ v : F.Lc.dbl.V, (F.Lc.dbl.K v)ˣ := fun v =>
  Units.map ((F.κ v.1).symm : AdelicSymplecticBasics.Fv L (F.pv v.1) →+* F.Lc.K v.1).toMonoidHom
    (Units.map (algebraMap L (AdelicSymplecticBasics.Fv L (F.pv v.1))).toMonoidHom (if v.2 then e⁻¹ else e))
theorem coe_zU_eq_symm_algebraMap (e : Lˣ) (v : F.Lc.V) (b : Bool) : ((limitUnitTuple F e (v, b) : F.Lc.K v)) =
    (F.κ v).symm (algebraMap L _ ((if b then e⁻¹ else e : Lˣ) : L)) := rfl
theorem v_inv (e : Lˣ) (w : AdelicSymplecticBasics.Pl L) (hv : Valued.v (algebraMap L (AdelicSymplecticBasics.Fv L w) e) = 1) :
    Valued.v (algebraMap L (AdelicSymplecticBasics.Fv L w) ((e⁻¹ : Lˣ) : L)) = 1 := by
  rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, hv, inv_one]
theorem zU_and_inv_mem_integers [IsDiscreteValuationRing (OE E)] (e : Lˣ) (hF : F.Ok) (hv : ∀ w, Valued.v (algebraMap L (AdelicSymplecticBasics.Fv L w) e) = 1)
    (v : F.Lc.dbl.V) : (limitUnitTuple F e v).val ∈ F.Lc.dbl.Ov v ∧ ((limitUnitTuple F e v)⁻¹).val ∈ F.Lc.dbl.Ov v := by
  obtain ⟨v, b⟩ := v
  have key : ∀ c : Lˣ, Valued.v (algebraMap L (AdelicSymplecticBasics.Fv L (F.pv v)) c) = 1 →
      (F.κ v).symm (algebraMap L _ (c : L)) ∈ F.Lc.Ov v := fun c hc =>
    (hF.loc.int v _).2 (by rw [RingEquiv.apply_symm_apply, hc])
  have hi : (limitUnitTuple F e (v, b))⁻¹ = limitUnitTuple F e⁻¹ (v, b) := by
    simp only [limitUnitTuple, ← map_inv]; congr 2; cases b <;> simp
  rw [hi]
  cases b
  · exact ⟨key e (hv _), key _ (v_inv e _ (hv _))⟩
  · exact ⟨key _ (v_inv e _ (hv _)), key _ (by rw [inv_inv]; exact hv _)⟩
end
theorem realLevelUnitGroupData_holds : RealLevelUnitGroupData := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 e he
  obtain ⟨hc, hJ, hv, hn⟩ := he
  have hm := zU_and_inv_mem_integers F e hF hv
  have hu : ∀ e', algebraMap (OE E) E (exU F.Lc.dbl (algebraMap_integers_injective₂ E) e' _ (hm _).1 (hm _).2).choose =
      F.Lc.dbl.τ e' (limitUnitTuple F e (F.Lc.dbl.pl e')) := fun e' => (exU F.Lc.dbl (algebraMap_integers_injective₂ E) e' _ (hm _).1 (hm _).2).choose_spec
  have hι : F.PG.ι = F.Gl.jG.comp (rationalToAdelicGL₅ L Rank.r) := hF.generalLinearAtP₂.iot
  refine ⟨limitUnitTuple F e, fun e' => (exU F.Lc.dbl (algebraMap_integers_injective₂ E) e' _ (hm _).1 (hm _).2).choose, ?_⟩
  refine ⟨scalar_commute₂ e, fun g => ?_, ?_, fix_Y e, ?_, hu, fun e' => ?_, fun k hk h1 => ?_⟩
  · obtain ⟨h, rfl⟩ := hF.generalLinearAtP₂.sur g
    rw [hι]; exact (rat_comm e h).map F.Gl.jG
  · rw [hι]; exact ((hF.generalLinearAtP₂.lev _).1 hJ).2
  · refine ⟨fun _ v => (limitUnitTuple F e v : F.Lc.dbl.K v), fun n v => ?_, fun k => Eventually.of_forall fun n v => ?_⟩
    · rw [hι]; obtain ⟨v, b⟩ := v
      cases b
      · exact jG_ratGL_scE_false F.Gl e v
      · exact jG_ratGL_scE_true F.Gl e hc v
    · rw [sub_self, zero_mul]; exact zero_mem _
  · apply eq_inv_of_mul_eq_one_left; apply Units.ext; apply algebraMap_integers_injective₂ E
    rw [Units.val_mul, map_mul, hu, hu, Units.val_one, map_one]
    show F.Lc.τ e' ((limitUnitTuple F e (F.Lc.pl e', true) : F.Lc.K (F.Lc.pl e'))) *
      F.Lc.τ e' ((limitUnitTuple F e (F.Lc.pl e', false) : F.Lc.K (F.Lc.pl e'))) = 1
    rw [← map_mul, coe_zU_eq_symm_algebraMap, coe_zU_eq_symm_algebraMap, if_pos rfl, if_neg Bool.false_ne_true, ← map_mul, ← map_mul, Units.inv_mul, map_one,
      map_one, map_one]
  · apply hn k hk
    have hN := F.Lc.nrm F.v₀ (fun v => (limitUnitTuple F e (v, false) : F.Lc.K v))
    have h2 : ((∏ e' ∈ Finset.univ.filter (F.Lc.pl · = F.v₀),
        (exU F.Lc.dbl (algebraMap_integers_injective₂ E) (e', false) _ (hm _).1 (hm _).2).choose) ^ k : OE E) = 1 := by
      simpa [Units.coe_prod] using congrArg Units.val h1
    have h3 : ∀ e' ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), F.Lc.τ e' ((limitUnitTuple F e (F.Lc.pl e', false) : F.Lc.K (F.Lc.pl e'))) =
        algebraMap (OE E) E (exU F.Lc.dbl (algebraMap_integers_injective₂ E) (e', false) _ (hm _).1 (hm _).2).choose := fun e' _ => (hu (e', false)).symm
    rw [Finset.prod_congr rfl h3, ← map_prod] at hN
    apply (algebraMap ℚ_[l] E).injective
    rw [map_pow, map_one]
    refine Eq.trans ?_ (congrArg (algebraMap (OE E) E) h2 |>.trans (map_one _))
    rw [map_pow]; congr 1; rw [Units.coe_prod]; exact hN
end RealUnitGroupData
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnitLevelNormDefs
open T UnitTorsionStatements CentralUnitDefs RealUnitChoiceDefs
def CongrOneUnitMemLevel : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ (T : Finset (AdelicSymplecticBasics.Pl L)) (ex : AdelicSymplecticBasics.Pl L → ℕ),
  ∀ γ : Lˣ, IsPrincipalWithDivisor T ex 1 0 γ → (∀ v ∈ T, ‖algebraMap L (AdelicSymplecticBasics.Fv L v) γ‖ = 1) →
    rationalToAdelicGL₅ L Rank.r (scE γ) ∈ prodGL F.J ∧ ∀ w : AdelicSymplecticBasics.Pl L, Valued.v (algebraMap L (AdelicSymplecticBasics.Fv L w) γ) = 1
def LocalNormInfiniteOrder : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ X : Finset (L →+* ℂ), X.Nonempty ∧
  (∃ τ, τ ∉ X ∧ ComplexEmbedding.conjugate τ ∉ X) ∧ ∀ γ : Lˣ, (∀ n > 0, (∏ τ ∈ X, τ γ) ^ n ≠ 1) →
    ∀ k > 0, (Algebra.norm ℚ_[l] ((F.κ F.v₀).symm (algebraMap L (AdelicSymplecticBasics.Fv L (F.pv F.v₀)) γ))) ^ k ≠ 1
theorem existsRealLevelUnit_of (hL : CongrOneUnitMemLevel) (hN : LocalNormInfiniteOrder) : ExistsRealLevelUnit := by
  intro hU _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨T, ex, hT⟩ := hL l E L q U F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨X, hX, hτ, hXn⟩ := hN l E L q U F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨γ, hP, h1, hc, hinf⟩ := hU L T ex X hX hτ
  obtain ⟨hJ, hv⟩ := hT γ hP h1
  exact ⟨γ, hc, hJ, hv, hXn γ hinf⟩
end UnitLevelNormDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarNearOneLevel
open T UnitTorsionStatements CentralUnitDefs RealUnitChoiceDefs UnitLevelNormDefs ScalarUnitMatrixComponents
section
set_option linter.unusedSectionVars false
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]
theorem near_sc {w : AdelicSymplecticBasics.Pl L} (J : Subgroup (GL (Fin Rank.r) (AdelicSymplecticBasics.Fv L w))) (hJ : IsOpen (J : Set (GL (Fin Rank.r) (AdelicSymplecticBasics.Fv L w)))) :
    ∃ k : ℕ, ∀ u : (AdelicSymplecticBasics.Fv L w)ˣ, ‖u.val - 1‖ ≤ ‖(SymplecticTransfer.unif w).val‖ ^ k → Matrix.GeneralLinearGroup.scalar (Fin Rank.r) u ∈ J := by
  have hc : Continuous (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) : (AdelicSymplecticBasics.Fv L w)ˣ → GL (Fin Rank.r) (AdelicSymplecticBasics.Fv L w)) := by
    refine Continuous.units_map _ ?_
    show Continuous fun x : AdelicSymplecticBasics.Fv L w => Matrix.scalar (Fin Rank.r) x
    simp only [Matrix.scalar_apply]; exact (continuous_pi fun _ => continuous_id).matrix_diagonal
  have hH := hJ.preimage hc
  obtain ⟨V, hV, hVe⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.1 hH
  have h1 : (1 : AdelicSymplecticBasics.Fv L w) ∈ V := by
    have : (1 : (AdelicSymplecticBasics.Fv L w)ˣ) ∈ Units.val ⁻¹' V := by rw [hVe]; simp [J.one_mem]
    exact this
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 1 h1
  have hq : ‖(SymplecticTransfer.unif w).val‖ < 1 := by rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hq
  refine ⟨k, fun u hu => ?_⟩
  have : u ∈ Units.val ⁻¹' V := hb (by rw [Metric.mem_ball, dist_eq_norm]; exact hu.trans_lt hk)
  rw [hVe] at this; exact this
theorem sc_K {w : AdelicSymplecticBasics.Pl L} (u : (AdelicSymplecticBasics.Fv L w)ˣ) (hu : ‖u.val‖ = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin Rank.r) u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) := by
  have hi : ‖(u⁻¹ : (AdelicSymplecticBasics.Fv L w)ˣ).val‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
  · show ‖Matrix.scalar (Fin Rank.r) u.val i j‖ ≤ 1
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp [hu]
  · rw [← map_inv]
    show ‖Matrix.scalar (Fin Rank.r) (u⁻¹).val i j‖ ≤ 1
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp [hu]
end
theorem congrOneUnitMemLevel_holds : CongrOneUnitMemLevel := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢
  have hg := hF.lev.good
  let ex : AdelicSymplecticBasics.Pl L → ℕ := fun w => (near_sc (F.J w) (hg.lev.1 w).1).choose
  refine ⟨F.S, ex, fun γ hP h1 => ?_⟩
  have h0 : ∀ w, algebraMap L (AdelicSymplecticBasics.Fv L w) γ ≠ 0 := fun w => (map_ne_zero _).2 γ.ne_zero
  have hu : ∀ w, ‖algebraMap L (AdelicSymplecticBasics.Fv L w) γ‖ = 1 := fun w => by
    by_cases hw : w ∈ F.S
    · exact h1 w hw
    · have := hP.2 w hw
      rwa [Finsupp.coe_zero, Pi.zero_apply, zpow_zero] at this
  refine ⟨Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_, fun w => (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff (h0 w)).1 (hu w)⟩
  have hc : localComponentGL w (rationalToAdelicGL₅ L Rank.r (scE γ)) =
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (Units.map (algebraMap L (AdelicSymplecticBasics.Fv L w)).toMonoidHom γ) :=
    Units.ext (cmp_val γ w)
  rw [hc]
  by_cases hw : w ∈ F.S
  · refine (near_sc (F.J w) (hg.lev.1 w).1).choose_spec _ ?_
    have := hP.1 w hw
    rw [Pi.one_apply, inv_one, Units.val_one, mul_one] at this
    exact this
  · rw [hg.off w hw]; exact sc_K _ (hu w)
end ScalarNearOneLevel
end Classicality
end
end
section

namespace Classicality
theorem existsDeepRealUnitOfUnitEx_holds (hD : RealUnitChoiceDefs.RealLevelUnitIsDeep) (hN : UnitLevelNormDefs.LocalNormInfiniteOrder) : CentralUnitDefs.ExistsDeepRealUnitOfUnitEx :=
  RealUnitChoiceDefs.existsDeepRealUnitOfUnitEx_of (UnitLevelNormDefs.existsRealLevelUnit_of ScalarNearOneLevel.congrOneUnitMemLevel_holds hN) hD RealUnitGroupData.realLevelUnitGroupData_holds
end Classicality
end
