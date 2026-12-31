import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.SenLatticeAdmissible
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.CohomologySummand
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.RestrictionOfScalars

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def SimpleWeightsOverQp : Prop := ∀ {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ_[p])} {d : ℕ}, IsVariety d f → ∀ i : ℕ,
  ∃ (r : ℕ) (ρ : PadicHodge.Γ p →* Matrix (Fin r) (Fin r) ℤ_[p])
    (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap ℚ_[p] (PadicAlgCl p))) i)), Continuous ρ ∧
    (∀ g : PadicHodge.Γ p, LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap ℚ_[p] (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i) =
      (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧
    ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k)

theorem SimpleWeightsOverQp.summand (Q : SimpleWeightsOverQp p) (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of F)} {d : ℕ} (hf : IsVariety d f) {i r : ℕ} {ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)} {L : PadicHodge.LRep p r}
    (h : IsCohomology f i ρ) (hL : ∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) :
    Summand (action (ℓ := p)) (F.fixingSubgroup : Set (PadicHodge.Γ p)) L := by
  obtain ⟨m, R, b, cont, hb, wt⟩ := Q (isVariety_restrict (K := ℚ_[p]) hf) i
  have := hf.isProper
  exact summand_of_isCohomology _ F f _ rfl ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp R) b
    (cont.matrix_map continuous_subtype_val) (adm_of_hasWeights cont wt) hb h hL

theorem deRham_of (Q : ∀ (p : ℕ) [Fact p.Prime], SimpleWeightsOverQp p)
    (deR : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (H : Subgroup (PadicHodge.Γ p)) (L : PadicHodge.LRep p r),
      Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L → IsOpen (H : Set (PadicHodge.Γ p)) → PadicHodge.DeR H L) :
    DeRhamOverPAdicFields := fun p _ F _ _ _ _ hf i =>
  ⟨(exists_isCohomology p (PadicAlgCl p) hf.sp i).elim fun r k => k.elim fun ρ h =>
    ⟨r, ρ, Function.extend (AlgEquiv.restrictScalars ℚ_[p]) ρ 1, h, fun g => (AlgEquiv.restrictScalars_injective ℚ_[p]).extend_apply _ _ g⟩,
    fun _ _ _ h hL => deR p _ _ _ (SimpleWeightsOverQp.summand (Q p) F hf h hL) F.fixingSubgroup_isOpen⟩

theorem semistable_of (Q : ∀ (p : ℕ) [Fact p.Prime], SimpleWeightsOverQp p)
    (sst : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (H : Subgroup (PadicHodge.Γ p)) (L : PadicHodge.LRep p r),
      Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L → IsOpen (H : Set (PadicHodge.Γ p)) → ∃ H' ≤ H, PadicHodge.SSt H' L) :
    PotentiallySemistableOverPadicFields := fun p _ F _ _ _ _ hf _ _ _ _ h hL =>
  sst p _ _ _ (SimpleWeightsOverQp.summand (Q p) F hf h hL) F.fixingSubgroup_isOpen

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
