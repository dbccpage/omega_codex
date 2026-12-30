import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TruncatedExponential
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace WeightFamilyOverP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace WeightGluing
variable {p n : ℕ} [Fact p.Prime]

theorem glue_at {K : Fld} {r : Rep n (Ol p)} (HM : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M : HodgeTateWeightFamily p, PadicHodge.D.dR n p K P r M)
    (j : Qb →+* Ql p) (P P' : Ideal Zb) (hP : P'.IsMaximal) (hp : (p : Zb) ∈ P') (h' : PadicHodge.Ind j P') (h : PadicHodge.Ind j P) :
    PadicHodge.DeR (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.HasHT (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j r) 1 (Classical.choose (HM P' hP hp) j) := by
  have e : P' = P := Ideal.ext fun x => (h' x).trans (h x).symm
  subst e
  exact (Classical.choose_spec (HM P' hP hp)).2 j h

end WeightGluing

theorem WeightsOverPGlue.x_holds : WeightsOverPGlue := by
  intro p n _ K r hK H
  classical
  have HM : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M : HodgeTateWeightFamily p, PadicHodge.D.dR n p K P r M := fun P h1 h2 => (H P h1 h2).2
  refine ⟨fun j => if h : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ PadicHodge.Ind j P then
    Classical.choose (HM _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.1) j else 0, ?_⟩
  intro P hP hpP
  refine ⟨pcr_of_crystalline hK (H P hP hpP).1, (Classical.choose_spec (HM P hP hpP)).1, fun j hj => ?_⟩
  have hQ : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ PadicHodge.Ind j P := ⟨P, hP, hpP, hj⟩
  beta_reduce
  rw [dif_pos hQ]
  exact WeightGluing.glue_at HM j P _ (Classical.choose_spec hQ).1 (Classical.choose_spec hQ).2.1 (Classical.choose_spec hQ).2.2 hj

end WeightFamilyOverP
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace WeightFamilyOverP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace CMTypeWeights
variable {p : ℕ} [Fact p.Prime]

def orb (F : Fld) (τ : Qb →+* Ql p) : Set (Qb →+* Ql p) := {τ' | ∃ s ∈ Gal (kp F), τ = τ'.comp (s : Qb →+* Qb)}
def rep (F : Fld) (τ : Qb →+* Ql p) : Qb →+* Ql p := Classical.epsilon (· ∈ orb F τ)

theorem comp_mul (τ : Qb →+* Ql p) (s t : G) :
    (τ.comp (s : Qb →+* Qb)).comp (t : Qb →+* Qb) = τ.comp ((s * t : G) : Qb →+* Qb) := by
  ext x; rfl

theorem comp_one (τ : Qb →+* Ql p) : τ.comp ((1 : G) : Qb →+* Qb) = τ := by
  ext x; rfl

theorem comp_inj (τ : Qb →+* Ql p) {s t : G} (h : τ.comp (s : Qb →+* Qb) = τ.comp (t : Qb →+* Qb)) : s = t :=
  AlgEquiv.ext fun x => τ.injective (RingHom.congr_fun h x)

theorem mem_orb_self (F : Fld) (τ : Qb →+* Ql p) : τ ∈ orb F τ :=
  ⟨1, one_mem _, (comp_one τ).symm⟩

theorem orb_comp {F : Fld} (τ : Qb →+* Ql p) {s : G} (hs : s ∈ Gal (kp F)) :
    orb F (τ.comp (s : Qb →+* Qb)) = orb F τ := by
  ext τ'
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t * s⁻¹, mul_mem ht (inv_mem hs), ?_⟩
    rw [← comp_mul, ← e, comp_mul, mul_inv_cancel, comp_one]
  · rintro ⟨t, ht, e⟩
    exact ⟨t * s, mul_mem ht hs, by rw [e, comp_mul]⟩

theorem rep_comp {F : Fld} (τ : Qb →+* Ql p) {s : G} (hs : s ∈ Gal (kp F)) :
    rep F (τ.comp (s : Qb →+* Qb)) = rep F τ := by
  unfold rep; rw [orb_comp τ hs]

theorem rep_mem (F : Fld) (τ : Qb →+* Ql p) : rep F τ ∈ orb F τ :=
  Classical.epsilon_spec ⟨τ, mem_orb_self F τ⟩

theorem ind_iff {F : Fld} {τ ρ : Qb →+* Ql p} {u : G} (e : τ = ρ.comp (u : Qb →+* Qb)) :
    (∃ s ∈ Gal F, τ = ρ.comp (s : Qb →+* Qb)) ↔ u ∈ Gal F := by
  constructor
  · rintro ⟨s, hs, e'⟩
    rw [comp_inj ρ (e.symm.trans e')]; exact hs
  · exact fun h => ⟨u, h, e⟩

def wt (F : Fld) (E : ℤ) (τ : Qb →+* Ql p) : ℤ :=
  if ∃ s ∈ Gal F, τ = (rep F τ).comp (s : Qb →+* Qb) then 0 else E

theorem wt_comp {F : Fld} (E : ℤ) (τ : Qb →+* Ql p) {u t : G} (ht : t ∈ Gal (kp F))
    (e : τ = (rep F τ).comp (u : Qb →+* Qb)) :
    wt F E (τ.comp (t : Qb →+* Qb)) = if u * t ∈ Gal F then 0 else E := by
  have e2 : τ.comp (t : Qb →+* Qb) = (rep F (τ.comp (t : Qb →+* Qb))).comp ((u * t : G) : Qb →+* Qb) := by
    rw [rep_comp τ ht, ← comp_mul, ← e]
  unfold wt
  rw [propext (ind_iff e2)]

theorem wt_self {F : Fld} (E : ℤ) (τ : Qb →+* Ql p) {u : G} (e : τ = (rep F τ).comp (u : Qb →+* Qb)) :
    wt F E τ = if u ∈ Gal F then 0 else E := by
  unfold wt
  rw [propext (ind_iff e)]

theorem cmType_singleton_weights (F : Fld) (E : ℤ) (hF : Fd F) : AutomorphyLifting.X.IsConjugateSymmetricWeights F E fun j => {wt F E (p := p) j} := by
  intro τ
  obtain ⟨u, hu, e⟩ := rep_mem F τ
  have hle : Gal F ≤ Gal (kp F) := gal_anti (plusSubfield_le_self₂ F)
  refine ⟨fun g hg => ?_, fun s hs hsF => ?_⟩
  · beta_reduce
    rw [wt_comp E τ (hle hg) e, wt_self E τ e]
    by_cases h : u ∈ Gal F
    · rw [if_pos ((Gal F).mul_mem h hg), if_pos h]
    · rw [if_neg (fun h' => h (by simpa using (Gal F).mul_mem h' ((Gal F).inv_mem hg))), if_neg h]
  · beta_reduce
    rw [wt_comp E τ hs e, wt_self E τ e, Multiset.map_singleton]
    by_cases h : u ∈ Gal F
    · rw [if_neg (fun h' => hsF (by simpa using (Gal F).mul_mem ((Gal F).inv_mem h) h')), if_pos h, sub_zero]
    · rw [if_pos (hF.1.two _ hu _ hs h hsF), if_neg h, sub_self]

end CMTypeWeights

theorem CMTypeCharacterWeights.x_holds : CMTypeCharacterWeights := fun _ _ F E hF => ⟨CMTypeWeights.wt F E, CMTypeWeights.cmType_singleton_weights F E hF⟩

end WeightFamilyOverP
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
namespace WeightFamilyOverP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace TensorCharpoly

theorem auxiliary_lemma {n m : ℕ} {F : Type} [Field F] (r : Rep n F) {w w' : Rep m F} (g : G)
    (h : (w g).val.charpoly = (w' g).val.charpoly) : (tn r w g).val.charpoly = (tn r w' g).val.charpoly := by
  show (Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (w g).val)).charpoly =
    (Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (w' g).val)).charpoly
  rw [Matrix.charpoly_reindex, Matrix.charpoly_reindex]
  exact KroneckerCharpolyDeterminant.charpoly_kronecker_congr _ h

end TensorCharpoly

theorem AbsCongP.x_holds : AbsCongP := by
  intro p m _ K M L V A hV hC n σ hσ hM g hg
  have e := hV n σ hσ hM g hg
  rw [← hC g hg] at e
  rw [← e]
  exact TensorCharpoly.auxiliary_lemma σ g (hC g hg)

end WeightFamilyOverP
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace WeightFamilyOverP
namespace WeightFamilyAssembly

theorem all_three : CMTypeCharacterWeights ∧ AbsCongP ∧ WeightsOverPGlue := ⟨CMTypeCharacterWeights.x_holds, AbsCongP.x_holds, WeightsOverPGlue.x_holds⟩

end WeightFamilyAssembly
end WeightFamilyOverP
end DeRhamReciprocity

end
