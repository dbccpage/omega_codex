import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.SignLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.AutomorphicHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.DeterminantSign
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.FiniteSlopeLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.InvariantDistribution
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.OddnessAndSigns
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GroupRingAntiInvolution
open RegularReciprocity.LocalGlobal₂ RegularReciprocity.SignApproximation

section
variable {p : ℕ} [Fact p.Prime]

theorem groupRingRep_eq_linearCombination {m : ℕ} (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    rA r y = Finsupp.linearCombination (Ql p) r y := rfl

theorem antiInvolution_eq_linearCombination (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    twistedAntiInvolution c χ y = Finsupp.linearCombination (Ql p) (fun g => Finsupp.single (c * g⁻¹ * c) (χ g)) y := by
  rw [Finsupp.linearCombination_apply, twistedAntiInvolution]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem chi_one {F : Fld} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p} (hC : IsInvolutionInvariantCharacter F c χ) : χ 1 = 1 := by
  have h1 := hC.2.1 1 (DworkFamily.St.Gal F).one_mem 1 (DworkFamily.St.Gal F).one_mem
  have h2 := (hC.2.2 1 (DworkFamily.St.Gal F).one_mem).2.2
  rw [mul_one] at h1
  have : χ 1 * (χ 1 - 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h2
  · linear_combination h

theorem chi_inv {F : Fld} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p} (hC : IsInvolutionInvariantCharacter F c χ) {g : DworkFamily.St.AbsGaloisRat}
    (hg : g ∈ DworkFamily.St.Gal F) : χ g * χ g⁻¹ = 1 := by
  rw [← hC.2.1 g hg g⁻¹ ((DworkFamily.St.Gal F).inv_mem hg), mul_inv_cancel, chi_one hC]

theorem pt {F : Fld} {m : ℕ} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} {c : DworkFamily.St.AbsGaloisRat}
    {χ : DworkFamily.St.AbsGaloisRat → Ql p} {X : Matrix (Fin m) (Fin m) (Ql p)} (hC : IsInvolutionInvariantCharacter F c χ) (hM : IsMultiplicativeOnGalois F r)
    (hP : IsPairingWithMultiplier F r c χ X) {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal F) :
    χ g • (X * r (c * g⁻¹ * c)) = (r g)ᵀ * X := by
  have hi : g⁻¹ ∈ DworkFamily.St.Gal F := (DworkFamily.St.Gal F).inv_mem hg
  have h1 := hP g⁻¹ hi
  have h2 : (r g)ᵀ * (r g⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← hM.2 _ hi _ hg, inv_mul_cancel, hM.1, Matrix.transpose_one]
  have h3 : X * r (c * g⁻¹ * c) = χ g⁻¹ • ((r g)ᵀ * X) := by
    have := congrArg (fun Z => (r g)ᵀ * Z) h1
    simp only [← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_smul] at this
    exact this
  rw [h3, smul_smul, chi_inv hC hg, one_smul]

theorem mul_groupRingRep_antiInvolution {F : Fld} {m : ℕ} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} {c : DworkFamily.St.AbsGaloisRat}
    {χ : DworkFamily.St.AbsGaloisRat → Ql p} {X : Matrix (Fin m) (Fin m) (Ql p)} (hC : IsInvolutionInvariantCharacter F c χ) (hM : IsMultiplicativeOnGalois F r)
    (hP : IsPairingWithMultiplier F r c χ X) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p} (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) :
    X * rA r (twistedAntiInvolution c χ y) = (rA r y)ᵀ * X := by
  rw [antiInvolution_eq_linearCombination, groupRingRep_eq_linearCombination, groupRingRep_eq_linearCombination,
    Finsupp.linearCombination_apply (Ql p) (v := fun g => Finsupp.single (c * g⁻¹ * c) (χ g)), map_finsuppSum,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [map_smul, Finsupp.linearCombination_single, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.transpose_smul, Matrix.smul_mul, pt hC hM hP (hy hg)]

end

section
variable {p : ℕ} [Fact p.Prime]

theorem tau_supp {F : Fld} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p} (hC : IsInvolutionInvariantCharacter F c χ) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p}
    (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) :
    (↑(twistedAntiInvolution c χ y).support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F := by
  intro x hx
  obtain ⟨g, hg, hx'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hx)
  have hxg := Finset.mem_singleton.mp (Finsupp.support_single_subset hx')
  subst hxg
  exact (hC.2.2 g⁻¹ ((DworkFamily.St.Gal F).inv_mem (hy hg))).1

theorem tau_tau {F : Fld} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p} (hC : IsInvolutionInvariantCharacter F c χ) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p}
    (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) : twistedAntiInvolution c χ (twistedAntiInvolution c χ y) = y := by
  rw [antiInvolution_eq_linearCombination c χ y, antiInvolution_eq_linearCombination,
    Finsupp.linearCombination_apply (Ql p) (v := fun g => Finsupp.single (c * g⁻¹ * c) (χ g)) y,
    map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single y]
  refine Finsupp.sum_congr fun g hg => ?_
  have hi : g⁻¹ ∈ DworkFamily.St.Gal F := (DworkFamily.St.Gal F).inv_mem (hy hg)
  have e1 : c * (c * g⁻¹ * c)⁻¹ * c = g := by
    have hc : c * c = 1 := hC.1
    have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
    simp only [mul_inv_rev, inv_inv, hc', ← mul_assoc, hc, one_mul]
    rw [mul_assoc, hc, mul_one]
  rw [map_smul, Finsupp.linearCombination_single, e1, (hC.2.2 g⁻¹ hi).2.1, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, chi_inv hC (hy hg), mul_one]

def sk (c : DworkFamily.St.AbsGaloisRat) (χ : DworkFamily.St.AbsGaloisRat → Ql p) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) : DworkFamily.St.AbsGaloisRat →₀ Ql p :=
  (2 : Ql p)⁻¹ • (y - twistedAntiInvolution c χ y)

theorem sk_supp {F : Fld} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p} (hC : IsInvolutionInvariantCharacter F c χ) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p}
    (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) : (↑(sk c χ y).support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F := by
  intro x hx
  rcases Finset.mem_union.mp (Finsupp.support_sub (Finsupp.support_smul hx)) with h | h
  · exact hy h
  · exact tau_supp hC hy h

theorem sk_skew {F : Fld} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → Ql p} (hC : IsInvolutionInvariantCharacter F c χ) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p}
    (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) : twistedAntiInvolution c χ (sk c χ y) = -sk c χ y := by
  have h := tau_tau hC hy
  rw [antiInvolution_eq_linearCombination] at h
  rw [sk, antiInvolution_eq_linearCombination, map_smul, map_sub, h, ← antiInvolution_eq_linearCombination, ← smul_neg, neg_sub]

theorem rA_neg_eq_neg {m : ℕ} (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    rA r (-y) = -rA r y := by
  rw [groupRingRep_eq_linearCombination, groupRingRep_eq_linearCombination, map_neg]

theorem skew_of {F : Fld} {m : ℕ} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} {c : DworkFamily.St.AbsGaloisRat}
    {χ : DworkFamily.St.AbsGaloisRat → Ql p} {X : Matrix (Fin m) (Fin m) (Ql p)} (hC : IsInvolutionInvariantCharacter F c χ) (hM : IsMultiplicativeOnGalois F r)
    (hP : IsPairingWithMultiplier F r c χ X) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p} (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F)
    (ht : twistedAntiInvolution c χ y = -y) : (rA r y)ᵀ * X = -(X * rA r y) := by
  rw [← mul_groupRingRep_antiInvolution hC hM hP hy, ht, rA_neg_eq_neg, Matrix.mul_neg]

theorem rA_sk_eq_of_skew {F : Fld} {m : ℕ} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} {c : DworkFamily.St.AbsGaloisRat}
    {χ : DworkFamily.St.AbsGaloisRat → Ql p} {X : Matrix (Fin m) (Fin m) (Ql p)} (hC : IsInvolutionInvariantCharacter F c χ) (hM : IsMultiplicativeOnGalois F r)
    (hP : IsPairingWithMultiplier F r c χ X) (hX : X.det ≠ 0) {y : DworkFamily.St.AbsGaloisRat →₀ Ql p}
    (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) {A : Matrix (Fin m) (Fin m) (Ql p)}
    (hA : Aᵀ * X = -(X * A)) (h0 : rA r y = A) : rA r (sk c χ y) = A := by
  have h1 : X * rA r (twistedAntiInvolution c χ y) = X * (-A) := by rw [mul_groupRingRep_antiInvolution hC hM hP hy, h0, hA, Matrix.mul_neg]
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have h2 : rA r (twistedAntiInvolution c χ y) = -A := by
    have := congrArg (fun Z => X⁻¹ * Z) h1
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul X hu, Matrix.one_mul] using this
  rw [sk, groupRingRep_eq_linearCombination, map_smul, map_sub, ← groupRingRep_eq_linearCombination, ← groupRingRep_eq_linearCombination, h0, h2, sub_neg_eq_add, ← two_smul (Ql p) A, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end
end RegularReciprocity.GroupRingAntiInvolution
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GroupRingAntiInvolution
open RegularReciprocity.LocalGlobal₂ RegularReciprocity.SignApproximation

section
variable {p : ℕ} [Fact p.Prime]

theorem linearCombination_pair {m : ℕ} (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p))
    (s : DworkFamily.St.AbsGaloisRat → Matrix (Fin 1) (Fin 1) (Ql p)) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    Finsupp.linearCombination (Ql p) (fun g => (r g, s g)) y = (rA r y, rA s y) := by
  refine Prod.ext ?_ ?_ <;>
  simp only [rA, Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd]

theorem matrix_fin_one_eq_smul_one (t : Matrix (Fin 1) (Fin 1) (Ql p)) : t = t 0 0 • 1 := by
  ext i j
  fin_cases i; fin_cases j; simp

theorem sq1 (t : Matrix (Fin 1) (Fin 1) (Ql p)) (h : t * t = 0) : t = 0 := by
  have h1 : t 0 0 * t 0 0 = 0 := by
    have := congrArg (fun Z => Z 0 0) h
    simpa [Matrix.mul_apply] using this
  rw [matrix_fin_one_eq_smul_one t, mul_self_eq_zero.mp h1, zero_smul]

theorem burnside_density_pair {F : Fld} {m : ℕ} (hm : 2 ≤ m) {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hM : IsMultiplicativeOnGalois F r)
    (hI : IsIrreducibleOnGalois F r) {s : DworkFamily.St.AbsGaloisRat → Matrix (Fin 1) (Fin 1) (Ql p)} (hs : IsMultiplicativeOnGalois F s)
    (M : Matrix (Fin m) (Fin m) (Ql p)) :
    ∃ y : DworkFamily.St.AbsGaloisRat →₀ Ql p, (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F ∧ rA r y = M ∧ rA s y = 0 := by
  set T := Submodule.span (Ql p) ((fun g => (r g, s g)) '' (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) with hT
  have ofM : ∀ u ∈ T, ∃ y : DworkFamily.St.AbsGaloisRat →₀ Ql p, (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F ∧
      (rA r y, rA s y) = u := fun u hu => by
    obtain ⟨l, hl, e⟩ := (Finsupp.mem_span_image_iff_linearCombination (Ql p)).mp hu
    exact ⟨l, (Finsupp.mem_supported _ _).mp hl, by rw [← linearCombination_pair]; exact e⟩
  have toM : ∀ y : DworkFamily.St.AbsGaloisRat →₀ Ql p, (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F →
      (rA r y, rA s y) ∈ T := fun y hy => by
    rw [← linearCombination_pair]
    exact (Finsupp.mem_span_image_iff_linearCombination (Ql p)).mpr ⟨y, (Finsupp.mem_supported _ _).mpr hy, rfl⟩
  have gmul : ∀ g ∈ DworkFamily.St.Gal F, ∀ v ∈ T, (r g, s g) * v ∈ T := fun g hg v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  refine Submodule.subset_span ⟨_, (DworkFamily.St.Gal F).mul_mem hg hg', ?_⟩
                  simp only [Prod.mk_mul_mk, hM.2 g hg g' hg', hs.2 g hg g' hg']
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have tmul : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact gmul g hg
    | zero => intro v _; simp
    | add x y _ _ a b => intro v hv; rw [add_mul]; exact add_mem (a v hv) (b v hv)
    | smul a x _ b => intro v hv; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (b v hv)
  have surj : ∀ M' : Matrix (Fin m) (Fin m) (Ql p), ∃ t, (M', t) ∈ T := fun M' => by
    obtain ⟨y, hy, e⟩ := burnside_exists_groupRing_preimage_matrix (by omega) hM hI M'
    exact ⟨rA s y, e ▸ toM y hy⟩
  have h11 : ((1 : Matrix (Fin m) (Fin m) (Ql p)), (1 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T :=
    Submodule.subset_span ⟨1, (DworkFamily.St.Gal F).one_mem, by simp only [hM.1, hs.1]⟩
  have sumArg : (∀ i j : Fin m, (Matrix.single i j (1 : Ql p), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T) →
      ∀ M' : Matrix (Fin m) (Fin m) (Ql p), (M', (0 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T := by
    intro all M'
    have e : (M', (0 : Matrix (Fin 1) (Fin 1) (Ql p))) =
        ∑ i : Fin m, ∑ j : Fin m, M' i j • (Matrix.single i j (1 : Ql p), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, Matrix.smul_single, smul_eq_mul, mul_one]
        exact Matrix.matrix_eq_sum_single M'
      · simp [Prod.snd_sum]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (all i j)
  have all : ∀ i j : Fin m, (Matrix.single i j (1 : Ql p), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T := by
    by_cases h01 : ((0 : Matrix (Fin m) (Fin m) (Ql p)), (1 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T
    · intro i j
      obtain ⟨t, ht⟩ := surj (Matrix.single i j 1)
      have e : (Matrix.single i j (1 : Ql p), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) =
          (Matrix.single i j 1, t) - t 0 0 • ((0 : Matrix (Fin m) (Fin m) (Ql p)), (1 : Matrix (Fin 1) (Fin 1) (Ql p))) :=
        Prod.ext (by simp) (by rw [Prod.snd_sub, Prod.smul_snd, ← matrix_fin_one_eq_smul_one t, sub_self])
      rw [e]
      exact sub_mem ht (Submodule.smul_mem _ _ h01)
    · exfalso
      have h0 : ∀ N : Matrix (Fin 1) (Fin 1) (Ql p), ((0 : Matrix (Fin m) (Fin m) (Ql p)), N) ∈ T → N = 0 := by
        intro N hN
        by_contra hne
        have hn : N 0 0 ≠ 0 := fun h => hne (by rw [matrix_fin_one_eq_smul_one N, h, zero_smul])
        apply h01
        have e1 : (1 : Matrix (Fin 1) (Fin 1) (Ql p)) = (N 0 0)⁻¹ • N := by
          calc (1 : Matrix (Fin 1) (Fin 1) (Ql p)) = (N 0 0)⁻¹ • (N 0 0 • 1) := by
                rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
            _ = (N 0 0)⁻¹ • N := by rw [← matrix_fin_one_eq_smul_one N]
        have e : ((0 : Matrix (Fin m) (Fin m) (Ql p)), (1 : Matrix (Fin 1) (Fin 1) (Ql p))) =
            (N 0 0)⁻¹ • ((0 : Matrix (Fin m) (Fin m) (Ql p)), N) := Prod.ext (by simp) (by rw [Prod.smul_snd, ← e1])
        rw [e]
        exact Submodule.smul_mem _ _ hN
      have off : ∀ i j : Fin m, i ≠ j →
          (Matrix.single i j (1 : Ql p), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T := by
        intro i j hij
        obtain ⟨t, ht⟩ := surj (Matrix.single i j 1)
        have hsq := tmul _ ht _ ht
        rw [Prod.mk_mul_mk, Matrix.single_mul_single_of_ne (h := hij.symm)] at hsq
        rw [← sq1 t (h0 _ hsq)]
        exact ht
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
      have all' : ∀ i j : Fin m, (Matrix.single i j (1 : Ql p), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) ∈ T := by
        intro i j
        by_cases hij : i = j
        · subst hij
          obtain ⟨k, hk⟩ := exists_ne i
          have := tmul _ (off i k (Ne.symm hk)) _ (off k i hk)
          rwa [Prod.mk_mul_mk, Matrix.single_mul_single_same, mul_one, mul_zero] at this
        · exact off i j hij
      have h10 := sumArg all' 1
      apply h01
      have e : ((0 : Matrix (Fin m) (Fin m) (Ql p)), (1 : Matrix (Fin 1) (Fin 1) (Ql p))) =
          ((1 : Matrix (Fin m) (Fin m) (Ql p)), (1 : Matrix (Fin 1) (Fin 1) (Ql p))) -
            ((1 : Matrix (Fin m) (Fin m) (Ql p)), (0 : Matrix (Fin 1) (Fin 1) (Ql p))) := by simp
      rw [e]
      exact sub_mem h11 h10
  have allM := sumArg all
  obtain ⟨y, hy, e⟩ := ofM _ (allM M)
  exact ⟨y, hy, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

end
end RegularReciprocity.GroupRingAntiInvolution
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GroupRingAntiInvolution
open RegularReciprocity.LocalGlobal₂ RegularReciprocity.SignApproximation

section
variable {p : ℕ} [Fact p.Prime]

def blk (m : ℕ) : (Matrix (Fin m) (Fin m) (Ql p) × Matrix (Fin 1) (Fin 1) (Ql p)) →ₗ[Ql p]
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Ql p) where
  toFun u := Matrix.reindexLinearEquiv (Ql p) (Ql p) finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks u.1 0 0 u.2)
  map_add' u v := by
    rw [← map_add, Matrix.fromBlocks_add, add_zero, add_zero, Prod.fst_add, Prod.snd_add]
  map_smul' a u := by
    rw [← map_smul, Matrix.fromBlocks_smul, smul_zero, smul_zero, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]

theorem blk_apply {m : ℕ} (u : Matrix (Fin m) (Fin m) (Ql p) × Matrix (Fin 1) (Fin 1) (Ql p)) :
    blk m u = Matrix.reindexLinearEquiv (Ql p) (Ql p) finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks u.1 0 0 u.2) :=
  rfl

theorem groupRingRep_directSum {m : ℕ} (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (ψ : DworkFamily.St.AbsGaloisRat → Ql p) (y : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    rA (directSumCharacter r ψ) y = blk m (rA r y, rA (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) y) := by
  rw [← linearCombination_pair, Finsupp.apply_linearCombination, groupRingRep_eq_linearCombination]
  rfl

theorem blk_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Ql p)) :
    blk m (A, 0) * blk m (B, 0) = blk m (A * B, 0) := by
  rw [blk_apply, blk_apply, blk_apply, Matrix.reindexLinearEquiv_mul, Matrix.fromBlocks_multiply]
  simp

theorem blk_charpoly {m : ℕ} (C : Matrix (Fin m) (Fin m) (Ql p)) :
    (blk m (C, 0)).charpoly = C.charpoly * Polynomial.X := by
  rw [blk_apply, Matrix.coe_reindexLinearEquiv, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero, Fintype.card_fin, pow_one]

theorem sep_X {m : ℕ} (C : Matrix (Fin m) (Fin m) (Ql p)) (hd : C.det ≠ 0) (hs : C.charpoly.Separable) :
    (C.charpoly * Polynomial.X).Separable := by
  refine hs.mul Polynomial.separable_X ?_
  refine ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 fun hX => hd ?_).symm
  rw [Polynomial.X_dvd_iff] at hX
  rw [Matrix.det_eq_sign_charpoly_coeff, hX, mul_zero]

end

section

theorem skSymOf (h : PhiModuleTheory.N.SymmetricSkewProductInseparable) : SkSym := by
  intro p _ F m r c χ X hm hC hM hXs hdet hP y z hy hz hty htz
  exact h (Ql p) m X (rA r y) (rA r z) hm hXs hdet (skew_of hC hM hP hy hty) (skew_of hC hM hP hz htz)

theorem skAltOf (h : PhiModuleTheory.N.AlternatingSkewProductSeparable) : SkAlt := by
  intro p _ F m r c χ X ψ hm hC hM hI hXa hdet hP hψ hψc
  obtain ⟨A, B, hA, hB, hdAB, hsep⟩ := h (Ql p) m X hXa hdet
  have hPs : IsPairingWithMultiplier F (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) c χ 1 := by
    intro g hg
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, hψc g hg]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) (Ql p)).det ≠ 0 := by simp
  have h0 : (0 : Matrix (Fin 1) (Fin 1) (Ql p))ᵀ * 1 = -(1 * 0) := by simp
  constructor
  · intro hV
    obtain ⟨y, hy, ey⟩ := burnside_exists_groupRing_preimage_matrix (by omega) hM hI A
    obtain ⟨z, hz, ez⟩ := burnside_exists_groupRing_preimage_matrix (by omega) hM hI B
    apply hV (sk c χ y) (sk c χ z) (sk_supp hC hy) (sk_supp hC hz) (sk_skew hC hy) (sk_skew hC hz)
    rw [rA_sk_eq_of_skew hC hM hP hdet hy hA ey, rA_sk_eq_of_skew hC hM hP hdet hz hB ez]
    exact hsep
  · intro hV
    obtain ⟨y, hy, ey, ey'⟩ := burnside_density_pair hm hM hI hψ A
    obtain ⟨z, hz, ez, ez'⟩ := burnside_density_pair hm hM hI hψ B
    apply hV (sk c χ y) (sk c χ z) (sk_supp hC hy) (sk_supp hC hz) (sk_skew hC hy) (sk_skew hC hz)
    rw [groupRingRep_directSum, groupRingRep_directSum, rA_sk_eq_of_skew hC hM hP hdet hy hA ey, rA_sk_eq_of_skew hC hM hP hdet hz hB ez,
      rA_sk_eq_of_skew hC hψ hPs h1 hy h0 ey', rA_sk_eq_of_skew hC hψ hPs h1 hz h0 ez', blk_mul, blk_charpoly]
    exact sep_X _ hdAB hsep

end
end RegularReciprocity.GroupRingAntiInvolution
end
end
section
set_option linter.unusedVariables false
namespace RegularReciprocity.GroupRingAntiInvolution

theorem skSym (h : PhiModuleTheory.N.SymmetricSkewProductInseparable) : SignApproximation.SkSym := skSymOf h

theorem skAlt (h : PhiModuleTheory.N.AlternatingSkewProductSeparable) : SignApproximation.SkAlt := skAltOf h

theorem skSym_closed : SignApproximation.SkSym := skSym PhiModuleTheory.N.symmetricSkewProductInseparable_holds

theorem skAlt_closed : SignApproximation.SkAlt := skAlt PhiModuleTheory.N.alternatingSkewProductSeparable_holds

end RegularReciprocity.GroupRingAntiInvolution

end
section
open scoped Matrix Classical Polynomial
open Polynomial
set_option linter.unusedVariables false
noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit

def chi (p n : ℕ) [Fact p.Prime] (g : DworkFamily.St.AbsGaloisRat) : (Ql p)ˣ :=
  if h : DworkFamily.St.eps p g = 0 then 1 else (Units.mk0 _ h)⁻¹ ^ (n - 1)

section
variable {p : ℕ} [Fact p.Prime]

theorem chi_val {n : ℕ} {g : DworkFamily.St.AbsGaloisRat} (h : DworkFamily.St.eps p g ≠ 0) : (chi p n g : Ql p) = (DworkFamily.St.eps p g)⁻¹ ^ (n - 1) := by
  simp [chi, h]

def CyclotomicCharMultiplicative (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ a b : DworkFamily.St.AbsGaloisRat, DworkFamily.St.eps p (a * b) = DworkFamily.St.eps p a * DworkFamily.St.eps p b ∧ DworkFamily.St.eps p a ≠ 0) ∧ Continuous (DworkFamily.St.eps p)

theorem cyclotomicCharMultiplicative₂ (B : Basic) : CyclotomicCharMultiplicative p := ⟨(B.ab.2 p).2.2.2.1, (B.ab.2 p).2.2.2.2.1⟩

theorem eps_one (h : CyclotomicCharMultiplicative p) : DworkFamily.St.eps p 1 = 1 := by
  have e := (h.1 1 1).1
  rw [mul_one] at e
  have h0 := (h.1 1 1).2
  have : DworkFamily.St.eps p 1 * (DworkFamily.St.eps p 1 - 1) = 0 := by linear_combination -e
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 h0
  · exact sub_eq_zero.1 h1

theorem eps_inv (h : CyclotomicCharMultiplicative p) (g : DworkFamily.St.AbsGaloisRat) : DworkFamily.St.eps p g⁻¹ = (DworkFamily.St.eps p g)⁻¹ := by
  have e := (h.1 g⁻¹ g).1
  rw [inv_mul_cancel, eps_one h] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem chi_mul {n : ℕ} (h : CyclotomicCharMultiplicative p) (a b : DworkFamily.St.AbsGaloisRat) : chi p n (a * b) = chi p n a * chi p n b := by
  ext
  rw [Units.val_mul, chi_val (h.1 _ b).2, chi_val (h.1 a b).2, chi_val (h.1 b a).2, (h.1 a b).1, mul_inv, mul_pow]

theorem chi_cont {n : ℕ} (h : CyclotomicCharMultiplicative p) : Continuous fun g => (chi p n g : Ql p) := by
  have e : (fun g => (chi p n g : Ql p)) = fun g => (DworkFamily.St.eps p g)⁻¹ ^ (n - 1) := by
    funext g; exact chi_val (h.1 g g).2
  rw [e]
  exact (h.2.inv₀ fun g => (h.1 g g).2).pow _

theorem isRep_chRep_of_cyclotomicCharMultiplicative {n : ℕ} (h : CyclotomicCharMultiplicative p) (F : Fld) : DworkFamily.St.IsRep F (chRep (chi p n)) := by
  refine ⟨fun a _ b _ => ?_, ?_⟩
  · simp only [chRep, chi_mul h, map_mul]
  · have e : (fun g => (chRep (chi p n) g).val) = fun g => Matrix.diagonal fun _ : Fin 1 => (chi p n g : Ql p) := by
      funext g; rfl
    rw [e]
    exact (Continuous.matrix_diagonal (continuous_pi fun _ => chi_cont h)).continuousOn

theorem nz {n : ℕ} (ι : Ql p ≃+* ℂ) (M : GL (Fin n) (Ql p)) (s : Multiset ℂ)
    (h : M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom) : (0 : ℂ) ∉ s := by
  intro h0
  have hd : X ∣ (s.map fun z => X - C z).prod := by
    have := Multiset.dvd_prod (Multiset.mem_map_of_mem (fun z => X - C z) h0)
    rwa [C_0, sub_zero] at this
  have c0 : M.val.charpoly.coeff 0 = 0 := by
    rw [h, coeff_map, X_dvd_iff.1 hd, map_zero]
  have hu : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
  apply hu.ne_zero
  rw [Matrix.det_eq_sign_charpoly_coeff, c0, mul_zero]

theorem key (n : ℕ) (hn : 1 ≤ n) (q : ℕ) (hq : 0 < q) (S : Multiset ℂ) :
    (q : ℂ) ^ (n - 1) * ((S.map fun z => (Real.sqrt q : ℂ) ^ ((n : ℤ) - 1) * z).map (· ^ (-1 : ℤ))).sum =
      (((S.map fun z => (1 : ℂ) * z⁻¹).map fun z => (Real.sqrt q : ℂ) ^ ((n : ℤ) - 1) * z).map (· ^ (1 : ℤ))).sum := by
  rw [← Multiset.sum_map_mul_left]
  simp only [Multiset.map_map, Function.comp_def]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  have e : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [e, zpow_natCast]
  have hs : ((Real.sqrt q : ℂ)) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have h0 : (Real.sqrt q : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast hq
  have hq' : (q : ℂ) ^ (n - 1) = (Real.sqrt q : ℂ) ^ (n - 1) * (Real.sqrt q : ℂ) ^ (n - 1) := by
    rw [← hs, ← pow_mul, ← pow_add]; ring_nf
  rw [hq', zpow_neg_one, zpow_one, mul_inv, one_mul]
  have ha : (Real.sqrt q : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ h0
  field_simp
end
end RegularReciprocity.SkewFormLimit
end
end
section
open scoped Matrix Classical Polynomial
open Polynomial
set_option linter.unusedVariables false
noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit

theorem map_X_sub_C_mul (S : Multiset ℂ) (b : ℂ) :
    (S.map fun z => X - C (b * z)) = (S.map fun z => b * z).map fun z => X - C z := by
  rw [Multiset.map_map]; rfl

theorem rho_inv {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : DworkFamily.St.Rep p n} (hrep : DworkFamily.St.IsRep F ρ) {f : DworkFamily.St.AbsGaloisRat}
    (hf : f ∈ DworkFamily.St.Gal F) : ρ f = (ρ f⁻¹)⁻¹ := by
  have h1 : ρ 1 = 1 := by
    have := hrep.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact mul_left_cancel (a := ρ 1) (by rw [mul_one]; exact this.symm)
  have h2 := hrep.1 f⁻¹ (inv_mem hf) f hf
  rw [inv_mul_cancel, h1] at h2
  exact eq_inv_of_mul_eq_one_right h2.symm

theorem frobEq (B : Basic) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {F : Fld} (hF : IsFiniteOverRat F)
    {W : World} {A : W.I F} (ι : Ql p ≃+* ℂ) (ρ τ : DworkFamily.St.Rep p n) (c : DworkFamily.St.AbsGaloisRat) (hc : St.IsComplexConjugationElement c)
    (hci : c⁻¹ = c) (hmv : Moves c F F) (hrep : DworkFamily.St.IsRep F ρ)
    (polarization_condition : World.IsConjugateSelfDualTwist A 1) (hmt : World.FrobeniusSatakeMatch ι A ((n : ℤ) - 1) ρ)
    (hτ : ∀ g ∈ DworkFamily.St.Gal F, trc τ g = trc ρ g⁻¹)
    (htw : ∀ g, trc (twRep (chi p n) τ) g = chi p n g * trc τ g) :
    AEv fun P => ∀ f, DworkFamily.St.IsFrob F P f → trc (conjugateRep c ρ) f⁻¹ = trc (twRep (chi p n) τ) f⁻¹ := by
  obtain ⟨B1, h1⟩ := hmt
  obtain ⟨B2, h2⟩ := polarization_condition c hc
  obtain ⟨B3, h3⟩ := ((B.frob F hF).2.2 _ ⟨B1, h1⟩).2
  refine ⟨B1 ∪ B2 ∪ B3 ∪ {p}, fun P hP hoff f hf => ?_⟩
  have off : ∀ B' : Finset ℕ, B' ⊆ B1 ∪ B2 ∪ B3 ∪ {p} → DworkFamily.St.Off B' P := fun B' hB q hq => hoff q (hB hq)
  have fr := (B.frob F hF).1 P hP
  have mv := fr.2.2.2.2.2.1 c F hmv
  have hpP : (p : Zb) ∉ P := off {p} (fun x hx => by simp_all) p (by simp) Fact.out
  have he : DworkFamily.St.eps p f = (DworkFamily.St.qN F P : Ql p) := (fr.2.2.2.2.2.2 p hpP).1 f hf
  have hq : 0 < DworkFamily.St.qN F P := by rw [fr.2.1]; exact pow_pos (by linarith [fr.1]) _
  have m1 := h1 P hP (off B1 (fun x hx => by simp [hx])) f hf
  have m3 := h3 P hP (off B3 (fun x hx => by simp [hx])) c (c * f * c⁻¹) (mv.2.2.2.1 f hf)
  have p2 := h2 P hP (off B2 (fun x hx => by simp [hx])) f hf
  simp only [Pi.one_apply, Units.val_one] at p2
  rw [p2, mv.2.1, map_X_sub_C_mul] at m3
  rw [map_X_sub_C_mul] at m1
  have t1 := ((B.ms.2.2 p n ι (ρ f⁻¹) _ (nz ι _ _ m1)).2 m1).2 (-1)
  have t3 := ((B.ms.2.2 p n ι (ρ (c * f * c⁻¹)⁻¹) _ (nz ι _ _ m3)).2 m3).2 1
  rw [zpow_one] at t3
  have e1 : c⁻¹ * f⁻¹ * c = (c * f * c⁻¹)⁻¹ := by
    rw [show (c * f * c⁻¹)⁻¹ = c * f⁻¹ * c⁻¹ by group, hci]
  have hfi : DworkFamily.St.eps p f⁻¹ ≠ 0 := ((cyclotomicCharMultiplicative₂ B).1 f⁻¹ f).2
  apply ι.injective
  rw [htw, hτ f⁻¹ (inv_mem hf.1), inv_inv, map_mul, chi_val hfi, eps_inv (cyclotomicCharMultiplicative₂ B), inv_inv, he]
  show ι (ρ (c⁻¹ * f⁻¹ * c)).val.trace = _
  rw [e1, t3, map_pow, map_natCast]
  have e4 : trc ρ f = ((ρ f⁻¹) ^ (-1 : ℤ)).val.trace := by
    rw [zpow_neg_one, ← rho_inv hrep hf.1]; rfl
  rw [e4, t1]
  exact (key n hn _ hq _).symm

end RegularReciprocity.SkewFormLimit
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit

theorem exX0 (B : Basic) : SignApproximation.ExX := by
  intro p _ F ι π n ρ hH c hc
  obtain ⟨hNC, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; exact ⟨1, fun g _ => Subsingleton.elim _ _⟩
  have hF : IsFiniteOverRat F := by obtain ⟨hN, -⟩ := id hNC; infer_instance
  have hcc := (B.cm.2.1 c hc).1
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have cmk := B.cm.2.2.2.2 F hF
  have hmv : Moves c F F := ((cmk.2.2.2 (cmk.2.2.1.1 hNC).1).2 c hc).1
  have eo : CyclotomicCharMultiplicative p := cyclotomicCharMultiplicative₂ B
  obtain ⟨⟨τ, hτ⟩, hd⟩ := (B.ops p n F ρ hF hrep).2.1
  obtain ⟨hτr, hτt, -⟩ := hd τ hτ
  have tw := (B.ops p n F τ hF hτr).2.2.1 (chi p n) (isRep_chRep_of_cyclotomicCharMultiplicative eo F)
  have mvc := (B.ops p n F ρ hF hrep).2.2.2.1 c F hmv
  have hdense : ∀ g ∈ DworkFamily.St.Gal F, trc (conjugateRep c ρ) g = trc (twRep (chi p n) τ) g := by
    refine B.dense p F _ _ hF ?_ ?_ (frobEq B hn hF ι ρ τ c hc hci hmv hrep polarization_condition hmt hτt tw.2.2.1)
    · exact ((continuous_id (X := Matrix (Fin n) (Fin n) (Ql p))).matrix_trace).comp_continuousOn mvc.1.2
    · exact ((continuous_id (X := Matrix (Fin n) (Fin n) (Ql p))).matrix_trace).comp_continuousOn tw.1.2
  obtain ⟨X, hX⟩ := (B.bn p n F (conjugateRep c ρ) hF mvc.1).2.1 _ tw.1 (mvc.2.1 hI) hdense
  refine ⟨X, fun g hg => ?_⟩
  have e2 : (twRep (chi p n) τ g).val * X.val = X.val * (ρ (c * g * c)).val := by
    rw [hX g hg, Units.val_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    show X.val * (ρ (c⁻¹ * g * c)).val = _
    rw [hci]
  have e3 : (twRep (chi p n) τ g).val = (chi p n g : Ql p) • (ρ g)⁻¹.valᵀ := by
    show ((Matrix.GeneralLinearGroup.scalar (Fin n) (chi p n g)) * τ g).val = _
    rw [Units.val_mul, hτ g hg, Matrix.smul_eq_diagonal_mul]
    rfl
  rw [Matrix.mul_assoc, ← e2, e3, ← chi_val (eo.1 g g).2, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.one_mul]

end RegularReciprocity.SkewFormLimit
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit

def TrPowQ : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (Ql p)) (k : ℕ),
  (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum

def hk {K : Type} (m : ℕ) (t : ℕ → K) : Matrix (Fin m) (Fin m) K := Matrix.of fun a b => t (a.val + b.val)

theorem hk_eq {K : Type} [Field K] {m : ℕ} (v : Fin m → K) :
    hk m (fun k => ∑ i, v i ^ k) = (Matrix.vandermonde v)ᵀ * Matrix.vandermonde v := by
  ext a b
  simp [hk, Matrix.mul_apply, Matrix.vandermonde_apply, pow_add]

theorem det_hankel_powerSum_ne_zero_iff {K : Type} [Field K] {m : ℕ} (v : Fin m → K) :
    (hk m (fun k => ∑ i, v i ^ k)).det ≠ 0 ↔ Function.Injective v := by
  rw [hk_eq, Matrix.det_mul, Matrix.det_transpose, Ne, mul_self_eq_zero, ← Ne,
    Matrix.det_vandermonde_ne_zero_iff]

theorem enum {K : Type} [AddCommMonoid K] (s : Multiset K) {m : ℕ} (hs : Multiset.card s = m) :
    ∃ v : Fin m → K, (∀ f : K → K, (s.map f).sum = ∑ i, f (v i)) ∧ (s.Nodup ↔ Function.Injective v) := by
  have hl : s.toList.length = m := by rw [Multiset.length_toList, hs]
  refine ⟨s.toList.get ∘ finCongr hl.symm, fun f => ?_, ?_⟩
  · conv_lhs => rw [← Multiset.coe_toList s]
    rw [Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem s.toList f]
    exact ((finCongr hl.symm).sum_comp (fun i => f (s.toList.get i))).symm
  · rw [Equiv.injective_comp, ← List.nodup_iff_injective_get]
    conv_lhs => rw [← Multiset.coe_toList s]
    exact Multiset.coe_nodup

theorem sep_iff (hT : TrPowQ) {p : ℕ} [Fact p.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql p)) :
    A.charpoly.Separable ↔ (hk m (fun k => (A ^ k).trace)).det ≠ 0 := by
  have hc : Multiset.card A.charpoly.roots = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨v, hv, hn⟩ := enum A.charpoly.roots hc
  have e : (fun k => (A ^ k).trace) = fun k => ∑ i, v i ^ k := by
    funext k; rw [hT p m A k, hv]
  rw [e, det_hankel_powerSum_ne_zero_iff, ← hn, Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic A).ne_zero
    (IsAlgClosed.splits _)]

end RegularReciprocity.SkewFormLimit
end
end
section
open scoped Matrix Classical
open Filter
set_option linter.unusedVariables false
noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit
open RegularReciprocity.SignApproximation
section
variable {p : ℕ} [Fact p.Prime]

def cv (y z : DworkFamily.St.AbsGaloisRat →₀ Ql p) : DworkFamily.St.AbsGaloisRat →₀ Ql p :=
  y.sum fun a b => z.sum fun c d => Finsupp.single (a * c) (b * d)

def wp (y z : DworkFamily.St.AbsGaloisRat →₀ Ql p) : ℕ → (DworkFamily.St.AbsGaloisRat →₀ Ql p)
  | 0 => Finsupp.single 1 1
  | k + 1 => cv (wp y z k) (cv y z)

variable {m : ℕ}

theorem rA_zero_eq_zero (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) : rA r 0 = 0 := by
  unfold rA; exact Finsupp.sum_zero_index

theorem groupRingRep_add (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (y z : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    rA r (y + z) = rA r y + rA r z := by
  unfold rA; exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem rA_single_eq_smul (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (g : DworkFamily.St.AbsGaloisRat) (a : Ql p) :
    rA r (Finsupp.single g a) = a • r g := by
  unfold rA; exact Finsupp.sum_single_index (zero_smul _ _)

theorem groupRingRep_sum (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) {ι : Type} (s : Finset ι)
    (f : ι → DworkFamily.St.AbsGaloisRat →₀ Ql p) : rA r (∑ i ∈ s, f i) = ∑ i ∈ s, rA r (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [rA_zero_eq_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, groupRingRep_add, ih]

theorem rA_cv_eq_mul {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hr : IsMultiplicativeOnGalois F r)
    {y z : DworkFamily.St.AbsGaloisRat →₀ Ql p} (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F)
    (hz : (↑z.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) : rA r (cv y z) = rA r y * rA r z := by
  rw [show rA r y = ∑ a ∈ y.support, y a • r a from rfl, show rA r z = ∑ c ∈ z.support, z c • r c from rfl,
    Finset.sum_mul_sum]
  simp only [cv, Finsupp.sum, groupRingRep_sum, rA_single_eq_smul]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
  rw [hr.2 a (hy ha) c (hz hc), smul_mul_smul_comm]

theorem support_convolution_subset₂ {F : Fld} {y z : DworkFamily.St.AbsGaloisRat →₀ Ql p} (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F)
    (hz : (↑z.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) : (↑(cv y z).support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F := by
  intro g hg
  simp only [cv, Finsupp.sum, Finset.mem_coe] at hg
  obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
  obtain ⟨c, hc, h4⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h2)
  have e := Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
  subst e
  exact mul_mem (hy ha) (hz hc)

theorem wp_spec {F : Fld} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (hr : IsMultiplicativeOnGalois F r)
    {y z : DworkFamily.St.AbsGaloisRat →₀ Ql p} (hy : (↑y.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F)
    (hz : (↑z.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) (k : ℕ) :
    (↑(wp y z k).support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F ∧ rA r (wp y z k) = (rA r y * rA r z) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun g hg => ?_, ?_⟩
    · have e := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finset.mem_coe.1 hg))
      subst e; exact one_mem _
    · rw [wp, rA_single_eq_smul, one_smul, hr.1, pow_zero]
  | succ k ih =>
    refine ⟨support_convolution_subset₂ ih.1 (support_convolution_subset₂ hy hz), ?_⟩
    rw [wp, rA_cv_eq_mul hr ih.1 (support_convolution_subset₂ hy hz), rA_cv_eq_mul hr hy hz, ih.2, pow_succ]

theorem trace_groupRingRep (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)) (w : DworkFamily.St.AbsGaloisRat →₀ Ql p) :
    (rA r w).trace = ∑ g ∈ w.support, w g * (r g).trace := by
  rw [show rA r w = ∑ g ∈ w.support, w g • r g from rfl, Matrix.trace_sum]
  simp [Matrix.trace_smul]

theorem tend_tr {F : Fld} {rs : ℕ → DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)}
    {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p)} (h : TrLim F rs r) {w : DworkFamily.St.AbsGaloisRat →₀ Ql p}
    (hw : (↑w.support : Set DworkFamily.St.AbsGaloisRat) ⊆ DworkFamily.St.Gal F) :
    Tendsto (fun j => (rA (rs j) w).trace) atTop (nhds (rA r w).trace) := by
  simp only [trace_groupRingRep]
  exact tendsto_finsetSum _ fun g hg => (h g (hw hg)).const_mul _
end

theorem skLimQ (hT : TrPowQ) : SkLim := by
  intro p _ F m rs r c χ hc hrs hr hl hv y z hy hz ty tz hsep
  have h0 : ∀ j, (hk m fun k => (rA (rs j) (wp y z k)).trace).det = 0 := by
    intro j
    have := hv j y z hy hz ty tz
    rw [sep_iff hT, not_not] at this
    rw [← this]
    congr 2
    funext k
    rw [(wp_spec (hrs j) hy hz k).2]
  have hlim : Tendsto (fun j => hk m fun k => (rA (rs j) (wp y z k)).trace) atTop
      (nhds (hk m fun k => (rA r (wp y z k)).trace)) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [hk, Matrix.of_apply]
    exact tend_tr hl (wp_spec hr hy hz _).1
  have hd := (((continuous_id (X := Matrix (Fin m) (Fin m) (Ql p))).matrix_det).tendsto _).comp hlim
  have e0 : (hk m fun k => (rA r (wp y z k)).trace).det = 0 :=
    tendsto_nhds_unique hd (tendsto_const_nhds.congr fun j => (h0 j).symm)
  rw [sep_iff hT] at hsep
  apply hsep
  rw [← e0]
  congr 2
  funext k
  rw [(wp_spec hr hy hz k).2]

end RegularReciprocity.SkewFormLimit
end
end
section
open scoped Matrix Classical
open Filter
set_option linter.unusedVariables false
noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit
open RegularReciprocity.SignApproximation
section
variable {p : ℕ} [Fact p.Prime]

def lf {k : ℕ} (g : Fin k → DworkFamily.St.AbsGaloisRat) (w : DworkFamily.St.AbsGaloisRat →₀ Ql p) : MvPolynomial (Fin k) (Ql p) :=
  ∑ a, MvPolynomial.C (w (g a)) * MvPolynomial.X a

theorem eval_linearForm_eq_trace_groupRingRep {m : ℕ} (G0 : Finset DworkFamily.St.AbsGaloisRat) (s : DworkFamily.St.AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql p))
    (w : DworkFamily.St.AbsGaloisRat →₀ Ql p) (hw : w.support ⊆ G0) :
    MvPolynomial.eval (fun a => (s (G0.toList.get a)).trace) (lf G0.toList.get w) = (rA s w).trace := by
  rw [trace_groupRingRep, lf, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine (Fin.sum_univ_fun_getElem G0.toList (fun h => w h * (s h).trace)).trans
    ((Finset.sum_map_toList _ _).trans ?_)
  exact (Finset.sum_subset hw fun h _ hn => by rw [Finsupp.notMem_support_iff.1 hn, zero_mul]).symm
end

theorem skewLimit_of_trace_power (hT : TrPowQ) : SkLimF := by
  intro p _ F d J rs r c χ hc hrs hr hfam hv y z hy hz ty tz hsep
  obtain ⟨G0, hG0⟩ : ∃ G0 : Finset DworkFamily.St.AbsGaloisRat, G0 = (Finset.range (2 * d)).biUnion fun k => (wp y z k).support :=
    ⟨_, rfl⟩
  have hG : ∀ h ∈ G0, h ∈ DworkFamily.St.Gal F := by
    rw [hG0]
    intro h hm
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hm
    exact (wp_spec hr hy hz k).1 hk
  have hgF : ∀ a, G0.toList.get a ∈ DworkFamily.St.Gal F := fun a => hG _ (Finset.mem_toList.1 (List.get_mem _ _))
  have hsub : ∀ a b : Fin d, (wp y z (a.val + b.val)).support ⊆ G0 := fun a b => by
    rw [hG0]
    exact Finset.subset_biUnion_of_mem (fun k => (wp y z k).support)
      (Finset.mem_range.2 (by have := a.2; have := b.2; omega))
  let Q : MvPolynomial (Fin G0.toList.length) (Ql p) :=
    (Matrix.of fun a b : Fin d => lf G0.toList.get (wp y z (a.val + b.val))).det
  have hQ : ∀ s : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p), IsMultiplicativeOnGalois F s →
      MvPolynomial.eval (fun a => (s (G0.toList.get a)).trace) Q = (hk d fun k => ((rA s y * rA s z) ^ k).trace).det := by
    intro s hs
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hk]
    rw [eval_linearForm_eq_trace_groupRingRep G0 s _ (hsub a b), (wp_spec hs hy hz _).2]
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ e, ‖Q.coeff e‖ ≤ K := by
    refine ⟨∑ e ∈ Q.support, ‖Q.coeff e‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun e => ?_⟩
    by_cases he : e ∈ Q.support
    · exact Finset.single_le_sum (f := fun e => ‖Q.coeff e‖) (fun _ _ => norm_nonneg _) he
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 he, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨lam, hl0, hl1⟩ := NormedField.exists_norm_lt (Ql p) (show (0 : ℝ) < (K + 1)⁻¹ by positivity)
  have hcf : ∀ e, ‖(MvPolynomial.C lam * Q).coeff e‖ ≤ 1 := by
    intro e
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, norm_mul]
    calc ‖lam‖ * ‖Q.coeff e‖ ≤ (K + 1)⁻¹ * (K + 1) :=
          mul_le_mul hl1.le (by linarith [hK e]) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hb : ∀ m : ℕ, ‖MvPolynomial.eval (fun a => (r (G0.toList.get a)).trace) (MvPolynomial.C lam * Q)‖ ≤
      ((p : ℝ)⁻¹) ^ m := by
    intro m
    refine hfam.2.2 m _ G0.toList.get _ hgF hcf fun i => ?_
    rw [map_mul, MvPolynomial.eval_C, hQ _ (hrs m i)]
    have := hv m i y z hy hz ty tz
    rw [sep_iff hT, not_not] at this
    rw [this, mul_zero]
  have h0 : MvPolynomial.eval (fun a => (r (G0.toList.get a)).trace) (MvPolynomial.C lam * Q) = 0 := by
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1
    exact norm_le_zero_iff.1 (ge_of_tendsto' ht hb)
  rw [map_mul, MvPolynomial.eval_C, hQ r hr] at h0
  rw [sep_iff hT] at hsep
  exact hsep ((mul_eq_zero.1 h0).resolve_left (norm_pos_iff.1 hl0))

end RegularReciprocity.SkewFormLimit
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
namespace RegularReciprocity.SkewFormLimit

theorem trPowQ : TrPowQ := fun _ _ _ A k => DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots A k

theorem skLimF : SignApproximation.SkLimF := skewLimit_of_trace_power trPowQ

theorem skLim : SignApproximation.SkLim := skLimQ trPowQ

theorem exX (B : Basic) : SignApproximation.ExX := exX0 B

end RegularReciprocity.SkewFormLimit

end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

theorem latP : ExistsStableLattice₂ := fun l n _ k R h => UnitarySimilitudeShimura.IdempotentLifting₂.lat h

theorem limP : LimP := fun l _ H Λ a J _ t b D P hD hc ht h hP E' _ hE => UnitarySimilitudeShimura.IdempotentLifting₂.limit a t b P hD hc ht h hP E' hE

theorem trInt {p n : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hr : DworkFamily.St.IsRep F ρ) :
    ∀ g ∈ DworkFamily.St.Gal F, ‖(ρ g).val.trace‖ ≤ 1 := tr_int latP hr

theorem trFamConst {p n : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hr : DworkFamily.St.IsRep F ρ) :
    TrFam F (fun _ => Unit) (fun _ _ g => (ρ g).val) (fun g => (ρ g).val) := trFam_const latP hr

theorem iLs (hSD : SplitDense) : ILs := iLs_of RegularReciprocity.basic latP hSD

theorem innerG_open (hA : IAs) (hSD : SplitDense) : InnerG :=
  innerG_of hA RegularReciprocity.AutomorphicGaloisRepresentations.oG (RegularReciprocity.SkewFormLimit.exX RegularReciprocity.basic) (iLs hSD) latP

theorem congIn_open (hA : IAs) (hSD : SplitDense) : CongIn := congIn_of (innerG_open hA hSD)

theorem congIn_fam (hF : IhFam) (hL : RegularReciprocity.HeckeFamilyApproximation.LatticeCongruenceContinuous) (hSD : SplitDense) : CongIn :=
  congIn_open (iAs_of_fam hF hL) hSD

theorem heckeEigenvalueFormula₂ : HeckeEigenvalueFormula := fun p _ ι L _ _ m π h S b hb P hP hS hc k hk => RegularReciprocity.HeckeEigenvalueInterpolation.satI_esymm_at_split_place h hb P hP hS hc k hk

theorem ihFam_ev (hE : IhEv) (hF : RegularReciprocity.HeckeEigenvalueInterpolation.DefiniteGroupHeckeFamily) (hT : RegularReciprocity.HeckeEigenvalueInterpolation.ToW) : IhFam :=
  ihFam_of (innerHeckeFamily_of hE hF hT heckeEigenvalueFormula₂) RegularReciprocity.HeckeFamilyApproximation.newtonPowerSumIntegral_holds

theorem congIn_ev (hE : IhEv) (hF : RegularReciprocity.HeckeEigenvalueInterpolation.DefiniteGroupHeckeFamily) (hT : RegularReciprocity.HeckeEigenvalueInterpolation.ToW) (hL : RegularReciprocity.HeckeFamilyApproximation.LatticeCongruenceContinuous) (hSD : SplitDense) :
    CongIn :=
  congIn_fam (ihFam_ev hE hF hT) hL hSD

theorem congIn_evN (hN : IhEvN) (hSp : RegularReciprocity.HeckeEigenvalueInterpolation.SplitP) (hF : RegularReciprocity.HeckeEigenvalueInterpolation.DefiniteGroupHeckeFamily) (hT : RegularReciprocity.HeckeEigenvalueInterpolation.ToW)
    (hL : RegularReciprocity.HeckeFamilyApproximation.LatticeCongruenceContinuous) (hSD : SplitDense) : CongIn :=
  congIn_ev (ihEv_of hN hSp) hF hT hL hSD

theorem exC : RankOneCuspIsHecke := fun k _ _ P => UnitaryTraceFormula.AttachedGaloisRepresentation.ex_char P
theorem satC : HeckeCharacterSatake := fun k _ _ χ v s => UnitaryTraceFormula.AttachedGaloisRepresentation.satake_character_eq_singleton s
theorem cardS : SatakeCardEqRank := fun k _ N P v hN s => by
  have h := UnitaryTraceFormula.TwistedDistributionEigensystem.card_sat ({AutomorphicTensorProduct.cf P hN} : AutomorphicTensorProduct.Isob k) v (fun π m => by rw [Multiset.mem_singleton.1 m]; exact s)
  simpa [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.rank] using h
theorem sphAll : SphAll := fun k _ N P => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P
theorem splitInf : SplitInf := fun k _ _ => UnitaryTraceComparison.Gl.split_inf k
theorem boxA : EvenRankTransferForm := evenRankTransferForm_of UnitaryTraceFormula.Top.ev2 UnitaryTraceFormula.mU2 UnitaryTraceFormula.eXC HeckeEigenvalueInterpolation.wgA HeckeEigenvalueInterpolation.exDf HeckeEigenvalueInterpolation.finOv cardS satC exC sphAll splitInf
theorem kapP : ExistsHeckeCharacterTypeZeroNegOne := fun L _ _ μ hμ => ⟨UnitaryTraceFormula.AttachedGaloisRepresentation.kap μ, UnitaryTraceFormula.AttachedGaloisRepresentation.hasInfinityType_kappa hμ, fun v => UnitaryTraceFormula.AttachedGaloisRepresentation.kap_unif μ v⟩
theorem chiTy : CohomologicalCharacterType := fun L _ _ χ wa h => ⟨_, _, UnitaryTraceFormula.AttachedGaloisRepresentation.hasInfinityType_of_weight h.2.2⟩
theorem sphIff : SphIff := fun k _ _ χ v s => (UnitaryTraceFormula.AttachedGaloisRepresentation.sph_iff χ v).1 s
theorem heckeGaloisCharacter_holds : HeckeGaloisCharacter := galCh_of UnitaryTraceFormula.galoisAlgebraicCharacter_holds sphAll sphIff HeckeEigenvalueInterpolation.finOv
theorem splitDense : SplitDense := SignApproximation.splitDense_of RegularReciprocity.basic RegularReciprocity.SplitDegreeOnePrimes.splitDeg1
theorem chrG_loc (hL : LocPol) : PolarisedCharacterGaloisData :=
  polarisedCharacterGaloisData_of heckeGaloisCharacter_holds kapP chiTy qvE hL (complexConjugationFrobenius_of RegularReciprocity.basic (conjugationMovesPlace_of RegularReciprocity.basic RegularAlgebraicWeight.underC)) (epsF RegularReciprocity.basic) RegularReciprocity.basic splitDense
    HeckeEigenvalueInterpolation.splitP
theorem ihEvN_loc (hL : LocPol) : IhEvN := ihEvN_of (chrG_loc hL) boxA HeckeEigenvalueInterpolation.splitP
theorem congIn_loc (hL : LocPol) : CongIn :=
  congIn_evN (ihEvN_loc hL) HeckeEigenvalueInterpolation.splitP HeckeEigenvalueInterpolation.definiteGroupHeckeFamily_holds HeckeEigenvalueInterpolation.toW RegularReciprocity.HeckeFamilyApproximation.ohLat splitDense

theorem lCh : LCh := by
  intro L _ _ N P w hN hc hs s1 s2 s3
  have h : UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
  have hs' := UnitaryTraceFormula.ConjugatePlaceRepresentation.ex_cL (E := L) h rfl
  have s' : ((P.cj (NumberField.IsCMField.complexConj L).toRingEquiv).loc (UnitaryLift.cP w)).Sph := by rw [hc]; exact s3
  have e1 := BaseChangeAndInduction.satake_conj_of_isSplitCompletionIso BaseChangeAndInduction.Main.glob P hN (σ := (NumberField.IsCMField.complexConj L).toRingEquiv) hs' s1 s'
  rw [hc] at e1
  rw [← e1, BaseChangeAndInduction.sat_dual BaseChangeAndInduction.Main.glob P hN s2 s3]

theorem unifC : ConjugateUniformiserUnit := by
  intro L _ _ w
  refine ⟨(SymplecticTransfer.unif (UnitaryLift.cP w))⁻¹ * Units.map (UnitaryLift.cL (rfl : UnitaryLift.cP w = UnitaryLift.cP w)).toMonoidHom (SymplecticTransfer.unif w), ?_, by
    rw [mul_inv_cancel_left]⟩
  rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, Units.coe_map]
  simp only [MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  rw [UnitaryLift.norm_cL, SymplecticTransfer.norm_unif, UnitaryLift.residueCard_conjPlace₅, inv_inv]
  exact mul_inv_cancel₀ (SymplecticTransfer.residueCard_pos₃ w).ne'

theorem locPol : LocPol := locPol_of lCh unifC sphAll sphIff satC
theorem ihEvN : IhEvN := ihEvN_loc locPol
theorem congIn : CongIn := congIn_loc locPol

end RegularReciprocity.LatticeLimitTrace
end

end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignNoAlternatingForm

theorem blF'_closed : BaseChangeSphericalAtInertPlaces := baseChangeSphericalAtInertPlaces_of_laws RegularReciprocity.basic RegularReciprocity.w0Laws RegularReciprocity.w0Calc UnitaryTraceFormula.qF UnitaryTraceFormula.pLC

end RegularReciprocity.SignNoAlternatingForm

namespace RegularReciprocity.LocalGlobal₂
theorem sgnCOf_i (hOA : HeckeFamilyApproximation.InertUnramifiedApproximation) (hS1 : SignApproximation.SplitDeg1) (hIn : LatticeLimitTrace.CongIn) : SgnCOf :=
  SignNoAlternatingForm.sgnCOf_steps' RegularReciprocity.basic RegularReciprocity.GroupRingAntiInvolution.skSym_closed RegularReciprocity.GroupRingAntiInvolution.skAlt_closed RegularReciprocity.SkewFormLimit.skLimF (RegularReciprocity.SkewFormLimit.exX RegularReciprocity.basic)
    SignNoAlternatingForm.blF'_closed (SignNoAlternatingForm.congNF_ofE' (SignNoAlternatingForm.congOutE_ofS' hOA RegularReciprocity.AutomorphicGaloisRepresentations.oG
      (SignApproximation.oLs_of RegularReciprocity.basic RegularReciprocity.LatticeLimitTrace.latP (SignApproximation.splitDense_of RegularReciprocity.basic hS1))) hIn)
end RegularReciprocity.LocalGlobal₂
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LocalGlobal₂

theorem sgnCOf_final : SgnCOf := sgnCOf_i (HeckeFamilyApproximation.inertUnramifiedApproximation_of_heckeEigenvalueFamily HeckeEigenvalueInterpolation.heckeEigenvalueFamily_holds) SplitDegreeOnePrimes.splitDeg1 LatticeLimitTrace.congIn

end RegularReciprocity.LocalGlobal₂
end

end
section
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem sgnC (i : GaloisRepresentationIrreducible) : LocalGlobal₂.ConjugateSelfDualPairingSymmetric := LocalGlobal₂.sgnCOf_final i
theorem odd {k : Kind} (i : GaloisRepresentationIrreducible) (l4 : FontaineMazurIrreducible k) : OddSign k ∧ OddTwo k ∧ LocalGlobal₂.OddCases k :=
  ⟨(oddSign (sgnC i) l4).1, oddTwo l4, (oddSign (sgnC i) l4).2⟩
end RegularReciprocity.ReciprocityAssembly₂
end
