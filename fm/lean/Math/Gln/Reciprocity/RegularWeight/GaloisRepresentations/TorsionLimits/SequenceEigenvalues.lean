import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.IntegralPointOverWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.SemisimpleRanks
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ComplexConjSequenceEigenvalues

theorem complexConj_apply_mem_of_isCMField {L : Fld} [NumberField L] [IsCMField L] {c : G} {φ : Qb →+* ℂ}
    (hφ : ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)) (x : Qb) (hx : x ∈ L) : c x ∈ L := by
  have e1 := IsCMField.complexEmbedding_complexConj L (φ.comp L.val.toRingHom) ⟨x, hx⟩
  have e : c x = ((IsCMField.complexConj L ⟨x, hx⟩ : L) : Qb) := φ.injective (by
    rw [hφ]; exact e1.symm)
  rw [e]; exact SetLike.coe_mem _

theorem complexConj_mul_self₂ {c : G} {φ : Qb →+* ℂ} (hφ : ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)) : c * c = 1 :=
  AlgEquiv.ext fun z => φ.injective (by
    show φ (c (c z)) = φ z
    rw [hφ, hφ, Complex.conj_conj])

theorem complexConj_normalizes_gal {L : Fld} [NumberField L] [IsCMField L] {c g : G} (hc : AutomorphicRepresentationsGL.IsCx c) (hg : g ∈ Gal L) :
    c * g * c⁻¹ ∈ Gal L := by
  obtain ⟨φ, hφ⟩ := hc
  have ci : c⁻¹ = c := (eq_inv_of_mul_eq_one_right (complexConj_mul_self₂ hφ)).symm
  rw [ci]
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  show c (g (c x)) = x
  rw [CharactersWithLocalConditions.mem_Gal.1 hg _ (complexConj_apply_mem_of_isCMField hφ x hx)]
  show (c * c) x = x
  rw [complexConj_mul_self₂ hφ]; rfl

variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (Pl L)} {N : ℕ}
  {r : (ℕ → G) → GL (Fin N) (Ql l)}

theorem seq_one (h : IsInternalSequenceRep L U S r) : r 1 = 1 := by
  have e := h.mul 1 1 (fun n => one_mem _) (fun n => one_mem _)
  rw [mul_one] at e
  exact mul_eq_left.1 e.symm

theorem seq_inv (h : IsInternalSequenceRep L U S r) (a : ℕ → G) (ha : ∀ n, a n ∈ Gal L) : r a⁻¹ = (r a)⁻¹ := by
  have e := h.mul a a⁻¹ ha (fun n => by simpa using inv_mem (ha n))
  rw [mul_inv_cancel, seq_one h] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem seq_int (h : IsInternalSequenceRep L U S r) (b : ℕ → G) (hb : ∀ n, b n ∈ Gal L) (i j : Fin N) : (r b).val i j ∈ Ol l := by
  obtain ⟨E, -, hE⟩ := h.fin
  have e := hE b hb i j
  rw [LocalLiftingRing.OE, Subring.mem_inf] at e
  exact e.2

theorem seq_eig (h : IsInternalSequenceRep L U S r) (a : ℕ → G) (ha : ∀ n, a n ∈ Gal L) : ∀ x ∈ eig (r a).val, ‖x‖ = 1 := by
  refine IntegralUnitEigenvalueNormOne.eig_one _ (seq_int h a ha) ?_
  rw [← seq_inv h a ha]
  exact seq_int h _ (fun n => by simpa using inv_mem (ha n))

end ComplexConjSequenceEigenvalues
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality

theorem frobeniusEigenvaluesNormOne_of_pigeonhole : ResidualPigeonholeDefs.FrobeniusEigenvaluesNormOne := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 w φ hw
  have hφ : ∀ n, φ n ∈ Gal L := fun n => by
    obtain ⟨P, -, hP⟩ := (hw n).2
    exact hP.1
  have h1 : ∀ n, (φ n)⁻¹ ∈ Gal L := fun n => inv_mem (hφ n)
  have h2 : ∀ n, 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := fun n => ComplexConjSequenceEigenvalues.complexConj_normalizes_gal h𝒢.base.2.2.2 (h1 n)
  exact ⟨IntegralUnitEigenvalueNormOne.lim_norm U _ _ (h𝒢.chU _ h1), ComplexConjSequenceEigenvalues.seq_eig h𝒢.seq _ h1, ComplexConjSequenceEigenvalues.seq_eig h𝒢.seq _ h2⟩

end Classicality

end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwistChoiceDefs
open T UnitTorsionStatements SatakeSubmultiset ResidualPigeonholeDefs
def TwChoice : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (d : ℕ → Pl L → ℕ) (w : ℕ → Pl L) (φ : ℕ → G),
  (∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n)) →
  ∃ ζ : Ql l, ζ ^ 𝒢.l₂ = 1 ∧ ζ ≠ 1 ∧ ∀ e : ℕ, ∃ (w' : ℕ → Pl L) (φ' : ℕ → G) (i' : ∀ n, F.𝒬₂.I n) (γ : ℕ → Lˣ),
    (∀ n, w' n ∈ 𝒢.W n ∧ FrAt (w' n) (φ' n) ∧ F.ix₂ n (i' n) = (w' n, Rank.r, true)) ∧
    (∀ n, IsPrincipalWithDivisor (modulusPlaces 𝒢) (d n) 1 (Finsupp.single (w' n) 1 - Finsupp.single (w n) 1) (γ n)) ∧
    ‖(𝒢.χU (fun n => (φ' n)⁻¹) : Ql l) - 𝒢.χU (fun n => (φ n)⁻¹)‖ < 1 ∧
    (∀ a b, ‖(𝒢.ρ fun n => (φ' n)⁻¹).val a b - (𝒢.ρ fun n => (φ n)⁻¹).val a b‖ < 1) ∧
    ∀ a b, ‖ζ ^ e * (𝒢.ρ fun n => 𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹).val a b -
      (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val a b‖ < 1
end TwistChoiceDefs
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol)
open Polynomial IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarTwistEigenvalues
open ResidualPigeonholeDefs

variable {l : ℕ} [Fact l.Prime]

lemma int_norm {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl

def integralMatrixOfNormLe {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ a b, ‖A a b‖ ≤ 1) : Matrix (Fin m) (Fin m) (Ol l) :=
  fun a b => ⟨A a b, int_norm.2 (hA a b)⟩

lemma map_integralMatrixOfNormLe {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ a b, ‖A a b‖ ≤ 1) :
    (integralMatrixOfNormLe A hA).map (algebraMap (Ol l) (Ql l)) = A := by
  ext a b; rfl

lemma res_poly {m : ℕ} (Φ : Matrix (Fin m) (Fin m) (Ol l)) :
    (Φ.map (residue (Ol l))).charpoly = ((((Φ.map (algebraMap (Ol l) (Ql l))).charpoly.roots.map
      (fun z => residue (Ol l) (TameTaylorWilesSystems.Tc.lift (Ol l) z))).map fun y => X - C y)).prod := by
  rw [Matrix.charpoly_map Φ (residue (Ol l)), TameTaylorWilesSystems.Tc.charpoly_lift (Ol l) Φ, Polynomial.map_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro z _; simp

def reducedEigenvalues {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) : Multiset (IsLocalRing.ResidueField (Ol l)) :=
  (Matrix.charpoly A).roots.map fun z => residue (Ol l) (TameTaylorWilesSystems.Tc.lift (Ol l) z)

lemma reducedEigenvalues_eq_roots_charpoly {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ a b, ‖A a b‖ ≤ 1) :
    reducedEigenvalues A = ((integralMatrixOfNormLe A hA).map (residue (Ol l))).charpoly.roots := by
  rw [res_poly, Polynomial.roots_multiset_prod_X_sub_C, map_integralMatrixOfNormLe]; rfl

theorem eig_rel {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ a b, ‖A a b‖ ≤ 1) (hB : ∀ a b, ‖B a b‖ ≤ 1)
    (h : ∀ a b, ‖A a b - B a b‖ < 1) : Multiset.Rel ResiduallyEqual (eig A) (eig B) := by
  have hM : (integralMatrixOfNormLe A hA).map (residue (Ol l)) = (integralMatrixOfNormLe B hB).map (residue (Ol l)) := by
    ext a b
    exact (TameTaylorWilesSystems.ReducedTraces.res_eq_iff _ _).2 (h a b)
  have hR : reducedEigenvalues A = reducedEigenvalues B := by rw [reducedEigenvalues_eq_roots_charpoly A hA, reducedEigenvalues_eq_roots_charpoly B hB, hM]
  have h2 : Multiset.Rel (· = ·) (reducedEigenvalues A) (reducedEigenvalues B) := Multiset.rel_eq.2 hR
  unfold reducedEigenvalues at h2
  rw [Multiset.rel_map] at h2
  have iA : ∀ z ∈ eig A, ∃ α : Ol l, (α : Ql l) = z := fun z hz => by
    rw [← map_integralMatrixOfNormLe A hA] at hz; exact TameTaylorWilesSystems.Tc.root_mem (Ol l) _ hz
  have iB : ∀ z ∈ eig B, ∃ α : Ol l, (α : Ql l) = z := fun z hz => by
    rw [← map_integralMatrixOfNormLe B hB] at hz; exact TameTaylorWilesSystems.Tc.root_mem (Ol l) _ hz
  have h3 := Multiset.Rel.mono h2 (fun x hx y hy (hxy : residue (Ol l) (TameTaylorWilesSystems.Tc.lift (Ol l) x) =
      residue (Ol l) (TameTaylorWilesSystems.Tc.lift (Ol l) y)) => show ResiduallyEqual x y by
    have := (TameTaylorWilesSystems.ReducedTraces.res_eq_iff _ _).1 hxy
    rwa [TameTaylorWilesSystems.Tc.lift_spec (Ol l) (iA x hx), TameTaylorWilesSystems.Tc.lift_spec (Ol l) (iB y hy)] at this)
  exact h3

lemma charpoly_smul {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) {c : K} (hc : c ≠ 0) :
    (c • A).charpoly = C (c ^ m) * A.charpoly.comp (C c⁻¹ * X) := by
  have h1 : Matrix.charmatrix (c • A) = C c • (Polynomial.compRingHom (C c⁻¹ * X)).mapMatrix (Matrix.charmatrix A) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply_eq, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_compRingHom_apply, sub_comp, X_comp, C_comp, Matrix.smul_apply]
      rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, C_mul]
    · simp only [Matrix.charmatrix_apply_ne _ _ _ h, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_compRingHom_apply, neg_comp, C_comp]
      rw [C_mul, mul_neg]
  rw [Matrix.charpoly, h1, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, C_pow]
  rfl

lemma eig_smul {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) {c : K} (hc : c ≠ 0) :
    eig (c • A) = (eig A).map (c * ·) := by
  have h0 : (C c⁻¹ * X : Polynomial K) = C c⁻¹ * X + C 0 := by simp
  rw [eig, charpoly_smul A hc, roots_C_mul _ (pow_ne_zero _ hc), h0,
    roots_comp_C_mul_X_add_C _ _ _ (IsUnit.mk0 _ (inv_ne_zero hc))]
  simp [eig, Ring.inverse_eq_inv']

end ScalarTwistEigenvalues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ComplexConjFrobeniusCongruence

variable {l : ℕ} [Fact l.Prime]

theorem conj_mem_gal_of_isComplexConj {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {g : G} (hg : g ∈ Gal k) :
    c * g * c⁻¹ ∈ Gal k := by
  have cc : c * c = 1 := PolarisedDeformation.df3.conj_sq hc
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  rw [ci]
  obtain ⟨φ, hφ⟩ := hc
  have hck : ∀ x ∈ k, c x ∈ k := by
    intro x hx
    rw [← UnitarySimilitudeShimura.E.cc_eq' hφ ⟨x, hx⟩]
    exact (IsCMField.complexConj k ⟨x, hx⟩).2
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  have e1 : (c * g * c) x = c (g (c x)) := rfl
  rw [e1, CharactersWithLocalConditions.mem_Gal.1 hg _ (hck x hx)]
  show (c * c) x = x
  rw [cc]
  rfl

theorem fr_gal {L : Fld} [NumberField L] {w : Pl L} {φ : G} (h : Classicality.FrAt w φ) : φ ∈ Gal L := by
  obtain ⟨P, -, hP⟩ := h
  exact hP.1

lemma int_norm {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := ScalarTwistEigenvalues.int_norm

lemma sub_le_max (x y : Ql l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

lemma seq_int {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (Pl L)} {N : ℕ}
    {r : (ℕ → G) → GL (Fin N) (Ql l)} (h : IsInternalSequenceRep L U S r) {a : ℕ → G} (ha : ∀ n, a n ∈ Gal L) (i j : Fin N) :
    ‖(r a).val i j‖ ≤ 1 := by
  obtain ⟨ρ, -, h1⟩ := h.int 0
  obtain ⟨n, hn⟩ := (h1 a ha).exists
  have e1 := hn i j
  rw [pow_zero] at e1
  have e2 : ‖(((ρ n (a n)).map (↑) : Matrix _ _ (Ql l))) i j‖ ≤ 1 := int_norm.1 (ρ n (a n) i j).2
  have e : (r a).val i j = ((ρ n (a n)).map (↑) : Matrix _ _ (Ql l)) i j -
      (((ρ n (a n)).map (↑) : Matrix _ _ (Ql l)) - (r a).val) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [e]; exact (sub_le_max _ _).trans (max_le e2 e1)

lemma norm_pow_mul_sub_pow_mul_lt_one {x x' y y' : Ql l} (k : ℕ) (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1)
    (h1 : ‖x' - x‖ < 1) (h2 : ‖y' - y‖ < 1) : ‖x' ^ k * y' - x ^ k * y‖ < 1 := by
  obtain ⟨X, rfl⟩ : ∃ X : Ol l, (X : Ql l) = x := ⟨⟨x, int_norm.2 hx⟩, rfl⟩
  obtain ⟨X', rfl⟩ : ∃ X : Ol l, (X : Ql l) = x' := ⟨⟨x', int_norm.2 hx'⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ X : Ol l, (X : Ql l) = y := ⟨⟨y, int_norm.2 hy⟩, rfl⟩
  obtain ⟨Y', rfl⟩ : ∃ X : Ol l, (X : Ql l) = y' := ⟨⟨y', int_norm.2 hy'⟩, rfl⟩
  have r1 := (TameTaylorWilesSystems.ReducedTraces.res_eq_iff X' X).2 h1
  have r2 := (TameTaylorWilesSystems.ReducedTraces.res_eq_iff Y' Y).2 h2
  have e := (TameTaylorWilesSystems.ReducedTraces.res_eq_iff (X' ^ k * Y') (X ^ k * Y)).1 (by rw [map_mul, map_mul, map_pow, map_pow, r1, r2])
  exact_mod_cast e

lemma inv_cl {c c' x y z : Ql l} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h1 : ‖z * x - y‖ < 1) (h2 : ‖c' - c‖ < 1) : ‖(c' * x)⁻¹ - (c * y)⁻¹ * z‖ < 1 := by
  have hne : ∀ {u : Ql l}, ‖u‖ = 1 → u ≠ 0 := fun {u} h e => by rw [e, norm_zero] at h; exact zero_ne_one h
  have e : (c' * x)⁻¹ - (c * y)⁻¹ * z = (c * (y - z * x) + (c - c') * (z * x)) / (c' * x * (c * y)) := by
    field_simp [hne hc, hne hc', hne hx, hne hy]
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, hc, hc', hx, hy]
  norm_num
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hc, one_mul, ← norm_neg, neg_sub]; exact h1
  · rw [norm_mul, norm_mul, hz, hx, mul_one, mul_one, ← norm_neg, neg_sub]; exact h2

end ComplexConjFrobeniusCongruence
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwistAssembly
open T UnitTorsionStatements SatakeSubmultiset ResidualPigeonholeDefs TwistChoiceDefs

theorem twist_of (hC : TwChoice) (hU : FrobeniusEigenvaluesNormOne) (hI : PointsOverIntegral) (hP : PrincipalDivisorValue) (hS : SatSub) : Twist := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO w φ i hw
  obtain ⟨d, hd⟩ := hP l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO
  obtain ⟨ζ, hζ, hζ1, hch⟩ := hC l E L q U F Z hF hZ hB 𝒢 h𝒢 d w φ fun n => ⟨(hw n).1, (hw n).2.1⟩
  refine ⟨ζ, hζ, hζ1, fun e => ?_⟩
  obtain ⟨w', φ', i', γ, hw', hγ, hχ, hA, hAc⟩ := hch e
  obtain ⟨c, hc1, hc2, hc3⟩ := hS l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO w' φ' i' hw'
  have hv : ‖valueAtOperators z' i' - valueAtOperators z' i‖ < 1 := (hd w' w i' i γ fun n =>
    ⟨(hw' n).1.1, (hw n).1.1, (hw' n).2.2, (hw n).2.2, (hw n).1.2.1⟩).1 hγ
  have hIz := hI l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO
  obtain ⟨u1, e1, f1⟩ := hU l E L q U F Z hF hZ hB 𝒢 h𝒢 w φ fun n => ⟨(hw n).1, (hw n).2.1⟩
  obtain ⟨u2, e2, f2⟩ := hU l E L q U F Z hF hZ hB 𝒢 h𝒢 w' φ' fun n => ⟨(hw' n).1, (hw' n).2.1⟩
  have gφ : ∀ n, (φ n)⁻¹ ∈ Gal L := fun n => inv_mem (ComplexConjFrobeniusCongruence.fr_gal (hw n).2.1)
  have gφ' : ∀ n, (φ' n)⁻¹ ∈ Gal L := fun n => inv_mem (ComplexConjFrobeniusCongruence.fr_gal (hw' n).2.1)
  have hcx := h𝒢.base.2.2.2
  have cφ : ∀ n, 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := fun n => ComplexConjFrobeniusCongruence.conj_mem_gal_of_isComplexConj hcx (gφ n)
  have cφ' : ∀ n, 𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := fun n => ComplexConjFrobeniusCongruence.conj_mem_gal_of_isComplexConj hcx (gφ' n)
  have hζn : ‖ζ‖ = 1 := by
    have h0 : ‖ζ‖ ^ 𝒢.l₂ = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h𝒢.th.1.ne_zero).1 h0
  have hζe : ‖ζ ^ e‖ = 1 := by rw [norm_pow, hζn, one_pow]
  have hζ0 : ζ ^ e ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζe; exact zero_ne_one hζe
  refine ⟨c, _, _, hc1, ?_, hc3, ScalarTwistEigenvalues.eig_rel _ _ (ComplexConjFrobeniusCongruence.seq_int h𝒢.seq gφ')
    (ComplexConjFrobeniusCongruence.seq_int h𝒢.seq gφ) hA, ?_⟩
  · rw [hc2]
    exact ComplexConjFrobeniusCongruence.norm_pow_mul_sub_pow_mul_lt_one _ u1.le u2.le (hIz _) (hIz _) hχ hv
  · have hr := ScalarTwistEigenvalues.eig_rel (ζ ^ e • (𝒢.ρ fun n => 𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹).val)
      (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val (fun a b => by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hζe, one_mul]; exact ComplexConjFrobeniusCongruence.seq_int h𝒢.seq cφ' a b)
      (ComplexConjFrobeniusCongruence.seq_int h𝒢.seq cφ) hAc
    rw [ScalarTwistEigenvalues.eig_smul _ hζ0, Multiset.rel_map_left] at hr
    rw [Multiset.rel_map]
    exact hr.mono fun x hx y hy h => ComplexConjFrobeniusCongruence.inv_cl u1 u2 (f2 x hx) (f1 y hy) hζe h hχ

end TwistAssembly

theorem twistOf_holds (hC : T.PrincipalSplitPrimeExists → T.RayClassFieldExists → TwistChoiceDefs.TwChoice) (hU : ResidualPigeonholeDefs.FrobeniusEigenvaluesNormOne) : ResidualPigeonholeDefs.TwistOf :=
  fun hPE hRF hI hP hS => TwistAssembly.twist_of (hC hPE hRF) hU hI hP hS

end Classicality

end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PlaceIndexingDefs
open T UnitTorsionStatements SatakeSubmultiset ResidualPigeonholeDefs
def SxX : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ x ∈ Gal L, (∃ P, TameTaylorWilesSystems.Ov (cP 𝒢.q₂) P ∧ x ∈ CharactersWithLocalConditions.Ine P) ∧
  𝒢.θ x = 1 ∧ 𝒢.χ x = 1 ∧ 𝒢.R₁ x = 1 ∧ 𝒢.R₁ (𝒢.cx * x * 𝒢.cx⁻¹) = 1 ∧ 𝒢.θ (𝒢.cx * x * 𝒢.cx⁻¹) ≠ 1
def SxM : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal L, h ∈ Gal M →
  𝒢.θ h = 1 ∧ 𝒢.θ (𝒢.cx * h * 𝒢.cx⁻¹) = 1 ∧
  ‖(((𝒢.χ h : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ (𝒢.c + 1) ∧
  ‖(((𝒢.χ (𝒢.cx * h * 𝒢.cx⁻¹) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ (𝒢.c + 1) ∧
  (∀ a b, ‖(AutomorphyLiftingStatement.gen 𝒢.R₁ h).val a b - (1 : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l)) a b‖ < 1) ∧
  ∀ a b, ‖(AutomorphyLiftingStatement.gen 𝒢.R₁ (𝒢.cx * h * 𝒢.cx⁻¹)).val a b - (1 : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l)) a b‖ < 1
def PlacesOverPrimeMemSn : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ n (w : Pl L), w ∉ F.PlacesWithAuxiliary n → w ∉ UnitaryTraceFormula.ovP L l
def PlacesHaveRankIndex : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ n (w : Pl L), w ∈ 𝒢.W n → ∃ i, F.ix₂ n i = (w, Rank.r, true)
end PlaceIndexingDefs
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol kl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EigenvalueNormOne₂
open ResidueOfIntegralElements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_one_of_mul {x y : Ql l} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x * y = 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg x, norm_nonneg y]

def lift (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, ‖A i j‖ ≤ 1) : Matrix (Fin m) (Fin m) (Ol l) :=
  fun i j => ⟨A i j, mem_integers_iff_norm_le_one₆.mpr (h i j)⟩

theorem lift_map (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    (lift A h).map (algebraMap (Ol l) (Ql l)) = A := by
  ext i j; rfl

theorem det_norm_le (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [← lift_map A h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact mem_integers_iff_norm_le_one₆.mp (lift A h).det.2

theorem eig_norm_le (A : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    ∀ x ∈ eig A, ‖x‖ ≤ 1 := by
  intro x hx
  have hr : (A.charpoly).IsRoot x := (Polynomial.mem_roots'.mp hx).2
  have hint : IsIntegral (Ol l) x := by
    refine ⟨(lift A h).charpoly, Matrix.charpoly_monic _, ?_⟩
    rw [← Polynomial.eval_map, ← Matrix.charpoly_map, lift_map]
    exact hr
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact mem_integers_iff_norm_le_one₆.mp y.2

theorem eig_norm_one (A B : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hAB : A * B = 1) : ∀ x ∈ eig A, ‖x‖ = 1 := by
  have hd : ‖A.det‖ = 1 := norm_one_of_mul (det_norm_le A hA) (det_norm_le B hB)
    (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
  have hle := eig_norm_le A hA
  intro x hx
  refine le_antisymm (hle x hx) (not_lt.mp fun hlt => ?_)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  have hp : (eig A).prod = A.det := (Matrix.det_eq_prod_roots_charpoly A).symm
  have ht1 : ‖t.prod‖ ≤ 1 := norm_prod_le t fun y hy => hle y (by rw [ht]; exact Multiset.mem_cons_of_mem hy)
  rw [ht, Multiset.prod_cons] at hp
  have : ‖x‖ * ‖t.prod‖ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht1) hlt
  rw [← norm_mul, hp, hd] at this
  exact lt_irrefl _ this

end EigenvalueNormOne₂
end Classicality
end
end
