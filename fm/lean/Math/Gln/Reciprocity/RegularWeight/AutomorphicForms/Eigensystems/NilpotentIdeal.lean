import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.Eigenvectors
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CommutingOperatorsNilpotent
def mP {K X : Type} [Field K] (χ : X → K) : Ideal (MvPolynomial X K) :=
  Ideal.span (Set.range fun x => MvPolynomial.X x - MvPolynomial.C (χ x))
def JointEigencharacterNilpotence : Prop := ∀ (K X V : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (A : MvPolynomial X K →ₐ[K] Module.End K V), ∃ Λ : Finset (X → K), Λ.card ≤ Module.finrank K V ∧
    (∀ χ ∈ Λ, ∃ y : V, y ≠ 0 ∧ ∀ x, A (MvPolynomial.X x) y = χ x • y) ∧
    ∏ χ ∈ Λ, mP χ ^ Module.finrank K V ≤ RingHom.ker A
def PointIdealChineseRemainder : Prop := ∀ (K P : Type) [Field K] (X : P → Type) (Λ : ∀ i, Finset (X i → K)) (e : P → ℕ) (F : Finset P)
  (Q : MvPolynomial (Σ i, X i) K), (∀ i ∉ F, e i ≤ 1 ∧ (Λ i).card ≤ 1) →
  (∀ c : (Σ i, X i) → K, (∀ i, (fun x => c ⟨i, x⟩) ∈ Λ i) → MvPolynomial.eval c Q = 0) →
  Q ^ (1 + ∑ i ∈ F, (e i - 1)) ∈ ⨆ i, (∏ χ ∈ Λ i, mP χ ^ e i).map
    (MvPolynomial.rename (Sigma.mk i) : MvPolynomial (X i) K →ₐ[K] MvPolynomial (Σ i, X i) K)
theorem nilQ_of_eigencharacter_of_chineseRemainder (h1 : JointEigencharacterNilpotence) (h2 : PointIdealChineseRemainder) : JointEigenvalueNilpotence := by
  intro K P _ _ X V _ _ _ A D F Q hD hF hQ
  choose Λ hc he hk using fun i => h1 K (X i) (V i) (A i)
  have key := h2 K P X Λ D F Q (fun i hi => ⟨hF i hi, (hc i).trans ((hD i).trans (hF i hi))⟩) (by
    intro c hcΛ
    exact hQ c fun i => he i _ (hcΛ i))
  refine (iSup_mono fun i => Ideal.map_mono ?_) key
  refine le_trans ?_ (hk i)
  exact Finset.prod_le_prod' fun χ _ => Ideal.pow_le_pow_right (hD i)
section lift
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
variable [Rank]
def EigensystemLiftSplitPlaces : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (ι : Ql p ≃+* ℂ) (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
  [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T) (I : Type) [Fintype I]
  (l : I → UnitaryWeight E) L u, IsGen a ℓ g → IsSupportedAwayFrom a S₀ → IsPadicallyContinuous p ρ → Module.Free (Ol p) N → Module.Finite (Ol p) N → SupercuspidalTypeDecomposition ι S ρ I l L u →
  ∃ (m : ℕ) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    ∀ (P : Type) (X : P → Type) (pl : P → Pl E) (s : (Σ b, X b) → T) (z : ∀ b, X b → MonoidAlgebra (Ol p) (GLv (Fin (2 * Rank.r)) (pl b)))
      (D : P → ℕ) (F : Finset P) (Q : MvPolynomial (Σ b, X b) (Ol p)), (∀ b x, pl b ∉ S₀ ∧ LocOp a (pl b) (z b x) (s ⟨b, x⟩)) →
      (∀ b ∉ F, D b ≤ 1) → (∀ b, cP (pl b) ≠ pl b) → (∀ j b e (n : ℕ) (y : Fin n → ((Pi j).loc (pl b)).Y), IsLocalUnitaryEmbedding (pl b) e →
        (∀ k, IsoAt (L (i j)) e ((Pi j).loc (pl b)) (y k)) → LinearIndependent ℂ y → n ≤ D b) →
      (∀ j (c : (Σ b, X b) → ℂ), (∀ b, ∃ e y, IsLocalUnitaryEmbedding (pl b) e ∧ y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc (pl b)) y ∧
        ∀ x, ((Pi j).loc (pl b)).π.asAlgebraHom (zC ι (z b x)) y = c ⟨b, x⟩ • y) → MvPolynomial.eval₂ (toC ι) c Q = 0) →
      ∀ y : coefficientCohomology a ρ (ιU S₀ J) (middleDegree E), (g * MvPolynomial.aeval s Q ^ (1 + ∑ b ∈ F, (D b - 1))) • y ∈
        powerTorsionSubmodule (algebraMap (Ol p) T p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E))
def LiftNOf' : Prop := JointEigenvalueNilpotence → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → LiftAnnihilatorForm → EigensystemLiftSplitPlaces
end lift
end CommutingOperatorsNilpotent
end AutomorphicCohomology
end
end
section
open MvPolynomial
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DenominatorDescent
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem den (q : Ql p) : ∃ (n : ℕ) (o : Ol p), (p : Ql p) ^ n * q = algebraMap (Ol p) (Ql p) o := by
  have hp : Valued.v (p : Ql p) < 1 := by
    rw [PadicAlgCl.valuation_p]
    have h1 : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [div_lt_one (zero_lt_one.trans h1)]
    exact h1
  by_cases hq : Valued.v q = 0
  · refine ⟨0, 0, ?_⟩
    have : q = 0 := (Valuation.zero_iff _).1 hq
    simp [this]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hq)) hp
  refine ⟨n, ⟨(p : Ql p) ^ n * q, ?_⟩, rfl⟩
  refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
  rw [map_mul, map_pow]
  calc _ ≤ (Valued.v q)⁻¹ * Valued.v q := mul_le_mul_of_nonneg_right hn.le (zero_le)
    _ = 1 := inv_mul_cancel₀ hq
theorem exists_pow_mul_eq_map_toC {σ : Type} (g : MvPolynomial σ ℂ) : ∃ (n : ℕ) (g' : MvPolynomial σ (Ol p)),
    C (toC ι ((p : Ol p) ^ n)) * g = map (toC ι) g' := by
  induction g using MvPolynomial.induction_on' with
  | monomial s a =>
    obtain ⟨n, o, h⟩ := den (ι.symm a)
    refine ⟨n, monomial s o, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    have : toC ι o = ι (algebraMap (Ol p) (Ql p) o) := rfl
    rw [this, ← h, map_mul, ι.apply_symm_apply]
    simp [toC]
  | add f g hf hg =>
    obtain ⟨n1, f', h1⟩ := hf
    obtain ⟨n2, g', h2⟩ := hg
    refine ⟨n1 + n2, C ((p : Ol p) ^ n2) * f' + C ((p : Ol p) ^ n1) * g', ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, ← h1, ← h2, pow_add, map_mul, C_mul]
    ring
theorem toC_prime_pow_ne_zero (n : ℕ) : toC ι ((p : Ol p) ^ n) ≠ 0 := by
  intro h
  have h2 : ((p : Ol p) ^ n : Ol p) = 0 := ComplexBaseChangeFlat.toComplex_injective₂ ι (h.trans (map_zero _).symm)
  have h3 := congrArg (algebraMap (Ol p) (Ql p)) h2
  simp [(Fact.out : p.Prime).ne_zero] at h3
theorem exists_pow_mul_eq_map_of_mem_ideal_map {σ : Type} (I : Ideal (MvPolynomial σ (Ol p))) (g : MvPolynomial σ ℂ) (hg : g ∈ I.map (map (toC ι))) :
    ∃ (n : ℕ) (f : MvPolynomial σ (Ol p)), f ∈ I ∧ C (toC ι ((p : Ol p) ^ n)) * g = map (toC ι) f := by
  unfold Ideal.map at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨0, f, hf, by simp⟩
  | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n1, f1, m1, h1⟩ := hx
    obtain ⟨n2, f2, m2, h2⟩ := hy
    refine ⟨n1 + n2, C ((p : Ol p) ^ n2) * f1 + C ((p : Ol p) ^ n1) * f2,
      I.add_mem (I.mul_mem_left _ m1) (I.mul_mem_left _ m2), ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, ← h1, ← h2, pow_add, map_mul, C_mul]
    ring
  | smul a x _ hx =>
    obtain ⟨n1, f1, m1, h1⟩ := hx
    obtain ⟨n0, a', h0⟩ := exists_pow_mul_eq_map_toC ι a
    refine ⟨n0 + n1, a' * f1, I.mul_mem_left _ m1, ?_⟩
    rw [map_mul, ← h0, ← h1, pow_add, map_mul, C_mul, smul_eq_mul]
    ring
theorem descent {σ : Type} (I : Ideal (MvPolynomial σ (Ol p))) (f : MvPolynomial σ (Ol p))
    (h : map (toC ι) f ∈ I.map (map (toC ι))) : ∃ n : ℕ, C ((p : Ol p) ^ n) * f ∈ I := by
  obtain ⟨n, f', hf', e⟩ := exists_pow_mul_eq_map_of_mem_ideal_map ι I _ h
  refine ⟨n, ?_⟩
  have : map (toC ι) (C ((p : Ol p) ^ n) * f) = map (toC ι) f' := by rw [map_mul, map_C, e]
  rw [map_injective _ (ComplexBaseChangeFlat.toComplex_injective₂ ι) this]
  exact hf'
theorem exists_eq_C_mul_map_of_mem {σ : Type} (B : Ideal (MvPolynomial σ ℂ)) (R : MvPolynomial σ ℂ) (hR : R ∈ B) :
    ∃ (c : ℂ) (R' : MvPolynomial σ (Ol p)), R' ∈ B.comap (map (toC ι)) ∧ R = C c * map (toC ι) R' := by
  obtain ⟨n, R', h⟩ := exists_pow_mul_eq_map_toC ι R
  refine ⟨(toC ι ((p : Ol p) ^ n))⁻¹, R', ?_, ?_⟩
  · show map (toC ι) R' ∈ B
    rw [← h]; exact B.mul_mem_left _ hR
  · rw [← h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (toC_prime_pow_ne_zero ι n), C_1, one_mul]
theorem descentS {P : Type} {X : P → Type} (B : ∀ b, Ideal (MvPolynomial (X b) ℂ)) (f : MvPolynomial (Σ b, X b) (Ol p))
    (h : map (toC ι) f ∈ ⨆ b, (B b).map (rename (Sigma.mk b) : MvPolynomial (X b) ℂ →ₐ[ℂ] MvPolynomial (Σ b, X b) ℂ)) :
    ∃ n : ℕ, C ((p : Ol p) ^ n) * f ∈ ⨆ b, ((B b).comap (map (toC ι))).map
      (rename (Sigma.mk b) : MvPolynomial (X b) (Ol p) →ₐ[Ol p] MvPolynomial (Σ b, X b) (Ol p)) := by
  refine descent ι _ f ?_
  refine SetLike.le_def.1 (iSup_le fun b => ?_) h
  rw [Ideal.map_le_iff_le_comap]
  intro R hR
  obtain ⟨c, R', hR', rfl⟩ := exists_eq_C_mul_map_of_mem ι (B b) R hR
  refine Ideal.mem_comap.2 ?_
  rw [map_mul, rename_C, ← map_rename]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem b (Ideal.mem_map_of_mem _ hR')))
end DenominatorDescent
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology

theorem jointEigencharacterNilpotence_holds : AutomorphicCohomology.CommutingOperatorsNilpotent.JointEigencharacterNilpotence := AutomorphicCohomology.QuotientActionNilpotent.prod_pointIdeal_pow_le_ker

end AutomorphicCohomology

end
section
namespace AutomorphicCohomology

theorem CommutingOperatorsNilpotent.pointIdealChineseRemainder_holds : CommutingOperatorsNilpotent.PointIdealChineseRemainder := by
  intro K P _ X Λ e F Q hF hQ
  exact PointIdealPowerMembership.core K P X Λ e F Q hF hQ

theorem pointIdealChineseRemainder_proof : CommutingOperatorsNilpotent.PointIdealChineseRemainder := CommutingOperatorsNilpotent.pointIdealChineseRemainder_holds

end AutomorphicCohomology

end
