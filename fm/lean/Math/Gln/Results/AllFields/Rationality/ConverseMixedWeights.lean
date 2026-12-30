import Gln.Results.AllFields.Rationality.UniqueModelsStatement
import Gln.Results.AllFields.Purity.Statement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.IntegralRepresentations.JordanHolder
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.CyclotomicCharacter
import Gln.Results.Clauses.IntegralRepresentations.InducedCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open MainClauses MainClauses.ArithmeticGeometry
open IntegralRep (Rep IsPrimeOver LiesOver cyclotomic)
open AutomorphicTensorProduct (satI)

namespace Traces

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {A : AutomorphicTensorProduct.Isob F}

theorem isMaximal {v : AutomorphicTensorProduct.Pl F} {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} (h : IsPrimeOver 𝔓 v) : 𝔓.IsMaximal :=
  have := v.isMaximal
  have := h.1
  have := h.2
  .of_liesOver_isMaximal 𝔓 v.asIdeal

theorem away : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, ¬LiesOver v ℓ := ((IntegralRep.places F).finite_over ℓ Fact.out).1.eventually_cofinite_notMem

theorem exists_rep {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (cont : Continuous ρ)
    (ram : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite)
    (k : ℕ) : ∃ U : Rep F ℓ r, ∀ g, U.mat g = cyclotomic ℓ g ^ k • (dual ρ g).val := by
  have e (g) : LFunctionPoles.tateHom F ℓ (-k) g = cyclotomic ℓ g ^ k := by
    show tateCharacter F ℓ (-k) g = _
    rw [tateCharacter, neg_neg, zpow_natCast, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    rfl
  have val : Continuous fun g => (dual ρ g).val := by
    rw [funext (DualFunctionalEquation.dual_val_eq ρ)]
    exact (Units.continuous_val.comp (cont.comp continuous_inv)).matrix_transpose
  have : ContinuousMul (PadicAlgCl ℓ) := NonUnitalSeminormedRing.toContinuousMul
  refine ⟨IntegralRep.AdicJordanHolder.ofHom ⟨⟨fun g => LFunctionPoles.tateHom F ℓ (-k) g • (dual ρ g).val, by simp only [map_one, Units.val_one, one_smul]⟩, fun a b => by
    simp only [map_mul, Units.val_mul, smul_mul_smul_comm]⟩ (continuous_matrix fun i j => (LFunctionPoles.continuous_tateCharacter F ℓ (-k)).mul (val.matrix_elem i j)) ?_,
    fun g => congrArg (· • (dual ρ g).val) (e g)⟩
  filter_upwards [(ram.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).compl_mem_cofinite, away (F := F) (ℓ := ℓ)] with v no a 𝔓 o g i
  have one : dual ρ g = 1 := (congrArg (inverseTranspose _ r) (by_contra fun ne => no ⟨𝔓, isMaximal o, o.2, g, i, ne⟩)).trans (map_one _)
  show LFunctionPoles.tateHom F ℓ (-k) g • (dual ρ g).val = 1
  rw [e, one, IntegralRep.BCyc.cyclotomic_eq (q := 1) a o fun x => by rw [pow_one]; exact i x, Nat.cast_one, one_pow, one_smul, Units.val_one]

theorem isIntegral {E : IntermediateField ℚ ℂ} [NumberField E] {m b e : ℕ} {n : (E →+* PadicAlgCl ℓ) → ℕ} {σ : (E →+* PadicAlgCl ℓ) → PadicAlgCl ℓ ≃+* ℂ}
    {ρ : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)} (hσ : ∀ j a, σ j (j a) = a) (mat : ∀ j, Matches (σ j) (ρ j) A)
    (h : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, (satI A v).sum ∈ E ∧ IsIntegral ℤ ((Ideal.absNorm v.asIdeal : ℂ) ^ m * (satI A v).sum) ∧
      ∀ γ : ℂ ≃+* ℂ, ‖γ (satI A v).sum‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ b)
    {V : Rep F ℓ e} (sum : ∀ g, (V.mat g).trace = ∑ j, cyclotomic ℓ g ^ m * (dual (ρ j) g).val.trace) : V.IsIntegral := by
  refine ⟨(m + b : ℕ), Fintype.card (E →+* ℂ), IntegralRep.BPlaces.densityOne_cofinite (((h.and (away (ℓ := ℓ))).and (eventually_all.2 mat)).mono ?_)⟩
  rintro v ⟨⟨⟨mem, int, size⟩, a⟩, sat⟩ g ⟨𝔓, o, f⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 E, ((x : E) : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) ^ m * (satI A v).sum :=
    ⟨⟨⟨_, mul_mem (pow_mem (natCast_mem E _) m) mem⟩, (isIntegral_algHom_iff (algebraMap E ℂ).toIntAlgHom Subtype.val_injective).1 int⟩, rfl⟩
  refine ⟨Algebra.trace ℤ (𝓞 E) x, ?_, ?_⟩
  · rw [sum, ← IntegralRep.InducedCharacter.sum_embeddings]
    refine Finset.sum_congr rfl fun j _ => (σ j).injective ?_
    rw [hσ, hx, IntegralRep.BCyc.cyclotomic_eq a o f, map_mul, map_pow, map_natCast, DualFunctionalEquation.dual_val_eq, trace_transpose, ← (sat j).2 𝔓 (isMaximal o) o.2 g f,
      ← LFunctionPoles.map_trace]
    rfl
  · have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
    have le (τ : E →+* ℂ) : ‖τ x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (m + b) := by
      obtain ⟨γ, hγ⟩ := ReciprocityAllWeights.GaloisConjugates.extension E (algebraMap E ℂ) τ
      rw [← hγ, show algebraMap E ℂ x = _ from hx, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, pow_add]
      exact mul_le_mul_of_nonneg_left (size γ) (pow_nonneg (Nat.cast_nonneg _) m)
    rw [← Complex.norm_intCast, ← IntegralRep.InducedCharacter.sum_embeddings, Real.rpow_natCast]
    refine (norm_sum_le_of_le _ fun τ _ => le τ).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl

theorem traces (rc : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) (alg : IsLAlgebraic A) : ∃ (E : IntermediateField ℚ ℂ) (m b : ℕ), FiniteDimensional ℚ E ∧
    ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, (satI A v).sum ∈ E ∧ IsIntegral ℤ ((Ideal.absNorm v.asIdeal : ℂ) ^ m * (satI A v).sum) ∧
      ∀ γ : ℂ ≃+* ℂ, ‖γ (satI A v).sum‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ b := by
  obtain ⟨E, fd, -, coeff⟩ := System.exists_field rc alg
  choose! t ht using fun π (mem : π ∈ A) => (rc F _ π.f π.2 (alg π mem)).integral
  choose! w hw using fun π (mem : π ∈ A) => (rc F _ π.f π.2 (alg π mem)).pure
  have le (f : AutomorphicTensorProduct.CF F → ℕ) {π} (mem : π ∈ A) : f π ≤ (A.map f).sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem f mem)
  refine ⟨E, (A.map t).sum, AutomorphicTensorProduct.rank A + (A.map fun π => (w π).natAbs).sum, fd, ?_⟩
  filter_upwards [(eventually_all_finite A.finite_toSet).2 ht] with v int
  have lt := NumberField.HeightOneSpectrum.one_lt_absNorm v
  refine ⟨neg_mem_iff.1 ?_, ?_, fun γ => ?_⟩
  · rw [← Polynomial.multiset_prod_X_sub_C_nextCoeff, Polynomial.nextCoeff]
    split_ifs
    exacts [zero_mem _, coeff v (fun π mem => (int π mem).elim fun _ a => a.1.1) _]
  · rw [← Multiset.map_id' (satI A v), ← Multiset.sum_map_mul_left]
    refine .multiset_sum (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
    obtain ⟨π, mem, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨α, h, int⟩ := int π mem
    rw [IsobaricReciprocityDirectSums.sat_eq h] at hz
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (le t mem)
    rw [e, pow_add, mul_assoc]
    exact ((isIntegral_natCast _).pow d).mul (int z hz)
  · have card : (satI A v).card = AutomorphicTensorProduct.rank A := (Multiset.card_bind _ _).trans (congrArg _ (Multiset.map_congr rfl fun π mem => by
      obtain ⟨α, h, -⟩ := int π mem
      rw [Function.comp, IsobaricReciprocityDirectSums.sat_eq h, Multiset.card_map]
      exact Fintype.card_fin _))
    rw [map_multiset_sum, pow_add]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ ((Ideal.absNorm v.asIdeal : ℝ) ^ (A.map fun π => (w π).natAbs).sum)
      (Multiset.forall_mem_map_iff.2 (Multiset.forall_mem_map_iff.2 fun z hz => ?_))).trans ?_)
    · obtain ⟨π, mem, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨α, h, -⟩ := int π mem
      rw [IsobaricReciprocityDirectSums.sat_eq h] at hz
      have a : w π ≤ 2 * ((A.map fun π => (w π).natAbs).sum : ℕ) := by
        have := le (fun π => (w π).natAbs) mem
        omega
      obtain ⟨d, e⟩ := Int.le.dest a
      have b := congrArg (Int.cast : ℤ → ℝ) e
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat] at b
      rw [(hw π mem).2 v α h z hz γ, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 lt.le) (by linarith [d.cast_nonneg (α := ℝ)])
    · rw [Multiset.card_map, Multiset.card_map, card, nsmul_eq_mul, ← Nat.cast_pow _ (AutomorphicTensorProduct.rank A)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.lt_pow_self lt).le) (pow_nonneg (Nat.cast_nonneg _) _)

end Traces

theorem converseTraces (K : ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Purity.Criterion F) (I : MainClauses.ArithmeticGeometry.IsobaricReciprocity)
    (rc : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) : ConverseTraces := fun F _ ℓ _ A => by
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have c := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  refine ⟨fun alg => ?_, fun ⟨E, m, b, fd, h, gal⟩ => ?_⟩
  · obtain ⟨E, m, b, fd, h⟩ := Traces.traces rc alg
    have : NumberField E := {}
    refine ⟨E, m, b, fd, h, fun j => (FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp j (algebraMap E ℂ)).imp fun σ e => ⟨fun a => DFunLike.congr_fun e a, ?_⟩⟩
    obtain ⟨ρ, geo, ss, mat⟩ := (I.2 F c ℓ σ).galois A alg
    exact ⟨_, ρ, geo.continuous, ss, geo.ramified, mat⟩
  have : NumberField E := {}
  choose σ hσ n ρ cont ss ram mat using gal
  choose W hW using fun j => Traces.exists_rep (cont j) (ram j)
  obtain ⟨j⟩ : Nonempty (E →+* PadicAlgCl ℓ) := inferInstance
  obtain ⟨e, V, hV⟩ := IntegralRep.AdicJordanHolder.exists_directSum fun i => W i m
  obtain ⟨d, U, hU⟩ := IntegralRep.AdicJordanHolder.exists_directSum fun i : {i // i ≠ j} => W i m
  have tr (i k g) : ((W i k).mat g).trace = cyclotomic ℓ g ^ k * (dual (ρ i) g).val.trace := by rw [hW, trace_smul, smul_eq_mul]
  have eq : (W j 0).toHom.toMonoidHom = dual (ρ j) := MonoidHom.ext fun g => Units.ext ((hW j 0 g).trans (by rw [pow_zero, one_smul]))
  have geo := ((K F ℓ (n j)).2 (W j 0)).2.2 (eq ▸ Dict.isSemisimple_dual (ss j)) ⟨m, e, d, V, U.toHom.toMonoidHom,
    Traces.isIntegral hσ mat h fun g => (IntegralRep.AdicJordanHolder.directSum_trace hV g).trans (Finset.sum_congr rfl fun i _ => tr i m g), fun g => by
      rw [IntegralRep.AdicJordanHolder.directSum_trace hV, Fintype.sum_eq_add_sum_subtype_ne _ j, tr, tr, pow_zero, one_mul]
      exact congrArg _ (IntegralRep.AdicJordanHolder.directSum_trace hU g).symm⟩
  rw [eq] at geo
  exact ((I.2 F c ℓ (σ j)).compatible _ (ρ j) A (Dict.dual_dual (ρ j) ▸ DualFunctionalEquation.st_geometric F ℓ _ _ ⟨geo.1, geo.2, geo.3⟩) (ss j) (mat j)).1

end SectionsAndComplements.Close.RationalityOfParameters
