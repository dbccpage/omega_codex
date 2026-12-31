import Gln.Results.AllFields.Rationality.Statement
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Polynomial

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open MainClauses.ArithmeticGeometry

namespace Adic

theorem esymm_mem {E : IntermediateField ℚ ℂ} {Z : Multiset ℂ} (h : ∀ n, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z).coeff n ∈ E) (k : ℕ) : Z.esymm k ∈ E := by
  rcases lt_or_ge Z.card k with lt | le
  · rw [Multiset.esymm_of_card_lt lt]
    exact zero_mem _
  · have a := h (Z.card - k)
    rw [show (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z).coeff _ = _ from Multiset.prod_X_sub_C_coeff Z (Nat.sub_le _ k), Nat.sub_sub_self le] at a
    have b := mul_mem (pow_mem (neg_mem (one_mem E)) k) a
    rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at b

theorem isIntegral_of_le {q m n : ℕ} {z : ℂ} (le : m ≤ n) (h : IsIntegral ℤ ((q : ℂ) ^ m * z)) : IsIntegral ℤ ((q : ℂ) ^ n * z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [pow_add, mul_assoc]
  exact ((isIntegral_natCast _).pow d).mul h

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {A : AutomorphicTensorProduct.Isob F} {w : ℤ}

theorem tateCharacter_inertia (j : ℤ) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal →
    𝔓.LiesOver v.asIdeal → ∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), tateCharacter F ℓ j g = 1 := by
  have ne : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hℓ.out.ne_zero
  filter_upwards [(Ideal.finite_factors ne).eventually_cofinite_notMem] with v good 𝔓 max lies g hg
  have away : (ℓ : 𝓞 (AlgebraicClosure F)) ∉ 𝔓 := fun mem => good (Ideal.dvd_span_singleton.2 (by
    rw [Ideal.mem_of_liesOver 𝔓, map_natCast]; exact mem))
  rw [tateCharacter, LFunctionPoles.cyclotomic_frobenius ℓ away g (m := 1) fun x => by rw [pow_one]; exact Ideal.mem_inertia.1 hg x,
    Nat.cast_one, map_one, _root_.one_zpow]

omit [NumberField F] in
theorem exists_twist (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (j : ℤ) :
    ∃ τ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ), ∀ g, (τ g).val = tateCharacter F ℓ j g • (ρ g).val :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => LFunctionPoles.tateHom F ℓ j g • (ρ g).val, by simp⟩, fun a b => by
    simp only [map_mul, Units.val_mul, smul_mul_smul_comm]⟩, fun _ => rfl⟩

theorem isArithmetic {u : ℕ} (E : IntermediateField ℚ ℂ) (fd : FiniteDimensional ℚ E) (Z : HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧ ∀ g : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((ρ g⁻¹).val.charpoly.map σ.toRingHom).roots = Z v) ∧
      (∀ k, (Z v).esymm k ∈ E) ∧ ∀ z ∈ Z v, IsIntegral ℤ z ∧ ∀ γ : ℂ ≃+* ℂ, ‖γ z‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((u : ℝ) / 2)) :
    WeightMonodromyEveryPrime.IsArithmetic ρ u := by
  have nf : NumberField E := { to_finiteDimensional := fd }
  have bad := eventually_cofinite.1 h
  have good (v) (out : v ∉ bad.toFinset) := not_not.1 (mt bad.mem_toFinset.2 out)
  have lift (v) : ∃ P : Polynomial E, v ∉ bad.toFinset → P.map (algebraMap E ℂ) = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Z v) := by
    by_cases out : v ∈ bad.toFinset
    · exact ⟨0, fun no => absurd out no⟩
    · exact ((Polynomial.mem_lifts _).1 (System.pol_mem (good v out).2.1)).imp fun _ e _ => e
  choose P hP using lift
  have back : σ.toRingHom.comp (σ.symm.toRingHom.comp (algebraMap E ℂ)) = algebraMap E ℂ := RingHom.ext fun a => σ.apply_symm_apply _
  refine ⟨E, inferInstance, nf, σ.symm.toRingHom.comp (algebraMap E ℂ), bad.toFinset, P, fun v out 𝔓 max lies =>
    ⟨((good v out).1 𝔓 max lies).1, fun g frob => Polynomial.map_injective σ.toRingHom σ.injective ?_⟩,
    fun v out n => ?_, fun v out e α root => ?_⟩
  · rw [Polynomial.map_map, back, hP v out]
    exact (System.pol_iff ((Matrix.charpoly_monic _).map _)).2 (((good v out).1 𝔓 max lies).2 g frob)
  · have mem : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Z v) ∈ Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) :=
      multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun z hz => ⟨X - C ⟨_, ((good v out).2.2 z hz).1⟩, by simp⟩)
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 mem n
    rw [← hP v out, Polynomial.coeff_map] at hy
    exact (isIntegral_algebraMap_iff (B := ℂ)).1 (hy ▸ y.2)
  · have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
    obtain ⟨γ, hγ⟩ := ReciprocityAllWeights.GaloisConjugates.extension E (algebraMap E ℂ) e
    rw [show e = γ.toRingHom.comp (algebraMap E ℂ) from RingHom.ext fun a => (hγ a).symm, ← Polynomial.map_map, hP v out, ReciprocityAllWeights.GaloisConjugates.roots_map,
      show (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Z v)).roots = _ from roots_multiset_prod_X_sub_C _] at root
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 root
    exact ((good v out).2.2 z hz).2 γ

theorem hasArithmeticTwist (weil : HasWeilNumbers A w) (ram : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite) (mat : Matches σ ρ A) : ∃ m, WeightMonodromyEveryPrime.HasArithmeticTwist ρ w m := by
  obtain ⟨E, n, fd, weil⟩ := weil
  obtain ⟨m, big, le⟩ : ∃ m : ℕ, 0 ≤ w + 2 * m ∧ n ≤ m := ⟨n + w.natAbs, by omega, by omega⟩
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le big
  obtain ⟨τ, tw⟩ := exists_twist ρ m
  have fin := ram.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext
  refine ⟨m, u, τ, hu.symm, tw, isArithmetic (σ := σ) E fd (fun v => (AutomorphicTensorProduct.satI A v).map ((Ideal.absNorm v.asIdeal : ℂ) ^ m * ·)) ?_⟩
  filter_upwards [mat, weil, fin.compl_mem_cofinite, LFunctionPoles.tateCharacter_frobenius F ℓ m, tateCharacter_inertia (F := F) (ℓ := ℓ) m] with
    v ⟨_, sat⟩ ⟨mem, size⟩ out frob inert
  have ne : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  refine ⟨fun 𝔓 max lies => ⟨fun g hg => Units.ext ?_, fun g acts => ?_⟩, fun k => ?_, Multiset.forall_mem_map_iff.2 fun z hz =>
    ⟨isIntegral_of_le le (size z hz).1, fun γ => ?_⟩⟩
  · rw [tw, inert 𝔓 max lies g hg, one_smul, show ρ g = 1 from by_contra fun no => out ⟨𝔓, max, lies, g, hg, no⟩]
  · rw [tw, frob 𝔓 max lies g acts, zpow_natCast, ReciprocityAllWeights.GaloisConjugates.roots_charpoly_smul _ _ (pow_ne_zero m (Nat.cast_ne_zero.2 ne)), sat 𝔓 max lies g acts,
      map_pow, map_natCast]
  · exact Multiset.pow_smul_esymm ((Ideal.absNorm v.asIdeal : ℂ) ^ m) k (AutomorphicTensorProduct.satI A v) ▸
      mul_mem (pow_mem (pow_mem (natCast_mem E (Ideal.absNorm v.asIdeal)) m) k) (mem k)
  · have sum : (u : ℝ) / 2 = m + (w : ℝ) / 2 := by
      have : (w : ℝ) + 2 * m = u := by exact_mod_cast hu
      linarith
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, (size z hz).2 γ, sum,
      Real.rpow_add (Nat.cast_pos.2 (Nat.pos_of_ne_zero ne)), Real.rpow_natCast]

variable (rc : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) (alg : IsLAlgebraic A)
include rc alg

theorem weight_eq (weil : HasWeilNumbers A w) (e : F →+* ℂ) : ∀ a ∈ BaseChangeAndInduction.pE A e, a.2 = -(w : ℂ) / 2 := fun a ha => by
  obtain ⟨π, mem, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨E, m, -, weil⟩ := weil
  obtain ⟨t, inf, pure⟩ := (rc F _ π.f π.2 (alg π mem)).pure
  obtain ⟨n, int⟩ := (rc F _ π.f π.2 (alg π mem)).integral
  obtain ⟨v, ⟨α, h, -⟩, -, size⟩ := (int.and weil).exists
  have hz : α ⟨0, π.2⟩ ∈ AutomorphicRepresentationsGL.ms α := Multiset.mem_map_of_mem _ (Finset.mem_univ_val (⟨0, π.2⟩ : Fin π.rk))
  have eq := (pure v α h _ hz (.refl ℂ)).symm.trans ((size _ (Multiset.mem_bind.2 ⟨π, mem, (IsobaricReciprocityDirectSums.sat_eq h).symm ▸ hz⟩)).2 (.refl ℂ))
  have lt : (1 : ℝ) < Ideal.absNorm v.asIdeal := Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have half := (Real.strictMono_rpow_of_base_gt_one lt).injective eq
  obtain rfl : t = w := Int.cast_injective (α := ℝ) (by linarith)
  exact inf e a ha

theorem hasWeilNumbers (wt : ∀ e : F →+* ℂ, ∀ a ∈ BaseChangeAndInduction.pE A e, a.2 = -(w : ℂ) / 2) : HasWeilNumbers A w := by
  classical
  obtain ⟨E, fd, -, coeff⟩ := System.exists_field rc alg
  choose! t ht using fun π (mem : π ∈ A) => (rc F _ π.f π.2 (alg π mem)).integral
  refine ⟨E, (A.map t).sum, fd, ?_⟩
  filter_upwards [(eventually_all_finite A.finite_toSet).2 ht] with v int
  refine ⟨esymm_mem (coeff v fun π mem => (int π mem).elim fun _ a => a.1.1), fun z hz => ?_⟩
  obtain ⟨π, mem, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨α, h, int⟩ := int π mem
  rw [IsobaricReciprocityDirectSums.sat_eq h] at hz
  obtain ⟨s, inf, pure⟩ := (rc F _ π.f π.2 (alg π mem)).pure
  obtain ⟨e⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (π.2.trans_eq (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f e).symm)
  have eq := (wt e x (Multiset.mem_bind.2 ⟨π, mem, hx⟩)).symm.trans (inf e x hx)
  obtain rfl : s = w := Int.cast_injective (α := ℂ) (by linear_combination (2 : ℂ) * eq)
  exact ⟨isIntegral_of_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem t mem)) (int z hz), pure v α h z hz⟩

end Adic

theorem converseAdic (M : MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.Result) (I : MainClauses.ArithmeticGeometry.IsobaricReciprocity) (rc : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) : ConverseAdic := by
  intro F _ ℓ _
  obtain ⟨c⟩ := M.2.1 F
  refine ⟨M.2.2.1 ℓ, fun σ A => ?_⟩
  have main (w : ℤ) : (IsLAlgebraic A ∧ ∀ e : F →+* ℂ, ∀ a ∈ BaseChangeAndInduction.pE A e, a.2 = -(w : ℂ) / 2) ↔ HasWeilNumbers A w ∧ HasGaloisRepresentation A σ := by
    refine ⟨fun ⟨alg, wt⟩ => ⟨Adic.hasWeilNumbers rc alg wt, ?_⟩, fun ⟨weil, r, ρ, cont, ss, ram, mat⟩ => ?_⟩
    · obtain ⟨ρ, geo, ss, mat⟩ := (I.2 F c ℓ σ).galois A alg
      exact ⟨_, ρ, geo.continuous, ss, geo.ramified, mat⟩
    · have geo := (((M.2.2.2.2.2 F c ℓ σ r ρ cont ss).2 w).2 (Adic.hasArithmeticTwist weil ram mat)).1
      have alg := ((I.2 F c ℓ σ).compatible r ρ A geo ss mat).1
      exact ⟨alg, Adic.weight_eq rc alg weil⟩
  refine ⟨main, fun one => ⟨fun alg => ?_, fun ⟨⟨w, weil⟩, gal⟩ => ((main w).2 ⟨weil, gal⟩).1⟩⟩
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 one
  obtain ⟨w, inf, -⟩ := (rc F _ π.f π.2 (alg π (Multiset.mem_singleton_self π))).pure
  exact ((main w).1 ⟨alg, fun e a ha => inf e a (Multiset.mem_of_le (Multiset.singleton_bind _ _).le ha)⟩).imp_left fun h => ⟨w, h⟩

end SectionsAndComplements.Close.RationalityOfParameters
