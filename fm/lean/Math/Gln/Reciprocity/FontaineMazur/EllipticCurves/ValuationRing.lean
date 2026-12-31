import Gln.Reciprocity.FontaineMazur.EllipticCurves.Defs
import Gln.AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import Gln.AbelianVarieties.EllipticCurves.RamificationGroups

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

section

variable {R L Γ : Type} [CommRing R] [Field L] [Algebra R L] [LinearOrderedCommGroupWithZero Γ]

private theorem eq_one_of_near {v : Valuation L Γ} {x y : L} {n : ℕ} (near : v (y - x ^ n) < 1) (one : v x = 1) : v y = 1 := by
  have power : v (x ^ n) = 1 := by rw [map_pow, one, one_pow]
  exact (v.map_eq_of_sub_lt (power ▸ near)).trans power

private theorem le_one_iff [IsDedekindDomain R] [IsFractionRing R L] (𝔮 : HeightOneSpectrum R) (v : Valuation L Γ)
    (le : ∀ a : R, v (algebraMap R L a) ≤ 1) (lt : ∀ a : R, v (algebraMap R L a) < 1 ↔ a ∈ 𝔮.asIdeal) (x : L) :
    v x ≤ 1 ↔ ∃ a b : R, b ∉ 𝔮.asIdeal ∧ x * algebraMap R L b = algebraMap R L a := by
  refine ⟨fun h => ?_, fun ⟨a, b, out, eq⟩ => ?_⟩
  · obtain ⟨a, b, eq | eq⟩ := 𝔮.exists_primeCompl_mul_eq_or_mul_eq x
    · exact ⟨a, b, b.2, eq⟩
    refine ⟨b, a, fun mem => b.2 ((lt _).1 ?_), eq⟩
    rw [← eq, v.map_mul]
    exact (mul_le_of_le_one_left' h).trans_lt ((lt a).2 mem)
  · simpa only [← eq, v.map_mul, (le b).eq_of_not_lt ((lt b).not.2 out), mul_one] using le a

private theorem exists_centred (𝔓 : Ideal (𝓞 L)) [max : 𝔓.IsMaximal] :
    ∃ A : ValuationSubring L, (∀ x : 𝓞 L, A.valuation x ≤ 1) ∧ ∀ x : 𝓞 L, A.valuation x < 1 ↔ x ∈ 𝔓 := by
  obtain ⟨A, le, lt⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ L).toSubring) 𝔓 max.ne_top
  replace le (x : 𝓞 L) : A.valuation x ≤ 1 := (A.valuation_le_one_iff _).2 (le x.2)
  replace lt (x : 𝓞 L) (mem : x ∈ 𝔓) : A.valuation x < 1 := lt ⟨x, mem, rfl⟩
  refine ⟨A, le, fun x => ⟨fun h => by_contra fun out => ?_, lt x⟩⟩
  obtain ⟨y, z, mem, eq⟩ := max.exists_inv out
  have small : A.valuation ((y * x + z : 𝓞 L) : L) < 1 :=
    A.valuation.map_add_lt ((A.valuation.map_mul y x).trans_lt ((mul_le_of_le_one_left' (le y)).trans_lt h)) (lt z mem)
  simp [eq] at small

end

variable {K : Type} [Field K] {A : ValuationSubring (AlgebraicClosure K)} {σ : Gal(AlgebraicClosure K/K)} {n : ℕ}

theorem ActsAsPower.valuation_eq (h : ActsAsPower A σ n) (ne : n ≠ 0) (x : AlgebraicClosure K) : A.valuation (σ x) = A.valuation x := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  obtain ⟨m, m0, a, eq⟩ := exists_pow_eq_val (F := K) A.valuation x0
  have unit : A.valuation (x ^ m / algebraMap K _ a) = 1 := by simp [← eq, x0]
  have moved := eq_one_of_near (h _ ((A.valuation_le_one_iff _).1 unit.le)) unit
  simp only [map_div₀, map_pow, σ.commutes, ← eq] at moved
  exact (pow_left_inj₀ zero_le zero_le m0).1 (eq_of_div_eq_one moved)

theorem actsAsPower_one : ActsAsPower A σ 1 ↔ σ ∈ ramGroup K A 0 := by
  simp only [mem_ramGroup_zero fun x => (A.valuation_le_one_iff x).symm, ActsAsPower, pow_one, A.valuation_le_one_iff]

variable [NumberField K]

open IntermediateField in
theorem exists_place (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [𝔓.IsMaximal] [𝔓.LiesOver 𝔭.asIdeal] :
    ∃ A : ValuationSubring (AlgebraicClosure K), IsOver (𝔭.valuation K).integer A ∧
      (∀ x : 𝓞 (AlgebraicClosure K), A.valuation x < 1 ↔ x ∈ 𝔓) ∧
      (∀ σ, ActsAsPower A σ 1 ↔ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K)) ∧
      ∀ σ, ∀ n ≠ 0, ActsAsPower A σ n ↔ ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ n ∈ 𝔓 := by
  obtain ⟨A, le, lt⟩ := exists_centred 𝔓
  have fraction (x) (mem : x ∈ A) : ∃ a b : 𝓞 (AlgebraicClosure K), b ∉ 𝔓 ∧ x * b = a := by
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
    have : NumberField K⟮x⟯ := .of_module_finite K _
    obtain ⟨a, b, out, eq⟩ := (le_one_iff ⟨𝔓.under (𝓞 K⟮x⟯), inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot _⟩
      (A.valuation.comap (algebraMap K⟮x⟯ _)) (fun a => le (algebraMap _ _ a)) (fun a => lt (algebraMap _ _ a)) (AdjoinSimple.gen K x)).1
      ((A.valuation_le_one_iff _).2 mem)
    exact ⟨algebraMap _ _ a, algebraMap _ _ b, out, congrArg Subtype.val eq⟩
  have power (σ n) : ActsAsPower A σ n ↔ ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ n ∈ 𝔓 := by
    refine ⟨fun h x => (lt _).1 (h x ((A.valuation_le_one_iff _).1 (le x))), fun h x mem => ?_⟩
    replace h (y : 𝓞 (AlgebraicClosure K)) : A.valuation (σ y - (y : AlgebraicClosure K) ^ n) < 1 := (lt _).2 (h y)
    obtain ⟨a, b, out, eq⟩ := fraction x mem
    have key : (σ x - x ^ n) * σ b = σ a - (a : AlgebraicClosure K) ^ n - x ^ n * (σ b - (b : AlgebraicClosure K) ^ n) := by
      rw [← eq, _root_.map_mul]; ring
    have small := A.valuation.map_sub_lt (h a) ((A.valuation.map_mul _ _).trans_lt
      ((mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 (pow_mem mem n))).trans_lt (h b)))
    rwa [← key, A.valuation.map_mul, eq_one_of_near (h b) ((le b).eq_of_not_lt ((lt b).not.2 out)), mul_one] at small
  refine ⟨A, fun x => ?_, lt, fun σ => (power σ 1).trans (by simp only [pow_one]; rfl), fun σ n _ => power σ n⟩
  exact (A.valuation_le_one_iff _).symm.trans <| (le_one_iff 𝔭 (A.valuation.comap (algebraMap K _)) (fun a => le (algebraMap _ _ a))
    (fun a => (lt (algebraMap _ _ a)).trans (Ideal.mem_of_liesOver 𝔓 𝔭.asIdeal a).symm) x).trans <|
    (le_one_iff 𝔭 (𝔭.valuation K) 𝔭.valuation_le_one 𝔭.valuation_lt_one_iff_mem x).symm.trans
      ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.2⟩

end FontaineMazurTheory.Elliptic
