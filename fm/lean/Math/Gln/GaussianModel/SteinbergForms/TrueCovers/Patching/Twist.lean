import Gln.GaussianModel.SteinbergForms.TrueCovers.Patching.AdmissibleFields
import Gln.GaussianModel.SteinbergForms.Automorphic.Rational.CentralCharacter

namespace SteinbergForms.Actual.Patch
open Filter Statement Analysis
open GaussianFoundations.Ideles (Place pnorm)
open SteinbergRankThree.Statement (charAt)
open SteinbergRankThree.Analysis (exists_primitive exists_charAt)
open SteinbergRankThree.Full (place_rat)

theorem exists_product {n m k t : ℕ} {f : CuspForm n} {χ} {ω : DirichletCharacter ℂ m} (zero : m ≠ 0) (zero' : k ≠ 0) (ne : t ≠ 0) (η : DirichletCharacter ℂ k)
    (central : ∀ᶠ w in cofinite, ∏ i, charAt w χ * f.α w i = ω (pnorm w)) (pos : 0 < n) : ∃ (χ : _) (Ω : DirichletCharacter ℂ (k * m * t)),
      (∀ p : ℕ, p.Coprime t → η p ^ (2 * n) * ω p = 1 → Ω p = 1) ∧ ∀ᶠ w in cofinite, ∏ i, charAt w χ * f.α w i = Ω (pnorm w) := by
  obtain ⟨θ, same⟩ := exists_hecke zero' η 0
  obtain ⟨φ, -, old⟩ := exists_primitive χ
  obtain ⟨χ', new⟩ := exists_charAt (φ * θ)
  have level {m N : ℕ} (ω : DirichletCharacter ℂ m) (d : m ∣ N) {p : ℕ} (c : p.Coprime N) : ω.changeLevel d p = ω p := by
    simpa using ω.changeLevel_eq_cast_of_dvd' d (Nat.isCoprime_iff_coprime.2 c)
  obtain ⟨Ω, mul⟩ : ∃ Ω : DirichletCharacter ℂ (k * m * t), ∀ p : ℕ, p.Coprime (k * m * t) → Ω p = η p ^ (2 * n) * ω p :=
    ⟨η.changeLevel ((dvd_mul_right ..).mul_right _) ^ (2 * n) * ω.changeLevel ((dvd_mul_left ..).mul_right _), fun p c => by
      rw [MulChar.mul_apply, MulChar.pow_apply' _ (by omega), level _ _ c, level _ _ c]⟩
  refine ⟨χ', Ω, fun p c e => (mul _ (.mul_right (.mul_right (coprime_of_ne (ω := η) fun z => by simp [z, pos.ne'] at e)
    (coprime_of_ne (right_ne_zero_of_mul_eq_one e))) c)).trans e, ?_⟩
  filter_upwards [new, central, SteinbergRankThree.Full.injective_pnorm_rat.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (k * m * t))] with w new central l
  rw [mul _ (Nat.coprime_of_lt_prime (by positivity) l (place_rat w).1), ← central, new, show (φ * θ).χ w.asIdeal = θ.χ _ * φ.χ _ from mul_comm .., ← old, same]
  simp [Finset.prod_mul_distrib, pow_mul, mul_assoc]

theorem exists_twists {n : ℕ} (f : CuspForm n) {v : Place ℚ} (pos : 0 < n) (h : f.Steinberg v) : ∃ B, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p = pnorm v ∨ B < p)) →
    ∃ χ, ∃ N ≠ 0, ∃ ω : DirichletCharacter ℂ N, (∀ p ∈ P, ω p = 1) ∧ ∀ᶠ w in cofinite, ∏ i, charAt w χ * f.α w i = ω (pnorm w) := by
  obtain ⟨χ, m, zero, ω, one, central⟩ := exists_twist f pos h
  have := NeZero.mk zero
  refine ⟨m, fun P big => ?_⟩
  have cop (p) (mem : p ∈ P) : p.Coprime m := (big p mem).2.elim (· ▸ coprime_of_ne (ne_zero_of_eq_one one)) (Nat.coprime_of_lt_prime zero · (big p mem).1)
  have tor (p) (mem : p ∈ P) : ω p ^ Nat.card (ZMod m)ˣ = 1 := by
    rw [← ZMod.coe_unitOfCoprime _ (cop p mem), ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one']; simp
  choose c root using fun p : ℕ => IsAlgClosed.exists_pow_nat_eq (ω p)⁻¹ (mul_pos two_pos pos)
  obtain ⟨k, zero', η, val⟩ := exists_values (c := c) (k := 2 * n * Nat.card (ZMod m)ˣ) (fun p mem => (big p mem).1) (mul_ne_zero (by omega) Nat.card_pos.ne')
    fun p mem => by rw [pow_mul, root, inv_pow, tor p mem, inv_one]
  replace val (p) (mem : p ∈ P) : η p ^ (2 * n) * ω p = 1 := by
    rw [val p mem, root, inv_mul_cancel₀ (ne_zero_pow Nat.card_pos.ne' (ne_zero_of_eq_one (tor p mem)))]
  obtain ⟨χ', Ω, mul, central⟩ := exists_product zero zero' one_ne_zero η central pos
  exact ⟨χ', _, by positivity, Ω, fun p mem => mul p (by simp) (val p mem), central⟩

end SteinbergForms.Actual.Patch
