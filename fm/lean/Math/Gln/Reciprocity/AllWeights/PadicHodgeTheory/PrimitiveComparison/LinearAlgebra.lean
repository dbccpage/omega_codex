import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.BaerLinearForms

set_option maxHeartbeats 200000

open TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Max

variable {p : ℕ} [Fact p.Prime]

theorem mem_smul_top {S N : Type} [CommRing S] [AddCommGroup N] [Module S N] (x : S) (y : N) :
    y ∈ (Ideal.span {x} • ⊤ : Submodule S N) ↔ ∃ z, x • z = y := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem algebraMap_padicInt_padicAlgCl_injective : Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) := fun a b h => by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] _ b] at h
  exact Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective h)

theorem finite_padicInt_quotient_span_p : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by
  rw [← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow]
  exact Finite.of_injective _ (RingHom.kerLift_injective _)

theorem padicInt_isUnit_of_isUnit_map {O : Type} [CommRing O] (h : ¬ IsUnit (p : O)) (ι : ℤ_[p] →+* O) (a : ℤ_[p]) (u : IsUnit (ι a)) : IsUnit a := by
  by_contra hn
  obtain ⟨b, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd a).1 (PadicInt.mem_nonunits.1 hn)
  rw [map_mul, map_natCast] at u
  exact h (isUnit_of_mul_isUnit_left u)

theorem pow_regular {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N] {x : S} (h : ∀ y : N, x • y = 0 → y = 0) (k : ℕ) :
    ∀ y : N, x ^ k • y = 0 → y = 0 := by
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih => intro y hy; exact h y (ih _ (by rwa [smul_smul, ← pow_succ]))

theorem mem_of_isoUp {S : Type} [CommRing S] [Algebra ℤ_[p] S] {H N : Type*} [AddCommGroup H] [Module ℤ_[p] H] [AddCommGroup N]
    [Module S N] {n c : ℕ} (kill : ∀ y : H, (p : ℤ_[p]) ^ n • y = 0) (a : S ⊗[ℤ_[p]] H →ₗ[S] N) {μ : S}
    (inj : ∀ y, a y = 0 → μ • y = 0) (surj : ∀ z, ∃ y, a y = μ • z) (y : H)
    (h : ∀ j : ℕ, (p : ℤ_[p]) ^ j • y = 0 → n ≤ j + c) (β x : S) (z : N) (e : β • a (1 ⊗ₜ y) = x • z) :
    μ ^ 2 * ((p : S) ^ c * β) ∈ Ideal.span {x, (p : S) ^ n} := by
  obtain ⟨w, hw⟩ := surj z
  have h1 := inj (μ • β • (1 : S) ⊗ₜ y - x • w) (by rw [map_sub, map_smul, map_smul, map_smul, e, hw, smul_comm, sub_self])
  rw [smul_sub, sub_eq_zero, smul_comm μ x, smul_smul, smul_smul, smul_tmul', smul_eq_mul, mul_one] at h1
  rw [mul_left_comm, pow_two]
  exact mem_of_tmul (fun y => by rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, kill]) y h _ _ _ h1

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Max
