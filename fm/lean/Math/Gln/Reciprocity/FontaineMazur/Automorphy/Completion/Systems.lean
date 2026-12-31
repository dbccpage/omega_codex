import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Euler
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Frobenius

noncomputable section

open NumberField IsDedekindDomain Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

abbrev System (F : Type) [Field F] := HeightOneSpectrum (𝓞 F) → Multiset ℂ

variable {F : Type} [Field F] [NumberField F] {X ι : Type} [Fintype ι]

def ofFn (a : X → ι → ℂ) (v : X) : Multiset ℂ := Finset.univ.val.map (a v)

def product (Z Z' : System F) : System F := fun v => (Z v).bind fun z => (Z' v).map (z * ·)

def conjugate (Z : System F) : System F := fun v => (Z v).map conj

def away (N : ℕ) (Z : System F) : System F := fun v => if v.residueChar ∣ N then 0 else Z v

variable (F) in
def baseChange (α : ℕ → Multiset ℂ) : System F := fun v => (α v.residueChar).map (· ^ residueDegree v)

def sums (α : ℕ → Multiset ℂ) (p j : ℕ) : ℂ := ((α p).map (· ^ j)).sum

structure IsBounded (R : ℕ) (Z : X → Multiset ℂ) : Prop where
  card : ∀ v, (Z v).card ≤ R
  norm : ∀ v, ∀ z ∈ Z v, ‖z‖ ≤ 1

def ObeysRiemann (Z : System F) : Prop := ∃ R Z' m, IsBounded R Z' ∧ Z' =ᶠ[cofinite] Z ∧ Continues (fieldSums Z') m

structure PrimeMean (f : ℕ → ℝ) (m : ℝ) : Prop where
  bounded : ∃ C, ∀ p, p.Prime → |f p| ≤ C
  tendsto : Tendsto (fun s : ℝ => (∑' p : Nat.Primes, f p * ((p : ℕ) : ℝ) ^ (-s)) / Real.log (s - 1)⁻¹) (𝓝[>] 1) (𝓝 m)

def HasOrder (Z : System F) (m : ℝ) : Prop := PrimeMean (fun p => (fieldSums Z p 1).re) m

section Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ)

structure Matches (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (Z : System F) : Prop where
  arithmetic : ∃ bad, IsArithmetic bad (inclusion Ω F).range w τ
  eq : ∀ᶠ v in cofinite, ∀ ψ, IsFrobeniusOver v ψ → ∀ i : ℕ,
    σ (τ (ψ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = powerSum (residueDegree v) (Z v) i

variable (Ω) in
def IsGaloisSystem (Z : System F) : Prop := ∃ (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ), Matches σ w τ Z

structure IsRational (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (α : ℕ → Multiset ℂ) : Prop where
  arithmetic : ∃ bad, IsArithmetic bad ⊤ w τ
  eq : ∀ᶠ p : ℕ in cofinite, p.Prime → ∀ φ, Primes.IsFrobenius p φ → ∀ i : ℕ, σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w) = sums α p i

end Galois

variable {Z Z' : System F} {R R' p : ℕ} {α : ℕ → Multiset ℂ}

theorem natCast_mem_iff (v : HeightOneSpectrum (𝓞 F)) (N : ℕ) : (N : 𝓞 F) ∈ v.asIdeal ↔ v.residueChar ∣ N := by
  have := charP_quotient v.residueChar_prime ((v.residueChar_eq_iff v.residueChar_prime).1 rfl)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ v.residueChar]

theorem tendsto_residueChar : Tendsto (HeightOneSpectrum.residueChar (K := F)) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton fun p => (primesAbove F {p}).finite_toSet.subset fun _ h => mem_primesAbove_singleton.2 h

omit [NumberField F] in
theorem eventually_above {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ p in cofinite, ∀ v, v.residueChar = p → P v :=
  ((eventually_cofinite.1 h).image HeightOneSpectrum.residueChar).eventually_cofinite_notMem.mono fun _ k v e => by_contra fun no => k ⟨v, no, e⟩

theorem away_eventuallyEq {N : ℕ} (hN : N ≠ 0) (Z : System F) : away N Z =ᶠ[cofinite] Z :=
  (finite_setOf_residueChar_dvd hN).eventually_cofinite_notMem.mono fun _ h => if_neg h

theorem fieldSums_congr (h : ∀ v, v.residueChar = p → Z v = Z' v) : fieldSums Z p = fieldSums Z' p :=
  funext fun _ => Finset.sum_congr rfl fun v hv => by rw [h v (mem_primesAbove_singleton.1 hv)]

theorem fieldSums_eq_zero (h : ∀ v, v.residueChar = p → Z v = 0) (j : ℕ) : fieldSums Z p j = 0 :=
  Finset.sum_eq_zero fun v hv => by simp [h v (mem_primesAbove_singleton.1 hv), powerSum]

omit [NumberField F] in
theorem powerSum_product (f : ℕ) (v) (j : ℕ) : powerSum f (product Z Z' v) j = powerSum f (Z v) j * powerSum f (Z' v) j := by
  unfold powerSum; split_ifs
  · simp [product, Multiset.map_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  · simp

omit [NumberField F] in
theorem powerSum_conjugate (f : ℕ) (v) (j : ℕ) : powerSum f (conjugate Z v) j = conj (powerSum f (Z v) j) := by
  unfold powerSum; split_ifs <;> simp [conjugate, map_multiset_sum]

omit [NumberField F] in
theorem powerSum_baseChange (v) (j : ℕ) :
    powerSum (residueDegree v) (baseChange F α v) j = if residueDegree v ∣ j then sums α v.residueChar j else 0 :=
  ite_congr rfl (fun h => by simp [baseChange, sums, ← pow_mul, Nat.mul_div_cancel' h]) fun _ => rfl

theorem fieldSums_product_baseChange (α : ℕ → Multiset ℂ) (Z : System F) : fieldSums (product (baseChange F α) Z) = sums α * fieldSums Z := by
  ext p j
  simp only [Pi.mul_apply, fieldSums, Finset.mul_sum, powerSum_product, powerSum_baseChange]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [mem_primesAbove_singleton.1 hv, powerSum]
  split_ifs <;> ring

theorem IsBounded.sumsLE (h : IsBounded R Z) : SumsLE (fieldSums Z) (Module.finrank ℚ F * R) :=
  fun _ hp j _ => norm_fieldSums_le h.1 h.2 hp j

omit [NumberField F]

protected theorem IsBounded.product (h : IsBounded R Z) (h' : IsBounded R' Z') : IsBounded (R * R') (product Z Z') := by
  refine ⟨fun v => by simpa [product] using Nat.mul_le_mul (h.1 v) (h'.1 v), fun v z hz => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ Z v, ∃ y ∈ Z' v, x * y = z := by simpa [product] using hz
  simpa using norm_mul_le_of_le (h.2 v x hx) (h'.2 v y hy)

protected theorem IsBounded.conjugate (h : IsBounded R Z) : IsBounded R (conjugate Z) :=
  ⟨by simpa [conjugate] using h.1, by simpa [conjugate] using h.2⟩

protected theorem IsBounded.away (h : IsBounded R Z) (N : ℕ) : IsBounded R (away N Z) := by
  constructor <;> intro v <;> unfold away <;> split_ifs
  exacts [R.zero_le, h.1 v, by simp, h.2 v]

protected theorem IsBounded.baseChange (h : IsBounded R α) : IsBounded R (baseChange F α) :=
  ⟨fun _ => (Multiset.card_map ..).trans_le (h.1 _), fun _ => Multiset.forall_mem_map_iff.2 fun z hz =>
    (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg z) (h.2 _ z hz))⟩

theorem isBounded_ofFn {n : ℕ} {a : X → Fin n → ℂ} (h : ∀ v i, ‖a v i‖ ≤ 1) : IsBounded n (ofFn a) :=
  ⟨by simp [ofFn], by simpa [ofFn] using h⟩

end FontaineMazurTheory.Automorphy.Completion
