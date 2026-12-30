import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Defs

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement Finset
export AutomorphicGLn.Converse (Poly)

section
open PowerSeries
variable {R R' : Type*} [CommRing R] [CommRing R'] {x x' H H' : R⟦X⟧}

structure IsNewton (x H : R⟦X⟧) : Prop where
  one : coeff 0 H = 1
  eq (j : ℕ) : j • coeff j H = coeff j (x * H)

theorem IsNewton.mul (h : IsNewton x H) (h' : IsNewton x' H') : IsNewton (x + x') (H * H') := by
  refine ⟨by rw [coeff_mul, Nat.antidiagonal_zero, sum_singleton, h.one, h'.one, mul_one], fun j => ?_⟩
  rw [show (x + x') * (H * H') = x * H * H' + H * (x' * H') by ring, map_add, coeff_mul j, coeff_mul j, coeff_mul j,
    smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← h.eq, ← h'.eq, ← mem_antidiagonal.1 hp]
  simp only [nsmul_eq_mul]; push_cast; ring

theorem IsNewton.map (h : IsNewton x H) (f : R →+* R') : IsNewton (x.map f) (H.map f) :=
  ⟨by rw [coeff_map, h.one, map_one], fun j => by rw [← map_mul, coeff_map, coeff_map, ← h.eq, map_nsmul]⟩

theorem IsNewton.rescale (h : IsNewton x H) (c : R) : IsNewton (rescale c x) (rescale c H) :=
  ⟨by rw [coeff_rescale, h.one]; simp, fun j => by rw [← map_mul, coeff_rescale, coeff_rescale, ← h.eq, mul_smul_comm]⟩

theorem IsNewton.unique [IsDomain R] [CharZero R] (h : IsNewton x H) (h' : IsNewton x H') : H = H' := by
  have x0 : coeff 0 x = 0 := by
    have := h.eq 0
    rwa [coeff_mul, Nat.antidiagonal_zero, sum_singleton, h.one, zero_smul, mul_one, eq_comm] at this
  ext j
  induction j using Nat.strong_induction_on with | _ j ih =>
  rcases eq_or_ne j 0 with rfl | hj
  · rw [h.one, h'.one]
  refine nsmul_right_injective hj ?_
  simp only [h.eq, h'.eq, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rcases eq_or_ne p.1 0 with h0 | h0
  · rw [h0, x0, zero_mul, zero_mul]
  · rw [ih p.2 (by have := mem_antidiagonal.1 hp; omega)]

end

open MvPolynomial
variable {k : Type} [Field k] (v : Place k)

def powerSum (j : ℕ) : Poly k := if h : 0 < j then X (v, ⟨j, h⟩) else 0

def complete (j : ℕ) : Poly k := if j = 0 then 1 else (j : ℂ)⁻¹ • ∑ i : Fin j, powerSum v (j - i) * complete i
termination_by j

@[simp] theorem powerSum_zero : powerSum v 0 = 0 := by simp [powerSum]

@[simp] theorem complete_zero : complete v 0 = 1 := by rw [complete]; simp

theorem smul_complete (j : ℕ) : (j : ℂ) • complete v j = ∑ i ∈ range (j + 1), powerSum v i * complete v (j - i) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ fun a b => powerSum v a * complete v b, ← Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range, complete]
  simp [hj]

theorem isNewton_complete : IsNewton (.mk (powerSum v)) (.mk (complete v)) :=
  ⟨by simp, fun j => by
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_complete, Nat.sum_antidiagonal_eq_sum_range_succ_mk]⟩

variable {v} in
theorem complete_mem {A : Subalgebra ℂ (Poly k)} (h : ∀ j, powerSum v j ∈ A) (j : ℕ) : complete v j ∈ A := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  rw [complete]
  split_ifs
  · exact A.one_mem
  · exact A.smul_mem (A.sum_mem fun i _ => A.mul_mem (h _) (ih _ i.2)) _

variable {v} in
theorem powerSum_mem {A : Subalgebra ℂ (Poly k)} (h : ∀ j, complete v j ∈ A) (j : ℕ) : powerSum v j ∈ A := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  have := smul_complete v j
  rw [sum_range_succ, Nat.sub_self, complete_zero, mul_one, ← sub_eq_iff_eq_add'] at this
  rw [← this]
  exact A.sub_mem (A.smul_mem (h j) _) (A.sum_mem fun i hi => A.mul_mem (ih _ (mem_range.1 hi)) (h _))

def twoSets (c : Place k → ℂ) : Poly k →ₐ[ℂ] MvPolynomial (Power k ⊕ Power k) ℂ :=
  aeval fun x => C (c x.1 ^ (x.2 : ℕ)) * X (.inl x) + X (.inr x)

theorem twoSets_complete (c : Place k → ℂ) (j : ℕ) : twoSets c (complete v j) =
    ∑ i ∈ range (j + 1), c v ^ i • (rename .inl (complete v i) * rename .inr (complete v (j - i))) := by
  have h := isNewton_complete v
  have h₁ := h.map (twoSets c).toRingHom
  have h₂ := ((h.map (rename (Sum.inl (β := Power k))).toRingHom).rescale (C (c v))).mul (h.map (rename .inr).toRingHom)
  have := congrArg (PowerSeries.coeff j) (h₁.unique (H' := _) (Eq.subst (motive := fun x => IsNewton x _) ?_ h₂))
  · simpa [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_C_mul, mul_assoc] using this
  · refine PowerSeries.ext fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_map]; simp
    · simp [powerSum, hi, twoSets]

end AutomorphicGLn.Family.Orthogonal
