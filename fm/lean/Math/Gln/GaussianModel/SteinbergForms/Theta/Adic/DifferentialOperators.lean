import Gln.GaussianModel.SteinbergForms.Theta.Adic.ModerateSeries
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralAutomorphisms

noncomputable section
namespace SteinbergForms.Theta
open Matrix MvPowerSeries Abelian


variable {ι κ : Type} [Fintype ι] [Fintype κ] {ω : ι → ℝ} {ν : ℝ} {c : Qbar} {f s : MvPowerSeries ι Qbar}

def fact (d : ι →₀ ℕ) : Qbar := ∏ i, (d i).factorial

@[simp] theorem fact_zero : fact (0 : ι →₀ ℕ) = 1 := by simp [fact]

@[simp] theorem fact_ne_zero (d : ι →₀ ℕ) : fact d ≠ 0 := by simp [fact, Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]

theorem fact_mul_coeff (d : ι →₀ ℕ) (i) (f : MvPowerSeries ι Qbar) : fact (d + Finsupp.single i 1) * coeff (d + Finsupp.single i 1) f = fact d * coeff d (pderiv i f) := by
  classical
  have (k : ι) : ((d + Finsupp.single i 1 : ι →₀ ℕ) k).factorial = (d k).factorial * if i = k then d i + 1 else 1 := by split <;> simp [*, Nat.factorial, mul_comm]
  simp only [fact, ← Nat.cast_prod, this, Finset.prod_mul_distrib, Finset.prod_ite_eq, coeff_pderiv]; simp; ring

theorem pull_above {ω' : κ → ℝ} (p : ∀ i, 0 < ω' i) {x : Germ κ ι Qbar} (h : ∀ i, x i ∈ above ω' (ω i)) (a : f ∈ above ω ν) : x.pull f ∈ above ω' ν := fun e l => by
  have m d : x.mono d ∈ above ω' (Finsupp.weight ω d) := by
    induction d using exponent_induction with
    | zero => simpa using mem_above_zero p _
    | step d i ih => simpa [Finsupp.weight_single] using mul_mem_above ih (h i)
  refine (x.coeff_pull ..).trans (Finset.sum_eq_zero fun d _ => ?_)
  obtain k | k := lt_or_ge (Finsupp.weight ω d) ν; exacts [by simp [a d k], by simp [m d e (l.trans_le k)]]

omit [Fintype ι] in
theorem monomial_above (d : ι →₀ ℕ) (c) : monomial d c ∈ above ω (Finsupp.weight ω d) := fun _ l => coeff_monomial_ne (ne_of_apply_ne _ l.ne) _

omit [Fintype ι] in
theorem X_above (i) : X i ∈ above ω (ω i) := by simpa [Finsupp.weight_single, X_def] using monomial_above (ω := ω) (Finsupp.single i 1) 1

def along (c : Qbar) : Germ (ι ⊕ ι) ι Qbar := ⟨fun i => X (.inl i) + c • X (.inr i), by simp⟩

theorem along_eq [DecidableEq ι] (c : Qbar) : along c = .ofMatrix (fromCols (1 : Matrix ι ι Qbar) (c • 1)) :=
  Germ.ext fun i => by simp [along, Germ.ofMatrix_apply, one_apply]

theorem along_above (p : ∀ i, 0 < ω i) (c) (a : f ∈ above ω ν) : (along c).pull f ∈ above (Sum.elim ω ω) ν :=
  pull_above (by simpa) (fun i => add_mem (X_above (ω := Sum.elim ω ω) (.inl i)) (Submodule.smul_mem _ _ (X_above (ω := Sum.elim ω ω) (.inr i)))) a

@[simp] theorem weight_sumElim (ω' : κ → ℝ) (d : ι →₀ ℕ) (e : κ →₀ ℕ) : Finsupp.weight (Sum.elim ω ω') (d.sumElim e) = Finsupp.weight ω d + Finsupp.weight ω' e := by simp [weight_eq]

def fold : (ι ⊕ ι →₀ ℕ) →+ ι →₀ ℕ := ⟨⟨fun p => Finsupp.equivFunOnFinite.symm fun i => p (.inl i) + p (.inr i), by ext; simp⟩, fun _ _ => by ext; simp; ring⟩

@[simp] theorem fold_apply (p : ι ⊕ ι →₀ ℕ) (i) : fold p i = p (.inl i) + p (.inr i) := rfl

@[simp] theorem fold_sumElim (d e : ι →₀ ℕ) : fold (d.sumElim e) = d + e := by ext; simp

theorem fact_mul_coeff_along (c) (p : ι ⊕ ι →₀ ℕ) (f) :
    fact p * coeff p ((along c).pull f) = c ^ (∑ i, p (.inr i)) * (fact (fold p) * coeff (fold p) f) := by
  classical
  induction p using exponent_induction generalizing f with
  | zero => simp
  | step p k ih =>
    rw [fact_mul_coeff, map_add, show fold (Finsupp.single k 1) = Finsupp.single (k.elim id id) 1 by ext; cases k <;> simp [Finsupp.single_apply], fact_mul_coeff, Legs.Congr.pderiv_pull]
    have e (i : ι) : along c i = X (.inl i) + c • X (.inr i) := rfl
    cases k <;> simp [e, pderiv_X, Pi.single_apply, Finsupp.single_apply, Finset.sum_add_distrib, mul_left_comm (fact p), ih]; ring

theorem coeff_along_eq_zero (c) {p} (h : coeff (fold p) f = 0) : coeff p ((along c).pull f) = 0 := by simpa [h] using fact_mul_coeff_along c p f

def binom (d e : ι →₀ ℕ) : ℕ := ∏ i, (d i + e i).choose (e i)

theorem coeff_along_one (d e : ι →₀ ℕ) (f) : coeff (d.sumElim e) ((along 1).pull f) = binom d e * coeff (d + e) f :=
  mul_left_cancel₀ (fact_ne_zero (d.sumElim e)) <| by
    rw [fact_mul_coeff_along, one_pow, one_mul, fold_sumElim, ← mul_assoc]
    simp [fact, binom, ← Nat.add_choose_mul_factorial_mul_factorial, Finset.prod_mul_distrib]; left; ring

def square (c : Qbar) (e : ι →₀ ℕ) (f s : MvPowerSeries ι Qbar) : MvPowerSeries ι Qbar := slice e ((along c).pull s * (along 1).pull f)

theorem coeff_square (c) (d e : ι →₀ ℕ) (f s) : coeff d (square c e f s) = coeff (d.sumElim e) ((along c).pull s * (along 1).pull f) := rfl

theorem square_sub (p : ∀ i, 0 < ω i) (c e f) (h : s - 1 ∈ above ω (ν + Finsupp.weight ω e)) : square c e f s - square c e f 1 ∈ above ω ν := fun d l => by
  simpa [coeff_square, mul_sub, mul_comm] using mul_above (by simpa) ((along 1).pull f) (along_above p c h) (d.sumElim e) (by simpa)

theorem coeff_square_leading (c) {d e : ι →₀ ℕ} (h : ∀ b < d + e, coeff b f = 0) : coeff d (square c e f s) = constantCoeff s * (binom d e * coeff (d + e) f) := by
  classical
  rw [coeff_square, coeff_mul, Finset.sum_eq_single_of_mem (0, d.sumElim e) (by simp), coeff_along_one]
  · simp
  rintro ⟨p, q⟩ m n
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at m
  rw [coeff_along_eq_zero 1 (h _ ?_), mul_zero]
  rw [← fold_sumElim, ← m, map_add]
  refine lt_add_of_pos_left _ (pos_iff_ne_zero.2 fun z => n ?_)
  obtain rfl : p = 0 := by ext (i | i) <;> have := congr($z i) <;> simp at this <;> simp [this]
  simpa using m

theorem exists_taylor (p : ∀ i, 0 < ω i) (ν) (m : ι →₀ ℕ) : ∃ k : (ι →₀ ℕ) → ℤ, ∀ c f,
    ∑ e ∈ (finite_weight_lt p ν).toFinset, monomial e (k e : Qbar) * square c (m + e) f 1 - C (coeff m f) ∈ above ω ν := by
  classical
  obtain ⟨k, -, h⟩ := exists_triangular (k := ℤ) Finsupp.degree (finite_weight_lt p ν).toFinset (s := fun e d => if e ≤ d then binom (d - e) (m + e) else 0) (fun _ => ⊤)
    (t := fun d => if d = 0 then 1 else 0) (by simp [binom]) (fun e _ d _ n l => ite_eq_right fun k => by
      obtain ⟨b, rfl⟩ := exists_add_of_le k
      simp_all [Finsupp.degree_eq_zero_iff]) (by simp) (by simp)
  refine ⟨k, fun c f d l => ?_⟩
  have h := congr((($(h d (by simpa)) : ℤ) : Qbar) * coeff (m + d) f)
  rw [map_sub, map_sum, sub_eq_zero, coeff_C]
  convert h using 1
  · rw [Int.cast_sum, Finset.sum_mul]; congr! 1 with e
    rw [coeff_monomial_mul]; split
    · simp [coeff_square, coeff_along_one, add_left_comm _ m, tsub_add_cancel_of_le ‹e ≤ d›, mul_assoc]
    · simp
  split <;> simp [*]

end SteinbergForms.Theta
