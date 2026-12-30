import Gln.GaussianModel.MaassForms.AdicConstants.Scale
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace SteinbergRankThree.Coordinates.Many.Thick.Fractions
open Filter Maass Maass.Adic MvPowerSeries Finset

variable {E ν β : Type} [NormedField E] {σ : Scale} {α γ : σ → Type} {r s : ℝ} {k l : ℕ} {f g : MvPowerSeries ν E}

def Grows (r : ℝ) (k : ℕ) (f : MvPowerSeries ν E) : Prop := ∀ d, ‖coeff d f‖ ≤ r ^ (k + d.degree)

def Converges (f : MvPowerSeries ν E) : Prop := ∃ r ≥ 1, ∃ k, Grows r k f

def Mild (f : ∀ i, α i → MvPowerSeries ν E) : Prop := ∃ r ≥ 1, ∃ k, ∀ i a, Grows r (k * σ.N i) (f i a)

theorem Grows.mono (h : Grows r k f) (o : 1 ≤ r) (a : r ≤ s) (b : k ≤ l) : Grows s l f := fun d =>
  (h d).trans ((pow_le_pow_right₀ o (Nat.add_le_add_right b _)).trans (by gcongr))

theorem grows_C (o : 1 ≤ r) {a : E} (h : ‖a‖ ≤ r ^ k) : Grows r k (C a : MvPowerSeries ν E) := fun d => by
  classical
  rw [coeff_C]; split_ifs with e
  · simpa [e]
  · rw [norm_zero]; positivity

theorem converges_C (a : E) : Converges (C a : MvPowerSeries ν E) := ⟨max 1 ‖a‖, le_max_left .., 1, grows_C (le_max_left ..) (by simp)⟩

theorem converges_X (a : ν) : Converges (X a : MvPowerSeries ν E) := ⟨1, le_rfl, 0, fun d => by classical rw [coeff_X]; split_ifs <;> simp⟩

theorem Converges.neg (h : Converges f) : Converges (-f) := by simpa [Converges, Grows] using h

theorem Mild.bounded {f : ∀ i, α i → MvPowerSeries ν E} (h : Mild f) (d : ∀ i, γ i → ν →₀ ℕ) (le : ∀ i b, (d i b).degree ≤ l * σ.N i) :
    Bounded fun i => Matrix.of fun b a => coeff (d i b) (f i a) := by
  obtain ⟨r, o, k, h⟩ := h
  refine ⟨(k + l : ℕ) * Real.log r, .of_forall fun i b a => (h i a _).trans ?_⟩
  rw [mul_comm _ (σ.N i : ℝ), Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity), ← pow_mul, add_mul]
  exact pow_le_pow_right₀ o (Nat.add_le_add_left (le i b) _)

variable [IsUltrametricDist E]

theorem Grows.mul (o : 1 ≤ r) (h : Grows r k f) (h' : Grows r l g) : Grows r (k + l) (f * g) := fun d => by
  classical
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p m => ?_
  grw [norm_mul, h _, h' _, ← mem_antidiagonal.1 m, map_add]; exact le_of_eq (by ring)

theorem Grows.pow (o : 1 ≤ r) (h : Grows r k f) : ∀ n, Grows r (k * n) (f ^ n)
  | 0 => by simpa using grows_C (ν := ν) (k := 0) o (a := (1 : E)) (by simp)
  | n + 1 => by rw [pow_succ]; exact (h.pow o n).mul o h

theorem exists_grows [Finite β] {f : β → MvPowerSeries ν E} (h : ∀ b, Converges (f b)) : ∃ r ≥ 1, ∃ k, ∀ b, Grows r k (f b) := by
  choose r o k h using h
  obtain ⟨s, a⟩ := Finite.exists_le r
  obtain ⟨l, c⟩ := Finite.exists_le k
  exact ⟨max 1 s, le_max_left .., l, fun b => (h b).mono (o b) (le_max_of_le_right (a b)) (c b)⟩

theorem Converges.both (h : Converges f) (h' : Converges g) : ∃ r ≥ 1, ∃ k, Grows r k f ∧ Grows r k g := by
  simpa using exists_grows (f := ![f, g]) (by simp [h, h'])

theorem Converges.mul (h : Converges f) (h' : Converges g) : Converges (f * g) := let ⟨r, o, _, a, b⟩ := h.both h'; ⟨r, o, _, a.mul o b⟩

theorem Converges.add (h : Converges f) (h' : Converges g) : Converges (f + g) :=
  let ⟨r, o, k, a, b⟩ := h.both h'; ⟨r, o, k, fun d => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a d) (b d))⟩

variable (E ν) in
def convergent : Subring (MvPowerSeries ν E) where
  carrier := {f | Converges f}
  zero_mem' := by simpa using converges_C (ν := ν) (0 : E)
  one_mem' := converges_C 1
  add_mem' := Converges.add
  mul_mem' := Converges.mul
  neg_mem' := Converges.neg

theorem Converges.of_mul_eq_one (h : Converges f) (c : constantCoeff f = 1) (e : f * g = 1) : Converges g := by
  classical
  obtain ⟨r, o, k, h⟩ := h
  refine ⟨r ^ (k + 1), one_le_pow₀ o, 0, fun d => ?_⟩
  induction' n : d.degree using Nat.strong_induction_on with t ih generalizing d
  subst n
  obtain rfl | z := eq_or_ne d 0
  · have := congrArg constantCoeff e
    rw [map_mul, c, one_mul] at this; simp [this]
  have := congrArg (coeff d) e
  rw [coeff_mul, coeff_one, ite_eq_right z, ← add_sum_erase _ _ (show (0, d) ∈ antidiagonal d by simp), coeff_zero_eq_constantCoeff_apply, c, one_mul] at this
  rw [eq_neg_of_add_eq_zero_left this, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ⟨a, b⟩ m => ?_
  obtain ⟨n, m⟩ := mem_erase.1 m
  obtain rfl : a + b = d := mem_antidiagonal.1 m
  have p : 0 < a.degree := Nat.pos_of_ne_zero fun e => n (by simp [(Finsupp.degree_eq_zero_iff _).1 e])
  grw [norm_mul, h _, ih _ (by simpa) b rfl, ← pow_mul, ← pow_mul, ← pow_add, map_add]
  exact pow_le_pow_right₀ o (by nlinarith)

theorem Converges.of_mul_eq (h : Converges f) {a : E} (n : a ≠ 0) (e : f * g = C a) : Converges g := by
  have c : constantCoeff f ≠ 0 := left_ne_zero_of_mul (b := constantCoeff g) (by rwa [← map_mul, e, constantCoeff_C])
  have := ((converges_C (constantCoeff f)⁻¹).mul h).of_mul_eq_one (g := C (constantCoeff f / a) * g) (by simp [c]) (by
    rw [mul_mul_mul_comm, e, ← map_mul, ← map_mul, ← C.map_one]; congr 1; field)
  convert (converges_C (a / constantCoeff f)).mul this
  rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ c, div_self n, map_one, one_mul]

theorem Mild.pow [Finite β] {f : β → MvPowerSeries ν E} (h : ∀ b, Converges (f b)) (b : ∀ i, α i → β) (n : ∀ i, α i → ℕ)
    (le : ∀ i a, n i a ≤ l * σ.N i) : Mild fun i a => f (b i a) ^ n i a := by
  obtain ⟨r, o, k, h⟩ := exists_grows h
  exact ⟨r, o, k * l, fun i a => ((h _).pow o _).mono o le_rfl (by grw [le, mul_assoc])⟩

theorem Mild.mul {f g : ∀ i, α i → MvPowerSeries ν E} : Mild f → Mild g → Mild fun i a => f i a * g i a
  | ⟨r, o, k, h⟩, ⟨s, o', l, h'⟩ => ⟨max r s, le_max_of_le_left o, k + l, fun i a => by
    rw [add_mul]; exact ((h i a).mono o (le_max_left ..) le_rfl).mul (le_max_of_le_left o) ((h' i a).mono o' (le_max_right ..) le_rfl)⟩

theorem Mild.prod {f : Fin 3 → ∀ i, α i → MvPowerSeries ν E} (h : ∀ j, Mild (f j)) : Mild fun i a => ∏ j, f j i a := by
  simpa only [Fin.prod_univ_three] using ((h 0).mul (h 1)).mul (h 2)

end SteinbergRankThree.Coordinates.Many.Thick.Fractions
