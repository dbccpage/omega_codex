import Mathlib

namespace GaussianFoundations.Motives.Classic
open NumberField Complex Finset Matrix

theorem schwarz {r C : ℝ} (p : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) (s : Finset ℂ) {f : ℂ → ℂ} (d : Differentiable ℂ f)
    (zero : ∀ z ∈ s, ‖z‖ ≤ r ∧ f z = 0) (le : ∀ z, ‖z‖ = 5 * r → ‖f z‖ ≤ C) : 2 ^ #s * ‖f w‖ ≤ C := by
  induction s using Finset.cons_induction generalizing f C with
  | empty =>
    simpa using norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := 0) (r := 5 * r)) d.diffContOnCl
      (fun z m => le z (by simpa using Metric.frontier_ball_subset_sphere m)) (z := w) (subset_closure (by simp; linarith))
  | cons a s out ih =>
    obtain ⟨⟨ha, fa⟩, zero⟩ := (forall_mem_cons _ _).1 zero
    have e (z) : f z = (z - a) * dslope f a z := by simpa [fa] using (sub_smul_dslope f a z).symm
    have := ih (f := dslope f a) (C := C / (4 * r)) (differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 d.differentiableOn))
      (fun z m => ⟨(zero z m).1, by simpa [(zero z m).2, sub_eq_zero, ne_of_mem_of_not_mem m out] using (e z).symm⟩) fun z h => by
        rw [le_div_iff₀' (by positivity)]
        refine le_trans ?_ (le z h)
        rw [e z, norm_mul]; gcongr ?_ * _; linarith [norm_sub_norm_le z a]
    rw [le_div_iff₀' (by positivity)] at this
    grw [← this, e w, norm_mul, norm_sub_le, hw, ha, card_cons]
    exact le_of_eq (by ring)

variable {K : Type} [Field K] [NumberField K]

variable (K) in
theorem siegel : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), 0 < Fintype.card α →
    Fintype.card β = 4 * Fintype.card α → 1 ≤ A → (∀ k l, house (a k l : K) ≤ A) →
      ∃ ξ ≠ 0, a *ᵥ ξ = 0 ∧ ∀ l, house (ξ l : K) ≤ c * Fintype.card β * A := by
  classical
  obtain ⟨c, h⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → 0 < Fintype.card α →
      Fintype.card α < Fintype.card β → (∀ k l, house (a k l : K) ≤ A) → ∃ ξ ≠ 0, a *ᵥ ξ = 0 ∧
        ∀ l, house (ξ l : K) ≤ c * (c * Fintype.card β * A) ^ ((Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α)) :=
    ⟨_, fun α β _ _ a A n p l h => house.exists_ne_zero_int_vec_house_le K a n p l rfl h rfl⟩
  refine ⟨(|c| + 1) ^ 2, fun α β _ _ a A p e one le => ?_⟩
  have c₁ : 1 ≤ |c| + 1 := by simp
  have big : 1 ≤ (|c| + 1) * Fintype.card β * A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c₁ (mod_cast by omega)) one
  rw [show (|c| + 1) ^ 2 * Fintype.card β * A = (|c| + 1) * ((|c| + 1) * Fintype.card β * A) by ring]
  obtain rfl | n := eq_or_ne a 0
  · have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
    exact ⟨1, one_ne_zero, by simp, fun l => le_trans (by simpa using (house_intCast (K := K) 1).le) (one_le_mul_of_one_le_of_one_le c₁ big)⟩
  obtain ⟨ξ, n, z, h⟩ := h α β a A n p (by omega) le
  refine ⟨ξ, n, z, fun l => (h l).trans ((le_abs_self _).trans ?_)⟩
  rw [show (Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α) = 1 / 3 by rw [e]; push_cast; field_simp; norm_num, abs_mul]
  gcongr ?_ * ?_
  · simp
  refine (Real.abs_rpow_le_abs_rpow _ _).trans (le_trans ?_ (Real.rpow_le_self_of_one_le big (y := 1 / 3) (by norm_num)))
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (a := A) (by positivity)]; gcongr; simp

theorem liouville (σ : K →+* ℂ) {w : 𝓞 K} (n : w ≠ 0) : 1 ≤ ‖σ w‖ * house (w : K) ^ (Module.finrank ℚ K - 1) := by
  refine le_trans ?_ (norm_norm_le_norm_mul_house_pow _ σ)
  rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 n)

theorem monomials {ι : Type} [Fintype ι] (α : ι → ℂ) (h : ∀ i, IsAlgebraic ℚ (α i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (d : ℂ) (C : ℝ), d ≠ 0 ∧ 0 ≤ C ∧ ∀ (n : ℕ) (e : ι → ℕ), (∀ i, e i ≤ n) →
      ∃ w : 𝓞 K, σ w = d ^ n * ∏ i, α i ^ e i ∧ house (w : K) ≤ C ^ n := by
  obtain ⟨K, _, _, σ, a, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (a : ι → K), (fun i => σ (a i)) = α := by
    let K := IntermediateField.adjoin ℚ (Set.range α)
    have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 fun i => (h i).isIntegral)
    exact ⟨K, inferInstance, ⟨⟩, algebraMap K ℂ, fun i => ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  choose u v nz eq using fun i => IsFractionRing.div_surjective (A := 𝓞 K) (a i)
  replace nz (i) : σ (v i) ≠ 0 := by simpa using nonZeroDivisors.ne_zero (nz i)
  refine ⟨K, _, ‹_›, σ, ∏ i, σ (v i), ∏ i, max (house (u i : K)) (house (v i : K)), prod_ne_zero_iff.2 fun i _ => nz i,
    prod_nonneg fun i _ => le_max_of_le_left (house_nonneg _), fun n e le => ⟨∏ i, u i ^ e i * v i ^ (n - e i), ?_, ?_⟩⟩
  · simp only [map_prod, map_mul, map_pow, ← prod_pow, ← prod_mul_distrib, ← eq, map_div₀]
    exact prod_congr rfl fun i _ => by rw [pow_sub₀ _ (nz i) (le i), div_pow]; ring
  · simp only [house, map_prod, map_mul, map_pow, ← prod_pow]
    refine (Finset.norm_prod_le ..).trans ?_
    gcongr with i
    grw [← pow_mul_pow_sub (max ..) (le i), norm_mul_le, norm_pow_le, norm_pow_le]
    gcongr <;> simp

def point {k N : ℕ} (x : Fin k → ℂ) (a : Fin k → Fin N) : ℂ := ∑ i, (a i).1 * x i

theorem injective_point {k N : ℕ} {x : Fin k → ℂ} (h : LinearIndependent ℕ x) : (point (N := N) x).Injective := fun a b e =>
  funext fun i => Fin.ext (Fintype.linearIndependent_iffₛ.1 h (a ·) (b ·) (by simpa [point] using e) i)

theorem norm_point {k : ℕ} (x : Fin k → ℂ) : ∃ c > 0, ∀ {N M : ℕ} (a : Fin k → Fin N), N ≤ M + 1 → ‖point x a‖ ≤ M * c := by
  refine ⟨∑ i, ‖x i‖ + 1, by positivity, fun {N M} a l => le_trans (b := M * ∑ i, ‖x i‖) ?_ (by gcongr; simp)⟩
  rw [Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => by rw [norm_mul, Complex.norm_natCast]; gcongr; omega

variable {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}

theorem eq_zero_of_exp (hy : LinearIndependent ℕ y) {u : ℂ} (h : ∀ j, exp (u * y j) = 1) : u = 0 := by
  choose n e using fun j => exp_eq_one_iff.1 (h j)
  by_contra ne
  have t (n : ℤ) : (n.toNat : ℂ) = n + (-n).toNat := by norm_cast; omega
  have := Fintype.linearIndependent_iffₛ.1 hy ![(n 1).toNat, (-n 0).toNat, 0] ![(-n 1).toNat, (n 0).toNat, 0]
    (mul_left_cancel₀ ne (by simp only [Fin.sum_univ_three, Matrix.cons_val, nsmul_eq_mul, t (n _)]; linear_combination n 1 * e 0 - n 0 * e 1)) 1
  exact hy.ne_zero 0 (by simpa [show n 0 = 0 by simp only [Matrix.cons_val] at this; omega, ne] using e 0)

theorem eq_zero_of_boxes (hy : LinearIndependent ℕ y) {β : Type} [Fintype β] {u c : β → ℂ} (inj : u.Injective) {N : ℕ}
    (h : ∀ M ≥ N, ∀ m : Fin 3 → Fin M, ∑ a, c a * exp (u a * point y m) = 0) (a) : c a = 0 := by
  let χ (a) : Multiplicative (Fin 3 → ℕ) →* ℂ := ⟨⟨fun m => exp (u a * ∑ j, m.toAdd j * y j), by simp⟩,
    by simp [add_mul, mul_add, sum_add_distrib, Complex.exp_add]⟩
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ fun a b e => ?_) c (funext fun m => ?_) a
  · refine inj (sub_eq_zero.1 (eq_zero_of_exp hy fun j => ?_))
    simpa [χ, Pi.single_apply, sub_mul, Complex.exp_sub, div_eq_one_iff_eq] using congr($e (.ofAdd (Pi.single j 1)))
  · obtain ⟨M, l⟩ := Finite.exists_le m.toAdd
    simpa [χ, point] using h (M + N + 1) (by omega) fun j => ⟨m.toAdd j, by have := l j; omega⟩

theorem six_exponentials (hx : LinearIndependent ℕ x) (hy : LinearIndependent ℕ y) : ¬∀ i j, IsAlgebraic ℚ (exp (x i * y j)) := fun alg => by
  obtain ⟨K, _, _, σ, d, C, d₀, C₀, mono⟩ := monomials (fun i : Fin 2 × Fin 3 => exp (x i.1 * y i.2)) fun _ => alg _ _
  obtain ⟨c, solve⟩ := siegel K
  obtain ⟨X, X₀, hX⟩ := norm_point x
  obtain ⟨Y, Y₀, hY⟩ := norm_point y
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (max 2 <| max c <| max C <| max ‖d‖ (Real.exp (5 * X * Y))) one_lt_two
  replace hb := hb.le
  generalize eB : (2 : ℝ) ^ b = B at hb
  simp only [max_le_iff] at hb
  obtain ⟨B₂, Bc, BC, Bd, Be⟩ := hb
  have B₁ : 1 ≤ B := by linarith
  obtain ⟨t, ht⟩ := exists_gt (2 * b * (8 + 7 * (Module.finrank ℚ K - 1)))
  have t₀ : 0 < t := by omega
  obtain ⟨L, eL⟩ : ∃ L, L = 2 * t ^ 3 := ⟨_, rfl⟩
  have L₀ : 0 < L := by rw [eL]; positivity
  have value {N M : ℕ} (l : N ≤ M + 1) (m : Fin 3 → Fin N) (a : Fin 2 → Fin L) :
      ∃ w : 𝓞 K, σ w = d ^ (L * M) * exp (point x a * point y m) ∧ house (w : K) ≤ B ^ (L * M) := by
    obtain ⟨w, e, le⟩ := mono (L * M) (fun i => a i.1 * m i.2) fun i => by gcongr <;> omega
    refine ⟨w, ?_, by grw [le, BC]⟩
    simp only [e, point, sum_mul_sum, Complex.exp_sum, Fintype.prod_prod_type, ← Complex.exp_nat_mul, Nat.cast_mul, mul_mul_mul_comm]
  choose E eE hE using @value
  obtain ⟨ξ, ξ₀, zero, hξ⟩ := solve _ _ (E (t ^ 2).le_succ) _ (by simp; positivity) (by simp [eL]; ring) (one_le_pow₀ B₁) (hE _)
  let F (z : ℂ) := ∑ a, σ (ξ a) * exp (point x a * z)
  have eF {N M : ℕ} (l : N ≤ M + 1) (m) : σ (E l m ⬝ᵥ ξ : 𝓞 K) = d ^ (L * M) * F (point y m) := by
    simp only [dotProduct, map_sum, map_mul, F, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by rw [eE]; ring
  suffices ∀ M ≥ t ^ 2, ∀ m : Fin 3 → Fin M, F (point y m) = 0 from
    ξ₀ (funext fun a => by simpa using eq_zero_of_boxes hy (injective_point hx) this a)
  refine Nat.le_induction (fun m => ?_) fun M big ih m => by_contra fun ne => ?_
  · simpa [show E _ m ⬝ᵥ ξ = 0 from congrFun zero m, d₀] using (eF (t ^ 2).le_succ m).symm
  have M₀ : 0 < M := lt_of_lt_of_le (by positivity) big
  obtain ⟨Q, eQ⟩ : ∃ Q, B ^ (L * M) = Q := ⟨_, rfl⟩
  have Q₀ : 0 < Q := by rw [← eQ]; positivity
  have card : (Fintype.card (Fin 2 → Fin L) : ℝ) ≤ Q ^ 2 := by
    grw [← eQ, ← B₂]; simp only [Fintype.card_fun, Fintype.card_fin]; norm_cast; gcongr
    exact (Nat.le_mul_of_pos_right _ M₀).trans Nat.lt_two_pow_self.le
  replace hξ (a) : house (ξ a : K) ≤ Q * Q ^ 2 * Q := (hξ a).trans <| by
    gcongr <;> rw [← eQ]
    · exact Bc.trans (le_self_pow₀ B₁ (by positivity))
    · gcongr
  have total : ∑ _a : Fin 2 → Fin L, Q * Q ^ 2 * Q * Q ≤ Q ^ 7 := by grw [sum_const, nsmul_eq_mul, card_univ, card]; exact le_of_eq (by ring)
  have size : house ((E le_rfl m ⬝ᵥ ξ : 𝓞 K) : K) ≤ Q ^ 7 := by
    rw [dotProduct_comm]; simp only [house, dotProduct, map_sum, map_mul]
    exact (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (hξ a) (eQ ▸ hE le_rfl m a)).trans total
  have upper := schwarz (f := F) (C := Q ^ 7) (by positivity) (hY m le_rfl) (univ.map ⟨_, injective_point (N := M) hy⟩) (by fun_prop)
    (forall_mem_map.2 fun m _ => ⟨hY m M.le_succ, ih m⟩) fun z e => le_trans (norm_sum_le_of_le _ fun a _ =>
      norm_mul_le_of_le ((norm_embedding_le_house _ σ).trans (hξ a)) (by
        grw [norm_exp_le_exp_norm, norm_mul, hX a L.le_succ, e, ← eQ, ← Be, ← Real.exp_nat_mul]
        exact le_of_eq (by push_cast; ring_nf))) total
  have lower := liouville σ (w := E le_rfl m ⬝ᵥ ξ) fun z => by simpa [z, d₀, ne] using eF le_rfl m
  have := house_nonneg ((E le_rfl m ⬝ᵥ ξ : 𝓞 K) : K)
  grw [size, eF, norm_mul, norm_pow, Bd, eQ] at lower
  generalize Module.finrank ℚ K - 1 = g at lower ht
  simp only [card_map, card_univ, Fintype.card_fun, Fintype.card_fin] at upper
  have : (2 : ℝ) ^ M ^ 3 ≤ 2 ^ (2 * b * (8 + 7 * g) * (t ^ 3 * M)) := calc
    _ ≤ 2 ^ M ^ 3 * ‖F (point y m)‖ * (Q * (Q ^ 7) ^ g) := (le_mul_of_one_le_right (by positivity) lower).trans_eq (by ring)
    _ ≤ _ := by grw [upper, ← eQ, ← eB, eL]; exact le_of_eq (by simp only [← pow_mul, ← pow_add]; congr 1; ring)
  refine ((pow_le_pow_iff_right₀ one_lt_two).1 this).not_gt ?_
  calc _ < t * (t ^ 3 * M) := by gcongr
    _ = (t ^ 2) ^ 2 * M := by ring
    _ ≤ M ^ 2 * M := by gcongr

theorem independent_log {ι : Type} [Fintype ι] {p : ι → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) :
    LinearIndependent ℕ fun a => (Real.log (p a) : ℂ) := Fintype.linearIndependent_iffₛ.2 fun f g e a => by
  classical
  have pos (a) : (0 : ℝ) < p a := mod_cast (prime a).pos
  replace e := congrArg (fun z : ℂ => Real.exp z.re) e
  simp only [re_sum, re_nsmul, ofReal_re, Real.exp_sum, Real.exp_nsmul, Real.exp_log (pos _)] at e
  have k (f : ι → ℕ) : (∏ a, p a ^ f a).factorization (p a) = f a := by
    rw [Nat.factorization_prod fun a _ => pow_ne_zero _ (prime a).ne_zero]
    simp [(prime _).factorization, Finsupp.single_apply, inj.eq_iff]
  rw [← k f, ← k g]; congr 2; exact_mod_cast e

theorem eq_zero_of_three_primes {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) {τ : ℝ}
    (h : ∀ a, IsAlgebraic ℚ (Circle.exp (τ * Real.log (p a)) : ℂ)) : τ = 0 := by_contra fun ne => by
  refine six_exponentials (x := ![1, τ * I]) (Fintype.linearIndependent_iffₛ.2 fun f g e => ?_) (independent_log inj prime)
    (Fin.forall_fin_two.2 ⟨fun a => ?_, fun a => ?_⟩)
  · simpa [Complex.ext_iff, ne] using e
  · simpa [exp_log, (prime a).ne_zero] using isAlgebraic_natCast (R := ℚ) (A := ℂ) (p a)
  · simpa [mul_right_comm] using h a

end GaussianFoundations.Motives.Classic
