import Gln.GaussianModel.Foundations.LinearAlgebra.Rank

namespace SteinbergRankThree.Picard
open Finset IsNilpotent

section
variable {A : Type} [CommRing A] [Algebra ℚ A] {x y u : A}

theorem exists_exp_eq_add (h : IsNilpotent x) : ∃ r, exp x = 1 + x + x ^ 2 * r := by
  obtain ⟨n, e⟩ := h
  rw [exp_eq_sum (k := n + 2) (by simp [pow_add, e]), sum_range_succ', sum_range_succ']
  exact ⟨∑ i ∈ range n, ((i + 2).factorial : ℚ)⁻¹ • x ^ i, by simp [mul_sum, ← pow_add, add_comm 2]; ring⟩

theorem eq_of_exp_eq (a : IsNilpotent x) (b : IsNilpotent y) (e : exp x = exp y) : x = y := by
  have n := (Commute.all x y).isNilpotent_sub a b
  obtain ⟨r, k⟩ := exists_exp_eq_add n
  rw [sub_eq_add_neg, exp_add_of_commute (.all ..) a b.neg, e, exp_mul_exp_neg_self b] at k
  exact sub_eq_zero.1 (((Commute.all _ r).isNilpotent_mul_right n).isUnit_one_add.mul_right_eq_zero.1 (by linear_combination -k))

theorem exists_log {n : ℕ} (h : (u - 1) ^ n = 0) : ∃ r, exp ((u - 1) * r) = u := by
  induction n generalizing u with
  | zero => exact have := subsingleton_of_zero_eq_one (h.symm.trans (pow_zero _)); ⟨0, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain rfl | p := n.eq_zero_or_pos
    · simp [show u = 1 by simpa [sub_eq_zero] using h]
    have a : IsNilpotent (u - 1) := ⟨_, h⟩
    obtain ⟨s, e⟩ := exists_exp_eq_add a.neg
    have k : u * exp (-(u - 1)) - 1 = (u - 1) ^ 2 * (u * s - 1) := by rw [e]; ring
    obtain ⟨r, l⟩ := ih (u := u * exp (-(u - 1))) (by rw [k, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega) h, zero_mul])
    refine ⟨(u - 1) * (u * s - 1) * r + 1, ?_⟩
    rw [mul_add_one, exp_add_of_commute (.all ..) ((Commute.all ..).isNilpotent_mul_right a) a]
    rw [show (u - 1) * ((u - 1) * (u * s - 1) * r) = (u * exp (-(u - 1)) - 1) * r by rw [k]; ring, l, mul_assoc, exp_neg_mul_exp_self a, mul_one]

end

variable {Λ : Type} [AddCommMonoid Λ]

theorem exists_translations (P : Λ → ℝ) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (u : AddChar Λ A) (φ : A →ₗ[ℝ] ℝ),
    (∀ a, φ (u a) = P a) ∧ ∀ x, (∀ a, φ (u a * x) = 0) → x = 0 := by
  let φ := (AddMonoidAlgebra.basis Λ ℝ).constr ℝ P
  let J : Ideal (AddMonoidAlgebra ℝ Λ) := ⟨⟨⟨{x | ∀ y, φ (y * x) = 0}, fun a b y => by simp [mul_add, a y, b y]⟩, by simp⟩,
    fun c x h y => by simpa [mul_assoc] using h (y * c)⟩
  refine ⟨_ ⧸ J, inferInstance, inferInstance, AddChar.toMonoidHomEquiv.symm ((Ideal.Quotient.mk J).toMonoidHom.comp (AddMonoidAlgebra.of ℝ Λ)),
    (J.restrictScalars ℝ).liftQ φ fun x h => by simpa using h 1, fun a => Module.Basis.constr_basis _ ℝ P a, fun x h => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.2 (LinearMap.congr_fun ((AddMonoidAlgebra.basis Λ ℝ).ext (f₁ := φ ∘ₗ .mulRight ℝ x) (f₂ := 0) h))

theorem exists_taylor {W : AddSubmonoid Λ} {ν} (w : ∀ μ, ν + μ ∈ W) {P : Λ → ℝ} {n : ℕ}
    (h : ∀ a ∈ W, ∀ b ∈ W, ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (k + n) * n.choose k) • P (a + k • b) = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (D : Λ →+ A) (φ : A →ₗ[ℝ] ℝ), (∀ a, D a ^ (n + n) = 0) ∧
      (∀ a ∈ W, ∑ k ∈ range (n + n), φ (D a ^ k) / k.factorial = P a) ∧ ∀ a b, (∀ c, P (c + a) = P (c + b)) → D a = D b := by
  obtain ⟨A, _, _, u, φ, e, zero⟩ := exists_translations fun a : W => P a
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
  have log (b : W) : ∃ x : A, x ^ n = 0 ∧ exp x = u b := by
    have z : (u b - 1) ^ n = 0 := zero _ fun a => by
      rw [← h a a.2 b b.2, sub_pow, mul_sum, map_sum]
      refine sum_congr rfl fun k _ => ?_
      erw [← e (a + k • b), ← map_zsmul]; congr 1; simp [u.map_add_eq_mul, u.map_nsmul_eq_pow]; ring
    exact have ⟨r, e⟩ := exists_log z; ⟨_, by simp [mul_pow, z], e⟩
  choose D z k using log
  have nil (b) : IsNilpotent (D b) := ⟨_, z b⟩
  have add (a b) : D (a + b) = D a + D b := eq_of_exp_eq (nil _) ((Commute.all ..).isNilpotent_add (nil a) (nil b)) <| by
    rw [exp_add_of_commute (.all ..) (nil a) (nil b), k, k, k, u.map_add_eq_mul]
  let t (a) : W := ⟨_, w a⟩
  have shift (a b) : D (t (a + b)) - D (t 0) = D (t a) - D (t 0) + (D (t b) - D (t 0)) := by
    have := congrArg D (show t (a + b) + t 0 = t a + t b from Subtype.ext (by simp [t]; abel))
    rw [add, add] at this; linear_combination this
  refine ⟨A, _, ‹_›, .mk' (fun a => D (t a) - D (t 0)) shift, φ, fun a => ?_, fun a m => ?_, fun a b c => ?_⟩
  · simp [sub_eq_add_neg, (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (z (t a))
      (show (-D (t 0)) ^ n = 0 by rw [neg_pow, z, mul_zero]) (Nat.le_succ _)]
  · have d : D (t a) - D (t 0) = D ⟨a, m⟩ := by rw [sub_eq_iff_eq_add', ← add]; congr 1; simp [t]
    erw [← e ⟨a, m⟩, ← k, exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_left n n) (z _))]
    simp [d, map_rat_smul, Rat.smul_def, div_eq_inv_mul]
  · have : D (t a) = D (t b) := eq_of_exp_eq (nil _) (nil _) <| by
      rw [k, k]; exact sub_eq_zero.1 (zero _ fun d => by simp [mul_sub, ← u.map_add_eq_mul, e, t, ← add_assoc, c])
    simp [this]

section
variable {A κ ι : Type} [CommRing A] [Algebra ℝ A] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (φ : A →ₗ[ℝ] ℝ) (x : κ → A) {α β : κ → ℕ} {c : ℝ} {m : ℕ}

theorem map_prod_pow (h : ∀ t : κ → ℕ, 2 ≤ t → φ ((∑ j, t j • x j) ^ m) = c * ∏ j, (t j : ℝ) ^ β j) :
    (∀ t : κ → ℝ, φ ((∑ j, t j • x j) ^ m) = c * ∏ j, t j ^ β j) ∧
      ∀ α : κ → ℕ, ∑ j, α j = m → Nat.multinomial univ α * φ (∏ j, x j ^ α j) = if α = β then c else 0 := by
  let f := (Finsupp.equivFunOnFinite (α := κ) (M := ℕ)).symm
  let p := ∑ γ ∈ piAntidiag univ m, MvPolynomial.monomial (f γ) (Nat.multinomial univ γ * φ (∏ j, x j ^ γ j))
  have k (t : κ → ℝ) (γ c) : MvPolynomial.eval t (.monomial (f γ) c) = c * ∏ j, t j ^ γ j := by simp [MvPolynomial.eval_monomial, f]
  have e (t) : p.eval t = φ ((∑ j, t j • x j) ^ m) := by
    simp only [p, map_sum, k, sum_pow_eq_sum_piAntidiag, smul_pow, prod_smul, ← nsmul_eq_mul, map_nsmul, map_smul]
    exact sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, smul_eq_mul]; ring
  have : p = .monomial (f β) c := MvPolynomial.funext_set (fun _ => Nat.cast '' Set.Ici 2) (fun _ => (Set.Ici_infinite _).image Nat.cast_injective.injOn)
    fun t m => by
      choose n l a using fun j => m j trivial
      obtain rfl := funext a
      simpa only [e, k, Nat.cast_smul_eq_nsmul] using h n l
  exact ⟨fun t => by rw [← e, this, k], fun α e => by simpa [p, MvPolynomial.coeff_sum, e, eq_comm (a := β)] using congr(($this).coeff (f α))⟩

theorem map_matching {H : ι → A} {E K : κ → A} (e : ∀ i, E i + x i ∈ Submodule.span ℝ (.range H)) (k : ∀ i, K i ∈ Submodule.span ℝ (.range H))
    (h : ∀ (t : κ → ℕ) (w : ι → ℕ), 2 ≤ t → 2 ≤ w → φ ((∑ i, t i • x i + ∑ j, w j • H j) ^ (Fintype.card κ * 2)) =
      (Fintype.card κ * 2).factorial / 2 ^ Fintype.card κ * c * ∏ i, (t i : ℝ) ^ 2) (s : Finset κ) :
    φ (∏ i, E i * if i ∈ s then K i else E i) = if s = ∅ then c else 0 := by
  have real := (map_prod_pow φ (Sum.elim x H) (β := Sum.elim 2 0) (m := Fintype.card κ * 2) (c := (Fintype.card κ * 2).factorial / 2 ^ Fintype.card κ * c)
    fun t l => by simpa using h (t ∘ .inl) (t ∘ .inr) (fun _ => l _) fun _ => l _).1
  have := (map_prod_pow φ (Sum.elim E K) (β := Sum.elim 2 0) (m := Fintype.card κ * 2) (c := (Fintype.card κ * 2).factorial / 2 ^ Fintype.card κ * c)
    fun t _ => by
      obtain ⟨w, l⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (sum_mem (t := univ) fun i _ => add_mem (nsmul_mem (e i) (t (.inl i))) (nsmul_mem (k i) (t (.inr i))))
      convert real (Sum.elim (fun i => -t (.inl i)) w) using 2
      · congr 1; simp [l, sum_add_distrib, Nat.cast_smul_eq_nsmul]; abel
      · simp).2 (Sum.elim (if · ∈ s then 1 else 2) (if · ∈ s then 1 else 0)) <| by
    rw [Fintype.sum_sum_type, ← sum_add_distrib]; exact sum_const_nat fun i _ => by by_cases m : i ∈ s <;> simp [m]
  rw [Fintype.prod_sum_type, ← prod_mul_distrib, prod_congr rfl (g := fun i => E i * if i ∈ s then K i else E i)
    fun i _ => by by_cases m : i ∈ s <;> simp [m, sq]] at this
  refine mul_left_cancel₀ (mod_cast (Nat.multinomial_pos ..).ne') (this.trans ?_)
  obtain rfl | ⟨i, m⟩ := s.eq_empty_or_nonempty
  · have e := congr(($(Nat.multinomial_spec univ (Sum.elim (fun _ : κ => 2) fun _ : κ => 0)) : ℝ))
    simp at e; simp [← e, Pi.ofNat_def, Pi.zero_def]
  · rw [ite_eq_right fun e => by simpa [m] using congrFun e (.inr i), ite_eq_right (ne_empty_of_mem m), mul_zero]

end

open Filter Topology Polynomial

theorem natDegree_le_of_growth {p : ℝ[X]} {C : ℝ} {d : ℕ} (h : ∀ᶠ k : ℕ in atTop, |p.eval (k : ℝ)| ≤ C * k ^ d) : p.natDegree ≤ d := by
  by_contra! l
  have t := (p.abs_div_tendsto_atTop_atTop_of_degree_gt (X ^ d) (degree_lt_degree (by simpa)) (by simp [X_ne_zero])).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, a, b, c⟩ := (h.and ((t.eventually_gt_atTop C).and (eventually_gt_atTop 0))).exists
  exact b.not_ge (by simpa [abs_div, div_le_iff₀, c] using a)

theorem coeff_eq_of_tendsto {p : ℝ[X]} {m : ℕ} {c : ℝ} (h : Tendsto (fun v : ℕ => v ^ m * p.eval (v : ℝ)⁻¹) atTop (𝓝 c)) : p.coeff m = c := by
  have t := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  induction m generalizing p with
  | zero => exact p.coeff_zero_eq_eval_zero.trans (tendsto_nhds_unique ((p.continuous.tendsto 0).comp t) (by simpa [Function.comp_def] using h))
  | succ m ih =>
    obtain ⟨q, rfl⟩ : X ∣ p := X_dvd_iff.2 <| p.coeff_zero_eq_eval_zero.trans <| Eq.trans (tendsto_nhds_unique ((p.continuous.tendsto 0).comp t) <|
      ((t.pow (m + 1)).mul h).congr' ((eventually_ne_atTop 0).mono fun v n => by simp [n])) (by simp)
    exact (coeff_X_mul ..).trans (ih (h.congr' ((eventually_ne_atTop 0).mono fun v n => by rw [eval_mul, eval_X]; field_simp; ring)))

end SteinbergRankThree.Picard
