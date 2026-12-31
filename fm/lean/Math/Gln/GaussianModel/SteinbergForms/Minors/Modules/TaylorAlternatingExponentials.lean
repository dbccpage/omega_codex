import Gln.GaussianModel.SteinbergRankThree.Picard.TaylorMonoidPolynomialDerivatives

namespace SteinbergForms.Minors.Modules
open SteinbergRankThree.Picard Finset IsNilpotent Filter Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem coeff_of_le {s : Finset (κ → ℕ)} {f : (κ → ℕ) → ℝ} {C : ℝ} {d : ℕ}
    (h : ∀ᶠ t : κ → ℝ in 𝓝 0, (∀ i, 0 < t i) → |∑ γ ∈ s, f γ * ∏ i, t i ^ γ i| ≤ C * ∏ i, t i ^ d) (j a) : a < d → ∀ α ∈ s, α j = a → f α = 0 := by
  obtain ⟨δ, pos, h⟩ := Metric.eventually_nhds_iff.1 h
  induction a using Nat.strong_induction_on with | _ a ih
  intro lt α m eq
  let e := (Finsupp.equivFunOnFinite (α := κ) (M := ℕ)).symm
  suffices ∑ γ ∈ s with γ j = a, MvPolynomial.monomial (e γ) (f γ) = 0 by simpa [MvPolynomial.coeff_sum, m, eq] using congr(($this).coeff (e α))
  refine MvPolynomial.funext_set (fun _ => Set.Ioo 0 δ) (fun _ => Set.Ioo_infinite pos) fun t k => ?_
  have scale (x : ℝ) (γ : κ → ℕ) : ∏ i, ((if i = j then x else 1) * t i) ^ γ i = x ^ γ j * ∏ i, t i ^ γ i := by
    simp only [mul_pow, prod_mul_distrib]; simp
  have lim {f : ℝ → ℝ} (c : Continuous f) := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  refine .trans ?_ (abs_nonpos_iff.1 <| (le_of_tendsto_of_tendsto (lim (f := fun x => |∑ γ ∈ s, x ^ (γ j - a) * (f γ * ∏ i, t i ^ γ i)|) (by fun_prop))
    (lim (f := fun x => x ^ (d - a) * (C * ∏ i, t i ^ d)) (by fun_prop)) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun x ⟨p, q⟩ => ?_)).trans_eq
      (by simp [Nat.sub_ne_zero_of_lt lt]))
  · rw [map_sum, sum_filter]
    refine sum_congr rfl fun γ m => ?_
    obtain l | l | l := lt_trichotomy (γ j) a
    exacts [by simp [ih _ l (l.trans lt) γ m rfl], by simp [l, MvPolynomial.eval_monomial, e], by simp [l.ne', Nat.sub_ne_zero_of_lt l]]
  have mem (i) : (if i = j then x else 1) * t i ∈ Set.Ioo 0 δ := by obtain ⟨a, b⟩ := k i trivial; split_ifs <;> constructor <;> nlinarith
  have := h ((dist_pi_lt_iff pos).2 fun i => (Real.dist_0_eq_abs _).trans_lt ((abs_of_pos (mem i).1).trans_lt (mem i).2)) (mem · |>.1)
  simp only [scale] at this
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (this.trans_eq (by rw [← pow_mul_pow_sub x lt.le]; ring))) (pow_pos p a)
  rw [← abs_of_pos (pow_pos p a), ← abs_mul, mul_sum]
  refine congrArg _ (sum_congr rfl fun γ m => ?_)
  obtain l | l := lt_or_ge (γ j) a
  exacts [by simp [ih _ l (l.trans lt) γ m rfl], by rw [← pow_mul_pow_sub x l]; ring]

variable {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A] {E : κ → A} {x : A}

theorem exp_smul_eq {N : ℕ} (h : x ^ N = 0) (t : ℝ) : exp (t • x) = ∑ k ∈ range N, (t ^ k / k.factorial) • x ^ k := by
  rw [exp_eq_sum (k := N) (by simp [smul_pow, h])]
  simp [← Rat.cast_smul_eq_qsmul ℝ, smul_pow, smul_smul, div_eq_inv_mul]

variable (E) in
noncomputable def graphs (t : κ → ℝ) : A := ∏ i, (1 - exp (-t i • E i))

theorem map_prod_of_le (φ : A →ₗ[ℝ] ℝ) (nil : ∀ i, IsNilpotent (E i)) {d : ℕ} {c C : ℝ} {α : κ → ℕ} (p : ∀ i, α i ≠ 0)
    (h : ∀ᶠ t : κ → ℝ in 𝓝 0, (∀ i, 0 < t i) → |φ (graphs E t) - c * ∏ i, t i ^ d| ≤ C * ∏ i, t i ^ d) :
    ((∃ i, α i < d) → φ (∏ i, E i ^ α i) = 0) ∧ ((∀ i, α i = d) → |(-(-1) ^ d / d.factorial) ^ Fintype.card κ * φ (∏ i, E i ^ α i) - c| ≤ C) := by
  obtain ⟨N, n, k⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun i => (eventually_gt_atTop (α i)).and <|
    (eventually_ge_atTop _).mono fun _ l => pow_eq_zero_of_le l (nil i).choose_spec).exists
  let b (k : ℕ) : ℝ := (if k = 0 then 1 else 0) - (-1) ^ k / k.factorial
  have one (i) (t : ℝ) : 1 - exp (-t • E i) = ∑ k ∈ range N, (b k * t ^ k) • E i ^ k := by
    simp [exp_smul_eq (k i).2, b, sub_mul, sub_smul, n, neg_pow t, div_mul_eq_mul_div, -neg_smul]
  have all (t : κ → ℝ) : φ (∏ i, (1 - exp (-t i • E i))) =
      ∑ γ ∈ Fintype.piFinset fun _ : κ => range N, (∏ i, b (γ i)) * φ (∏ i, E i ^ γ i) * ∏ i, t i ^ γ i := by
    simp only [one, prod_univ_sum, map_sum, prod_smul, map_smul, prod_mul_distrib, smul_eq_mul, mul_right_comm _ (φ _)]
  simp only [graphs, all] at h
  have zero := coeff_of_le (C := C + |c|) (d := d) (h.mono fun t h p => (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub ..).trans (h p))).trans_eq
    (by rw [abs_mul, abs_of_pos (prod_pos fun i _ => pow_pos (p i) d), add_mul]))
  have m := Fintype.mem_piFinset.2 fun i => mem_range.2 (k i).1
  refine ⟨fun ⟨i, l⟩ => (mul_eq_zero.1 (zero i _ l α m rfl)).resolve_left (prod_ne_zero_iff.2 fun i _ => by simp [b, p, Nat.factorial_ne_zero]), fun e => ?_⟩
  obtain rfl := funext e
  let f (γ : κ → ℕ) := (∏ i, b (γ i)) * φ (∏ i, E i ^ γ i)
  have big (γ) (m : γ ∈ Fintype.piFinset fun _ : κ => range N) : f γ = 0 ∨ ∀ i, d ≤ γ i := or_iff_not_imp_left.2 fun n i => not_lt.1 (n <| zero i _ · γ m rfl)
  refine le_of_tendsto ((Continuous.tendsto' (f := fun x : ℝ => |∑ γ ∈ Fintype.piFinset fun _ : κ => range N, f γ * ∏ i, x ^ (γ i - d) - c|) (by fun_prop) 0 _
    ?_).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_iff.2 <| (((continuous_pi fun _ => continuous_id).tendsto 0).eventually h).mono
      fun x h (q : 0 < x) => ?_)
  · rw [sum_eq_single_of_mem _ m fun γ m n => (big γ m).elim (by simp [·]) fun l => have ⟨i, n⟩ := Function.ne_iff.1 n
      mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (zero_pow (Nat.sub_ne_zero_of_lt ((l i).lt_of_ne' n))))]
    simp only [f]; rw [prod_eq_pow_card (b := (-(-1) ^ d / d.factorial : ℝ)) fun i _ => by simp [b, p i, neg_div]]; simp
  have pos : 0 < ∏ _ : κ, x ^ d := by positivity
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ (h fun _ => q)) pos
  dsimp only [id]
  nth_rw 1 [← abs_of_pos pos]
  rw [← abs_mul, sub_mul, sum_mul]
  refine congrArg (|· - c * ∏ _ : κ, x ^ d|) (sum_congr rfl fun γ m => show f γ * _ * _ = f γ * _ from (big γ m).elim (by simp [·]) fun l => ?_)
  simp only [mul_assoc (f γ), ← prod_mul_distrib, pow_sub_mul_pow _ (l _)]

theorem mem_of_exp {V : Submodule ℝ A} {M : AddSubmonoid A} (nil : ∀ a ∈ M, IsNilpotent a) {ν} (m : ν ∈ M) (h : ∀ a ∈ M, exp (ν + a) ∈ V)
    (k : x ∈ Algebra.adjoin ℝ (M : Set A)) : x ∈ V := by
  let U : Submonoid A := ⟨⟨exp '' M, by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩; exact ⟨_, add_mem p q, exp_add_of_commute (.all ..) (nil a p) (nil b q)⟩⟩, 0, zero_mem M, exp_zero⟩
  let B := Algebra.adjoin ℝ (U : Set A)
  let _ : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ ℝ)
  have log (a) (m : a ∈ M) : a ∈ B := by
    let u : B := ⟨exp a, Algebra.subset_adjoin ⟨a, m, rfl⟩⟩
    have z : IsNilpotent (u - 1) := (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1 (isNilpotent_exp_sub_one (nil a m))
    obtain ⟨r, e⟩ := exists_log z.choose_spec
    replace z := (Commute.all _ r).isNilpotent_mul_right z
    exact eq_of_exp_eq (z.map B.val) (nil a m) ((map_exp z B.val).symm.trans congr(($e).1)) ▸ ((u - 1) * r).2
  have : exp (-ν) * x ∈ Subalgebra.toSubmodule B := B.mul_mem (by
    rw [← neg_one_smul ℝ, exp_smul_eq (nil ν m).choose_spec]
    exact sum_mem fun _ _ => B.smul_mem (pow_mem (log ν m) _) _) (Algebra.adjoin_le log k)
  rw [Algebra.adjoin_eq_span, U.closure_eq] at this
  simpa [← mul_assoc, exp_mul_exp_neg_self (nil ν m)] using (Submodule.span_le (p := V.comap (.mulLeft ℝ (exp ν)))).2
    (by rintro _ ⟨a, p, rfl⟩; simpa [exp_add_of_commute (.all ..) (nil ν m) (nil a p)] using h a p) this

end SteinbergForms.Minors.Modules
