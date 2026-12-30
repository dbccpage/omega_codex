import Gln.GaussianModel.SteinbergForms.Local.PointTubes

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Finset
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {x y : Roots ℂ_[ℓ]} {k : ℕ} {δ : ℝ} {c : ℚ_[ℓ]}

theorem p_prime : Nat.Prime ℓ := Fact.out

def poly (k : ℕ) (y x : Roots ℂ_[ℓ]) : ℂ_[ℓ] := ∏ a ∈ range (ℓ ^ k), ((x - (a : ℚ_[ℓ]) • y) ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1)

omit [SteinbergRankThree.Datum] in
theorem prod_range_mul {M : Type} [CommMonoid M] (f : ℕ → M) (m n : ℕ) : ∏ a ∈ range (m * n), f a = ∏ b ∈ range n, ∏ a ∈ range m, f (m * b + a) := by
  induction n with
  | zero => simp
  | succ n i => rw [mul_add_one, prod_range_add, i, prod_range_succ]

omit [SteinbergRankThree.Datum] in
theorem prod_le_pow {α : Type} {s : Finset α} {f : α → ℝ} (p : ∀ a, 0 ≤ f a) (h : ∀ a ∈ s, f a ≤ δ) : ∏ a ∈ s, f a ≤ δ ^ s.card := by
  rw [← prod_const]; gcongr with a m; exacts [fun a _ => p a, h a m]

omit [SteinbergRankThree.Datum] in
theorem max_prod {f : ℕ → ℝ} {r : ℝ} (p : ∀ a, 0 ≤ f a) (q : 0 ≤ r) (h : ∀ a, max (f a) δ = max r δ) (m) : max (∏ a ∈ range m, f a) (δ ^ m) = max (r ^ m) (δ ^ m) := by
  refine max_eq_max.2 ((lt_or_ge δ r).imp (fun l => ?_) fun l => ⟨?_, by gcongr⟩)
  · simp [fun a => (max_eq_max.1 (h a)).resolve_right fun k => l.not_ge k.2]
  · simpa using prod_le_pow (s := range m) (δ := δ) p fun a _ => by simpa [l] using h a

theorem poly_le_one (k y x) : ‖poly k y x‖ ≤ 1 := by
  grw [poly, norm_prod, prod_le_pow (by simp) fun _ _ => (norm_apply_sub_one_lt ..).le, one_pow]

theorem poly_succ (k y x) : poly (k + 1) y x = ∏ a ∈ range ℓ, poly k y ((ℓ : ℚ_[ℓ])⁻¹ • (x - (a : ℚ_[ℓ]) • y)) := by
  rw [poly, pow_succ' ℓ, prod_range_mul, Finset.prod_comm]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  rw [pow_succ', ← Roots.smul_apply]; congr 2
  have := p_ne; push_cast; match_scalars <;> field_simp; ring

theorem nat_le (a : ℕ) : ‖(a : ℚ_[ℓ])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ..

theorem max_poly (h : (ℓ : ℝ)⁻¹ ^ ℓ ^ k ≤ ‖y‖) (x) : max ‖poly k y x‖ ‖y‖ = max ‖x‖ ‖y‖ := by
  rw [← norm_root_pow k y, pow_le_pow_iff_left₀ inv_p_pos.le (norm_nonneg _) (NeZero.ne _)] at h
  rw [← norm_root_pow k y, ← norm_root_pow k x, poly, norm_prod]
  refine max_prod (by simp) (norm_nonneg _) (fun a => ?_) _
  have := congr(max $(((ℓ : ℚ_[ℓ])⁻¹ ^ k • (x - (a : ℚ_[ℓ]) • y)).max_norm) ‖(ℓ : ℚ_[ℓ])⁻¹ ^ k • y‖)
  rw [max_assoc, max_assoc, max_eq_right h, Roots.smul_apply, mul_one] at this
  exact this.trans (max_of_near (by rw [smul_sub, sub_sub_cancel_left, norm_neg, smul_comm]; exact smul_le (nat_le a) _))

theorem norm_le_of_poly {R : ℝ} (l : (ℓ : ℝ)⁻¹ ≤ R) (b : ‖y‖ ≤ R) (h : ‖poly k y x‖ ≤ R) : ‖x‖ ≤ R := not_lt.1 fun o => h.not_gt <| o.trans_eq <| by
  rw [poly, norm_prod, prod_eq_pow_card (b := ‖(ℓ : ℚ_[ℓ])⁻¹ ^ k • x‖), card_range, norm_root_pow]
  intro a _
  have e : ‖x - (a : ℚ_[ℓ]) • y‖ = ‖x‖ := norm_eq_of_near (by grw [sub_sub_cancel_left, norm_neg, smul_le (nat_le a), b]; exact o)
  rw [← norm_root_pow k, ← norm_root_pow k x, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne _)] at e
  have := max_eq_max.1 ((ℓ : ℚ_[ℓ])⁻¹ ^ k • (x - (a : ℚ_[ℓ]) • y)).max_norm
  rw [Roots.smul_apply, mul_one, e] at this
  exact this.resolve_right fun h => o.not_ge (by grw [← norm_root_pow k, h.2, pow_le_of_le_one inv_p_pos.le inv_p_lt.le (NeZero.ne _), l])

theorem smul_le_iff (h : y ≠ 0) : ‖c • y‖ ≤ ‖y‖ ↔ ‖c‖ ≤ 1 := ⟨fun l => not_lt.1 fun o => l.not_gt <| by
  rw [Roots.norm_smul (norm_pos_iff.1 (one_pos.trans o))]
  exact Real.self_lt_rpow_of_lt_one (norm_pos_iff.2 h) y.norm_lt_one (inv_lt_one_of_one_lt₀ o), (smul_le · _)⟩

theorem leg_sub (h : y ≠ 0) (x : Roots ℂ_[ℓ]) (c : ℚ_[ℓ]) : y.leg (fn (x - c • y)) = y.leg (fn x) := by
  rw [sub_eq_add_neg, map_add fn]; exact Valuation.map_add_supp _ _ ((leg_eq_zero h).2 ⟨-c, by simp⟩)

theorem inv_rpow_size (h : y ≠ 0) : (ℓ : ℝ)⁻¹ ^ y.size = ‖y‖ ^ (1 - (ℓ : ℝ)⁻¹) := by
  rw [Real.inv_rpow p_pos.le, ← Real.rpow_neg p_pos.le, size, neg_mul, neg_neg, mul_comm, Real.rpow_mul p_pos.le, Real.rpow_logb p_pos one_lt_p.ne' (norm_pos_iff.2 h)]

theorem poly_near_leg (z : y ≠ 0) (h : (ℓ : ℝ)⁻¹ ^ ℓ ^ k ≤ ‖y‖) (j : ℕ) (l : ‖x‖ ≤ ‖y‖) :
    ‖y‖ ^ ℓ * ‖poly (k + j) y x‖ ≤ max (y.leg (fn x) : ℝ) (((ℓ : ℝ)⁻¹ ^ y.size) ^ j) ∧ ‖y‖ ^ ℓ * y.leg (fn x) ≤ max ‖poly (k + j) y x‖ (((ℓ : ℝ)⁻¹ ^ y.size) ^ j) := by
  have y1 := y.norm_lt_one.le
  have L {x : Roots ℂ_[ℓ]} (l : ‖x‖ ≤ ‖y‖) : (y.leg (fn x) : ℝ) ≤ 1 := le_trans (leg_le z l) y1
  induction j generalizing x with
  | zero => constructor <;> apply le_max_of_le_right; exacts [by grw [poly_le_one, y1]; simp, by grw [L l, y1]; simp]
  | succ j I =>
    have E {x} (o : ‖y‖ < ‖x‖) : ‖poly (k + j) y x‖ = ‖x‖ := (max_eq_max.1 (max_poly ((pow_le_pow_of_le_one inv_p_pos.le inv_p_lt.le
      (Nat.pow_le_pow_right p_prime.pos (by simp))).trans h) x)).resolve_right fun k => o.not_ge k.2
    have S (x : Roots ℂ_[ℓ]) : (y.leg (fn x) : ℝ) = (ℓ : ℝ)⁻¹ ^ y.size * y.leg (fn ((ℓ : ℚ_[ℓ])⁻¹ • x)) := by
      rw [← Padic.norm_p, ← leg_smul z, fn.map_smul, smul_inv_smul₀ p_ne]
    have t := Real.rpow_pos_of_pos inv_p_pos y.size
    by_cases! H : ∃ a ∈ range ℓ, ‖(ℓ : ℚ_[ℓ])⁻¹ • (x - (a : ℚ_[ℓ]) • y)‖ ≤ ‖y‖
    · obtain ⟨a, m, H⟩ := H
      have P : ‖poly (k + (j + 1)) y x‖ = (ℓ : ℝ)⁻¹ ^ y.size * ‖poly (k + j) y ((ℓ : ℚ_[ℓ])⁻¹ • (x - (a : ℚ_[ℓ]) • y))‖ := by
        rw [← add_assoc, poly_succ, norm_prod, ← prod_erase_mul _ _ m, prod_eq_pow_card (b := ‖y‖ ^ (ℓ : ℝ)⁻¹), card_erase_of_mem m, card_range,
          inv_rpow_size z, ← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_pred p_prime.pos, mul_sub_one, inv_mul_cancel₀ p_pos.ne']
        intro b i
        have u : ‖(ℓ : ℚ_[ℓ])⁻¹ * (a - b : ℤ)‖ = ℓ := by
          rw [norm_mul, (Padic.norm_int_le_one _).eq_of_not_lt fun l => ?_]; · simp
          rw [mem_erase, mem_range] at *
          have := Int.eq_zero_of_abs_lt_dvd (Padic.norm_intCast_lt_one_iff.1 l) (by rw [abs_lt]; omega); omega
        have o := (smul_le_iff z).not.2 (u ▸ one_lt_p).not_ge
        rw [not_le] at o
        have e := norm_eq_of_near (x := (ℓ : ℚ_[ℓ])⁻¹ • (x - (b : ℚ_[ℓ]) • y)) (lt_of_eq_of_lt (congrArg _ (by push_cast; module)) (H.trans_lt o))
        rw [E (e ▸ o), e, Roots.norm_smul (norm_pos_iff.1 (u ▸ p_pos)), u]
      rw [P, ← leg_sub z x a, S (_ - _)]
      simpa only [pow_succ' _ j, ← mul_max_of_nonneg _ _ t.le, mul_left_comm (‖y‖ ^ ℓ), mul_le_mul_iff_right₀ t] using I H
    constructor <;> apply le_max_of_le_left
    · have : ‖y‖ ≤ y.leg (fn ((ℓ : ℚ_[ℓ])⁻¹ • x)) := le_of_not_ge fun o => by
        obtain ⟨c, e⟩ := exists_of_leg_le z o
        have i : ‖ℓ * c‖ ≤ 1 := (smul_le_iff z).1 (by
          simpa [smul_sub, mul_smul, NeZero.ne] using sub_le l ((smul_le (nat_le ℓ) _).trans e))
        obtain ⟨a, m, d⟩ := PadicInt.exists_mem_range ⟨_, i⟩
        replace d : ‖ℓ * c - a‖ < 1 := PadicInt.mem_nonunits.1 d
        refine (H a (mem_range.2 m)).not_ge (le_of_eq_of_le (congrArg _ ?_) (add_le e (smul_le (c := (ℓ : ℚ_[ℓ])⁻¹ * (ℓ * c - a)) ?_ y)))
        · have := p_ne; match_scalars <;> field_simp; ring
        · grw [norm_mul, (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p := ℓ) (ℓ * c - a) (-1)).2 (by simpa)]; simp [NeZero.ne]
      grw [poly_le_one, mul_one, S, ← this, pow_le_pow_of_le_one (norm_nonneg _) y1 p_prime.two_le, sq, inv_rpow_size z]
      gcongr; exact Real.self_le_rpow_of_le_one (norm_nonneg _) y1 (by simp)
    · grw [L l, mul_one, ← add_assoc, poly_succ, norm_prod]
      refine le_of_eq_of_le (b := ∏ _ ∈ range ℓ, ‖y‖) (by simp) ?_
      gcongr with a m; exact (E (H a m)).symm ▸ (H a m).le

theorem prod_sub_le {α : Type} (s : Finset α) {f g : α → ℂ_[ℓ]} (p : 0 ≤ δ) (a : ∀ i, ‖f i‖ ≤ 1) (b : ∀ i, ‖g i‖ ≤ 1) (h : ∀ i, ‖f i - g i‖ ≤ δ) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ δ := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ k =>
    rw [prod_cons, prod_cons, show ∀ a b c d : ℂ_[ℓ], a * b - c * d = a * (b - d) + d * (a - c) from fun _ _ _ _ => by ring]
    exact add_le (by grw [norm_mul, a, k, one_mul]) (by grw [norm_mul, norm_prod, prod_le_pow (by simp) fun i _ => b i, h]; simp)

theorem poly_near_graph {x' : Roots ℂ_[ℓ]} {i : ℕ} (e : ‖c‖ = (ℓ : ℝ)⁻¹ ^ i) (l : i ≤ k) (a : ‖(x - x') ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ δ)
    (b : ‖(y - c • unity : Roots ℂ_[ℓ]) ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ δ) : max ‖poly k y x‖ (δ ^ ℓ ^ i) = max (‖x' c⁻¹ - 1‖ ^ ℓ ^ i) (δ ^ ℓ ^ i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [poly, pow_add ℓ, prod_range_mul, norm_prod]
  set t := (ℓ : ℚ_[ℓ])⁻¹ ^ (j + i)
  have q := p_pos
  have N : ‖c * t‖ = (ℓ : ℝ) ^ j := by simp only [norm_mul, e, t, norm_pow, norm_inv, Padic.norm_p, inv_pow, inv_inv, pow_add]; field_simp
  have P : IsPrimitiveRoot ((unity : Roots ℂ_[ℓ]) (c * t)) (ℓ ^ j) := by
    have H (m : ℕ) : (unity : Roots ℂ_[ℓ]) (c * t) ^ m = 1 ↔ ℓ ^ j ∣ m := by
      rw [← apply_nat_mul, unity_eq_one, norm_mul, N, ← le_div_iff₀ (by positivity), ← Int.natCast_dvd_natCast]
      simpa using Padic.norm_int_le_pow_iff_dvd (p := ℓ) m j
    exact ⟨(H _).2 dvd_rfl, fun m => (H m).1⟩
  refine max_prod (fun _ => norm_nonneg _) (norm_nonneg _) (fun m => ?_) _
  rw [max_of_near (prod_sub_le _ (g := fun a => (x' - ((ℓ ^ j * m + a : ℕ) : ℚ_[ℓ]) • c • unity : Roots ℂ_[ℓ]) t - 1) ((norm_nonneg _).trans a)
    (fun _ => (norm_apply_sub_one_lt ..).le) (fun _ => (norm_apply_sub_one_lt ..).le) fun d => ?_)]
  · congr 1
    have E := congr(‖Polynomial.eval (x' t) $(X_pow_sub_C_eq_prod P (NeZero.pos _) (one_pow _))‖)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_one, norm_prod] at E
    have n : ‖((ℓ ^ j : ℕ) : ℚ_[ℓ]) * t‖ = ‖c⁻¹‖ := by
      simp only [Nat.cast_pow, norm_mul, e, t, norm_pow, norm_inv, Padic.norm_p, inv_pow, inv_inv, pow_add]; field_simp
    rw [(apply_le x' n.ge).antisymm (apply_le x' n.le), apply_nat_mul, E, norm_prod]
    refine prod_congr rfl fun a _ => ?_
    rw [norm_sub_apply, Roots.smul_apply, apply_nat_mul, Roots.smul_apply, pow_add, pow_mul, P.pow_eq_one, one_pow, one_mul]
  · rw [sub_sub_sub_cancel_right, ← norm_sub_apply, sub_sub_sub_comm, ← smul_sub, norm_sub_apply, ← sub_sub_sub_cancel_right _ _ 1]
    exact sub_le a (by grw [Roots.smul_apply, apply_nat_mul, pow_sub_one_le (norm_apply ..).le, b])

end SteinbergForms.Local
