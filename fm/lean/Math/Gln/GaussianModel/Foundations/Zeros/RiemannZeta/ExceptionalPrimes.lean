import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.PrimeCounting

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
variable {μ : Measure ℝ} {C α ξ : ℝ} {p q : ℕ}

def Atoms (μ : Measure ℝ) (C ℓ : ℝ) : Prop := ∀ j : ℕ, 0 < j → .ofReal (ℓ * (1 - C * exp (-(j * ℓ)))) ≤ μ {j * ℓ}

def primeLogs : Set ℝ := (fun p : ℕ => log p) '' {p | p.Prime}

theorem measurableSet_primeLogs : MeasurableSet primeLogs := ((to_countable _).image _).measurableSet

def multiples (p : ℕ) : Set ℝ := {ξ | ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ a * ξ = b * log p}

theorem multiples_unique (hp : p.Prime) (hq : q.Prime) : ξ ∈ multiples p → ξ ∈ multiples q → p = q := by
  rintro ⟨a, b, a₀, b₀, e⟩ ⟨c, d, c₀, d₀, f⟩
  have := hp.pos
  have := hq.pos
  have : (p : ℝ) ^ (b * c) = q ^ (a * d) := log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) (by
    simp only [log_pow, Nat.cast_mul]; linear_combination a * f - c * e)
  exact (hp.pow_inj' hq (mul_ne_zero b₀ c₀) (mul_ne_zero a₀ d₀) (mod_cast this)).1

theorem eventually_mass (μ : Measure ℝ) (C₀ : 0 ≤ C) : ∀ᶠ X in atTop, ∀ (p k : ℕ) (ℓ : ℝ), log p = k * ℓ → k ≠ 1 → Atoms μ C ℓ →
    log p ∈ Ioc X (2 * X) → .ofReal (log p / 16) ≤ μ (multiples p ∩ Icc (X / 4) X) := by
  filter_upwards [eventually_gt_atTop 0, ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const four_pos)).const_mul C).eventually_le_const
    (show _ < (1 / 2 : ℝ) by simp)] with X X₀ (small : C * exp (-(X / 4)) ≤ _) p k ℓ e k₁ atoms ⟨a, b⟩
  have k₀ : k ≠ 0 := by rintro rfl; rw [e] at a; simp at a; linarith
  have two : (2 : ℝ) ≤ k := mod_cast (by omega : 2 ≤ k)
  have ℓ₀ : 0 < ℓ := by nlinarith
  have short : ℓ ≤ X := by nlinarith
  have u := (le_div_iff₀ ℓ₀).1 (Nat.floor_le (div_pos X₀ ℓ₀).le)
  have v := (div_lt_iff₀ ℓ₀).1 (Nat.lt_floor_add_one (X / ℓ))
  have w : (1 : ℝ) ≤ ⌊X / ℓ⌋₊ := mod_cast Nat.floor_pos.2 ((one_le_div ℓ₀).2 short)
  generalize ⌊X / ℓ⌋₊ = n at u v w
  have mem {j : ℕ} (m : j ∈ Finset.Ioc (n / 2) n) : 0 < j ∧ j * ℓ ∈ Icc (X / 4) X := by
    rw [Finset.mem_Ioc] at m
    have : (n : ℝ) ≤ 2 * j := mod_cast (by omega : n ≤ 2 * j)
    exact ⟨by omega, by nlinarith, by grw [m.2, u]⟩
  refine le_trans ?_ (measure_mono (s := ((Finset.Ioc (n / 2) n).image fun j : ℕ => j * ℓ : Finset ℝ)) ?_)
  · rw [← sum_measure_singleton, Finset.sum_image fun _ _ _ _ => by simp [ℓ₀.ne']]
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (.ofReal (ℓ / 2)) fun j m => le_trans (ENNReal.ofReal_le_ofReal ?_) (atoms j (mem m).1))
    · have : (n : ℝ) ≤ 2 * (n - n / 2 : ℕ) := mod_cast (by omega : n ≤ 2 * (n - n / 2))
      rw [← ENNReal.ofReal_nsmul, Nat.card_Ioc, nsmul_eq_mul]; gcongr ENNReal.ofReal ?_; nlinarith
    · grw [← (mem m).2.1, small]; linarith
  · rw [Finset.coe_image]
    rintro _ ⟨j, m, rfl⟩
    exact ⟨⟨k, j, k₀, (mem m).1.ne', by rw [e]; ring⟩, (mem m).2⟩

theorem add_windows {δ K : ℝ} (α₀ : 0 < α) (δ₀ : 0 < δ) (K₀ : 0 ≤ K) (h : ∀ᶠ x in atTop, μ (Icc (x - δ) x) ≤ .ofReal (K * exp (α * x))) :
    ∃ K ≥ 0, ∀ᶠ x in atTop, μ (Icc (x / 4) x) ≤ .ofReal (K * exp (α * x)) := by
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  have : 0 < 1 - exp (-(α * δ)) := by simp; positivity
  refine ⟨K / (1 - exp (-(α * δ))), by positivity, (eventually_gt_atTop (4 * a)).mono fun x l =>
    (measure_mono (t := Ioc a x) fun y m => ⟨by linarith [m.1], m.2⟩).trans ?_⟩
  obtain ⟨n, le⟩ := Archimedean.arch (x - a) δ₀
  clear l
  induction n generalizing x with
  | zero => rw [Ioc_eq_empty_of_le (by simpa using le)]; simp
  | succ n ih =>
    obtain l | l := le_total x a
    · simp [l]
    grw [Ioc_subset_Ioc_union_Icc (b := x - δ), measure_union_le, h x l, ih _ (by rw [succ_nsmul] at le; linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity), mul_sub, sub_eq_add_neg (α * x), exp_add]
    exact le_of_eq (congrArg _ (by field_simp; ring))

open scoped Classical in
def loss (μ : Measure ℝ) (C : ℝ) (p : ℕ) : ℝ := (if Atoms μ C (log p) then 0 else log p) + C * (log p / p)

theorem loss_nonneg (C₀ : 0 ≤ C) : 0 ≤ loss μ C p := by unfold loss; positivity

theorem le_loss (C₀ : 0 ≤ C) (hp : p.Prime) {j : ℕ} (j₀ : 0 < j) (fin : μ {j * log p} ≠ ⊤) : log p - μ.real {j * log p} ≤ loss μ C p := by
  have := hp.pos
  unfold loss; split_ifs with h
  · grw [Measure.real, ← (ENNReal.ofReal_le_iff_le_toReal fin).1 (h j j₀), ← Nat.one_le_cast.2 j₀, one_mul, exp_neg, exp_log (by positivity)]
    exact le_of_eq (by ring)
  · exact (sub_le_self _ measureReal_nonneg).trans (le_add_of_nonneg_right (by positivity))

theorem mertens_isBigO (α₀ : 0 < α) : (fun x => ∑ p ∈ upTo x, log p / p) =O[atTop] fun x => exp (α * x) := by
  obtain ⟨C, h⟩ := mertens_primes
  refine .trans (.of_bound 2 ?_) (isLittleO_pow_exp_pos_mul_atTop 1 α₀).isBigO
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop C] with x a b
  have := (le_abs_self _).trans (h _ (one_le_exp a))
  rw [log_exp] at this
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), upTo]; linarith

theorem halve (C₀ : 0 ≤ C) (α₀ : 0 < α) (per : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (ℓ : ℝ) (k : ℕ), log p = k * ℓ ∧ Atoms μ C ℓ)
    (room : ∃ K ≥ 0, ∀ᶠ x in atTop, μ.restrict primeLogsᶜ (Icc (x / 4) x) ≤ .ofReal (K * exp (α * x)))
    (h : (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (α * x)) :
    (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (α / 2 * x) := by
  classical
  obtain ⟨K, K₀, room⟩ := room
  obtain ⟨N, per⟩ := eventually_atTop.1 per
  have T := tendsto_id.atTop_div_const (two_pos (α := ℝ))
  refine (IsBigO.of_norm_eventuallyLE ?_).trans ((((h.comp_tendsto T).congr_right fun x => congrArg exp (by simp; ring)).add
    (isBigO_const_mul_self (16 * K) _ _)).add ((mertens_isBigO (half_pos α₀)).const_mul_left C))
  filter_upwards [T.eventually (room.and ((eventually_mass μ C₀).and (eventually_ge_atTop (log N))))] with x ⟨room, mass, far⟩
  simp only [id, Function.comp] at room mass far ⊢
  rw [norm_of_nonneg (Finset.sum_nonneg fun _ _ => loss_nonneg C₀), ← Finset.sum_inter_add_sum_sdiff _ (upTo (x / 2)), add_assoc]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => loss_nonneg C₀) ?_
  simp only [loss, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine add_le_add ?_ (by gcongr; exact Finset.sdiff_subset)
  set s := {p ∈ upTo x \ upTo (x / 2) | ¬Atoms μ C (log (p : ℕ))}
  have mem {p} (m : p ∈ s) : p.Prime ∧ log p ∈ Ioc (x / 2) (2 * (x / 2)) ∧ ¬Atoms μ C (log p) := by
    simp only [s, Finset.mem_filter, Finset.mem_sdiff, mem_upTo] at m; grind
  rw [mul_assoc, ← div_le_iff₀' (by simp), Finset.sum_div, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  calc _ ≤ ∑ p ∈ s, μ (multiples p ∩ Icc (x / 2 / 4) (x / 2)) := Finset.sum_le_sum fun p m => ?_
    _ = μ (⋃ p ∈ s, multiples p ∩ Icc (x / 2 / 4) (x / 2)) := (measure_biUnion_finset
      (fun p a q b ne => disjoint_left.2 fun _ u v => ne (multiples_unique (mem a).1 (mem b).1 u.1 v.1))
      fun p _ => .inter (by unfold multiples; measurability) measurableSet_Icc).symm
    _ ≤ μ.restrict primeLogsᶜ (Icc (x / 2 / 4) (x / 2)) := ?_
    _ ≤ _ := room.trans_eq (by ring_nf)
  · obtain ⟨hp, m, bad⟩ := mem m
    obtain ⟨ℓ, k, e, atoms⟩ := per p (le_of_not_ge fun l => (far.trans_lt m.1).not_ge (log_le_log (mod_cast hp.pos) (mod_cast l))) hp
    exact mass p k ℓ e (by rintro rfl; simp [e, atoms] at bad) atoms m
  · rw [Measure.restrict_apply measurableSet_Icc]
    refine measure_mono (iUnion₂_subset fun p m ξ u => ⟨u.2, ?_⟩)
    rintro ⟨q, hq, rfl⟩
    obtain rfl := multiples_unique (mem m).1 hq u.1 ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    exact (mem m).2.1.1.not_ge u.2.2

theorem loss_isBigO (C₀ : 0 ≤ C) : (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (1 * x) := by
  refine (IsBigO.of_norm_le fun x => ?_).trans ((isBigO_const_mul_self (log 4) _ _).add ((mertens_isBigO one_pos).const_mul_left C))
  grw [norm_of_nonneg (Finset.sum_nonneg fun _ _ => loss_nonneg C₀), one_mul, ← Chebyshev.theta_le_log4_mul_x (exp_nonneg x)]
  simp only [loss, Finset.sum_add_distrib, ← Finset.mul_sum, add_le_add_iff_right]
  exact Finset.sum_le_sum fun p _ => by split_ifs <;> simp [log_natCast_nonneg]

theorem summable_loss (C₀ : 0 ≤ C) (fin : ∀ ξ > 0, μ {ξ} ≠ ⊤) (h : (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (1 / 2 / 2 * x)) :
    Summable fun n : ℕ => max (ArithmeticFunction.vonMangoldt n - μ.real {log n}) 0 / √n := by
  have L := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun p => if p.Prime then loss μ C p else 0) (r := 1 / 2 / 2) (s := 1 / 2)
    ((h.comp_tendsto (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr'
      ((eventually_gt_atTop 0).mono fun n p => by simp [upTo, exp_log (Nat.cast_pos.2 p), Finset.sum_filter]; rfl)
      ((eventually_gt_atTop 0).mono fun n p => by simp [rpow_def_of_pos (Nat.cast_pos.2 p), mul_comm]))
    (fun _ => ite_nonneg (loss_nonneg C₀) le_rfl) (by positivity) (by norm_num)
  have nonneg (p : ℕ) := loss_nonneg (μ := μ) (p := p) C₀
  have P : Summable fun p : Nat.Primes => loss μ C p / √p.1 := (L.norm.comp_injective Nat.Primes.coe_nat_injective).congr fun p => by
    simp [LSeries.norm_term_eq, p.2, p.2.ne_zero, sqrt_eq_rpow, abs_of_nonneg (nonneg _), -LSeries.term_of_ne_zero]
  refine ((Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective).summable_iff fun n m => ?_).1
    ((P.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_sqrt_two))
      (fun p => div_nonneg (nonneg _) (sqrt_nonneg _)) fun _ => by positivity).of_nonneg_of_le (fun _ => by dsimp; positivity) fun ⟨p, j⟩ => ?_)
  · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (by simpa using m : ¬IsPrimePow n)]
  have := p.2.log_pos
  have := nonneg p
  simp only [Function.comp, Nat.Primes.coe_prodNatEquiv_apply, Nat.cast_pow, log_pow, ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime p.2]
  rw [inv_pow, ← div_eq_mul_inv, div_div, pow_succ', sqrt_mul (by positivity)]
  have := p.2.pos
  gcongr
  · exact max_le (le_loss C₀ p.2 j.succ_pos (fin _ (by positivity))) (nonneg _)
  · refine le_sqrt_of_sq_le ?_
    rw [pow_right_comm, sq_sqrt zero_le_two]; gcongr; exact mod_cast p.2.two_le

end GaussianFoundations.Zeros.Zeta
