import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Levi
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.ConstantTerm

noncomputable section

open NumberField Filter Real Finset MeasureTheory
open FontaineMazurTheory.Automorphy.Hecke hiding degree_mul degree_dual degree_one degree_levi
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K] {n d N m : ℕ} {M : ℝ} {F : G K n → ℂ}

def truncated (n : ℕ) (b : Place K → Fin d → ℂ) (x : ℝ) : Alg (G K n) := push dual (weighted n b 1 x)

theorem truncated_mem {b : Place K → Fin d → ℂ} (h : Omits N b) (x : ℝ) : truncated n b x ∈ algebra K n N :=
  dual_mem_algebra (weighted_mem h _ _)

variable (K n d) in
theorem exists_hasMass_truncated : ∃ C ≥ (0 : ℝ), ∀ N (b : Place K → Fin d → ℂ), Omits N b → (∀ v i, ‖b v i‖ ≤ 1) → ∀ x ≥ 1,
    HasMass (dual '' {r | r ∈ away K n N ∧ IsIntegral r.val ∧ 0 ≤ degree r}) (exp (C * x)) (truncated n b x) := by
  obtain ⟨C, hC⟩ := exists_hasMass_weighted (K := K) (n := n) (k := d)
  refine ⟨2 * C, by positivity, fun N b om le x hx => HasMass.mono
    ((hC N b 1 1 x om le (by simp) (by linarith)).push dual fun r hr => ?_) subset_rfl ?_⟩
  · exact ⟨r, ⟨hr.1, hr.2.1, hr.2.2.1.1⟩, rfl⟩
  · rw [one_mul, exp_le_exp]; nlinarith [C.cast_nonneg (α := ℝ)]

theorem exists_sum_of_hasMass {S : Set (G K n)} {t : Alg (G K n)} (h : HasMass S M t) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (r : ι → G K n), (∀ i, r i ∈ S) ∧ ∀ F g, act t F g = ∑ i, c i * F (g * r i) := by
  obtain ⟨ι, _, c, r, mem, -, rfl⟩ := h
  exact ⟨ι, inferInstance, c, r, mem, by simp⟩

private theorem oscillation_exp_degree_mul {σ R : ℝ} (hN : ∀ u ∈ near K n N, |σ * degree u| ≤ N * displacement u) (osc : HasOscillation N m M F)
    (supp : ∀ g, F g ≠ 0 → σ * degree g ≤ R) : HasOscillation N m (exp (R + 5 * m) * M) fun g => exp (σ * degree g) * F g := by
  have bound {m M R} {F : G K n → ℂ} (osc : HasOscillation N m M F) (supp : ∀ g, F g ≠ 0 → σ * degree g ≤ R) (g) :
      ‖exp (σ * degree g) * F g‖ ≤ exp (R + 5 * m) * M := by
    by_cases h : F g = 0
    · simpa [h] using mul_nonneg (exp_nonneg _) osc.nonneg
    refine norm_mul_le_of_le ?_ (osc.norm_le g)
    rw [Complex.norm_of_nonneg (exp_nonneg _), exp_le_exp]
    exact le_add_of_le_of_nonneg (supp g h) (by positivity)
  induction m generalizing M F R with
  | zero => exact bound osc supp
  | succ m ih =>
    refine ⟨bound osc supp, fun u hu => ?_⟩
    have one := (hN u hu).trans hu.2
    have e₁ := (abs_exp_sub_one_le one).trans (mul_le_mul_of_nonneg_left (hN u hu) zero_le_two)
    have e₂ : |exp (σ * degree u)| ≤ 3 := by rw [abs_exp]; linarith [le_of_abs_le e₁, hu.2]
    have M0 := osc.nonneg; have := displacement_nonneg u
    refine (ih (R := R + 1) (((osc.2 u hu).const_mul (exp (σ * degree u))).add
      ((osc.of_le m.le_succ).const_mul (exp (σ * degree u) - 1 : ℝ))) fun g hg => ?_).congr (fun g => ?_) ?_
    · by_cases h : F g = 0
      · have := supp (g * u) fun k => by simp [h, k] at hg
        rw [degree_mul] at this; linarith [(abs_le.1 one).1]
      · linarith [supp g h]
    · simp only [degree_mul, mul_add, exp_add]; push_cast; ring
    · simp only [Complex.norm_real, norm_eq_abs]
      grw [e₁, e₂, show R + 5 * (m + 1 : ℕ) = R + 1 + 5 * m + 4 by push_cast; ring, exp_add _ 4, ← add_one_le_exp 4]
      linarith

variable {b : ℕ → Place K → Fin d → ℂ} (le : ∀ N v i, ‖b N v i‖ ≤ 1) (omits : ∀ N, Omits N (b N))
include le omits

private theorem eventually_levi {l : ℕ} (small : SmallOperators b l) : ∀ᶠ c₀ : ℝ in atTop, ∀ k c : ℕ, ∀ᶠ m in atTop,
    ∀ᶠ N : ℕ in divisible, ∀ (F : G K (k + l) → ℂ) (x : G K k) (y : G K l), IsAutomorphic F → HasOscillation (N ^ 7) m (exp (c * log N)) F →
      |degree x| ≤ c * log N → degree y ≤ c * log N → DegreeGE (-log N) (constantTerm k F) →
      (∀ x' y', constantTerm k F (levi (x', y')) ≠ 0 → -log N ≤ degree x' ∧ degree y' + c₀ * log N ≤ degree y) →
      ‖lower (b N) (constantTerm k F) (levi (x, y))‖ ≤ 1 := by
  obtain ⟨c₁, small⟩ := small 7 (by norm_num)
  filter_upwards [eventually_ge_atTop (c₁ : ℝ)] with c₀ hc₀ k c
  obtain ⟨C, -, mass⟩ := exists_hasMass_truncated K k d
  let A : ℝ := l * c / 2 + k * (c + 1) / 2 + 1 + c
  obtain ⟨B, hB⟩ := exists_nat_ge (C * (c + 1) + A + (k + l) * c / 2)
  obtain ⟨m₀, small⟩ := small B (2 * c + 1)
  filter_upwards [eventually_gt_atTop m₀] with m hm
  filter_upwards [small, Geometry.eventually_le_log (5 * m), Geometry.eventually_le_log 1, eventually_ge_nat 1,
    (tendsto_pow_divisible (c := 7) (by simp)).eventually (divisible_le_atTop
      (eventually_abs_degree_near_le K l (ε := (|-(k / 2 : ℝ)| + 1)⁻¹) (by positivity)))]
    with N small Lm L1 pos near F x y aut osc hx hy ge supp
  have cont := osc.continuous (by omega) (by positivity)
  have hasOscillation_comp_mean := osc.constantTerm cont k
  have k0 := k.cast_nonneg (α := ℝ); have l0 := l.cast_nonneg (α := ℝ); have c0 := c.cast_nonneg (α := ℝ)
  obtain ⟨hx', hx⟩ := abs_le.1 hx
  have inner (x' : G K k) (hx' : degree x' ≤ c * log N) :
      ‖lower (b N) (fun y' => descend 1 (constantTerm k F) (x', y')) y‖ ≤ exp (A * log N) * exp (-(B * log N)) := by
    have low {y'} (h : constantTerm k F (levi (x', y')) ≠ 0) : -((c + 1) * log N) ≤ degree y' := by
      have := ge _ h
      rw [degree_levi] at this; linarith
    have o : HasOscillation (N ^ 7) m (exp (A * log N)) fun y' => descend 1 (constantTerm k F) (x', y') := by
      refine ((oscillation_exp_degree_mul (σ := -(k / 2)) (R := k * (c + 1) / 2 * log N) (fun u hu => ?_) (hasOscillation_comp_mean.levi_right x')
        fun y' h => by nlinarith [low h]).const_mul (exp (l * degree x' / 2))).congr (fun y' => ?_) ?_
      · rw [abs_mul]; linarith [(le_inv_mul_iff₀ (by positivity)).1 (near u hu), abs_nonneg (degree u)]
      · rw [descend, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]; congr 3; ring
      · simp only [Complex.norm_of_nonneg (exp_nonneg _), ← exp_add, exp_le_exp, A]; nlinarith
    have h := small _ (fun γ y' => ?_) (o.normalize.of_le hm.le) y fun y' h => ?_
    · rw [lower_const_mul, norm_mul, norm_inv, Complex.norm_of_nonneg (exp_nonneg _), inv_mul_le_iff₀ (exp_pos _)] at h
      rwa [exp_neg, exp_nat_mul, exp_log (by positivity)]
    · have := aut.constantTerm_levi cont 1 γ (levi (x', y'))
      rw [← map_mul, map_one, Prod.mk_mul_mk, one_mul] at this
      simp only [descend, this, degree_mul, degree_rat, zero_add]
    · have h := right_ne_zero_of_mul (right_ne_zero_of_mul h)
      exact ⟨by nlinarith [(supp _ _ h).2], by push_cast; linarith [low h]⟩
  have eq := descend_lower (s := 1) (.inl ⟨rfl, aut.constantTerm_radical k⟩) (omits N) ge
    (isSpherical_of_oscillation hasOscillation_comp_mean (by omega)).of_pow (x, y)
  rw [lower_eq_act (D := -log N) (x := (c + 1) * log N) (fun x' h => ?_) _ (by dsimp only; linarith)] at eq
  · have h := (congrArg norm eq).trans_le <| (mass N _ (omits N) (le N) ((c + 1) * log N) (by nlinarith)).norm_act_le
      (B := exp (A * log N) * exp (-(B * log N))) (by positivity) (by
        rintro _ ⟨r, hr, rfl⟩
        exact inner _ (by simp only [degree_mul, degree_dual]; linarith [hr.2.2]))
    rw [descend, norm_mul, Complex.norm_of_nonneg (exp_nonneg _), ← le_div_iff₀' (exp_pos _)] at h
    refine h.trans ?_
    simp only [← exp_add, ← exp_sub, exp_le_one_iff]
    nlinarith
  · by_contra out
    have zero (y') : constantTerm k F (levi (x', y')) = 0 := by_contra fun h => out (supp _ _ h).1
    exact h (by simpa [descend, zero] using lower_const_mul (b N) 0 0 y)

theorem exists_norm_lower_le {P : ℕ} (small : ∀ l ∈ Icc 1 P, SmallOperators b l) : ∃ c₀ : ℝ, ∀ n > P, ∀ c : ℕ, ∀ᶠ m in atTop,
    ∀ᶠ N : ℕ in divisible, ∀ (f : G K n → ℂ) (μ x : ℝ), IsAutomorphic f → HasOscillation (N ^ 5) m (exp (c * log N)) f → 0 ≤ μ →
      2 * n * μ ≤ log N → c₀ * log N ≤ x → (P + 1) * x ≤ c * log N → (∀ g, f g ≠ 0 → SlopesGE (-μ) g ∧ degree g ≤ 2 * x) →
      ∀ h, degree h ≤ P * x → ¬SlopesLE (5 * x) h → ‖lower (b N) f h‖ ≤ 2 := by
  obtain ⟨c₀, block, big⟩ := (((Icc 1 P).eventually_all.2 fun l hl => eventually_levi le omits (small l hl)).and
    (eventually_ge_atTop (max 4 (P * (63 * dK K) : ℝ)))).exists
  rw [max_le_iff] at big
  refine ⟨c₀, fun n hn c => ?_⟩
  obtain ⟨C, -, mass⟩ := exists_hasMass_truncated K n d
  obtain ⟨R, red, hR⟩ := ((eventually_reduced K n).and (eventually_ge_nat (n + 2))).exists
  obtain ⟨cR, degR⟩ := exists_abs_degree_ball_le K n
  obtain ⟨S, hS⟩ := ((Set.finite_le_nat n).eventually_all.2 fun k _ => eventually_ge_atTop (slack K k)).exists
  filter_upwards [(Icc 1 P).eventually_all.2 fun l hl => (Set.finite_le_nat n).eventually_all.2 fun k _ => block l hl k c,
    eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop ((C * c + c) / 7)] with m block m0 hm
  filter_upwards [(Icc 1 P).eventually_all.2 fun l hl => (Set.finite_le_nat n).eventually_all.2 (block l hl),
    (tendsto_pow_divisible (c := 7) (by simp)).eventually (eventually_hasShortOrbit K n), eventually_ge_nat 1,
    eventually_dvd (N₀ := R) (by omega), Geometry.eventually_le_log (max (max 1 S) (max (cR * log R) (2 * n * (3 * dK K * log R + S))))]
    with N block short pos dvd hL f μ x aut osc μ0 hμ lo hi supp h deg unstable₂
  simp only [max_le_iff] at hL
  obtain ⟨⟨L1, LS⟩, LR, Ln⟩ := hL
  have Lx : 4 * log N ≤ x := by grw [big.1, lo]
  have R0 : 0 ≤ 3 * dK K * log R := by positivity
  have Sn := hS n n.le_refl
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ + 3 * dK K * log R + S := ⟨_, rfl⟩
  have ν0 : 0 ≤ ν := by linarith [slack_nonneg (K := K) (n := n)]
  have total {k : ℕ} (hk : k ≤ n) : k * ν ≤ log N := by grw [hk, hν]; linarith
  have floor {k : ℕ} (hk : k ≤ n) {g : G K k} (h : SlopesGE (-μ - 3 * dK K * log R) g) : -log N ≤ degree g := by
    grw [← h.le_degree, hS k hk, ← total hk, hν]; linarith
  have ge : DegreeGE (-log N) f := fun g hg => floor le_rfl ((supp g hg).1.mono (by linarith))
  have mass := mass N _ (omits N) (le N) (c * log N) (by linarith [mul_nonneg P.cast_nonneg (show 0 ≤ x by linarith)])
  have depth : degree h ≤ -log N + c * log N := by linarith
  by_cases ne : lower (b N) f h = 0
  · simp [ne]
  obtain ⟨_, ⟨r, hr, rfl⟩, ne⟩ := mass.exists_ne_zero (lower_eq_act ge _ depth ▸ ne)
  have low (i) : 0 ≤ slopes h i + ν := by
    linarith [((supp _ ne).1.of_mul_dual_integral hr.2.1 (displacement_eq_zero.2 hr.1.1)).le_slopes i]
  obtain ⟨j, hj⟩ : ∃ j, 4 * x < slopes h j := by
    by_contra! k; exact unstable₂ ((slopesLE_of_slopes_le k).mono (by linarith))
  obtain ⟨γ, κ, hκ, e⟩ := red h
  have mono := monotone_slopes h; have sum := sum_slopes h
  generalize slopes h = t at *
  obtain ⟨i, hi⟩ : ∃ i : Fin n, n - i = P + 1 := ⟨⟨n - (P + 1), by omega⟩, by dsimp only; omega⟩
  have ti : t i + ν ≤ x := by
    have := (sum_le_sum (s := Ici i) fun a ha => add_le_add (mono (mem_Ici.1 ha)) (le_refl ν)).trans
      (sum_le_univ_sum_of_nonneg low)
    simp only [sum_const, Fin.card_Ici, hi, sum_add_distrib, sum, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left (by push_cast at this; linarith [total le_rfl]) P.cast_add_one_pos
  obtain ⟨k, k₁, k₂, gap⟩ := exists_hasGap mono (δ := 9 * dK K * log (N ^ 7 : ℕ)) (i := i) (j := j) (e := P) (by positivity)
    (by omega) (by rw [Nat.cast_pow, log_pow]; push_cast; linarith [mul_le_mul_of_nonneg_right big.2 (zero_le_one.trans L1)])
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  have hκ' := ball_mono dvd pos hκ
  rw [← isAutomorphic_lower (b N) aut γ h, e, lower_right (omits N) ge (isSpherical_of_oscillation osc m0).of_pow (mem_unitsOff_of_ball hκ')]
  have hasOscillation_comp_mean : HasOscillation (N ^ 7) m _ fun y => f (y * κ) := pow_add N 5 2 ▸ osc.right hκ'
  have aut' : IsAutomorphic fun y => f (y * κ) := fun γ g => by simp only [mul_assoc, aut γ]
  set F := fun y => f (y * κ)
  have supp' {g} (hg : F g ≠ 0) : SlopesGE (-μ - 3 * dK K * log R) g ∧ degree g ≤ 2 * x + log N :=
    ⟨(supp _ hg).1.of_mul_ball hκ (by omega), by linarith [(supp _ hg).2, degree_mul g κ, (abs_le.1 (degR R (by omega) κ hκ)).1]⟩
  have ge' : DegreeGE (-log N) (constantTerm k F) := fun g hg =>
    let ⟨z, hz⟩ := exists_of_constantTerm_ne_zero hg
    by simpa using floor le_rfl (supp' hz).1
  rw [← sum, ← degree_lines (K := K)] at depth
  have near : ‖lower (b N) F (lines K t) - lower (b N) (constantTerm k F) (lines K t)‖ ≤ 1 := by
    have o := oscillation_heckeAct (truncated_mem (omits N) _) mass (isSpherical_of_oscillation hasOscillation_comp_mean m0).of_pow hasOscillation_comp_mean
    have h := (short k t gap 1 (one_mem_ball (by positivity))).norm_sub_constantTerm_le (by positivity) m0 o
      (o.continuous m0 (by positivity)) (isAutomorphic_act _ aut')
    obtain ⟨ι, _, a, r, -, eq⟩ := exists_sum_of_hasMass mass
    rw [lower_eq_act (fun g hg => floor le_rfl (supp' hg).1) _ depth, lower_eq_act ge' _ depth, ← truncated]
    refine le_of_eq_of_le ?_ (h.trans (div_le_one_of_le₀ ?_ (by positivity)))
    · simp only [mul_one, constantTerm, eq, mul_assoc, ← integral_const_mul]
      rw [integral_finsetSum _ fun i _ => (integrable_constantTerm (hasOscillation_comp_mean.continuous m0 (by positivity)) k _).const_mul _]
    · rw [← exp_add, ← le_log_iff_exp_le (by positivity), Nat.cast_pow, log_pow, log_pow]
      push_cast; linarith [mul_le_mul_of_nonneg_right hm (zero_le_one.trans L1)]
  have d₁ := sum_nonneg (s := univ) fun (a : Fin k) _ => low (a.castAdd l)
  have d₂ := single_le_sum (fun (a : Fin l) _ => low (a.natAdd k)) (mem_univ ⟨j - k, by omega⟩)
  rw [show Fin.natAdd k ⟨j - k, by omega⟩ = j from Fin.ext (by simp only [Fin.natAdd_mk]; omega)] at d₂
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_add] at d₁ d₂ sum
  have t₁ := total (k.le_add_right l); have t₂ := total (l.le_add_left k)
  have main := block l (mem_Icc.2 (by omega)) k (k.le_add_right l) F (lines K fun a => t (a.castAdd l))
    (lines K fun a => t (a.natAdd k)) aut' hasOscillation_comp_mean (by rw [degree_lines, abs_le]; constructor <;> linarith)
    (by rw [degree_lines]; linarith) ge' fun x' y' ne => by
      obtain ⟨z, hz⟩ := exists_of_constantTerm_ne_zero ne
      have ext : IsExtension _ x' y' := isExtension_radical_mul_levi z (x', y')
      have := floor (k.le_add_right l) (ext.slopesGE_quotient (supp' hz).1)
      exact ⟨this, by rw [degree_lines]; linarith [ext.degree_eq, (supp' hz).2]⟩
  rw [← lines_append, Fin.append_castAdd_natAdd] at main
  linarith [(norm_sub_norm_le _ _).trans near]

end FontaineMazurTheory.Automorphy.MeanSquare
