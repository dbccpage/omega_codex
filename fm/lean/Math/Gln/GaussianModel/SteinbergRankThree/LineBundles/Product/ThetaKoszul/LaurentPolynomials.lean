import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.GaussianProducts

namespace SteinbergRankThree.Bundles.Torus
open Half Lam Filter Topology Polynomial IsUltrametricDist
open scoped NNReal

variable [Datum] {𝕜 : Coef} {g : Clˣ → Cl} {α ι : Type*}

theorem exists_polynomial (h : IsFn 𝕜 g) : ∃ (n : ℕ) (p : 𝕜.field[X]), g = fun w => aeval w.1 p / w.1 ^ n := by
  induction h using IsFn.induction with
  | const c h => exact ⟨0, C ⟨c, h⟩, by simp⟩
  | coord i => exact ⟨0, X, by simp⟩
  | wall a h => obtain rfl := h; exact ⟨1, 1, by simp⟩
  | add f g _ _ a b =>
    obtain ⟨⟨m, p, rfl⟩, n, q, rfl⟩ := And.intro a b
    exact ⟨m + n, p * X ^ n + X ^ m * q, by simp [div_add_div, pow_add]⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨m, p, rfl⟩, n, q, rfl⟩ := And.intro a b
    exact ⟨m + n, p * q, by simp [div_mul_div_comm, pow_add]⟩

theorem exists_units : ∃ x : ℕ → Clˣ, (∀ j, ‖(x j).1‖₊ = 1) ∧ ∀ i j, i ≠ j → ‖(x i).1 - x j‖₊ = 1 := by
  obtain ⟨x, -, h⟩ := exists_nodes
  have k (j : ℕ) := h (j + 1) 0 j.succ_ne_zero
  exact ⟨fun j => .mk0 _ (nnnorm_ne_zero_iff.1 ((k j).trans_ne one_ne_zero)), k, fun i j n => by simpa using h (i + 1) (j + 1) (by simpa)⟩

theorem val_eq_zero {w : Clˣ} (h : ‖w.1‖₊ = 1) : val w = 0 := by simp [val, ← coe_nnnorm, h]

theorem exists_monomials (h : IsFn 𝕜 g) : ∃ (s : Finset ℕ) (c : ℕ → Cl) (k : ℕ → ℤ), (∀ w, g w = ∑ a ∈ s, c a * w.1 ^ k a) ∧
    ∀ a ∈ s, c a ∈ 𝕜 ∧ ∀ w B, (∀ y, val y = val w → ‖g y‖₊ ≤ B) → ‖c a * w.1 ^ k a‖₊ ≤ B := by
  obtain ⟨n, p, e⟩ := exists_polynomial h
  replace e (w) : g w = ∑ a ∈ .range (p.natDegree + 1), (p.coeff a).1 * w.1 ^ (a - n : ℤ) := by
    simp [e, aeval_eq_sum_range, Finset.sum_div, zpow_sub₀, Algebra.smul_def, mul_div_assoc]
  refine ⟨_, _, _, e, fun a m => ⟨(p.coeff a).2, fun w B l => ?_⟩⟩
  obtain ⟨x, u, d⟩ := exists_units
  obtain ⟨c, b, s⟩ := exists_weights (x := fun j => x j) (k := p.natDegree + 1) (W := 1)
    (fun i j (e : (x i).1 = x j) => by_contra fun n => by simpa [e] using d i j n) (fun j => (u j).le)
    (fun i _ => (Finset.prod_eq_one fun j m => by rw [d i j (Finset.ne_of_mem_erase m).symm, inv_one]).le) a
  have : (p.coeff a).1 * w.1 ^ (a - n : ℤ) = ∑ j ∈ .range (p.natDegree + 1), c j * (x j).1 ^ n * g (x j * w) := by
    trans ∑ k ∈ .range (p.natDegree + 1), (if a = k then 1 else 0) * ((p.coeff k).1 * w.1 ^ (k - n : ℤ))
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, m, ite_true]
    simp only [e, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k m => ?_
    rw [← s k (Finset.mem_range.1 m), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Units.val_mul, mul_zpow, zpow_sub₀ (Units.ne_zero _), zpow_natCast]; field_simp
  rw [this]
  exact nnnorm_sum_le_of_forall_le fun j m => by
    simpa [u] using mul_le_mul' (b j (Finset.mem_range.1 m)) (l (x j * w) (by simp [val_eq_zero (u j)]))

theorem exists_generic (s : Multiset Cl) (w : Clˣ) : ∃ y, val y = val w ∧ ∀ r ∈ s, ‖w.1‖₊ ⊔ ‖r‖₊ ≤ ‖y.1 - r‖₊ := by
  obtain ⟨x, u, d⟩ := exists_units
  have (r : Cl) : ∀ᶠ j in cofinite, ‖w.1‖₊ ≤ ‖x j * w.1 - r‖₊ := eventually_cofinite.2 <| Set.Subsingleton.finite fun i a j b => by_contra fun n => by
    have := (nnnorm_add_le_max _ (-_)).trans_lt (max_lt (not_le.1 a) ((nnnorm_neg _).trans_lt (not_le.1 b)))
    simp [← sub_mul, d i j n] at this
  obtain ⟨j, h⟩ := ((eventually_all_finite s.finite_toSet).2 fun r _ => this r).exists
  refine ⟨x j * w, by simp [val_eq_zero (u j)], fun r m => sup_le (h r m) ((nnnorm_le_of_near le_rfl).1 ?_)⟩
  simpa [u] using h r m

theorem exists_root (𝕜 : Coef) (R) {b B : ℝ≥0} (pb : 0 < b) (pB : 0 < B) : ∃ M : ℕ, ∀ g : Clˣ → Cl, IsFn 𝕜 g → b ≤ ‖g 1‖₊ →
    (∀ w ∈ region Clˣ (R + 1), ‖g w‖₊ ≤ B) → ∀ η ≤ 1, ∀ w ∈ region Clˣ R, ‖g w‖₊ < η ^ M * (b ^ 2 / B) →
      ∃ r : Cl, (minpoly 𝕜.field r).natDegree ≤ M ∧ ‖w.1 - r‖₊ < η * ‖w.1‖₊ := by
  classical
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (B * B / (b ^ 2 / B) ^ 2) one_lt'
  rw [div_lt_iff₀ (by positivity)] at hM
  refine ⟨M, fun g h lb lB η le w m small => ?_⟩
  obtain ⟨n, p, e⟩ := exists_polynomial h
  have p0 : p ≠ 0 := by rintro rfl; simp [e, pb.ne'] at lb
  obtain ⟨a, e⟩ : ∃ a, ∀ w, ‖g w‖₊ = a / ‖w.1‖₊ ^ n * ((p.aroots Cl).map (‖w.1 - ·‖₊)).prod := ⟨‖(p.map (algebraMap _ Cl)).leadingCoeff‖₊, fun w => by
    simp only [e, ← eval_map_algebraMap, (IsAlgClosed.splits (p.map (algebraMap _ Cl))).eval_eq_prod_roots, nnnorm_div, nnnorm_mul, nnnorm_pow,
      div_mul_eq_mul_div]
    congr 2; exact (map_multiset_prod (nnnormHom (α := Cl)) _).trans (by simp)⟩
  generalize hs : p.aroots Cl = s at e
  let N (w : Clˣ) := a / ‖w.1‖₊ ^ n * (s.map (‖w.1‖₊ ⊔ ‖·‖₊)).prod
  let k (w : Clˣ) := (s.filter (‖·‖₊ = ‖w.1‖₊)).card
  have pw (c : ℝ≥0) (w) : c ^ k w = (s.map fun r => if ‖r‖₊ = ‖w.1‖₊ then c else 1).prod := by
    simp only [k]; clear * -
    induction s using Multiset.induction with
    | empty => simp
    | cons r s ih => by_cases h : ‖r‖₊ = ‖w.1‖₊ <;> simp [h, ih, pow_succ']
  have up (w) (m : |val w| ≤ R + 1) : N w ≤ B := by
    obtain ⟨y, v, l⟩ := exists_generic s w
    refine le_trans ?_ (lB y (mem_region.2 (by simpa [v])))
    rw [e, nnnorm_eq y, v, ← nnnorm_eq]
    exact mul_le_mul_right (Multiset.prod_map_le_prod_map _ _ l) _
  have convex (w y : Clˣ) : ‖y.1‖₊ ^ k w * N w ^ 2 ≤ N (w * y) * N (w * y⁻¹) := by
    have y0 : ‖y.1‖₊ ≠ 0 := by simp
    simp only [N, Units.val_mul, Units.val_inv_eq_inv_val, nnnorm_mul, nnnorm_inv]
    rw [mul_pow, mul_left_comm, mul_mul_mul_comm, pw, ← Multiset.prod_map_pow, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
    refine mul_le_mul' (le_of_eq (by simp only [mul_pow, inv_pow]; field_simp)) (Multiset.prod_map_le_prod_map _ _ fun r _ => ?_)
    split_ifs with h
    · refine le_trans ?_ (mul_le_mul' le_sup_left le_sup_right); rw [h, sup_idem]; exact le_of_eq (by ring)
    obtain l | l := le_total ‖w.1‖₊ ‖r‖₊
    · rw [one_mul, sup_eq_right.2 l, sq]; exact mul_le_mul' le_sup_right le_sup_right
    · refine le_trans ?_ (mul_le_mul' le_sup_left le_sup_left); rw [sup_eq_left.2 l]; exact le_of_eq (by field_simp)
  rw [mem_region] at m
  have low : b ^ 2 / B ≤ N w := by
    have l : b ≤ N 1 := lb.trans <| (e 1).trans_le <| mul_le_mul_right
      (Multiset.prod_map_le_prod_map _ _ fun _ _ => nnnorm_sub_le_of_le le_sup_left le_sup_right) _
    have c : N 1 ^ 2 ≤ N w * N w⁻¹ := by
      obtain l | l := le_total 1 ‖w.1‖₊
      · simpa using (le_mul_of_one_le_left' (one_le_pow₀ l)).trans (convex 1 w)
      · simpa [mul_comm] using (le_mul_of_one_le_left' (one_le_pow₀ (by simpa [one_le_inv₀]))).trans (convex 1 w⁻¹)
    grw [div_le_iff₀ pB, l, c, up w⁻¹ (by simp; linarith)]
  have few : k w ≤ M := by
    let y : Clˣ := (.mk0 _ Rees.ell_ne)⁻¹
    have v : val y = -1 := by simp [y, val, Real.logb_self_eq_one one_lt]
    have c := convex w y
    rw [abs_le] at m
    grw [← low, up (w * y), up (w * y⁻¹)] at c
    · exact ((pow_lt_pow_iff_right₀ one_lt').1 (by simpa [y] using lt_of_mul_lt_mul_right (c.trans_lt hM) (by simp))).le
    all_goals simp only [val_mul, val_inv, v, abs_le]; constructor <;> linarith
  by_contra! far
  refine small.not_ge ?_
  grw [low, pow_le_pow_right_of_le_one' le few]
  rw [e, mul_left_comm, pw, ← Multiset.prod_map_mul]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map _ _ fun r m => ?_) _
  split_ifs with h
  swap
  · rw [one_mul, sub_eq_add_neg, nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by simpa using Ne.symm h), nnnorm_neg]
  rw [h, sup_idem]; subst hs
  refine far r (le_trans ?_ few)
  rw [← IsAlgClosed.card_aroots_eq_natDegree (B := Cl)]
  refine Multiset.card_le_card (Multiset.le_filter.2 ⟨roots.le_of_dvd (Polynomial.map_ne_zero p0)
    (Polynomial.map_dvd _ (minpoly.dvd _ _ (mem_aroots.1 m).2)), fun x m => h ▸ NNReal.eq ?_⟩)
  have : IsConjRoot ℚ_[ℓ] r x := .of_isScalarTower (L := 𝕜.field) (Algebra.IsIntegral.isIntegral r)
    (isConjRoot_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral r) (mem_aroots.1 m).2)
  exact congrArg spectralValue this.symm

theorem exists_tendsto (U : Ultrafilter α) {r : α → Cl} {B M} (b : ∀ n, ‖r n‖ ≤ B) (d : ∀ n, (minpoly 𝕜.field (r n)).natDegree ≤ M) :
    ∃ x, Tendsto r U (𝓝 x) := by
  have : ProperSpace 𝕜.field := FiniteDimensional.proper ℚ_[ℓ] _
  have (n : α) : ∃ c : Fin (M + 1) → 𝕜.field, ‖c‖ = 1 ∧ ∑ k, c k * r n ^ k.1 = 0 := by
    let c (k : Fin (M + 1)) := (minpoly 𝕜.field (r n)).coeff k
    have o : c ≠ 0 := fun e => minpoly.ne_zero (Algebra.IsIntegral.isIntegral (r n)) (leadingCoeff_eq_zero.1 (congrFun e ⟨_, Nat.lt_succ_of_le (d n)⟩))
    obtain ⟨k, -, e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (‖c ·‖₊)
    have e : ‖c‖ = ‖c k‖ := congrArg NNReal.toReal e
    refine ⟨(c k)⁻¹ • c, by rw [norm_smul, norm_inv, ← e, inv_mul_cancel₀ (by simpa)], ?_⟩
    have := minpoly.aeval 𝕜.field (r n)
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (d n)), Finset.sum_range] at this
    simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ this
  choose c u e using this
  obtain ⟨a, o, t : Tendsto c U _⟩ := (isCompact_sphere 0 1).ultrafilter_le_nhds (U.map c) (tendsto_principal.2 (.of_forall (by simpa)))
  let p : Cl[X] := ∑ k, monomial k.1 (a k).1
  have p0 : p ≠ 0 := fun e => by
    obtain rfl : a = 0 := funext fun k => by simpa [p, coeff_monomial, Fin.val_inj] using congrArg (coeff · k) e
    simp at o
  have z : Tendsto (fun n => p.eval (r n)) U (𝓝 0) := by
    have (k : Fin (M + 1)) : Tendsto (fun n => ((a k).1 - c n k) * r n ^ k.1) U (𝓝 0) := .zero_mul_isBoundedUnder_le
      (by simpa using (tendsto_subtype_rng.1 (t.apply_nhds k)).const_sub (a k).1)
      (isBoundedUnder_of ⟨B ^ k.1, fun n => by simpa using pow_le_pow_left₀ (norm_nonneg _) (b n) k⟩)
    simpa [sub_mul, e, p, eval_finsetSum] using tendsto_finsetSum .univ fun k _ => this k
  by_contra! far
  have (s : Multiset Cl) : ∃ ε > 0, ∀ᶠ n in U, ε ≤ ‖p.leadingCoeff * (s.map (r n - ·)).prod‖ := by
    induction s using Multiset.induction with
    | empty => exact ⟨‖p.leadingCoeff‖, by simpa, by simp⟩
    | cons x s ih =>
      obtain ⟨ε, p, l⟩ := ih
      obtain ⟨δ, q, k⟩ : ∃ δ > 0, ∀ᶠ n in U, δ ≤ ‖r n - x‖ := by simpa [Metric.tendsto_nhds, dist_eq_norm] using far x
      exact ⟨_, mul_pos q p, (k.and l).mono fun n h => by rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, norm_mul]; grw [← h.1, ← h.2]⟩
  obtain ⟨ε, q, l⟩ := this p.roots
  simp only [← (IsAlgClosed.splits p).eval_eq_prod_roots] at l
  exact q.not_ge (by simpa using ge_of_tendsto z.norm l)

theorem exists_lower {f : ι → Clˣ → Cl} (h : ∀ a, IsEntire 𝕜 (f a)) (z : ∀ w, ∃ a, f a w ≠ 0) (R) :
    ∃ c > 0, ∀ w ∈ region Clˣ R, ∃ a, c ≤ ‖f a w‖₊ := by
  by_contra! small
  obtain ⟨a, b⟩ := z 1
  rw [← nnnorm_pos] at b
  obtain ⟨B, l⟩ := (h a).exists_le (R + 1)
  obtain ⟨M, k⟩ := exists_root 𝕜 R b (pow_pos ell_pos B)
  have ell := ell_pos
  have (n : ℕ) : ∃ w ∈ region Clˣ R, (∀ a, ‖f a w‖₊ ≤ 2⁻¹ ^ n) ∧ ∃ r, (minpoly 𝕜.field r).natDegree ≤ M ∧ ‖w.1 - r‖₊ ≤ 2⁻¹ ^ n * ℓ ^ R := by
    have o : (2⁻¹ : ℝ≥0) ^ n ≤ 1 := pow_le_one' (by simp [inv_le_one₀]) n
    obtain ⟨ε, p, e⟩ := exists_between (by positivity : 0 < 2⁻¹ ^ n ⊓ (‖f a 1‖₊ ⊓ ((2⁻¹ ^ n) ^ M * (‖f a 1‖₊ ^ 2 / ℓ ^ B))))
    simp only [lt_inf_iff] at e
    obtain ⟨w, m, s⟩ := small ε p
    obtain ⟨g, i, c⟩ := h a (R + 1) ε p
    obtain ⟨r, d, t⟩ := k g i (nnnorm_eq_of_sub_lt (by rw [← nnnorm_neg, neg_sub]; exact (c 1 (mem_region.2 (by simp; positivity))).trans_lt e.2.1)).ge
      (fun w m => (nnnorm_le_of_near ((c w m).trans (e.1.le.trans (o.trans (one_le_pow₀ one_lt'.le))))).1 (l w m)) _ o w m
      (((nnnorm_le_of_near (c w (region_mono R.le_succ m))).1 (s a).le).trans_lt e.2.2)
    exact ⟨w, m, fun a => ((s a).trans e.1).le, r, d, t.le.trans (mul_le_mul_right (m.1 ()) _)⟩
  choose w m s r d c using this
  let U : Ultrafilter ℕ := .of atTop
  have half : Tendsto (fun n => (2⁻¹ : ℝ) ^ n) U (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mono_left (Ultrafilter.of_le _)
  obtain ⟨x, t⟩ := exists_tendsto U (fun n => NNReal.coe_le_coe.2 <|
    (nnnorm_le_of_near ((c n).trans (mul_le_of_le_one_left' (pow_le_one' (by simp [inv_le_one₀]) n)))).1 ((m n).1 ())) d
  replace t : Tendsto (fun n => (w n).1) U (𝓝 x) := by
    simpa using (squeeze_zero_norm (f := fun n => (w n).1 - r n) c (by simpa using half.mul_const ((ℓ : ℝ) ^ R))).add t
  have o : x ≠ 0 := nnnorm_pos.1 <| (inv_pos.2 (pow_pos ell R)).trans_le <| ge_of_tendsto' t.nnnorm fun n =>
    inv_le_of_inv_le₀ (by simp) (by simpa using (m n).2 _ rfl)
  lift x to Clˣ using o.isUnit
  obtain ⟨a, b⟩ := z x
  obtain ⟨ε, p, e⟩ := exists_between (nnnorm_pos.2 b)
  obtain ⟨R', r⟩ := exists_region x
  obtain ⟨g, i, c⟩ := h a (R ⊔ R') ε p
  have t : Tendsto (fun n => g (w n)) U (𝓝 (g x)) := by
    obtain ⟨n, p, rfl⟩ := exists_polynomial i
    exact ((p.continuous_aeval.tendsto _).comp t).div (t.pow n) (by simp)
  refine e.not_ge ((nnnorm_le_of_near (c x (region_mono le_sup_right r))).2 (le_of_tendsto t.nnnorm ?_))
  filter_upwards [half.eventually_le_const (NNReal.coe_pos.2 p)] with n l
  exact (nnnorm_le_of_near (c _ (region_mono le_sup_left (m n)))).1 ((s n a).trans l)

end SteinbergRankThree.Bundles.Torus
