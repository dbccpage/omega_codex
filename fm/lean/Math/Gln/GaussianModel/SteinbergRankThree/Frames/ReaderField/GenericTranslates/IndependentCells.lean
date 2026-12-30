import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Grids
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.ThinProfiles

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {R : ℕ}

local instance locallyFree_pair : LocallyFree 𝔾 𝔾 := ⟨.of_forall fun _ _ => mul_eq_right.1⟩

private def smoothStepPolynomial (m : ℕ) (x : Cl) : Cl := ∑ k ∈ range (2 * m + 1) with k ≤ m, x ^ k * (1 - x) ^ (2 * m - k) * (2 * m).choose k

private theorem one_sub_le {x : Cl} {X : ℝ≥0} (o : 1 ≤ X) (h : ‖x‖₊ ≤ X) : ‖1 - x‖₊ ≤ X := by
  grw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max]; simp [*]

private theorem nnnorm_smoothStepPolynomial_le {x : Cl} {X : ℝ≥0} (o : 1 ≤ X) (h : ‖x‖₊ ≤ X) (m) : ‖smoothStepPolynomial m x‖₊ ≤ X ^ (2 * m) :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k l => by
    have := (mem_filter.1 l).2
    simp only [nnnorm_mul, nnnorm_pow]
    grw [IsUltrametricDist.nnnorm_natCast_le_one, one_sub_le o h, h, ← pow_add, Nat.add_sub_cancel' (by omega), mul_one]

private theorem nnnorm_cutoffPoly_le {x : Cl} (h : ‖x‖₊ ≤ 1) (m) : ‖smoothStepPolynomial m x‖₊ ≤ ‖1 - x‖₊ ^ m :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k l => by
    have := (mem_filter.1 l).2
    simp only [nnnorm_mul, nnnorm_pow]
    grw [IsUltrametricDist.nnnorm_natCast_le_one, h, one_pow, one_mul, mul_one]
    exact pow_le_pow_of_le_one zero_le (one_sub_le le_rfl h) (by omega)

private theorem nnnorm_cutoffPoly_sub_one_le {x : Cl} (h : ‖x‖₊ ≤ 1) (m) : ‖smoothStepPolynomial m x - 1‖₊ ≤ ‖x‖₊ ^ m := by
  have e := add_pow x (1 - x) (2 * m)
  rw [add_sub_cancel, one_pow, ← sum_filter_add_sum_filter_not _ (· ≤ m), ← sub_eq_iff_eq_add'] at e
  rw [← neg_sub, nnnorm_neg, smoothStepPolynomial, e]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k l => ?_
  simp only [nnnorm_mul, nnnorm_pow]
  grw [IsUltrametricDist.nnnorm_natCast_le_one, one_sub_le le_rfl h, one_pow, mul_one, mul_one]
  exact pow_le_pow_of_le_one zero_le h (le_of_not_ge (mem_filter.1 l).2)

theorem separates_pair {y : Bool → Hs} (m : ∀ k, y k ∈ region Hs R) (ne : y true ≠ y false) :
    ∃ Y : Bool → Set Hs, (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, disc (y k) r = Y k) ∧ ∃ d > 0, Separates y Y d := by
  have p := ell_pos; have o := one_lt_ell; have io := inv_le_one_of_one_le₀ o.le
  obtain ⟨i, ne⟩ : ∃ i, coord (y true) i ≠ coord (y false) i := by
    contrapose! ne
    exact Hs.ext (Eq.symm (by simpa [sub_eq_zero] using (Hs.mem_disc_iff_vec (y := y true) (x := y false) (r := 0)).1 fun i => by simp [ne]))
  obtain ⟨a, big, gap⟩ := ((eventually_gt_atTop R).and <| eventually_all.2 fun k =>
    (tendsto_pow_atTop_atTop_of_one_lt o).eventually_ge_atTop ‖(coord (y !k) i - coord (y k) i)⁻¹‖₊).exists
  let r := (ℓ : ℝ≥0)⁻¹ ^ (a + 1)
  have small (k) : r * height (y k) < 1 := inv_pow_mul_height_lt (m k) (by omega)
  have sub (k) := disc_subset_region (m k) (small k)
  let e := a * (2 * a + 1) + 1
  refine ⟨fun k => disc (y k) r, fun k => ⟨sub k, r, by positivity, rfl⟩, 4 * a * e + (2 * a + 1), by omega, ?_⟩
  filter_upwards [eventually_all.2 fun k => Coef.eventually_has (y k)] with 𝕜 has k n f hf
  have ge (z : Hs) : ℓ ≤ ℓ * height z := le_mul_of_one_le_right' (by simp)
  have one (z : Hs) (n : ℕ) : 1 ≤ (ℓ * height z) ^ n := one_le_pow₀ (o.le.trans (ge z))
  have far (z : Hs) (i) : ‖coord z i - coord (y k) i‖₊ ≤ (ℓ * height z) ^ a := by
    grw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg]
    refine max_le ?_ (by grw [(m k).1 i, ← ge z, pow_le_pow_right₀ o.le big.le])
    grw [← le_self_pow₀ (o.le.trans (ge z)) (by omega : a ≠ 0), coord_le_height]; exact le_mul_of_one_le_left' o.le
  have T (z) : ‖taylorPoly n (y k) f z‖₊ ≤ ((ℓ * height z) ^ (2 * a + 1)) ^ n :=
    (taylorPoly_le_of_disc (B := 1) hf (small k) (one z _) (fun i => by
      grw [far, show 2 * a + 1 = a + 1 + a by ring, pow_add _ _ a, ← pow_le_pow_left' (ge z) (a + 1)]; simp [r, p.ne']) n).trans_eq (one_mul _)
  let P (k) (z : Hs) := (coord z i - coord (y k) i) * (coord (y !k) i - coord (y k) i)⁻¹
  have other (z) : 1 - P k z = P (!k) z := by
    have := sub_ne_zero.2 ne; have := sub_ne_zero.2 ne.symm
    cases k <;> simp only [P, Bool.not_true, Bool.not_false] <;> field_simp <;> ring
  have near {k z} (h : z ∈ disc (y k) r) : ‖P k z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := by
    unfold P; grw [nnnorm_mul, h i, gap k]; simp [r, pow_succ', p.ne']
  have lin := isLinear_taylorPoly (has k) n
  let χ (z) := smoothStepPolynomial (e * n) (P k z)
  have fn : IsFn 𝕜 χ := by
    have : IsFn 𝕜 (P k) := ((isFn_coord i).sub (isFn_const (has k i))).mul (isFn_const (inv_mem (sub_mem (has _ i) (has k i))))
    unfold χ smoothStepPolynomial; generalize P k = P at this; is_fn
  have tiny {k' g} (h : IsFn 𝕜 g) (l : ∀ z ∈ disc (y k') r, ‖g z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (e * n)) :
      g * taylorPoly n (y k) f ∈ Sec 𝕜 (disc (y k') r) fun _ => (ℓ : ℝ≥0)⁻¹ ^ n := ⟨h.mul (lin.isFn hf.1), fun z m => by
    have : ℓ * height z ≤ ℓ ^ a := by grw [mem_region_iff_height.1 (sub _ m), ← pow_succ']; exact pow_le_pow_right₀ o.le big
    grw [Pi.mul_apply, nnnorm_mul, l z m, T, this, show e * n = n + a * (2 * a + 1) * n by ring, pow_add _ n]
    simp [← pow_mul, p.ne']⟩
  have err := tiny (k' := k) (fn.sub isFn_one) fun z m => (nnnorm_cutoffPoly_sub_one_le ((near m).trans io) _).trans (by grw [near m])
  refine ⟨χ * taylorPoly n (y k) f, ⟨fn.mul (lin.isFn hf.1), fun z _ => ?_⟩, fun k' h => tiny fn fun z m => ?_, _, err, ?_⟩
  · have : ‖P k z‖₊ ≤ (ℓ * height z) ^ (a + a) := by unfold P; grw [nnnorm_mul, far, gap k, pow_add, pow_le_pow_left' (ge z) a]
    unfold χ; grw [Pi.mul_apply, nnnorm_mul, nnnorm_smoothStepPolynomial_le (one z _) this, T]
    simp only [← pow_mul, ← pow_add]; exact (congrArg _ (by ring)).le
  · rw [Bool.eq_not_iff.2 h] at m
    have l := other z ▸ near m
    exact (nnnorm_cutoffPoly_le (by simpa using one_sub_le le_rfl (l.trans io)) _).trans (by grw [l])
  · rw [lin.add hf.1 err.1]
    conv_rhs => arg 1; rw [← min_self n, ← taylorPoly_taylorPoly]
    rw [← lin.add (lin.isFn hf.1) err.1]; congr 1; ext; simp [sub_mul]

theorem thin_toGt_eq (R) (a b : 𝔾) : ∀ᶠ α : Profile 𝔾 in thin 𝔾, ∀ (v : 𝔾) (δ : Dˣ), α.about a v ≠ 0 → α.about b (v * toGt δ) ≠ 0 →
    ∀ z ∈ region Hs R, unitMat δ • z ∈ region Hs R → a * toGt δ = b := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (a⁻¹ * b : Gt)
  have := (Continuous.tendsto' (f := fun p : Gt × Gt => (p.1 * a)⁻¹ * (p.2 * b)) (by fun_prop) (1, 1) _ (by simp)).eventually_mem <|
    inter_mem n ((((finite_units c R).image toGt).sdiff (t := {a⁻¹ * b})).isClosed.compl_mem_nhds (by simp))
  rw [nhds_prod_eq] at this
  obtain ⟨V, n, h⟩ := eventually_prod_self_iff'.1 this
  filter_upwards [thin_support (G := 𝔾) n] with α s v δ p q z m m'
  rw [α.about_group_apply] at p q
  replace h := h _ (s (subset_closure p)) _ (s (subset_closure q))
  simp only [inv_mul_cancel_right, inv_mul_cancel_left] at h
  exact eq_inv_mul_iff_mul_eq.1 (not_not.1 fun e => h.2 ⟨⟨δ, ⟨h.1, z, m, m'⟩, rfl⟩, e⟩)

theorem thin_two_area_le_excess_inf {x : Point} {g : 𝔾} (ne : g • x ≠ x) {T} (m : T ∈ frames K) :
    ∀ᶠ α : Profile 𝔾 in thin 𝔾, T.unit * (2 * α.area) ≤ exc T.space (T.K x α ⊓ T.K (g • x) α) := by
  obtain ⟨a, z, rfl⟩ := exists_smul_point x
  rw [smul_smul] at ne ⊢
  generalize g * a = b at ne ⊢
  have wide (c : ℝ) : ∀ᶠ α : Profile 𝔾 in thin 𝔾, c * α.peak ≤ T.width :=
    (tendsto_peak_thin.const_mul c).eventually_le_const (by simpa using T.width_pos)
  have key (R R' a b) := (thin_toGt_eq (R ⊔ R') a b).mono fun α h v δ p q z (r : z ∈ region Hs R) (r' : unitMat δ • z ∈ region Hs R') =>
    h v δ p q z (region_mono le_sup_left r) (region_mono le_sup_right r')
  have inj {a : 𝔾} {δ} (e : a * toGt δ = a) : δ = 1 :=
    Units.ext (addr.injective ((congrArg (·.1.1) (mul_eq_left.1 e)).trans (map_one _).symm))
  have peak := Divisor.peak_about (G := 𝔾); have same := Divisor.area_about (G := 𝔾)
  simp only [T.K_smul]
  by_cases! h : ∃ δ, a * toGt δ = b
  · obtain ⟨δ, rfl⟩ := h
    let y (k : Bool) := if k then z else unitMat δ • z
    choose R r using fun k => exists_region (y k)
    obtain ⟨Y, hY, d, p, sep⟩ := separates_pair (fun k => region_mono (le_sup (f := R) (mem_univ k)) (r k)) fun e : z = unitMat δ • z =>
      ne (by rw [mul_smul, ← point_smul, ← e])
    obtain ⟨R', C, -, h⟩ := exists_card_mul_area_le_excess K (univ.sup R)
    filter_upwards [wide (C * d), key (univ.sup R) R' a a] with α w k
    simpa [y, same, ← T.K_smul, point_smul, mul_smul] using h hY sep p T m (α.about a) (fun v δ p q z r r' => inj (k v δ p q z r r'))
      (by simpa [peak])
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨Y, hY, sep⟩ := separates_grid (j := 0) (fun _ : Unit => r) 0 (by simp) (by simp)
  obtain ⟨R', C, -, onto⟩ := exists_card_mul_area_le_excess K R
  filter_upwards [wide (C * (18 * (R + 1))), key R R' a a, key R R' a b, key R R' b a, key R R' b b, key R R a b] with α w aa ab ba bb apart
  have d : α.about a ⊓ α.about b = 0 := by
    ext v
    by_contra n
    exact h 1 (apart v 1 (fun e => n (by simp [e])) (fun e => n (by simp at e; simp [e])) z r (by simpa))
  have area := Divisor.area_sup_add_inf (α.about a) (α.about b)
  simp only [d, Divisor.area_zero, same, add_zero, ← two_mul] at area
  have or {v} (n : (α.about a ⊔ α.about b) v ≠ 0) : α.about a v ≠ 0 ∨ α.about b v ≠ 0 := by
    contrapose! n; change α.about a v ⊔ α.about b v = 0; rw [n.1, n.2, max_self]
  have := onto (fun k => (hY k).imp_right (.imp fun _ h => ⟨h.1, h.2.2⟩)) sep (by simp) T m (α.about a ⊔ α.about b) (fun v δ p q z r r' => by
    obtain p | p := or p <;> obtain q | q := or q
    exacts [inj (aa v δ p q z r r'), (h δ (ab v δ p q z r r')).elim, (h δ⁻¹ (by simp [← ba v δ p q z r r'])).elim, inj (bb v δ p q z r r')])
    (by simpa [peak])
  simpa [area, T.K_sup] using this

end SteinbergRankThree.Lam
