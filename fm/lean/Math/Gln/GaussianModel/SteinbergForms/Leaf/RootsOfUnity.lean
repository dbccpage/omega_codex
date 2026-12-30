import Gln.GaussianModel.SteinbergForms.Leaf.RootsOfUnity.Basic

noncomputable section
namespace SteinbergForms.Leaf.Roots
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {x y : Roots K}

def slope (x : Roots K) (k : ℕ) : K := (x (ℓ ^ k) - 1) / ℓ ^ k

theorem norm_slope_sub (x : Roots K) (k) {c : ℚ_[ℓ]} (h : ‖c‖ ≤ 1) : ‖(c • x).slope k - c • x.slope k‖ ≤ ℓ ^ k * ‖x (ℓ ^ k) - 1‖ ^ 2 := by
  grw [← x.norm_sub_smul_le _ h]; simp [slope, ← smul_div_assoc, ← sub_div, norm_ell, mul_comm]

theorem norm_slope_succ {j} (h : ‖x (ℓ ^ j) - 1‖ ≤ (ℓ : ℝ)⁻¹) (k) :
    ‖x.slope (k + 1 + j) - x.slope (k + j)‖ ≤ ℓ ^ (j + 1) * ‖x (ℓ ^ j) - 1‖ ^ 2 * (ℓ : ℝ)⁻¹ ^ k := by
  have := cast_ell_ne (K := K); have := ell_gt_zero
  have e (k) : x.slope (k + 1) - x.slope k = (((ℓ : ℚ_[ℓ]) • x).slope k - (ℓ : ℚ_[ℓ]) • x.slope k) / ℓ := by
    simp only [slope, smul_apply, pow_succ', Algebra.smul_def, map_natCast]; field_simp
  grw [add_right_comm, e, norm_div, x.norm_slope_sub _ Padic.norm_p_lt_one.le, pow_add (ℓ : ℚ_[ℓ]), x.norm_apply_mul_le h, norm_ell, inv_pow]
  apply le_of_eq; field_simp; ring

theorem exists_slope (x : Roots K) {S : Subalgebra ℚ_[ℓ] K} (m : x 1 ∈ S) (c : IsComplete (S : Set K)) : ∃ l ∈ S, Tendsto x.slope atTop (𝓝 l) := by
  obtain ⟨j, h⟩ := ((x.tendsto_apply 1).eventually_le_const (inv_pos.2 ell_gt_zero)).exists
  rw [mul_one] at h
  refine cauchySeq_tendsto_of_isComplete c (fun k => ?_) ((cauchySeq_shift j).1 <|
    cauchySeq_of_le_geometric _ _ ell_inv_lt fun k => (dist_eq_norm' ..).trans_le (norm_slope_succ h k))
  simpa [slope, ← apply_nat_mul, Algebra.smul_def, div_eq_inv_mul] using S.smul_mem (sub_mem (pow_mem m (ℓ ^ k)) (one_mem _)) (ℓ ^ k)⁻¹

private def lg (x : Roots K) : K := limUnder atTop x.slope
private theorem tendsto_slope_lg (x : Roots K) : Tendsto x.slope atTop (𝓝 x.lg) :=
  let ⟨_, m, c⟩ := InC.complete (x 1); tendsto_nhds_limUnder ((x.exists_slope m c).imp fun _ => And.right)
private theorem log_smul₃ {c : ℚ_[ℓ]} (h : ‖c‖ ≤ 1) (x : Roots K) : (c • x).lg = c • x.lg := by
  rw [← sub_eq_zero, ← norm_le_zero_iff, ← mul_zero ‖x.lg‖]
  refine le_of_tendsto_of_tendsto' ((c • x).tendsto_slope_lg.sub (x.tendsto_slope_lg.const_smul c)).norm (x.tendsto_slope_lg.norm.mul (x.tendsto_apply 1)) fun k => ?_
  refine (x.norm_slope_sub k h).trans_eq ?_; simp [slope, norm_ell]; ring

def log : Roots K →ₗ[ℚ_[ℓ]] K where
  toFun := lg
  map_add' x y := by
    have := x.tendsto_slope_lg.add ((tendsto_iff_norm_sub_tendsto_zero.2 (x.tendsto_apply 1)).mul y.tendsto_slope_lg)
    rw [one_mul] at this; exact tendsto_nhds_unique (x + y).tendsto_slope_lg (this.congr fun k => by simp [slope]; ring)
  map_smul' c x := by
    obtain h | h := le_or_gt ‖c‖ 1; · exact log_smul₃ h x
    have n := norm_pos_iff.1 (one_pos.trans h)
    have := log_smul₃ (c := c⁻¹) (by simpa using inv_le_one_of_one_le₀ h.le) (c • x)
    rw [inv_smul_smul₀ n] at this; simp [this, n]

theorem tendsto_log (x : Roots K) : Tendsto (fun k : ℕ => (x (ℓ ^ k) - 1) / ℓ ^ k) atTop (𝓝 (log x)) := x.tendsto_slope_lg
attribute [irreducible] log

theorem log_mem {S : Subalgebra ℚ_[ℓ] K} (m : x 1 ∈ S) (c : IsComplete (S : Set K)) : log x ∈ S :=
  let ⟨_, m, t⟩ := x.exists_slope m c; tendsto_nhds_unique t x.tendsto_log ▸ m

theorem norm_log_sub_le (h : ‖x 1 - 1‖ < (ℓ : ℝ)⁻¹) : ‖log x - (x 1 - 1)‖ ≤ ℓ * ‖x 1 - 1‖ ^ 2 := by
  refine le_of_tendsto' (x.tendsto_log.sub_const _).norm fun k => ?_
  induction k with
  | zero => simp; positivity
  | succ k i =>
    have := (norm_slope_succ (x := x) (j := 0) (by simpa using h.le) k).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ell_inv_lt.le))
    simp only [zero_add, pow_one, pow_zero] at this
    simpa [slope] using norm_add_le' this i

theorem norm_log (h : ‖x 1 - 1‖ < (ℓ : ℝ)⁻¹) : ‖log x‖ = ‖x 1 - 1‖ := by
  have := norm_log_sub_le h
  obtain e | e := eq_or_ne (x 1 - 1) 0; · simpa [e] using this
  refine norm_eq_of_lt (this.trans_lt ?_)
  rw [sq, ← mul_assoc]; exact mul_lt_of_lt_one_left (norm_pos_iff.2 e) (by rwa [← lt_div_iff₀' ell_gt_zero, one_div])

theorem exists_log_mem {c : K} (h : ‖c‖ < (ℓ : ℝ)⁻¹) {S : Subalgebra ℚ_[ℓ] K} (m : c ∈ S) (C : IsComplete (S : Set K)) :
    ∃ x : Roots K, log x = c ∧ ‖x 1 - 1‖ = ‖c‖ ∧ x 1 ∈ S := by
  have q : ℓ * ‖c‖ < 1 := by rwa [← lt_div_iff₀' ell_gt_zero, one_div]
  have l (k) : ‖c‖ * (ℓ * ‖c‖) ^ (k : ℕ) ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) q.le)
  choose! w e using fun (d : K) (h : ‖d‖ < (ℓ : ℝ)⁻¹) => exists_apply_one (c := d + 1) (by simpa using h.trans ell_inv_lt)
  obtain ⟨x, o, s⟩ : ∃ x : ℕ → Roots K, x 0 = 0 ∧ ∀ k, x (k + 1) = x k + w (c - log (x k)) := ⟨Nat.rec 0 fun _ x => x + w (c - log x), rfl, fun _ => rfl⟩
  have I (k) : x k 1 ∈ S ∧ ‖x k 1 - 1‖ ≤ ‖c‖ ∧ ‖c - log (x k)‖ ≤ ‖c‖ * (ℓ * ‖c‖) ^ k := by
    induction k with
    | zero => simp [o]
    | succ k i =>
      obtain ⟨a, b, d⟩ := i
      have f := d.trans (l k); have e := e _ (f.trans_lt h)
      rw [s, add_apply, e]
      refine ⟨mul_mem a (add_mem (sub_mem m (log_mem a C)) (one_mem _)), ?_, ?_⟩
      · rw [mul_add, mul_one, add_sub_assoc]; exact norm_add_le' (by simpa) b
      · have := norm_log_sub_le (x := w (c - log (x k)))
        rw [e, add_sub_cancel_right] at this
        grw [map_add, ← sub_sub, norm_sub_rev, this (f.trans_lt h), pow_succ _ k, ← mul_assoc, ← d, ← f]; apply le_of_eq; ring
  obtain ⟨d, n, t⟩ := cauchySeq_tendsto_of_isComplete C (fun k => (I k).1) <| cauchySeq_of_le_geometric _ ‖c‖ q fun k => by
    rw [dist_eq_norm', ← norm_sub_apply, s, add_sub_cancel_left, e _ (((I k).2.2.trans (l k)).trans_lt h), add_sub_cancel_right]; exact (I k).2.2
  have b := (le_of_tendsto' (t.sub_const 1).norm fun k => (I k).2.1).trans_lt h
  obtain ⟨y, rfl⟩ := exists_apply_one (b.trans ell_inv_lt)
  suffices log y = c from ⟨y, this, this ▸ (norm_log b).symm, n⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at t
  refine tendsto_nhds_unique (l := atTop) (f := fun k => log (x k)) ?_ ?_ <;> rw [tendsto_iff_norm_sub_tendsto_zero]
  · refine t.congr' ((t.eventually_lt_const (inv_pos.2 ell_gt_zero)).mono fun k h => ?_)
    simp only [← norm_sub_apply, ← map_sub] at h ⊢; exact (norm_log h).symm
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev ..).trans_le (I k).2.2)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q).const_mul ‖c‖)

theorem exists_log {c : K} (h : ‖c‖ < (ℓ : ℝ)⁻¹) : ∃ x : Roots K, log x = c ∧ ‖x 1 - 1‖ = ‖c‖ :=
  let ⟨_, m, C⟩ := InC.complete c; (exists_log_mem h m C).imp fun _ h => ⟨h.1, h.2.1⟩

theorem log_surjective : Function.Surjective (log (K := K)) := fun c => by
  obtain ⟨k, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).smul_const c).norm.eventually_lt_const
    (u := (ℓ : ℝ)⁻¹) (by simpa using ell_gt_zero)).exists
  obtain ⟨x, e, -⟩ := exists_log h
  exact ⟨((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • x, by simp [e]⟩

def up : Roots K →ₗ[ℚ_[ℓ]] Roots ℂ_[ℓ] where
  toFun x := ⟨(toC (K := K)).toMonoidHom.compAddChar x.char, (AddMonoidHomClass.isometry_of_norm _ (norm_toC (K := K))).continuous.comp x.cont⟩
  map_add' _ _ := ext fun _ => map_mul toC ..
  map_smul' _ _ := rfl
@[simp] theorem up_apply (x : Roots K) (a) : up x a = toC (x a) := rfl
@[simp] theorem up_self (x : Roots ℂ_[ℓ]) : up x = x := rfl
@[simp] theorem norm_up (x : Roots K) : ‖up x‖ = ‖x‖ := by
  obtain ⟨k, a, b⟩ := (x.eventually_norm.and (up x).eventually_norm).exists
  rw [← a, ← b, ← norm_toC (K := K), map_sub, map_one, up_apply]
@[simp] theorem nnnorm_up (x : Roots K) : ‖up x‖₊ = ‖x‖₊ := NNReal.eq x.norm_up
@[simp] theorem size_up (x : Roots K) : (up x).size = x.size := by simp [size]
@[simp] theorem up_eq_zero : up x = 0 ↔ x = 0 := by rw [← norm_eq_zero, norm_up, norm_eq_zero]
theorem up_injective : Function.Injective (up (K := K)) := (injective_iff_map_eq_zero _).2 fun _ => up_eq_zero.1
@[simp] theorem log_up (x : Roots K) : log (up x) = toC (log x) := tendsto_nhds_unique (up x).tendsto_log <|
  (((AddMonoidHomClass.isometry_of_norm _ (norm_toC (K := K))).continuous.tendsto _).comp x.tendsto_log).congr (by simp)

theorem eq_one_mono {a b} (h : x b = 1) (l : ‖a‖ ≤ ‖b‖) : x a = 1 := by simpa [h, sub_eq_zero] using x.norm_mono l
theorem log_of_eq_one (h : x 1 = 1) : log x = 0 := by simpa [h] using norm_log (x := x) (by simpa [h] using ell_gt_zero)

def Primitive (e : Roots K) : Prop := ∀ a, e a = 1 ↔ ‖a‖ ≤ 1

omit [NormedAlgebra ℚ_[ℓ] K] [InC K] in
theorem Primitive.root (h : y.Primitive) (k : ℕ) : IsPrimitiveRoot (y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) (ℓ ^ k) := by
  refine ⟨by simp [← apply_nat_mul, h _], fun j e => ?_⟩
  rw [← apply_nat_mul, h, inv_pow, ← div_eq_mul_inv, norm_div, div_le_one (norm_pos_iff.2 (by simp)), Padic.norm_p_pow] at e
  exact_mod_cast (Padic.norm_int_le_pow_iff_dvd j k).1 (by simpa using e)

theorem Primitive.span (h : y.Primitive) (o : log x = 0) : ∃ c : ℚ_[ℓ], x = c • y := by
  wlog e : x 1 = 1 generalizing x
  · obtain ⟨k, l⟩ := ((x.tendsto_apply 1).eventually_lt_const (inv_pos.2 ell_gt_zero)).exists
    obtain ⟨c, e⟩ := @this ((ℓ : ℚ_[ℓ]) ^ k • x) (by simp [o]) (by simpa [o, sub_eq_zero] using (norm_log (x := (ℓ : ℚ_[ℓ]) ^ k • x) l).symm)
    exact ⟨((ℓ : ℚ_[ℓ]) ^ k)⁻¹ * c, by simp [mul_smul, ← e]⟩
  choose j _ q using fun k => (h.root k).eq_pow_of_pow_eq_one (ξ := x ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) (by simpa [← apply_nat_mul])
  obtain ⟨c, -, e⟩ := ((isCompact_closedBall (0 : ℚ_[ℓ]) 1).image y.continuous_smul).isClosed.mem_of_tendsto (b := atTop) (x := x) (f := fun k => (j k : ℚ_[ℓ]) • y)
    (tendsto_sub_nhds_zero_iff.1 <| tendsto_zero_iff.2 fun k => (eventually_ge_atTop k).mono fun i l =>
      (norm_mono _ (b := (ℓ : ℚ_[ℓ])⁻¹ ^ i) (by simpa using pow_le_pow_right₀ ell_gt.le l)).trans (by rw [norm_sub_apply, smul_apply, apply_nat_mul, q]; simp))
    (.of_forall fun k => ⟨_, mem_closedBall_zero_iff.2 (IsUltrametricDist.norm_natCast_le_one ..), rfl⟩)
  exact ⟨c, e.symm⟩

variable (K) in
theorem exists_primitive : ∃ e : Roots K, e.Primitive := by
  have : NeZero (ℓ : K) := ⟨cast_ell_ne⟩
  obtain ⟨c, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K ℓ
  obtain ⟨x, rfl⟩ := exists_apply_one (norm_root_lt (d := c) (by simp [h.1]))
  have o : ((ℓ : ℚ_[ℓ]) • x) 1 = 1 := (apply_nat_mul ..).trans h.1
  refine ⟨(ℓ : ℚ_[ℓ]) • x, fun a => ⟨fun e => ?_, fun l => eq_one_mono o (by simpa)⟩⟩
  rw [← zpow_zero (ℓ : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one]
  by_contra! l
  exact h.ne_one ell_prime.one_lt (by simpa using eq_one_mono (a := (ℓ : ℚ_[ℓ])⁻¹) e (by simpa using l))

variable (K) in
theorem exists_unity : ∃ e : Roots K, up e = (exists_primitive ℂ_[ℓ]).choose := by
  obtain ⟨e, h⟩ := exists_primitive K
  obtain ⟨c, k⟩ := Primitive.span (y := up e) (fun a => (map_eq_one_iff _ (toC (K := K)).injective).trans (h a))
    (log_of_eq_one (((exists_primitive ℂ_[ℓ]).choose_spec 1).2 (by simp)))
  exact ⟨c • e, by rw [k, map_smul]⟩

def unity : Roots K := (exists_unity K).choose
@[simp] theorem up_unity : up (unity : Roots K) = unity := (exists_unity K).choose_spec.trans (exists_unity ℂ_[ℓ]).choose_spec.symm
theorem unity_eq_one {a} : (unity : Roots K) a = 1 ↔ ‖a‖ ≤ 1 := by
  rw [← (exists_primitive ℂ_[ℓ]).choose_spec a, ← (exists_unity K).choose_spec]; exact (map_eq_one_iff _ (toC (K := K)).injective).symm
attribute [irreducible] unity
theorem primitive_unity : (unity : Roots K).Primitive := fun _ => unity_eq_one
@[simp] theorem log_unity : log (unity : Roots K) = 0 := log_of_eq_one (unity_eq_one.2 (by simp))
theorem log_eq_zero : log x = 0 ↔ ∃ c : ℚ_[ℓ], x = c • unity := ⟨primitive_unity.span, by rintro ⟨c, rfl⟩; simp⟩

theorem norm_unity_inv : ‖(unity : Roots K) (ℓ : ℚ_[ℓ])⁻¹ - 1‖ ^ (ℓ - 1) = (ℓ : ℝ)⁻¹ := by
  have e := Nat.sub_add_cancel ell_prime.one_le
  have := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := ℓ - 1) (μ := (unity : Roots K) (ℓ : ℚ_[ℓ])⁻¹) (by simpa [e] using (primitive_unity (K := K)).root 1)
  rw [← Nat.cast_add_one, e] at this
  rw [← norm_ell (K := K), ← this, norm_prod, Finset.prod_eq_pow_card fun k m => ?_, Finset.card_range]
  have : ‖((k + 1 : ℕ) : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime (by simp) (by grind) ell_prime)
  rw [norm_sub_rev, ← apply_nat_mul]; refine le_antisymm ?_ ?_ <;> exact norm_mono _ (by rw [norm_mul, this, one_mul])

@[simp] theorem size_unity : (unity : Roots K).size = 1 := by
  have h := norm_unity_inv (K := K)
  rw [← mul_one (ℓ : ℚ_[ℓ])⁻¹, ← smul_apply] at h
  have e := norm_eq (.inl (h.ge.trans (pow_le_of_le_one (norm_nonneg _) (norm_apply_sub_one_lt ..).le (by have := ell_prime.two_le; omega))))
  have k := congrArg (Real.logb ℓ) (e ▸ h)
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one ell_gt, Nat.cast_pred ell_prime.pos] at k
  have s := size_smul (ℓ : ℚ_[ℓ])⁻¹ (unity : Roots K)
  rw [size, norm_inv, inv_inv, Padic.norm_p] at s
  generalize Real.logb _ _ = v at k s
  have := ell_gt_zero; field_simp at s; linarith
@[simp] theorem unity_ne_zero : (unity : Roots K) ≠ 0 := fun h => by have := size_unity (K := K); rw [h] at this; simp at this

end SteinbergForms.Leaf.Roots
