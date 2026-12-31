import Gln.GaussianModel.MaassForms.Adelic.Measure.SiegelReduction

noncomputable section
namespace Maass.Adelic
open Filter Topology Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Set (G ℓ)}

namespace AdelicHaarMeasure
variable {γ δ : RationalGLUnitDet ℓ} {r s : ℕ}

def Within (r : ℕ) (γ : RationalGLUnitDet ℓ) : Prop := ∀ i j, ‖(γ.1 i j : ℚ_[ℓ])‖ ≤ ℓ ^ r

theorem Within.inv (h : Within r γ) : Within r γ⁻¹ := by
  have := mem_rationalGLUnitDet.1 γ.2
  simp_all [Within, Matrix.inv_def, Matrix.adjugate_fin_two]

theorem Within.mul (a : Within r γ) (b : Within s δ) : Within (r + s) (γ * δ) := fun i j => by
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [Rat.cast_mul, norm_mul, pow_add]; gcongr; exacts [a i k, b k j]

theorem within_of_stab {n} (h : γ ∈ stab ℓ n) : Within n.natAbs γ := by
  obtain ⟨a, b, c, d⟩ := h
  have o : (1 : ℝ) ≤ ℓ := mod_cast NeZero.one_le
  rw [norm_mul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (by positivity)] at b
  rw [norm_div, Padic.norm_p_zpow, div_le_one (by positivity)] at c
  simp only [Within, Fin.forall_fin_two]
  refine ⟨⟨a.trans (one_le_pow₀ o), b.trans ?_⟩, c.trans ?_, d.trans (one_le_pow₀ o)⟩ <;> rw [← zpow_natCast] <;> exact zpow_le_zpow_right₀ o (by omega)

def coeff (i j k l : Fin 2) (γ : RationalGLUnitDet ℓ) : ℚ := γ.1 i j * γ⁻¹.1 k l

theorem Within.norm_coeff (h : Within r γ) (i j k l) : ‖(coeff i j k l γ : ℚ_[ℓ])‖ ≤ (ℓ ^ r) ^ 2 := by
  rw [coeff, Rat.cast_mul, norm_mul, sq]; gcongr; exacts [h i j, h.inv k l]

def seen (Y : ℝ) (γ : RationalGLUnitDet ℓ) : G ℓ := real (dilation Y) * rat γ * (real (dilation Y))⁻¹

theorem exists_coeff (i j k l : Fin 2) : ∃ f : G ℓ → 𝔸 ℓ, Continuous f ∧ ∀ Y > 0, ∀ γ,
    f (seen Y γ) = (Y ^ i.1 / Y ^ j.1 * (Y ^ k.1 / Y ^ l.1) * coeff i j k l γ, algebraMap ℚ _ (coeff i j k l γ)) := by
  have : Function.FactorsThrough (fun m : AdelicGLRationalDet ℓ => m.1.1 i j * m⁻¹.1.1 k l) cls := fun a b h => by
    obtain ⟨z, e⟩ := cls_eq_cls.1 h
    have : a⁻¹.1.1 = z • b⁻¹.1.1 := Units.inv_eq_of_mul_eq_one_right (by rw [Matrix.mul_smul, ← Matrix.smul_mul, ← e]; exact b.1.mul_inv)
    simp only [this, e, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨f, e⟩ := (Function.factorsThrough_iff _).1 this
  refine ⟨f, isOpenQuotientMap_cls.continuous_comp_iff.1 (e ▸ ?_), fun Y p γ => ?_⟩
  · exact ((Units.continuous_val.matrix_elem i j).mul (Units.continuous_coe_inv.matrix_elem k l)).comp continuous_subtype_val
  let d : AdelicGLRationalDet ℓ := slToAdelicGL (pairSL (dilation Y, 1))
  have a γ (i j : Fin 2) : (d * rationalToAdelicGL γ * d⁻¹).1.1 i j = (Y ^ i.1 / Y ^ j.1 * γ.1 i j, algebraMap ℚ _ (γ.1 i j)) := by
    obtain ⟨t, n, y, e⟩ := exists_dilation p
    rw [show d⁻¹ = slToAdelicGL (pairSL (dilation Y, 1)⁻¹) by rw [map_inv, map_inv]]
    simp only [d, Subgroup.coe_mul, Units.val_mul, coe_slToAdelicGL, coe_pairSL, Prod.inv_mk, inv_one, Matrix.SpecialLinearGroup.coe_inv, e]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, y] <;> field
  rw [show seen Y γ = cls (d * rationalToAdelicGL γ * d⁻¹) from rfl, ← f.comp_apply, ← e]
  dsimp only
  rw [conj_inv, ← map_inv rationalToAdelicGL, a, a, coeff, map_mul, Rat.cast_mul, Prod.mk_mul_mk, mul_mul_mul_comm]

theorem exists_int_mul {q : ℚ} (a : ‖(q : ℚ_[ℓ])‖ ≤ (ℓ ^ r) ^ 2) (N : ℕ) (b : N * algebraMap ℚ (Af ℓ) q ∈ Zhat ℓ) : ∃ n : ℤ, (ℓ ^ r) ^ 2 * (N * q) = n := by
  refine exists_int (ℓ := ℓ) ?_ (by simpa using mul_mem (pow_mem (pow_mem (natCast_mem _ ℓ) r) 2) b)
  push_cast
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow, inv_pow]
  exact inv_mul_le_one_of_le₀ ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ N)).trans a) (by positivity)

theorem corner_eq_zero (h : coeff 1 0 1 0 γ = 0) : γ.1 1 0 = 0 := by
  simpa [coeff, Matrix.inv_def, Matrix.adjugate_fin_two, γ.1.det_ne_zero] using h

theorem exists_triangular (h : IsCompact K) : ∃ c : ℝ, ∀ Y γ r, seen Y γ ∈ K → Within r γ → c * ℓ ^ r < Y → γ.1 1 0 = 0 := by
  obtain ⟨f, c, e⟩ := exists_coeff (ℓ := ℓ) 1 0 1 0
  obtain ⟨C, b⟩ := h.exists_bound_of_continuousOn c.fst.continuousOn
  obtain ⟨N, z, d⟩ := exists_box_subset (h.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun x g => x * (f g).2 ∈ Zhat ℓ) fun g _ =>
    (continuous_fst.mul c.snd.snd').tendsto' (0, g) 0 (zero_mul _) (isOpen_Zhat.mem_nhds (zero_mem _)))
  refine ⟨√(C * N), fun Y γ r m w l => corner_eq_zero ?_⟩
  have p : 0 < Y := lt_of_le_of_lt (by positivity) l
  have b := b _ m
  have : 0 ≤ C := (norm_nonneg _).trans b
  obtain ⟨n, k⟩ := exists_int_mul (w.norm_coeff 1 0 1 0) N (by simpa [e Y p] using d self_mem_box _ m)
  have l := pow_lt_pow_left₀ l (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by positivity)] at l
  have b : Y * Y * |(coeff 1 0 1 0 γ : ℝ)| ≤ C := by rw [Real.norm_eq_abs] at b; simpa [e Y p] using b
  have : |(n : ℝ)| < 1 := by
    rw [← Rat.cast_intCast, ← k]; push_cast; simp only [abs_mul, abs_pow, Nat.abs_cast]
    refine lt_of_mul_lt_mul_left ?_ (sq_nonneg Y)
    linarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ (ℓ ^ r) ^ 2 * N by positivity)]
  obtain rfl := Int.abs_lt_one_iff.1 (mod_cast this : |n| < 1)
  simpa [NeZero.ne ℓ, show N ≠ 0 by rintro rfl; simp at z] using k

theorem eventually_unipotent (r : ℕ) : ∀ᶠ g : G ℓ in 𝓝 1, ∀ Y ≥ 1, ∀ γ, Within r γ → seen Y γ = g →
    ∃ n : ℤ, |(n : ℝ)| ≤ Y ∧ rat γ = rat (slToRationalGL (upper (n / (ℓ ^ r) ^ 2 : ℚ))) := by
  have o : (1 : ℝ) ≤ ℓ := mod_cast NeZero.one_le
  have (i j k l : Fin 2) : ∀ᶠ g : G ℓ in 𝓝 1, ∀ Y > 0, ∀ γ, Within r γ → seen Y γ = g →
      ∃ n : ℤ, (ℓ ^ r) ^ 2 * (coeff i j k l γ - coeff (ℓ := ℓ) i j k l 1) = n ∧ |Y ^ i.1 / Y ^ j.1 * (Y ^ k.1 / Y ^ l.1) * n| < 1 := by
    obtain ⟨f, c, e⟩ := exists_coeff (ℓ := ℓ) i j k l
    have a : ∀ᶠ g in 𝓝 1, |(ℓ ^ r) ^ 2 * ((f g).1 - (f 1).1)| < 1 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
    filter_upwards [a, (c.snd.sub (continuous_const (y := (f 1).2))).tendsto' 1 0 (sub_self _) (isOpen_Zhat.mem_nhds (zero_mem _))]
    rintro _ a b Y p γ w rfl
    rw [show (1 : G ℓ) = seen Y 1 by simp [seen]] at a b
    have v : Within r (1 : RationalGLUnitDet ℓ) := fun i j => (within_of_stab (n := 0) (one_mem _) i j).trans (pow_le_pow_right₀ o zero_le)
    obtain ⟨n, h⟩ := exists_int_mul (ℓ := ℓ) (r := r) (q := coeff i j k l γ - coeff (ℓ := ℓ) i j k l 1) (by
      rw [Rat.cast_sub, sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans (max_le (w.norm_coeff ..) ((norm_neg _).trans_le (v.norm_coeff ..)))) 1 (by simpa [e Y p] using b)
    refine ⟨n, by simpa using h, ?_⟩
    rw [e Y p, e Y p] at a
    rw [← Rat.cast_intCast, ← h]; convert a using 2; push_cast; ring
  filter_upwards [this 1 0 1 0, this 0 0 1 1, this 0 1 0 0] with g a b c Y y γ w e
  have p : 0 < Y := one_pos.trans_le y
  have z : γ.1 1 0 = 0 := corner_eq_zero <| by
    obtain ⟨n, h, l⟩ := a Y p γ w e
    have l : Y * Y * |(n : ℝ)| < 1 := by simpa using l
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (mod_cast (le_mul_of_one_le_left (abs_nonneg (n : ℝ)) (by nlinarith)).trans_lt l)
    simpa [NeZero.ne ℓ, show coeff (ℓ := ℓ) 1 0 1 0 1 = 0 by simp [coeff]] using h
  obtain ⟨u, v⟩ : γ.1 0 0 ≠ 0 ∧ γ.1 1 1 ≠ 0 := by simpa only [Matrix.det_fin_two, z, mul_zero, sub_zero, mul_ne_zero_iff] using γ.1.det_ne_zero
  have d : γ.1 1 1 = γ.1 0 0 := by
    obtain ⟨n, h, l⟩ := b Y p γ w e
    have l : |(n : ℝ)| < 1 := by simpa [p.ne'] using l
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (mod_cast l)
    simp [NeZero.ne ℓ, coeff, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, z] at h
    field_simp at h; linarith
  obtain ⟨n, h, l⟩ := c Y p γ w e
  refine ⟨n, le_of_lt (by simpa [abs_of_pos p, inv_mul_lt_one₀ p] using l), ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, rat_eq_one, Subgroup.coe_mul, Units.val_mul, coe_slToRationalGL, ← h]
  use γ.1 0 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NeZero.ne ℓ, coeff, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, z, d, Matrix.mul_apply]
  field

theorem exists_seen : ∃ K : Set (G ℓ), IsCompact K ∧ ∀ g : G ℓ, ∃ k ∈ K, ∃ δ : RationalGLUnitDet ℓ, ∀ γ r, Within r γ →
    Within r (δ * γ * δ⁻¹) ∧ seen (alt g) (δ * γ * δ⁻¹) = k⁻¹ * (g * rat γ * g⁻¹) * k := by
  refine exists_reduced.imp fun K h => ⟨h.1, fun g => ?_⟩
  obtain ⟨k, m, _, ⟨δ, d, rfl⟩, e⟩ := h.2 g
  have w := within_of_stab d
  refine ⟨k, m, δ, fun γ r v => ⟨by simpa using (w.mul v).mul w.inv, ?_⟩⟩
  conv_rhs => rw [e]
  simp [seen, mul_assoc]

theorem exists_nhds_card (n) : ∃ N ∈ 𝓝 (1 : G ℓ), ∀ g, ∃ s : Finset (G ℓ), s.card ≤ 3 * alt g ∧ ∀ γ ∈ Γv ℓ n, g * γ * g⁻¹ ∈ N → γ ∈ s := by
  classical
  obtain ⟨K, c, h⟩ := exists_seen (ℓ := ℓ)
  obtain ⟨N, a, u⟩ := (eventually_unipotent (ℓ := ℓ) n.natAbs).exists_mem
  refine ⟨_, c.eventually_forall_of_forall_eventually (P := fun x k => k⁻¹ * x * k ∈ N) fun k _ =>
    Continuous.tendsto' (f := fun p : G ℓ × G ℓ => p.2⁻¹ * p.1 * p.2) (by fun_prop) _ 1 (by simp) a, fun g => ?_⟩
  obtain ⟨k, m, δ, h⟩ := h g
  refine ⟨(Finset.Icc (-⌊alt g⌋) ⌊alt g⌋).image fun b : ℤ => (rat δ)⁻¹ * rat (slToRationalGL (upper (b / (ℓ ^ n.natAbs) ^ 2 : ℚ))) * rat δ, ?_, ?_⟩
  · have := Int.floor_nonneg.2 (alt_gt g).le
    grw [Finset.card_image_le, ← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
    push_cast; linarith [Int.floor_le (alt g), one_le_alt g]
  · rintro _ ⟨γ, s, rfl⟩ l
    obtain ⟨w, e⟩ := h γ _ (within_of_stab s)
    obtain ⟨b, l, e⟩ := u _ (l k m) _ (one_le_alt g) _ w e
    exact Finset.mem_image.2 ⟨b, Finset.mem_Icc.2 (abs_le.1 (Int.le_floor.2 (mod_cast l))), by rw [← e]; simp [mul_assoc]⟩

theorem exists_card_le (h : IsCompact K) (n) : ∃ c, ∀ g g', ∃ s : Finset (G ℓ), s.card ≤ c * alt g ∧ ∀ γ ∈ Γv ℓ n, g * γ * g'⁻¹ ∈ K → γ ∈ s := by
  classical
  refine h.induction_on ⟨0, fun _ _ => ⟨∅, by simp⟩⟩ (fun A B l ⟨c, h⟩ => ⟨c, fun g g' => (h g g').imp fun s h => ⟨h.1, fun γ a b => h.2 γ a (l b)⟩⟩)
    (fun A B ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun g g' => ?_⟩) fun x _ => ?_
  · obtain ⟨⟨s, a, a'⟩, t, b, b'⟩ := And.intro (a g g') (b g g')
    exact ⟨s ∪ t, by grw [Finset.card_union_le]; push_cast; linarith, fun γ m h => Finset.mem_union.2 (h.imp (a' γ m) (b' γ m))⟩
  obtain ⟨N, a, h⟩ := exists_nhds_card (ℓ := ℓ) n
  obtain ⟨V, v, d⟩ := exists_nhds_split_inv a
  refine ⟨_, nhdsWithin_le_nhds ((continuous_mul_const x⁻¹).tendsto' x 1 (by simp) v), 3, fun g g' => ?_⟩
  obtain ⟨s, l, h⟩ := h g
  by_cases e : ∃ δ ∈ Γv ℓ n, g * δ * g'⁻¹ * x⁻¹ ∈ V
  · obtain ⟨δ, m, e⟩ := e
    refine ⟨s.image (· * δ), by grw [Finset.card_image_le, l], fun γ a b => Finset.mem_image.2 ⟨_, h _ (mul_mem a (inv_mem m)) ?_, by simp⟩⟩
    simpa [div_eq_mul_inv, mul_assoc] using d _ b _ e
  · exact ⟨s, l, fun γ a b => (e ⟨γ, a, b⟩).elim⟩

theorem exists_le_card : ∃ K : Set (G ℓ), IsCompact K ∧ ∀ g : G ℓ, ∃ s : Finset (Γv ℓ 0), alt g ≤ s.card ∧ ∀ γ ∈ s, g * γ * g⁻¹ ∈ K := by
  obtain ⟨K, c, h⟩ := exists_reduced (ℓ := ℓ)
  refine ⟨K * (real '' (upper '' Icc 0 1) * (U ℓ 1 : Set (G ℓ))) * K⁻¹,
    (c.mul (((isCompact_Icc.image continuous_upper).image continuous_real).mul isCompact_level)).mul c.inv, fun g => ?_⟩
  obtain ⟨k, m, δ, d, e⟩ := h g
  have p := alt_gt g
  generalize alt g = Y at e p
  refine ⟨(Finset.range ⌈Y⌉₊).map ⟨fun n : ℕ => ⟨_, mul_mem (mul_mem (inv_mem d) (int_mem_Γv (upper n))) d⟩, fun a b h => ?_⟩,
    by simpa using Nat.le_ceil Y, Finset.forall_mem_map.2 fun n l => ?_⟩
  · rw [Subtype.mk.injEq, mul_left_inj, mul_right_inj, ← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul, rat_eq_one] at h
    obtain ⟨q, h⟩ := h
    rw [coe_intSLToRationalGL] at h
    simpa [neg_add_eq_zero, eq_comm (a := b)] using congr($h 0 1)
  have l := (Nat.lt_ceil.1 (Finset.mem_range.1 l)).le
  refine ⟨_, mul_mem_mul m (mul_mem_mul ⟨_, ⟨n / Y, ⟨by positivity, (div_le_one p).2 l⟩, rfl⟩, rfl⟩ (int_mem_U (upper n))), _, inv_mem_inv.2 m, ?_⟩
  have : upper (n / Y) = dilation Y * (upper (n : ℤ)).map (Int.castRingHom ℝ) * (dilation Y)⁻¹ := by
    obtain ⟨t, z, y, e⟩ := exists_dilation p
    rw [eq_mul_inv_iff_mul_eq, map_upper]
    ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, e]
    fin_cases i <;> fin_cases j <;> simp [y]; field
  change _ * k⁻¹ = g * (δ⁻¹ * rat (intSLToRationalGL (upper n)) * δ) * g⁻¹
  rw [this, map_mul, mul_assoc (real _), (commute_real_fin _ _).eq, rat_int, e, map_mul, map_inv]; group

end AdelicHaarMeasure
open AdelicHaarMeasure

theorem alt_mul_le (h : IsCompact K) : ∃ c, ∀ k ∈ K, ∀ g, alt (k * g) ≤ c * alt g := by
  obtain ⟨L, l, a⟩ := exists_le_card (ℓ := ℓ)
  refine (exists_card_le ((h.inv.mul l).mul h) 0).imp fun c b k m g => ?_
  obtain ⟨⟨s, a, a'⟩, t, b, b'⟩ := And.intro (a (k * g)) (b g g)
  refine a.trans (le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn _ (fun γ n => b' γ γ.2 ?_) Subtype.val_injective.injOn)) b)
  exact ⟨_, mul_mem_mul (inv_mem_inv.2 m) (a' γ n), k, m, by group⟩

theorem card_le_alt (h : IsCompact K) (n) : ∃ c, ∀ g g',
    {γ ∈ Γv ℓ n | g * γ * g'⁻¹ ∈ K}.Finite ∧ {γ ∈ Γv ℓ n | g * γ * g'⁻¹ ∈ K}.ncard ≤ c * alt g := by
  refine (exists_card_le h n).imp fun c h g g' => ?_
  obtain ⟨s, a, b⟩ := h g g'
  have : {γ ∈ Γv ℓ n | g * γ * g'⁻¹ ∈ K} ⊆ s := fun γ m => b γ m.1 m.2
  exact ⟨s.finite_toSet.subset this, le_trans (Nat.cast_le.2 (by simpa using ncard_le_ncard this)) a⟩

theorem isSquare_of_alt (h : IsCompact K) : ∃ c : ℝ, ∀ (g) (γ : RationalGLUnitDet ℓ) (r : ℕ), g * rat γ * g⁻¹ ∈ K →
    (∀ i j, ‖(γ.1 i j : ℚ_[ℓ])‖ ≤ ℓ ^ r) → c * ℓ ^ r < alt g → IsSquare (γ.1.1.trace ^ 2 - 4 * γ.1.1.det) := by
  obtain ⟨L, l, a⟩ := exists_seen (ℓ := ℓ)
  refine (exists_triangular ((l.inv.mul h).mul l)).imp fun c b g γ r m w y => ?_
  obtain ⟨k, n, δ, a⟩ := a g
  obtain ⟨w, e⟩ := a γ r w
  have z := b _ _ r (e ▸ mul_mem_mul (mul_mem_mul (inv_mem_inv.2 n) m) n) w y
  rw [← Matrix.trace_units_conj δ.1, ← Matrix.det_units_conj δ.1 γ.1.1, show δ.1.1 * γ.1.1 * δ.1⁻¹.1 = (δ * γ * δ⁻¹).1.1 from rfl]
  generalize δ * γ * δ⁻¹ = x at z
  exact ⟨x.1 0 0 - x.1 1 1, by rw [Matrix.trace_fin_two, Matrix.det_fin_two, z]; ring⟩

end Maass.Adelic
