import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.TreeWalk

noncomputable section
namespace Maass.Automorphic.Gap
open Adelic Function MeasureTheory Set
open scoped MatrixGroups Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {φ : G ℓ → ℝ} {u v : G ℓ}

section
variable {E : Type} [NormedAddCommGroup E] (Λ : Subgroup (G ℓ)) {f : G ℓ → E}

def series (f : G ℓ → E) (g : G ℓ) : E := ∑' γ : Λ, f (g * γ)

theorem series_mul (g) {γ} (h : γ ∈ Λ) : series Λ f (g * γ) = series Λ f g := by
  simpa [series, mul_assoc] using (Equiv.mulLeft (⟨γ, h⟩ : Λ)).tsum_eq fun γ => f (g * γ)

variable [DiscreteTopology Λ]

theorem exists_terms (s : HasCompactSupport f) {K} (c : IsCompact K) : ∃ t : Finset Λ, ∀ g ∈ K, ∀ γ ∉ t, f (g * γ.1) = 0 :=
  ⟨((Subgroup.isClosed_of_discreteTopology (U := Λ)).isClosedEmbedding_subtypeVal.isCompact_preimage (c.inv.mul s)).finite_of_discrete.toFinset,
    fun g m γ n => by_contra fun e => n ((Finite.mem_toFinset _).2 ⟨g⁻¹, by simpa, _, subset_tsupport _ e, by simp⟩)⟩

theorem summable_series (s : HasCompactSupport f) (g) : Summable fun γ : Λ => f (g * γ) :=
  (exists_terms Λ s isCompact_singleton).elim fun _ h => summable_of_ne_finset_zero (h g rfl)

theorem continuous_series (c : Continuous f) (s : HasCompactSupport f) : Continuous (series Λ f) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds g
  obtain ⟨t, h⟩ := exists_terms Λ s k
  exact .congr (f := fun g => ∑ γ ∈ t, f (g * γ)) (by fun_prop) (Filter.mem_of_superset n fun x m => (tsum_eq_sum (h x m)).symm)

theorem exists_series_le (c : Continuous f) (s : HasCompactSupport f) : ∃ B > 0, ∀ g, ‖series Λ f g‖ ≤ B := by
  obtain ⟨B, p, b⟩ := (s.image (continuous_series Λ c s)).isBounded.exists_pos_norm_le
  refine ⟨B, p, fun g => ?_⟩
  by_cases! h : ∀ γ : Λ, f (g * γ) = 0
  · simp [series, h, p.le]
  · exact h.elim fun γ e => b _ ⟨_, subset_tsupport _ e, series_mul Λ g γ.2⟩

end

theorem conj_mem_V (a : u ∈ U ℓ 1) (b : v ∈ V ℓ M) : u * v * u⁻¹ ∈ V ℓ M := by
  obtain ⟨u, ⟨a₁, a₂, a₃, a₄⟩, rfl⟩ := mem_level.1 a
  obtain ⟨v, b, rfl⟩ := b
  have k : ∀ i j, u i j ∈ Zhat ℓ ∧ u⁻¹ i j ∈ Zhat ℓ := by
    simp [Fin.forall_fin_two, Matrix.adjugate_fin_two, a₁, a₄, box_le_Zhat a₂, box_le_Zhat a₃]
  refine ⟨u * v * u⁻¹, fun i j => ?_, by simp⟩
  rw [show (u * v * u⁻¹).1 - 1 = u.1 * (v.1 - 1) * u⁻¹.1 by
    rw [mul_sub, sub_mul, mul_one]; exact congrArg _ (congrArg Subtype.val (mul_inv_cancel u)).symm]
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_Zhat (sum_mem fun _ _ => Zhat_mul (k _ _).1 (b _ _)) (k _ _).2

theorem fin_mem_V {δ} (h : δ ∈ CongruenceSubgroup.Gamma M) : fin (δ : SL(2, Af ℓ)) ∈ V ℓ M := by
  refine ⟨_, fun i j => ?_, rfl⟩
  obtain ⟨n, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((δ.1 - 1) i j) M).1 (by fin_cases i <;> fin_cases j <;> simp_all)
  convert mul_Zhat (self_mem_box (M := M)) (intCast_mem (Zhat ℓ) n)
  simpa [Matrix.one_apply] using congrArg (Int.cast (R := Af ℓ)) e

theorem exists_residues [NeZero M] (d : ¬ℓ ∣ M) (h : u ∈ U ℓ M) :
    ∃ A : Finset (ZMod M), ∀ δ : SL(2, ℤ), u * fin (δ : SL(2, Af ℓ)) ∈ V ℓ M ↔ ↑M ∣ δ 0 1 ∧ ↑M ∣ δ 1 0 ∧ ↑(δ 0 0) ∈ A := by
  classical
  have k {δ : SL(2, ℤ)} (m : u * fin (δ : SL(2, Af ℓ)) ∈ V ℓ M) := (fin_int_mem_level d d).1 ((mul_mem_cancel_left h).1 (V_le_U m))
  refine ⟨Finset.univ.filter fun a : ZMod M => ∃ δ : SL(2, ℤ), u * fin (δ : SL(2, Af ℓ)) ∈ V ℓ M ∧ δ 0 0 = a, fun δ => ?_⟩
  rw [Finset.mem_filter_univ]
  refine ⟨fun m => ⟨(k m).1, (k m).2, δ, m, rfl⟩, fun ⟨b, c, γ, m, e⟩ => ?_⟩
  suffices γ⁻¹ * δ ∈ CongruenceSubgroup.Gamma M by simpa [mul_assoc] using mul_mem m (fin_mem_V this)
  have x := det_entries (δ : SL(2, ZMod M)); have y := det_entries (γ : SL(2, ZMod M)); have z := k m
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at b c z
  simpa [Matrix.mul_apply, Matrix.adjugate_fin_two, b, c, z, e, mul_comm, -Matrix.cons_mul] using And.intro y x

theorem int_mem_even (δ : SL(2, ℤ)) : rat (intSLToRationalGL δ) ∈ Γv ℓ 0 := ⟨_, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Padic.norm_int_le_one], rfl⟩

theorem apply_mul_int {E : Type} {F : G ℓ → E} (l : ∀ v ∈ V ℓ M, ∀ g, F (v * g) = F g) (e : ∀ γ ∈ Γe ℓ, ∀ g, F (g * γ) = F g) (h : u ∈ U ℓ M)
    (r) {δ} (m : δ ∈ CongruenceSubgroup.Gamma M) (d : ↑ℓ ∣ δ 1 0) : F (u * real (r * (δ : SL(2, ℝ)))) = F (u * real r) := by
  rw [← l _ (conj_mem_V (level_anti (one_dvd _) (one_dvd _) h) (fin_mem_V m)), ← e _ (rat_int_mem_Γe.2 d) (u * real r), rat_int]
  simp only [mul_assoc, inv_mul_cancel_left, ← (commute_real_fin _ _).eq]; rw [map_mul, mul_assoc]

theorem periodic_horocycle {E : Type} {F : G ℓ → E} (l : ∀ v ∈ V ℓ M, ∀ g, F (v * g) = F g) (e : ∀ γ ∈ Γe ℓ, ∀ g, F (g * γ) = F g)
    (h : u ∈ U ℓ M) (r) : Periodic (fun x : ℝ => F (u * real (r * upper (M * x)))) 1 := fun x => by
  simpa [mul_add, upper_add, mul_assoc] using apply_mul_int l e h (r * upper (M * x)) (δ := upper M) (by simp) (by simp)

structure Seed (M : ℕ) (φ : G ℓ → ℝ) : Prop where
  not_dvd : ¬ℓ ∣ M
  continuous : Continuous φ
  compact : HasCompactSupport φ
  invariant : ∀ v ∈ V ℓ M, ∀ g, φ (v * g) = φ g
  support {g} : φ g ≠ 0 → ∃ v ∈ V ℓ M, ∃ r, g = v * real r

theorem Seed.neZero (h : Seed M φ) : NeZero M := ⟨fun e => h.not_dvd (e ▸ dvd_zero ℓ)⟩

theorem Seed.compact_real (h : Seed M φ) : HasCompactSupport (φ ∘ real) :=
  .intro (isProperMap_real.isCompact_preimage h.compact) fun _ n => image_eq_zero_of_notMem_tsupport (f := φ) n

theorem mul_rat_int (u : G ℓ) (a b) (δ : SL(2, ℤ)) :
    u * real a * rat (intSLToRationalGL δ) * real b = u * fin (δ : SL(2, Af ℓ)) * real (a * (δ : SL(2, ℝ)) * b) := by
  simp only [rat_int, mul_assoc, ← (commute_real_fin _ _).eq]; simp only [map_mul, mul_assoc]

theorem Seed.exists_int (h : Seed M φ) (m : u ∈ U ℓ M) {γ a b} (k : γ ∈ Γv ℓ 0) (n : φ (u * real a * γ * real b) ≠ 0) :
    ∃ δ : SL(2, ℤ), γ = rat (intSLToRationalGL δ) ∧ 0 ≤ δ 1 0 ∧ u * fin (δ : SL(2, Af ℓ)) ∈ V ℓ M := by
  obtain ⟨v, l, r, e⟩ := h.support n
  obtain ⟨w, o, f⟩ := mem_level.1 (level_anti (one_dvd _) (one_dvd _) (mul_mem (inv_mem m) (V_le_U l)))
  obtain rfl := eq_inv_mul_iff_mul_eq.1 f
  obtain rfl : γ = real (a⁻¹ * r * b⁻¹) * fin w := by
    rw [← mul_right_inj (u * real a), ← mul_left_inj (real b), e]
    simp only [mul_assoc, ← (commute_real_fin _ _).eq]; simp [mul_assoc]
  obtain ⟨δ, p, q⟩ := (real_mul_fin_mem_Γv o).1 k
  obtain t | t := le_total 0 (δ 1 0)
  · exact ⟨δ, by rw [p, q, rat_int], t, q ▸ l⟩
  have z : rat (intSLToRationalGL (ℓ := ℓ) (-1)) = 1 := rat_eq_one.2 ⟨-1, by ext; simp [Matrix.one_apply, neg_ite]⟩
  refine ⟨δ * -1, by rw [p, q, map_mul, map_mul, z, rat_int, mul_one], by simpa, ?_⟩
  rwa [map_mul, map_mul, (real_mul_fin_eq_one.1 ((rat_int _).symm.trans z)).2, mul_one, ← q]

def twist (M : ℕ) (k : ℤ) (φ : G ℓ → ℝ) (g : G ℓ) : ℂ := ∫ y in (0 : ℝ)..1, φ (g * real (upper (M * y))) * phase (k * y)

theorem Seed.continuous_twist (h : Seed M φ) (k) : Continuous (twist M k φ) := by have := h.continuous; unfold twist; fun_prop

theorem Seed.exists_compact (h : Seed M φ) : ∃ K, IsCompact K ∧ ∀ g ∉ K, ∀ y ∈ uIcc (0 : ℝ) 1, φ (g * real (upper (M * y))) = 0 :=
  ⟨_, h.compact.isCompact.mul ((isCompact_uIcc (a := 0) (b := 1)).image (f := fun y : ℝ => (real (upper (M * y)))⁻¹) (by fun_prop)),
    fun g n y m => by_contra fun e => n ⟨_, subset_tsupport _ e, _, ⟨y, m, rfl⟩, by simp⟩⟩

theorem Seed.compact_twist (h : Seed M φ) (k) : HasCompactSupport (twist M k φ) := by
  obtain ⟨K, c, z⟩ := h.exists_compact
  exact .intro c fun g n => (intervalIntegral.integral_congr fun y m => by simp [z g n y m]).trans intervalIntegral.integral_zero

theorem Seed.series_invariant (h : Seed M φ) (k Λ) : ∀ v ∈ V ℓ M, ∀ g, series Λ (twist M k φ) (v * g) = series Λ (twist M k φ) g :=
  fun v m g => by simp only [series, twist, mul_assoc, h.invariant v m]

theorem Seed.coeff_eq [NeZero M] (h : Seed M φ) (m k : ℤ) (i : u ∈ U ℓ M) {r} (low : ∀ g, φ (real g) ≠ 0 → size g < size r) :
    ∃ A : Finset (ZMod M), ∫ x in (0 : ℝ)..1, series (Γv ℓ 0) (twist M k φ) (u * real (r * upper (M * x))) * phase (m * x) =
      ∑' δ : bigCell A, ∫ z in square, horocycleFourierIntegrand M (fun g => φ (real (r * g))) m k δ.1 z := by
  have := h.continuous; have := h.continuous_twist k
  obtain ⟨A, a⟩ := exists_residues h.not_dvd i
  obtain ⟨t, z⟩ := exists_terms (Γv ℓ 0) (h.compact_twist k)
    ((isCompact_uIcc (a := 0) (b := 1)).image (f := fun x : ℝ => u * real (r * upper (M * x))) (by fun_prop))
  let F (γ : G ℓ) (z : ℝ × ℝ) := φ (u * real (r * upper (M * z.1)) * γ * real (upper (M * z.2))) * phase (m * z.1 + k * z.2)
  have e γ : ∫ z in square, F γ z = ∫ x in (0 : ℝ)..1, twist M k φ (u * real (r * upper (M * x)) * γ) * phase (m * x) := by
    rw [square, Measure.volume_eq_prod, setIntegral_prod _ ((ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (by fun_prop)).mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))]
    simp only [twist, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc, ← integral_mul_const, F, phase_add]
    congr! 4; ring
  have f (δ : bigCell A) : F (rat (intSLToRationalGL δ.1)) = horocycleFourierIntegrand M (fun g => φ (real (r * g))) m k δ.1 := by
    ext z; simp only [F, mul_rat_int, h.invariant _ ((a _).2 δ.2.2)]; simp only [horocycleFourierIntegrand, slide, mul_assoc]
  refine ⟨A, .trans (b := ∑' γ : Γv ℓ 0, ∫ z in square, F γ z) ?_ ?_⟩
  · simp only [e]
    rw [tsum_eq_sum (s := t) fun γ n => (intervalIntegral.integral_congr fun x m => mul_eq_zero_of_left (z _ ⟨x, m, rfl⟩ γ n) _).trans
      intervalIntegral.integral_zero, ← intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    exact intervalIntegral.integral_congr fun x m => by rw [series, tsum_eq_sum (z _ ⟨x, m, rfl⟩), Finset.sum_mul]
  simp only [← f]
  refine (Injective.tsum_eq (g := fun δ : bigCell A => (⟨_, int_mem_even δ.1⟩ : Γv ℓ 0)) (fun δ γ e => ?_) fun ⟨γ, l⟩ n => ?_).symm
  · replace e : rat (intSLToRationalGL (ℓ := ℓ) (δ.1⁻¹ * γ.1)) = 1 := by simpa [inv_mul_eq_one] using e
    have e := real_eq_one.1 (real_mul_fin_eq_one.1 ((rat_int _).symm.trans e)).1
    simp only [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at e
    obtain e | e := e
    · ext i j; simpa using congr($e i j).symm
    · have : (γ.1 1 0 : ℝ) = -δ.1 1 0 := by simpa using congr($e 1 0)
      norm_cast at this; linarith [δ.2.1, γ.2.1]
  · obtain ⟨z, n⟩ := exists_ne_zero_of_integral_ne_zero n
    replace n := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul n)
    obtain ⟨δ, rfl, p, q⟩ := h.exists_int i l n
    refine ⟨⟨δ, p.lt_of_ne' fun c => ?_, (a _).1 q⟩, rfl⟩
    rw [mul_rat_int, h.invariant _ q] at n
    refine (low _ n).ne ?_
    obtain s | s := Int.eq_one_or_neg_one_of_mul_eq_one (u := δ 0 0) (v := δ 1 1) (by simpa [c] using det_entries δ) <;>
      simp [size, Matrix.mul_apply, c, s]

theorem Seed.coeffLe (h : Seed M φ) {k : ℤ} (n : k ≠ 0) : ∃ C > 0, ∀ u ∈ U ℓ M, ∀ r,
    CoeffLe (fun x => series (Γv ℓ 0) (twist M k φ) (u * real (r * upper x))) (C * size r ^ (-1 / 20 : ℝ)) := by
  have := h.neZero; have := continuous_series (Γv ℓ 0) (h.continuous_twist k) (h.compact_twist k)
  obtain ⟨B, _, b⟩ := exists_series_le (Γv ℓ 0) (h.continuous_twist k) (h.compact_twist k)
  obtain ⟨R, _, w⟩ := exists_entry_le h.compact_real
  obtain ⟨C, c⟩ := norm_sum_poincareTerm_le_rpow_size (h.continuous.comp continuous_real) h.compact_real M n
  refine ⟨max C (B / R ^ (-1 / 20 : ℝ)), by positivity, fun u i r => ?_⟩
  have p := size_pos r
  convert (CoeffLe.of_periodic (by fun_prop) (periodic_horocycle (h.series_invariant k (Γv ℓ 0))
    (fun _ m g => series_mul _ g (Γe_le false m)) i r) fun m => ?_).affine (inv_ne_zero (NeZero.ne (M : ℝ))) 0 using 2
  · simp [NeZero.ne]
  obtain l | l := le_or_gt (size r) R
  · grw [intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun x _ => by simpa using b _, ← le_max_right,
      ← Real.rpow_le_rpow_of_nonpos p l (by norm_num)]
    field_simp; simp
  · obtain ⟨A, e⟩ := h.coeff_eq m k i fun g n => (max_le (w g n 0 0) (w g n 1 0)).trans_lt l
    grw [e, ← le_max_left]; exact c r A m

end Maass.Automorphic.Gap
