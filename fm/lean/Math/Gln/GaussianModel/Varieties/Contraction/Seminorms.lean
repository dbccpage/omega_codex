import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.GenericValues

noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Finset

variable {V J I : Type} [AddCommGroup V] [Module ℝ V] [Fintype J]

theorem exists_seminorm {ι : Type*} (f : ι → V →ₗ[ℝ] ℝ) {s : ι → ℝ} (s0 : ∀ i, 0 ≤ s i) (h : ∀ x, ∃ C, ∀ i, |f i x| ≤ C * s i) :
    ∃ p : Seminorm ℝ V, ∀ x, ∀ C ≥ 0, p x ≤ C ↔ ∀ i, |f i x| ≤ C * s i := by
  let q i := (normSeminorm ℝ ℝ).comp ((s i)⁻¹ • f i)
  have k i x C (p : 0 ≤ C) : q i x ≤ C ↔ |f i x| ≤ C * s i := by
    obtain z | z := (s0 i).eq_or_lt'
    · simpa [q, z, p] using (h x).choose_spec i
    · simp [q, abs_of_pos z, inv_mul_le_iff₀' z]
  have b x : BddAbove (.range (q · x)) := have ⟨C, l⟩ := h x
    ⟨_, Set.forall_mem_range.2 fun i => (k i x _ (abs_nonneg C)).2 ((l i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (s0 i)))⟩
  refine ⟨⨆ i, q i, fun x C p => ?_⟩
  simp only [Seminorm.iSup_apply (Seminorm.bddAbove_range_iff.2 b), ← k _ x C p]
  exact ⟨fun l i => (le_ciSup (b x) i).trans l, (Real.iSup_le · p)⟩

theorem le_mul_seminorm (p q : Seminorm ℝ V) {E : Submodule ℝ V} {C} (h : ∀ x ∈ E, p x ≤ 1 → q x ≤ C) {x} (m : x ∈ E) : q x ≤ C * p x :=
  ge_of_tendsto (x := 𝓝[>] p x) (((continuous_const_mul C).tendsto _).mono_left nhdsWithin_le_nhds) <| eventually_mem_nhdsWithin.mono fun r (l : _ < r) => by
    have r0 := (apply_nonneg p x).trans_lt l
    simpa [map_smul_eq_mul, abs_of_pos r0, inv_mul_le_iff₀' r0, l.le] using h _ (E.smul_mem r⁻¹ m)

theorem eventually_forall {l : Ultrafilter I} {Y : I → Type*} {P Q : ∀ t, Y t → Prop} (one : ∀ t, ∃ y, P t y) (h : ∀ y : ∀ t, Y t, (∀ t, P t (y t)) → ∀ᶠ t in l, Q t (y t)) :
    ∀ᶠ t in l, ∀ y, P t y → Q t y := by
  choose y a b using fun t => show ∃ y, P t y ∧ (Q t y → ∀ y, P t y → Q t y) by have := one t; grind
  exact (h y a).mono b

theorem exists_contracts {l : Ultrafilter I} (E : I → Submodule ℝ V) (p q : I → Seminorm ℝ V) (c : I → J → V →ₗ[ℝ] ℝ) {C} (le : ∀ t, ∀ x ∈ E t, p t x ≤ 1 → q t x ≤ C)
    (h : ∀ x : I → V, (∀ t, x t ∈ E t ∧ p t (x t) ≤ 1) → (∀ j, Tendsto (fun t => c t j (x t)) l (𝓝 0)) → ∀ ε > 0, ∀ᶠ t in l, q t (x t) ≤ ε) :
    ∀ᶠ K in atTop, ∀ ε > 0, ∀ᶠ t in l, ∀ x ∈ E t, q t x ≤ K * ∑ j, |c t j x| + ε * p t x := by
  classical
  let B : Submodule ℝ ((I → V) × (J → ℝ)) :=
    { carrier := {x | (∃ C > 0, ∀ t, x.1 t ∈ E t ∧ p t (x.1 t) ≤ C) ∧ ∀ j, Tendsto (fun t => c t j (x.1 t)) l (𝓝 (x.2 j))}
      zero_mem' := ⟨⟨1, by simp⟩, by simp⟩
      add_mem' := fun ⟨⟨_, a, b⟩, c⟩ ⟨⟨_, d, e⟩, f⟩ => ⟨⟨_, add_pos a d, fun t => ⟨add_mem (b t).1 (e t).1, (map_add_le_add ..).trans (add_le_add (b t).2 (e t).2)⟩⟩,
        fun j => by simpa using (c j).add (f j)⟩
      smul_mem' := fun r _ ⟨⟨C, a, b⟩, c⟩ => ⟨⟨‖r‖ * C + 1, by positivity, fun t => ⟨(E t).smul_mem r (b t).1, (map_smul_eq_mul ..).trans_le (by grw [(b t).2]; simp)⟩⟩,
        fun j => by simpa using (c j).const_mul r⟩ }
  let f := LinearMap.snd .. ∘ₗ B.subtype
  obtain ⟨s, sec⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s, rfl⟩ := s.exists_extend
  choose D D0 bd using fun x : B => x.2.1
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j => eventually_ge_atTop (2 * (|C| * D (s (Pi.single j 1))))] with K K0 big ε ε0
  by_contra n
  choose x mem len sum one using fun t => show ∃ x ∈ E t, p t x ≤ 1 / ε ∧ K * ∑ j, |c t j x| ≤ 1 ∧ ((¬∀ x ∈ E t, q t x ≤ K * ∑ j, |c t j x| + ε * p t x) → q t x = 1) by
    by_cases! k : ∀ x ∈ E t, q t x ≤ K * ∑ j, |c t j x| + ε * p t x
    · exact ⟨0, zero_mem _, by simp [ε0.le], by simp, (absurd k ·)⟩
    obtain ⟨x, m, k⟩ := k
    have q0 : 0 < q t x := k.trans_le' (by positivity)
    refine ⟨_, (E t).smul_mem (q t x)⁻¹ m, ?_⟩
    simp only [map_smul_eq_mul, map_smul, smul_eq_mul, abs_mul, ← mul_sum, Real.norm_eq_abs, abs_inv, abs_of_pos q0, le_div_iff₀' ε0, mul_left_comm _ _⁻¹, inv_mul_le_one₀ q0]
    exact ⟨k.le.trans' (le_add_of_nonneg_left (by positivity)), k.le.trans' (le_add_of_nonneg_right (by positivity)), fun _ => inv_mul_cancel₀ q0.ne'⟩
  choose y lim using fun j => show ∃ y, Tendsto _ _ (𝓝 y) from
    ⟨_, tendsto_ultra l fun t => (single_le_sum (f := (|c t · (x t)|)) (by simp) (mem_univ j)).trans ((le_div_iff₀' K0).2 (sum t))⟩
  let u : B := ⟨(x, y), ⟨_, by positivity, fun t => ⟨mem t, len t⟩⟩, lim⟩
  have zero : (u - s y).1.2 = 0 := sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun sec ⟨y, u, rfl⟩)).symm
  have r0 := D0 (u - s y)
  obtain ⟨t, small, bad⟩ := ((h (fun t => (D (u - s y))⁻¹ • (u - s y).1.1 t) (fun t => ⟨(E t).smul_mem _ (bd _ t).1, by
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_one₀ r0]; exact (bd _ t).2⟩)
    (fun j => by simpa only [zero, Pi.zero_apply, mul_zero, map_smul] using! ((u - s y).2.2 j).const_mul _) ((D (u - s y))⁻¹ * (1 / 4)) (by positivity)).and (Ultrafilter.eventually_not.2 n)).exists
  rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg r0.le, mul_le_mul_iff_right₀ (inv_pos.2 r0)] at small
  have : q t ((s y).1.1 t) ≤ ∑ j, |y j| * (K / 2) := by
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, Submodule.coe_sum, Prod.fst_sum, Finset.sum_apply]
    refine (le_sum_of_subadditive _ (map_zero _).le (map_add_le_add (q t)) ..).trans (sum_le_sum fun j _ => (map_smul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
    grw [le_mul_seminorm _ _ (le t) (bd _ t).1, le_abs_self C, (bd _ t).2]; linarith only [big j]
  rw [← sum_mul] at this
  linarith only [this, show q t (x t - (s y).1.1 t) ≤ _ from small, one t bad, le_map_add_map_sub (q t) (x t) ((s y).1.1 t),
    le_of_tendsto' ((tendsto_finsetSum univ fun j _ => (lim j).abs).const_mul K) sum]

end GaussianVarieties.Contract
