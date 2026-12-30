import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs

noncomputable section
namespace RankTwoForms.Descent
open Filter Topology MeasureTheory Finset
variable {φ : Lattices.Lat → ℝ} {U V : Set Lattices.Lat} {ε : ℝ}

theorem Near.integrable (f : Lattices.Lat → ℝ) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : Integrable f :=
  b.elim fun C h => .of_bound m.aestronglyMeasurable C (.of_forall h)

@[fun_prop] theorem bdd_centred : Bdd (centred U) := ((Bdd.const 1).indicator U).sub (.const _)

theorem measurable_centred (u : MeasurableSet U) : Measurable (centred U) := (measurable_const.indicator u).sub_const _

theorem isType_centred (u : MeasurableSet U) : IsType (centred U) :=
  ⟨measurable_centred u, bdd_centred, (integral_sub ((integrable_const 1).indicator u) (integrable_const _)).trans (by simp [u])⟩

theorem integral_centred_mul (u : MeasurableSet U) (v : MeasurableSet V) : ∫ Λ, centred U Λ * centred V Λ = volume.real (U ∩ V) - volume.real U * volume.real V := by
  have e (Λ) : centred U Λ * centred V Λ =
      centred (U ∩ V) Λ - volume.real V * centred U Λ - volume.real U * centred V Λ + (volume.real (U ∩ V) - volume.real U * volume.real V) := by
    simp only [centred, Set.inter_indicator_one, Pi.mul_apply]; ring
  have := measurable_centred u; have := measurable_centred v; have := measurable_centred (u.inter v)
  simp only [e]
  rw [integral_add (Near.integrable _) (Near.integrable _), integral_sub (Near.integrable _) (Near.integrable _), integral_sub (Near.integrable _) (Near.integrable _)]
  simp [integral_const_mul, (isType_centred u).mean, (isType_centred v).mean, (isType_centred (u.inter v)).mean]

theorem Near.le_of_sq_le_integral {r : ℝ} (h : r ^ 2 ≤ ∫ Λ, φ Λ ^ 2) (b : ∀ Λ, |φ Λ| ≤ ε) : r ≤ ε :=
  le_of_sq_le_sq (h.trans <| (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (ε ^ 2))
    (.of_forall fun Λ => sq_le_sq' (abs_le.1 (b Λ)).1 (abs_le.1 (b Λ)).2)).trans (by simp)) ((abs_nonneg _).trans (b default))

theorem IsType.exists_steps (h : IsType φ) : ∃ C, ∀ ε > 0, ∃ (t : Finset ℚ) (c : ℚ → ℝ), 0 ≤ c ∧ ∑ q ∈ t, c q ≤ C ∧
    ∀ Λ, |φ Λ - ∑ q ∈ t, c q * centred {Λ | q < φ Λ} Λ| ≤ ε := by
  obtain ⟨m, bdd, mean⟩ := h
  obtain ⟨M, b⟩ : ∃ M : ℕ, ∀ Λ, |φ Λ| ≤ M := bdd.elim fun C h => ⟨⌈C⌉₊, fun Λ => (h Λ).trans (Nat.le_ceil C)⟩
  refine ⟨2 * M, fun ε e => ?_⟩
  obtain ⟨n, l⟩ := exists_nat_gt ε⁻¹
  have p := (inv_pos.2 e).trans l
  let t := (range (2 * M * n)).map ⟨fun j : ℕ => (j / n - M : ℚ), fun _ _ => by simp [Nat.cast_pos.1 p |>.ne']⟩
  refine ⟨t, fun _ => (n : ℝ)⁻¹, fun _ => (inv_pos.2 p).le, by simp [t, p.ne'], ?_⟩
  have u (q : ℚ) := isType_centred (measurableSet_lt (measurable_const (a := (q : ℝ))) m)
  have := fun q => (u q).measurable
  let g Λ := φ Λ - ∑ q ∈ t, (n : ℝ)⁻¹ * centred {Λ | q < φ Λ} Λ
  have zero : ∫ Λ, g Λ = 0 := by
    rw [integral_sub (Near.integrable _) (Near.integrable _), integral_finsetSum _ fun _ _ => Near.integrable _]; simp [integral_const_mul, mean, (u _).mean]
  have count (Λ) : ∑ q ∈ t, {Λ | q < φ Λ}.indicator 1 Λ = (⌈(φ Λ + M) * n⌉₊ : ℝ) := by
    have : ⌈(φ Λ + M) * n⌉₊ ≤ 2 * M * n := Nat.ceil_le.2 (by push_cast; gcongr; linarith [(abs_le.1 (b Λ)).2])
    refine (sum_map ..).trans (show ∑ j ∈ range _, {Λ | ((j / n - M : ℚ) : ℝ) < φ Λ}.indicator 1 Λ = _ from ?_)
    simp [Set.indicator_apply, sub_lt_iff_lt_add, div_lt_iff₀ p, ← Nat.lt_ceil, range_eq_Ico, -Nat.Ico_zero_eq_range, this]
  have osc (Λ Λ') : g Λ - g Λ' ≤ ε := by
    refine le_trans (le_of_mul_le_mul_right ?_ p) (inv_lt_of_inv_lt₀ e l).le
    simp only [g, centred, ← mul_sum, sum_sub_distrib, count]; field_simp
    linarith [Nat.le_ceil (n * (φ Λ + M)), Nat.ceil_lt_add_one (mul_nonneg p.le (neg_le_iff_add_nonneg.1 (abs_le.1 (b Λ')).1))]
  intro Λ
  have := norm_integral_le_of_norm_le_const (μ := volume) (f := fun Λ' => g Λ - g Λ') (.of_forall fun _ => abs_sub_le_iff.2 ⟨osc _ _, osc _ _⟩)
  rw [integral_sub (integrable_const _) (Near.integrable _), zero] at this
  simpa using this

theorem IsType.exists_vector (h : IsType φ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (v : ℚ → H)
    (le : ∀ (t : Finset ℚ) (c : ℚ → ℝ), ‖∑ q ∈ t, c q • v q‖ ^ 2 ≤ ∫ Λ, (∑ q ∈ t, c q * centred {Λ | q < φ Λ} Λ) ^ 2) :
    ∃ η, ∀ (t : Finset ℚ) (c : ℚ → ℝ), ‖η - ∑ q ∈ t, c q • v q‖ ^ 2 ≤ ∫ Λ, (φ Λ - ∑ q ∈ t, c q * centred {Λ | q < φ Λ} Λ) ^ 2 := by
  have sub (t t' : Finset ℚ) (c c' : ℚ → ℝ) := le (t ∪ t') fun q => (if q ∈ t then c q else 0) - if q ∈ t' then c' q else 0
  simp only [sub_smul, sub_mul, sum_sub_distrib, ite_smul, ite_mul, zero_smul, zero_mul, sum_ite_mem, union_inter_cancel_left, union_inter_cancel_right] at sub
  obtain ⟨_, k⟩ := h.exists_steps
  choose t c _ _ k using fun n : ℕ => k (1 / (n + 1)) Nat.one_div_pos_of_nat
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have k' {N n : ℕ} (l : N ≤ n) (Λ) := (k n Λ).trans (Nat.one_div_le_one_div l)
  obtain ⟨η, s⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0 (s := fun n => ∑ q ∈ t n, c n q • v q) _ (fun n m N a b =>
    (dist_eq_norm ..).trans_le <| Near.le_of_sq_le_integral (sub ..) fun Λ => (dist_triangle_left (α := ℝ) _ _ (φ Λ)).trans (add_le_add (k' a Λ) (k' b Λ))) (by simpa using z.add z)
  have m (q : ℚ) := measurable_centred (measurableSet_lt (measurable_const (a := (q : ℝ))) h.measurable)
  have := h.measurable; have := h.bdd
  refine ⟨η, fun t' c' => le_of_tendsto_of_tendsto' ((s.sub_const _).norm.pow 2) ?_ fun n => sub _ t' _ c'⟩
  refine tendsto_integral_of_dominated_convergence (fun Λ => (|φ Λ - ∑ q ∈ t', c' q * centred {Λ | q < φ Λ} Λ| + 1) ^ 2)
    (fun _ => (Near.integrable _).1) (Near.integrable _) (fun n => .of_forall fun Λ => ?_) (.of_forall fun Λ => (Tendsto.sub_const ?_ _).pow 2)
  · have := k' n.zero_le Λ
    rw [norm_pow, Real.norm_eq_abs]; gcongr
    rw [abs_sub_comm, Nat.cast_zero, zero_add, div_one] at this
    exact (abs_sub_le _ (φ Λ) _).trans (by linarith)
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (abs_sub_comm ..).trans_le (k n Λ)) z)

end RankTwoForms.Descent
