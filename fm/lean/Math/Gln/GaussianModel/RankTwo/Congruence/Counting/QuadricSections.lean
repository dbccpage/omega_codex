import Gln.GaussianModel.RankTwo.Congruence.Counting.Yomdin

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter
variable {ε ξ : ℝ}

theorem yield_mul_left (N) (x t : ℕ → ℝ) (h h' : ℝ → ℝ) : yield N (ξ * x ·) t h h' = yield N x t h (fun y => h' (ξ * y) / ξ) / ξ := by
  rw [yield, yield, sum_div]
  exact sum_congr rfl fun j _ => by simp only [← mul_sub, div_eq_mul_inv, mul_inv]; ring

theorem yield_mul_right (p : 0 < ξ) (N) (x t : ℕ → ℝ) (h h' : ℝ → ℝ) : yield N x (ξ * t ·) h h' = ξ * yield N x t (fun y => h (ξ * y) / ξ) h' := by
  rw [yield, yield, mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_left_comm, mul_sub ξ, mul_div_cancel₀ _ p.ne', mul_assoc]

theorem exists_fine (p : 0 < ε) : ∃ k : ℕ, 0 < k ∧ 11 / k ≤ ε :=
  ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat 11).eventually (ge_mem_nhds p))).exists

theorem once (p : 0 < ε) : ∀ᶠ Λ in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {V : Block K P} {r κ M A},
    Cuttable w V Λ r κ M A → 0 < w.mass → ∃ a, V.Gains w Λ r M A a ∧
      2 * unitHull w r κ M A V.e 1 ≤ a + unitHull w (r * V.rank) (κ * V.degree) M (fun z => A z ⊔ V.kernel z) V.θ Λ + ε * w.mass := by
  obtain ⟨k, k0, fine⟩ := exists_fine p
  filter_upwards [eventually_ge_atTop (k : ℝ), yomdin (k ^ 2) (t := fun j => second k (j + 1)) (strictMono_first k0) (by simp [first])
    (fun _ _ => by unfold second; positivity) (half_pos p)] with Λ l y K _ _ P w V r κ M A h m
  obtain ⟨θ, ⟨lo, hi⟩, a, g, y⟩ := y h m
  obtain ⟨⟨_, _, -, e, -⟩, -, b, _, _, -⟩ := id h
  have := e.trans_le lo
  refine ⟨a, g, ?_⟩
  grw [yield_first k0, ← le_root k0 (h.le_unitHull lo) unitHull_nonneg, ← unitHull_nonneg (t := 0), unitHull_mono b hi l] at y
  linear_combination y + 3 / k * h.unitHull_le e zero_le_one + 3 / 11 * w.mass * fine + 5 / 22 * w.mass * p.le

theorem twice (p : 0 < ε) (q : 0 < ξ) : ∀ᶠ Λ in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {V C : Block K P} {r κ M A},
    Cuttable w V Λ r κ M A → C.Fine w Λ → C.Off M (fun z => A z ⊔ V.kernel z) → V.θ ≤ C.e → 0 < w.mass →
      ∃ a b, V.Gains w Λ r M A a ∧ C.Gains w Λ (r * V.rank) M (fun z => A z ⊔ V.kernel z) b ∧ 3 * unitHull w r κ M A V.e 1 ≤ ξ * a + b / ξ +
        unitHull w (r * V.rank * C.rank) (κ * V.degree * C.degree) M (fun z => A z ⊔ V.kernel z ⊔ C.kernel z) C.θ Λ + ε * w.mass := by
  obtain ⟨k, k0, fine⟩ := exists_fine (ε := ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (k : ℝ), yomdin (k ^ 2) (t := third k) (ε := ε / 3 / ξ) ((strictMono_second k0).const_mul q) (by simp [second])
    (fun _ h => third_nonneg (mod_cast h)) (by positivity), yomdin (k ^ 2) (t := fun j => ξ * second k (j + 1)) (ε := ε / 3 * ξ) (strictMono_first k0)
    (by simp [first]) (fun _ _ => by unfold second; positivity) (by positivity)] with Λ l y y' K _ _ P w V C r κ M A h f o deep m
  obtain ⟨⟨_, _, -, e, -⟩, -, bd, _, _, -⟩ := id h
  obtain ⟨_, _, -, e', -⟩ := id f
  obtain ⟨θ, ⟨lo, hi⟩, a, g, y⟩ := y h m
  obtain ⟨θ', ⟨lo', hi'⟩, b, g', y'⟩ := y' (κ := κ * V.degree) ⟨f, o, bd, by positivity, by positivity, h.rankLE_mul⟩ m
  have := e.trans_le lo; have := e'.trans_le lo'
  refine ⟨a, b, g, g', ?_⟩
  rw [yield_mul_left] at y
  grw [yield_mul_right q, yield_first k0, ← unitHull_nonneg (t := 0), unitHull_mono bd hi' l] at y'
  set H := unitHull w (r * V.rank) (κ * V.degree) M fun z => A z ⊔ V.kernel z
  have mid : root k (fun y => H θ (ξ * y) / ξ) ≤ root k fun y => H θ' (ξ * y) / ξ := by
    simp only [root, second]; gcongr; exact unitHull_mono bd (by linarith) le_rfl
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) ξ * y + y' / ξ + mid + 11 / k * h.unitHull_le e zero_le_one + w.mass * fine +
    le_yield_add_root k0 (h.le_unitHull lo) unitHull_nonneg (fun y => H θ (ξ * y) / ξ) (div_nonneg unitHull_nonneg q.le)

end RankTwoForms.Congruence.Count
