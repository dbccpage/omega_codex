import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Induced

noncomputable section

open Matrix MeasureTheory Finset FontaineMazurTheory.Automorphy.Hecke
open Science.SphericalFunctions hiding IsWhittaker

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k l N : ℕ}

local notation "𝔽" => v.adicCompletion K

variable {g κ : Local v (k + l)} {m : Local v k × Local v l} {u u' : Fin k → Fin l → v.adicCompletion K}

theorem norm_mul_entry_le {A : Matrix (Fin k) (Fin n) 𝔽} {B : Matrix (Fin n) (Fin l) 𝔽} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j) : ‖(A * B) i j‖ ≤ a * b :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun _ _ => norm_mul_le_of_le (hA ..) (hB ..)

theorem norm_le_iff_entries {r : ℝ} (hr : 0 ≤ r) : ‖u‖ ≤ r ↔ ∀ i j, ‖u i j‖ ≤ r := by
  simp only [pi_norm_le_iff_of_nonneg hr]

theorem entry_le_norm (u : Fin k → Fin l → 𝔽) : ∀ i j, ‖of u i j‖ ≤ ‖u‖ := (norm_le_iff_entries (norm_nonneg u)).1 le_rfl

theorem order_unipotent {g : Local v n} (h : g ∈ unipotent n 𝔽) : order g = 0 := by
  obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 h
  simp [order]

theorem shear_mem_maximalCompact_iff : shear u ∈ RamanujanSelberg.KO v (k + l) ↔ ‖u‖ ≤ 1 := by
  rw [mem_maximalCompact_iff_order_eq_zero, and_iff_left (order_unipotent (shear_mem u)), norm_le_iff_entries zero_le_one]
  refine ⟨fun h i j => by simpa [entry₁₂] using h (Fin.castAdd l i) (Fin.natAdd k j), fun h i j => ?_⟩
  have one {n} : SymplecticTransfer.IsIntegralMatrix₃ v (1 : Matrix (Fin n) (Fin n) 𝔽) := (mem_maximalCompact_iff_integral_inv.1 (one_mem (RamanujanSelberg.KO v n))).1
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [entry₁₁, entry₁₂, entry₂₁, entry₂₂, b₁₁_shear, b₁₂_shear, b₂₁_shear, b₂₂_shear, Matrix.zero_apply, norm_zero,
      zero_le_one, one _ _, of_apply, h]

theorem norm_superSum_le {g : Local v n} (h : g ∈ RamanujanSelberg.KO v n) : ‖superSum g.val‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      split_ifs; exacts [(mem_maximalCompact_iff_integral_inv.1 h).1 i j, by simp]

theorem norm_conjBy (h₁ : m.1 ∈ RamanujanSelberg.KO v k) (h₂ : m.2 ∈ RamanujanSelberg.KO v l) : ‖conjBy m u‖ = ‖u‖ := by
  have le {m : Local v k × Local v l} (h₁ : m.1 ∈ RamanujanSelberg.KO v k) (h₂ : m.2 ∈ RamanujanSelberg.KO v l) (u) : ‖conjBy m u‖ ≤ 1 * ‖u‖ * 1 :=
    (norm_le_iff_entries (by positivity)).2 (norm_mul_entry_le (by positivity) zero_le_one
      (norm_mul_entry_le zero_le_one (norm_nonneg u) (mem_maximalCompact_iff_integral_inv.1 h₁).1 (entry_le_norm u)) (mem_maximalCompact_iff_integral_inv.1 h₂).2)
  exact le_antisymm (by simpa using le h₁ h₂ u)
    (by simpa [conjBy_inv] using le (m := m⁻¹) (inv_mem h₁) (inv_mem h₂) (conjBy m u))

theorem torusAt_eq_levi (μ : Fin (k + l) → ℤ) :
    torusAt v μ = levi (torusAt v fun i => μ (Fin.castAdd l i), torusAt v fun i => μ (Fin.natAdd k i)) := by
  apply ext_blocks <;> simp <;> ext1 i j <;>
    simp [b₁₁, b₁₂, b₂₁, b₂₂, torus_val, diagonal_apply, (castAdd_lt_natAdd ..).ne, (castAdd_lt_natAdd ..).ne']

theorem torus_conj_mem_maximalCompact_iff {g : Local v n} {μ : Fin n → ℤ} : torusAt v μ * g * (torusAt v μ)⁻¹ ∈ RamanujanSelberg.KO v n ↔
    (∀ i j, ‖g.val i j‖ ≤ RamanujanSelberg.q v ^ (μ i - μ j)) ∧ order g = 0 := by
  refine mem_maximalCompact_iff_order_eq_zero.trans (and_congr (forall₂_congr fun i j => ?_) (by simp))
  rw [torus_conj_apply, norm_mul, norm_zpow, norm_unif, _root_.inv_zpow, inv_mul_le_one₀ (zpow_pos (q_pos v) _)]

def grade (g : Local v (k + l)) : ℤ := order (leviPart g).2

theorem HasLevi.grade_eq (h : HasLevi (g * κ) m) (hκ : κ ∈ RamanujanSelberg.KO v (k + l)) : grade g = order m.2 := by
  obtain ⟨a, -, b, hb, e⟩ := h.leviPart_eq hκ
  simp [grade, e, (mem_maximalCompact_iff_order_eq_zero.1 hb).2]

theorem grade_mul_right : ∀ κ ∈ RamanujanSelberg.KO v (k + l), ∀ g, grade (g * κ) = grade g := fun κ hκ g =>
  let ⟨κ', hκ', h⟩ := leviPart_spec (g * κ)
  ((mul_assoc g κ κ' ▸ h).grade_eq (mul_mem hκ hκ')).symm

variable (v k l) in
def step (N : ℕ) : Local v (k + l) := torusAt v fun i => if i.val < k then N else 0

@[simp] theorem step_zero : step v k l 0 = 1 := by simpa [step] using! torus_zero

theorem step_eq : step v k l N = levi (torusAt v fun _ => N, 1) := by
  rw [step, torusAt_eq_levi]
  congr 2
  · simp
  · simpa using! torus_zero

theorem hasLevi_step : HasLevi (step v k l N * 1) (torusAt v fun _ => N, 1) := by
  rw [mul_one, step_eq]; exact hasLevi_levi _

theorem grade_bound (N : ℕ) (hg : g ∈ RamanujanSelberg.KO v (k + l) ∨ b₂₂ g⁻¹ = 1) :
    0 ≤ grade (g * step v k l N) ∧ ∀ i j, ‖b₁₂ g⁻¹ i j‖ ≤ RamanujanSelberg.q v ^ (grade (g * step v k l N) - N) := by
  obtain ⟨κ, hκ, h⟩ := leviPart_spec (g * step v k l N)
  rw [grade]
  generalize leviPart (g * step v k l N) = m at h
  have e₁ := b₁₂_mul g⁻¹ (g * step v k l N * κ)
  have e₂ := b₂₂_mul g⁻¹ (g * step v k l N * κ)
  rw [h.2, h.3, Matrix.mul_zero, zero_add, mul_assoc, inv_mul_cancel_left] at e₁ e₂
  have le (i j) : ‖(step v k l N * κ).val i j‖ ≤ RamanujanSelberg.q v ^ (-if i.val < k then (N : ℤ) else 0) := by
    rw [step, torus_mul_apply, norm_mul, norm_zpow, norm_unif, _root_.inv_zpow']
    exact mul_le_of_le_one_right (zpow_pos (q_pos v) _).le ((mem_maximalCompact_iff_integral_inv.1 hκ).1 i j)
  have one : SymplecticTransfer.IsIntegralMatrix₃ v (step v k l N * κ).val := fun i j =>
    (le i j).trans (zpow_le_one_of_nonpos₀ (one_lt_q v).le (by omega))
  have int : SymplecticTransfer.IsIntegralMatrix₃ v m.2.val := by
    rcases hg with hg | hg
    · rw [← h.3, mul_assoc]; exact fun _ _ => integral_mul (mem_maximalCompact_iff_integral_inv.1 hg).1 one _ _
    · rw [hg, Matrix.one_mul] at e₂; rw [← e₂]; exact fun _ _ => one _ _
  obtain ⟨d, -, hd⟩ := exists_mem_layer int
  have inv (i j) : ‖(m.2⁻¹).val i j‖ ≤ RamanujanSelberg.q v ^ order m.2 := by
    let A : Matrix (Fin l) (Fin l) (v.adicCompletionIntegers K) := of fun i j =>
      ⟨m.2.val i j, Valued.toNormedField.norm_le_one_iff.1 (int i j)⟩
    have adj : (A.adjugate i j).1 = m.2.val.adjugate i j :=
      congrFun₂ ((v.adicCompletionIntegers K).subtype.map_adjugate A) i j
    rw [coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, Ring.inverse_eq_inv, norm_inv, Hecke.norm_det,
      _root_.zpow_neg, inv_inv, ← adj]
    exact mul_le_of_le_one_right (zpow_pos (q_pos v) _).le (Valued.toNormedField.norm_le_one_iff.2 (A.adjugate i j).2)
  refine ⟨by omega, ?_⟩
  rw [sub_eq_neg_add, zpow_add₀ (q_pos v).ne', ← Matrix.mul_one (b₁₂ g⁻¹), ← m.2.mul_inv, ← Matrix.mul_assoc, ← e₁]
  exact norm_mul_entry_le (zpow_pos (q_pos v) _).le (zpow_pos (q_pos v) _).le
    (fun i j => (le _ _).trans (by simp)) inv

theorem grade_shear_bound (u : Fin k → Fin l → 𝔽) (N : ℕ) :
    0 ≤ grade (shear u * step v k l N) ∧ ‖u‖ ≤ RamanujanSelberg.q v ^ (grade (shear u * step v k l N) - N) := by
  simpa [norm_le_iff_entries (zpow_pos (q_pos v) _).le, ← shear_neg] using
    grade_bound (g := shear u) N (.inr (by simp [← shear_neg]))

theorem mk_mul_step_eq {g' : Local v (k + l)} : (g * step v k l N : _ ⧸ RamanujanSelberg.KO v (k + l)) = (g' * step v k l N : Local v _) ↔
    (∀ i j, ‖(g⁻¹ * g').val i j‖ ≤ RamanujanSelberg.q v ^ ((if j.val < k then (N : ℤ) else 0) - if i.val < k then (N : ℤ) else 0)) ∧
      order (g⁻¹ * g') = 0 := by
  have := torus_conj_mem_maximalCompact_iff (g := g⁻¹ * g') (μ := -fun i : Fin (k + l) => if i.val < k then (N : ℤ) else 0)
  simpa only [QuotientGroup.eq, step, torusAt, torus_neg, inv_inv, _root_.mul_inv_rev, mul_assoc, Pi.neg_apply,
    neg_sub_neg] using this

theorem mk_mul_step_of_le {g' : Local v (k + l)} (mem : g⁻¹ * g' ∈ RamanujanSelberg.KO v (k + l))
    (le : ∀ i j, ‖b₁₂ (g⁻¹ * g') i j‖ ≤ RamanujanSelberg.q v ^ (-N : ℤ)) :
    (QuotientGroup.mk (g * step v k l N) : _ ⧸ RamanujanSelberg.KO v (k + l)) = QuotientGroup.mk (g' * step v k l N) := by
  refine mk_mul_step_eq.2 ⟨fun i j => ?_, (mem_maximalCompact_iff_order_eq_zero.1 mem).2⟩
  cases i using Fin.addCases <;> cases j using Fin.addCases
  case left.right i j => exact (le i j).trans (by simp)
  all_goals exact ((mem_maximalCompact_iff_integral_inv.1 mem).1 _ _).trans (one_le_zpow₀ (one_lt_q v).le (by simp))

theorem mk_shear_eq : (QuotientGroup.mk (shear u * step v k l N) : _ ⧸ RamanujanSelberg.KO v (k + l)) =
    QuotientGroup.mk (shear u' * step v k l N) ↔ u' ∈ Metric.closedBall u (RamanujanSelberg.q v ^ (-N : ℤ)) := by
  have e : (shear u)⁻¹ * shear u' = shear (u' - u) := by rw [sub_eq_neg_add, shear_add, shear_neg]
  have iff := norm_le_iff_entries (u := u' - u) (zpow_pos (q_pos v) (-N)).le
  rw [mem_closedBall_iff_norm]
  refine ⟨fun h => iff.2 fun i j => ?_, fun h => mk_mul_step_of_le ?_ ?_⟩
  · simpa [e, entry₁₂] using (mk_mul_step_eq.1 h).1 (Fin.castAdd l i) (Fin.natAdd k j)
  · exact e ▸ shear_mem_maximalCompact_iff.2 (h.trans (zpow_le_one_of_nonpos₀ (one_lt_q v).le (by omega)))
  · rw [e, b₁₂_shear]; exact iff.1 h

theorem exists_mk_shear_eq (hκ : κ ∈ RamanujanSelberg.KO v (k + l)) (h : grade (κ * step v k l N) < N) :
    ∃ u, (QuotientGroup.mk (κ * step v k l N) : _ ⧸ RamanujanSelberg.KO v (k + l)) = QuotientGroup.mk (shear u * step v k l N) := by
  have small := (grade_bound N (.inl hκ)).2
  have lt := zpow_lt_one_of_neg₀ (one_lt_q v) (sub_neg.2 h)
  have pos := (zpow_pos (q_pos v) (grade (κ * step v k l N) - N)).le
  generalize RamanujanSelberg.q v ^ (grade (κ * step v k l N) - N) = r at *
  have int := (mem_maximalCompact_iff_integral_inv.1 hκ).1
  let L : (Fin k → Fin l → 𝔽) →ₗ[𝔽] Fin k → Fin l → 𝔽 := mulLeftLinearMap (Fin l) 𝔽 (b₁₁ κ⁻¹ * b₁₁ κ)
  have hL (w) : of (L w) = b₁₁ κ⁻¹ * b₁₁ κ * of w := rfl
  have le (w) : ‖w‖ ≤ ‖L w‖ := by
    have h1 : ‖w‖ ≤ max ‖L w‖ (r * 1 * ‖w‖) := (norm_le_iff_entries (by positivity)).2 fun i j => by
      have e : of w = of (L w) + b₁₂ κ⁻¹ * b₂₁ κ * of w := by
        rw [hL, ← Matrix.add_mul, ← b₁₁_mul, inv_mul_cancel, b₁₁_one, Matrix.one_mul]
      exact (congrArg norm (congrFun₂ e i j)).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (entry_le_norm _ i j) (norm_mul_entry_le (by positivity) (norm_nonneg w)
          (norm_mul_entry_le (B := b₂₁ κ) pos zero_le_one small fun _ _ => int _ _) (entry_le_norm w) i j)))
    exact (le_max_iff.1 h1).elim id fun _ => by nlinarith [norm_nonneg (L w)]
  obtain ⟨w, hw⟩ := L.surjective_of_injective ((injective_iff_map_eq_zero L).2 fun w h => by simpa [h] using le w)
    (of.symm (-b₁₂ κ⁻¹))
  have one : ‖w‖ ≤ 1 := (le w).trans ((norm_le_iff_entries zero_le_one).2 fun i j => by
    simpa only [hw, of_symm_apply, Matrix.neg_apply, norm_neg] using (small i j).trans lt.le)
  refine ⟨of.symm (b₁₁ κ * of w), mk_mul_step_of_le (mul_mem (inv_mem hκ) (shear_mem_maximalCompact_iff.2 ?_)) fun i j => ?_⟩
  · exact (norm_le_iff_entries zero_le_one).2 fun i j => (norm_mul_entry_le (A := b₁₁ κ) zero_le_one (norm_nonneg w)
      (fun _ _ => int _ _) (entry_le_norm w) i j).trans (by simpa)
  · simpa [← Matrix.mul_assoc, ← hL, hw] using pow_nonneg (q_pos v).le N

variable (μ : Measure (Fin k → Fin l → v.adicCompletion K)) [μ.IsAddHaarMeasure] {f : Local v (k + l) → ℂ}

theorem eq_of_mk_eq {f : Local v n → ℂ} (hf : Fixed (RamanujanSelberg.KO v n) f) {g g' : Local v n}
    (h : (g : _ ⧸ RamanujanSelberg.KO v n) = g') : f g' = f g := by
  simpa using hf _ (QuotientGroup.eq.1 h) g

theorem integral_eq_hecke (hf : Fixed (RamanujanSelberg.KO v (k + l)) f) (low : ∀ g, f g ≠ 0 → grade g < N) :
    ∫ u, f (shear u * step v k l N) ∂μ =
      μ.real (Metric.closedBall 0 (RamanujanSelberg.q v ^ (-N : ℤ))) * heckeOperator (RamanujanSelberg.KO v (k + l)) (step v k l N) f 1 := by
  classical
  have ball : ∀ y ∈ (finite_orbit' (step v k l N)).toFinset, ∃ u₀, ∀ u,
      (if y = QuotientGroup.mk (shear u * step v k l N) then f y.out else 0) =
        (Metric.closedBall u₀ (RamanujanSelberg.q v ^ (-N : ℤ))).indicator (fun _ => f y.out) u := fun y hy => by
    by_cases zero : f y.out = 0
    · simp [zero]
    obtain ⟨κ, e⟩ := (Set.Finite.mem_toFinset _).1 hy
    change QuotientGroup.mk (κ.1 * step v k l N) = y at e
    obtain ⟨u₀, h⟩ := exists_mk_shear_eq κ.2 (low _ (eq_of_mk_eq hf (e.trans y.out_eq'.symm) ▸ zero))
    exact ⟨u₀, fun u => by simp only [Set.indicator_apply, ← mk_shear_eq, ← h, e]⟩
  choose! u₀ ball using ball
  have eq (u) : f (shear u * step v k l N) = ∑ y ∈ (finite_orbit' (step v k l N)).toFinset,
      (Metric.closedBall (u₀ y) (RamanujanSelberg.q v ^ (-N : ℤ))).indicator (fun _ => f y.out) u := by
    rw [← sum_congr rfl fun y hy => ball y hy u, sum_ite_eq', ← eq_of_mk_eq hf (QuotientGroup.out_eq' _), eq_comm,
      ite_eq_left_iff, not_imp_comm, Set.Finite.mem_toFinset]
    exact fun h => ⟨⟨shear u, shear_mem_maximalCompact_iff.2 ((grade_shear_bound u N).2.trans
      (zpow_le_one_of_nonpos₀ (one_lt_q v).le (sub_nonpos.2 (low _ (Ne.symm h)).le)))⟩, rfl⟩
  simp only [eq]
  rw [integral_finsetSum _ fun y _ =>
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall, hecke_eq_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ measurableSet_closedBall, Measure.addHaar_real_closedBall_center, one_mul, Complex.real_smul]

omit [μ.IsAddHaarMeasure] in
theorem integral_grade_zero (hf : Fixed (RamanujanSelberg.KO v (k + l)) f) (low : ∀ g, f g ≠ 0 → grade g = 0) (N : ℕ) :
    ∫ u, f (shear u * step v k l N) ∂μ = μ.real (Metric.closedBall 0 (RamanujanSelberg.q v ^ (-N : ℤ))) * f (step v k l N) := by
  rw [← Complex.real_smul, ← integral_indicator_const _ measurableSet_closedBall]
  congr 1; ext u
  by_cases h : u ∈ Metric.closedBall 0 (RamanujanSelberg.q v ^ (-N : ℤ))
  · rw [Set.indicator_of_mem h, eq_of_mk_eq hf (mk_shear_eq.2 h), shear_zero, one_mul]
  · rw [Set.indicator_of_notMem h]
    by_contra ne
    exact h (by simpa [low _ ne] using (grade_shear_bound u N).2)

end FontaineMazurTheory.Automorphy.Eisenstein
