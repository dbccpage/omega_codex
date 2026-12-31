import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Nilmanifold
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree

noncomputable section

open MeasureTheory Set Function
open scoped ComplexConjugate
open LocalHarmonicAnalysis.FlathNumberField (φK)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k N m : ℕ} {M : ℝ} {u g : G K n} {F F' W : G K n → ℂ}

theorem rat_radical (k : ℕ) (q : Fin n → Fin n → K) : rat K (radical k q) = radical k fun i j => φK K (q i j) :=
  map_radical _ k q

theorem integrable_constantTerm (c : Continuous F) (k : ℕ) (g : G K n) :
    Integrable (fun x => F (radical k x * g)) (matrixMeasure K n) :=
  (isTorus_matrix K n).integrable (by fun_prop)

@[fun_prop] theorem continuous_constantTerm (c : Continuous F) (k : ℕ) : Continuous (constantTerm k F) :=
  (isTorus_matrix K n).continuous_integral (by fun_prop)

theorem norm_constantTerm_le (h : ∀ x, ‖F (radical k x * g)‖ ≤ M) : ‖constantTerm k F g‖ ≤ M :=
  (norm_integral_le_of_norm_le_const (.of_forall h)).trans (by simp)

theorem exists_of_constantTerm_ne_zero (h : constantTerm k F g ≠ 0) : ∃ x, F (radical k x * g) ≠ 0 :=
  exists_ne_zero_of_integral_ne_zero h

theorem constantTerm_mul_right (k : ℕ) (F : G K n → ℂ) (y g : G K n) :
    constantTerm k (fun g => F (g * y)) g = constantTerm k F (g * y) := by
  simp only [constantTerm, mul_assoc]

protected theorem HasOscillation.constantTerm (h : HasOscillation N m M F) (c : Continuous F) (k : ℕ) : HasOscillation N m M (constantTerm k F) :=
  (HasOscillation.integral (.of_forall fun x => h.left (radical k x)) (integrable_const M)
    fun g => (integrable_constantTerm c k g).1).mono (by simp)

theorem constantTerm_radical_mul (h : ∀ q g, F (rat K (radical k q) * g) = F g) (y : Fin n → Fin n → Adele K)
    (g : G K n) : constantTerm k F (radical k y * g) = constantTerm k F g := by
  simp only [constantTerm, ← mul_assoc, ← radical_add]
  exact (isTorus_matrix K n).integral_add (f := fun x => F (radical k x * g))
    (fun q x => by simp only [radical_add, ← rat_radical, mul_assoc, h]) y

theorem IsAutomorphic.constantTerm_radical (h : IsAutomorphic F) (k : ℕ) (y : Fin n → Fin n → Adele K) (g : G K n) :
    constantTerm k F (radical k y * g) = constantTerm k F g :=
  constantTerm_radical_mul (fun _ => h _) y g

theorem FixedBy.constantTerm (h : FixedBy (parabolic K n k) F) (c : Continuous F) :
    FixedBy (parabolic K n k) (constantTerm k F) := by
  intro γ hγ g
  have mem : rat K γ ∈ parabolic (Adele K) n k := map_mem_parabolic _ hγ
  have rad (q) : radical k q ∈ parabolic K n k := rowGroup_le_parabolic (unipotent_le_rowGroup (radical_mem k q))
  refine Eq.trans ?_ ((isTorus_matrix K n).integral_eq_of_range (isTorus_matrix K n) (f := fun u => F (u * g))
    (φ := fun x => (rat K γ)⁻¹ * radical k x * (rat K γ)⁻¹⁻¹) (φ' := radical k) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x y => by simp only [radical_add]; group) (radical_add k) (fun x => ⟨_, conj_radical (inv_mem mem) x⟩)
    (fun y => ⟨_, Eq.trans (by group) (congrArg ((rat K γ)⁻¹ * · * (rat K γ)⁻¹⁻¹) (conj_radical mem y))⟩)
    (fun q x => ?_) fun q x => ?_)
  · simp only [inv_inv, mul_assoc, ← map_inv, h _ (inv_mem hγ)]; rfl
  · simp only [inv_inv, mul_assoc, ← map_inv, ← rat_radical, h _ (inv_mem hγ), h _ hγ, h _ (rad q)]
  · simp only [mul_assoc, ← rat_radical, h _ (rad q)]

theorem IsAutomorphic.constantTerm_levi {l : ℕ} {F : G K (k + l) → ℂ} (h : IsAutomorphic F) (c : Continuous F)
    (γ : GL (Fin k) K) (δ : GL (Fin l) K) (g : G K (k + l)) :
    constantTerm k F (levi (rat K γ, rat K δ) * g) = constantTerm k F g :=
  rat_levi (γ, δ) ▸ h.fixedBy.constantTerm c _ (levi_mem_parabolic (γ, δ)) g

@[simp] theorem psi_superSum_rat (γ : GL (Fin n) K) : psi K (superSum (rat K γ).val) = 1 :=
  (congrArg (psi K) (map_superSum (φK K) γ.val)).symm.trans (psi_rat _)

@[fun_prop] theorem continuous_superSum_val : Continuous fun g : G K n => superSum g.val :=
  continuous_superSum.comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Adele K)))

theorem IsWhittaker.unipotent_mul (h : IsWhittaker W) (hu : u ∈ unipotent n (Adele K)) (g : G K n) :
    W (u * g) = psi K (superSum u.val) * W g := by
  obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 hu
  rw [h, superSum_upper]

theorem IsWhittaker.fixedBy (h : IsWhittaker W) : FixedBy (unipotent n K) W := fun γ hγ g => by
  rw [h.unipotent_mul (rat_mem_unipotent hγ), psi_superSum_rat, one_mul]

theorem IsWhittaker.norm_upper_mul (h : IsWhittaker W) (x : Fin n → Fin n → Adele K) (g : G K n) :
    ‖W (upper x * g)‖ = ‖W g‖ := by
  rw [h, norm_mul, norm_psi, one_mul]

theorem integrable_whittaker (c : Continuous F) (g : G K n) :
    Integrable (fun x => F (upper x * g) * psi K (superSum x)) (matrixMeasure K n) :=
  (isTorus_matrix K n).integrable (by fun_prop)

@[fun_prop] theorem continuous_whittaker (c : Continuous F) : Continuous (whittaker F) :=
  (isTorus_matrix K n).continuous_integral (by fun_prop)

theorem norm_whittaker_le (h : ∀ x, ‖F (upper x * g)‖ ≤ M) : ‖whittaker F g‖ ≤ M :=
  (norm_integral_le_of_norm_le_const (C := M) (.of_forall fun x => by rw [norm_mul, norm_psi, mul_one]; exact h x)).trans
    (by simp)

theorem exists_of_whittaker_ne_zero (h : whittaker F g ≠ 0) : ∃ x, F (upper x * g) ≠ 0 :=
  (exists_ne_zero_of_integral_ne_zero h).imp fun _ => left_ne_zero_of_mul

theorem whittaker_mul_right (F : G K n → ℂ) (y g : G K n) : whittaker (fun g => F (g * y)) g = whittaker F (g * y) := by
  simp only [whittaker, mul_assoc]

theorem whittaker_fixed_mul {φ : G K n → ℂ} (h : ∀ x, φ (upper x * g) = φ g) (F : G K n → ℂ) :
    whittaker (fun g => φ g * F g) g = φ g * whittaker F g := by
  simp only [whittaker, h, mul_assoc, integral_const_mul]

theorem whittaker_const_mul (a : ℂ) (F : G K n → ℂ) (g : G K n) : whittaker (fun g => a * F g) g = a * whittaker F g :=
  whittaker_fixed_mul (φ := fun _ => a) (fun _ => rfl) F

theorem whittaker_sub (c : Continuous F) (c' : Continuous F') (g : G K n) :
    whittaker (fun g => F g - F' g) g = whittaker F g - whittaker F' g := by
  simp only [whittaker, sub_mul, integral_sub (integrable_whittaker c g) (integrable_whittaker c' g)]

theorem whittaker_sum {ι : Type*} (s : Finset ι) {F : ι → G K n → ℂ} (c : ∀ i ∈ s, Continuous (F i)) (g : G K n) :
    whittaker (fun g => ∑ i ∈ s, F i g) g = ∑ i ∈ s, whittaker (F i) g := by
  simp only [whittaker, Finset.sum_mul, integral_finsetSum s fun i hi => integrable_whittaker (c i hi) g]

protected theorem HasOscillation.whittaker (h : HasOscillation N m M F) (c : Continuous F) : HasOscillation N m M (whittaker F) :=
  (HasOscillation.integral (.of_forall fun x => ((h.left (upper x)).const_mul (psi K (superSum x))).congr (fun _ => mul_comm _ _)
    (by rw [norm_psi, one_mul])) (integrable_const M) fun g => (integrable_whittaker c g).1).mono (by simp)

theorem FixedBy.whittaker_upper (h : FixedBy (unipotent n K) F) (c : Continuous F) (y : Fin n → Fin n → Adele K)
    (g : G K n) : whittaker F (upper y * g) = conj (psi K (superSum y)) * whittaker F g := by
  classical
  have fixed : FixedBy (unipotent n K) fun u => if u ∈ unipotent n (Adele K) then F (u * g) * psi K (superSum u.val) else 0 :=
    fun γ hγ u => if_ctx_congr (mul_mem_cancel_left (rat_mem_unipotent hγ)) (fun hu => by
      rw [mul_assoc, h γ hγ, superSum_mul (rat_mem_unipotent hγ) hu, AddChar.map_add_eq_mul, psi_superSum_rat, one_mul])
      fun _ => rfl
  have e := fixed.integral_upper_mul (.ite isClosed_unipotent.measurableSet
    (Continuous.measurable (.mul (by fun_prop) (continuous_psi.comp continuous_superSum_val))) measurable_const) (upper_mem y)
  simp only [mul_mem, upper_mem, if_true, superSum_mul, superSum_upper, AddChar.map_add_eq_mul, ← mul_assoc,
    integral_mul_const] at e
  simp only [whittaker, ← e, ← mul_assoc]
  rw [mul_right_comm, mul_comm (conj _), psi_mul_conj, one_mul]

theorem FixedBy.isWhittaker_conj (h : FixedBy (unipotent n K) F) (c : Continuous F) :
    IsWhittaker fun g => conj (whittaker F g) := fun x g => by
  simp only [h.whittaker_upper c, map_mul, Complex.conj_conj]

theorem IsWhittaker.integral_mul (hW : IsWhittaker W) (h : FixedBy (unipotent n K) F) (m : Measurable fun g => W g * F g)
    (int : Integrable (fun g => W g * F g) (quotientMeasure (unipotent n K))) :
    ∫ g, W g * F g ∂quotientMeasure (unipotent n K) = ∫ g, W g * whittaker F g ∂quotientMeasure (unipotent n K) := by
  rw [← (hW.fixedBy.mul h).integral_integral_upper m int]
  simp only [whittaker, hW _ _, ← integral_const_mul]
  congr 1; ext g; congr 1; ext x; ring

end FontaineMazurTheory.Automorphy
