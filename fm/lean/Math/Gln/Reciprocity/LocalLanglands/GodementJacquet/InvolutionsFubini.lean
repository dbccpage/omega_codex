import Mathlib

open Matrix MeasureTheory

namespace LocalLanglandsTheory.IntegralComparison

section
variable {F : Type} [Field F] {n : ℕ}

theorem det_col (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (h : ∀ i k, k ≠ 0 → M i k = if i = k then 1 else 0) : M.det = M 0 0 := by
  rw [det_of_lowerTriangular M fun i k (l : i < k) => by rw [h i k (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le i) l)), if_neg l.ne],
    Fin.prod_univ_succ, Finset.prod_eq_one fun i _ => by rw [h _ _ (Fin.succ_ne_zero i), if_pos rfl], mul_one]

def perm (σ : Fin n → Fin n) : Matrix (Fin n) (Fin n) F := of fun i k => if k = σ i then 1 else 0

variable {σ : Fin n → Fin n}

theorem perm_mul (M : Matrix (Fin n) (Fin n) F) (i k) : (perm σ * M : Matrix (Fin n) (Fin n) F) i k = M (σ i) k := by simp [perm, mul_apply]

theorem perm_transpose (h : Function.Involutive σ) : (perm σ : Matrix _ _ F)ᵀ = perm σ := by
  ext i k
  exact if_congr ⟨fun e => by rw [e, h], fun e => by rw [e, h]⟩ rfl rfl

theorem mul_perm (h : Function.Involutive σ) (M : Matrix (Fin n) (Fin n) F) (i k) : (M * perm σ : Matrix (Fin n) (Fin n) F) i k = M i (σ k) := by
  rw [← transpose_apply (M * perm σ : Matrix (Fin n) (Fin n) F), transpose_mul, perm_transpose h, perm_mul, transpose_apply]

theorem perm_sq (h : Function.Involutive σ) : (perm σ * perm σ : Matrix _ _ F) = 1 := by
  ext i k
  rw [perm_mul, one_apply]
  exact if_congr (by rw [h]; exact eq_comm) rfl rfl

theorem inv_val (h : Function.Involutive σ) {g : GL (Fin n) F} (e : g.val = perm σ) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (Units.ext (by rw [Units.val_mul, e, perm_sq h, Units.val_one]))

def tr (g : GL (Fin n) F) : GL (Fin n) F :=
  ⟨g.valᵀ, g⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one], by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

theorem tr_mul (g h : GL (Fin n) F) : tr (g * h) = tr h * tr g := Units.ext (transpose_mul _ _)
theorem tr_inv (g : GL (Fin n) F) : (tr g)⁻¹ = tr g⁻¹ := Units.ext rfl
theorem tr_perm (h : Function.Involutive σ) {g : GL (Fin n) F} (e : g.val = perm σ) : tr g = g :=
  Units.ext (by show g.valᵀ = _; rw [e, perm_transpose h])

theorem neg_iff (a b : Fin (n + 1)) : b = -a ↔ if a.val < 1 then a = b else a.val + b.val + 1 = n + 1 + 1 := by
  rw [Fin.ext_iff, Fin.val_neg]
  have := a.2
  by_cases h : a = 0
  · subst h
    simp [eq_comm]
  · have : a.val ≠ 0 := fun e => h (Fin.ext e)
    rw [if_neg h, if_neg (by omega)]
    omega

theorem perm_neg : (of fun a b : Fin (n + 1) => if a.val < 1 then (if a = b then (1 : F) else 0) else if a.val + b.val + 1 = n + 1 + 1 then 1 else 0) =
    perm fun a => -a := by
  ext a b
  simp only [perm, of_apply, neg_iff]
  by_cases h : a.val < 1 <;> simp only [h, if_true, if_false]
end

theorem cpow_eq {r : ℝ} (h : 0 < r) (z : ℂ) : (r : ℂ) ^ (z + 1) = Complex.exp (z * Real.log r) * r := by
  have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  rw [Complex.cpow_add _ _ this, Complex.cpow_one, Complex.cpow_def_of_ne_zero this, Complex.ofReal_log h.le, mul_comm z]

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem fubini {j : ℕ} {G : (Fin (j + 1) → X) → ℂ} (h : Integrable G (Measure.pi fun _ => μ)) :
    Integrable (fun a => ∫ c, G (Fin.cons a c) ∂Measure.pi fun _ : Fin j => μ) μ ∧
      ∫ a, ∫ c, G (Fin.cons a c) ∂(Measure.pi fun _ : Fin j => μ) ∂μ = ∫ c, G c ∂Measure.pi fun _ => μ := by
  have p := (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0).symm
  have e (a : X) (c : Fin j → X) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => X) 0).symm (a, c) = Fin.cons a c := Fin.insertNth_zero' a c
  have k := (p.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  refine ⟨by simpa only [Function.comp_apply, e] using k.integral_prod_left, ?_⟩
  rw [← p.integral_comp' G]
  simpa only [Function.comp_apply, e] using (integral_prod _ k).symm

theorem single {G : (Fin 1 → Fin 1 → X) → ℂ} (h : Integrable G (Measure.pi fun _ => Measure.pi fun _ => μ)) :
    Integrable (fun a => G fun _ _ => a) μ ∧ ∫ a, G (fun _ _ => a) ∂μ = ∫ c, G c ∂Measure.pi fun _ => Measure.pi fun _ => μ := by
  have p := ((measurePreserving_funUnique (Measure.pi fun _ : Fin 1 => μ) (Fin 1)).trans (measurePreserving_funUnique μ (Fin 1))).symm
  exact ⟨(p.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h, p.integral_comp' G⟩

end LocalLanglandsTheory.IntegralComparison
