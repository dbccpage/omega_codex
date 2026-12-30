import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.TestRing

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Trace
variable {Z : Flow} (T : Tr Z) {s : Finset ℕ} {w w' : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {f : ℕ → Test Z} {y c : ℕ}

structure Sym (ψ : ℕ → ℕ → Test Z) : Prop where
  nonneg (i j) : 0 ≤ ψ i j
  star (i j) : star (ψ i j) = ψ j i

theorem Sym.μ_eq (h : Sym ψ) (i j) : μ (ψ i j) = ν (ψ j i) := by rw [← h.star, μ_star]
theorem Sym.coe (h : Sym ψ) (i j) : Star.star (ψ i j : U Z) = ψ j i := by rw [← Unitization.inr_star, h.star]

def mat (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℕ → ℕ → U Z :=
  withDiag (fun i j => ψ i j) fun i => w i - ∑ j ∈ s.erase i, μ (ψ i j)

theorem sum_erase_insert {i : ℕ} (hy : y ∉ s) (hi : i ∈ s) (g : ℕ → ℝ) : ∑ j ∈ (insert y s).erase i, g j = g y + ∑ j ∈ s.erase i, g j := by
  rw [erase_insert_of_ne (by grind), sum_insert (by grind)]

theorem mat_insert (hy : y ∉ s) (hw : ∀ i ∈ s, w' i = w i - μ (ψ i y)) (e : ∀ i ∈ s, ∀ j ∈ s, ψ i j = ψ' i j) :
    ∀ i ∈ s, ∀ j ∈ s, mat (insert y s) w ψ i j = mat s w' ψ' i j := fun i hi j hj => by
  simp only [mat, withDiag, sum_erase_insert hy hi, hw i hi, sub_sub, e i hi j hj]
  rw [sum_congr rfl fun j hj => congrArg μ (e i hi j (mem_of_mem_erase hj))]

def Falls (φ : Test Z) (Λ : ℝ) (a : ℝ → ℝ) (b : Z → ℝ → ℝ) : Prop :=
  ∃ r, (∀ z v, b z v = b z 0 + r * v) ∧ ∀ v, HasMean φ (b · v) (a v - r * Λ)

theorem Falls.sum {ι : Type} {s : Finset ι} {φ : Test Z} {Λ} {a : ι → ℝ → ℝ} {b : ι → Z → ℝ → ℝ} (h : ∀ i ∈ s, Falls φ Λ (a i) (b i))
    (c : ι → ℝ) : Falls φ Λ (fun v => ∑ i ∈ s, c i * a i v) fun z v => ∑ i ∈ s, c i * b i z v := by
  choose! r e m using h
  refine ⟨∑ i ∈ s, c i * r i, fun z v => ?_, fun v => (HasMean.sum fun i hi => (m i hi v).mul (c i)).congr (fun _ => rfl) ?_⟩
  · simp only [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i hi => by rw [e i hi z v]; ring
  · simp [sum_mul, mul_sub, mul_assoc]

namespace Tr

def χ (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := T.tr.det s (mat s w ψ)

def euler (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) (f : ℕ → Test Z) (v : ℝ) : ℝ :=
  (v - ∑ i ∈ s, ν (f i)) * T.χ s (fun i => w i - μ (f i)) ψ -
    T.tr.der s (mat s (fun i => w i - μ (f i)) ψ) fun i j => f i * Star.star (f j : U Z)

def hgt (w : ℝ) (A : Test Z) : ℝ := (w - μ A) * ν A + T.E A

theorem χ_insert (hy : y ∉ s) (hw : ∀ i ∈ s, w' i = w i - μ (ψ i y)) (e : ∀ i ∈ s, ∀ j ∈ s, ψ i j = ψ' i j) :
    T.χ (insert y s) w ψ = (w y - ∑ j ∈ s, μ (ψ y j)) * T.χ s w' ψ' - T.tr.der s (mat s w' ψ') fun i j => ψ i y * ψ y j := by
  rw [χ, χ, ← T.tr.det_congr (mat_insert hy hw e), ← T.tr.der_congr (mat_insert hy hw e) fun _ _ _ _ => rfl, mat,
    T.tr.det_withDiag hy, erase_insert hy]

theorem χ_eq_euler (hc : c ∉ s) (h : Sym ψ') (hw : ∀ i ∈ s, w' i = w i) (e : ∀ i ∈ s, ∀ j ∈ s, ψ' i j = ψ i j)
    (hf : ∀ i ∈ s, ψ' i c = f i) : T.χ (insert c s) w' ψ' = T.euler s w ψ f (w' c) := by
  rw [T.χ_insert hc (w' := fun i => w i - μ (f i)) (by simp +contextual [hw, hf]) e, euler,
    sum_congr rfl fun i hi => (h.μ_eq c i).trans (congrArg ν (hf i hi))]
  congr 1
  exact T.tr.der_congr (fun _ _ _ _ => rfl) fun i hi j hj => by rw [← hf i hi, ← hf j hj, h.coe]

theorem euler_eq (s w ψ f v) : T.euler s w ψ f v = T.euler s w ψ f 0 + T.χ s (fun i => w i - μ (f i)) ψ * v := by
  simp only [euler]; ring

theorem euler_zero (w ψ) (h : ∀ i ∈ s, f i = 0) : T.euler s w ψ f 0 = 0 := by
  obtain ⟨u, hu⟩ := T.tr.exists_der s (mat s (fun i => w i - μ (f i)) ψ)
  simp +contextual [euler, hu, h]

theorem χ_affine (hy : y ∈ s) (w ψ) : ∃ a b, ∀ v, T.χ s (update w y v) ψ = a + b * v := by
  obtain ⟨s, h, rfl⟩ : ∃ s', y ∉ s' ∧ insert y s' = s := ⟨s.erase y, by simp, insert_erase hy⟩
  have := fun v : ℝ => T.χ_insert (w := update w y v) (w' := fun i => w i - μ (ψ i y)) (ψ := ψ) h (by grind) fun _ _ _ _ => rfl
  exact ⟨T.χ (insert y s) (update w y 0) ψ, T.χ s (fun i => w i - μ (ψ i y)) ψ, fun v => by simp only [this, update_self]; ring⟩

theorem euler_insert (hy : y ∉ s) (h : Sym ψ) (w : ℕ → ℝ) (f : ℕ → Test Z) :
    let M := mat s (fun i => w i - (μ (f i) + μ (ψ i y))) ψ
    ∃ C, ∀ g v, T.euler (insert y s) w ψ (update f y g) v =
      (v - (ν g + ∑ i ∈ s, ν (f i))) * ((w y - μ g - ∑ j ∈ s, ν (ψ j y)) * T.tr.det s M - T.tr.der s M fun i j => ψ i y * ψ y j) -
      (T.E g * T.tr.det s M + (w y - μ g - ∑ j ∈ s, ν (ψ j y)) * (T.tr.der s M fun i j => f i * Star.star (f j : U Z)) -
        (T.tr.der s M fun i j => ψ i y * (g * Star.star (f j : U Z))) - (T.tr.der s M fun i j => f i * Star.star (g : U Z) * ψ y j) - C) := by
  intro M
  refine ⟨T.tr.der₂ s M (fun i j => f i * Star.star (f j : U Z)) fun i j => ψ i y * ψ y j, fun g v => ?_⟩
  have u : ∀ i ∈ s, update f y g i = f i := fun i hi => update_of_ne (ne_of_mem_of_not_mem hi hy) ..
  have hw : ∀ i ∈ s, w i - (μ (f i) + μ (ψ i y)) = w i - μ (update f y g i) - μ (ψ i y) := fun i hi => by rw [u i hi, sub_sub]
  have m := mat_insert (ψ' := ψ) hy hw fun _ _ _ _ => rfl
  rw [euler, T.χ_insert (ψ' := ψ) hy hw fun _ _ _ _ => rfl, sum_insert hy, sum_congr rfl fun i hi => congrArg ν (u i hi)]
  refine congrArg₂ _ (by simp only [update_self, h.μ_eq y, χ, M]) ?_
  rw [mat, T.tr.der_withDiag hy, ← mat, erase_insert hy]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ (T.tr.det_congr m)) (congrArg₂ _ ?_ (T.tr.der_congr m ?_)))
    (T.tr.der_congr m ?_)) (T.tr.der_congr m ?_)) (T.tr.der₂_congr m ?_ fun _ _ _ _ => rfl)
  · simp [t_apply, E, T.comm g]
  · simp [h.μ_eq y]
  all_goals simp +contextual [u]

theorem falls (hy : y ∉ s) (h : Sym ψ) (w : ℕ → ℝ) (f : ℕ → Test Z) (φ : Test Z) :
    Falls φ (T.hgt (w y) (f y + φ) - T.hgt (w y) (f y))
      (fun v => T.euler (insert y s) w ψ f v - T.euler (insert y s) w ψ (update f y (f y + φ)) v)
      fun z => T.euler s w ψ fun j => f j + sh z (ψ j y) := by
  obtain ⟨C, e⟩ := T.euler_insert hy h w f
  have e' := e (f y); rw [update_eq_self] at e'
  set M := mat s (fun i => w i - (μ (f i) + μ (ψ i y))) ψ with hM
  refine ⟨T.tr.det s M, fun z v => (T.euler_eq ..).trans (by simp [χ, hM]), fun v => ?_⟩
  obtain ⟨u, hu⟩ := T.tr.exists_der s M
  refine (((HasMean.const φ ((v - ∑ i ∈ s, ν (f i)) * T.tr.det s M)).add ((HasMean.exp φ).mul (-(∑ j ∈ s, ν (ψ j y)) * T.tr.det s M))).add
    ((HasMean.sum (s := s) fun i _ => HasMean.sum (s := s) fun j _ => T.mean_merged φ (f i) (ψ i y) (f j) (ψ j y) (u i j)).mul (-1))).congr
    (fun z => ?_) ?_
  · simp only [euler, χ, map_add, μ_sh, ν_sh, ← hM, hu, sum_add_distrib, ← mul_sum]; ring
  · simp only [e, e', hu, hgt, h.coe, map_add, Unitization.inr_add, star_add]
    simp only [add_mul (R := U Z), mul_add (R := U Z), map_add, smul_mul_assoc, map_smul, smul_eq_mul, sum_add_distrib, ← mul_sum]
    ring

theorem exists_error (s w) (ψ : ℕ → ℕ → Test Z) (n : ℕ → ℝ) : ∃ C ≥ 0, ∀ f : ℕ → Test Z, (∀ i ∈ s, 0 ≤ f i ∧ μ (f i) ≤ n i) →
    |T.euler s w ψ f (∑ i ∈ s, ν (f i))| ≤ C * ∑ i ∈ s, T.E (f i) := by
  obtain ⟨C, h⟩ := T.tr.der_le (s := s) (fun i j => ψ i j) (fun (f : ℕ → Test Z) i j => f i * Star.star (f j : U Z))
    (fun f => ∑ i ∈ s, T.E (f i)) (fun i => |w i - ∑ j ∈ s.erase i, μ (ψ i j)| + n i) fun i hi j hj u => by
      obtain ⟨C, p, h⟩ := T.exists_abs_le u
      refine ⟨C * 2, fun f => (h ..).trans ?_⟩
      rw [mul_assoc, two_mul]; gcongr <;> exact single_le_sum (f := fun i => T.E (f i)) (fun _ _ => T.E_nonneg _) ‹_›
  refine ⟨|C|, abs_nonneg C, fun f hf => ?_⟩
  rw [euler, sub_self, zero_mul, zero_sub, abs_neg]
  refine (h f _ fun i hi => ?_).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sum_nonneg fun _ _ => T.E_nonneg _))
  rw [sub_right_comm]
  exact (abs_sub ..).trans (by rw [abs_of_nonneg (μ_nonneg (hf i hi).1)]; linarith [(hf i hi).2])

end Tr
end GaussianFoundations.Zeros.ThetaDivisorTraces
