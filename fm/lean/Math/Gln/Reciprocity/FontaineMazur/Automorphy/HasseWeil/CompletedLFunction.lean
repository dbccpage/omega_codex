import Mathlib

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.HasseWeil

variable {f L L' Λ X ξ ξ' : ℂ → ℂ} {N N' : ℝ} {μ μ' : Multiset ℂ} {m m' : ℕ} {s ε : ℂ}

def mirror (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (1 - conj s))

theorem differentiableAt_mirror (h : DifferentiableAt ℂ f (1 - conj s)) : DifferentiableAt ℂ (mirror f) s := by
  have := (h.comp (conj s) (differentiableAt_id.const_sub 1)).conj_conj
  rwa [conj_conj] at this

@[fun_prop] theorem differentiable_mirror (h : Differentiable ℂ f) : Differentiable ℂ (mirror f) :=
  fun _ => differentiableAt_mirror (h _)

def gammaFactor (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun a => Gammaℝ (s + a)).prod

def invGamma (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun a => (Gammaℝ (s + a))⁻¹).prod

theorem gammaFactor_eq (μ : Multiset ℂ) (s : ℂ) : gammaFactor μ s = (invGamma μ s)⁻¹ := by
  rw [invGamma, Multiset.prod_map_inv, inv_inv, gammaFactor]

theorem invGamma_cons (a : ℂ) (μ : Multiset ℂ) (s : ℂ) : invGamma (a ::ₘ μ) s = (Gammaℝ (s + a))⁻¹ * invGamma μ s := by
  rw [invGamma, Multiset.map_cons, Multiset.prod_cons, invGamma]

@[fun_prop] theorem differentiable_invGamma (μ : Multiset ℂ) : Differentiable ℂ (invGamma μ) := by
  induction μ using Multiset.induction with
  | empty => exact differentiable_const 1
  | cons a μ ih => exact funext (invGamma_cons a μ) ▸ (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)).mul ih

theorem invGamma_eq_zero : invGamma μ s = 0 ↔ ∃ a ∈ μ, ∃ k : ℕ, s + a = -(2 * k) := by
  simp only [invGamma, Multiset.prod_eq_zero_iff, Multiset.mem_map, inv_eq_zero, Gammaℝ_eq_zero_iff]

theorem invGamma_ne_zero (h : ∀ a ∈ μ, 0 ≤ a.re) (hs : 0 < s.re) : invGamma μ s ≠ 0 :=
  Multiset.prod_ne_zero fun mem =>
    let ⟨a, ha, e⟩ := Multiset.mem_map.1 mem
    Gammaℝ_ne_zero_of_re_pos (s := s + a) (add_pos_of_pos_of_nonneg hs (h a ha)) (inv_eq_zero.1 e)

theorem conj_cpow_ofReal (pos : 0 < N) (s : ℂ) : conj ((N : ℂ) ^ s) = (N : ℂ) ^ conj s := by
  simp only [cpow_def_of_ne_zero (ofReal_ne_zero.2 pos.ne'), ← ofReal_log pos.le, ← exp_conj, map_mul, conj_ofReal]

theorem conj_invGamma (μ : Multiset ℂ) (s : ℂ) : conj (invGamma μ s) = invGamma (μ.map conj) (conj s) := by
  simp only [invGamma, map_multiset_prod, Multiset.map_map, Function.comp_def, Gammaℝ_def, map_inv₀, map_mul,
    conj_cpow_ofReal Real.pi_pos, ← Gamma_conj, map_div₀, map_neg, map_add, map_ofNat]

structure IsCompleted (L : ℂ → ℂ) (N : ℝ) (μ : Multiset ℂ) (m : ℕ) (ξ : ℂ → ℂ) : Prop where
  pos : 0 < N
  shifts : ∀ a ∈ μ, 0 ≤ a.re
  entire : Differentiable ℂ ξ
  eq : ∀ s, 1 < s.re → ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) * gammaFactor μ s * L s
  equation : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s, ξ s = ε * conj (ξ (1 - conj s))
  zeros : ∀ s, ξ s = 0 → s.re = 1 / 2

structure IsHalf (L : ℂ → ℂ) (m : ℕ) (Λ : ℂ → ℂ) : Prop where
  differentiable : DifferentiableOn ℂ Λ {s | 0 < s.re}
  zeros : ∀ s, 0 < s.re → Λ s = 0 → s.re = 1 / 2
  eq : ∀ s, 1 < s.re → Λ s = (s - 1) ^ m * L s

theorem isOpen_half : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re

theorem IsHalf.differentiableAt (h : IsHalf L m Λ) (hs : 0 < s.re) : DifferentiableAt ℂ Λ s :=
  h.1.differentiableAt (isOpen_half.mem_nhds hs)

theorem IsHalf.exists_isCompleted (h : IsHalf L m Λ) (pos : 0 < N) (shifts : ∀ a ∈ μ, 0 ≤ a.re)
    (hX : ∀ s, X s = s ^ m * (N : ℂ) ^ (s / 2) * gammaFactor μ s * Λ s) (fe : ∃ᶠ s in 𝓝[≠] (1 / 2), X s = ε * mirror X s) :
    ∃ ξ, IsCompleted L N μ m ξ := by
  have N0 := ofReal_ne_zero.2 pos.ne'
  have right {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ X s := by
    simp only [funext hX, gammaFactor_eq]
    exact (((differentiableAt_pow m).mul ((differentiableAt_id.div_const 2).const_cpow (.inl N0))).mul
      ((differentiable_invGamma μ s).inv (invGamma_ne_zero shifts hs))).mul (h.differentiableAt hs)
  have left {s : ℂ} (hs : s.re < 1) : DifferentiableAt ℂ (fun s => ε * mirror X s) s :=
    (differentiableAt_mirror (right (by simpa))).const_mul ε
  have zeros {s : ℂ} (hs : 0 < s.re) (zero : X s = 0) : s.re = 1 / 2 :=
    h.zeros s hs (by simpa [hX, gammaFactor_eq, invGamma_ne_zero shifts hs, N0, ne_zero_of_re_pos hs] using zero)
  have isOpen : IsOpen {s : ℂ | s.re < 1} := isOpen_lt continuous_re continuous_const
  have strip : Set.EqOn X (fun s => ε * mirror X s) ({s | 0 < s.re} ∩ {s | s.re < 1}) :=
    (DifferentiableOn.analyticOnNhd (fun s hs => (right hs.1).differentiableWithinAt) (isOpen_half.inter isOpen)).eqOn_of_preconnected_of_frequently_eq
      (DifferentiableOn.analyticOnNhd (fun s hs => (left hs.2).differentiableWithinAt) (isOpen_half.inter isOpen))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected (by norm_num) fe
  have unit : ε * conj ε = 1 := by
    obtain ⟨z, hz⟩ := re_surjective (1 / 4)
    have e := strip (x := z) (by norm_num [hz])
    simp only [mirror, strip (x := 1 - conj z) (by norm_num [hz]), map_mul, map_sub, map_one, conj_conj, sub_sub_cancel, ← mul_assoc] at e
    exact (right_eq_mul₀ (mt (zeros (by norm_num [hz])) (by norm_num [hz]))).1 e
  obtain ⟨ξ, e₁, e₂⟩ : ∃ ξ : ℂ → ℂ, (∀ s, 0 < s.re → ξ s = X s) ∧ ∀ s, s.re < 1 → ξ s = ε * mirror X s :=
    ⟨fun s => if 0 < s.re then X s else ε * mirror X s, fun _ k => if_pos k, fun s k => ite_eq_right_iff.2 fun p => strip ⟨p, k⟩⟩
  have side (s : ℂ) : 0 < s.re ∨ s.re < 1 := (lt_or_ge 0 s.re).imp_right (·.trans_lt one_pos)
  refine ⟨ξ, pos, shifts, fun s => (side s).elim (fun k => (right k).congr_of_eventuallyEq ((isOpen_half.eventually_mem k).mono e₁))
    fun k => (left k).congr_of_eventuallyEq ((isOpen.eventually_mem k).mono e₂), fun s hs => ?_, ⟨ε, ?_, fun s => ?_⟩, fun s zero => ?_⟩
  · rw [e₁ s (one_pos.trans hs), hX, h.eq s hs, mul_pow]; ring
  · rw [mul_conj'] at unit
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).1 (mod_cast unit)
  · rcases side s with k | k
    · simp [e₁ s k, e₂ (1 - conj s) (by simpa), mirror, ← mul_assoc, unit]
    · rw [e₂ s k, e₁ _ (by simpa), mirror]
  · rcases side s with k | k
    · exact zeros k (e₁ s k ▸ zero)
    · have : 1 - s.re = 1 / 2 := zeros (s := 1 - conj s) (by simpa) (by simpa [e₂ s k, mirror, left_ne_zero_of_mul_eq_one unit] using zero)
      linarith

theorem order_unique {g : ℂ → ℂ} (cf : ContinuousAt f 1) (cg : ContinuousAt g 1) (f0 : f 1 ≠ 0) (g0 : g 1 ≠ 0)
    (eq : ∀ s, 1 < s.re → (s - 1) ^ m * f s = (s - 1) ^ m' * g s) : m = m' := by
  wlog le : m ≤ m' generalizing f g m m'
  · exact (this cg cf g0 f0 (fun s hs => (eq s hs).symm) (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have : f 1 = (1 - 1) ^ k * g 1 := tendsto_nhds_unique_of_frequently_eq cf (((continuousAt_id.sub continuousAt_const).pow k).mul cg) <|
    (mem_closure_iff_frequently.1 (show (1 : ℂ) ∈ closure {s | 1 < s.re} by simp)).mono fun s (hs : 1 < s.re) =>
      mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.2 (ne_of_apply_ne re (y := 1) hs.ne'))) (by rw [eq s hs, pow_add, mul_assoc]; rfl)
  by_contra ne
  exact f0 (by rw [this, sub_self, zero_pow (by omega), zero_mul])

namespace IsCompleted

theorem congr (h : IsCompleted L N μ m ξ) (eq : ∀ s, 1 < s.re → L s = L' s) : IsCompleted L' N μ m ξ :=
  { h with eq := fun s hs => eq s hs ▸ h.eq s hs }

theorem one : IsCompleted 1 1 0 0 1 := ⟨one_pos, by simp, differentiable_const 1, by simp [gammaFactor], ⟨1, by simp⟩, by simp⟩

theorem mul (h : IsCompleted L N μ m ξ) (h' : IsCompleted L' N' μ' m' ξ') : IsCompleted (L * L') (N * N') (μ + μ') (m + m') (ξ * ξ') := by
  obtain ⟨ε, unit, fe⟩ := h.equation
  obtain ⟨ε', unit', fe'⟩ := h'.equation
  refine ⟨mul_pos h.pos h'.pos, fun a ha => (Multiset.mem_add.1 ha).elim (h.shifts a) (h'.shifts a), h.entire.mul h'.entire, fun s hs => ?_,
    ⟨ε * ε', by simp [unit, unit'], fun s => ?_⟩, fun s zero => (mul_eq_zero.1 zero).elim (h.zeros s) (h'.zeros s)⟩
  · simp only [Pi.mul_apply, h.eq s hs, h'.eq s hs, ofReal_mul, mul_cpow_ofReal_nonneg h.pos.le h'.pos.le, gammaFactor, Multiset.map_add,
      Multiset.prod_add]
    ring
  · simp only [Pi.mul_apply, fe s, fe' s, map_mul]; ring

theorem prod {ι : Type*} (S : Finset ι) {L ξ : ι → ℂ → ℂ} {N : ι → ℝ} {μ : ι → Multiset ℂ} {m : ι → ℕ}
    (h : ∀ i, IsCompleted (L i) (N i) (μ i) (m i) (ξ i)) :
    IsCompleted (∏ i ∈ S, L i) (∏ i ∈ S, N i) (∑ i ∈ S, μ i) (∑ i ∈ S, m i) (∏ i ∈ S, ξ i) := by
  induction S using Finset.cons_induction with
  | empty => exact one
  | cons i S _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h i).mul ih

theorem order_eq (h : IsCompleted (fun s => f s * L s) N μ m ξ) (half : IsHalf L m' Λ) (cf : ContinuousAt f 1) (f0 : f 1 ≠ 0) : m = m' := by
  have N0 := ofReal_ne_zero.2 h.pos.ne'
  have ne := invGamma_ne_zero (s := 1) h.shifts one_pos
  refine order_unique (f := fun s => s ^ m * (N : ℂ) ^ (s / 2) * (invGamma μ s)⁻¹ * f s * Λ s)
    (((((continuousAt_id.pow m).mul ((continuousAt_id.div_const 2).const_cpow (.inl N0))).mul
      ((differentiable_invGamma μ 1).continuousAt.inv₀ ne)).mul cf).mul (half.differentiableAt (s := 1) one_pos).continuousAt)
    (h.entire 1).continuousAt (mul_ne_zero (by simp [N0, ne, f0]) (mt (half.zeros 1 one_pos) (by simp))) (mt (h.zeros 1) (by simp)) fun s hs => ?_
  rw [h.eq s hs, half.eq s hs, gammaFactor_eq, mul_pow]; ring

end IsCompleted

end FontaineMazurTheory.Automorphy.HasseWeil
