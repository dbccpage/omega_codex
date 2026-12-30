import Mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Function Matrix
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name

namespace Factor

theorem mean_zero {ι : Type} (q : ι → ℝ) (c : ι → ℂ) (h : ∀ᶠ v in cofinite, c v = 0) :
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v | q v ≤ x}, c v) / Real.log x) atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x := ∑ᶠ v, c v)).mul ((Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_log_atTop.inv_tendsto_atTop)
  rw [Complex.ofReal_zero, mul_zero] at l
  refine l.congr' ?_
  filter_upwards [(eventually_all_finite (eventually_cofinite.1 h)).2 fun v _ => eventually_ge_atTop (q v)] with x e
  have : ∑ᶠ v ∈ {v | q v ≤ x}, c v = ∑ᶠ v, c v := finsum_congr fun v => by
    by_cases z : c v = 0
    · simp [z]
    · simp [e v z]
  refine .trans ?_ (congrArg (· / (Real.log x : ℂ)) this.symm)
  show _ = _ / _
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  rfl

open scoped ComplexOrder in
theorem eq_one {s : ℕ} {d : Fin s → ℕ} (u : ∀ i, unitaryGroup (Fin (d i)) ℂ) (h : ∑ i, (u i).val.trace = ∑ i, (1 : unitaryGroup (Fin (d i)) ℂ).val.trace) (i) : u i = 1 := by
  have e (i) : (((u i).val - 1)ᴴ * ((u i).val - 1)).trace = ((1 : unitaryGroup (Fin (d i)) ℂ).val.trace - (u i).val.trace) + star ((1 : unitaryGroup (Fin (d i)) ℂ).val.trace - (u i).val.trace) := by
    have : (u i).valᴴ * (u i).val = 1 := (u i).2.1
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, this, star_sub, ← trace_conjTranspose, ← trace_conjTranspose]
    simp only [conjTranspose_one, mul_one, one_mul, trace_sub, OneMemClass.coe_one]
    ring
  have z : ∑ i, (((u i).val - 1)ᴴ * ((u i).val - 1)).trace = 0 := by
    simp only [e]
    rw [Finset.sum_add_distrib, ← star_sum, Finset.sum_sub_distrib, h, sub_self, star_zero, add_zero]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (posSemidef_conjTranspose_mul_self ((u i).val - 1)).trace_nonneg).1 z i (Finset.mem_univ i)
  exact Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 this))

theorem descend {G Γ H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [T2Space Γ] [Group H] [TopologicalSpace H]
    (π : G →* Γ) (r : G →* H) (hπ : Continuous π) (hr : Continuous r) (o : Surjective π) (h : ∀ g, π g = 1 → r g = 1) : ∃ t : Γ →ₜ* H, ∀ g, t (π g) = r g := by
  have e (g) : π.liftOfSurjective o ⟨r, h⟩ (π g) = r g := π.liftOfRightInverse_comp_apply _ _ _ g
  exact ⟨⟨π.liftOfSurjective o ⟨r, h⟩, (IsQuotientMap.of_surjective_continuous o hπ).continuous_iff.2 (hr.congr fun g => (e g).symm)⟩, e⟩

theorem trace_conj_unitary {d : ℕ} (x y : unitaryGroup (Fin d) ℂ) : (x * y * x⁻¹).val.trace = y.val.trace := by
  have : (x⁻¹).val * x.val = 1 := congrArg Subtype.val (inv_mul_cancel x)
  show (x.val * y.val * (x⁻¹).val).trace = _
  rw [trace_mul_cycle, this, one_mul]

theorem core {ι G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {n a b s : ℕ} {d : Fin s → ℕ} {Γ : Subgroup (unitaryGroup (Fin n) ℂ)} (π : G →* Γ)
    (r : ∀ i, G →* unitaryGroup (Fin (d i)) ℂ) (hπ : Continuous π) (hr : ∀ i, Continuous (r i)) (o : Surjective π) (x : ι → G)
    (van : ∀ f : G → ℂ, Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) → (∀ᶠ v in cofinite, f (x v) = 0) → ∀ y, f y = 0)
    (e : ∀ᶠ v in cofinite, ∑ i, (r i (x v)).val.trace = (π (x v)).val.val.trace ^ a * conj (π (x v)).val.val.trace ^ b) :
    ∃ t : ∀ i, Γ →ₜ* unitaryGroup (Fin (d i)) ℂ, (∀ i g, t i (π g) = r i g) ∧ ∀ y, ∑ i, (t i y).val.trace = y.val.val.trace ^ a * conj y.val.val.trace ^ b := by
  have h0 : Continuous fun g => (π g).val.val.trace := (continuous_subtype_val.comp (continuous_subtype_val.comp hπ)).matrix_trace
  have h1 (i) : Continuous fun g => (r i g).val.trace := (continuous_subtype_val.comp (hr i)).matrix_trace
  have c0 (x y) : (π (x * y * x⁻¹)).val.val.trace = (π y).val.val.trace := by
    rw [map_mul, map_mul, map_inv]
    exact trace_conj_unitary (π x).val (π y).val
  have c1 (i x y) : (r i (x * y * x⁻¹)).val.trace = (r i y).val.trace := by rw [map_mul, map_mul, map_inv, trace_conj_unitary]
  have key (g) : ∑ i, (r i g).val.trace = (π g).val.val.trace ^ a * conj (π g).val.val.trace ^ b :=
    sub_eq_zero.1 (van (fun g => ∑ i, (r i g).val.trace - (π g).val.val.trace ^ a * conj (π g).val.val.trace ^ b)
      ((continuous_finsetSum _ fun i _ => h1 i).sub ((h0.pow a).mul ((Complex.continuous_conj.comp h0).pow b)))
      (fun x y => by simp only [c0, c1]) (e.mono fun v e => sub_eq_zero.2 e) g)
  have ex (i) : ∃ t : Γ →ₜ* unitaryGroup (Fin (d i)) ℂ, ∀ g, t (π g) = r i g := descend π (r i) hπ (hr i) o fun g e => by
    refine eq_one (fun i => r i g) ?_ i
    have := key g
    rw [e, ← map_one π, ← key 1] at this
    simpa only [map_one] using this
  choose t ht using ex
  refine ⟨t, ht, fun y => ?_⟩
  obtain ⟨g, rfl⟩ := o y
  simp only [ht]
  exact key g

end Factor

end MainClauses.ArithmeticGeometry.Name
