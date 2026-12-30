import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RungeApproximation

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Set MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ κ' : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {p : Polarisation P Γ} {j : κ → Cocycle σ P Γ}
  {j' : κ' → Cocycle σ P Γ} {ρ : κ → σ → H → P → ℝ≥0} {τ : κ' → σ → H → P → ℝ≥0}

namespace Label

variable (L : Label K P Γ H) (A : (κ' → L.Fun) →ₗ[(Bop K)ᵐᵒᵖ] κ → L.Fun) {M : Submodule (Bop K)ᵐᵒᵖ (κ → L.Fun)}

theorem solve_of_near (w : ∀ k, IsWeight (ρ k)) (n : ∀ b, IsNef (τ b)) (c : Continuous A) (mem : ∀ x, (∀ b, x b ∈ L.sections (j' b)) → A x ∈ M) {δ}
    (d : δ < 0) (h : ∀ s ∈ M, (∀ k, L.Le (s k) (ρ k)) → ∃ x, (∀ b, x b ∈ L.sections (j' b) ∧ L.Le (x b) (τ b)) ∧
      ∀ k, L.Le ((s - A x) k) fun i g z => size δ i * ρ k i g z) :
    ∀ s ∈ M, (∀ k, L.Le (s k) (ρ k)) → ∃ x, (∀ b, x b ∈ L.sections (j' b) ∧ L.Le (x b) (τ b)) ∧ A x = s := by
  lamination_instances P Γ H
  intro s m l
  choose! X hX r using h
  let u (t : ℕ) := (fun s => op (dilate K (-δ)) • (s - A (X s)))^[t] s
  have succ t : u (t + 1) = op (dilate K (-δ)) • (u t - A (X (u t))) := Function.iterate_succ_apply' ..
  have hu t : u t ∈ M ∧ ∀ k, L.Le (u t k) (ρ k) := by
    induction t with
    | zero => exact ⟨m, l⟩
    | succ t ih =>
      rw [succ]
      exact ⟨M.smul_mem _ (sub_mem ih.1 (mem _ fun b => (hX _ ih.1 ih.2 b).1)), fun k => (Cuts.le_dilate.2 (r _ ih.1 ih.2 k)).trans fun i g z => by simp [size_neg]⟩
  replace hX t := hX _ (hu t).1 (hu t).2
  have lim : Tendsto (fun t : ℕ => t * δ) atTop atBot := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg d
  let x (t : ℕ) := op (dilate K (t * δ)) • X (u t)
  have le b t : L.Le (x t b) fun i g z => size (t * δ) i * τ b i g z := Cuts.le_dilate.2 (hX t b).2
  have sum b : Summable (x · b) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ Cuts.tendsto_zero_of_le (n b).1 (le b) lim)
  refine ⟨fun b => ∑' t, x t b, fun b => ?_, tendsto_nhds_unique ((Pi.hasSum.2 fun b => (sum b).hasSum).map A c).tendsto_sum_nat ?_⟩
  · have m : ∑' t, x t b ∈ L.sections (j' b) := tsum_mem L.isClosed_sections fun t => Submodule.smul_mem _ _ (hX t b).1
    obtain ⟨𝕜, h⟩ := L.exists_field (n b)
    exact ⟨m, (L.mem_sections.1 m).1, 𝕜, Cuts.leOver_tsum fun t => (h _ _ (le b t)).mono fun _ => .of_forall fun i _ _ _ _ =>
      mul_le_of_le_one_left' (size_le_one.2 (mul_nonpos_of_nonneg_of_nonpos t.cast_nonneg d.le))⟩
  let y (t : ℕ) := op (dilate K (t * δ)) • u t
  have e t : A (x t) = y t - y (t + 1) := by
    simp only [x, y, succ, smul_smul, ← op_mul, ← dilate_add, show -δ + (t + 1 : ℕ) * δ = t * δ by push_cast; ring]
    rw [map_smul, smul_sub, sub_sub_cancel]
  have : Tendsto y atTop (𝓝 0) := tendsto_pi_nhds.2 fun k => Cuts.tendsto_zero_of_le (w k) (fun t => Cuts.le_dilate.2 ((hu t).2 k)) lim
  simp only [Function.comp_def, e, Finset.sum_range_sub']
  simpa [show y 0 = s by simp [y, u]] using this.const_sub s

theorem solve [Finite κ] [Finite κ'] (w : ∀ k, IsWide p.ω (ρ k)) (w' : ∀ b, IsWide p.ω (τ b)) (kp : ∀ k, (j k).Keeps (ρ k)) (kp' : ∀ b, (j' b).Keeps (τ b))
    (c : Continuous A) (sec : ∀ s ∈ M, ∀ k, s k ∈ L.sections (j k)) (mem : ∀ x, (∀ b, x b ∈ L.sections (j' b)) → A x ∈ M)
    (bound : ∀ μ, IsWeight μ → ∀ x, (∀ b, L.Le (x b) (τ b * μ)) → ∀ k, L.Le (A x k) (ρ k * μ))
    (h : ∀ᶠ ε in 𝓝[>] 0, ∀ μ, IsShade σ Γ p.ω μ → ∀ R, ∀ s ∈ M, (∀ k, L.Le (s k) fun i g z => ρ k i g z * μ g z ^ expo ε i) →
      ∃ x, (∀ b, L.Le (x b) fun i g z => τ b i g z * μ g z ^ expo ε i) ∧ ∀ k, L.Le ((s - A x) k) fun i g z => ρ k i g z * lowerOnPatch univ R μ g z ^ expo ε i) :
    ∀ s ∈ M, (∀ k, L.Le (s k) (ρ k)) → ∃ x, (∀ b, x b ∈ L.sections (j' b) ∧ L.Le (x b) (τ b)) ∧ A x = s := by
  lamination_instances P Γ H
  obtain ⟨C, R, pk, near⟩ := L.exists_near p
  obtain ⟨ε, ⟨h, e : 0 < ε⟩, n, n'⟩ := ((h.and self_mem_nhdsWithin).and ((eventually_all.2 fun k => (w k).shade (Γ := Γ) p.ample).and
    (eventually_all.2 fun b => (w' b).shade (Γ := Γ) p.ample))).exists
  refine L.solve_of_near A (fun k => (w k).1) (fun b => (w' b).isNef p.ample) c mem (δ := -ε / 2) (by linarith) fun s m l => ?_
  suffices ∀ μ, IsShade σ Γ p.ω μ → ∃ x, (∀ b, x b ∈ L.sections (j' b) ∧ L.Le (x b) (τ b)) ∧
      ∀ k, L.Le ((s - A x) k) fun i g z => ρ k i g z * μ g z ^ expo ε i by
    obtain ⟨x, a, b⟩ := this _ (.least C.net.nef)
    exact ⟨x, a, fun k => (b k).mono fun _ => (inv_pow_exponent_le_size (by linarith : -ε < -ε / 2)).mono fun i l _ _ _ _ => by rw [mul_comm]; gcongr⟩
  intro μ sh
  apply C.net.shade_induction p.ample.isMetric ?_ ?_ sh (Q := fun μ => ∃ x, (∀ b, x b ∈ L.sections (j' b) ∧ L.Le (x b) (τ b)) ∧
      ∀ k, L.Le ((s - A x) k) fun i g z => ρ k i g z * μ g z ^ expo ε i)
  · refine fun μ o => ⟨0, fun _ => ⟨zero_mem _, .zero⟩, fun k => ?_⟩
    rw [map_zero, sub_zero]; exact (l k).trans fun i g z => le_mul_of_one_le_right' (one_le_pow₀ (o g z))
  rintro c μ sh ⟨x, hx, r⟩
  have sh' := sh.sup (C.net.isShade p.ample.isMetric c)
  obtain ⟨φ, a, r⟩ := h _ sh' R _ (sub_mem m (mem x fun b => (hx b).1)) r
  choose y hy d using fun b => near ε e c _ _ _ (w' b).1 (kp' b) sh' (n' b _ sh').2 _ (a b)
  have hs b := add_mem (hx b).1 (hy b)
  refine ⟨x + y, fun b => ⟨hs b, (hx b).2.add ?_⟩, fun k =>
    L.section_le_translates_of_le_peak C (pk c) (kp k) sh (n k _ sh).1 (sec _ (sub_mem m (mem _ hs)) k) ?_⟩
  · rw [← sub_sub_cancel (φ b) (y b)]
    exact ((a b).trans fun i g z => mul_le_of_le_one_right' (pow_le_one' (sh'.le g z) _)).sub
      ((d b).trans fun i g z => mul_le_of_le_one_right' (pow_le_one' ((sh'.loweredWeight_le ..).trans (sh'.le g z)) _))
  · rw [show s - A (x + y) = s - A x - A φ + A (φ - y) by rw [map_add, map_sub]; abel]
    refine ((r k).trans fun i g z => ?_).add (bound _ ((sh'.isMetric_dip_of_isShade (C.measurable c) R).1.power (.expo ε)) _ d k)
    exact mul_le_mul_right (pow_le_pow_left' (sh'.dip_univ_le_dip ..) _) _

end Label

end SteinbergRankThree.Lam
