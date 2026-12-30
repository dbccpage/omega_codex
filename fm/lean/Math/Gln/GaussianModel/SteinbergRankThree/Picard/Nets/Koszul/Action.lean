import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Multiplication

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology MeasureTheory Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {L : Label K P Γ H} {s : L.Fun} {f : σ → H → P → Cl} {j j' : Cocycle σ P Γ}
  {ρ τ : σ → H → P → ℝ≥0} {ν μ : Line P Γ H} {w : ℝ}

theorem IsTimes.act_times (h : IsTimes f) {γ : Γ} (e : ∀ g, IsNull fun i z => j γ i z * f i g z - j' γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)) (s) :
    L.act j' γ (L.times f s) = L.times f (L.act j γ s) := by
  lamination_instances P Γ H
  have m := (continuous_const_smul (T := H) γ⁻¹).measurable
  have c : Tendsto (fun π : SimpleFunc H H => (π.comp _ m).map (γ • ·)) (steps H) (steps H) := tendsto_iInf.2 fun Y =>
    tendsto_principal.2 <| (steps_mem ((continuous_const_smul γ).measurable Y.2)).mono fun π k g => by simpa using k (γ⁻¹ • g)
  refine tendsto_nhds_unique (((Label.continuous_act γ).tendsto _).comp (h.tendsto_approx s)) (((h.tendsto_approx _).comp c).congr fun π => ?_)
  trans L.mix (π.comp _ m) fun g => L.act j' γ (L.mul (f · g) s)
  · refine mix_congr fun g _ => ?_
    have a := h.isMult (γ • π (γ⁻¹ • g))
    have b := (h.isMult (π (γ⁻¹ • g))).smul γ⁻¹
    change L.mul (f · (γ • π (γ⁻¹ • g))) _ = L.act j' γ (L.mul (f · (π (γ⁻¹ • g))) s)
    rw [Label.act_eq, Label.act_eq, Label.push_mul γ (h.isMult _), ← Module.End.mul_apply, ← Jets.mul_mul a (j.isMult γ),
      ← Module.End.mul_apply (L.mul (j' γ)), ← Jets.mul_mul (j'.isMult γ) b]
    refine LinearMap.congr_fun (Jets.mul_eq_of_null (a.mul (j.isMult γ)) ((j'.isMult γ).mul b) ?_) _
    simpa [mul_comm, Pi.sub_def] using e (γ • π (γ⁻¹ • g))
  · refine .trans (Finset.sum_congr (Finset.coe_injective ?_) fun g _ => ?_) (map_sum ..).symm
    · simp only [SimpleFunc.coe_range]; exact (MulAction.surjective γ⁻¹).range_comp π
    · rw [Label.act_only γ (π.measurableSet_fiber g), ← preimage_smul_inv]; rfl

namespace IsSect

variable (h : IsSect ν μ w f) (e : (j' * ν.cocycle w).Same (j * μ.cocycle w))
include h

theorem le_times_weight (b : L.Le s (ρ * ν.weight w)) (k : IsWeight (ρ * ν.weight w)) : L.Le (L.times f s) (ρ * μ.weight w) := by
  lamination_instances P Γ H
  exact h.le_times b k fun R g => (h.le R g).mono fun i l z m => (mul_left_comm ..).trans_le (mul_le_mul_right (l z m) _)

include e

theorem act_times (γ : Γ) (s) : L.act j' γ (L.times f s) = L.times f (L.act j γ s) := by
  lamination_instances P Γ H
  refine h.1.act_times (fun g => ((h.smul γ g).mul_left ((j * (ν.cocycle w)⁻¹).isMult γ)).congr ((e γ).mono fun i e => funext fun z => ?_)) s
  have : j' γ i z * ν.factor γ z ^ expo w i = j γ i z * μ.factor γ z ^ expo w i := congrFun e z
  change j γ i z * (ν.factor γ z ^ expo w i)⁻¹ * _ = _
  have n := ν.factor_ne_zero γ z
  field_simp; linear_combination f i (γ⁻¹ • g) (γ⁻¹ • z) * this

theorem times_mem_sections (m : s ∈ L.sections j) : L.times f s ∈ L.sections j' := by
  lamination_instances P Γ H
  refine Label.mem_sections.2 ⟨h.only_univ_times s, fun γ => ?_⟩
  rw [h.act_times e, (Label.mem_sections.1 m).2]
  exact congr($((h.commute_times_only (L.measurable_smul_window γ)).eq) s)

theorem times_mem_T_of_le (k : IsWeight ρ) (l : ∀ R g, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z‖₊ * ρ i g z ≤ τ i g z) (m : s ∈ L.T j ρ) :
    L.times f s ∈ L.T j' τ := by
  lamination_instances P Γ H
  exact ⟨h.times_mem_sections e m.1, Submodule.span_le (p := (Submodule.span _ {s | L.Le s τ}).comap (L.times f)) |>.2
    (fun _ b => Submodule.subset_span (h.le_times b k l)) m.2⟩

omit e in
theorem times_mem_T (k : IsWeight (ρ * ν.weight w)) : s ∈ L.T (j * ν.cocycle w) (ρ * ν.weight w) → L.times f s ∈ L.T (j * μ.cocycle w) (ρ * μ.weight w) :=
  h.times_mem_T_of_le (by rw [mul_right_comm]) k fun R g => (h.le R g).mono fun _ l z m => (mul_left_comm ..).trans_le (mul_le_mul_right (l z m) _)

end IsSect

end SteinbergRankThree.Picard
