import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Translates

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ρ ρ' : σ → H → P → ℝ≥0} [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {j j' j'' : Cocycle σ P Γ}

theorem IsWeight.translate (w : IsWeight ρ) (j : Cocycle σ P Γ) (γ : Γ) : IsWeight (j.translate γ ρ) := by
  lamination_instances P Γ H; exact (j.isMult γ).isWeight.mul (w.smul γ⁻¹)

theorem IsMetric.translate (w : IsMetric ρ) (j : Cocycle σ P Γ) (γ : Γ) : IsMetric (j.translate γ ρ) := by
  lamination_instances P Γ H; exact (j.isMetric γ).mul (w.smul γ⁻¹)

theorem IsMult.orbit [LeafAction P Γ] {f : σ → P → Cl} (h : IsMult f) (j : Cocycle σ P Γ) (γ : Γ) : IsMult (j.orbit f γ) :=
  (j.isMult γ).mul (h.comp (LeafAction.isFn γ⁻¹))

namespace Label

variable {L : Label K P Γ H} {s : L.Fun} {Z : Set H} {f : σ → P → Cl} {𝕜 : Coef}

theorem act_eq (γ : Γ) (s : L.Fun) : L.act j γ s = L.mul (j γ) (L.push γ s) := rfl

theorem act_one : L.act j 1 = L.only .univ := by rw [act, push_one, show j 1 = fun _ => 1 from funext₂ j.one, Jets.mul_one', one_mul]

theorem act_only (γ : Γ) (m : MeasurableSet Z) (s : L.Fun) : L.act j γ (L.only Z s) = L.only (γ • Z) (L.act j γ s) := by
  simp only [act_eq, push_only γ m, only_mul _ (j.isMult γ)]

theorem act_act (γ δ : Γ) (s : L.Fun) : L.act j γ (L.act j δ s) = L.only (γ • L.window) (L.act j (γ * δ) s) := by
  lamination_instances P Γ H
  simp only [act_eq, push_mul γ (j.isMult δ), push_push, only_mul _ (j.isMult _)]
  rw [← Module.End.mul_apply, ← Jets.mul_mul (j.isMult γ) ((j.isMult δ).comp (LeafAction.isFn γ⁻¹))]
  congr 2; exact (funext₂ (j.mul γ δ)).symm

theorem only_univ_act (γ : Γ) (s : L.Fun) : L.only .univ (L.act j γ s) = L.act j γ s := by
  rw [act_eq, only_mul _ (j.isMult γ)]; congr 1; ext1 z
  simp only [only_apply, push_apply, ← mul_assoc, L.cut_move]

theorem only_act (γ : Γ) (s : L.Fun) : L.only (γ • L.window) (L.act j γ s) = L.act j γ s := by
  lamination_instances P Γ H
  rw [← act_only γ L.measurable_window, only_congr L.measurable_window .univ (by simp), act_only γ .univ, Set.smul_set_univ, only_univ_act]

theorem act_mul {γ : Γ} (e : ∀ᶠ i in σ.𝒰, ∀ z, j'' γ i z = j' γ i z * j γ i z) (h : IsMult f) (s : L.Fun) :
    L.act j'' γ (L.mul f s) = L.mul (j'.orbit f γ) (L.act j γ s) := by
  lamination_instances P Γ H
  have k := h.smul γ⁻¹
  simp only [act_eq, push_mul γ h]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply (L.mul _), ← Jets.mul_mul (j''.isMult γ) k, ← Jets.mul_mul (h.orbit j' γ) (j.isMult γ)]
  refine congr($(Jets.mul_congr ((j''.isMult γ).mul k) (e.mono fun i e => ?_)) _)
  ext z; simp [e, Cocycle.orbit, mul_right_comm]

theorem act_congr {γ : Γ} (e : ∀ᶠ i in σ.𝒰, j γ i = j' γ i) : L.act j γ = L.act j' γ := by rw [act, act, Jets.mul_congr (j.isMult γ) e]

@[fun_prop] theorem continuous_act (γ : Γ) : Continuous (L.act j γ) := (Jets.continuous_mul (j.isMult γ)).comp (continuous_push γ)

theorem app_act_app (γ : Γ) {A B} (a : IsOper A) (b : IsOper B)
    (h : ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ f g : P → Cl, IsFn 𝕜 f → IsFn 𝕜 g → (A i fun z => g z * B i f (γ⁻¹ • z)) = 0) (s : L.Fun) :
    L.app A (L.act j γ (L.app B s)) = 0 := by
  lamination_instances P Γ H
  obtain ⟨𝕜, h⟩ := h.exists
  have k := app_push_app γ (a.comp (j.isMult γ).isOper) b (B' := fun _ _ => 0) .zero (h.mono fun i h f g x y => ?_) s
  · simpa [Jets.app_comp a (j.isMult γ).isOper, act, Jets.mul] using k
  · simpa [Pi.mul_def, Pi.zero_def, mul_assoc] using h f _ (x.mono bot_le) (((j.isFn γ i).mul (y.comp (LeafAction.isFn γ⁻¹))).mono bot_le)

theorem leOver_act (b : L.LeOver 𝕜 s ρ) (w : IsWeight ρ) {γ : Γ}
    (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, γ⁻¹ • g ∈ L.window → ∀ z ∈ region P R, j.translate γ ρ i g z ≤ ρ' i g z) :
    L.LeOver 𝕜 (L.act j γ s) ρ' := by
  lamination_instances P Γ H
  rw [← only_act]
  exact ((leOver_push b w γ).mul (w.smul γ⁻¹) (j.isMult γ) (.of_forall fun i => (j.isFn γ i).mono bot_le)).only (L.measurable_smul_window γ)
    fun R => (l R).mono fun i l g m => l g m.2 (Set.mem_smul_set_iff_inv_smul_mem.1 m.1)

theorem le_act (b : L.Le s ρ) (w : IsWeight ρ) {γ : Γ}
    (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, γ⁻¹ • g ∈ L.window → ∀ z ∈ region P R, j.translate γ ρ i g z ≤ ρ' i g z) :
    L.Le (L.act j γ s) ρ' := ⟨only_univ_act .., b.out.imp fun _ b => leOver_act b w l⟩

theorem mem_sections : s ∈ L.sections j ↔ L.only .univ s = s ∧ ∀ γ : Γ, L.act j γ s = L.only (γ • L.window) s := by
  simp [sections, forall_and, and_comm]

theorem isClosed_sections : IsClosed (L.sections j : Set L.Fun) := by
  simp only [sections, Submodule.coe_iInf]
  exact isClosed_iInter fun γ => (isClosed_eq (continuous_act γ) (continuous_only _)).inter (isClosed_eq (continuous_only _) continuous_id)

theorem sections_congr (e : ∀ γ : Γ, ∀ᶠ i in σ.𝒰, j γ i = j' γ i) : L.sections j = L.sections j' := by simp only [sections, act_congr (e _)]

theorem act_only_of_mem (h : s ∈ L.sections j) (γ : Γ) (m : MeasurableSet Z) (l : Z ⊆ L.window) : L.act j γ (L.only Z s) = L.only (γ • Z) s := by
  rw [act_only γ m, (mem_sections.1 h).2, only_only (L.measurable_smul m γ) (L.measurable_smul_window γ), Set.inter_eq_left.2 (Set.smul_set_mono l)]

theorem only_app_eq_zero_of_mem (h : s ∈ L.sections j) (γ : Γ) {A A'} (a : IsOper A) (a' : IsOper A')
    (k : ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ f g : P → Cl, IsFn 𝕜 f → IsFn 𝕜 g → (A' i fun z => g z * (f - A i f) (γ⁻¹ • z)) = 0)
    (m : MeasurableSet Z) (l : Z ⊆ L.window) (e : L.only Z (L.app A s) = 0) : L.only (γ • Z) (L.app A' s) = 0 := by
  have := app_act_app (j := j) (B := fun i f => f - A i f) γ a' (.sub .id a) k (L.only Z s)
  simpa [Jets.app_sub .id a, ← only_app _ a, e, act_only_of_mem h γ m l, only_app _ a'] using this

theorem mem_T (w : IsWeight ρ) : s ∈ L.T j ρ ↔ s ∈ L.sections j ∧ ∃ t, L.Le s fun i g z => size t i * ρ i g z := by
  lamination_instances P Γ H; exact and_congr_right' mem_span_le

end Label

end SteinbergRankThree.Lam
