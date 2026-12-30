import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.LineBundleAction

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ρ τ : σ → H → P → ℝ≥0} [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {j : Cocycle σ P Γ}

namespace Cocycle

theorem Keeps.decays_of_ratio (k : j.Keeps ρ) (w : IsWeight ρ) (w' : IsWeight τ)
    (h : ∀ t, ∃ R, ∀ R', ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region P R' \ region P R, τ i g z ≤ size t i * ρ i g z) : j.Decays τ := by
  lamination_instances P Γ H
  refine ⟨w', fun R t c => ?_⟩
  obtain ⟨u, b⟩ := (w.eventually_le R c).exists
  obtain ⟨R₀, h⟩ := h (t - u)
  filter_upwards [(IsFoliation.proper (P := P) (Γ := Γ) (R ⊔ R₀) c).eventually_cofinite_notMem] with γ n
  obtain ⟨R', m⟩ := exists_region_smul P γ⁻¹ R
  filter_upwards [b, h R', k γ] with i b h k g x y z r
  grw [translate, h _ _ ⟨m z r, fun r' => n ⟨⟨_, y, by simpa⟩, _, region_mono le_sup_right r', by simpa using region_mono le_sup_left r⟩⟩,
    mul_left_comm, k, b g x z r, ← size_add, sub_add_cancel]

theorem Keeps.decays (k : j.Keeps ρ) (w : IsWeight ρ) (w' : IsWeight τ) {c t : ℝ} (p : 0 < c)
    (h : ∀ᶠ i in σ.𝒰, ∀ g z, τ i g z ≤ size t i * (height z)⁻¹ ^ (c * σ.N i) * ρ i g z) : j.Decays τ := by
  refine k.decays_of_ratio w w' fun u => (exists_nat_ge ((t - u) / c)).imp fun R l _ => h.mono fun i h g z m => (h g z).trans ?_
  have b := (not_le.1 (mt mem_region_iff_height.2 m.2)).le
  have := ell_pos
  calc _ ≤ size t i * ((ℓ : ℝ≥0) ^ R)⁻¹ ^ (c * σ.N i) * ρ i g z := by gcongr
    _ = size (t + -R * c) i * ρ i g z := by
      rw [size_add, ← NNReal.rpow_natCast, ← NNReal.rpow_neg, ← NNReal.rpow_mul, ← mul_assoc _ c]; rfl
    _ ≤ _ := by gcongr; linarith [(div_le_iff₀ p).1 l]

theorem Decays.mono (h : j.Decays ρ) (w : IsWeight τ) (t) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region P R, τ i g z ≤ size t i * ρ i g z) :
    j.Decays τ := by
  have := IsFoliation.leafAction (P := P) (Γ := Γ) (H := H)
  refine ⟨w, fun R u c => (h.small R (u - t) c).mono fun γ h => ?_⟩
  obtain ⟨R', m⟩ := exists_region_smul P γ⁻¹ R
  filter_upwards [h, l R'] with i h l g x y z r
  grw [translate, l _ _ (m z r), mul_left_comm, ← translate, h g x y z r, ← size_add, add_sub_cancel]

end Cocycle

namespace Label

variable {L : Label K P Γ H} {φ ψ : L.Fun}

theorem decays_of_le (b : L.Le φ τ) (d : j.Decays τ) : L.Decays j φ := by
  lamination_instances P Γ H
  exact Jets.summable_iff.2 fun R t => (d.small R t L.bounded).mono fun γ h => by
    classical
    refine (le_act (ρ' := fun i g z => if γ⁻¹ • g ∈ L.window then j.translate γ τ i g z else 0) b d.1
      fun _ => .of_forall (by simp +contextual)).bdd (h.mono fun i h g x z r => ?_)
    split_ifs with y; exacts [h g (subset_closure x) (subset_closure y) z r, zero_le]

theorem Decays.hasSum (h : L.Decays j φ) : HasSum (fun γ : Γ => L.act j γ φ) (L.series j φ) := Summable.hasSum h

theorem Decays.hasSeries (h : L.Decays j φ) : L.HasSeries j φ (L.series j φ) := fun z =>
  h.hasSum.map (AddMonoidHom.mk' (fun s : L.Fun => s z) fun _ _ => rfl) (Jets.continuous_eval z)

theorem Decays.add (h : L.Decays j φ) (k : L.Decays j ψ) : L.Decays j (φ + ψ) := by simpa [Decays] using Summable.add h k

theorem Decays.smul (h : L.Decays j φ) (a : (Bop K)ᵐᵒᵖ) : L.Decays j (a • φ) := by simpa [Decays] using Summable.const_smul a h

theorem Decays.series_add (h : L.Decays j φ) (k : L.Decays j ψ) : L.series j (φ + ψ) = L.series j φ + L.series j ψ := by
  simpa [series] using Summable.tsum_add h k

theorem Decays.series_smul (h : L.Decays j φ) (a : (Bop K)ᵐᵒᵖ) : L.series j (a • φ) = a • L.series j φ := by
  simpa [series] using Summable.tsum_const_smul a h

theorem series_mem (φ : L.Fun) : L.series j φ ∈ L.sections j := by
  by_cases h : Summable fun γ : Γ => L.act j γ φ
  · simp only [mem_sections, series, h.map_tsum _ (continuous_only _), h.map_tsum _ (continuous_act _), only_univ_act, act_act, true_and]
    exact fun γ => (Equiv.mulLeft γ).tsum_eq fun δ => L.only _ (L.act j δ φ)
  · simp [series, tsum_eq_zero_of_not_summable h]

theorem le_series_tail (b : L.Le φ τ) (d : j.Decays τ) (F : Finset Γ)
    (l : ∀ γ ∉ F, ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, γ⁻¹ • g ∈ L.window → ∀ z ∈ region P R, j.translate γ τ i g z ≤ ρ i g z) :
    L.Le (L.series j φ - ∑ γ ∈ F, L.act j γ φ) ρ := by
  lamination_instances P Γ H
  rw [series, ← Summable.sum_add_tsum_subtype_compl (decays_of_le b d) F, add_sub_cancel_left]
  exact b.out.elim fun 𝕜 b => Cuts.le_tsum (fun _ => only_univ_act ..) fun γ => leOver_act b d.1 (l γ γ.2)

theorem le_series_sub (b : L.Le φ τ) (d : j.Decays τ)
    (l : ∀ γ ≠ (1 : Γ), ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, γ⁻¹ • g ∈ L.window → ∀ z ∈ region P R, j.translate γ τ i g z ≤ ρ i g z) :
    L.Le (L.series j φ - φ) ρ := by simpa [act_one, b.only_univ] using le_series_tail b d {1} fun γ n => l γ (by simpa using n)

theorem le_series (b : L.Le φ ρ) (w : IsWeight ρ) (k : j.Keeps ρ) : L.Le (L.series j φ) ρ := by
  lamination_instances P Γ H
  exact b.out.elim fun 𝕜 b => Cuts.le_tsum (fun _ => only_univ_act ..) fun γ => leOver_act b w fun _ => (k γ).mono fun i k g _ _ z _ => (k g z).le

end Label

end SteinbergRankThree.Lam
