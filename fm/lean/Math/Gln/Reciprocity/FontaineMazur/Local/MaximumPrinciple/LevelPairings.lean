import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.FiltrationLattice
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Mean
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Reduction

noncomputable section

open MeasureTheory Set MetricLattice RealFiltration CompleteMetricLattice
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Principle

open Bundle

section

variable {L : Type} [CompleteMetricLattice L] {R a c : ℝ}

def slack (T : L) (y : RealFiltration L) (a c : ℝ) : ℝ := 1 - val (T ⊔ y.step (c - a)) - if c ≤ 0 then 0 else 1 - val T

theorem integral_slack (one : val (⊤ : L) = 1) (T : L) (y : RealFiltration L) (a : ℝ) :
    Integrable (slack T y a) ∧ ∫ c, slack T y a c = ⟪.indicator T, y⟫ - y.mean - a * (1 - val T) := by
  have e : slack T y a = layerCakeIntegrand (fun U => val (T ⊓ U)) (y.translate a).step -
      layerCakeIntegrand val (y.translate a).step := funext fun c => by
    have := val_sup_add_val_inf T (y.step (c - a))
    simp only [slack, Pi.sub_apply, layerCakeIntegrand, step_translate]
    split_ifs <;> simp only [inf_top_eq, inf_bot_eq] <;> linarith
  have i₁ := (y.translate a).integrable_layerCakeIntegrand_val_inf T
  have i₂ := (y.translate a).integrable_layerCakeIntegrand_val
  refine ⟨e ▸ i₁.sub i₂, ?_⟩
  rw [e, integral_sub' i₁ i₂, ← lovasz, ← lovasz, lovasz_translate (y.integrable_layerCakeIntegrand_val_inf T),
    lovasz_translate y.integrable_layerCakeIntegrand_val, inner_indicator_eq_lovasz_val_inf, mean, inf_top_eq, inf_bot_eq, one]
  ring

theorem slack_eq_zero (one : val (⊤ : L) = 1) (T : L) {y : RealFiltration L} (hy : y.IsBounded R) (ha : |a| ≤ R)
    (out : c ∉ Icc (-(2 * R)) (2 * R)) : slack T y a c = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ha
  rw [mem_Icc, not_and_or, not_le, not_le] at out
  obtain lt | lt := out
  · rw [slack, hy.top _ (by linarith), if_pos (by linarith), sup_top_eq, one]; ring
  · rw [slack, hy.bot _ (by linarith), if_neg (by linarith), sup_bot_eq, sub_self]

theorem integral_le_of_window {f k : ℝ → ℝ} {e : ℝ} (hf : Integrable f) (hk : Integrable k) (hR : 0 ≤ R)
    (le : ∀ c, f c ≤ k c + e) (out : ∀ c ∉ Icc (-(2 * R)) (2 * R), f c ≤ k c) : ∫ c, f c ≤ (∫ c, k c) + 4 * R * e := by
  have i : Integrable ((Icc (-(2 * R)) (2 * R)).indicator fun _ : ℝ => e) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (integral_mono hf (hk.add i) fun c => ?_).trans ?_
  · by_cases h : c ∈ Icc (-(2 * R)) (2 * R)
    · simpa only [Pi.add_apply, indicator_of_mem h] using le c
    · simpa only [Pi.add_apply, indicator_of_notMem h, add_zero] using out c h
  rw [integral_add' hk i, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  linarith

end

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {R : ℝ} {X : Type} {s t : Set X} {m n : (X → ℝ) → ℝ}

theorem IsMean.integral (h : IsMean s m) {F : X → ℝ → ℝ} {I : X → ℝ} (hF : ∀ x, Integrable (F x) ∧ ∫ c, F x c = I x) :
    (Integrable fun c => m (F · c)) ∧ ∫ c, m (F · c) = m I := by
  obtain ⟨ι, u, p, x, -, -, e⟩ := h
  have each i (_ : i ∈ u) := (hF (x i)).1.const_mul (p i)
  simp only [e]
  exact ⟨integrable_finsetSum _ each, by simp only [integral_finsetSum _ each, integral_const_mul, (hF _).2]⟩

theorem isLovasz_inner {y : RealFiltration G.Sub} (hy : y.IsBounded R) (hR : 0 ≤ R) : IsLovasz (8 * R) fun u => ⟪u, y⟫ := by
  have le (S T : G.Sub) : ⟪.indicator S, y⟫ - ⟪.indicator T, y⟫ ≤ 8 * R * dist S T := by
    have hS := integral_slack val_top_eq_one S y 0
    have hT := integral_slack val_top_eq_one T y 0
    have := integral_le_of_window (e := 2 * dist S T) hS.1 hT.1 hR (fun c => by
      have h₁ := abs_le.1 ((abs_val_sub_val_le _ _).trans (dist_sup_sup_le_add S T (y.step (c - 0)) (y.step (c - 0))))
      have h₂ := abs_le.1 (abs_val_sub_val_le S T)
      rw [dist_self] at h₁
      unfold slack; split_ifs <;> linarith)
      fun c out => by simp only [slack_eq_zero val_top_eq_one _ hy (abs_zero.trans_le hR) out, le_rfl]
    linarith [hS.2, hT.2]
  exact ⟨fun S T => abs_sub_le_iff.2 ⟨le S T, dist_comm T S ▸ le T S⟩, (inner_eq_lovasz · y)⟩

theorem covol_red (hδ : 0 < δ) (Y T : G.Sub) : covol (Y.red δ) T / size δ = 1 - val (G.reduce hδ T ⊔ G.reduce hδ Y) := by
  have pos := size_pos hδ
  have h := Pairing.pairing_indicator_reduce hδ T Y
  rw [pairing_indicator_indicator hδ.le] at h
  rw [eq_sub_of_add_eq (val_sup_add_val_inf ..), (G.reduce hδ).val_map, (G.reduce hδ).val_map, div_eq_iff pos.ne', covol,
    Sub.red_vol hδ.le, lengthMod_eq, relVal, Sub.val_red hδ.le, G.dim_eq]
  linarith

theorem inner_le_of_levels (hm : IsMean s m) (hn : IsMean t n) {η : X → RealFiltration G.Sub} {ω Γ ε : ℝ} (hδ : 0 < δ)
    (bs : ∀ x ∈ s, (η x).IsBounded R) (bt : ∀ x ∈ t, (η x).IsBounded R) (ω0 : 0 < ω) (ωR : ω ≤ R) (deep : 2 * R ≤ Γ)
    (ε0 : 0 < ε) (small : 72 * R * ω ≤ ε ^ 2) (means : (m fun x => (η x).mean) ≤ (n fun x => (η x).mean) + 2 * ω)
    (levels : ∀ T c, (m fun x => 1 - val (T ⊔ (η x).step (c - ω))) ≤
      (n fun x => covol (((η x).step (c + ω)).red (Γ • δ)) T / size (Γ • δ)) + ω / R) (u : RealFiltration G.Sub) :
    (m fun x => ⟪u, η x⟫) ≤ (n fun x => pairing δ u (η x) / size δ) + 2 * ε * ‖u‖ := by
  have R0 := ω0.trans_le ωR
  have hΓ : 0 < Γ • δ := smul_depth_pos (by linarith) hδ
  set f := G.reduce hΓ with hf
  have one : val (⊤ : G.Red hΓ) = 1 := by rw [← f.map_top, f.val_map, val_top_eq_one]
  have each (T : G.Sub) : (m fun x => ⟪.indicator T, η x⟫) - (m fun x => (η x).mean) ≤
      (n fun x => pairing δ (.indicator T) (η x) / size δ) - (n fun x => (η x).mean) + 6 * ω := by
    have i₁ := hm.integral fun x => integral_slack val_top_eq_one T (η x) ω
    have i₂ := hn.integral fun x => integral_slack one (f T) ((η x).map f) (-ω)
    have le := integral_le_of_window (e := ω / R) i₁.1 i₂.1 R0.le (fun c => by
      have := levels T c
      simp only [covol_red hΓ, slack, hm.sub, hn.sub, hm.const, hn.const, f.val_map, step_map, sub_neg_eq_add, ← hf] at this ⊢
      linarith) fun c out =>
      (hm.le_const fun x hx => (slack_eq_zero val_top_eq_one _ (bs x hx) (by rwa [abs_of_pos ω0]) out).le).trans
        (hn.const_le fun x hx => (slack_eq_zero one _ ((bt x hx).map f) (by rwa [abs_neg, abs_of_pos ω0]) out).ge)
    have reduce := hn.mono fun x hx => (le_div_iff₀' (size_pos hδ)).2 (inner_reduce_le_pairing (b := -R) hδ.le hΓ (bt x hx).1
      (le_const_iff.2 fun a ha => (bt x hx).bot a (by linarith)) (.indicator T))
    rw [i₁.2, i₂.2, show 4 * R * (ω / R) = 4 * ω by field_simp] at le
    simp only [hm.sub, hn.sub, hm.const, hn.const, f.val_map, mean_map, RealFiltration.map_indicator, ← hf] at le reduce
    linarith [mul_nonneg ω0.le (val_nonneg T)]
  have top (y : RealFiltration G.Sub) : ⟪.indicator ⊤, y⟫ = y.mean := by simp [inner_indicator_eq_lovasz_val_inf, mean]
  have := ((IsLovasz.mean hm fun x hx => isLovasz_inner (bs x hx) R0.le).sub
    (.mean hn fun x hx => isLovasz_pairing hδ (bt x hx) R0.le)).le_norm (e := 8 * ω) (by positivity) ε0 (by linarith)
    (fun T => by linarith [each T]) (fun T => by simp only [pairing_top hδ, top]; linarith [each T]) u
  linarith

end FontaineMazurTheory.Local.Principle
