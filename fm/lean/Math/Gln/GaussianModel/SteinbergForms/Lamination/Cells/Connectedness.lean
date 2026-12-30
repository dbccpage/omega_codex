import Gln.GaussianModel.SteinbergForms.Lamination.Cells.Frames
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.NeumannInterpolation
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Tiles

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {κ : Type} [Fintype κ] {t : Width} {T : Frame K 𝔾 Point} {ψ : Cell 𝔾}

theorem connected (h : T ∈ frames K) (ne : ψ ≠ 0) (x) : ⨅ s : ℝ, T.K x (s • ψ) = ⊥ := by
  obtain ⟨A, g, rfl⟩ := h
  have e := congrArg A.source.sub (iInf_cellKer_eq_bot A.label (ψ := g • ψ) (by rwa [← Cell.area_pos, Cell.area_translate, Cell.area_pos]) (canonical A.w) x)
  rw [A.source.sub_sections_inf, A.source.sub_iInf fun _ => full_cellKer _ _, inf_iInf, A.source.sub_bot] at e
  refine .trans (iInf_congr fun s => ?_) e
  rw [inf_eq_right.2 (A.source.sub_le _), Frame.translate_K, A.frame_K, Cell.real_smul, Cell.real_smul, Cell.scale_translate]

private theorem excess_iInf_le_sum₂ (X : K.Sub Unit) (Y : κ → K.Sub Unit) : exc X (⨅ k, Y k) ≤ ∑ k, exc X (Y k) := by
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => simp [exc]
  | cons k s _ h => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, h]

open SteinbergForms.Lam.Lists in
theorem Framing.kerDim_le_prod (A : Framing K) {V : Set Gd} (o : MeasurableSet V) (c : IsCompact (closure V)) (s : ψ.supp ⊆ V) (l : ψ.peak ≤ t) (x) :
    A.kerDim x ψ - A.kerDim x (V ×ˢ Iic t) ≤ cellUnit A.label.toCuts * (volume.real V * mass 𝔾 {t} - ψ.area) := by
  convert A.kerDim_le_stair (ψ := ψ) (IsStepFunctionCorners.filter (G := 𝔾) (fun _ => o) c (fun _ => subset_closure) {t})
    (fun u a h => ⟨t, by simp [s (Cell.mem_supp h)], (Cell.le_peak h).trans l⟩) x using 3
  · ext p; by_cases h : p.1 ∈ V <;> simp [belowCorners, h]
  · rw [← smul_eq_mul, ← integral_indicator_const _ o]; exact congrArg _ (funext fun u => by by_cases h : u ∈ V <;> simp [h])

theorem Framing.exists_excess_points_eq_sum (A : Framing K) {x : κ → Point} (inj : Injective x) (p : t.Pos)
    (l : ∀ j, peakDeg m * ((2 * Fintype.card κ + 2 : ℕ) * t j) ≤ A.w j) : ∃ V ∈ 𝓝 (1 : Gd), ∀ ψ : κ → Cell 𝔾, (∀ k, (ψ k).supp ⊆ V) →
      (∀ k, (ψ k).peak ≤ t) → exc A.frame.space (⨅ k, A.frame.K (x k) (ψ k)) = ∑ k, A.frame.unit * (ψ k).area := by
  obtain ⟨V, one, o, c, e⟩ := exists_dim_bound_jets_distinct_points A.label inj p l
  refine ⟨V, o.mem_nhds one, fun ψ s l => ((excess_iInf_le_sum₂ ..).trans (Finset.sum_le_sum fun k _ => ?_)).antisymm ?_⟩
  · simpa only [Frame.K_zero, Cell.area_zero, sub_zero] using A.frame.exc_le (x k) (ψ k).zero_le
  let Y (k) := A.source.sub (cellKer A.label.toCuts (x k) (V ×ˢ Iic t))
  have a := A.excess_sub_eq (le_top (a := ⨅ k, cellKer A.label.toCuts (x k) (V ×ˢ Iic t)))
  rw [inf_top_eq, e, add_sub_cancel_right, A.source.sub_top, A.source.sub_iInf fun _ => full_cellKer _ _] at a
  have b (k) : exc (⨅ k, A.frame.K (x k) (ψ k)) (Y k) ≤ A.frame.unit * (volume.real V * Lists.mass 𝔾 {t} - (ψ k).area) := by
    grw [iInf_le _ k]
    exact (A.excess_sub_eq (cellKer_le fun _ _ _ h => mk_mem_prod (s k (Cell.mem_supp h)) ((Cell.le_peak h).trans (l k)))).trans_le
      (A.kerDim_le_prod o.measurableSet c (s k) (l k) _)
  replace a := a.ge.trans (excess_inf_le₂ _ _ (⨅ k, Y k))
  grw [excess_self₃, excess_triangle₄ _ (⨅ k, A.frame.K (x k) (ψ k)), excess_iInf_le_sum₂ _ Y, Finset.sum_le_sum fun k _ => b k] at a
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A.frame_unit, A.frame_space] at a ⊢
  linarith

private theorem translate_points {H : DimGroup} {P : Type} [MulAction H P] (T : Frame K H P) (g : H) (x : κ → P)
    (h : ∃ V ∈ 𝓝 (1 : H), ∀ ψ : κ → Cell H, (∀ k, (ψ k).supp ⊆ V) → (∀ k, (ψ k).peak ≤ t) →
      exc T.space (⨅ k, T.K (g • x k) (ψ k)) = ∑ k, T.unit * (ψ k).area) :
    ∃ V ∈ 𝓝 (1 : H), ∀ ψ : κ → Cell H, (∀ k, (ψ k).supp ⊆ V) → (∀ k, (ψ k).peak ≤ t) →
      exc (T.translate g).space (⨅ k, (T.translate g).K (x k) (ψ k)) = ∑ k, (T.translate g).unit * (ψ k).area := by
  obtain ⟨V, o, h⟩ := h
  refine ⟨_, Continuous.tendsto' (f := fun u : H => g * u * g⁻¹) (by fun_prop) 1 1 (by simp) o, fun ψ s l => ?_⟩
  have := h (fun k => (g • ψ k).about g⁻¹) (fun k u h => by
    rw [Cell.supp_about_eq, Cell.supp_translate_eq] at h; simpa using s k h) (by simpa using l)
  simpa [Frame.K_smul, Cell.about_about] using this

theorem exists_excess_points_eq_sum (h : T ∈ frames K) {x : κ → Point} (inj : Injective x) (p : t.Pos)
    (l : (rate * peakDeg m * (2 * Fintype.card κ + 2)) • t ≤ T.width) : ∃ V ∈ 𝓝 (1 : 𝔾), ∀ ψ : κ → Cell 𝔾, (∀ k, (ψ k).supp ⊆ V) →
      (∀ k, (ψ k).peak ≤ t) → exc T.space (⨅ k, T.K (x k) (ψ k)) = ∑ k, T.unit * (ψ k).area := by
  obtain ⟨A, g, rfl⟩ := h
  refine translate_points A.frame g x (A.exists_excess_points_eq_sum (x := fun k => g • x k) ((MulAction.injective g).comp inj) p fun j => ?_)
  rw [Frame.translate_width, A.frame_width] at l
  exact le_of_mul_le_mul_left (le_of_eq_of_le (by simp [mul_assoc]) (l j)) rate_pos

theorem excess_K_eq_unit_mul_area_of_modular (h : T ∈ frames K) (l : (rate * peakDeg m * 4) • ψ.peak ≤ T.width) {x}
    (law : ∀ A ≤ ψ, ∀ B ≤ ψ, T.K x A ⊔ T.K x B = T.K x (A ⊓ B)) : exc T.space (T.K x ψ) = T.unit * ψ.area := by
  obtain rfl | ne := eq_or_ne ψ 0
  · simp [T.K_zero]
  choose V o h using fun u : 𝔾 => exists_excess_points_eq_sum h (injective_of_subsingleton fun _ : Unit => u • x) (Cell.peak_pos.2 ne) (by norm_num; exact l)
  obtain ⟨N, φ, u, s, e⟩ := ψ.exists_sup_subset (W := fun u => (· * u⁻¹) ⁻¹' V u) fun u => (continuous_mul_const u⁻¹).tendsto' u 1 (by simp) (o u)
  suffices ∀ S : Finset (Fin N), ∀ χ ≤ S.sup φ, exc T.space (T.K x χ) = T.unit * χ.area from this _ _ e.ge
  intro S
  induction S using Finset.cons_induction with
  | empty => simp [T.K_zero]
  | cons k S _ ih =>
    intro χ i
    have l : χ ≤ ψ := i.trans (Finset.sup_le fun k _ => (s k).2)
    have a := h (u k) (fun _ => (χ ⊓ φ k).about (u k)⁻¹) (fun _ v h => by
      rw [Cell.supp_about_eq] at h; simpa using (s k).1 (Cell.supp_subset inf_le_right h)) fun _ => by simpa using Cell.peak_mono (inf_le_left.trans l)
    simp only [iInf_const, T.K_smul, Cell.about_about, inv_mul_cancel, Cell.about_one, Cell.area_about, Fintype.sum_unique] at a
    have b := ih (χ ⊓ S.sup φ) inf_le_right
    have c := ih (χ ⊓ φ k ⊓ (χ ⊓ S.sup φ)) (inf_le_right.trans inf_le_right)
    have d := rk_sup_add_inf (T.K x (χ ⊓ φ k)) (T.K x (χ ⊓ S.sup φ))
    have f := Cell.area_sup_add_inf (χ ⊓ φ k) (χ ⊓ S.sup φ)
    rw [law _ (inf_le_left.trans l) _ (inf_le_left.trans l), ← T.K_sup] at d
    rw [Finset.sup_cons] at i
    rw [← inf_sup_left, inf_eq_left.2 i] at d f
    simp only [exc, sup_eq_left.2 (T.K_le ..)] at a b c ⊢
    linear_combination a + b - c - d - T.unit * f

end SteinbergForms.Lam
