import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.NeumannSeries

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Function Set Cuts
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable (K) in
theorem exists_rdim_sections_inf_iInf_cellKer (R : ℕ) : ∃ R' : ℕ, ∃ C > (0 : ℝ), ∀ {ι : Type} [Fintype ι] {y : ι → Hs} {Y} {d : ℕ},
    (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, disc (y k) r = Y k) → Separates y Y d → 0 < d → ∀ (L : Label K Hs Γ G) w ψ,
    IsSimple ψ → LeafSeparated R R' (support ψ) → (∀ u, C * d * ψ u ≤ w) → realModuleDim₂ (L.sections (canonical w) ⊓ ⨅ k, L.cellKer (point (y k)) ψ) =
      realModuleDim₂ (L.sections (canonical w)) - Fintype.card ι * (L.cellUnit * ∫ u, ψ u ^ 2) := by
  obtain ⟨R', C, c, onto⟩ := exists_onto_pieces K R
  refine ⟨R', C, c, @fun ι _ y Y d hY sep d0 L w ψ s sp wide => ?_⟩
  replace wide (u) := (le_div_iff₀' (by positivity)).2 (wide u)
  generalize e : w / _ = t at wide
  obtain t0 | t0 := le_or_gt t 0
  · obtain rfl : ψ = 0 := funext fun u => ((wide u).trans t0).antisymm (s.nonneg u)
    simp
  obtain ⟨p, a, h⟩ := s.isStep.exists_pieces L.isOpen_window L.nonempty (measurableSet_support s.measurable) s.compact
  have onto := onto L (w := w) hY sep d0 t0 (le_of_eq (by rw [← e]; field_simp)) sp p
  let J (k : Fin p.n × ι) := L.jetsOn (p.Z k.1) (unitMat (p.δ k.1) • y k.2) (ψ (a k.1))
  have : (L.sections (canonical w)).map (.pi J) = .pi univ fun k => (J k).range := by
    refine le_antisymm (by rintro _ ⟨v, -, rfl⟩ k -; exact ⟨v, rfl⟩) fun v m => ?_
    choose f e using fun k => m k trivial
    obtain ⟨s, m, h⟩ := onto f
    have i (k) {z} := jetsOn_jetsOn (L := L.toCuts) (z := z) (p.measurable k) (p.measurable k) le_rfl (wide (a k))
    exact ⟨s, m, funext fun k => (i k.1 s).symm.trans (by rw [h, i, ← e])⟩
  rw [← realModuleDim_map_add_ker (L.dim_sections_ne_top _) (.pi J), this, eq_sub_iff_add_eq', h.integral_sq le_rfl]
  congr 1
  · rw [realModuleDim₂, dim_pi, ENNReal.toReal_sum fun k _ => L.dim_range_jetsOn_ne_top (p.measurable _) (s.nonneg _) _]
    simp [← realModuleDim₂.eq_1, J, L.realModuleDim_range_jetsOn (p.measurable _) (s.nonneg _), Fintype.sum_prod_type, Finset.mul_sum]
  · refine congrArg _ (Submodule.ext fun v => and_congr_right fun m => (Submodule.mem_iInf _).trans ?_)
    simp only [h.mem_cellKer le_rfl m]
    exact ⟨fun h => funext fun k => h k.2 k.1, fun h a b => congrFun h (b, a)⟩

theorem Label.exists_rdim_sections_inf_cellKer : ∃ (B : ℝ≥0) (C : ℝ), ∀ (L : Label K Hs Γ G) w ψ, IsSimple ψ → Sparse B (support ψ) → (∀ u, C * ψ u ≤ w) → ∀ x,
    realModuleDim₂ (L.sections (canonical w) ⊓ L.cellKer x ψ) = realModuleDim₂ (L.sections (canonical w)) - L.cellUnit * ∫ u, ψ u ^ 2 := by
  obtain ⟨R, r⟩ := exists_smul_point_region
  obtain ⟨R', C, -, h⟩ := exists_rdim_sections_inf_iInf_cellKer K R
  obtain ⟨B, b⟩ := exists_leafSeparated R R'
  refine ⟨B, C * (18 * (R + 1) * ℓ ^ 0 : ℕ), fun L w ψ s sp l x => ?_⟩
  obtain ⟨u, z, m, rfl⟩ := r x
  obtain ⟨Y, hY, sep⟩ := separates_grid (j := 0) (fun _ : Unit => m) 0 (fun _ _ _ => rfl) (by simp)
  have h := h (fun k => (hY k).imp_right (.imp fun _ h => ⟨h.1, h.2.2⟩)) sep (by simp) L w _ (s.mul_right u⁻¹)
    (b _ ((sp.translate 1 u⁻¹).mono le_rfl fun v m => by rw [mem_ofPred, one_mul]; exact m)) fun _ => l _
  rwa [iInf_const, integral_mul_right_eq_self (ψ · ^ 2), Fintype.card_unit, Nat.cast_one, one_mul, ← cellKer_smul] at h

end SteinbergRankThree.Lam
