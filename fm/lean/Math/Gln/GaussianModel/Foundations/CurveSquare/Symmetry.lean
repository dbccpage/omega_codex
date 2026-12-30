import Gln.GaussianModel.Foundations.CurveSquare.Factor

namespace GaussianFoundations.Rules.Factor
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {φ₁ φ₂ α₁ α₂ χ ψ : Z → ℝ}

private theorem le_iff (F G : Factor C) {D : L.Sub Unit} (c : C.Const D) (p₁ : IsProfile φ₁) (p₂ : IsProfile φ₂) (q₁ : IsProfile α₁) (q₂ : IsProfile α₂) :
    ∀ᶠ y in C.generic, D ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K α₁ ⊔ G.K α₂ ↔
      D ⊓ F.van (C.graph y φ₁) ⊓ G.van (C.graph y φ₂) ≤ F.van (C.graph y α₁) ⊔ G.van (C.graph y α₂) := by
  filter_upwards [F.val_K, G.val_K, C.eventually_dom (C.const_alg c), C.val_const c] with y f g d e
  have := (f _ p₁).1; have := (f _ q₁).1; have := (g _ p₂).1; have := (g _ q₂).1
  rw [← (C.val y).le_iff (by in_class) (by in_class)]
  simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, e, (f _ p₁).2, (f _ q₁).2, (g _ p₂).2, (g _ q₂).2]

private theorem half (d : Disjoint F.sites G.sites) (h : IsProfile ψ) (q₁ : IsProfile α₁) (q₂ : IsProfile α₂) (fits : Fits C.box ψ α₁ α₂)
    (p₂ : IsProfile φ₂) : G.Γ (F.K ψ) ⊓ F.K 0 ⊓ G.K φ₂ ≤ F.K α₁ ⊔ G.K (φ₂ + α₂) := by
  obtain ⟨y, i, z⟩ := ((le_iff F G (G.const_Γ (F.K ψ)) .zero p₂ q₁ (p₂.add q₂)).and
    (F.len_box h q₁ q₂ fits (by member) (by member) (by member) (peak_le (F.K ψ) G.width))).exists
  have := (G.excess_le_length (by member) (by member) (by member) (by member) (by member) (C.graph y φ₂) _).trans z
  rw [G.Γ_peak (F.K ψ), ← C.graph_add y p₂ q₂] at this
  exact i.2 (le_trans (by order) (excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right this G.width_pos).antisymm (by simp))))

theorem symm (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) : G.Γ (F.K ψ) = F.Γ (G.K (Z.adj ψ)) := by
  suffices k : ∀ {F G : Factor C} {ψ}, Disjoint F.sites G.sites → IsOpenProfile ψ → G.Γ (F.K ψ) ≤ F.Γ (G.K (Z.adj ψ)) from
    (k d h).antisymm (by simpa using k d.symm h.adj)
  refine fun {F G ψ} d h => excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (by simp))
  obtain ⟨η, hη, usc⟩ := F.excess_sections_upperSemicontinuous (G.K (Z.adj ψ)) hε
  obtain ⟨χ, e, w, near⟩ := G.exists_elementary h.adj hη
  obtain ⟨δ, hδ, fits⟩ := C.exists_fits (ψ := ψ) (by simpa using w.adj) h
  refine le_trans (excess_mono₃ ?_ le_rfl) (usc _ (by member) near)
  refine F.of_values (by member) (G.subbundle_K_of_elementary e) (by member) (by member) fun ε hε => ⟨δ, hδ, fun α t => ?_⟩
  rw [excess_eq_zero₂.2 (by simpa using half d h.profile t.1 w.1 (by simpa using fits 1 1 α t) .zero)]
  exact mul_nonneg hε.le (mass_nonneg t.1)

variable [C.Wide]

theorem triangle (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) (q₁ : IsProfile α₁) (q₂ : IsProfile α₂) (fits : Fits C.box ψ α₁ α₂)
    (p₁ : IsProfile φ₁) (p₂ : IsProfile φ₂) : G.Γ (F.K ψ) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α₁) ⊔ G.K (φ₂ + α₂) := by
  choose W wide dis using fun n : ℕ => C.exists_factor G.countable (n + mass α₁)
  obtain ⟨y, i, j⟩ := ((le_iff F G (G.const_Γ (F.K ψ)) p₁ p₂ (p₁.add q₁) (p₂.add q₂)).and
    (eventually_countable_forall.2 fun n => (W n).val_K.and (le_iff (W n) G (G.const_Γ ((W n).K ψ)) .zero p₂ q₁ (p₂.add q₂)))).exists
  obtain ⟨B, e⟩ : ∃ B, B = peak (G.K (Z.adj ψ) ⊓ G.van (C.graph y φ₂)) F.width := ⟨_, rfl⟩
  have r : C.Reg B := by rw [e]; member
  have b : Bdl B := by rw [e]; member
  have o : On G.sites B := by rw [e]; member
  have z : C.len (C.graph y α₁) B (G.van (C.graph y (φ₂ + α₂))) ≤ 0 := by
    refine ge_of_tendsto' ((tendsto_h1 (isSubbundlePair_bot b)).comp tendsto_natCast_atTop_atTop) fun n => ?_
    have d := dis n
    have k := (j n).2.1 (half d.symm h.profile q₁ q₂ fits p₂)
    rw [← ((j n).1 0 .zero).2, K_zero, PHom.map_top, inf_top_eq, symm d.symm h, ← (W n).Γ_eq (G.van (C.graph y φ₂)), ← Γ_inf] at k
    refine ((W n).length_le_excess r b (On.compl o d.symm) (by member) (by member) _).trans ?_
    rw [sup_comm, excess_eq_zero₂.2 (((W n).Γ_mono (e.trans_le (peak_le ..))).trans k), mul_zero, zero_add, C.degree_graph y q₁]
    exact h1_anti (isSubbundlePair_bot b) (by linarith [wide n])
  have := (F.excess_le_length r b (On.compl o d) (by member) (by member) (C.graph y φ₁) _).trans z
  rw [e, F.Γ_peak (G.K _ ⊓ G.van _), ← C.graph_add y p₁ q₁, Γ_inf, ← symm d h, F.Γ_eq (G.van _)] at this
  rw [i, inf_right_comm, sup_comm]
  exact excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right this F.width_pos).antisymm (by simp))

variable (C) in
theorem leading_shift (w : Within χ ψ) (h : IsOpenProfile ψ) : ∃ δ > 0, ∀ {F G : Factor C}, Disjoint F.sites G.sites → ∀ t {z α φ₁ φ₂}, Thin δ z α →
    IsProfile φ₁ → IsProfile φ₂ → G.Γ (F.K (Z.shift t ψ)) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α) ⊔ G.K (φ₂ + Z.shift z (Z.adj (Z.shift t χ))) :=
  (C.exists_fits w h).imp fun _ k => ⟨k.1, fun d t z α _ _ a => triangle d (h.shift t) a.1 ((w.1.shift t).adj.shift z) (k.2 t z α a)⟩

variable (C) in
theorem leading (w : Within χ ψ) (h : IsOpenProfile ψ) : ∃ δ > 0, ∀ {F G : Factor C}, Disjoint F.sites G.sites → ∀ {z α φ₁ φ₂}, Thin δ z α →
    IsProfile φ₁ → IsProfile φ₂ → G.Γ (F.K ψ) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α) ⊔ G.K (φ₂ + Z.shift z (Z.adj χ)) :=
  (leading_shift C w h).imp fun _ k => ⟨k.1, fun d _ _ _ _ a p q => by simpa only [shift_one] using k.2 d 1 a p q⟩

end GaussianFoundations.Rules.Factor
