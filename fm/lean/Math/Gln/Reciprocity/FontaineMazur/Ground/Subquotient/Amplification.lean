import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Span

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

structure Amplifier (E P : Bundle Λ) (r ε : ℝ) where
  sub : SupBotHom E.Sub P.Sub
  relVal_le : ∀ S T, relVal (sub S) (sub T) ≤ relVal S T / r
  le_val : ∀ S, min 1 (val S / r) - ε ≤ val (sub S)
  degGE : ∀ {S : E.Sub} {a}, S.DegGE a → (sub S).DegGE (a / r)
  lengthMod_le : ∀ {δ : Λ}, 0 ≤ δ → ∀ S T, lengthMod δ (sub S) (sub T) ≤ lengthMod δ S T / r + ε * size δ
  le_lengthMod' : ∀ {δ : Λ}, 0 ≤ δ → ∀ S T,
    lengthMod δ S T / r - (ε + max 0 (val (S ⊔ T) / r - 1)) * size δ ≤ lengthMod δ (sub S) (sub T)

theorem Ground.nonempty_amplifier (G : Ground Λ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Nonempty (Amplifier G.toBundle G.toBundle r ε) := by
  obtain ⟨W, le, ge, ⟨Θ⟩⟩ := G.exists_terms (inv_pos.2 hr).le (half_pos hε)
  have up {x} (h : 0 ≤ x) : W * x ≤ x / r := div_eq_inv_mul x r ▸ mul_le_mul_of_nonneg_right le h
  have down {x y} (h : 0 ≤ x) (h' : x ≤ y) : x / r - ε / 2 * y ≤ W * x := by rw [div_eq_inv_mul]; nlinarith
  have one (S : G.Sub) : val S ≤ 1 := (val_mono le_top).trans G.dim_eq.le
  have zero := CompleteMetricLattice.val_nonneg (L := G.Sub)
  refine ⟨⟨⟨Θ.sub, Θ.sub_sup⟩, Θ.sub_bot⟩, fun S T => (Θ.relVal_le S T).trans (up (relVal_nonneg ..)),
    fun S => le_trans ?_ (Θ.le_val S), fun {S a} h => ⟨(Θ.degGE_sub h).1, le_trans ?_ (Θ.degGE_sub h).2⟩,
    fun {δ} h S T => (Θ.lengthMod_le S T G.dim_eq h).trans ?_, fun {δ} h S T => le_trans ?_ (Θ.le_lengthMod S T h)⟩
  · have := down (zero S) (one S)
    simp only [min_def]; split_ifs <;> linarith
  · exact div_eq_inv_mul a r ▸ mul_le_mul_of_nonpos_right le (h.2.trans (Bundle.IsNeutral.deg_nonpos h.1))
  · linarith [up (lengthMod_nonneg δ S T), mul_nonneg hε.le (size_nonneg h)]
  · have := down (lengthMod_nonneg δ S T) ((lengthMod_le h S T).trans
      (mul_le_of_le_one_right (size_nonneg h) ((sub_le_self _ (zero _)).trans (one S))))
    linarith [mul_le_mul_of_nonneg_right (max_le_max_left 0 (sub_le_sub_right (up (zero (S ⊔ T))) 1)) (size_nonneg h)]

namespace Amplifier

variable {E P : Bundle Λ} {r ε : ℝ} (Θ : Amplifier E P r ε) {S T : E.Sub} {δ : Λ}

theorem val_le (S : E.Sub) : val (Θ.sub S) ≤ val S / r := by
  simpa [relVal] using Θ.relVal_le S ⊥

theorem dist_le (S T : E.Sub) : dist (Θ.sub S) (Θ.sub T) ≤ dist S T / r := by
  simpa only [dist_eq_relVal_add_relVal, add_div] using add_le_add (Θ.relVal_le S T) (Θ.relVal_le T S)

theorem le_val_of_le (h : val S ≤ r) : val S / r - ε ≤ val (Θ.sub S) := by
  simpa only [min_eq_right (div_le_one_of_le₀ h ((CompleteMetricLattice.val_nonneg _).trans h))] using Θ.le_val S

theorem le_relVal (h : val (S ⊔ T) ≤ r) : relVal S T / r - ε ≤ relVal (Θ.sub S) (Θ.sub T) := by
  rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, ← map_sup, sub_div]
  linarith [Θ.le_val_of_le h, Θ.val_le T]

theorem dist_inf_le (h : val (S ⊔ T) ≤ r) : dist (Θ.sub (S ⊓ T)) (Θ.sub S ⊓ Θ.sub T) ≤ ε := by
  have h₁ := Θ.le_relVal h
  have h₂ := Θ.relVal_le S (S ⊓ T)
  rw [relVal_of_ge (OrderHomClass.mono Θ.sub inf_le_left), relVal_of_ge inf_le_left] at h₂
  rw [dist_of_le ((OrderHomClass.mono Θ.sub).map_inf_le S T)]
  rw [relVal, relVal] at h₁
  linarith

theorem le_lengthMod (hδ : 0 ≤ δ) (h : val (S ⊔ T) ≤ r) :
    lengthMod δ S T / r - ε * size δ ≤ lengthMod δ (Θ.sub S) (Θ.sub T) := by
  simpa only [max_eq_left (sub_nonpos.2 (div_le_one_of_le₀ h ((CompleteMetricLattice.val_nonneg _).trans h))),
    add_zero] using Θ.le_lengthMod' hδ S T

end Amplifier

end FontaineMazurTheory
