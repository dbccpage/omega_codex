import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.FlagFiltration

noncomputable section

open MetricLattice Finset

namespace FontaineMazurTheory.Local.Principle

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {Γ Δ : Λ}

theorem relVal_le_thin (hΓ : 0 ≤ Γ) (le : Γ ≤ Δ) {X X' I V : G.Sub} (span : I ⊔ X' = X) (Y : G.Sub) {M : G.Lat}
    (hV : V.red Δ ≤ M) (hI : (G.tensor.left I).red Δ ≤ M) :
    relVal ((G.tensor.left X).red Δ ⊓ G.tensor.lat G.o (Y.red Γ)) (M ⊔ (G.tensor.left X').red Δ) ≤
      shortfall G Γ X X' Y (V ⊓ G.tensor.left X) + (contact Δ I X' - contact Γ I X') := by
  have c₁ := contact_eq_sup (hΓ.trans le) (G.tensor.left I) (G.tensor.left X')
  have c₂ := contact_eq_sup hΓ (G.tensor.left I) (G.tensor.left X')
  have inside := Sub.red_sup_red_le Δ (G.tensor.left I) (G.tensor.left X')
  have v₁ := (Sub.red_mono (inf_le_left (b := G.tensor.left X)) Δ).trans hV
  have v₂ := Sub.red_mono (inf_le_right : V ⊓ G.tensor.left X ≤ _) Δ
  rw [← map_sup, span] at c₁ c₂ inside
  rw [Tensor.contact_left, G.dim_eq, one_mul] at c₁ c₂
  rw [shortfall, G.tensor.red_inf hΓ, Tensor.red_right, c₁, c₂]
  generalize G.tensor.lat G.o (Y.red Γ) = y
  simp only [← Sub.red_sup_vadd le, ← sup_sup_distrib_right]
  generalize (G.tensor.left X).red Δ = k, (G.tensor.left X').red Δ = k', (G.tensor.left I).red Δ = i,
    (V ⊓ G.tensor.left X).red Δ = v, -Γ +ᵥ G.o = z at *
  refine (relVal_triangle _ ((v ⊔ k' ⊔ z) ⊓ k) _).trans (add_le_add ?_ ?_)
  · rw [relVal_inf_eq_of_le inf_le_left]
    exact relVal_mono (inf_le_inf_right _ le_sup_left) le_rfl
  rw [sup_inf_assoc_of_le _ (sup_le v₂ (le_sup_right.trans inside)), sup_comm, relVal_sup_eq_of_le (sup_le_sup_right v₁ _)]
  refine (relVal_mono le_rfl (sup_le_sup_right hI k')).trans ?_
  rw [relVal, inf_assoc, inf_of_le_right inside, inf_comm z, inf_comm z]
  linarith [val_sup_add_val_inf k z, val_sup_add_val_inf (i ⊔ k') z]

theorem covol_le_sum (hΔ : 0 ≤ Δ) {X : ℕ → G.Sub} {E : G.Sub} {Γ : ℕ → Λ} {n : ℕ} (first : X 0 = ⊤)
    (anti : ∀ j < n, X (j + 1) ≤ X j) (span : ∀ j < n, E ⊔ X (j + 1) = ⊤) (hΓ : ∀ j < n, Γ j ∈ Set.Icc 0 Δ) (Y : ℕ → G.Sub)
    (V T : G.Sub) :
    covol (V.red Δ ⊔ (G.tensor.left E).red Δ ⊔ (G.tensor.left (X n)).red Δ) (G.tensor.right T) ≤ ∑ j ∈ range n,
      ((val (X j) - val (X (j + 1))) * covol ((Y j).red (Γ j)) T +
        shortfall G (Γ j) (X j) (X (j + 1)) (Y j) (V ⊓ G.tensor.left (X j)) +
        (contact Δ (X j ⊓ E) (X (j + 1)) - contact (Γ j) (X j ⊓ E) (X (j + 1)))) := by
  refine ((isLength_covol T).target hΔ (Y := fun j => (Y j).red (Γ j)) first anti
    (fun j hj => ⟨(Sub.le_red Δ _).trans (Sub.red_anti (hΓ j hj).2 _), Sub.red_le_o (hΓ j hj).1 _⟩) _).trans
    (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hj
  rw [covol_lat_right, G.val_o, mul_zero, sub_zero, one_mul, add_assoc]
  exact add_le_add le_rfl (relVal_le_thin (hΓ j hj).1 (hΓ j hj).2
    (by rw [inf_sup_assoc_of_le _ (anti j hj), span j hj, inf_top_eq]) _ le_sup_left
    (le_sup_of_le_right (Sub.red_mono (OrderHomClass.mono _ inf_le_right) _)))

theorem covol_anti_test {Y : G.Lat} (h : Y ≤ G.o) {S T : G.Sub} (le : S ≤ T) : covol Y T ≤ covol Y S := by
  simpa using covol_sub_covol_anti h le

theorem one_sub_val_sup (X Y : G.Sub) : 1 - val (G.tensor.left X ⊔ G.tensor.right Y) = (1 - val X) * (1 - val Y) := by
  have := val_sup_add_val_inf (G.tensor.left X) (G.tensor.right Y)
  simp only [Tensor.val_right, Tensor.val_left, Tensor.val_inf, G.dim_eq] at this
  linarith

variable {E Z Y : ℕ → G.Sub} {n : ℕ} {V : G.Sub}

theorem sum_le_covol (hΔ : 0 ≤ Δ) (next : ∀ l < n, E (l + 1) = E l ⊓ Z l)
    (values : ∀ l < n, V ≤ G.tensor.left (Z l) ⊔ G.tensor.right (Y l)) (T : G.Sub) :
    size Δ * ∑ l ∈ range n, (val (E l) - val (E (l + 1))) * (1 - val (T ⊔ Y l)) ≤
      covol (V.red Δ ⊔ (G.tensor.left (E n)).red Δ) (G.tensor.right T) := by
  suffices ∃ U, V ≤ U ∧ G.tensor.left (E n) ≤ U ∧ G.tensor.right T ≤ U ∧
      ∑ l ∈ range n, (val (E l) - val (E (l + 1))) * (1 - val (T ⊔ Y l)) ≤ 1 - val U by
    obtain ⟨U, hV, hE, hT, le⟩ := this
    refine le_trans ?_ ((covol_anti_test (U.red_le_o hΔ) hT).trans (covol_anti (sup_le (Sub.red_mono hV Δ) (Sub.red_mono hE Δ)) _))
    rw [covol, Sub.red_vol hΔ, lengthMod_self, Sub.val_red hΔ, G.dim_eq]
    linarith [mul_le_mul_of_nonneg_left le (size_nonneg hΔ)]
  induction n with
  | zero => exact ⟨⊤, le_top, le_top, le_top, by simp⟩
  | succ n ih =>
    obtain ⟨U, hV, hE, hT, le⟩ := ih (fun l _ => next l (by omega)) fun l _ => values l (by omega)
    have v := values n (by omega)
    rw [sum_range_succ, next n (by omega)]
    refine ⟨U ⊓ (G.tensor.left (Z n) ⊔ G.tensor.right (T ⊔ Y n)), ?_, ?_, ?_, ?_⟩
    iterate 3 (simp only [map_sup, map_inf]; order)
    have h₁ := val_mono (show G.tensor.left (E n ⊔ Z n) ⊔ G.tensor.right (T ⊔ Y n) ≤
      U ⊔ (G.tensor.left (Z n) ⊔ G.tensor.right (T ⊔ Y n)) by rw [map_sup]; order)
    have h₂ := one_sub_val_sup (E n ⊔ Z n) (T ⊔ Y n)
    rw [eq_sub_of_add_eq (val_sup_add_val_inf (E n) (Z n))] at h₂
    linarith [val_sup_add_val_inf U (G.tensor.left (Z n) ⊔ G.tensor.right (T ⊔ Y n)), one_sub_val_sup (Z n) (T ⊔ Y n)]

theorem sum_contact_le_covol (hΔ : 0 ≤ Δ) (next : ∀ l < n, E (l + 1) = E l ⊓ Z l) (span : ∀ l < n, E l ⊔ Z l = ⊤)
    (values : ∀ l < n, V ≤ G.tensor.left (Z l) ⊔ G.tensor.right (Y l)) (X T : G.Sub) :
    ∑ l ∈ range n, (contact Δ X (Z l) * (1 - val (T ⊔ Y l)) - contact Δ (E l) (Z l)) ≤
      covol (V.red Δ ⊔ (G.tensor.left (E n)).red Δ ⊔ (G.tensor.left X).red Δ) (G.tensor.right T) := by
  have h := isLength_covol T
  induction n with
  | zero => exact h.nonneg_of_le (by simp [Sub.red_le_o hΔ])
  | succ n ih =>
    replace ih := ih (fun l _ => next l (by omega)) (fun l _ => span l (by omega)) fun l _ => values l (by omega)
    set N := (G.tensor.right (T ⊔ Y n)).cut G.o (G.tensor.lat (X.red Δ ⊔ (Z n).red Δ) G.o) with hN
    have eq : N = (G.tensor.right (T ⊔ Y n)).red Δ ⊔ ((G.tensor.left X).red Δ ⊔ (G.tensor.left (Z n)).red Δ) := by
      rw [hN, Tensor.sup_lat, ← Tensor.red_left, ← Tensor.red_left]
      exact ((Sub.cut_sup ..).trans (congrArg _ (sup_of_le_right (le_sup_of_le_left (Sub.le_red ..))))).symm
    have piece : contact Δ X (Z n) * (1 - val (T ⊔ Y n)) ≤ covol N (G.tensor.right T) := by
      refine le_trans ?_ (covol_anti_test (by simp [eq, Sub.red_le_o hΔ]) (OrderHomClass.mono G.tensor.right (le_sup_left (b := Y n))))
      have e := covol_lat_right (X.red Δ ⊔ (Z n).red Δ) G.o (T ⊔ Y n)
      have le := (val_mono ((X ⊔ Z n).red_le_o hΔ)).trans G.val_o.le
      rw [covol_o, covol] at e
      rw [covol, hN, Sub.cut_vol_of_ge le_rfl, Sub.val_cut, contact_eq_sup hΔ]
      nlinarith [val_le_one (T ⊔ Y n)]
    have v := Sub.red_mono ((values n (by omega)).trans (sup_le_sup_left
      (OrderHomClass.mono G.tensor.right (le_sup_right (a := T))) _)) Δ
    have c := relVal_red_sup hΔ (G.tensor.left (E n)) (G.tensor.left (Z n))
    have i := Sub.le_red_inf_red Δ (G.tensor.left (E n)) (G.tensor.left (Z n))
    rw [G.tensor.red_sup hΔ] at v
    rw [Tensor.contact_left, G.dim_eq, one_mul, ← map_sup, span n (by omega), map_top, Sub.red_top hΔ] at c
    rw [← map_inf, ← next n (by omega)] at i
    rw [sum_range_succ]
    clear hN
    clear_value N
    generalize (G.tensor.left (E n)).red Δ = k, (G.tensor.left (Z n)).red Δ = k', (G.tensor.left X).red Δ = x,
      (G.tensor.left (E (n + 1))).red Δ = m, V.red Δ = w at *
    have h₁ := h.super (w ⊔ k ⊔ x) N
    have h₂ := h.anti (show w ⊔ m ⊔ x ≤ (w ⊔ k ⊔ x) ⊓ N by order)
    have h₃ := h.anti (show k ⊔ k' ≤ w ⊔ k ⊔ x ⊔ N by order)
    have h₄ := h.lipschitz (k ⊔ k') G.o
    rw [covol_o] at h₄
    linarith

end FontaineMazurTheory.Local.Principle
