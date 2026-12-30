import Gln.Reciprocity.FontaineMazur.Extension.Position

open MetricLattice

namespace FontaineMazurTheory.Ground

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {ι : Type*} [Countable ι] {s : Set ι} {Y Z : G.Lat} {α β δ : Λ} {a η : ℝ}

theorem LatOn.val_inf_eq_tensor (hY : G.LatOn s Y) (hZ : G.LatOn sᶜ Z) :
    val (Y ⊓ Z) = val (G.tensor.lat Z G.o ⊓ G.tensor.lat G.o Y) := by
  have hY' : G.LatOn sᶜᶜ Y := by rwa [compl_compl]
  conv_lhs => rw [inf_comm, ← hZ.left, ← hY'.right]
  simp only [split, tensorOn, Tensor.map_lat, ← map_inf, Embedding.val_lat]

variable [G.SplitPlaces]

theorem LatOn.exists_position (hZ : G.LatOn sᶜ Z) (ge : α +ᵥ G.o ≤ Z) (le : Z ≤ β +ᵥ G.o) :
    ∃ q : ℝ → Λ, Antitone q ∧ (∀ θ, α ≤ q θ ∧ q θ ≤ β) ∧
      ∀ Y, G.LatOn s Y → val (Y ⊓ Z) = ∫ θ in (0 : ℝ)..1, val (Y ⊓ (q θ +ᵥ G.o)) :=
  (Ground.exists_position ge le).imp fun _ h => ⟨h.1, h.2.1, fun Y hY => by
    rw [hY.val_inf_eq_tensor hZ, h.2.2]; simp only [inf_comm]⟩

theorem LatOn.sum_le_of_forall_vadd {κ : Type*} {u : Finset κ} {c : κ → ℝ} {Y : κ → G.Lat}
    (hY : ∀ k ∈ u, G.LatOn s (Y k)) (hZ : G.LatOn sᶜ Z) (ge : α +ᵥ G.o ≤ Z) (le : Z ≤ β +ᵥ G.o)
    (h : ∀ q, α ≤ q → q ≤ β → ∑ k ∈ u, c k * val (Y k ⊓ (q +ᵥ G.o)) ≤ a * size q + η) :
    ∑ k ∈ u, c k * val (Y k ⊓ Z) ≤ a * val Z + η := by
  obtain ⟨q, h₁, h₂, bound⟩ := exists_vadd_sum_le ge le u (-a) c Y
  simp only [inf_comm (q +ᵥ G.o)] at bound
  rw [Finset.sum_congr rfl fun k hk => by rw [(hY k hk).val_inf_eq_tensor hZ]]
  linarith [h q h₁ h₂]

variable (hY : G.LatOn s Y) (hZ : G.LatOn sᶜ Z) (Yge : -δ +ᵥ G.o ≤ Y) (Zge : -δ +ᵥ G.o ≤ Z) (Zle : Z ≤ G.o)
include hZ Zge Zle

include hY Yge in
theorem LatOn.mul_relVal_inf_le (c : ℝ)
    (h : ∀ δ', 0 ≤ δ' → δ' ≤ δ → c * relVal (Y ⊓ ((δ' - δ) +ᵥ G.o)) (-δ +ᵥ G.o) ≤ a * size δ' + η) :
    c * relVal (Y ⊓ Z) (-δ +ᵥ G.o) ≤ a * relVal Z (-δ +ᵥ G.o) + η := by
  have length {X : G.Lat} (h : -δ +ᵥ G.o ≤ X) : relVal X (-δ +ᵥ G.o) = val X + size δ := by
    simp [relVal_of_ge h]
  have := sum_le_of_forall_vadd (u := {()}) (c := fun _ => c) (a := a) (η := η + (a - c) * size δ) (β := 0)
    (fun _ _ => hY) hZ Zge (by simpa using Zle) fun q h₁ h₂ => by
      have := h (q + δ) (neg_le_iff_add_nonneg.1 h₁) (by simpa using h₂)
      rw [add_sub_cancel_right, length (le_inf Yge (Lat.vadd_le_vadd h₁ le_rfl)), size_add] at this
      rw [Finset.sum_singleton]; linarith
  rw [Finset.sum_singleton] at this
  rw [length (le_inf Yge Zge), length Zge]; linarith

include hY Yge in
theorem LatOn.relVal_inf_le
    (h : ∀ δ', 0 ≤ δ' → δ' ≤ δ → relVal (Y ⊓ ((δ' - δ) +ᵥ G.o)) (-δ +ᵥ G.o) ≤ a * size δ' + η) :
    relVal (Y ⊓ Z) (-δ +ᵥ G.o) ≤ a * relVal Z (-δ +ᵥ G.o) + η := by
  simpa only [one_mul] using hY.mul_relVal_inf_le hZ Yge Zge Zle 1 (by simpa only [one_mul] using h)

include hY Yge in
theorem LatOn.le_relVal_inf (Yle : Y ≤ G.o) (h : ∀ δ', 0 ≤ δ' → δ' ≤ δ → a * size δ' - η ≤ relVal Y (-δ' +ᵥ G.o)) :
    a * relVal Z (-δ +ᵥ G.o) - η ≤ relVal (Y ⊓ Z) (-δ +ᵥ G.o) := by
  have := hY.mul_relVal_inf_le hZ Yge Zge Zle (a := -a) (η := η) (-1) fun δ' h₁ h₂ => by
    have : relVal Y (-δ' +ᵥ G.o) ≤ relVal (Y ⊓ ((δ' - δ) +ᵥ G.o)) (-δ +ᵥ G.o) := by
      rw [← Lat.relVal_vadd (δ' - δ), vadd_vadd, show δ' - δ + -δ' = -δ by abel]
      exact relVal_mono (le_inf (by simpa using Y.neg_vadd_le (sub_nonneg.2 h₂)) (Lat.vadd_le_vadd le_rfl Yle)) le_rfl
    linarith [h δ' h₁ h₂]
  linarith

theorem IsSupportedOnFactors.relVal_red_inf_red_inf_le {S T : G.Sub} (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors s T)
    (h : ∀ δ', 0 ≤ δ' → δ' ≤ δ → size δ' * val S - lengthMod δ' S T ≤ a * size δ' + η) :
    relVal (S.red δ ⊓ T.red δ ⊓ Z) (-δ +ᵥ G.o) ≤ a * relVal Z (-δ +ᵥ G.o) + η := by
  refine ((hS.red δ).inf (hT.red δ)).relVal_inf_le hZ (le_inf (S.le_red δ) (T.le_red δ)) Zge Zle
    fun δ' h₁ h₂ => le_trans ?_ (h δ' h₁ h₂)
  have ray (X : G.Sub) : X.red δ ⊓ ((δ' - δ) +ᵥ G.o) = (δ' - δ) +ᵥ X.red δ' := by
    simpa using X.red_add_inf_vadd (sub_nonneg.2 h₂) h₁
  rw [inf_inf_distrib_right, ray, ray, ← Lat.vadd_inf, show -δ = δ' - δ + -δ' by abel, add_vadd, Lat.relVal_vadd,
    relVal_of_ge (le_inf (S.le_red δ') (T.le_red δ')), lengthMod, relVal, Sub.val_red h₁]
  simp only [Lat.val_vadd, val_o, G.dim_eq, size_neg]
  linarith

end FontaineMazurTheory.Ground
