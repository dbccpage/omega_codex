import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory.Local.Principle

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {E : Bundle Λ}

theorem relVal_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a b c : L) :
    relVal (a ⊔ b) c ≤ relVal a c + relVal b c := by
  have h := relVal_inf_add_relVal_sup_le a c b c
  rw [sup_idem] at h
  linarith [relVal_nonneg (a ⊓ b) (c ⊓ c)]

def covol (Y : E.Lat) (T : E.Sub) : ℝ := Y.vol T - val Y

theorem covol_sub_covol_anti {Y Z : E.Lat} (h : Z ≤ Y) {S T : E.Sub} (le : S ≤ T) :
    covol Z T - covol Y T ≤ covol Z S - covol Y S := by
  have := Lat.vol_sub_vol_mono h le
  unfold covol; linarith

theorem covol_anti {Y Z : E.Lat} (h : Z ≤ Y) (T : E.Sub) : covol Y T ≤ covol Z T := by
  have := covol_sub_covol_anti h (le_top (a := T))
  simpa [covol] using this

theorem covol_super (Y Z : E.Lat) (T : E.Sub) : covol Y T + covol Z T ≤ covol (Y ⊔ Z) T + covol (Y ⊓ Z) T := by
  have := Lat.vol_add_vol_le Y Z T
  have := val_sup_add_val_inf Y Z
  unfold covol; linarith

theorem covol_sub_covol {Y Z : E.Lat} (h : Z ≤ Y) (T : E.Sub) :
    covol Z T - covol Y T = val Y - val (T.cut Y Z) := by
  have := Lat.vol_sub_vol h T
  unfold covol; linarith

@[simp] theorem covol_o (T : E.Sub) : covol E.o T = 0 := by simp [covol]

@[simp] theorem covol_map {F : Bundle Λ} (e : Embedding E F) (Y : E.Lat) (T : E.Sub) :
    covol (e.lat Y) (e.sub T) = covol Y T := by simp [covol]

theorem covol_lat (Y Z : G.Lat) (S T : G.Sub) :
    covol (G.tensor.lat Y Z) (G.tensor.left S ⊔ G.tensor.right T) =
      (1 - val T) * covol Y S + (1 - val S) * covol Z T := by
  simp only [covol, Tensor.vol_sup, Tensor.val_lat, G.dim_eq]; ring

theorem covol_lat_right (Y Z : G.Lat) (T : G.Sub) :
    covol (G.tensor.lat Y Z) (G.tensor.right T) = covol Z T - (1 - val T) * val Y := by
  simp only [covol, Tensor.vol_right, Tensor.val_lat, G.dim_eq]; ring

theorem covol_cut {N Y : G.Lat} (le : N ≤ G.tensor.lat G.o Y) (X T : G.Sub) :
    covol ((G.tensor.left X).cut (G.tensor.lat G.o Y) N) (G.tensor.right T) =
      covol N (G.tensor.left X ⊔ G.tensor.right T) + val X * covol Y T := by
  have h₁ := covol_sub_covol ((G.tensor.left X).cut_le le) (G.tensor.right T)
  have h₂ := covol_sub_covol le (G.tensor.left X ⊔ G.tensor.right T)
  rw [G.tensor.cut_sup, sup_comm ((G.tensor.left X).cut _ _), Sub.cut_sup, sup_of_le_right (Sub.le_cut ..),
    covol_lat, covol_o] at h₂
  rw [covol_lat_right, G.val_o] at h₁
  linarith

theorem val_le_one (X : G.Sub) : val X ≤ 1 := (val_mono le_top).trans G.dim_eq.le

@[simp] theorem val_top_eq_one : val (⊤ : G.Sub) = 1 := G.dim_eq

variable (G) in
structure IsLength (κ : ℝ) (φ : G.Lat → ℝ) : Prop where
  nonneg : 0 ≤ κ
  lipschitz : ∀ M N, φ M ≤ φ N + κ * relVal N M
  super : ∀ M N, φ M + φ N ≤ φ (M ⊔ N) + φ (M ⊓ N)
  zero : φ G.o = 0
  cut : ∀ (X : G.Sub) {Y Y' : G.Lat}, Y' ≤ Y →
    φ ((G.tensor.left X).cut (G.tensor.lat G.o Y) (G.tensor.lat G.o Y')) =
      val X * φ (G.tensor.lat G.o Y) + (1 - val X) * φ (G.tensor.lat G.o Y')

theorem isLength_covol (T : G.Sub) : IsLength G 1 (covol · (G.tensor.right T)) where
  nonneg := zero_le_one
  lipschitz M N := by
    have h₁ := covol_anti (le_sup_left : N ≤ N ⊔ M) (G.tensor.right T)
    have h₂ := Lat.vol_mono (le_sup_right : M ≤ N ⊔ M) (G.tensor.right T)
    rw [relVal_eq_val_sup_sub]
    unfold covol at *; linarith
  super _ _ := covol_super ..
  zero := covol_o _
  cut X Y Y' le := by
    rw [covol_cut (G.tensor.lat_mono le_rfl le), covol_lat, covol_lat_right, covol_lat_right]
    simp; ring

namespace IsLength

variable {κ : ℝ} {φ : G.Lat → ℝ} (h : IsLength G κ φ) {Δ : Λ} {M N Y : G.Lat}
include h

theorem anti (le : M ≤ N) : φ N ≤ φ M := by
  simpa [relVal_eq_zero_iff.2 le] using h.lipschitz N M

theorem nonneg_of_le (le : M ≤ G.o) : 0 ≤ φ M := h.zero ▸ h.anti le

theorem le_size (hΔ : 0 ≤ Δ) (le : -Δ +ᵥ G.o ≤ M) : φ M ≤ κ * size Δ := by
  have := h.lipschitz (-Δ +ᵥ G.o) G.o
  rw [h.zero, relVal_of_ge (Lat.neg_vadd_le hΔ _)] at this
  exact (h.anti le).trans (by simpa using this)

theorem red_sup (hY : Y ∈ Icc (-Δ +ᵥ G.o) G.o) (X : G.Sub) :
    φ ((G.tensor.left X).red Δ ⊔ G.tensor.lat G.o Y) = (1 - val X) * φ (G.tensor.lat G.o Y) := by
  have := h.cut X hY.2
  rw [Sub.red, Sub.cut_sup, sup_of_le_right (G.tensor.o_lat_mem hY).1]
  simpa [h.zero] using this

theorem red_inf (hY : Y ∈ Icc (-Δ +ᵥ G.o) G.o) (X : G.Sub) :
    φ ((G.tensor.left X).red Δ ⊓ G.tensor.lat G.o Y) =
      val X * φ (G.tensor.lat G.o Y) + φ ((G.tensor.left X).red Δ) := by
  have h₁ := h.cut X hY.1
  have h₂ := h.cut X (hY.1.trans hY.2)
  simp only [Tensor.lat_vadd, Tensor.lat_o, h.zero] at h₁ h₂
  rw [Sub.red, Sub.cut_inf _ _ (G.tensor.o_lat_mem hY).1, inf_of_le_right (G.tensor.o_lat_mem hY).2, h₁, h₂]
  ring

theorem target_step (hY : Y ∈ Icc (-Δ +ᵥ G.o) G.o) {X X' : G.Sub} (le : X' ≤ X) (M : G.Lat) :
    φ (M ⊔ (G.tensor.left X').red Δ) ≤ φ (M ⊔ (G.tensor.left X).red Δ) +
      ((val X - val X') * φ (G.tensor.lat G.o Y) +
        κ * relVal ((G.tensor.left X).red Δ ⊓ G.tensor.lat G.o Y) (M ⊔ (G.tensor.left X').red Δ)) := by
  have e₁ := h.red_sup hY X'
  have e₂ := h.red_inf hY X
  have kk := Sub.red_mono (OrderHomClass.mono G.tensor.left le) Δ
  generalize (G.tensor.left X).red Δ = k, (G.tensor.left X').red Δ = k', G.tensor.lat G.o Y = y at *
  have h₁ := h.lipschitz (M ⊔ k') (k ⊓ y ⊔ (M ⊔ k'))
  rw [relVal_sup_eq_of_le le_rfl] at h₁
  have h₂ := h.super (k ⊓ y ⊔ (M ⊔ k')) k
  have h₃ := h.anti (show M ⊔ k ≤ k ⊓ y ⊔ (M ⊔ k') ⊔ k by order)
  have h₄ := h.anti (show k' ⊔ k ⊓ y ≤ (k ⊓ y ⊔ (M ⊔ k')) ⊓ k by order)
  have h₅ := h.super (k' ⊔ k ⊓ y) y
  have h₆ := h.anti (show k' ⊔ y ≤ k' ⊔ k ⊓ y ⊔ y by order)
  have h₇ := h.anti (show k ⊓ y ≤ (k' ⊔ k ⊓ y) ⊓ y by order)
  linarith

theorem target (hΔ : 0 ≤ Δ) {X : ℕ → G.Sub} {Y : ℕ → G.Lat} (first : X 0 = ⊤) {n : ℕ}
    (le : ∀ j < n, X (j + 1) ≤ X j) (hY : ∀ j < n, Y j ∈ Icc (-Δ +ᵥ G.o) G.o) (M : G.Lat) :
    φ (M ⊔ (G.tensor.left (X n)).red Δ) ≤ ∑ j ∈ Finset.range n,
      ((val (X j) - val (X (j + 1))) * φ (G.tensor.lat G.o (Y j)) + κ * relVal
        ((G.tensor.left (X j)).red Δ ⊓ G.tensor.lat G.o (Y j)) (M ⊔ (G.tensor.left (X (j + 1))).red Δ)) := by
  induction n with
  | zero => simpa [first, Sub.red_top hΔ, h.zero] using h.anti (le_sup_right : G.o ≤ M ⊔ G.o)
  | succ n ih =>
    have := ih (fun j _ => le j (by omega)) fun j _ => hY j (by omega)
    have := h.target_step (hY n (by omega)) (le n (by omega)) M
    rw [Finset.sum_range_succ]; linarith

theorem source_step (hΔ : 0 ≤ Δ) (hY : Y ∈ Icc (-Δ +ᵥ G.o) G.o) (X : G.Sub) {X' : G.Sub}
    (le : M ≤ (G.tensor.left X').red Δ ⊔ G.tensor.lat G.o Y) :
    φ (M ⊔ (G.tensor.left X).red Δ) + ((val X - val (X ⊓ X')) * φ (G.tensor.lat G.o Y) - κ * contact Δ X X') ≤
      φ (M ⊔ (G.tensor.left (X ⊓ X')).red Δ) := by
  have e₁ := h.red_sup hY X'
  have e₂ := h.red_sup hY (X ⊔ X')
  have c := relVal_red_sup hΔ (G.tensor.left X) (G.tensor.left X')
  have i := Sub.le_red_inf_red Δ (G.tensor.left X) (G.tensor.left X')
  rw [Tensor.contact_left, G.dim_eq, one_mul, ← map_sup] at c
  rw [← map_inf] at i
  rw [show val (X ⊔ X') = val X + val X' - val (X ⊓ X') by linarith [val_sup_add_val_inf X X']] at e₂
  generalize (G.tensor.left X).red Δ = k, (G.tensor.left X').red Δ = k', G.tensor.lat G.o Y = y,
    (G.tensor.left (X ⊔ X')).red Δ = s, (G.tensor.left (X ⊓ X')).red Δ = m at *
  have h₁ := h.super (M ⊔ k) (k' ⊔ y)
  have h₂ := h.anti (show M ⊔ m ≤ (M ⊔ k) ⊓ (k' ⊔ y) by order)
  have h₃ := h.anti (show k ⊔ k' ⊔ y ≤ M ⊔ k ⊔ (k' ⊔ y) by order)
  have h₄ := h.lipschitz (k ⊔ k' ⊔ y) (s ⊔ y)
  have h₅ := mul_le_mul_of_nonneg_left ((relVal_sup_sup_le s (k ⊔ k') y).trans c.le) h.nonneg
  linarith

theorem source (hΔ : 0 ≤ Δ) (hM : M ≤ G.o) {X Z : ℕ → G.Sub} {Y : ℕ → G.Lat} {n : ℕ}
    (next : ∀ l < n, X (l + 1) = X l ⊓ Z l) (hY : ∀ l < n, Y l ∈ Icc (-Δ +ᵥ G.o) G.o)
    (le : ∀ l < n, M ≤ (G.tensor.left (Z l)).red Δ ⊔ G.tensor.lat G.o (Y l)) :
    ∑ l ∈ Finset.range n,
      ((val (X l) - val (X (l + 1))) * φ (G.tensor.lat G.o (Y l)) - κ * contact Δ (X l) (Z l)) ≤
      φ (M ⊔ (G.tensor.left (X n)).red Δ) := by
  induction n with
  | zero => simpa using h.nonneg_of_le (sup_le hM (Sub.red_le_o hΔ _))
  | succ n ih =>
    have := ih (fun j _ => next j (by omega)) (fun j _ => hY j (by omega)) fun j _ => le j (by omega)
    have := h.source_step hΔ (hY n (by omega)) (X n) (le n (by omega))
    rw [Finset.sum_range_succ, next n (by omega)]; linarith

end IsLength

end FontaineMazurTheory.Local.Principle
