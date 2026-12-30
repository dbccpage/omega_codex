import Gln.Reciprocity.FontaineMazur.JetTransfer.Defs

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

namespace Plane

open Bundle

variable {δ η : Λ} {Y Z X X' U U' : G.Sub}

theorem size_mul_cod (pos : 0 < δ) (Y Z : G.Sub) : size δ * cod δ Y Z = -val (Y.red δ ⊔ Z.red δ) := by
  rw [cod, mul_add, mul_div_cancel₀ _ (size_pos pos).ne', contact_eq_sup pos.le, Sub.val_red pos.le, G.dim_eq]
  ring

theorem cod_smul_le (pos : 0 < δ) {t : ℝ} (le : 1 ≤ t) (Y Z : G.Sub) : cod (t • δ) Y Z ≤ cod δ Y Z := by
  have := size_pos pos
  grw [cod, cod, size_smul, contact_smul_le pos.le le, mul_div_mul_left _ _ (by positivity)]

def cokernel (δ : Λ) (Y Z X : G.Sub) : ℝ := -val (Y.red δ ⊔ Z.red δ ⊔ X.red δ)

theorem val_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] {b c : L} (a : L) (le : b ≤ c) :
    val (a ⊔ c) ≤ val c + relVal a b := by
  linarith [relVal_eq_val_sup_sub a c, relVal_mono (le_refl a) le]

theorem cokernel_add_le (hδ : 0 ≤ δ) (hη : 0 ≤ η) (le : X' ≤ U) (hU : U ≤ X) (hU' : U' ≤ X) :
    cokernel δ Y Z X + size η * (1 - val (U ⊔ U') - relVal Y U - relVal Z U') + contact η U U' ≤
      cokernel (η + δ) Y Z X' := by
  have zero {δ} {S : G.Sub} {M : G.Lat} (le : S.red δ ≤ M) (below : M ≤ G.o) : M.vol S = 0 := by
    linarith [S.relVal_red_lat ((S.le_red δ).trans le) below, relVal_eq_zero_iff.2 le]
  unfold cokernel
  set M := Y.red δ ⊔ Z.red δ ⊔ X.red δ
  have hM : M ≤ G.o := by simp [M, Sub.red_le_o hδ]
  rw [contact_eq_sup hη, Sub.val_red hη]
  set N := U.red η ⊔ U'.red η
  have hN : N ≤ G.o := by simp [N, Sub.red_le_o hη]
  have hN' : -η +ᵥ G.o ≤ N := le_sup_of_le_left (U.le_red η)
  have MN : -η +ᵥ M ≤ N := hN'.trans' (by gcongr)
  set K := X.cut N (-η +ᵥ M)
  have below : K ≤ G.o := (X.cut_le MN).trans hN
  have above : -(η + δ) +ᵥ G.o ≤ K := (X.le_cut ..).trans' <| by
    rw [neg_add, add_vadd]
    gcongr
    exact le_sup_of_le_right (X.le_red δ)
  have key {S U : G.Sub} (hS : S.red δ ≤ M) (hU : U ≤ X) (hU' : U.red η ≤ N) :
      relVal (S.red (η + δ)) K ≤ size η * relVal S U := by
    have := Lat.vol_sub_vol_mono (X.le_cut N (-η +ᵥ M)) (inf_le_left : S ⊓ U ≤ S)
    rw [Sub.cut_vol_of_le (inf_le_right.trans hU) MN, zero ((Sub.red_mono inf_le_right η).trans hU') hN, Lat.vadd_vol,
      Lat.vadd_vol, zero hS hM, zero ((Sub.red_mono inf_le_left δ).trans hS) hM, size_neg] at this
    rw [S.relVal_red_lat above below, relVal]
    linarith
  have h1 := key (S := Y) (le_sup_of_le_left le_sup_left) hU le_sup_left
  have h2 := key (S := Z) (le_sup_of_le_left le_sup_right) hU' le_sup_right
  have h3 := key (S := X') (le_sup_of_le_right (Sub.red_mono (le.trans hU) δ)) hU le_sup_left
  rw [relVal_eq_zero_iff.2 le, mul_zero, relVal_nonpos_iff] at h3
  have h4 := X.val_cut N (-η +ᵥ M)
  have h5 := X.relVal_red_lat hN' hN
  rw [inf_eq_right.2 MN, Lat.vadd_vol, zero (S := X) le_sup_right hM, Lat.val_vadd, size_neg, G.dim_eq] at h4
  rw [relVal_of_ge (sup_le (Sub.red_mono hU η) (Sub.red_mono hU' η)), Sub.val_red hη, G.dim_eq] at h5
  have h6 := val_mono (sup_le_sup_left (sup_le_sup_left h3 (Z.red (η + δ))) (Y.red (η + δ)))
  rw [sup_assoc, G.dim_eq]
  linarith [val_sup_le_add (Y.red (η + δ)) (le_sup_right : K ≤ Z.red (η + δ) ⊔ K), val_sup_le_add (Z.red (η + δ)) (le_refl K)]

theorem le_cokernel (pos : 0 < δ) {J : ℕ → G.Sub} (anti : Antitone J) {H A B : G.Sub} (half : val A = 1 / 2) {u ε : ℝ} {N : ℕ}
    (dim : ∀ k ≤ N, val (J k) = 1 - k * u)
    (inside : ∀ k < N, relVal H (G.tensor.left (J (k + 1)) ⊔ G.tensor.left (J k) ⊓ G.tensor.right B) ≤ u * (k / 2 + ε)) :
    N * size δ * u * (cod δ B A - ε) ≤ cokernel (N • δ) H (G.tensor.right A) (G.tensor.left (J N)) := by
  induction N with
  | zero => simp [cokernel]
  | succ N ih =>
    replace ih := ih (fun k h => dim k (by omega)) fun k h => inside k (by omega)
    have le := G.tensor.left_mono (anti N.le_succ)
    have step := cokernel_add_le (Y := H) (Z := G.tensor.right A) (nsmul_nonneg pos.le N) pos.le le_sup_left
      (sup_le le (inf_le_left (b := G.tensor.right B))) (sup_le le (inf_le_left (b := G.tensor.right A)))
    have const : relVal (G.tensor.right A) (G.tensor.left (J (N + 1)) ⊔ G.tensor.left (J N) ⊓ G.tensor.right A) ≤ N * u / 2 := by
      refine (relVal_mono le_rfl le_sup_right).trans_eq ?_
      rw [relVal_of_ge inf_le_right]
      simp [half, dim N]
      ring
    rw [← G.tensor.left_sup_left_inf_right_sup, G.tensor.val_subquotientTensor, G.tensor.contact_subquotientTensor pos.le (anti N.le_succ), relVal_of_ge (anti N.le_succ),
      dim _ le_rfl, dim N N.le_succ, ← succ_nsmul', G.dim_eq] at step
    have hs := size_pos pos
    have eq : size δ * cod δ B A = size δ * (1 - val (B ⊔ A)) + contact δ B A := by rw [cod]; field_simp
    have := inside N N.lt_succ_self
    simp only [Nat.succ_eq_add_one, Nat.cast_succ] at step ⊢
    linear_combination ih + step + size δ * const + size δ * this + u * eq

end Plane

end FontaineMazurTheory.Transfer
