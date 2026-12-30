import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

namespace QuaternionForms.Global.Export.Basic
open GaussianFoundations Lin.Sub
variable {Λ : Lin} [World Λ] {ι κ : Type} [Finite ι] [Finite κ] {k : ℕ} {K : Λ.Sub (Fin k)} {X Y : Λ.Sub ι} {Q S : Λ.Sub (Fin k × ι)} {m : ℝ}

theorem ht_layer (b : Bdl K) (x : Bdl X) (i : Indep K X) (r : rk K = k - m) :
    ht (K.left ι ⊔ X.right _) = (Nat.card ι - rk X) * ht K + m * ht X := by simpa [r] using (adds_tens_quot b x i).ht_eq

theorem deg_jets_le (b : Bdl K) (x : Bdl X) (i : Indep K X) (r : rk K = k - m) (q : Bdl Q) (l : K.left ι ≤ Q) (v : ℝ) :
    ht (K.left ι) - ht Q ≤ m * (h0 ⊥ X k + h0 X ⊤ (k - v)) + Nat.card ι * h0 K ⊤ (-k) + v * exc Q (K.left ι ⊔ X.right _) := by
  have u : Bdl (K.left ι ⊔ X.right (Fin k)) := by in_class
  have p := adds_tens_sub (isSubbundlePair_top b) x (by indep)
  rw [top_tens] at p
  have s : IsSubbundlePair (K.left ι) (K.left ι ⊔ X.right (Fin k)) := ⟨by in_class, u, le_sup_left⟩
  have a := p.alike (alike_of_sup_inf p.isSubbundlePair_tensor s (sup_comm ..) (inf_comm ..) (by
    rw [ht_layer b x i r, ht_left b, ht_right x, ht_tens b x i, r]; simp; linarith))
  have h₁ := (le_h0 s (Bdl.inf q u) (le_inf l le_sup_left) inf_le_right 0).trans (a.h0_le_add k _)
  have h₂ := (le_h0 (isSubbundlePair_top u) (Bdl.sup q u) le_sup_right le_top (-v)).trans ((adds_tens_quot b x i).h0_le_add k _)
  simp only [rk_top, r, Nat.card_fin, rk_bot, add_zero, ← sub_eq_add_neg] at h₁ h₂
  rw [exc]; linear_combination h₁ + h₂ + ht_sup_add_inf q u

theorem rk_image_le (b : Bdl K) (x : Bdl X) (y : Bdl Y) (i : Indep K X) (j : Indep K Y) (r : rk K = k - m) (p : 0 ≤ m) (s : SlopesLe 0 ⊥ K (-m))
    (n : Neutral S) (f : Mat ι κ) (l : Y ≤ X ⊓ ker f) {v : ℝ} (o : 0 ≤ v) :
    m * rk (S.map (f.right _)) ≤ m * (h0 ⊥ X k - (k * rk Y - ht Y) + h0 X ⊤ (k - v) + 2 * m * Nat.card ι) + Nat.card ι * h0 K ⊤ (-k) +
      v * exc S (K.left ι ⊔ X.right _) := by
  have z : Bdl (K.left ι ⊔ Y.right (Fin k)) := by in_class
  have h₁ := deg_jets_le b x i r (Bdl.sup n.1 z) (le_sup_of_le_right le_sup_left) v
  have h₂ : exc (S ⊔ (K.left ι ⊔ Y.right _)) (K.left ι ⊔ X.right _) ≤ exc S (K.left ι ⊔ X.right _) :=
    (excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂ (a := K.left ι ⊔ _).2 (by grw [l, inf_le_left]), add_zero])
  have h₃ := slopesLe_zero.1 ((alike_left κ (isSubbundlePair_bot b)).le s) ((S ⊓ (K.left ι ⊔ Y.right _)).map (f.right _)) (Bdl.map (Bdl.inf n.1 z)) (by simp)
    (map_le_iff.2 (inf_le_right.trans (sup_le (left_le_comap ..) (by grw [l, inf_le_right, right_comap]; gcongr; simp))))
  have h₄ := (rk_le_rk_add_excess (S.map (f.right _)) _).trans (add_le_add_right (excess_map_le₃ _ S (S ⊓ (K.left ι ⊔ Y.right _))) _)
  have h₅ : exc S (S ⊓ (K.left ι ⊔ Y.right _)) ≤ exc ⊤ (K.left ι) := (excess_inf_le₂ ..).trans (by simpa using excess_mono₃ le_top le_sup_left)
  have h₆ := slopesLe_zero.1 s K b bot_le le_rfl
  rw [excess_of_ge₂ le_top, rk_left] at h₅
  simp only [left_bot, ht_bot, rk_bot, rk_top, Nat.card_prod, Nat.card_fin, Nat.cast_mul, r] at h₃ h₅ h₆
  have h₇ := rk_le_card Y
  have := rk_nonneg Y
  linear_combination h₁ + v * h₂ + h₃ + m * h₄ + m * h₅ + rk Y * h₆ + m * m * h₇ + ht_map_le (f.right _) (Bdl.inf n.1 z) + ht_sup_add_inf n.1 z + n.2 +
    ht_layer b y j r - ht_left (κ := ι) b

end QuaternionForms.Global.Export.Basic
