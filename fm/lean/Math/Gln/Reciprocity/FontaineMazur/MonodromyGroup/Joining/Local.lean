import Gln.Reciprocity.FontaineMazur.Extension.LocalIndependence
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Product.RunningMeans

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Joining

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {G : Ground Λ} {a b e δ : Λ}

theorem mul_lengthMod_le_add (S T : E.Sub) (he : 0 ≤ e) (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = (n + 1) • e) :
    n * lengthMod e S T ≤ lengthMod a S T + lengthMod b S T := by
  induction n generalizing a b with
  | zero => simpa using add_nonneg (lengthMod_nonneg a S T) (lengthMod_nonneg b S T)
  | succ n ih =>
    have large : 0 ≤ a ⊔ b - e := nsmul_two_semiclosed <| by
      rw [nsmul_sub, sub_nonneg, two_nsmul (a ⊔ b)]
      exact (nsmul_le_nsmul_left he (by omega)).trans (h.ge.trans (add_le_add le_sup_left le_sup_right))
    have rest := ih (le_inf ha hb) large (by rw [← add_sub_assoc, inf_add_sup, h, succ_nsmul _ (n + 1), add_sub_cancel_right])
    have layer := add_le_lengthMod_add large he S T
    rw [sub_add_cancel] at layer
    push_cast
    linarith [lengthMod_modular a b S T]

theorem defect_twist (S T : E.Sub) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = δ) :
    val ((S.red δ ⊔ T.red δ) ⊓ (-a +ᵥ E.o)) + val (S.red δ ⊓ T.red δ ⊓ (-a +ᵥ E.o)) - val (S.red δ ⊓ (-a +ᵥ E.o)) -
      val (T.red δ ⊓ (-a +ᵥ E.o)) = lengthMod δ S T - lengthMod a S T - lengthMod b S T := by
  have le : a ≤ δ := h ▸ le_add_of_nonneg_right hb
  have bottom : relVal (S.red δ ⊓ (-a +ᵥ E.o)) (T.red δ ⊓ (-a +ᵥ E.o)) = lengthMod b S T := by
    rw [← h, Sub.red_add_inf_vadd ha hb, Sub.red_add_inf_vadd ha hb, Lat.relVal_vadd, lengthMod]
  have top := lengthMod_eq_of_depth_le le S T
  have whole : lengthMod δ S T = _ := relVal_eq_val_sup_sub (S.red δ) (T.red δ)
  rw [relVal, ← inf_inf_distrib_right] at bottom
  rw [← Sub.red_sup_vadd le T] at top
  linarith [val_sup_add_val_inf (S.red δ ⊔ T.red δ) (-a +ᵥ E.o), val_sup_add_val_inf (T.red δ) (-a +ᵥ E.o)]

theorem distributes_reduce [G.SplitPlaces] {ι : Type*} [Countable ι] {s : Set ι} {S T : G.Sub} {n : ℕ} (hδ : 0 < δ)
    (he : 0 < e) (eq : δ = (n + 1) • e) (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors s T) {Z : G.Red hδ} (hZ : G.LatOn sᶜ Z.lat) :
    val (Z ⊓ (G.reduce hδ S ⊔ G.reduce hδ T)) + val (Z ⊓ (G.reduce hδ S ⊓ G.reduce hδ T)) +
        relVal (G.reduce he S) (G.reduce he T) ≤
      val (Z ⊓ G.reduce hδ S) + val (Z ⊓ G.reduce hδ T) + relVal (G.reduce hδ S) (G.reduce hδ T) + 1 / (n + 1) := by
  have key := Ground.LatOn.sum_le_of_forall_vadd (G := G) (s := s) (u := .univ) (c := ![1, 1, -1, -1])
    (Y := ![S.red δ ⊔ T.red δ, S.red δ ⊓ T.red δ, S.red δ, T.red δ]) (a := 0) (β := 0)
    (η := lengthMod δ S T - n * lengthMod e S T)
    (fun k _ => by fin_cases k; exacts [(hS.red δ).sup (hT.red δ), (hS.red δ).inf (hT.red δ), hS.red δ, hT.red δ])
    hZ Z.ge (by rw [zero_vadd]; exact Z.le) fun q ge le => by
      have ha := neg_nonneg.2 le
      have hb : 0 ≤ q + δ := neg_le_iff_add_nonneg.1 ge
      have twist := defect_twist S T ha hb (neg_add_cancel_left ..)
      rw [neg_neg] at twist
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      linarith [mul_lengthMod_le_add S T he.le n ha hb ((neg_add_cancel_left ..).trans eq)]
  simp only [Fin.sum_univ_four, Matrix.cons_val, inf_comm _ Z.lat] at key
  have pos := size_pos he
  have sz : size δ = (n + 1) * size e := by rw [eq, ← Nat.cast_smul_eq_nsmul ℝ, size_smul, Nat.cast_succ]
  have one : lengthMod e S T ≤ size e := (lengthMod_le he.le S T).trans (mul_le_of_le_one_right pos.le
    ((sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans ((val_mono le_top).trans G.dim_eq.le)))
  rw [relVal_reduce, relVal_reduce]
  simp only [Red.val_eq, Red.lat_inf, Red.lat_sup, lat_reduce, sz]
  field_simp
  linarith

theorem le_val_atLeast {L : Type*} [CompleteMetricLattice L] (top : val (⊤ : L) = 1) {V : ℕ → L} {n : ℕ} {a q : ℝ}
    (pos : 0 < n) (hq : q ≤ 1) (h : ∀ k < n, a + q ≤ val (V k)) : q ≤ val (atLeast V n ⌈a * n⌉₊) := by
  rcases hj : ⌈a * n⌉₊ with _ | j
  · rwa [atLeast_zero, top]
  have lt : (j : ℝ) < a * n := Nat.lt_ceil.1 (by omega)
  have sum (m : ℕ) : ∑ k ∈ Finset.range m, val (atLeast V n (k + 1)) ≤ (min m j : ℕ) + m * val (atLeast V n (j + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      rcases lt_or_ge m j with lt | ge
      · rw [min_eq_left lt.le] at ih
        rw [min_eq_left lt, Nat.cast_succ]
        linarith [val_mono (le_top (a := atLeast V n (m + 1))), CompleteMetricLattice.val_nonneg (atLeast V n (j + 1))]
      · rw [min_eq_right ge] at ih
        rw [min_eq_right (by omega), Nat.cast_succ]
        linarith [val_mono (antitone_atLeast V n (Nat.add_le_add_right ge 1))]
  have total := Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk)
  rw [← sum_val_atLeast, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at total
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos : (0 : ℝ) < n)
  linarith [sum n, (Nat.cast_le (α := ℝ)).2 (min_le_right n j)]

end Joining

end FontaineMazurTheory.Monodromy
