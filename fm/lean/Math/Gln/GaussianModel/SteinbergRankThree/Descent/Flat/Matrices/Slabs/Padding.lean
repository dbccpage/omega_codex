import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Grading
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Normalisation

namespace SteinbergRankThree.Descent.Matrices.Slabs

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {K F : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor F] [Complete F] {N L : ℕ} {P : Set Site}

theorem sum_mul_sub_le {f : ℕ → ℝ} {b : ℝ} (h : ∀ k, f k ≤ b) (n : ℕ) : ∑ k ∈ range n, k * (f k - f (k + 1)) ≤ n * (b - f n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith [h (n + 1)]

theorem sum_max_le {m w : ℕ → ℝ} (l : 0 < (L : ℝ)) (h : ∀ k : ℕ, w k - w (k + 1) ≤ (k + 1) / L * (m k - m (k + 1))) {c n : ℕ} (le : c * L ≤ n) :
    ∑ k ∈ range n, max (k / L - c : ℝ) 0 * (m k - m (k + 1)) + w 0 ≤
      ∑ k ∈ range n, k / L * (m k - m (k + 1)) + w (c * L) - c * (m (c * L) - m n) + (m 0 - m (c * L)) / L := by
  induction n, le using Nat.le_induction with
  | base =>
    rw [sum_eq_zero fun k i => by rw [max_eq_right (by rw [sub_nonpos, div_le_iff₀ l]; exact_mod_cast (mem_range.1 i).le), zero_mul]]
    induction c * L with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linear_combination ih + h n
  | succ n le ih =>
    rw [sum_range_succ, sum_range_succ, max_eq_left (by rw [sub_nonneg, le_div_iff₀ l]; exact_mod_cast le)]; linarith

theorem exists_pads (e : SitedFieldEmbedding K F) (p : P.Countable) (i : P.Infinite) (l : 1 ≤ (L : ℝ)) (Z : Fin N → K.Sub Unit) {M : F.Sub Unit} (o : On Pᶜ M)
    {s η : ℝ} (pos : 0 ≤ s) (sparse : ∀ B, rk (M ⊓ e B) ≤ s * rk B + η) :
    ∃ (γ : Grading K (N * L + 1)) (C : Fin N → K.Sub Unit), γ.In (On Pᶜ) ∧ Stable P (N + 1 / L) 0 (.pi (Sum.elim (γ.gr <| Z ·) C)) ∧
      letI u m := rk M - rk (e (C m) ⊓ (γ.map e).gr M)
      ∑ m, u m ≤ s * ∑ m, rk (Z m) + (N + 1) * η ∧ ∀ c ≤ N, ∃ B, On Pᶜ B ∧
        ∑ m : Fin N with c ≤ m.1, u m + ∑ m, rk (e (Z m) ⊓ M) ≤ ∑ m, u m + ∑ m, rk (e (Z m) ⊓ M ⊓ B) - c * rk (M ⊓ B) + rk M / L := by
  have l0 := one_pos.trans_le l
  obtain ⟨γ, g, best⟩ := exists_grading p l0 Z
  choose E on size using fun (k : Fin (N * L + 1)) (m : Fin N) =>
    exists_rank (F := K) i (t := 1 - (max (k / L - m.1 : ℝ) 0 - max (k / L - (m + 1 : ℕ) : ℝ) 0)) (by push_cast; grind) (by push_cast; grind)
  have tail (k) {c} (h : c ≤ N) : ∑ m : Fin N with c ≤ m.1, (1 - rk (E k m)) = max (k / L - c : ℝ) 0 := by
    simp only [size, sub_sub_cancel, sum_filter]
    rw [← sum_range fun m : ℕ => if c ≤ m then max (k / L - m : ℝ) 0 - max (k / L - (m + 1 : ℕ) : ℝ) 0 else 0, ← sum_filter,
      show {m ∈ range N | c ≤ m} = Ico c N by grind, sum_Ico_eq_sub _ h, sum_range_sub', sum_range_sub', sub_sub_sub_cancel_left, sub_eq_self,
      max_eq_right_iff, sub_nonpos, div_le_iff₀ l0]
    exact_mod_cast k.is_le
  have slab (k : ℕ) {B} (b : B ≤ γ.D k) (o : On Pᶜ B) : ∑ m, rk (γ.layer k (Z m) ⊓ B) ≤ (k + 1) / L * rk B := by
    have a := best (k + 1) _ (Class.sup _ o (g (k + 1)).1)
    have r := rk_sup_inf (eq_bot_mono (inf_le_inf_right _ b) (γ.inf k)) ⊤
    have q := γ.rk_layer_inf (ι := Unit) b
    simp only [pow_unit, top_sup_eq, top_inf_eq] at q r
    simp only [q, r, sum_sub_distrib]; push_cast at a; linarith
  have layer (k) (X : F.Sub Unit) : rk ((γ.map e).layer k X ⊓ e (γ.D k)) = rk (X ⊓ e (γ.R k)) - rk (X ⊓ e (γ.R (k + 1))) := by
    have := (γ.map e).rk_layer_inf (k := k) le_rfl X
    rw [Grading.sup] at this; simpa using this
  have off (k) : On Pᶜ ((γ.map e).layer k M ⊓ e (γ.D k)) := Class.inf _ ((g.map e).layer o k) (g.map e k).2
  have law {c} (h : c ≤ N) : ∑ m : Fin N with c ≤ m.1, (rk M - rk (e (γ.partition.mix (E · m)) ⊓ (γ.map e).gr M)) =
      ∑ k ∈ range (N * L + 1), max (k / L - c : ℝ) 0 * (rk (M ⊓ e (γ.R k)) - rk (M ⊓ e (γ.R (k + 1)))) := by
    simp only [sum_range, ← tail _ h, sum_mul]
    rw [sum_comm, ← (γ.map e).rk_mix_layer M]; refine sum_congr rfl fun m _ => ?_
    rw [γ.map_mix, Grading.gr_apply, ← Partition.mix_inf, rk_mix_eq_sum, rk_mix_eq_sum, ← sum_sub_distrib]; refine sum_congr rfl fun k _ => ?_
    simp [inf_assoc, (On.indep_compl (e.on (on k m)) (off k)).rk_inf, layer, sub_mul]
  have total := law N.zero_le
  simp only [zero_le, filter_true, Nat.cast_zero, sub_zero, fun k : ℕ => max_eq_left (div_nonneg k.cast_nonneg l0.le)] at total
  refine ⟨γ, fun m => γ.partition.mix (E · m), g, ?_, ?_, fun c h => ⟨_, (g.map e (c * L)).1, ?_⟩⟩
  · have := Stable.of_events (a := N + 1 / L) (δ := fun _ => 0) (X := fun k => .pi (Sum.elim (γ.layer k.1 <| Z ·) (E k))) g.partition fun k B b o => by
      have t := tail k N.zero_le
      simp [div_nonneg] at t
      simp only [rk_pi_inf_pow, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, (On.indep_compl (on _ _) o).rk_inf, ← sum_mul]
      linear_combination slab k b o - rk B * t
    rw [Partition.mix_pi, sum_const_zero] at this
    convert this with u; cases u <;> rfl
  · have a := sum_mul_sub_le (f := fun k => rk (M ⊓ e (γ.R k)) - s * rk (γ.R k)) (fun k => sub_le_iff_le_add'.2 (sparse _)) (N * L + 1)
    have b := sum_range_sub' (fun k => ∑ m, rk (Z m ⊓ γ.R k)) (N * L + 1)
    simp only [γ.top, γ.bot, Lax.map_bot, inf_bot_eq, inf_top_eq, rk_bot, mul_zero, sub_zero, sum_const_zero] at a b
    have n : 0 ≤ η := by simpa [rk_bot] using sparse ⊥
    have c := (div_le_iff₀ l0).2 (a.trans (show _ ≤ (N + 1) * η * L by push_cast; nlinarith))
    grw [total, ← c, ← b, mul_sum, sum_div, ← sum_add_distrib]; gcongr with k
    linear_combination s * best k _ (g (k + 1)).1
  · rw [law h, total]
    have := sum_max_le (m := fun k => rk (M ⊓ e (γ.R k))) (w := fun k => ∑ m, rk (e (Z m) ⊓ M ⊓ e (γ.R k))) (c := c) (n := N * L + 1) l0 (fun k => by
      have t : Stable P ((k + 1) / L) 0 (.pi fun m => γ.layer k (Z m) ⊓ γ.D k) := fun B o => by
        simp only [rk_pi_inf_pow, inf_assoc, add_zero]
        exact (slab k inf_le_left (Class.inf _ (g k).2 o)).trans (by gcongr; simp)
      have t := t.map e (off k)
      rw [Lax.map_pi, rk_pi_inf_pow, add_zero] at t
      simp only [← sum_sub_distrib, ← layer]
      refine le_trans (sum_le_sum fun m _ => rk_mono ?_) t
      rw [Hom.map_inf, γ.map_layer, ← inf_inf_distrib_right]
      exact inf_le_inf_right _ (le_inf (by unfold Grading.layer; gcongr; simp) (by unfold Grading.layer; gcongr; simp))) (by grw [h]; simp)
    simp only [γ.top, γ.bot, Lax.map_bot, Lax.map_top, inf_bot_eq, inf_top_eq, rk_bot, sub_zero, sub_div, Grading.map_R] at this ⊢
    linarith [div_nonneg (rk_nonneg (M ⊓ e (γ.R (c * L)))) l0.le]

end SteinbergRankThree.Descent.Matrices.Slabs
