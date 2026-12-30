import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Uniqueness

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)
open Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}
variable {e θ : Op Ω} {X Y Y' : Ω.Sub Unit}

def cell (P' P N' N : Ω.Sub Unit) : ℝ := rk (P ⊓ N) - rk (P' ⊓ N) - (rk (P ⊓ N') - rk (P' ⊓ N'))

theorem cell_comm (P' P N' N : Ω.Sub Unit) : cell P' P N' N = cell N' N P' P := by simp only [cell, inf_comm]; ring

theorem cell_eq (h : P' ≤ P) (k : N' ≤ N) : cell P' P N' N = exc (P ⊓ N) (P' ⊓ N ⊔ P ⊓ N') := by
  have := rk_sup_add_inf (P' ⊓ N) (P ⊓ N')
  rw [inf_inf_inf_comm, inf_of_le_left h, inf_of_le_right k] at this
  rw [excess_of_ge₂ (sup_le (inf_le_inf_right _ h) (inf_le_inf_left _ k)), cell]; linarith

theorem cell_nonneg (h : P' ≤ P) (k : N' ≤ N) : 0 ≤ cell P' P N' N := cell_eq h k ▸ exc_nonneg ..

theorem cell_le (h : P' ≤ P) : cell P' P N' N ≤ rk P - rk P' := by
  rw [cell]; linarith [rk_mono (inf_le_inf_right N' h), excess_inf_right_le P P' N, excess_of_ge₂ h, excess_of_ge₂ (inf_le_inf_right N h)]

theorem sum_cell (Y : ℕ → Ω.Sub Unit) (n) : ∑ i ∈ range n, cell P' P (Y (i + 1)) (Y i) = cell P' P (Y n) (Y 0) :=
  sum_range_sub' (fun i => rk (P ⊓ Y i) - rk (P' ⊓ Y i)) n

theorem sum_cell' (Y : ℕ → Ω.Sub Unit) (n) : ∑ i ∈ range n, cell (Y (i + 1)) (Y i) P' P = cell P' P (Y n) (Y 0) := by
  rw [← sum_cell]; exact sum_congr rfl fun _ _ => cell_comm ..

namespace Box
theorem Splits.sub_mem (h : B.Splits e P' P) {x} (m : (fun _ => x) ∈ P) : (fun _ => x - e x) ∈ P' := by
  obtain ⟨a, u, b, v, k⟩ := Lin.Sub.mem_sup.1 (h.sup.ge m)
  obtain rfl : a () + b () = x := congrFun k ()
  simpa [(Op.mem_range_idem h.idem).1 u, Op.mem_ker.1 (h.le_ker v)] using v

theorem Splits.rk_img (h : B.Splits e P' P) (Y) : rk (img e (P ⊓ Y)) = rk (P ⊓ Y) - rk (P' ⊓ Y) := by
  rw [Tuples.rk_img, excess_eq_rank_sub_rank_inf₂, inf_right_comm, show P ⊓ e.ker = P' from
    le_antisymm (fun v m => by simpa [Op.mem_ker.1 m.2] using h.sub_mem (x := v ()) m.1) (le_inf (le_sup_right.trans h.sup.le) h.le_ker)]

namespace Graded
variable (G H : B.Graded)

def sub (Y : Ω.Sub Unit) : Ω.Sub Unit := (range G.n).sup fun i => img (G.e i) (G.top i ⊓ Y)

theorem sub_mono : Monotone G.sub := fun _ _ l => sup_mono_fun fun _ _ => img_mono (inf_le_inf_left _ l)

theorem on_sub (o : On B.spareᶜ Y) : On B.spareᶜ (G.sub Y) := Class.finsetSup _ fun i _ => by
  have := Op.lies_iff.1 (G.splits i).off; have := (G.isMod i).2.1; unfold img; in_class

theorem rk_sub (Y) : rk (G.sub Y) = ∑ i ∈ range G.n, (rk (G.top i ⊓ Y) - rk (G.bot i ⊓ Y)) := by
  unfold sub
  induction G.n with
  | zero => simp
  | succ n k =>
    have l : ((range n).sup fun i => img (G.e i) (G.top i ⊓ Y)) ≤ (G.e n).ker := Finset.sup_le fun i m => by
      rw [← pre_bot, ← img_le_iff, ← img_mul, G.orth.ortho (mem_range.1 m).ne', img_zero]
    rw [sum_range_succ_comm, ← k, ← (G.splits n).rk_img, ← rk_sup_add_inf, range_add_one, sup_insert, left_eq_add, rk_eq_zero]
    exact le_bot_iff.1 fun v m => Lin.Sub.mem_bot.2 <| funext fun _ => ((Op.mem_range_idem (G.e_mul n)).1 (img_le_range m.1)).symm.trans (Op.mem_ker.1 (l m.2))

@[simp] theorem sub_bot : G.sub ⊥ = ⊥ := by simp [sub]

theorem sub_top : G.sub ⊤ = G.total.range := eq_of_le_of_rk_le
  (Finset.sup_le fun i m => img_le_range.trans ((range_le_idem G.idem).2 (by simp [total, Finset.sum_mul, G.orth.mul_eq, mem_range.1 m])))
  (by simp only [rk_sub, Op.rk_range, norm_total, (G.splits _).norm_eq, inf_top_eq, le_rfl])

theorem rk_sub_sub (Y' Y) : rk (G.sub Y) - rk (G.sub Y') = ∑ i ∈ range G.n, cell (G.bot i) (G.top i) Y' Y := by
  rw [rk_sub, rk_sub, ← sum_sub_distrib]; rfl

theorem rk_sub_le (l : Y' ≤ Y) : rk (G.sub Y) - rk (G.sub Y') ≤ rk Y - rk Y' := by
  rw [rk_sub_sub]
  refine (sum_le_sum fun i _ => ?_).trans ((sum_cell' G.top G.n).trans_le (cell_le l))
  have := cell_nonneg (G.chain i) l
  unfold cell at *; linarith

theorem img_sub (a σ) : img (G.act a - B.fast σ a) (G.sub Y) ≤ G.sub (img (B.slow a - B.fast σ a) Y) := by
  refine img_le_iff.2 <| Finset.sup_le fun i m => img_le_iff.1 <| .trans ?_ (le_sup m)
  have : G.act a * G.e i = G.e i * B.slow a * G.e i := by simp [act, Finset.sum_mul, mul_assoc, G.orth.mul_eq, mem_range.1 m]
  rw [← img_mul, show (G.act a - B.fast σ a) * G.e i = G.e i * ((B.slow a - B.fast σ a) * G.e i) by
    simp [sub_mul, mul_sub, this, (commute_fast (G.splits i).off σ a).eq, ← mul_assoc]]
  have k := (G.isMod i).1.keeps_sub σ a; have k' := (G.isMod i).2.keeps_sub σ a
  generalize B.slow a - B.fast σ a = u at k k'
  intro v h
  obtain ⟨x, h, e⟩ := mem_img.1 h
  have := (G.splits i).le_ker (keeps_iff.1 k _ ((G.splits i).sub_mem h.1))
  exact mem_img.2 ⟨u x, ⟨keeps_iff.1 k' _ h.1, mem_img.2 ⟨x, h.2, rfl⟩⟩, by simpa [← e, sub_eq_zero] using this⟩

def back (θ : Op Ω) (Y : Ω.Sub Unit) : Ω.Sub Unit := pre θ (H.sub Y)

theorem back_mono : Monotone (H.back θ) := fun _ _ l => pre_mono (H.sub_mono l)

theorem rk_back_le (l : Y' ≤ Y) : rk (H.back θ Y) - rk (H.back θ Y') ≤ rk (H.sub Y) - rk (H.sub Y') := by
  grw [← excess_of_ge₂ (H.back_mono l), ← excess_of_ge₂ (H.sub_mono l), back, back, pre, pre, excess_map_le₃, excess_inf_inf, excess_comap_le₄]; simp

theorem mul_cell_le (o : Lies B.spareᶜ θ) (h : B.IsMod P' P) (k : B.IsMod N' N) (a σ z) :
    ‖B.fast z a - B.fast σ a‖ * cell (G.sub P') (G.sub P) (H.back θ N') (H.back θ N) ≤ ‖θ * G.act a - H.act a * θ‖ +
      (cell (G.sub P') (G.sub (img (B.slow a - B.fast σ a) P ⊔ P')) (H.back θ N') (H.back θ N) +
        cell (G.sub P') (G.sub P) (H.back θ N') (H.back θ (img (B.slow a - B.fast z a) N ⊔ N'))) := by
  have off {Y} (h : B.IsSub Y) : On B.spareᶜ (H.back θ Y) := by have := H.on_sub h.1; have := Op.lies_iff.1 o; unfold back pre; in_class
  have := off k.1; have := off k.2; have := G.on_sub h.1.1; have := G.on_sub h.2.1
  rw [cell_eq (G.sub_mono h.le) (H.back_mono k.le), cell_eq (G.sub_mono le_sup_right) (H.back_mono k.le),
    cell_eq (G.sub_mono h.le) (H.back_mono le_sup_right),
    ← exc_img_eq_norm_mul B.spare_countable ((lying _ _).sub_mem (B.lies_fast z a) (B.lies_fast σ a)) (by in_class) (by in_class)]
  let Q := G.sub P ⊓ H.back θ N ⊓ (θ * G.act a - H.act a * θ).ker
  have key σ : img (G.act a - B.fast σ a) Q ≤ G.sub (img (B.slow a - B.fast σ a) P) ⊓ H.back θ (img (B.slow a - B.fast σ a) N) := by
    refine le_inf ((img_mono (inf_le_left.trans inf_le_left)).trans (G.img_sub ..)) (img_le_iff.2 fun v m => ?_)
    refine mem_pre.2 (mem_pre.2 (H.img_sub a σ (mem_img.2 ⟨_, mem_pre.1 m.1.2, ?_⟩)))
    have u := Op.mem_ker.1 m.2; have w := congrArg (· (v ())) (commute_fast o σ a).eq
    simp [sub_eq_zero] at u w; simp [u, w]
  refine (excess_triangle₄ _ (img (B.fast z a - B.fast σ a) Q) _).trans (add_le_add ?_ ?_)
  · refine (excess_image_le₃ ..).trans ((excess_inf_le₂ ..).trans ?_)
    rw [excess_self₃, zero_add]; exact (excess_mono₃ le_top le_rfl).trans (by simp [excess_of_ge₂])
  · grw [← sub_sub_sub_cancel_left _ _ (G.act a), img_sub_le, excess_sup_le₂]
    exact add_le_add
      (excess_mono₃ ((key σ).trans (inf_le_inf (G.sub_mono le_sup_left) (H.back_mono (k.2.keeps_sub ..))))
        (sup_le_sup_left (inf_le_inf_right _ (G.sub_mono (sup_le (h.2.keeps_sub ..) h.le))) _))
      (excess_mono₃ ((key z).trans (inf_le_inf (G.sub_mono (h.2.keeps_sub ..)) (H.back_mono le_sup_left)))
        (sup_le_sup_right (inf_le_inf_left _ (H.back_mono (sup_le (k.2.keeps_sub ..) k.le))) _))

variable (S : B.Slices δ)

def moved (θ : Op Ω) (i j : ℕ) : ℝ :=
  cell (G.sub (B.K (S.φ (i + 1)))) (G.sub (B.K (S.φ i))) (H.back θ (B.K (S.φ (j + 1)))) (H.back θ (B.K (S.φ j)))

theorem sum_moved (t : H.total * θ * G.total = θ) : ∑ i ∈ range S.n, ∑ j ∈ range S.n, G.moved H S θ i j = ‖θ‖ := by
  have u : H.back θ ⊤ = ⊤ := top_unique <| img_le_iff.1 <| by rw [img_top, sub_top, ← t, mul_assoc]; exact Op.range_mul_le
  have v : θ * G.total = θ := by rw [← t, mul_assoc, G.idem]
  have := rk_img (a := θ) (X := G.total.range)
  rw [img_range, v, excess_eq_rank_sub_rank_inf₂, Op.rk_range] at this
  simp only [moved, sum_cell fun j => H.back θ (B.K (S.φ j))]
  rw [sum_cell' fun j => G.sub (B.K (S.φ j)), S.zero, S.last, K_zero, u, this]; simp [cell, back, sub_top, inf_comm]

theorem sum_gap_moved (o : Lies B.spareᶜ θ) (s) : ∑ i ∈ range S.n, ∑ j ∈ range S.n, B.gap s (S.σ i) (S.σ j) * G.moved H S θ i j ≤
    S.n * (S.n * ∑ a ∈ s, ‖θ * G.act a - H.act a * θ‖) + 2 * ∑ i ∈ range S.n, B.stray s (S.σ i) (B.K (S.φ (i + 1))) (B.K (S.φ i)) := by
  simp only [gap, stray, Finset.sum_mul, sum_comm (t := s), mul_sum s, ← sum_add_distrib]
  refine sum_le_sum fun a _ => (sum_le_sum fun i _ => sum_le_sum fun j _ => G.mul_cell_le H o (S.isMod_K i) (S.isMod_K j) a _ _).trans ?_
  simp only [sum_add_distrib, two_mul]
  refine add_le_add (by simp) (add_le_add (sum_le_sum fun i _ => ?_) (sum_comm.trans_le (sum_le_sum fun j _ => ?_)))
  · exact (sum_cell (fun j => H.back θ (B.K (S.φ j))) _).trans_le ((cell_le (G.sub_mono le_sup_right)).trans (G.rk_sub_le le_sup_right))
  · exact (sum_cell' (fun j => G.sub (B.K (S.φ j))) _).trans_le
      ((cell_le (H.back_mono le_sup_right)).trans ((H.rk_back_le le_sup_right).trans (H.rk_sub_le le_sup_right)))

end Graded
end Box
end FormsAsCovers.Period.Pieces
