import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.FreeModules
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.NearlyRegularSequences

universe u v

noncomputable section

namespace SteinbergForms.Lifting.poly
open CategoryTheory Limits RamanujanBound Finset Degrees Koszul

variable {r : ℕ}

section
variable {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] [SemiLength C] (P : (poly r).Mod C)

def miss (b : ℕ) : ℝ := len (P.obj b) - rank ((counit P).app b)

theorem miss_nonneg (b) : 0 ≤ miss P b := sub_nonneg.2 (rank_le_tgt _)

theorem miss_zero : miss P 0 = 0 := le_antisymm (by
  simpa [miss, gen_counit P (poly r).one_mem] using rank_comp_le_right (gen (r := r) _ 0 1) ((counit P).app 0)) (miss_nonneg ..)

theorem cycles_top (b) : cycles P b r = len (P.obj b) := by rw [cycles, (isZero_face r.lt_succ_self _).eq_zero_of_tgt (diff P b r)]; simp

theorem miss_succ (P : (poly (r + 1)).Mod C) (b) : miss P (b + 1) ≤ (r + 1) * miss P b + (cycles P (b + 1) (r + 1) - rank (diff P b r)) := by
  have p := rank_top (fun i => P.act b (b + 1) (.X i)) ((cokernel.π (counit P)).app _)
  simp only [fun i => (cokernel.π (counit P)).comm (mem_X b i)] at p
  grw [sum_le_sum fun _ _ => rank_comp_le_mid .., rank_of_epi (Mod.Hom.app ..)] at p
  simp [Mod.len_cokernel] at p
  rw [cycles_top, miss, miss]; linarith

theorem cycles_kernel [NeZero r] (b j) : letI K := kernel (counit P)
    cycles K b 0 ≤ 0 ∧ cycles K (b + 1) (j + 1) - rank (diff K b j) ≤ cycles P b j + r.choose j * miss P b ∧
    cycles K (b + 1 + 1) (j + 1 + 1) - rank (diff K (b + 1) (j + 1)) ≤
      cycles P (b + 1) (j + 1) - rank (diff P b j) + r.choose j * miss P b + r.choose (j + 1) * miss P (b + 1) := by
  have z (b j) : (biproduct.map fun _ : Face r j => (kernel.ι (counit P)).app b) ≫ (biproduct.map fun _ => (counit P).app b) = 0 :=
    biproduct.hom_ext _ _ fun _ => by simp only [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, ← Mod.comp_app]; simp
  have l (b j) := rank_ladder (z b j) (up_comm (fun i => (kernel.ι (counit P)).comm (mem_X b i)) j) (up_comm (fun i => (counit P).comm (mem_X b i)) j)
  have c (b j) := rank_cross (z _ _) (diff_diff ((free r).obj (P.obj 0)) b j)
  have s (b j) := rank_sylvester (biproduct.map fun _ : Face r j => (kernel.ι (counit P)).app b) (diff _ b j)
  have k (b j) := congrArg ((r.choose j : ℝ) * ·) (Mod.len_kernel (counit P) b)
  have m (b j) := mul_nonneg (r.choose j).cast_nonneg (miss_nonneg P b)
  have f := cycles_free (r := r) (P.obj 0)
  have g := cycles_free_zero (r := r) (P.obj 0) b
  simp only [rank_biproduct_map, len_biproduct, sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul, cycles, miss, diff] at l c s k m f g ⊢
  exact ⟨by linarith [l b 0, s b 0, rank_of_mono ((kernel.ι (counit P)).app b) ▸ s b 0], by
    simp only [rank_of_mono ((kernel.ι (counit P)).app _)] at c s
    exact ⟨by linarith [l b j, c b j, s b j, k b j, m b j, f b j, l (b + 1) (j + 1)], by
      linarith [l b j, c b j, l (b + 1) (j + 1), c (b + 1) (j + 1), k (b + 1) (j + 1), m (b + 1) (j + 1), f (b + 1) (j + 1), l (b + 1 + 1) (j + 1 + 1)]⟩⟩

theorem rank_diff_kernel (j) : rank (diff (kernel (counit P)) 0 j) = 0 := by
  refine le_antisymm ((rank_le_src _).trans ?_) (rank_nonneg _)
  simp [Mod.len_kernel, card_monomials, show _ - _ = _ from miss_zero P]

end

variable {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, Linear ℚ (C i)] [∀ i, SemiLength (C i)] {e : ℕ → ℝ}
  {P : ∀ i, (poly r).Mod (C i)} {m : ℕ}

structure IsLinear (e : ℕ → ℝ) (m : ℕ) (P : ∀ i, (poly r).Mod (C i)) : Prop where
  exact (b j) : Tiny e fun i => cycles (P i) (b + 1) (j + 1) - rank (diff (P i) b j)
  mono (b) : Tiny e fun i => cycles (P i) b 0
  low : ∀ j ≤ m, Tiny e fun i => cycles (P i) 0 j

omit [∀ i, Linear ℚ (C i)] in
theorem isLinear_shift [NeZero r] (h : ∀ w, Tiny e fun i => defect w (P i)) {s} (l : r ≤ s) : IsLinear e 0 fun i => (shift s).obj (P i) := by
  have g (a) {j} (l : j ≤ r) : Tiny e fun i => gap ((P i).diff (a + ·) .X) j := (h (a + 1)).of_le (fun i => gap_nonneg ((P i).diff_diff (isChain r a)) j)
    fun i => ((P i).gap_le (isChain r a) l).trans (single_le_sum (fun a _ => (P i).homology_nonneg (isChain r a)) (self_mem_range_succ a))
  have z (b) := (g (s + b) r.zero_le).congr fun i => (gap_zero ..).symm
  refine ⟨fun b j => ?_, z, fun _ l => Nat.le_zero.1 l ▸ z 0⟩
  obtain l | k := le_or_gt r j
  · exact Tiny.zero.of_le (fun _ => sub_nonneg.2 (rank_le_cycles ..)) fun _ => by
      simpa [cycles, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le l)] using (neg_nonpos.2 (rank_nonneg _)).trans (rank_nonneg _)
  have := (g (s + b - j) k).congr fun i => (gap_succ ..).symm
  rwa [Nat.sub_add_cancel (by omega)] at this

namespace IsLinear
variable (h : IsLinear e m P)
include h

omit [∀ i, Linear ℚ (C i)] in
theorem defect (w) : Tiny e fun i => defect w (P i) := .sum fun a _ => .congr (.sum fun
  | 0, _ => (h.mono a).congr fun i => gap_zero (P i) a
  | j + 1, _ => (h.exact ..).congr fun i => gap_succ (P i) a j) fun _ => Mod.homology_eq ..

variable [NeZero r]

theorem miss (b) : Tiny e fun i => miss (P i) b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
  induction b with
  | zero => exact Tiny.zero.congr fun _ => miss_zero _
  | succ b k => exact ((k.mul _).add (h.exact b r)).of_le (fun _ => miss_nonneg ..) fun _ => miss_succ ..

theorem syzygy : IsLinear e (m + 1) fun i => syzygy.obj (P i) := by
  have z (b) := (Tiny.zero (e := e)).of_le (fun _ => cycles_nonneg ..) fun i => (cycles_kernel (P i) (1 + b) 0).1
  refine ⟨fun b j => ?_, z, fun | 0, _ => z 0 | j + 1, l => ?_⟩
  · change Tiny e fun i => cycles (kernel (counit (P i))) (1 + b + 1) _ - rank (diff (kernel (counit (P i))) (1 + b) j)
    rw [add_comm 1 b]
    obtain _ | j := j
    · exact ((h.mono _).add ((h.miss _).mul _)).of_le (fun _ => sub_nonneg.2 (rank_le_cycles ..)) fun i => (cycles_kernel ..).2.1
    · exact (((h.exact b j).add ((h.miss _).mul _)).add ((h.miss _).mul _)).of_le (fun _ => sub_nonneg.2 (rank_le_cycles ..)) fun i => (cycles_kernel ..).2.2
  · refine ((h.low j (by omega)).add ((h.miss 0).mul (r.choose j))).of_le (fun _ => cycles_nonneg ..) fun i => ?_
    have := (cycles_kernel (P i) 0 j).2.1
    rwa [rank_diff_kernel, sub_zero] at this

theorem iterate (j) : IsLinear e (m + j) fun i => poly.syzygy.obj^[j] (P i) := by
  induction j with
  | zero => exact h
  | succ j k => simp only [Function.iterate_succ_apply']; exact k.syzygy

theorem null (l : r ≤ m) (b) : Tiny e fun i => len ((P i).obj b) := (((h.low r l).mul #(monomials r b)).add (h.miss b)).of_le (by simp) fun i => by
  have := rank_le_src ((counit (P i)).app b)
  simp at this
  rw [cycles_top, poly.miss]; linarith

end IsLinear

theorem exists_resolution (r w : ℕ) [NeZero r] : ∃ W : ℕ, ∀ {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [SemiLength C] (P : (poly r).Mod C),
    letI Q (j) := syzygy.obj^[j] ((shift r).obj P)
    ∑ j ∈ range (r + 1), (∑ b ∈ range w, miss (Q j) b + defect w (Q j)) + ∑ b ∈ range w, len ((Q r).obj b) ≤ W * defect W P := by
  by_contra! h
  choose C _ _ _ _ P h using h
  obtain ⟨p, q⟩ := Tiny.of_lt (fun i W => defect_nonneg W (P i)) (fun _ => defect_mono _) h
  have k := (isLinear_shift p le_rfl).iterate
  exact q (.add (.sum fun j _ => .add (.sum fun b _ => (k j).miss b) ((k j).defect w)) (.sum fun b _ => (k r).null (by simp) b))

end SteinbergForms.Lifting.poly
