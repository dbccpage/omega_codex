import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.MarkedSection

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois Maass GaussianFoundations.Laurent Grand.Variety Grand.Volume QuaternionForms
open Maass.Fractions hiding tail
open Submodule (subset_span)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {ε : ℝ} [Products Ω] [Exact k] {S : Finset (Op Ω)}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

section
variable {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Op k.lin} (m : Skoda.MatrixUnits E) (o : α)
include m

theorem units_mul (i j a b) : ι (E i j) * ι (E a b) = if j = a then ι (E i b) else 0 := by rw [← map_mul, m.mul]; split_ifs <;> simp

theorem hull_singleton_sum_row (s : α → Op Ω) : sp K {∑ i, s i * ι (E o i)} = sp K (.image s .univ * {ι (E o o)}) := by
  refine le_antisymm (hull_singleton_le_iff.2 (sum_mem fun i u => ?_)) (finsetSpan_le.2 (Finset.forall_mem_image₂.2 (Finset.forall_mem_image.2 fun i _ _ e => (mem_finsetSpan_singleton k).2
    ⟨E i o, by simp [Finset.sum_mul, mul_assoc, units_mul m, Finset.mem_singleton.1 e]⟩)))
  simpa [mul_assoc, units_mul m] using mul_const_mem (subset_span (Finset.mul_mem_mul (Finset.mem_image_of_mem s u) (Finset.mem_singleton_self (ι (E o o))))) (E o i)

end

theorem exists_row (one : 1 ∈ S) : ∃ z : Op Ω, Rep k (sys ⊤ z.ker) S ∧ ∀ d : K, ‖d‖ = ‖z‖ → ‖z * ι d‖ = ‖z‖ →
    ∃ (β : (Op Ω)ˣ) (y : Op Ω) (p : K), β.1 ∈ sp K S ∧ y.ker = z.ker ∧ Flag y d 1 p (insert 1 (β⁻¹.1 • S)) := by
  obtain o : S := ⟨1, one⟩
  have : Nonempty S := ⟨o⟩
  obtain ⟨E, m, a⟩ := Skoda.exists_matrixUnits K S ((↑) : S → Op Ω)
  replace a (s : S) i j : ι (E i j) ⫫ s.1 := (ι).apart (((a.apply s).symm.apply i).apply j)
  have row := hull_singleton_sum_row m o (↑)
  obtain ⟨z, ez⟩ := exists_eq' (a' := ∑ s : S, s.1 * ι (E o s))
  have entry (i j) (s : S) : ι (E i o) * z * ι (E s j) = s * ι (E i j) := by
    simp [← ez, Finset.sum_mul, mul_assoc, units_mul m, -Finset.univ_eq_attach, (a ..).commute.left_comm]
  have fix : ι (E o o) * z = z := by simp [← ez, Finset.mul_sum, (a ..).commute.left_comm, units_mul m]
  have mem i : ι (E i o) * z ∈ sp K S := by
    simp only [← ez, Finset.mul_sum, (a ..).commute.left_comm, ← map_mul]; exact sum_mem fun s _ => mul_const_mem (subset_span s.2) _
  have rank : ‖z‖ = ‖ι (E o o)‖ := le_antisymm (fix ▸ rank_mul_le_left ..) <| by
    have := entry o o ⟨1, one⟩
    rw [fix, one_mul] at this; exact this ▸ rank_mul_le_left ..
  refine ⟨z, ⟨z, E o o, norm_ne_zero_iff.1 (by rw [m.rank]; positivity), realises_ker k z, fun s i _ e => Finset.mem_singleton.1 e ▸ (a ⟨s, i⟩ o o).symm, by rw [← ez, row]; congr 2; ext; simp⟩,
    fun d r r' => ?_⟩
  obtain ⟨γ, l⟩ := exists_rank_mul_const («K» := K) (ι d) (ι (E o o))
  have dvd {R : Type} [OpField R] {x y : R} (h : ‖x * y‖ = ‖x‖) : x * y ∣ x := by
    obtain ⟨q, ker, -⟩ := exists_cokernel (x * y)
    obtain ⟨i, e, r⟩ := Grand.Volume.exists_exact q x
    obtain ⟨j, u⟩ := (e (x * y)).2 ⟨dvd_mul_right .., (ker _).2 dvd_rfl⟩
    exact (ker _).1 (norm_le_zero_iff.1 (by linarith [u ▸ rank_mul_le_left i j]))
  obtain ⟨δ, back⟩ := dvd (x := d) (y := γ * E o o) (by simpa [← map_mul, mul_assoc, r, rank] using l)
  obtain ⟨v, inv⟩ := dvd (x := ι (E o o)) (y := z * ι d) (by rw [← mul_assoc, fix, r', rank])
  obtain ⟨β, same⟩ : ∃ β, sp K {β} = sp K (.image (fun i => ι (E i o) * (z * ι d)) .univ) := by
    refine ⟨_, (hull_singleton_sum_row m o fun i => ι (E i o) * (z * ι d) * ι γ).trans (le_antisymm ?_ ?_)⟩ <;> simp only [Finset.mul_singleton, Finset.smul_finset_def, Finset.image_image, finsetSpan_le, Finset.forall_mem_image]
    · exact fun i u => mul_const_mem (mul_const_mem (subset_span (Finset.mem_image_of_mem _ u)) _) _
    · intro i u
      convert mul_const_mem (subset_span (Finset.mem_image_of_mem _ u)) δ using 1
      nth_rw 1 [back]; simp [mul_assoc]
  have each i : β ∣ ι (E i i) := by
    obtain ⟨c, e⟩ := (mem_finsetSpan_singleton k).1 (same.ge (subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    rw [← mul_assoc _ z, fix] at inv
    exact (Dvd.intro _ e).trans ⟨v * ι (E o i), by rw [mul_assoc, ← mul_assoc _ v, ← inv]; simp [units_mul m]⟩
  obtain ⟨β', right⟩ := Finset.dvd_sum (s := .univ) fun i _ => each i
  rw [← map_sum, m.sum, map_one] at right
  lift β to (Op Ω)ˣ using isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by simpa [← right] using rank_mul_le_left β β'))
  obtain ⟨F, n, b⟩ := Skoda.exists_matrixUnits K S (((↑) : S → Op Ω), E, z, ι d, β.1, β⁻¹.1)
  simp only [prod_apart] at b
  have off {x : Op Ω} (h : x ⫫ F) i j : x ⫫ ι (F i j) := ((ι).apart ((h.symm.apply i).apply j)).symm
  have sep {x : Op Ω} (h : x ⫫ F) : Sep (.image (fun i => ι (E i o) * x) .univ) {ι (F o o)} :=
    Finset.forall_mem_image.2 fun i _ _ e => Finset.mem_singleton.1 e ▸ off (((ι).apart ((b.2.1.apply i).apply o)).mul h) o o
  have spread {x : Op Ω} {T} (h : x ⫫ F) (e : sp K (.image (fun i => ι (E i o) * x) .univ) = sp K T) (t : ∀ s ∈ T, s ⫫ F) :
      sp K {β⁻¹.1 * (∑ i, ι (E i o) * ι (F o i)) * x} = sp K (β⁻¹.1 • T * {ι (F o o)}) := by
    rw [smul_mul_assoc, finsetSpan_smul, ← hull_mul_congr_of_sep e (sep h) (by simpa [Grand.Volume.Sep] using fun s m => off (t s m) o o), ← hull_singleton_sum_row n, ← finsetSpan_smul]
    simp [mul_assoc, Finset.sum_mul, (off h ..).commute.eq]
  have inside : β.1 ∈ sp K S := hull_singleton_le_iff.1 (same.le.trans (finsetSpan_le.2 (Finset.forall_mem_image.2 fun i _ => mul_assoc _ z _ ▸ mul_const_mem (mem i) d)))
  have apart : Sep (insert 1 (β⁻¹.1 • S)) {ι (F o o)} := (Finset.forall_mem_insert ..).2 ⟨by simp,
    Finset.forall_mem_image.2 fun s i _ e => Finset.mem_singleton.1 e ▸ off (b.2.2.2.2.2.mul (b.1.apply ⟨s, i⟩)) o o⟩
  refine ⟨β, β⁻¹.1 * (∑ i, ι (E i o) * ι (F o i)) * z, F o o, inside, (ker_le_mul ..).antisymm' ((ker_le_mul ((∑ i, ι (F i o) * ι (E o i)) * β.1) _).trans_eq (congrArg _ ?_)), norm_ne_zero_iff.1 (by rw [n.rank]; positivity),
    by simp, one_dvd _, apart, by simpa [mul_assoc] using spread (b.2.2.1.mul b.2.2.2.1) same.symm (by simpa using b.2.2.2.2.1), ?_⟩
  · have c (i j : S) : ι (F i o) * ι (E o i) * (ι (E j o) * ι (F o j)) = if i = j then ι (F i i) * ι (E o o) else 0 := by
      rw [mul_assoc, ← mul_assoc (ι (E o i)), units_mul m]
      split_ifs with e
      · rw [(off ((ι).apart ((b.2.1.apply o).apply o)) o j).commute.eq, ← mul_assoc, units_mul n, e]; simp
      · simp
    rw [← mul_assoc, mul_assoc _ β.1, Units.mul_inv_cancel_left, Finset.sum_mul_sum]
    simp only [c, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, ← map_sum, n.sum, map_one, one_mul, fix]
  rw [map_one, mul_one, spread (T := S) b.2.2.1 (le_antisymm (finsetSpan_le.2 (Finset.forall_mem_image.2 fun i _ => mem i)) (finsetSpan_le.2 fun s u => ?_)) fun s u => b.1.apply ⟨s, u⟩]
  · refine hull_mul_congr_of_sep ?_ (fun s u => apart s (Finset.mem_insert_of_mem u)) apart
    rw [sp, sp, Finset.coe_insert, Submodule.span_insert_eq_span]
    exact (finsetSpan_smul ..).ge ⟨β, inside, β.inv_mul⟩
  rw [← mul_one s, ← map_one ι, ← m.sum, map_sum, Finset.mul_sum]
  exact sum_mem fun i j => entry i i ⟨s, u⟩ ▸ mul_const_mem (subset_span (Finset.mem_image_of_mem _ j)) _

end FormsAsCovers.Blur.Long
