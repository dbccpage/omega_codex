import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Main

noncomputable section
namespace QuaternionForms.DiscSeries
open Function Series
open PowerSeries (X C coeff)
open scoped PowerSeries MvPowerSeries.WithPiTopology

variable {R σ : Type} [Ring R] {i : σ} {z w : MvPowerSeries σ R} {g : (MvPowerSeries σ R)⟦X⟧}

def expandAdd (i : σ) : MvPowerSeries σ R →+ (MvPowerSeries σ R)⟦X⟧ :=
  .mk' (fun z => .mk fun n => along i (C.toAddMonoidHom.comp (coeff n).toAddMonoidHom) z) fun _ _ => PowerSeries.ext (by simp)

theorem slice_expandAdd (m n) : slice i m (coeff n (expandAdd i z)) = C (coeff n (slice i m z)) := by simp [expandAdd]

theorem coeff_expandAdd (m n) : (coeff n (expandAdd i z)).coeff m = if m i = 0 then z.coeff (m.update i n) else 0 := by
  simp [expandAdd, coeff_along, PowerSeries.coeff_C, coeff_slice]

def collapse (i : σ) : (MvPowerSeries σ R)⟦X⟧ →+* MvPowerSeries σ R := { subst (.id _) (.punit i) with map_one' := subst_one .. }

@[simp] theorem collapse_C : collapse i (C z) = z := subst_C ..
@[simp] theorem collapse_X : collapse i X = (.X i : MvPowerSeries σ R) := (subst_X ..).trans (one_mul _)

theorem slice_collapse (h : ∀ n, coeff n g ∈ without i) (m n) : C (coeff n (slice i m (collapse i g))) = slice i m (coeff n g) := by
  induction n generalizing g with
  | zero => nth_rw 1 [← tail_zero g, tail_eq]; rw [map_add, map_mul, collapse_X, ← inVar_X, map_add, slice_mul, collapse_C, slice_without (h 0)]; simp
  | succ n k =>
    nth_rw 1 [← tail_zero g, tail_eq]; rw [map_add, map_mul, collapse_X, ← inVar_X, map_add, slice_mul, collapse_C, slice_without (h 0)]
    simpa [tail, add_comm] using k (g := tail 1 g) (by simp [tail, h])

theorem expandAdd_mem (n) : coeff n (expandAdd i z) ∈ without i := fun m h => by simp [coeff_expandAdd, h]

theorem expandAdd_collapse (h : ∀ n, coeff n g ∈ without i) : expandAdd i (collapse i g) = g :=
  PowerSeries.ext fun n => slice_ext i fun m => by rw [slice_expandAdd, slice_collapse h]

theorem collapse_expandAdd : collapse i (expandAdd i z) = z :=
  slice_ext i fun m => PowerSeries.ext fun n => PowerSeries.C_injective (by rw [slice_collapse expandAdd_mem, slice_expandAdd])

theorem expandAdd_without (h : w ∈ without i) : expandAdd i w = C w := by
  simpa using expandAdd_collapse (i := i) (g := C w) fun n => by rw [PowerSeries.coeff_C]; split <;> simp [h]

def expand (i : σ) : MvPowerSeries σ R →+* (MvPowerSeries σ R)⟦X⟧ where
  __ := expandAdd i
  map_one' := (expandAdd_without (one_mem _)).trans (map_one _)
  map_mul' z w := by
    simpa [collapse_expandAdd] using expandAdd_collapse (i := i) (g := expandAdd i z * expandAdd i w) fun n => by
      rw [PowerSeries.coeff_mul]; exact sum_mem fun _ _ => mul_mem (expandAdd_mem _) (expandAdd_mem _)

theorem expand_mem (n) : coeff n (expand i z) ∈ without i := expandAdd_mem n
theorem expand_without (h : w ∈ without i) : expand i w = C w := expandAdd_without h
@[simp] theorem collapse_expand : collapse i (expand i z) = z := collapse_expandAdd
theorem expand_collapse (h : ∀ n, coeff n g ∈ without i) : expand i (collapse i g) = g := expandAdd_collapse h

open MvPowerSeries.WithPiTopology in
theorem continuous_expand [TopologicalSpace R] : Continuous (expand i : MvPowerSeries σ R → _) := continuous_pi fun n => continuous_pi fun m => by
  rw [Finsupp.unique_single n]
  exact ((continuous_coeff R _).if_const _ continuous_const).congr fun z => (coeff_expandAdd m (n default)).symm

theorem isClosed_without [TopologicalSpace R] [T1Space R] : IsClosed (without (B := R) i : Set (MvPowerSeries σ R)) := by
  change IsClosed {f : MvPowerSeries σ R | ∀ m : σ →₀ ℕ, m i ≠ 0 → f.coeff m = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_biInter (s := {m : σ →₀ ℕ | m i ≠ 0}) fun m _ => isClosed_singleton.preimage (MvPowerSeries.WithPiTopology.continuous_coeff R m)

theorem mem_img_iff_expand (h : w ∈ without i) : z ∈ img w ↔ ∀ n, coeff n (expand i z) ∈ img w := by
  simp only [mem_img]
  refine ⟨by rintro ⟨q, rfl⟩; simp [expand_without h], fun k => ?_⟩
  choose q e using k
  simpa using map_dvd (collapse i) (show C w ∣ expand i z from ⟨.mk q, PowerSeries.ext (by simp [e])⟩)

theorem exists_inVar (h : ∀ j ≠ i, z ∈ without j) : ∃ f, inVar i f = z := ⟨slice i 0 z, MvPowerSeries.ext fun m => by
  by_cases! k : ∀ j ≠ i, m j = 0
  · rw [show m = .single i (m i) from Finsupp.ext fun j => by by_cases e : j = i <;> simp [e, k]]; simp [coeff_slice]
  · obtain ⟨j, d, k⟩ := k; rw [coeff_inVar_eq_zero d k, h j d m k]⟩

theorem continuous_inVar [TopologicalSpace R] : Continuous (inVar i : R⟦X⟧ → _) := continuous_pi fun m => by
  by_cases! k : ∀ n : Unit →₀ ℕ, m ≠ n.embDomain (.punit i)
  · exact continuous_const.congr fun f => (coeff_rename_eq_zero _ f k).symm
  · obtain ⟨n, rfl⟩ := k; exact (continuous_apply n).congr fun f => (Series.coeff_rename _ f n).symm

end QuaternionForms.DiscSeries
