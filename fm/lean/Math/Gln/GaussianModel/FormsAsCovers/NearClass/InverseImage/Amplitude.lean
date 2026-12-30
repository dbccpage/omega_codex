import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TwistSizes

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Tests Tests.Mods Filter

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g a : G} {ε j : ℤ}

theorem koszul_step {n N} (h : IsKoszul (𝔸 := 𝔸) (R := R) g n N) (e : ε = 1 ∨ ε = -1) : ∃ (b : G) (k : ℤ), ∀ a j,
    (N 0).obj.hl a j ≤ (N 0).obj.hl (a - ε • g) j + (N 1).obj.hl (a + b) (j + k) ∧
    (N 1).obj.hl (a + b) (j + k) ≤ (N 0).obj.hl a j + (N 0).obj.hl (a - ε • g) (j + ε) := by
  obtain rfl | rfl := e
  · refine ⟨0, 0, fun a j => ?_⟩
    have t := FinPart.isExt_iff.1 (h.ext (neg_add_eq_sub g a))
    exact ⟨by simpa using cohomologyLength_le_add t 0 j, by simpa using cohomologyLength_le_add t.rot 0 j⟩
  · refine ⟨g, -1, fun a j => ?_⟩
    have t := FinPart.isExt_iff.1 (h.ext (a := a + g) (b := a) (by abel))
    exact ⟨by simpa [add_comm] using cohomologyLength_le_add t.rot.rot 0 (j + -1), by simpa [add_comm] using cohomologyLength_le_add t.rot 0 (j + -1)⟩

theorem koszul_vanish {n N} (h : IsKoszul (𝔸 := 𝔸) (R := R) g n N) (e : ε = 1 ∨ ε = -1)
    (l : ∀ i < n, ∀ k < n, (N 0).obj.hl (a - (ε * (i + 1 : ℕ)) • g) (j + ε * (k : ℕ)) = 0) : (N 0).obj.hl a j = 0 := by
  induction n generalizing N a j with
  | zero => exact Large.isZero_iff.1 (FinPart.isZero_iff.1 (h.1 0 le_rfl)) a j
  | succ n ih =>
    obtain ⟨b, m, s⟩ := koszul_step h e
    refine le_zero_iff.1 ((s a j).1.trans (add_eq_zero.2 ⟨by simpa using l 0 (by omega) 0 (by omega), ih h.tail fun i p k q => ?_⟩).le)
    rw [add_sub_right_comm, add_right_comm]
    refine le_zero_iff.1 ((s _ _).2.trans (add_eq_zero.2 ⟨l i (by omega) k (by omega), ?_⟩).le)
    convert l (i + 1) (by omega) (k + 1) (by omega) using 2 <;> push_cast
    exacts [by module, by ring]

variable [Module ℝ G] (A : Ample 𝔸)

include A

theorem ray_amplitude (M : 𝔸.Mod R) (e : ε = 1 ∨ ε = -1) : ∃ N : ℕ, ∀ m j : ℤ, N < ε * j → M.obj.hl (m • 𝔸.h) j = 0 := by
  obtain ⟨N, z⟩ : ∃ N : ℕ, ∀ m ∈ Finset.range (r + 1), ∀ j : ℤ, N < |j| → M.obj.hl ((ε * m) • 𝔸.h) j = 0 := ((eventually_all_finset _).2 fun m _ =>
    let ⟨N, z⟩ := exists_degrees M.property ((ε * (m : ℕ)) • 𝔸.h); (eventually_ge_atTop N).mono fun n _ j _ => z j (by omega)).exists
  have sq : ε * ε = 1 := by obtain rfl | rfl := e <;> rfl
  have up (m : ℕ) : ∀ j : ℤ, N < ε * j → M.obj.hl ((ε * m) • 𝔸.h) j = 0 := by
    induction m using Nat.strong_induction_on with | _ m ih =>
    intro j l
    obtain s | s := lt_or_ge m (r + 1)
    · exact z m (by simpa using s) j (by obtain rfl | rfl := e <;> rw [lt_abs] <;> omega)
    obtain ⟨L, rfl, h⟩ := A.koszul A.mem M
    refine koszul_vanish h e fun i p k _ => ?_
    convert ih (m - (i + 1)) (by omega) (j + ε * k) (by rw [mul_add, ← mul_assoc, sq]; omega) using 2
    rw [Nat.cast_sub (by omega), mul_sub, sub_smul]
  refine ⟨N + r, fun m j l => ?_⟩
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, m = ε * n ∨ m = -ε * n := ⟨m.natAbs, by obtain rfl | rfl := e <;> omega⟩
  · exact up n j (by omega)
  obtain ⟨L, rfl, h⟩ := A.koszul (nsmul_mem A.mem n) M
  refine koszul_vanish (ε := -ε) h (by omega) fun i _ k _ => ?_
  convert up (i * n) (j + -ε * k) (by rw [mul_add, ← mul_assoc, mul_neg, sq]; omega) using 2
  push_cast; module

theorem negligible_of_ray {N : GrMod 𝒜 (ModuleCat.{0} R)} (h : ∀ m : ℤ, elen (N.obj (m • 𝔸.h)) = 0) : 𝔸.negligible R N := negligible_of_imageLength fun i a => by
  obtain ⟨c, p⟩ := A.absorbs a
  obtain ⟨s, d, z⟩ := A.sections (A.mono p (Int.le_ceil c))
  refine (z i).imp fun n e => ?_
  obtain ⟨u, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 e
  rw [← e, map_sum]
  refine Finset.sum_induction _ (fun f => erank f = 0) (fun f g p q => le_zero_iff.1 ((imageLength_add_le f g).trans (by simp [p, q]))) (by simp) fun k _ => ?_
  rw [N.act_mul (b := ⌈c⌉ • 𝔸.h) _ _ (s k).mem (by simp [d, Int.cast_smul_eq_zsmul]), ← le_zero_iff, ← h ⌈c⌉]
  exact (imageLength_comp_le_left ..).trans (imageLength_le_tgt _)

theorem exists_cohomology_amplitude (M : 𝔸.Mod R) : ∃ N : ℕ, ∀ a, ∀ j : ℤ, N < |j| → M.obj.hl a j = 0 := by
  obtain ⟨⟨N, u⟩, N', v⟩ := And.intro (ray_amplitude A M (.inl rfl)) (ray_amplitude A M (.inr rfl))
  obtain ⟨K, s, ⟨i⟩⟩ := M.obj.exists_saturated
  refine ⟨N + N' + r, fun a j l => (cohomologyLength_congr₂ i a j).trans (cohomologyLength_Q_eq_zero_of_negligible a fun k _ _ => negligible_of_ray A fun m => ?_)⟩
  refine ((cohomologyLength_congr₂ i _ k).trans ((cohomologyLength_of_saturated₂ (s _) k).trans (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ (m • 𝔸.h)) k).app K)))).symm.trans ?_
  exact (lt_abs.1 l).elim (fun _ => u m k (by omega)) fun _ => v m k (by omega)

end FormsAsCovers.Near.Inverse
