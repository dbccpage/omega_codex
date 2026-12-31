import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularSubmodule

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Robustness.Ranks Filter Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {c g h : G} {η : ℝ}

theorem side_tw (J) (X : 𝔸.Mod R) (g a) : side J ((tw 𝔸 R g).obj X) a = side J X (a + g) := congrArg _ (tsum_congr fun _ => cohomologyLength_twist₂ ..)

theorem exists_spread (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (i : Transport.Frame.Case r) {h c g η} {X : i.𝔸.Mod i.c.R}, IsAmple i.A h →
    (∀ n : ℤ, |n| ≤ N → irreg X (c + n • h) ≤ η) → Dom i.A ((K : ℝ) • h) g → irreg X (c + g) ≤ N * η := by
  obtain ⟨q, l, C, one, H⟩ := exists_range r K
  filter_upwards [eventually_ge_atTop q, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (cost r (q + K + K : ℕ) * C * C) : ℝ)] with N a b i h c g η X amp ray dom
  obtain ⟨τ, t⟩ := H i amp
  have pos := side_nonneg.trans (neg_le_irreg.trans (ray 0 (by simp)))
  have small {J Y a} (d : Dom i.A (((q + K + K : ℕ) : ℝ) • h) a) (m : τ.mass Y ≤ C * η) : side J Y a ≤ N * η / 2 := calc
    _ ≤ cost r (q + K + K : ℕ) * size h Y := side_le_row.trans (row_le amp.nef d Y)
    _ ≤ cost r (q + K + K : ℕ) * (C * (C * η)) := mul_le_mul_of_nonneg_left ((t.le_mass Y).trans (by gcongr)) (cost_twist_constant_pos ..).le
    _ ≤ _ := by nlinarith
  rw [irreg_eq, ← add_halves (N * η)]
  refine add_le_add ?_ ?_
  · rw [add_comm, ← side_tw]
    refine (side_ext (τ.isExt (-(1 / 10)) _) ..).trans ((add_le_add (small (dom.of_le amp.nef (by norm_cast; omega)) (t.lo_le fun n m => ?_))
      (side_eq_zero (t.clean ((τ.above_hi ..).mono (by norm_num)) (by simpa [Nat.cast_smul_eq_nsmul] using dom.2))).le).trans (add_zero _).le)
    rw [side_tw, add_comm, ← natCast_zsmul]; exact neg_le_irreg.trans (ray n (by rw [mem_Icc] at m; rw [abs_le]; omega))
  · rw [show c + g = ((q + K : ℕ) : ℝ) • h + g + (c - (q + K) • h) by module, ← side_tw]
    refine (side_ext (τ.isExt (1 / 10) _) ..).trans ((add_le_add (side_eq_zero fun _ => t.no_pos ((τ.below_lo ..).mono (by norm_num))
      (by convert dom.1 using 1; module)).le (small (((Dom.refl (i.A.nef.smul_mem (Nat.cast_nonneg (q + K)) amp.nef)).add dom).congr)
        (t.hi_le fun n m => ?_))).trans (zero_add _).le)
    rw [side_tw]; exact pos_le_irreg.trans ((congrArg _ (by module)).trans_le (ray (n - (q + K)) (by rw [mem_Icc] at m; rw [abs_le]; omega)))

theorem rank_above [Module ℝ G] {A : Rich 𝔸} {X : 𝔸.Mod R} {M} {K : ℝ} (amp : IsAmple A g) (dom : Dom A (K • h) g)
    (near : ∀ a, Dom A ((r + 1 : ℝ) • K • h) a → irreg X (c + a) ≤ η) (f : coh 0 X ⟶ M) : rank (f.app (c + g)) ≤ (r + 1) * rank (f.app c) + Robustness.Ranks.weight r * η := by
  have := rank_app_le_mul_add_koszulHomologyLength (𝔸 := amp.axes) (c := c - r • g) f
  rw [amp.axes_h, sub_add_cancel, show c - r • g + (r + 1) • g = c + g by module] at this
  refine this.trans (add_le_add le_rfl (defect_coh_le_of_irreg_le fun k l => (congrArg _ (by rw [amp.axes_h]; module)).trans_le (near ((k - r : ℝ) • g) ?_)))
  exact (dom.smul (by positivity)).trans (.of_abs amp.nef (by norm_cast; rw [Int.subNatNat_eq_coe, abs_le]; omega))

theorem exists_defect_le_near_ray (r K : ℕ) [NeZero r] : ∃ (o q : ℕ) (C : ℝ), ∀ (i : Transport.Frame.Case r) (𝔸) [Same i.𝔸 𝔸], IsAmple i.A 𝔸.h →
    ∀ {X : i.𝔸.Mod i.c.R} {M η g} (φ : M ⟶ coh 0 X), (∀ a, rank (φ.app a) = len (M.obj a)) → Clean i.A (q • 𝔸.h) 0 X.obj →
      (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) → 0 ≤ η → Dom i.A ((K : ℝ) • 𝔸.h) g → koszulHomologyLength₃ 𝔸 M (o • 𝔸.h + g) ≤ C * η := by
  obtain ⟨L, hL⟩ : ∃ L, K + (r + 2) = L := ⟨_, rfl⟩
  obtain ⟨N, spread⟩ := (exists_spread r ((r + 1) * (2 * L + 1))).exists
  obtain ⟨_, -, q, C, -, near⟩ := exists_near r (p := 2 * N + 2 * L + 2) (by omega)
  refine ⟨N + 1 + (L + 1), q, Robustness.Ranks.weight r * (N + (r + 1 + Robustness.Ranks.weight r * N)) * C, fun i 𝔸 _ amp X M η g φ mono clean ray pos dom => ?_⟩
  obtain ⟨O, j, -, cl, zero, -, H⟩ := near i 𝔸 amp φ clean
  replace H := H η fun n m => ⟨ray n m, by linarith [mono (n • 𝔸.h)]⟩
  obtain ⟨M', v, u, -, part⟩ := exists_part (Descent.tri_cone j) φ
  have same c (l : (2 * N + 2 * L + 2) • 𝔸.h - c ∈ i.A.nef) : isoError (v.app c) = 0 ∧ isoError (u.app c) = rank ((cokernel.π u).app c) ∧
      rank ((cokernel.π u).app c) = len ((coh 0 O).obj c) - rank (φ.app c) := by
    obtain ⟨_, e⟩ := part c (cl l _ (by simp)) (zero c l)
    have a := rank_of_mono (v.app c); have b := rank_of_epi (v.app c)
    rw [rank_cokernel, isoError_eq, isoError_eq, e, mono]; exact ⟨by linarith, by linarith, rfl⟩
  have reg a (d : Dom i.A ((r + 1 : ℝ) • (2 * L + 1 : ℝ) • 𝔸.h) a) := spread i (X := O) (c := (N + 1) • 𝔸.h) (g := a) amp (fun n l => by
    rw [abs_le] at l
    rw [← natCast_zsmul, ← add_smul, ← Int.toNat_of_nonneg (a := (N + 1 : ℕ) + n) (by omega), natCast_zsmul]; exact (H _ (mem_Icc.2 (by omega))).1) d.congr
  have step k (l : k < r + 2) : Dom i.A ((L : ℝ) • 𝔸.h) (g + k • 𝔸.h) :=
    (dom.add (.of_abs (x := k) (y := r + 2) amp.nef (by norm_cast; omega))).congr (by rw [← hL]; module)
  have far k l : Dom i.A ((2 * L + 1 : ℝ) • 𝔸.h) ((L + 1) • 𝔸.h + (g + k • 𝔸.h)) := ((Dom.refl (nsmul_mem amp.nef (L + 1))).add (step k l)).congr
  have row (k : ℕ) : (N + 1 + (L + 1)) • 𝔸.h + g + k • 𝔸.h = (N + 1) • 𝔸.h + ((L + 1) • 𝔸.h + (g + k • 𝔸.h)) := by module
  have early k l := same ((N + 1 + (L + 1)) • 𝔸.h + g + k • 𝔸.h) (by convert add_mem (step k l).2 (nsmul_mem amp.nef N) using 1; module)
  have a := (defect_le_add_of_isoError_le v fun k l => (early k l).1.le).2
  have b := (defect_le_add_of_isoError_le u fun k l => (early k l).2.1.trans_le (row k ▸ rank_above (by convert amp.add (step k l).1 using 1; module) (far k l) reg (cokernel.π u))).1
  have c : _ ≤ Robustness.Ranks.weight r * _ := defect_coh_le_of_irreg_le (𝔸 := 𝔸) (a := (N + 1 + (L + 1)) • 𝔸.h + g) fun k l =>
    row k ▸ reg _ (((far k l).congr (one_smul ℝ _).symm).of_le (far k l).nef (by simp))
  rw [(same ((N + 1) • 𝔸.h) (nef_sub amp.nef)).2.2] at b
  linarith [mul_le_mul_of_nonneg_left (H (N + 1) (mem_Icc.2 (by omega))).2 (mul_pos (weight_pos r) r.cast_add_one_pos).le]

end FormsAsCovers.Summit.Products.First
