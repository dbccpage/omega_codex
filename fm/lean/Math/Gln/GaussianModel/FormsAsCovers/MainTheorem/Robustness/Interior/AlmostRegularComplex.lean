import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.ImageLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.MacaulayBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits

theorem rank_near {C : Type*} [Category C] [Abelian C] [SemiLength C] {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    |rank (f ≫ g) - rank f| ≤ isoError g ∧ |rank (f ≫ g) - rank g| ≤ isoError f := by
  have s := rank_frobenius f (𝟙 _) g
  rw [Category.id_comp, Category.comp_id, rank_of_mono (𝟙 _)] at s
  simp only [abs_le, isoError_eq]
  have := rank_comp_le_left f g; have := rank_comp_le_right f g; have := rank_le_src f; have := rank_le_tgt f; have := rank_le_src g; have := rank_le_tgt g
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

theorem Cover.exists_across (C : Cover X) {A} (l : A ≤ C.Γ) {Z N} (u : Z ⟶ C.Γ.sp C.Rel) (v : Z ⟶ N) : ∃ (T : _) (f : T ⟶ N), ∀ D,
    |rank (f.app D) - (Rk (A.row D) (C.Rel.row D)).toReal| ≤ 2 * (isoError (u.app D) + isoError (v.app D)) := by
  obtain ⟨i, π, z, t⟩ := C.finite.exists_short l C.Rel
  refine ⟨_, kernel.ι (u ≫ π) ≫ v, fun D => ?_⟩
  have := (GrMod.mono_iff i).1 t.mono_f D
  have a : len ((C.Γ.sp C.Rel).obj D) = rank (i.app D) + rank (π.app D) := len_of_exact ((GrMod.exact_iff _).1 t.exact D)
  have b : len (Z.obj D) = rank ((kernel.ι (u ≫ π)).app D) + rank (u.app D ≫ π.app D) := len_of_exact ((GrMod.exact_iff _).1 (ShortComplex.exact_kernel (u ≫ π)) D)
  rw [rank_of_mono (i.app D), show len ((A.sp C.Rel).obj D) = (Rk (A.row D) (C.Rel.row D)).toReal from (C.finite.mono l).len_sp_obj_eq_toReal] at a
  change |rank ((kernel.ι (u ≫ π)).app D ≫ v.app D) - _| ≤ _
  rw [abs_le]; constructor <;> linarith [abs_le.1 (rank_near ((kernel.ι (u ≫ π)).app D) (v.app D)).1, abs_le.1 (rank_near (u.app D) (π.app D)).2,
    abs_le.1 (abs_len_sub_le (u.app D)), isoError_nonneg (v.app D)]

variable (X) in
theorem eventually_fits (K : ℕ) {η : ℝ} (pos : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ (C : Cover X) (M : C.Cx) {Z} (u : Z ⟶ C.Γ.sp C.Rel) (v : Z ⟶ coh 0 M),
    size C.p M ≤ 1 → (∀ ⦃D⦄, Dom C.A (((d + 2) * (K + 8) : ℝ) • C.p) D → Frame.irreg M D ≤ ε) →
    (∀ ⦃D⦄, C.InNefDegreeRange 0 (K + d + 4) D → isoError (u.app D) + isoError (v.app D) ≤ ε) → C.Fits K η := by
  obtain ⟨ζ, ⟨ζ0, ζ1⟩, tiny⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos)
    ((((continuous_const_mul (growth d K)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const (half_pos pos))).exists
  have lim (c : ℝ) := (((continuous_const_mul c).tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const pos
  filter_upwards [self_mem_nhdsWithin, lim 4, lim (2 * (slack d ⌈1 / ζ⌉₊ + 4)), lim (2 * (2 ^ (d + 1) * (d + 2))), lim (2 ^ (d + 1) * (d + 2) + 2 * (d + 2))]
    with ε (ε0 : 0 < ε) _ _ _ _ C M Z u v one reg near
  have d0 := d.cast_nonneg (α := ℝ); have K0 := K.cast_nonneg (α := ℝ)
  have wide : (K + 4 + (d + 2) : ℝ) ≤ (d + 2) * (K + 8) := by nlinarith only [d0, K0]
  have len {D} (m : C.InNefDegreeRange 0 (K + 4) D) : |C.image D 0 - len ((coh 0 M).obj D)| ≤ ε := by
    grw [← near m.mono, ← abs_len_sub_le, ← abs_len_sub_le, C.finite.len_sp_obj_eq_toReal, Cover.image_zero, abs_sub_comm (len (Z.obj D))]; exact abs_sub_le ..
  have flaw {D g} (am : IsAmple C.A g) (m : C.InNefDegreeRange 0 (K + 4) D) (w : C.InNefDegreeRange 0 (K + 4) g) : Ranks.koszulHomologyLength₃ am.axes (coh 0 M) D ≤ 2 ^ (d + 1) * ((d + 2) * ε) := by
    refine (Ranks.defect_coh_le_sum_irreg M).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ ε fun n l => reg ?_).trans (by simp)) (by simp))
    replace l : (n : ℝ) ≤ d + 1 := mod_cast Finset.mem_range_succ_iff.1 l
    exact ((m.add (w.smul n.cast_nonneg)).mono (w' := 0) (by simp) (by nlinarith only [l, d0, K0])).dom.congr rfl (by rw [IsAmple.axes_h]; module)
  refine ⟨fun D m => by linarith [abs_le.1 (len m), cost_length_coh_zero_le C.ample.nef one m.dom], fun D D' ξ m n p l e => ?_, fun A D D' l m n am => ?_, fun D m => ?_⟩
  · have k := abs_le.1 (abs_len_le C.ample reg one m.dom wide l e p.le)
    have := mul_nonneg (mul_nonneg (cost_twist_constant_pos d (K + 4)).le d0) p.le
    rw [add_sub_cancel] at k
    rw [growth, abs_le]; constructor <;> linarith [abs_le.1 (len m), abs_le.1 (len n)]
  · obtain ⟨T, f, k⟩ := C.exists_across l u v
    have a := abs_le.1 (k D); have b := (le_of_abs_le (k D')).trans (mul_le_mul_of_nonneg_left (near n.mono) zero_le_two); have c := near m.mono
    refine ⟨?_, fun ξ p l e => ?_⟩
    · have e := Ranks.rank_earlier (𝔸 := am.axes) (c := D) f
      rw [IsAmple.axes_h, add_sub_cancel] at e
      linarith [mul_le_mul_of_nonneg_left b d0, flaw am m ⟨by simpa using am.nef, by convert add_mem n.2 m.nef using 1; module⟩]
    have e := macaulay_rank_bound C.ample reg one m.dom wide (max_le l ζ1.le) (e.of_le C.ample.nef (le_max_left ..)) (by positivity)
      ((one_div_le_one_div_of_le ζ0 (le_max_right ..)).trans (Nat.le_ceil _)) am f
    rw [add_sub_cancel, ← growth] at e
    linarith [mul_le_mul_of_nonneg_left (max_le_add_of_nonneg p.le ζ0.le) (@growth_pos d K).le]
  have s := Finset.sum_le_card_nsmul (.range (d + 2)) _ ε fun n l => near (D := D + n • C.ample.axes.h) <| by
    replace l : (n : ℝ) ≤ d + 1 := mod_cast Finset.mem_range_succ_iff.1 l
    exact ((m.add (C.mem_interval_p.smul n.cast_nonneg)).mono (by simp)).congr (by rw [IsAmple.axes_h]; module)
  simp only [Finset.sum_add_distrib, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at s
  linarith [abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := C.ample.axes) (c := D) u), abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := C.ample.axes) (c := D) v), flaw C.ample m.mono C.mem_interval_p.mono,
    mul_le_mul_of_nonneg_left s (pow_nonneg zero_le_two (d + 1))]

end FormsAsCovers.Summit.Robustness.Inner
