import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationDetermination

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Hall.Angles.Ordinary renaming Action → Acts
open Products.Spans (Seeds)
open Transport Transport.Frame Robustness.Ranks RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero)
open Language.Thick (coh len_coh)

def Beside {r} {i : Case r} (δ : ℝ) (Q Q' : i.𝔸.Mod i.c.R) : Prop := ∃ O S S', IsExt S Q O ∧ IsExt S' Q' O ∧ ‖S‖ ≤ δ ∧ ‖S'‖ ≤ δ

set_option maxHeartbeats 800000 in
theorem exists_nested_extensions (r : ℕ) [NeZero r] : ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∃ w > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ i : Case r, ∃ 𝒩 : i.𝔸.Mod i.c.R → Prop,
    (∀ m, RegularisesNarrowComplexes i steps w {X | 𝒩 X ∧ ‖X‖ ≤ m}) ∧ (∀ E, Regular i.A ((N : ℝ) • i.𝔸.h) E → 𝒩 E) ∧ ∀ {P E Q δ}, IsExt P E Q → 𝒩 E →
      (∀ n : ℤ, |n| ≤ N → irreg P (n • i.𝔸.h) ≤ δ ∧ irreg Q (n • i.𝔸.h) ≤ δ) → ∃ P' Q', IsExt P' E Q' ∧ 𝒩 P' ∧ 𝒩 Q' ∧
        ∃ O O' S S', (IsExt S Q O ∧ IsExt S' Q' O ∧ ‖S‖ ≤ C * δ ∧ ‖S'‖ ≤ C * δ) ∧ IsExt P O' S ∧ IsExt P' O' S' := by
  obtain zero | ⟨steps, ne, w, w0, C, C0, K, main⟩ := exists_smooth r
  · refine ⟨[], by simp, 1, one_pos, 0, le_rfl, 0, fun i => ⟨fun _ => True, fun _ S _ ε p => ⟨[], 1, one_pos, .nil, fun _ _ _ _ => ?_⟩, by simp, fun {P E Q _} t _ _ =>
      ⟨P, Q, t, trivial, trivial, Q, E, Q, Q, ⟨.zero_id (zero i Q) Q, .zero_id (zero i Q) Q, by simp [FinPart.isNorm.zero (zero i Q)]⟩, t, t⟩⟩⟩
    rw [side_eq_zero fun j _ => Large.isZero_iff.1 (FinPart.isZero_iff.1 (zero i _)) _ j]; linarith
  obtain ⟨q, -, D, D1, range⟩ := exists_range r 0
  have c0 := cost_twist_constant_pos r (q + K)
  obtain ⟨c, hc⟩ : ∃ c, c = 4000 * (C * (cost r (q + K) * (D * D))) := ⟨_, rfl⟩
  have : 0 ≤ c := by rw [hc]; positivity
  refine ⟨steps, ne, w, w0, C * (8000 * c), by positivity, q + K, fun i => ?_⟩
  obtain ⟨τ, mass, lo, hi, smooth, -⟩ := main i
  refine ⟨_, smooth, fun E reg => ?_, fun {P E Q δ} t band near => ?_⟩
  · have lacks (b) : Lacks i b K E := fun a l j m => reg (.of_abs i.A.mem (l.trans (by simp))) j (by cases b; exacts [ne_of_lt m, ne_of_gt m])
    exact ⟨(hi _ (lacks _)).mono, (lo _ (lacks _)).mono⟩
  obtain ⟨ρ, k⟩ := range i .polar
  have δ0 := (irreg_nonneg ..).trans (near 0 (by positivity)).1
  have dom {n : ℤ} (l : |n| ≤ q + K) : Dom i.A ((q + K : ℝ) • i.𝔸.h) (-(n • i.𝔸.h)) := (Dom.of_abs (x := n) i.A.mem (mod_cast l)).neg.congr rfl
  have cut (n : ℤ) θ (X) := ((ρ.isExt θ ((tw _ _ (n • i.𝔸.h)).obj X)).map (tw _ _ (-(n • i.𝔸.h)))).iso₂ (twAdd (add_neg_cancel _) X ≪≫ twZero rfl X)
  have high : τ.mass (τ.hi (1 / 5) P) ≤ c * δ := by
    grw [hi_ext τ (cut (-(q + K)) (1 / 10) P) (1 / 10) (1 / 5), τ.mass_hi_eq_zero.2 (lo _ fun a l j p => (cohomologyLength_twist₂ ..).trans (k.no_pos (ρ.below_lo ..).mono
      (by convert (Dom.of_abs i.A.mem l).1 using 1; rw [Language.Rich.deg_eq]; module) p)), τ.mass_hi_le, (mass _).1, ← size_polar,
      size_tw i.A.mem (dom (by rw [abs_le]; omega)), k.le_mass, k.hi_le (η := δ) fun n m => ?_, hc]
    · linarith only
    · refine le_trans (le_of_eq ?_) (pos_le_irreg.trans (near (n + -(q + K)) (by rw [Finset.mem_Icc] at m; rw [abs_le]; omega)).1)
      simp [side, add_smul]
  have low : τ.mass (τ.lo (-(1 / 5)) Q) ≤ c * δ := by
    grw [lo_ext τ (cut K (-(1 / 10)) Q) (-(1 / 10)) (-(1 / 5)), add_comm, τ.mass_lo_eq_zero.2 (hi _ fun a l j p => (cohomologyLength_twist₂ ..).trans (k.clean (ρ.above_hi ..).mono
      (by convert (Dom.of_abs i.A.mem l).2 using 1; rw [Language.Rich.deg_eq]; module) j p)), τ.mass_lo_le, (mass _).1, ← size_polar,
      size_tw i.A.mem (dom (by rw [abs_le]; omega)), k.le_mass, k.lo_le (η := δ) fun n m => ?_, hc]
    · linarith only
    · refine le_trans (le_of_eq ?_) (neg_le_irreg.trans (near (n + K) (by rw [Finset.mem_Icc] at m; rw [abs_le]; omega)).2)
      simp [side, add_smul]
  obtain ⟨O, t₁, t₂⟩ := t.assoc' (τ.isExt (-(1 / 5)) Q)
  obtain ⟨Q', t₃, t₄⟩ := (τ.isExt (1 / 4) O).assoc t₂
  have above : τ.above (-(1 / 4)) Q' := t₄.above₂ (τ.above_hi ..).mono (τ.above_hi ..).mono
  have := pi_gt_three
  refine ⟨_, Q', t₃, ⟨t₃.above₁ band.1 above, τ.below_lo ..⟩, ⟨above, t₃.below₃ (τ.below_lo ..) band.2⟩, _, _, _, _, ⟨τ.isExt .., t₄, ?_, ?_⟩, t₁, τ.isExt ..⟩
  · grw [(mass _).2, low]; nlinarith only [mul_nonneg C0 (mul_nonneg ‹0 ≤ c› δ0)]
  · grw [(mass _).2, hi_ext τ t₁ (1 / 5) (1 / 4), high, τ.mass_hi_le, low]; linarith only

theorem exists_carry (r : ℕ) [NeZero r] : ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∃ w > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ (i : Case r) {X Y E Z Q : i.𝔸.Mod i.c.R} {δ},
    IsExt Y E Z → IsExt X Y Q → Regular i.A ((N : ℝ) • i.𝔸.h) E → (∀ n : ℤ, |n| ≤ N → ∀ T ∈ [X, Y, Z, Q], irreg T (n • i.𝔸.h) ≤ δ) →
    ∃ X' Y' Z' Q', IsExt Y' E Z' ∧ IsExt X' Y' Q' ∧ Beside (C * δ) Q Q' ∧ RegularisesNarrowComplexes i steps w {X', Y', Z', Q'} := by
  obtain ⟨steps, ne, w, w0, C, C0, N, main⟩ := exists_nested_extensions r
  have c0 := cost_twist_constant_pos r N
  refine ⟨steps, ne, w, w0, C * (2 + cost r N * C), by positivity, N, fun i X Y E Z Q δ outer inner reg near => ?_⟩
  simp only [List.forall_mem_cons] at near
  obtain ⟨𝒩, smooth, start, move⟩ := main i
  obtain ⟨Y', Z', first, y, z, -, O, S, S', ⟨-, -, s, s'⟩, t, t'⟩ := move outer (start E reg) fun n l => ⟨(near n l).2.1, (near n l).2.2.1⟩
  obtain ⟨Q₁, u, u'⟩ := inner.assoc t
  obtain ⟨X₁, v, v'⟩ := t'.inv.assoc' u
  obtain ⟨X', Q', second, x, q, O, -, T, T', ⟨a, b, c, d⟩, -⟩ := move (δ := (1 + cost r N * C) * δ) v' y fun n l => by
    have row {S : i.𝔸.Mod i.c.R} (s : ‖S‖ ≤ C * δ) : Tests.Mods.row S (n • i.𝔸.h) ≤ cost r N * (C * δ) := by
      grw [row_le (K := N) i.A.mem ((Dom.of_abs (x := n) i.A.mem (mod_cast l)).congr rfl), size_polar, s]
    exact ⟨by linarith only [irreg_ext v (n • i.𝔸.h), (irreg_le_row (S'⟦(-1 : ℤ)⟧) _).trans_eq ((isSize_row (n • i.𝔸.h)).shift ..), row s', (near n l).1],
      by linarith only [irreg_ext u' (n • i.𝔸.h), irreg_le_row S (n • i.𝔸.h), row s, (near n l).2.2.2.1]⟩
  obtain ⟨m, le⟩ := ((toFinite {X', Y', Z', Q'}).eventually_all.2 fun T _ => eventually_ge_atTop ‖T‖).exists
  obtain ⟨U, e, a⟩ := u'.inv.assoc' a
  replace e := FinPart.isNorm.le_add e
  rw [FinPart.isNorm.shift] at e
  refine ⟨X', Y', Z', Q', first, second, ⟨O, U, T', a, b, by linarith only [e, s, c], by linarith only [d, s, (size_nonneg i.𝔸.h S).trans_eq (size_polar ..)]⟩, fun S fits ε p => ?_⟩
  obtain ⟨V, n, n0, made, h⟩ := smooth m S fits ε p
  exact ⟨V, n, n0, made, fun T mem => h T ⟨by obtain rfl | rfl | rfl | rfl := mem <;> assumption, le T mem⟩⟩

end FormsAsCovers.Summit.Strong.Defect
