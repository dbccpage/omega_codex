import Gln.GaussianModel.FormsAsCovers.ShearedStability.Defs
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Main
import Gln.GaussianModel.Ramanujan.Stability.Rigidity
import Gln.GaussianModel.Ramanujan.Stability.Milnor

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ ρ : Stability D} {t t' : D → ℝ} {a b d C C' η : ℝ}

theorem rank_eq_proj (σ : Stability D) : rank σ = σ.proj 0 := by ext; simp [rank, Stability.proj]

theorem rank_additive (σ : Stability D) : TriAdditive (rank σ) := rank_eq_proj σ ▸ σ.proj_additive 0

theorem isTest_proj (σ : Stability D) (θ : ℝ) : IsTest σ (σ.proj θ) 1 :=
  ⟨σ.proj_additive θ, fun E => by simpa using (σ.abs_proj_le θ E).trans (σ.norm_Z_le E)⟩

theorem isTest_rank (σ : Stability D) : IsTest σ (rank σ) 1 := rank_eq_proj σ ▸ isTest_proj σ 0

theorem proj_le_mass (σ : Stability D) (θ : ℝ) (E : D) : σ.proj θ E ≤ σ.mass E := (σ.proj_le θ E).trans (σ.norm_Z_le E)

namespace IsTest

theorem le (h : IsTest σ t a) (E : D) : t E ≤ a * σ.mass E := le_of_abs_le (h.bound E)

theorem ge (h : IsTest σ t a) (E : D) : -(a * σ.mass E) ≤ t E := neg_le_of_abs_le (h.bound E)

theorem mono (h : IsTest σ t a) (l : a ≤ b) : IsTest σ t b := ⟨h.1, fun E => (h.2 E).trans (mul_le_mul_of_nonneg_right l (σ.mass_nonneg E))⟩

theorem add (h : IsTest σ t a) (k : IsTest σ t' b) : IsTest σ (fun E => t E + t' E) (a + b) :=
  ⟨h.1.add k.1, fun E => (abs_add_le ..).trans (by linarith [h.2 E, k.2 E])⟩

theorem sub (h : IsTest σ t a) (k : IsTest σ t' b) : IsTest σ (fun E => t E - t' E) (a + b) :=
  ⟨h.1.sub k.1, fun E => (abs_sub ..).trans (by linarith [h.2 E, k.2 E])⟩

theorem const_mul (h : IsTest σ t a) (c : ℝ) : IsTest σ (fun E => c * t E) (|c| * a) :=
  ⟨h.1.const_mul c, fun E => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.2 E) (abs_nonneg c)⟩

theorem of_comparable (h : IsTest σ t a) (p : 0 ≤ a) (c : Comparable σ τ C) : IsTest τ t (a * C) :=
  ⟨h.1, fun E => by grw [h.2 E, c.ge E, mul_assoc]⟩

end IsTest

theorem Comparable.symm (h : Comparable σ τ C) : Comparable τ σ C := ⟨h.2, h.1⟩

theorem Comparable.trans (h : Comparable σ τ C) (k : Comparable τ ρ C') (p : 0 ≤ C) (p' : 0 ≤ C') : Comparable σ ρ (C * C') :=
  ⟨fun E => by grw [k.1 E, h.1 E]; linarith, fun E => by grw [h.2 E, k.2 E]; linarith⟩

theorem IsComplete.of_turns (c : IsComplete σ) (t : σ.Turns τ.toSlicing id η) (h : Comparable σ τ C) : IsComplete τ :=
  (Complete.of_turns c t).of_le τ.isNorm h.2 h.1

theorem isNorm_mul {μ : D → ℝ} (h : IsNorm μ) (p : 0 < a) : IsNorm fun E => a * μ E :=
  ⟨fun t => by grw [h.1 t, mul_add], fun _ => by rw [h.2], by simp [p.ne', h.3]⟩

open Straightening in
theorem exists_deform (c : IsComplete σ) {Z : D → ℂ} (add : TriAdditive Z) (l : d ∈ Icc 0 (1 / 4)) (h : ∀ E, ‖Z E - σ.Z E‖ ≤ d * σ.mass E) :
    ∃ τ : Stability D, τ.Z = Z ∧ IsComplete τ ∧ σ.Turns τ.toSlicing id (2 * d) ∧ Comparable σ τ 2 := by
  obtain ⟨p, l⟩ := l
  have := pi_gt_three; have := pi_lt_d2
  have h' E : ‖Z E - σ.Z E‖ ≤ 1 / 4 * σ.mass E := (h E).trans (mul_le_mul_of_nonneg_right l (σ.mass_nonneg E))
  have le E : ‖Z E‖ ≤ 5 / 4 * σ.mass E := by linarith [h' E, σ.norm_Z_le E, norm_sub_norm_le (Z E) (σ.Z E)]
  have near θ E : σ.proj θ E - 1 / 4 * σ.mass E ≤ re θ (Z E) := by
    have e : re θ (Z E) = re θ (Z E - σ.Z E) + σ.proj θ E := by rw [← σ.re_Z, ← re_add, sub_add_cancel]
    linarith [neg_le_of_abs_le ((abs_re_le (θ := θ)).trans (h' E))]
  let S : Sketch D :=
  { ρ := σ, μ := fun E => 5 / 4 * σ.mass E, Z := Z, φ := π / 3
    complete := c.of_le (c := 1) (isNorm_mul σ.isNorm (by norm_num)) (fun E => by linarith [σ.mass_nonneg E]) fun _ => le_rfl
    additive := add
    nonneg := by angles
    lt := by angles
    norm_le := le
    le_re {θ w E} b k := by
      rcases le_total w 0 with o | o
      · simp [σ.mass_zero (b.isZero), add.zero b.isZero]
      have s := sin_nonneg_of_nonneg_of_le_pi o (by angles)
      have c := cos_nonneg_of_mem_Icc (x := w) ⟨by angles, by angles⟩
      have : 5 / 4 * cos (w + π / 3) ≤ cos w - 1 / 4 := by
        rw [cos_add, cos_pi_div_three, sin_pi_div_three]
        have : 1 ≤ √3 := by simp
        have : 1 ≤ sin w + cos w := by nlinarith [sin_sq_add_cos_sq w]
        nlinarith
      nlinarith [near θ E, σ.mass_mul_cos_le b (by angles), σ.mass_nonneg E] }
  have small E : σ.mass ((𝟭 D).obj E) ≤ 1 * S.μ E := show σ.mass E ≤ 1 * (5 / 4 * σ.mass E) by linarith [σ.mass_nonneg E]
  have W θ : S.Window θ :=
  { P := _, Q := _, β := 11 / 10, γ := 6 / 5, r := fun E => 5 * σ.proj θ E
    lt := show π / 3 < _ by angles
    nonneg := by angles
    le := by angles
    closedP := (σ.closed_below (θ + 11 / 10)).comap (U := 𝟭 D) one_pos small
    closedQ := (σ.closed_above (θ - 11 / 10)).comap (U := 𝟭 D) one_pos small
    of_below h := h
    of_above h _ _ := h.mono
    below h := h.mono
    above h := h _ (by angles)
    additive := (σ.proj_additive θ).const_mul 5
    le_r {E} h := show 5 / 4 * σ.mass E ≤ _ by
      nlinarith [σ.mass_mul_cos_le h (by angles), one_sub_sq_div_two_le_cos (x := 6 / 5), σ.mass_nonneg E] }
  have t : σ.Turns (S.stability W).toSlicing id (2 * d) := by
    refine Stability.rigid (β := 2 * π / 3) (S.turns W (show π / 3 < _ by angles)) (fun E => (norm_sub_rev ..).trans_le (h E)) (by angles) p ?_
    rw [Stability.rigidBound, min_eq_left (by angles), show 2 * π / 3 / 2 = π / 3 by ring, cos_pi_div_three]
    linarith [sin_pi_div_six ▸ sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := 1) (by angles) (by angles) (by angles)]
  have m : Comparable σ (S.stability W) 2 := by
    refine ⟨fun E => ?_, (S.stability W).le_mass_of_thin (w := 1 / 10) (by norm_num) (fun _ _ _ _ t => σ.isNorm.le_add t.1) fun θ E b => ?_⟩
    · have : (S.stability W).mass E * _ ≤ _ := σ.mass_le_of_turns (F := id) (fun _ _ _ t => t) (t.mono (ε' := 1 / 2)) ⟨by angles, by angles⟩ le E
      nlinarith [one_sub_sq_div_two_le_cos (x := 1 / 2), σ.mass_nonneg E, (S.stability W).mass_nonneg E]
    · have : re θ (Z E) ≤ _ := le_of_abs_le (abs_re_le.trans ((S.stability W).norm_Z_le E))
      nlinarith [σ.mass_mul_cos_le (E := E) (θ := θ) (w := 3 / 5) (t.symm.between b).mono (by angles), near θ E,
        one_sub_sq_div_two_le_cos (x := 3 / 5), σ.mass_nonneg E]
  exact ⟨_, rfl, c.of_turns t m, t, m⟩

theorem IsTest.exists_deform (h : IsTest σ t d) (c : IsComplete σ) (l : d ∈ Icc 0 (1 / 4)) :
    ∃ τ : Stability D, (∀ E, τ.Z E = σ.Z E + t E) ∧ IsComplete τ ∧ σ.Turns τ.toSlicing id (2 * d) ∧ Comparable σ τ 2 :=
  (Shear.exists_deform c (Z := fun E => σ.Z E + t E) (σ.additive.add (h.1.map Complex.ofRealHom.toAddMonoidHom)) l
    (by simpa using h.2)).imp fun _ k => ⟨congrFun k.1, k.2⟩

end FormsAsCovers.Shear
