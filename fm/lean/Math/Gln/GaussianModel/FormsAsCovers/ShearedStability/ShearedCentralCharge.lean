import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation
import Gln.GaussianModel.Ramanujan.Descent.GenericCuts

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ ρ : Stability D} {δ δ' t μ : D → ℝ} {a b β β' C : ℝ} {A B E : D}

theorem proj_top (σ : Stability D) (E : D) : σ.proj (π / 2) E = (σ.Z E).im := by simp [Stability.proj]

theorem proj_bot (σ : Stability D) (E : D) : σ.proj (-(π / 2)) E = -(σ.Z E).im := by simp [Stability.proj]

theorem rank_nonneg (h : InHeart σ E) : 0 ≤ rank σ E := rank_eq_proj σ ▸ σ.proj_nonneg h.mono

theorem rank_le_mass (σ : Stability D) (E : D) : rank σ E ≤ σ.mass E := by simpa using (isTest_rank σ).le E

theorem mass_le_rank (h : σ.Between (-(π / 2) + β) (π / 2 - β) E) (l : β ∈ Icc 0 (π / 2)) : β * σ.mass E ≤ 2 * rank σ E := by
  have k := σ.mass_mul_cos_le (θ := 0) (w := π / 2 - β) h.mono (by linarith [l.1, pi_pos])
  have s := mul_le_sin l.1 l.2
  have : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
  rw [cos_pi_div_two_sub, ← rank_eq_proj] at k
  nlinarith [σ.mass_nonneg E, mul_le_mul_of_nonneg_right this l.1]

theorem le_mass_of_heart (n : IsNorm μ) (h : ∀ E, InHeart σ E → μ E ≤ C * σ.mass E) (E : D) : μ E ≤ C * σ.mass E := by
  refine σ.le_mass_of_thin pi_pos (fun _ _ _ _ t => n.le_add t.1) (fun θ E b => ?_) E
  obtain ⟨j, ⟨x, y⟩, -⟩ := existsUnique_add_zsmul_mem_Ico pi_pos (π / 2) θ
  rw [zsmul_eq_mul] at x y
  have u := h _ ((b.above.between_lo (π / 2 + j * π)).shift j)
  have v := h _ ((b.below.between_hi (π / 2 + j * π)).shift (j + 1))
  rw [n.shift, σ.mass_shift] at u v
  grw [n.le_add (σ.isExt (π / 2 + j * π) E), u, v, ← mul_add, σ.mass_lo_add_hi]

namespace IsShear

theorem refl (σ : Stability D) : IsShear σ σ (σ.proj (π / 2)) := ⟨fun _ => rfl, fun E => (proj_top σ E).symm, fun _ => .rfl⟩

variable (h : IsShear σ τ δ)
include h

theorem symm : IsShear τ σ (σ.proj (π / 2)) := ⟨fun E => (h.re E).symm, (refl σ).im, fun E => (h.below E).symm⟩

theorem trans (k : IsShear τ ρ δ') : IsShear σ ρ δ' := ⟨fun E => (k.re E).trans (h.re E), k.im, fun E => (k.below E).trans (h.below E)⟩

theorem proj (θ : ℝ) (E : D) : τ.proj θ E = cos θ * rank σ E + sin θ * δ E := by rw [← h.re, ← h.im]; rfl

theorem isTest : IsTest τ δ 1 := by convert isTest_proj τ (π / 2); ext; simp [h.proj]

theorem below_iff (j : ℤ) {θ : ℝ} (e : θ = π / 2 + j * π := by push_cast; ring) : τ.below θ E ↔ σ.below θ E := by
  rw [e, ← below_shift, ← below_shift, h.below]

theorem above_iff (j : ℤ) {θ : ℝ} (e : θ = π / 2 + j * π := by push_cast; ring) : τ.above θ E ↔ σ.above θ E := by
  simp only [Slicing.above_iff, h.below_iff j e]

theorem heart : InHeart τ E ↔ InHeart σ E :=
  ⟨fun k => ⟨(h.above_iff (-1)).1 k.1, (h.below E).1 k.2⟩, fun k => ⟨(h.above_iff (-1)).2 k.1, (h.below E).2 k.2⟩⟩

theorem raises : σ.Raises τ.toSlicing id π := fun θ E b => by
  obtain ⟨j, ⟨x, y⟩, -⟩ := existsUnique_add_zsmul_mem_Ico pi_pos (π / 2) θ
  rw [zsmul_eq_mul] at x y
  exact ((h.below_iff j rfl).2 (b.mono x)).mono y.le

theorem turns : σ.Turns τ.toSlicing id π := ⟨h.raises, raises_id_iff.1 h.symm.raises⟩

theorem unique (k : IsShear σ ρ δ) : τ = ρ :=
  Stability.eq_of_turns (h.symm.trans k).turns (funext fun E => Complex.ext ((h.re E).trans (k.re E).symm) ((h.im E).trans (k.im E).symm))

theorem mass_le (e : InHeart σ E) (k : ∀ A B, IsExt A E B → InHeart σ A → InHeart σ B → -b ≤ δ A) : τ.mass E ≤ rank σ E + δ E + 2 * b := by
  replace e := h.heart.2 e
  have u := mass_le_quadrant τ (e.above.between_lo 0) (by ring)
  have v := mass_le_quadrant τ (e.below.between_hi 0) (by ring)
  simp only [proj_bot, proj_top, h.im, ← rank_eq_proj, h.re] at u v
  linarith [k _ _ (τ.isExt 0 E) (h.heart.1 (e.lo 0)) (h.heart.1 (e.hi 0)), τ.mass_lo_add_hi 0 E, rank_additive σ (τ.isExt 0 E), h.isTest.1 (τ.isExt 0 E)]

theorem lo_le (t : IsExt A E B) (a : σ.below (π / 2) A) (b : σ.above (-(π / 2)) B) : δ (τ.lo 0 E) ≤ δ A := by
  simpa [h.proj] using τ.proj_lo_le (a := 0) t ((h.below A).2 a).mono ((h.above_iff (θ := -(π / 2)) (-1)).2 b).mono

theorem le_mass (t : IsExt A E B) (a : InHeart σ A) (b : InHeart σ B) : -δ A ≤ τ.mass E ∧ δ B ≤ τ.mass E := by
  have := h.lo_le t a.2 b.1
  exact ⟨by linarith [h.isTest.ge (τ.lo 0 E), τ.mass_lo_le 0 E],
    by linarith [h.isTest.le (τ.hi 0 E), τ.mass_hi_le 0 E, h.isTest.1 t, h.isTest.1 (τ.isExt 0 E)]⟩

theorem mass_le_div_mul_sheared_mass (s : Steep σ δ β) (l : β ∈ Ioc 0 (1 / 2)) (E : D) : σ.mass E ≤ 4 / β * τ.mass E := by
  obtain ⟨p, l⟩ := l
  have := pi_gt_three
  refine le_mass_of_heart σ.isNorm (fun E e => ?_) E
  replace e := h.heart.1 e
  have u := s ((e.above.between_lo (-(π / 2) + β)).shift (-1))
  have c := σ.cuts_lo (a := -(π / 2) + β) (b := π / 2 - β) (by angles) E
  rw [σ.mass_shift, h.isTest.1.shift_neg_one] at u
  rw [div_mul_eq_mul_div, le_div_iff₀ p, ← σ.mass_lo_add_hi (π / 2 - β) E, σ.mass_cuts c]
  linarith [s (e.below.between_hi (π / 2 - β)).mono, mass_le_rank (σ.between_slice (-(π / 2) + β) (π / 2 - β) E) ⟨p.le, by angles⟩,
    (h.le_mass (σ.isExt (-(π / 2) + β) E) (e.lo _) (e.hi _)).1, (h.le_mass (σ.isExt (π / 2 - β) E) (e.lo _) (e.hi _)).2, rank_additive σ c.1,
    rank_additive σ (σ.isExt (π / 2 - β) E), rank_nonneg (e.lo (-(π / 2) + β)), rank_nonneg (e.hi (π / 2 - β)), rank_le_mass τ E, h.re E]

theorem new_mass_le (t : IsTest σ δ a) (o : 0 ≤ a) (s : Steep σ δ β) (l : β ∈ Ioc 0 (1 / 2)) (E : D) : τ.mass E ≤ 7 * (1 + a) / β * σ.mass E := by
  obtain ⟨p, l⟩ := l
  have := pi_gt_three
  refine le_mass_of_heart τ.isNorm (fun E e => (h.mass_le (b := a * (3 * σ.mass E / β)) e fun A B k x y => ?_).trans ?_) E
  · have c := σ.cuts_lo (a := 0) (b := π / 2 - β) (by angles) A
    have m : σ.mass (σ.lo (π / 2 - β) A) ≤ 3 * σ.mass E / β := by
      have r : rank σ (σ.lo 0 A) + rank σ (σ.slice 0 (π / 2 - β) A) ≤ σ.mass E := by
        linarith [rank_additive σ c.1, rank_additive σ (σ.isExt (π / 2 - β) A), rank_additive σ k, rank_nonneg y,
          rank_nonneg (x.hi (π / 2 - β)), rank_le_mass σ E]
      have u : σ.mass (σ.lo 0 A) ≤ 2 * σ.mass E := by
        linarith [rank_eq_proj σ ▸ mass_le_quadrant σ (x.above.between_lo 0) (by ring), rank_nonneg ((x.lo (π / 2 - β)).hi 0),
          σ.rk_eq_proj (θ := -(π / 2)) (x.above.between_lo 0).mono, σ.rk_lo_le (-(π / 2)) 0 A, σ.rk_le₁ k (-(π / 2)),
          σ.rk_of_above (θ := -(π / 2) - π) y.1, σ.rk_le_mass (-(π / 2)) E]
      rw [le_div_iff₀ p, σ.mass_cuts c]
      nlinarith [mass_le_rank (β := β) (σ.between_slice 0 (π / 2 - β) A).mono ⟨p.le, by angles⟩, rank_nonneg (x.lo 0), σ.mass_nonneg (σ.lo 0 A)]
    linarith [t.1 (σ.isExt (π / 2 - β) A), t.ge (σ.lo (π / 2 - β) A), mul_le_mul_of_nonneg_left m o, s (x.below.between_hi (π / 2 - β)).mono,
      mul_nonneg p.le (σ.mass_nonneg (σ.hi (π / 2 - β) A))]
  · have m := σ.mass_nonneg E
    grw [rank_le_mass, t.le E]
    field_simp
    nlinarith [mul_nonneg o m]

theorem comparable (t : IsTest σ δ a) (o : 0 ≤ a) (s : Steep σ δ β) (l : β ∈ Ioc 0 (1 / 2)) : Comparable σ τ (7 * (1 + a) / β) :=
  ⟨h.new_mass_le t o s l, fun E => (h.mass_le_div_mul_sheared_mass s l E).trans (by have := l.1; have := τ.mass_nonneg E; gcongr; linarith)⟩

end IsShear

theorem below_of_rank_eq (t : σ.Turns τ.toSlicing id 1) (e : ∀ E, rank τ E = rank σ E) (h : σ.below (π / 2) E) : τ.below (π / 2) E := by
  have := pi_gt_three
  refine isZero_hi.1 (by_contra fun n => ?_)
  have p := τ.proj_pos (E := τ.hi (π / 2) E) (θ := 0 + π) (b := π / 2 + 1) ((t.below h).between_hi _).mono n
  rw [τ.proj_add_pi, ← rank_eq_proj, e] at p
  linarith [rank_nonneg (σ := σ) (E := τ.hi (π / 2) E) ⟨(t.symm.above (τ.above_hi (π / 2) E)).mono,
    (τ.isExt (π / 2) E).below₃ (t.symm.below (τ.below_lo (π / 2) E)) h⟩]

theorem exists_shear (c : IsComplete σ) (t : IsTest σ δ a) (p : 0 ≤ a) (s : Steep σ δ β) (l : β ∈ Ioc 0 (1 / 2)) :
    ∃ τ : Stability D, IsShear σ τ δ ∧ IsComplete τ ∧ Comparable σ τ (7 * (1 + a) / β) := by
  have β₀ := l.1; have β₁ := l.2; have := pi_gt_three
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * (a + 1) / β)
  have N₀ : (0 : ℝ) < N := lt_trans (by positivity) hN
  suffices ∀ k ≤ N, ∃ τ, IsShear σ τ (fun E => σ.proj (π / 2) E + k / N * (δ E - σ.proj (π / 2) E)) ∧ IsComplete τ by
    obtain ⟨τ, h, c⟩ := this N le_rfl
    replace h : IsShear σ τ δ := by simpa [N₀.ne'] using h
    exact ⟨τ, h, c, h.comparable t p s l⟩
  intro k le
  induction k with
  | zero => exact ⟨σ, by simpa using IsShear.refl σ, c⟩
  | succ k ih =>
    obtain ⟨τ, h, c⟩ := ih (by omega)
    have m := h.mass_le_div_mul_sheared_mass (β := β) (fun E b => by
      have u : (k / N : ℝ) ≤ 1 := (div_le_one N₀).2 (mod_cast by omega)
      have v : β * σ.mass E ≤ σ.proj (π / 2) E := by
        have : β ≤ cos β := by nlinarith [one_sub_sq_div_two_le_cos (x := β)]
        nlinarith [σ.mass_mul_cos_le b (by angles), σ.mass_nonneg E]
      nlinarith [s b, show (0 : ℝ) ≤ k / N by positivity]) l
    have d := (t.sub (isTest_proj σ (π / 2))).const_mul (1 / N)
    obtain ⟨ρ, z, c', u, -⟩ := exists_deform c (d := 1 / 4) (Z := fun E => τ.Z E + .I * (1 / N * (δ E - σ.proj (π / 2) E) : ℝ))
      (τ.additive.add ((d.1.map Complex.ofRealHom.toAddMonoidHom).const_mul _)) (by norm_num) fun E => by
        have := τ.mass_nonneg E
        rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs]
        grw [d.2 E, m E, abs_of_pos (by positivity), ← hN]
        field_simp; linarith
    have re E : rank ρ E = rank τ E := by simp [rank, z]
    refine ⟨ρ, h.trans ⟨re, fun E => ?_, fun E => ⟨below_of_rank_eq u.symm.mono fun E => (re E).symm, below_of_rank_eq u.mono re⟩⟩, c'⟩
    simp only [z, Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, h.im]; push_cast; ring

namespace Steep

theorem mono (h : Steep σ δ β) (l : β' ≤ β) : Steep σ δ β' := fun E b => (mul_le_mul_of_nonneg_right l (σ.mass_nonneg E)).trans (h b.mono)

theorem add (h : Steep σ δ β) (p : 0 ≤ β) (k : IsTest σ t (β / 2)) : Steep σ (fun E => δ E + t E) (β / 2) :=
  fun E b => by linarith [h (E := E) b.mono, k.ge E]

theorem affine (h : Steep σ δ β) (p : 0 ≤ β) {l ω : ℝ} (k : |l| ≤ b) (o : ω ∈ Ioc 0 1) : Steep σ (fun E => (δ E - l * rank σ E) / ω) (β / (1 + b)) := by
  intro E e
  have b₀ := (abs_nonneg l).trans k
  have m := σ.mass_nonneg E
  have : β / (1 + b) ≤ β := div_le_self p (by linarith)
  have r : |rank σ E| ≤ β / (1 + b) * σ.mass E := by simpa [rank] using (Complex.abs_re_le_norm _).trans (σ.norm_Z_sub_le e)
  rw [le_div_iff₀ o.1]
  grw [o.2, ← h (E := E) e.mono, le_abs_self (l * _), abs_mul, k, r]
  field_simp; linarith

end Steep
end FormsAsCovers.Shear
