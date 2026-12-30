import Gln.GaussianModel.Ramanujan.Stability.Straightening.OptimalSubobject
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace RamanujanBound.Straightening
open CategoryTheory Limits Real Slicing ZeroObject Filter Topology Set

theorem exists_polar (z : ℂ) (θ : ℝ) : ∃ m ≥ (0 : ℝ), ∃ t ∈ Ioc (θ - π) (θ + π), z = m * Complex.exp (t * Complex.I) := by
  set w := z / Complex.exp (θ * Complex.I)
  refine ⟨‖w‖, norm_nonneg _, w.arg + θ, ⟨by linarith [w.neg_pi_lt_arg], by linarith [w.arg_le_pi]⟩, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, w.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

def InSector (a b : ℝ) (z : ℂ) : Prop := ∃ m > (0 : ℝ), ∃ t ∈ Ioc a b, z = m * Complex.exp (t * Complex.I)

theorem inSector_of_re {a b c : ℝ} {z : ℂ} (p : 0 < re (a + π / 2) z) (q : re (b + π / 2) z ≤ 0) (r : 0 < re c z) (l : a - π / 2 ≤ c)
    (l' : c ≤ b + π / 2) : InSector a b z := by
  obtain ⟨m, n, t, ⟨x, y⟩, rfl⟩ := exists_polar z a
  rw [re_polar] at p q r
  have o {u} (h : 0 < m * cos u) (l : u ≤ π + π / 2) : u < π / 2 :=
    not_le.1 fun k => h.not_ge (mul_nonpos_of_nonneg_of_nonpos n (cos_nonpos_of_pi_div_two_le_of_le k l))
  have n : 0 < m := n.lt_of_ne (by rintro rfl; simp at p)
  have u := o r (by angles)
  have v := o (u := -(t - (a + π / 2))) (by rwa [cos_neg]) (by angles)
  exact ⟨m, n, t, ⟨by angles, not_lt.1 fun k => q.not_gt (mul_pos n (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩))⟩, rfl⟩

theorem InSector.add {a b : ℝ} {z z' : ℂ} (h : InSector a b z) (h' : InSector a b z') (l : b ≤ a + π) : InSector a b (z + z') := by
  obtain ⟨m, p, s, x, rfl⟩ := h
  obtain ⟨n, q, t, y, rfl⟩ := h'
  wlog k : s ≤ t generalizing m n s t
  · rw [add_comm]; exact this n q t y m p s x (by angles)
  obtain rfl | k := k.eq_or_lt
  · exact ⟨m + n, by positivity, s, x, by push_cast; ring⟩
  obtain ⟨_, _⟩ := x
  obtain ⟨_, _⟩ := y
  have : 0 < re (a + π / 2) (m * Complex.exp (s * Complex.I) + n * Complex.exp (t * Complex.I)) := by
    rw [re_add, re_polar, re_polar]
    exact add_pos_of_pos_of_nonneg (mul_pos p (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩)) (mul_nonneg q.le (cos_nonneg_of_mem_Icc ⟨by angles, by angles⟩))
  refine inSector_of_re this ?_ this (by angles) (by angles)
  rw [re_add, re_polar, re_polar, ← cos_neg, ← cos_neg (t - _)]
  apply add_nonpos <;> exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (cos_nonpos_of_pi_div_two_le_of_le (by angles) (by angles))

theorem le_of_small {f g : ℝ → ℝ} {δ : ℝ} (p : 0 < δ) (h : ∀ w, 0 < w → w < δ → f w ≤ g w) (a : Continuous f := by fun_prop)
    (b : Continuous g := by fun_prop) : f 0 ≤ g 0 :=
  le_of_tendsto_of_tendsto (b := 𝓝[>] 0) a.continuousWithinAt b.continuousWithinAt (mem_of_superset (Ioo_mem_nhdsGT p) fun w k => h w k.1 k.2)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {S : Sketch D} {θ θ' β a : ℝ} {E : D}

namespace Sketch

theorem High.le_re (h : S.High θ E) (b : S.ρ.below (θ + β) E) (l : S.φ < β) (l' : β < π / 2) :
    S.μ E * cos S.φ * cos β ≤ re (θ + β) (S.Z E) := by
  have := S.nonneg
  have T {s} (x : -β ≤ s) (y : s ≤ β) (E) : 0 < cos s ∧ re (θ + s) (S.Z E) = (re θ (S.Z E) + tan s * S.I θ E) * cos s := by
    have : 0 < cos s := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
    exact ⟨this, by rw [re_angle, tan_eq_sin_div_cos, I]; field_simp⟩
  obtain ⟨p, e⟩ := T (by angles) le_rfl E
  rw [e, ← zero_add S.φ]
  gcongr ?_ * _
  refine le_of_small (f := fun w => S.μ E * cos (w + S.φ)) (g := fun _ => re θ (S.Z E) + tan β * S.I θ E) (sub_pos.2 S.lt) fun w p q => ?_
  have c : 0 ≤ cos (w + S.φ) := cos_nonneg_of_mem_Icc ⟨by angles, by angles⟩
  have K (n : ℕ) (s) (x : -β ≤ s) (y : s ≤ β) (z : s ≤ -β + n * w) :
      S.μ (S.ρ.lo (θ + s) E) * cos (w + S.φ) ≤ re θ (S.Z (S.ρ.lo (θ + s) E)) + tan s * S.I θ (S.ρ.lo (θ + s) E) := by
    induction n generalizing s with
    | zero =>
      have o := isZero_lo.2 (h.above (a := θ + s) (by push_cast at z; linarith))
      simp [S.isNorm.zero o, S.additive.zero o, I]
    | succ n k =>
      push_cast at z
      obtain ⟨u, u₁, u₂, u₃, u₄⟩ : ∃ u, -β ≤ u ∧ s - w ≤ u ∧ u ≤ s ∧ u ≤ -β + n * w :=
        ⟨_, le_max_left .., le_max_right .., max_le x (by angles), max_le (le_add_of_nonneg_right (by positivity)) (by angles)⟩
      have t := (S.ρ.cuts_lo (show θ + u ≤ θ + s by angles) E).1
      have v := S.le_re (θ := θ + s) (w := w) (S.ρ.between_slice (θ + u) (θ + s) E).mono (by angles)
      obtain ⟨o, e⟩ := T x y (S.ρ.slice (θ + u) (θ + s) E)
      rw [e] at v
      have v := le_of_mul_le_mul_right ((mul_le_of_le_one_right (mul_nonneg (S.isNorm.nonneg _) c) (cos_le_one s)).trans v) o
      have i := h.nonneg ⟨S.ρ.isExt (θ + u) E, (S.ρ.below_lo ..).mono, h.wide.hi _⟩
      have m := mul_le_mul_of_nonneg_right (strictMonoOn_tan.monotoneOn ⟨by angles, by angles⟩ ⟨by angles, by angles⟩ u₃) i
      rw [S.additive t, re_add, S.I_add θ t]
      linarith [k u u₁ (by angles) u₄, mul_le_mul_of_nonneg_right (S.isNorm.le_add t) c]
  obtain ⟨n, k⟩ := Archimedean.arch (2 * β) p
  simpa only [S.isNorm.iso b.loIso, S.additive.iso b.loIso, I] using K n β (by angles) le_rfl (by rw [nsmul_eq_mul] at k; linarith)

variable (S) in
def gap : ℝ := (π / 2 - S.φ) / 3

variable (S) in
theorem gap_spec : 0 < S.gap ∧ S.φ + 3 * S.gap = π / 2 ∧ 0 ≤ S.φ := by unfold gap; exact ⟨by linarith [S.lt], by ring, S.nonneg⟩

theorem High.inSector (h : S.High θ E) (k : S.Low θ' E) (l : θ' ≤ θ + S.gap) (l' : θ ≤ θ' + S.gap) (n : ¬ IsZero E) : InSector θ θ' (S.Z E) := by
  obtain ⟨_, _, _⟩ := S.gap_spec
  have o := isZero_zero D
  refine inSector_of_re (c := θ + (S.φ + 2 * S.gap)) (not_le.1 (mt (h.sub ⟨.id_zero E o, k.below (by angles), .zero o⟩) n))
    (k.quot ⟨.zero_id o E, .zero o, h.above (by angles)⟩) ((h.le_re (k.below (by angles)) (by angles) (by angles)).trans_lt' ?_) (by angles) (by angles)
  exact mul_pos (mul_pos (S.isNorm.pos n) (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩)) (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩)

theorem Window.low_of_perp (W : S.Window θ) (h : ∀ F, S.High θ F → Perp E F) : S.Low θ E := by
  obtain ⟨A, B, t, a, b⟩ := W.exists_cut E
  exact a.of_iso (t.nonempty_iso₁₂ (t.rot.perp_left (h B b) ((a.wide.shift 1).perp b.wide le_rfl)).isZero).some

theorem Window.high_of_perp (W : S.Window θ) (h : ∀ F, S.Low θ F → Perp F E) : S.High θ E := by
  obtain ⟨A, B, t, a, b⟩ := W.exists_cut E
  exact b.of_iso (t.nonempty_iso₂₃ (t.inv.perp_right (a.wide.perp (b.wide.shift (-1)) le_rfl) (h A a)).isZero).some.symm

theorem Window.low_of_below (W : S.Window θ) (h : S.ρ.below a E) (l : a < θ - S.φ) : S.Low θ E := W.low_of_perp fun _ k => h.perp (k.above l)

theorem Window.high_of_above (W : S.Window θ) (h : S.ρ.above a E) (l : θ + S.φ < a) : S.High θ E := W.high_of_perp fun _ k => (k.below l).perp h

variable (W : ∀ θ, S.Window θ)
include W

theorem Low.mono (h : S.Low θ E) (l : θ ≤ θ') : S.Low θ' E := by
  obtain ⟨p, _, _⟩ := S.gap_spec
  obtain ⟨n, k⟩ := Archimedean.arch (θ' - θ) p
  induction n generalizing θ' with
  | zero => rwa [← l.antisymm (by simpa using k)]
  | succ n i =>
    rw [succ_nsmul] at k
    have h := i (le_max_left θ (θ' - S.gap)) (sub_le_iff_le_add.2 (max_le (le_add_of_nonneg_left (by positivity)) (by angles)))
    have x := le_max_right θ (θ' - S.gap)
    have y : max θ (θ' - S.gap) ≤ θ' := max_le l (by angles)
    obtain ⟨A, B, t, a, b⟩ := (W θ').exists_cut E
    refine a.of_iso (t.nonempty_iso₁₂ (by_contra fun z => ?_)).some
    have c := (W _).low_of_perp fun F f => t.rot.perp_left (h.perp f) ((a.wide.shift 1).perp (f.above (a := θ' - π / 2) (by angles)) le_rfl)
    obtain ⟨-, -, u, ⟨_, _⟩, -⟩ := b.inSector c (by angles) (by angles) z
    linarith

def stability : Stability D :=
  let σ : Slicing D :=
  { below := S.Low
    above := S.High
    below_iff := ⟨fun h _ => h.perp, (W _).low_of_perp⟩
    above_iff := ⟨fun h _ k => k.perp h, (W _).high_of_perp⟩
    below_mono := Low.mono W
    below_shift_one := low_shift
    exists_cut θ := (W θ).exists_cut
    exists_below E := have ⟨a, h⟩ := S.ρ.exists_below E; ⟨a + S.φ + 1, (W _).low_of_below h (by angles)⟩
    exists_above E := have ⟨a, h⟩ := S.ρ.exists_above E; ⟨a - S.φ - 1, (W _).high_of_above h (by angles)⟩ }
  { toSlicing := σ
    Z := S.Z
    additive := S.additive
    sector {a b E} h k l n := by
      refine Between.induction (σ := σ) (P := fun E => ¬ IsZero E → InSector a b (S.Z E)) S.gap_spec.1
        (le_of_not_ge fun o => n (k.isZero h o)) (fun s t E x y z w h n => ?_) (fun _ A E B t p q n => ?_) ⟨h, k⟩ n
      · obtain ⟨m, p, u, i, e⟩ := High.inSector h.1 h.2 w (by linarith [S.gap_spec.1]) n
        exact ⟨m, p, u, Ioc_subset_Ioc x z i, e⟩
      rw [S.additive t.1]
      by_cases x : IsZero A
      · rw [S.additive.zero x, zero_add]; exact q fun y => n (t.1.isZero x y)
      by_cases y : IsZero B
      · rw [S.additive.zero y, add_zero]; exact p x
      exact (p x).add (q y) l }

theorem turns (l : S.φ < β) : S.ρ.Turns (stability W) id β :=
  ⟨fun _ _ h => (W _).low_of_below h (by angles), fun _ _ h => (W _).high_of_above h (by angles)⟩

end Sketch
end RamanujanBound.Straightening
