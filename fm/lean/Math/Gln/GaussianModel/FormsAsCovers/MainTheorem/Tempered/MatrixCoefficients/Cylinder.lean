import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.LinearODEBounds
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.Deriv.Star

namespace FormsAsCovers.Summit.Tempered.Coef

open Filter Topology Set Real
open Complex (I)
open scoped ComplexConjugate

variable {f g a b a' b' J A B M p q : ℂ → ℂ}

def Has (f a b : ℂ → ℂ) : Prop := ∀ s v : ℂ, HasDerivAt (fun t : ℝ => f (s + t * v)) (v * a s + conj v * b s) 0

theorem has_of_deriv (h : ∀ s, HasDerivAt f (a s) s) : Has f a 0 := fun s v => by
  simpa [mul_comm] using (HasDerivAt.comp ((0 : ℝ) : ℂ) (h _) (((hasDerivAt_id _).mul_const v).const_add s)).comp_ofReal

namespace Has
variable (h : Has f a b)
include h

theorem line (s v : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => f (s + t * v)) (v * a (s + t * v) + conj v * b (s + t * v)) t := by
  simpa only [Complex.ofReal_sub, sub_mul, add_add_sub_cancel] using HasDerivAt.comp_sub_const (f := fun x : ℝ => f (s + t * v + x * v)) t t (sub_self t ▸ h (s + t * v) v)

theorem congr (e : ∀ s, g s = f s ∧ a' s = a s ∧ b' s = b s) : Has g a' b' := by simpa only [Has, e] using h

theorem mul (k : Has g a' b') : Has (f * g) (a * g + f * a') (b * g + f * b') := fun s v => ((h s v).fun_mul (k s v)).congr_deriv (by simp; ring)

theorem star : Has (star f) (star b) (star a) := fun s v => (h s v).star.congr_deriv (by simp [add_comm])

theorem unique (k : Has f a' b') : a = a' ∧ b = b' := by
  simp only [funext_iff, ← forall_and]; intro s
  have x := (h s 1).unique (k s 1); have y := (h s I).unique (k s I)
  simp only [map_one, Complex.conj_I] at x y
  have := Complex.I_ne_zero
  constructor <;> grind

end Has

theorem second_nonpos {u u' : ℝ → ℝ} {c} (top : IsLocalMax u 0) (d : ∀ t, HasDerivAt u (u' t) t) (d' : HasDerivAt u' c 0) : c ≤ 0 := not_lt.1 fun pos => by
  obtain rfl : deriv u = u' := funext (d · |>.deriv)
  have low := isLocalMin_of_deriv_deriv_pos (d'.deriv ▸ pos) top.deriv_eq_zero (d 0).continuousAt
  have : u =ᶠ[𝓝 0] fun _ => u 0 := (Eventually.and top low).mono fun _ h => h.1.antisymm h.2
  exact pos.ne' (by simpa [d'.deriv] using this.deriv.deriv_eq)

theorem eq_zero_of_bessel (hJ : Has J A B) (hA : Has A (p * J) M) (hB : Has B M (q * J)) (hM : Has M (p * B) (q * A)) (cont : Continuous J)
    (period : J.Periodic (2 * π * I)) {C} (bound : ∀ s, ‖J s‖ ≤ C) (lim : ∀ f ∈ [J, A, B, M], Tendsto f (comap Complex.re atTop) (𝓝 0)) (s₀) : J s₀ = 0 := by
  simp only [List.forall_mem_cons] at lim
  have wronskian s : J s * M s = A s * B s := by
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => (J * M - A * B) (s + t * 1)) 0 t := (((hJ.mul hM).line s 1 t).sub ((hA.mul hB).line s 1 t)).congr_deriv (by simp; ring)
    have same t := is_const_of_deriv_eq_zero (d · |>.differentiableAt) (d · |>.deriv) t 0
    simpa [sub_eq_zero] using (((lim.1.mul lim.2.2.2.1).sub (lim.2.1.mul lim.2.2.1)).comp (f := fun t : ℝ => s + t * 1) (x := atTop)
      (tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_atTop_add_const_left _ s.re tendsto_id))).congr same
  by_contra ne
  obtain ⟨η, pη, eη⟩ : ∃ η > 0, ‖J s₀‖ ^ 2 = η + η := ⟨_, by positivity, (add_halves _).symm⟩
  obtain ⟨y, ly, right⟩ := ((eventually_ge_atTop s₀.re).and (eventually_comap.1 ((lim.1.norm.pow 2).eventually_lt_const (u := η) (by simpa)))).exists
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt pη (y + exp y - (s₀.re + exp s₀.re))
  let u (s : ℂ) := ‖J s‖ ^ 2 + ε * (s.re + exp s.re)
  obtain ⟨x, lx, left⟩ := ((eventually_le_atBot s₀.re).and (((tendsto_id.atBot_add tendsto_exp_atBot).const_mul_atBot pε).eventually_lt_atBot (u s₀ - C ^ 2))).exists
  obtain ⟨s, ⟨mem, -⟩, top⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn (s := Icc x y ×ℂ Icc 0 (2 * π)) (f := u)
    ⟨s₀.re, ⟨lx, ly⟩, le_rfl, two_pi_pos.le⟩ (by fun_prop)
  replace top (w : ℂ) (m : w.re ∈ Icc x y) : u w ≤ u s := by
    obtain ⟨j, k, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos w.im 0
    exact le_of_eq_of_le (by simp [u, period.sub_int_mul_eq]) (isMaxOn_iff.1 top (w - j * (2 * π * I)) ⟨by simpa using m, by simpa using Ico_subset_Icc_self k⟩)
  have big := top s₀ ⟨lx, ly⟩
  have inside : Icc x y ∈ 𝓝 s.re := Icc_mem_nhds (mem.1.lt_of_ne (by rintro rfl; dsimp [u] at big left; linarith [pow_le_pow_left₀ (norm_nonneg _) (bound s) 2]))
    (mem.2.lt_of_ne (by rintro rfl; dsimp [u] at big; linarith [right s rfl]))
  have key (v : ℂ) := have re (t : ℝ) : HasDerivAt (fun t : ℝ => (s + t * v).re) v.re t := by simpa using (hasDerivAt_id t).mul_const v.re
    second_nonpos (u := fun t => u (s + t * v)) (((re 0).continuousAt.eventually_mem (s := Icc x y) (by simpa using inside)).mono fun t m => by simpa using top _ m)
      (fun t => (hJ.line s v t).norm_sq.add (((re t).add (re t).exp).const_mul ε))
      ((((hJ s v).inner ℝ (((hA s v).const_mul v).add ((hB s v).const_mul (conj v)))).const_mul 2).add ((((re 0).exp.mul_const v.re).const_add v.re).const_mul ε))
  have sum := add_nonpos (key 1) (key I)
  have low := neg_le_of_abs_le (abs_real_inner_le_norm (J s) (M s))
  rw [← norm_mul, wronskian, norm_mul] at low
  have mean := two_mul_le_add_sq ‖A s‖ ‖B s‖
  simp [Complex.sq_norm, Complex.normSq_apply] at sum low mean
  linarith [mul_pos pε (exp_pos s.re)]

def Grows {κ : Type} (r : ℝ) (f : κ → ℂ → ℂ) : Prop := ∃ C ≥ 0, ∀ i s, 0 ≤ s.re → ‖f i s‖ ≤ C * exp (r * s.re)

theorem Grows.of_eigen {κ : Type} {f a b : κ → ℂ → ℂ} {α β ε : ℂ} {r r' : ℝ} (hf : Grows r f) (ha : Grows r' a) (hb : Grows r' b)
    (d : ∀ i, Has (f i) (α • f i + a i) (β • f i + b i)) (period : ∀ i s, f i (s + 2 * π * I) = ε * f i s)
    (no : (I * (α - β) * (2 * π)).exp = ε → (α + β).re ∉ Icc r' r) : Grows r' f := by
  obtain ⟨⟨C, pC, hf⟩, ⟨A, pA, ha⟩, B, pB, hb⟩ := And.intro hf (And.intro ha hb)
  have flow i s v (t : ℝ) : HasDerivAt (fun t : ℝ => f i (s + t * v)) ((v * α + conj v * β) * f i (s + t * v) + (v * a i (s + t * v) + conj v * b i (s + t * v))) t :=
    ((d i).line s v t).congr_deriv (by simp; ring)
  have small i {s v : ℂ} (p : 0 ≤ s.re) (one : ‖v‖ = 1) : ‖v * a i s + conj v * b i s‖ ≤ (A + B) * exp (r' * s.re) :=
    (norm_add_le ..).trans (by simpa [one, add_mul] using add_le_add (ha i s p) (hb i s p))
  by_cases! integral : (I * (α - β) * (2 * π)).exp ≠ ε
  · have pos := norm_pos_iff.2 (sub_ne_zero.2 integral.symm)
    obtain ⟨c, e⟩ : ∃ c, I * α + conj I * β = c := ⟨_, rfl⟩
    rw [show I * (α - β) = c by simp [← e]; ring] at pos
    refine ⟨exp (c.re * (2 * π)) * exp (|c.re| * (2 * π)) * (2 * π) * (A + B) / ‖ε - (c * (2 * π)).exp‖, by positivity, fun i s p => ?_⟩
    have := flow_period (w := (A + B) * exp (r' * s.re)) (flow i s I) two_pi_pos.le fun t _ => (small i (by simpa) (by simp)).trans_eq (by simp)
    simp only [e, Complex.ofReal_mul, Complex.ofReal_ofNat, period, Complex.ofReal_zero, zero_mul, add_zero, ← sub_mul, norm_mul] at this
    rw [div_mul_eq_mul_div, le_div_iff₀' pos]; linarith
  replace flow i (s : ℂ) := flow i (s.im * I) 1
  replace small i (s : ℂ) (t : ℝ) (p : 0 ≤ t) := small i (s := s.im * I + t * 1) (v := 1) (by simpa) (by simp)
  have e (s : ℂ) : s.im * I + s.re = s := by rw [add_comm, s.re_add_im]
  simp only [map_one, one_mul, mul_one] at flow small
  obtain lt | lt := lt_or_ge (α + β).re r'
  · have := sub_pos.2 lt
    refine ⟨C + (A + B) / (r' - (α + β).re), by positivity, fun i s p => ?_⟩
    have := flow_up (w := A + B) (flow i s) lt p fun t m => by simpa using small i s t m.1
    rw [e] at this; grw [this, hf i _ (by simp)]; simp
  have top : r < (α + β).re := not_le.1 fun l => no integral ⟨lt, l⟩
  obtain le | lt := le_or_gt r r'
  · exact ⟨C, pC, fun i s p => by grw [hf i s p, le]⟩
  have := sub_pos.2 (lt.trans top)
  refine ⟨(A + B) / ((α + β).re - r'), by positivity, fun i s p => ?_⟩
  simpa only [e] using flow_down (x := s.re) (w := A + B) (flow i s) (lt.trans top) top
    (.of_bound C ((eventually_ge_atTop 0).mono fun t p => by simpa using hf i (s.im * I + t) (by simpa))) fun t m => by simpa using small i s t (p.trans m)

end FormsAsCovers.Summit.Tempered.Coef
