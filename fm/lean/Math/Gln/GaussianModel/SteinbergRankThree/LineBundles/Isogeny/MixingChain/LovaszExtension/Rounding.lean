import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.SudakovFernique
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Questions
open MeasureTheory ProbabilityTheory Finset Function
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators symmDiff
variable {A : Type} {b : ℕ} {ω : A → Matrix (Fin b) (Fin b) ℤ} {φ ψ : ℝ → ℝ} {N : ℝ} {w m : Set A → ℝ}

structure Mild (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  odd (t) : φ (-t) = -φ t
  le (t) : |φ t| ≤ 1 + |t|

theorem Mild.isModest (h : Mild φ) : Modest φ :=
  .of_le (g := fun t : ℝ => 1 + |t|) (by fun_prop) h.1 fun t => (h.le t).trans (le_abs_self _)

def roundedBilinearForm (ω : A → Matrix (Fin b) (Fin b) ℤ) (φ ψ : ℝ → ℝ) (s : Fin b ⊕ Fin b → ℝ) (a : A) : ℝ := ∑ i, ∑ j, φ (s (.inl i)) * ω a i j * ψ (s (.inr j)) / b

theorem modest_bent_of_mild (ω : A → Matrix (Fin b) (Fin b) ℤ) (p : Mild φ) (q : Mild ψ) (a) : Modest fun s => roundedBilinearForm ω φ ψ s a := by
  have := p.isModest; have := q.isModest; unfold roundedBilinearForm; fun_prop

def kurtosisBound : ℝ := 18 * ∫ t, (1 + |t|) ^ 8 ∂gaussianReal 0 1

theorem kurtosisBound_nonneg : 0 ≤ kurtosisBound := by unfold kurtosisBound; positivity

theorem integral_bent_pow_four_le_of_isCode (h : IsCode ω) (o : 0 < b) (p : Mild φ) (q : Mild ψ) (a) : ∫ s, roundedBilinearForm ω φ ψ s a ^ 4 ∂gauss _ ≤ kurtosisBound := by
  have := p.isModest; have := q.isModest
  refine (khintchine_inequality Sum.inl (fun _ => by fun_prop) (fun i j x => ?_) fun i =>
    khintchine_inequality (M := kurtosisBound / 9 / b ^ 4) Sum.inr (fun _ => by fun_prop) (fun i j x => ?_) fun j => ?_).trans_eq (by simp; field)
  · split_ifs with e <;> simp [e, p.odd, neg_div]
  · split_ifs with e <;> simp [e, q.odd, neg_div]
  refine (mean_le (g := fun s => ((1 + |s (.inl i)|) ^ 8 + (1 + |s (.inr j)|) ^ 8) / b ^ 4) fun s => ?_).trans_eq ?_
  · have : (ω a i j : ℝ) ^ 4 = 1 := by rw [pow_mul _ 2 2, ← Int.cast_pow, h.sq]; simp
    rw [div_pow, mul_pow, mul_pow, this, ← Even.pow_abs (by decide) (φ _), ← Even.pow_abs (by decide) (ψ _)]; grw [p.le, q.le]; gcongr ?_ / _
    generalize 1 + |s (.inl i)| = x, 1 + |s (.inr j)| = y
    linarith [sq_nonneg (x ^ 4 - y ^ 4), sq_nonneg (x ^ 2 * y ^ 2)]
  rw [integral_div, integral_add (by modest) (by modest)]
  simp only [fun k => integral_comp_eval (μ := fun _ : Fin b ⊕ Fin b => gaussianReal 0 1) (i := k) (f := fun t => (1 + |t|) ^ 8) (by fun_prop), kurtosisBound]; ring

def away (t : ℝ) : ℤ := if 0 ≤ t then ⌈t⌉ else ⌊t⌋

theorem away_neg (t) : away (-t) = -away t := by
  obtain rfl | n := eq_or_ne t 0; · simp [away]
  simp only [away, Int.ceil_neg, Int.floor_neg]; grind

theorem away_spec (t : ℝ) : |t| ≤ |(away t : ℝ)| ∧ |away t - t| ≤ 1 ∧ |(away t : ℝ)| ≤ 1 + |t| := by
  have := Int.le_ceil t; have := Int.ceil_lt_add_one t; have := Int.floor_le t; have := Int.lt_floor_add_one t
  unfold away; split_ifs <;> grind

@[fun_prop] theorem measurable_away : Measurable away := .ite measurableSet_Ici Int.measurable_ceil Int.measurable_floor

theorem mild_round (l : 1 ≤ N) : Mild fun t => away (N * t) / N := by
  have p : 0 < N := by linarith
  refine ⟨by fun_prop, by simp [away_neg, neg_div], fun t => ?_⟩
  rw [abs_div, div_le_iff₀ (by positivity)]; grw [(away_spec _).2.2, abs_mul, abs_of_pos p]; linarith

theorem mild_error (N : ℝ) : Mild fun t => away (N * t) - N * t :=
  ⟨by fun_prop, fun t => by simp [away_neg]; ring, fun t => (away_spec _).2.1.trans (by simp)⟩

def rounded (ω : A → Matrix (Fin b) (Fin b) ℤ) (N : ℝ) (s : Fin b ⊕ Fin b → ℝ) : A → ℝ := charge ω fun k => away (N * s k) / N

theorem rounded_eq (s a) : rounded ω N s a = roundedBilinearForm ω (fun t => away (N * t) / N) (fun t => away (N * t) / N) s a := by simp only [rounded, charge, roundedBilinearForm, sum_div]

theorem modest_rounded (ω : A → Matrix (Fin b) (Fin b) ℤ) (l : 1 ≤ N) (a) : Modest fun s => rounded ω N s a := by
  simp only [rounded_eq]; exact modest_bent_of_mild ω (mild_round l) (mild_round l) a

variable [Fintype A]

theorem le_rounded (h : IsWidth w) (l : 1 ≤ N) : ∫ s, lovasz w (charge ω s) ∂gauss _ ≤ ∫ s, lovasz w (rounded ω N s) ∂gauss _ := by
  unfold rounded
  refine contraction (f := fun s => lovasz w (charge ω s)) (r := fun t => away (N * t) / N)
    ((modest_lovasz h.empty h.whole).comp (modest_charges ω)) (mild_round l).isModest (mild_round l).odd fun x k t =>
    h.convex (fun t => charge ω (update x k t)) (fun t a => ?_) ?_
  · simp only [charge, sum_div, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, update_apply]; congr! 2; grind
  · rw [abs_div, le_div_iff₀' (by positivity), ← abs_mul]; exact (away_spec _).1

@[fun_prop] theorem modest_expect {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {f : A → E → ℝ} (h : ∀ a, Modest (f a)) :
    Modest fun x => 𝔼 a, f a x := by simp only [Fintype.expect_eq_sum_div_card]; fun_prop

variable [Nonempty A]

theorem integral_expect_le {f : A → (Fin b ⊕ Fin b → ℝ) → ℝ} (h : ∀ a, Modest (f a)) {M} (l : ∀ a, ∫ s, f a s ∂gauss _ ≤ M) : ∫ s, 𝔼 a, f a s ∂gauss _ ≤ M := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun a _ => (h a).integrable]; grw [l]; simp

theorem rounded_le (h : IsCode ω) (o : 0 < b) (l : 1 ≤ N) (e : m ∅ = 0) (u : m .univ = 0) (lip : ∀ S T, m S ≤ m T + share (S ∆ T)) :
    ∫ s, lovasz m (rounded ω N s) ∂gauss _ ≤ ∫ s, lovasz m (charge ω s) ∂gauss _ + (2 + 2 * kurtosisBound) / N := by
  have := modest_lovasz e u; have := modest_rounded ω l
  have i : Mild fun t => t := ⟨measurable_id, by simp, by simp⟩
  have p := modest_bent_of_mild ω (mild_error N) (mild_round l); have q := modest_bent_of_mild ω i (mild_error N)
  refine (mean_le fun s => lovasz_le_add e u lip _ (charge ω s)).trans ?_
  rw [integral_add (by modest) (by modest)]; gcongr _ + ?_; refine integral_expect_le (fun _ => by fun_prop) fun a => ?_
  have P := integral_bent_pow_four_le_of_isCode h o (mild_error N) (mild_round l) a; have Q := integral_bent_pow_four_le_of_isCode h o i (mild_error N) a
  have E s : rounded ω N s a - charge ω s a =
      (roundedBilinearForm ω (fun t => away (N * t) - N * t) (fun t => away (N * t) / N) s a + roundedBilinearForm ω (fun t => t) (fun t => away (N * t) - N * t) s a) / N := by
    simp only [rounded, charge, roundedBilinearForm, sum_div, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field
  generalize roundedBilinearForm ω (fun t => away (N * t) - N * t) _ = f, roundedBilinearForm ω (fun t => t) _ = g at *
  refine (mean_le (g := fun s => (2 + (f s a ^ 4 + g s a ^ 4)) / N) fun s => ?_).trans ?_
  · have (x : ℝ) : |x| ≤ 1 + x ^ 4 := by linarith [sq_nonneg (|x| - 1), sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2), sq_abs x]
    rw [E, abs_div, abs_of_pos (a := N) (by linarith)]; gcongr ?_ / _; grw [abs_add_le, this, this]; linarith
  rw [integral_div, integral_add (by modest) (by modest), integral_add (by modest) (by modest)]; gcongr ?_ / _; simp; linarith
