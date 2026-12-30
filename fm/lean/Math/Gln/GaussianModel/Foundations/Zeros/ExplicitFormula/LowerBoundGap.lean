import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.ZetaComparison

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} {𝓔 : Energy Z} {A B F : Z → ℝ} {κ : Measure Z} {c : Mode Z →₀ ℂ} {S : Finset (Mode Z)} {π : Mode Z}

instance : DecidableEq (Mode Z) := Classical.decEq _

theorem HasTrigCoefficients.exists_nonneg (h : HasTrigCoefficients c F) : ∃ d G, HasTrigCoefficients d G ∧ 0 ≤ G ∧ ∀ π ≠ .plain 0, d π = c π :=
  have ⟨C, _, p⟩ := h.exists_const
  ⟨_, _, h.add (.const C), p, fun π n => by simp [n]⟩

theorem exists_minus (h : ∀ π ∈ S, π.bar ∈ S) : ∃ c F, HasTrigCoefficients c F ∧ 0 ≤ F ∧ ∀ π ≠ .plain 0, c π = if π ∈ S then -1 else 0 := by
  obtain ⟨F, t⟩ := HasTrigCoefficients.of_symm (c := .indicator S fun _ _ => -1) fun π => by
    simp [apply_ite conj, show π.bar ∈ S ↔ π ∈ S from ⟨by simpa using h π.bar, h π⟩]
  simpa using t.exists_nonneg

section
variable {σ : URep Z} (i : σ.Irreducible) (e : σ.char = π.χ)
include i e

theorem hat_central (b : IsBdd B) (h : Central B) : σ.hat (1 / 2 + π.t * I) B = π.val B • 1 := by
  rw [Mode.val, Mode.tr, ← e, σ.trace_eq _ b, σ.char_one]; exact h.hat b i _

variable (𝓔 σ π) in
def cone := closure (σ.hat (1 / 2 + π.t * I) '' {A | 𝓔.Tame A})

omit i e in
theorem cone_add {X Y} (x : X ∈ cone 𝓔 π σ) (y : Y ∈ cone 𝓔 π σ) : X + Y ∈ cone 𝓔 π σ := map_mem_closure₂ continuous_add x y <| by
  rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
  exact ⟨_, a.out.add b, σ.hat_add _ (bdd a) (bdd b)⟩

theorem cone_smul (n : π ≠ .plain 0) (h : HasTrigCoefficients c F) {X} (x : X ∈ cone 𝓔 π σ) : c π • X ∈ cone 𝓔 π σ := by
  obtain ⟨d, G, h, p, k⟩ := h.exists_nonneg
  refine isClosed_closure.closure_subset (map_mem_closure (continuous_const_smul _) x ?_)
  rintro _ ⟨A, a, rfl⟩
  refine mem_closure_of_tendsto ((k π n ▸ h.tendsto_val π).smul_const _) ((eventually_flat 0).mono fun w f => ⟨_, h.tame p a f, ?_⟩)
  rw [σ.hat_conv _ (bdd a) (h.isBdd f), hat_central i e (h.isBdd f) (h.central_wave_function w), mul_smul_one]

theorem hat_mem_cone (n : π ≠ .plain 0) (a : IsBdd A) : σ.hat (1 / 2 + π.t * I) A ∈ cone 𝓔 π σ := by
  have pos {A} (a : IsBdd A) (p : 0 ≤ A) : σ.hat (1 / 2 + π.t * I) A ∈ cone 𝓔 π σ := by
    rw [← one_smul ℂ (σ.hat _ A)]
    refine mem_closure_of_tendsto ((π.tendsto_val 𝓔).smul_const _) ((eventually_mollifierFilter 𝓔 univ_mem).mono fun β ⟨_, t, c, _⟩ => ⟨_, (smooth t.1 a p).1, ?_⟩)
    rw [σ.hat_conv _ (bdd t) a, hat_central i e (bdd t) c, smul_one_mul]
  obtain ⟨c, F, h, -, k⟩ := exists_minus (S := {π, π.bar}) (by simp)
  convert cone_add (pos a.abs (abs_nonneg A)) (cone_smul i e n h (pos (a.abs.sub a) (sub_nonneg.2 (le_abs_self A))))
  simp [k π n, σ.hat_sub _ a.abs a]

end

theorem Mode.sq_conv (π : Mode Z) (a : IsBdd A) (b : IsBdd B) (c : Central B) : π.sq (conv A B) = ‖π.val B‖ ^ 2 * π.sq A := by
  obtain ⟨σ, i, e⟩ := π.irr
  simp only [Mode.sq, ← e, σ.normSq_eq _ a, σ.normSq_eq _ (a.conv b), σ.hat_conv _ a b, hat_central i e b c, mul_smul_one, norm_smul, mul_pow]

namespace Weights
variable (J : Weights 𝓔 κ)

def Q (S : Finset (Mode Z)) (A : Z → ℝ) : ℝ := (∑ π ∈ S, J.m π * π.sq A) / 2

theorem Q_pair (π : Mode Z) (A) : J.Q {π, π.bar} A = (if π = π.bar then J.m π / 2 else J.m π) * π.sq A := by
  split_ifs with h
  · simp [Q, ← h]; ring
  · rw [Q, Finset.sum_pair h, J.m_bar, π.bar_sq]; ring

variable (o : J.j (.plain 0) = 0)
include o

theorem exists_cancel (h : ∀ π ∈ S, π.bar ∈ S) : ∃ c F, HasTrigCoefficients c F ∧ 0 ≤ F ∧ (∀ π ∈ S, π ≠ .plain 0 → c π = -1) ∧
    ∀ {A}, 𝓔.Tame A → ∀ r ≥ 0, ∀ x > r ^ 2 * 𝓔.E A + (1 - 2 * r) * J.Q S A, ∀ᶠ w in long, 𝓔.E (r • A + conv A (weightedProfile w F)) ≤ x := by
  obtain ⟨c, F, t, p, k⟩ := exists_minus h
  refine ⟨c, F, t, p, fun π m n => by simp [k π n, m], fun {A} a r q x l => J.eventually_energy_add_conv_wave_le t p (a.smul q) a (lt_of_eq_of_lt ?_ l)⟩
  rw [(𝓔.smul a.1 q).2, add_assoc, Q, Complex.re_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr_of_eq_on_inter <;> intro π <;> rcases eq_or_ne π (.plain 0) with rfl | n <;> try (simp [m, o]; done)
  all_goals simp +contextual [k π n, π.tr_self (bdd a), m]
  intro; ring

theorem quadratic_nonneg (h : ∀ π ∈ S, π.bar ∈ S) (a : 𝓔.Tame A) {r : ℝ} (q : 0 ≤ r) : 0 ≤ r ^ 2 * 𝓔.E A + (1 - 2 * r) * J.Q S A :=
  have ⟨_, _, t, p, _, k⟩ := J.exists_cancel o h
  le_of_forall_gt_imp_ge_of_dense fun x l =>
    have ⟨_, l, f⟩ := ((k a r q x l).and ((eventually_flat 0).filter_mono long_le)).exists
    (𝓔.nonneg ((a.smul q).add (t.tame p a f)).1).trans l

theorem m_nonneg (π) : 0 ≤ J.m π := by
  obtain ⟨A, a, p⟩ := π.exists_pos 𝓔
  have := J.quadratic_nonneg o (S := {π, π.bar}) (by simp) a le_rfl
  rw [Q_pair] at this
  split_ifs at this <;> nlinarith

theorem term_nonneg (a : IsBdd A) (π) : 0 ≤ J.m π * π.sq A := mul_nonneg (J.m_nonneg o π) (Irr.normSq_nonneg π.irr _ a)

theorem Q_le (a : 𝓔.Fin A) (S) : J.Q S A ≤ 𝓔.E A := by
  have b := (𝓔.profile a).isBdd
  have t := (tendsto_finsetSum S fun π _ => (((π.tendsto_val 𝓔).norm.pow 2).mul_const (π.sq A)).const_mul (J.m π)).div_const 2
  simp only [norm_one, one_pow, one_mul] at t
  refine le_of_tendsto t ((eventually_mollifierFilter 𝓔 univ_mem).mono fun β ⟨_, t, c, one⟩ => ?_)
  obtain ⟨u, l⟩ := smooth a (bdd t) t.nonneg
  rw [one, one_mul, Real.sqrt_le_sqrt_iff (𝓔.nonneg a)] at l
  have := J.quadratic_nonneg o (S := S ∪ S.image Mode.bar) (by grind [Mode.bar_bar]) u zero_le_one
  simp only [← Mode.sq_conv _ b (bdd t) c, Q] at this ⊢
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (S.subset_union_left (s₂ := S.image Mode.bar)) fun π _ _ => J.term_nonneg o (bdd u) π]

theorem summable (a : 𝓔.Fin A) : Summable fun π => J.m π * π.sq A :=
  summable_of_sum_le (J.term_nonneg o (𝓔.profile a).isBdd) fun S => (div_le_iff₀ two_pos).1 (J.Q_le o a S)

theorem Q_conv (n : π ≠ .plain 0) (a : 𝓔.Tame A) (b : 𝓔.Tame B) : J.Q {π, π.bar} (conv A B) ≤ J.Q {π, π.bar} A * J.Q {π, π.bar} B := by
  obtain ⟨c, F, t, p, v, k⟩ := J.exists_cancel o (S := {π, π.bar}) (by simp)
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun δ => (J.Q {π, π.bar} A + δ) * (J.Q {π, π.bar} B + δ)) (by fun_prop) 0 _ (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun δ q => ?_)
  have l := (((t.tendsto_val π).norm.pow 4).mul_const (J.Q {π, π.bar} (conv A B))).mono_left long_le
  rw [v π (by simp) n, norm_neg, norm_one, one_pow, one_mul] at l
  refine le_of_tendsto l ?_
  filter_upwards [k a 0 le_rfl (J.Q {π, π.bar} A + δ) (by simpa), k b 0 le_rfl (J.Q {π, π.bar} B + δ) (by simpa),
    (eventually_flat 0).filter_mono long_le] with w x y f
  rw [zero_smul, zero_add] at x y
  have a' := t.tame p a f; have b' := t.tame p b f
  have u := 𝓔.conv a'.1 a'.2 b'.1 b'.2
  refine le_of_eq_of_le ?_ ((J.Q_le o u.1 {π, π.bar}).trans (u.2.trans (mul_le_mul x y (𝓔.nonneg b'.1) ((𝓔.nonneg a'.1).trans x))))
  obtain ⟨σ, i, e⟩ := π.irr
  simp only [Q_pair, Mode.sq, ← e, σ.normSq_eq, σ.hat_conv, IsBdd.conv, bdd a, bdd b, bdd a', bdd b', t.isBdd f, hat_central i e (t.isBdd f) (t.central_wave_function w),
    mul_one, mul_smul_comm, smul_mul_assoc, norm_smul]
  ring

theorem one_le (z : J.m π ≠ 0) : 1 ≤ J.m π := by
  have n : π ≠ .plain 0 := by rintro rfl; simp [m, o] at z
  have z := (J.m_nonneg o π).lt_of_ne' z
  obtain ⟨σ, i : σ.Irreducible, e⟩ := π.irr
  have mul {X Y} (x : X ∈ cone 𝓔 π σ) (y : Y ∈ cone 𝓔 π σ) : ‖X * Y‖ ^ 2 ≤ (if π = π.bar then J.m π / 2 else J.m π) * (‖X‖ ^ 2 * ‖Y‖ ^ 2) := by
    have Q := J.Q_pair π
    have p : 0 < if π = π.bar then J.m π / 2 else J.m π := by positivity
    generalize (if π = π.bar then J.m π / 2 else J.m π) = g at *
    refine sub_nonneg.1 (isClosed_Ici.closure_subset (map_mem_closure₂ (f := fun X Y => g * (‖X‖ ^ 2 * ‖Y‖ ^ 2) - ‖X * Y‖ ^ 2) (by fun_prop) x y ?_))
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    have := J.Q_conv o n a b
    simp only [Q, Mode.sq, ← e, σ.normSq_eq, σ.hat_conv, IsBdd.conv, bdd a, bdd b] at this
    exact sub_nonneg.2 (le_of_mul_le_mul_left (by linarith) p)
  let H := σ.hat (1 / 2 + π.t * I)
  have mem {A} (a : IsBdd A) : H A ∈ cone 𝓔 π σ := hat_mem_cone i e n a
  have key {A B M} (a : IsBdd A) (b : IsBdd B) (h : H A + I • H B = M) : ‖M * M‖ ^ 2 ≤ J.m π * (‖M‖ ^ 2 * ‖M‖ ^ 2) := by
    split_ifs at mul with r; swap
    · have : M ∈ cone 𝓔 π σ := by simpa [r, h] using cone_add (mem a) (cone_smul i e n (.re π (2 * I)) (mem b))
      exact mul this this
    have orth {A B} (a : IsBdd A) (b : IsBdd B) : ‖H A + I • H B‖ ^ 2 = ‖H A‖ ^ 2 + ‖H B‖ ^ 2 := by
      have s := π.tr_swap a b
      rw [← π.bar_tr, ← r] at s
      simp only [Mode.tr, ← e, σ.trace_eq, σ.hat_conv, IsBdd.conv, a, b, a.transpose, b.transpose, σ.hat_transpose'] at s
      rw [← Complex.ofReal_inj, Complex.ofReal_add]; simp only [← trace_star_mul]
      simp [add_mul, mul_add, show ((H A)ᴴ * H B).trace = ((H B)ᴴ * H A).trace from s, ← mul_assoc]
    have part {C} (c : IsBdd C) : ‖M * H C‖ ^ 2 ≤ J.m π / 2 * (‖M‖ ^ 2 * ‖H C‖ ^ 2) := by
      have := orth (a.conv c) (b.conv c)
      rw [show H (conv A C) = H A * H C from σ.hat_conv _ a c, show H (conv B C) = H B * H C from σ.hat_conv _ b c] at this
      rw [← h, add_mul, smul_mul_assoc, this, orth a b]; linarith [mul (mem a) (mem c), mul (mem b) (mem c)]
    have : ‖M * M‖ ≤ ‖M * H A‖ + ‖M * H B‖ := by nth_rw 2 [← h]; rw [mul_add]; exact norm_add_le_of_le le_rfl (by simp [norm_smul])
    grw [this, add_sq_le, part a, part b, ← h, orth a b]; linarith
  obtain ⟨a, d, k, -, t⟩ := exists_tilde π.t
  obtain ⟨v⟩ := i.1
  have b {c : Z → ℝ} (h : Continuous c) : IsBdd fun z => a (Z.pos z) * c z :=
    .of_continuous ((d.continuous.comp Z.continuous_pos).mul h) (hasCompactSupport_comp_pos k).mul_right
  have x : 0 < ‖tilde a π.t / σ.dim‖ := by simp [t, i.dim_pos]
  have l := key (b (c := fun z => (conj (σ.hom z v v)).re) (by fun_prop)) (b (c := fun z => (conj (σ.hom z v v)).im) (by fun_prop))
    (M := .single v v (tilde a π.t / σ.dim)) (by
      unfold H
      rw [σ.hat_pos_mul _ a (by simp [σ.real]), σ.hat_pos_mul _ a (by simp [σ.real])]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, σ.mean_apply]
      rw [← tilde, mul_left_comm I, ← mul_add, ← integral_const_mul,
        ← integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))]
      simp only [← mul_assoc, ← add_mul, mul_comm I (_ : ℝ), Complex.re_add_im, mul_comm (conj _), i.schur]
      simp [Matrix.single_apply, eq_comm, div_eq_mul_inv])
  generalize tilde a π.t / σ.dim = y at x l
  have s (y : ℂ) : ‖Matrix.single v v y‖ ^ 2 = ‖y‖ ^ 2 := by simp [frobenius_sq, Matrix.single_apply, apply_ite norm, ite_and]
  rw [Matrix.single_mul_single_same, s, s, norm_mul, mul_pow] at l
  exact (le_mul_iff_one_le_left (by positivity)).1 l

theorem discrete {χ} (h : χ ∈ Irr Z) (t : ℝ) : ∀ᶠ s in 𝓝 t, J.m ⟨χ, s, h⟩ ≠ 0 → s = t := by
  obtain ⟨A, a, p⟩ := Mode.exists_pos ⟨χ, t, h⟩ 𝓔
  have c : Continuous (normSq χ · A) := by
    obtain ⟨σ, -, rfl⟩ := h
    simp only [σ.normSq_eq _ (bdd a)]; exact (σ.continuous_hat (bdd a)).norm.pow 2
  filter_upwards [(c.tendsto t).eventually_const_lt (half_lt_self p), eventually_nhdsWithin_iff.1 ((((J.summable o a.1).comp_injective
    (i := fun s => ⟨χ, s, h⟩) fun _ _ => congrArg Mode.t).tendsto_cofinite_zero.mono_left (nhdsNE_le_cofinite t)).eventually_lt_const (half_pos p))] with s x y z
  exact by_contra fun n => (y n).not_gt (x.trans_le (le_mul_of_one_le_left ((half_pos p).trans x).le (J.one_le o z)))

end Weights
end GaussianFoundations.Zeros.Formula
