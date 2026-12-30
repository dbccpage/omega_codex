import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.MeanSquare
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.ZeroDetectingPairing

noncomputable section
namespace AutomorphicGLn.Density
open AutomorphicGLn.Statement AutomorphicGLn.Converse AutomorphicGLn.Converse.Zeros Filter Real Metric ComplexConjugate
open Complex (I)
open scoped Nat

theorem isNeg_filter {g : ℕ → ℂ} {Z : Multiset ℂ} {ε b : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hZ : ∀ z ∈ Z, ‖z‖ ^ 2 ≤ z.re) (g0 : ‖g 0‖ ≤ b)
    (h : ∀ l, ‖g l + (Z.map (· ^ (l + 1))).sum‖ ≤ b * ε ^ l) : IsNeg ε 0 (3 * b / ε ^ 3) g (Z.filter (ε ≤ ‖·‖)) := by
  have b0 := (norm_nonneg _).trans g0
  have sq (p : ℂ → Prop) [DecidablePred p] : ((Z.filter p).map (‖·‖ ^ 2)).sum ≤ 2 * b := calc
    _ ≤ (Z.map (‖·‖ ^ 2)).sum := by
      conv_rhs => rw [← Z.filter_add_not p, Multiset.map_add, Multiset.sum_add]
      exact le_add_of_nonneg_right (Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun _ _ => sq_nonneg _))
    _ ≤ Z.sum.re := (Multiset.sum_map_le_sum_map _ _ hZ).trans (map_multiset_sum Complex.reAddGroupHom Z).ge
    _ ≤ _ := by linarith [Z.sum.re_le_norm, norm_le_add_norm_add' (g 0) Z.sum, show ‖g 0 + Z.sum‖ ≤ b by simpa using h 0]
  have one : ∀ z ∈ Z.filter (ε ≤ ‖·‖), ‖z‖ ≤ 1 := fun z m => by nlinarith [hZ z (Multiset.mem_of_mem_filter m), z.re_le_norm]
  have card : (Z.filter (ε ≤ ‖·‖)).card ≤ 2 * b / ε ^ 2 := by
    grw [le_div_iff₀ (by positivity), ← sq (ε ≤ ‖·‖),
      ← Multiset.sum_map_le_sum_map (fun _ => ε ^ 2) _ fun z m => pow_le_pow_left₀ ε0.le (Multiset.mem_filter.1 m).2 2]
    simp
  refine ⟨card.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (pow_le_pow_of_le_one ε0.le ε1 (by norm_num))), one, fun l => ?_⟩
  rw [zero_mul, add_zero]
  obtain _ | l := l
  · simp only [zero_add, pow_one, Multiset.map_id']
    grw [norm_add_le, g0.trans (le_div_self b0 (pow_pos ε0 2) (pow_le_one₀ ε0.le ε1)), norm_multiset_sum_le,
      Multiset.sum_le_card_nsmul _ 1 (Multiset.forall_mem_map_iff.2 one), Multiset.card_map, nsmul_one, card]
    exact le_of_eq (by field_simp; ring)
  have rest : ‖((Z.filter (¬ε ≤ ‖·‖)).map (· ^ (l + 1 + 1))).sum‖ ≤ ε ^ l * (2 * b) := by
    grw [← sq (¬ε ≤ ‖·‖), ← Multiset.sum_map_mul_left, norm_multiset_sum_le, Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun z m => ?_
    grw [← le_of_not_ge (Multiset.mem_filter.1 m).2, ← pow_add]; simp
  have all := h (l + 1)
  rw [← Z.filter_add_not (ε ≤ ‖·‖), Multiset.map_add, Multiset.sum_add, ← add_assoc] at all
  have := norm_sub_le_of_le all rest
  grw [add_sub_cancel_right, pow_le_pow_of_le_one ε0.le ε1 l.le_succ] at this
  exact this.trans ((le_div_self (by positivity) ε0 ε1).trans (le_of_eq (by field_simp; ring)))

variable {k : Type} [Field k] [NumberField k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) {δ ε : ℝ}

def coef (σ τ : F.Form) (δ t : ℝ) (l : ℕ) : ℂ :=
  δ ^ (l + 1) * (dir (fun n => naive F σ τ n * (deg n : ℂ) ^ l) (1 + δ + t * I) / l !)

open scoped ComplexOrder in
theorem posSemidef_coef {ι : Type} [Fintype ι] (τ : ι → F.Form) (t : ι → ℝ) (δ0 : 0 < δ) (h : ∀ i j, Conv (naive F (τ i) (τ j)) 1) (l : ℕ) :
    (Matrix.of fun i j => coef (τ i) (τ j) δ (t j - t i) l).PosSemidef := by
  let w (n : Power k) : ℝ := δ ^ (l + 1) * exp ((1 - δ) * deg n) * weight l n
  let a (n : Power k) (i : ι) : ℂ := twisted (τ i) (t i) n
  have : HasSum (fun n => w n • Matrix.vecMulVec (a n) (star (a n))) (.of fun i j => coef (τ i) (τ j) δ (t j - t i) l) := by
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    refine (((((h i j).mul_pow l).summable (s := 1 + δ + (t j - t i : ℝ) * I) (by simpa)).hasSum.div_const _).mul_left _).congr_fun fun n => ?_
    change (w n : ℂ) * (a n i * conj (a n j)) = _
    rw [Complex.ofReal_mul, mul_assoc, term_twisted, shift, shift,
      show -(1 + δ + (t j - t i : ℝ) * I) * deg n = (1 - δ) * deg n + -(2 + (t j - t i : ℝ) * I) * deg n by ring, Complex.exp_add]
    push_cast; ring
  exact Matrix.posSemidef_is_closed.mem_of_tendsto this <| .of_forall fun s => Matrix.posSemidef_sum s fun n _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul (mul_nonneg (by positivity) (weight_nonneg l n))

def HasModel (σ τ : F.Form) (δ t ε B : ℝ) : Prop :=
  ∃ W, IsNeg ε 0 B (fun l => coef σ τ δ t l - pole σ τ * (δ / (δ + t * I)) ^ (l + 1)) W ∧
    ∀ ρ : ℂ, ρ.re < 1 → ε * ‖1 + δ + t * I - ρ‖ ≤ δ → analyticOrderNatAt (P.L σ τ) ρ ≤ W.count (δ / (1 + δ + t * I - ρ))

theorem injective_div (δ0 : 0 < δ) (c : ℂ) : Function.Injective fun ρ : ℂ => δ / (c - ρ) := fun _ _ h => by
  simpa [div_eq_mul_inv, δ0.ne'] using h

theorem norm_pole_le (σ τ : F.Form) {t q : ℝ} (δ0 : 0 < δ) (q0 : 0 ≤ q) (h : δ ≤ q * ‖δ + t * I‖) (l : ℕ) :
    ‖pole σ τ * (δ / (δ + t * I)) ^ l‖ ≤ q ^ l := by
  grw [norm_mul, show ‖(pole σ τ : ℂ)‖ ≤ 1 by unfold pole; split_ifs <;> simp, one_mul, norm_pow, norm_div, Complex.norm_of_nonneg δ0.le,
    div_le_of_le_mul₀ (norm_nonneg _) q0 h]

theorem norm_pole_le_one (σ τ : F.Form) (t : ℝ) (δ0 : 0 < δ) (l : ℕ) : ‖pole σ τ * (δ / (δ + t * I)) ^ l‖ ≤ 1 :=
  (norm_pole_le σ τ δ0 zero_le_one (by simpa using (δ + t * I).re_le_norm) l).trans (one_pow l).le

variable [IsImaginaryQuadratic k]

include P in
theorem coef_zero_le (K : ℕ) : ∃ C ≥ 0, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ t,
    ‖coef σ τ δ t 0‖ ≤ C * (1 + δ * log Y) := by
  obtain ⟨C, H⟩ := hasMeanSquares P K
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [H, tendsto_log_atTop.eventually_ge_atTop 0] with Y H Y1 σ hσ τ hτ δ hδ t
  have δ0 := hδ.1
  have := (conv_of_sum_le (a := naive F σ τ) (x := 1 + δ) (B := C * (1 / δ + log Y)) fun T => by
    have both := add_le_add (H σ hσ δ hδ T) (H τ hτ δ hδ T)
    rw [← Finset.sum_add_distrib, ← two_mul] at both
    refine le_of_mul_le_mul_left (le_trans ?_ both) two_pos
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [naive, mangoldt, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (log_natCast_nonneg _)]
    linarith [show 0 ≤ log (ResidueFieldSize n.1) * (‖F.seq σ n‖ - ‖F.seq τ n‖) ^ 2 * exp (-(1 + δ) * deg n) by positivity]).2 (1 + δ + t * I) (by simp)
  simp only [coef, zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  grw [norm_mul, this, Complex.norm_of_nonneg δ0.le, ← le_abs_self]
  exact le_of_eq (by field_simp)

theorem exists_model (K : ℕ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) : ∃ δ₀ > 0, ∃ C > 0, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y,
    Conv (naive F σ τ) 1 ∧ ∀ δ ∈ Set.Ioc 0 δ₀, 1 ≤ δ * log Y → ∀ B ≥ C * (δ * log Y), ∀ t, |t| ≤ 2 * Y → HasModel P σ τ δ t ε B := by
  obtain ⟨r, ⟨r1, hr⟩, C, C0, H⟩ := exists_naive P K
  obtain ⟨D, D0, first⟩ := coef_zero_le P K
  have r0 := sub_pos.2 r1
  refine ⟨ε * (r - 1), by positivity, 3 * (C + 2 * D + 1) / ε ^ 3, by positivity, ?_⟩
  filter_upwards [H, first] with Y H first σ hσ τ hτ
  obtain ⟨conv, H⟩ := H σ hσ τ hτ
  refine ⟨conv, fun δ ⟨δ0, δr⟩ one B hB t ht => ?_⟩
  obtain ⟨Z, _, h, E, H⟩ := H t ht
  have δ1 : δ ≤ 1 := by nlinarith
  have sub : closedBall (1 + δ + t * I) (r - 1) ⊆ closedBall (2 + t * I) r := closedBall_subset_closedBall' <| by
    rw [Complex.dist_of_im_eq (by simp), dist_eq, abs_of_nonpos] <;> simp <;> linarith
  have N := isNeg_filter (g := fun l => coef σ τ δ t l - pole σ τ * (δ / (δ + t * I)) ^ (l + 1))
    (Z := Z.map fun ρ => δ / (1 + δ + t * I - ρ)) (b := (C + 2 * D + 1) * (δ * log Y)) ε0 ε1 ?_ ?_ ?_
  · refine ⟨_, N.mono ε0.le le_rfl (le_trans (le_of_eq (by ring)) hB), fun ρ lt near => ?_⟩
    have pos : 0 < ‖1 + δ + t * I - ρ‖ := lt_of_lt_of_le (by simp; linarith) (Complex.re_le_norm _)
    have m := sub (mem_closedBall_iff_norm'.2 (le_of_mul_le_mul_left (near.trans δr) ε0))
    rw [Multiset.count_filter_of_pos (by rwa [norm_div, Complex.norm_of_nonneg δ0.le, le_div_iff₀ pos]),
      Multiset.count_map_eq_count' _ _ (injective_div δ0 _)]
    exact ENat.toNat_le_of_le_natCast (E.count ρ (closedBall_subset_closedBall (by linarith) m) (.inr (by rintro rfl; simp at lt))).le
  · refine Multiset.forall_mem_map_iff.2 fun ρ m => ?_
    rw [norm_div, div_eq_mul_inv (δ : ℂ), Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.norm_of_nonneg δ0.le,
      div_pow, sq δ, mul_div_assoc]
    gcongr; simp; linarith [(E.mem ρ m).2.1]
  · grw [norm_sub_le, first σ hσ τ hτ δ ⟨δ0, δ1⟩, norm_pole_le_one σ τ t δ0]; nlinarith
  · intro l
    have main := norm_dir_pow_sub_le conv (fun ρ m => (E.mem ρ m).2.1) r0 (by simpa) (fun s hs => H s (sub hs)) l
    refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_mul_le_of_le (norm_pow_le (δ : ℂ) (l + 1)) main).trans ?_)
    · simp only [Multiset.map_map, Function.comp_def, coef, div_eq_mul_inv (δ : ℂ), mul_pow, Multiset.sum_map_mul_left,
        show 1 + δ + t * I - 1 = δ + t * I by ring]
      ring
    · rw [Complex.norm_of_nonneg δ0.le]
      calc _ = C * (δ * log Y) * (δ / (r - 1)) ^ l := by rw [div_pow]; ring
        _ ≤ _ := by gcongr; exacts [by linarith, (div_le_iff₀ r0).2 δr]

end AutomorphicGLn.Density
