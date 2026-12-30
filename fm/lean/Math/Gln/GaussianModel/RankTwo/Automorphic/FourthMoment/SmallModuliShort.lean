import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.CongruentPairSums
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.QuadraticCharacters

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset ComplexConjugate
open Complex (I)
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} {𝔞 : Ideal (𝓞 F)} {g : ℝ → ℂ}

namespace Sums

def polar : ℂ × ℂ × ℂ →ₗ[ℂ] Fin 7 → ℂ where
  toFun z i := z.1 + (z.2.1 + z.2.2 * i) * exp (-(i : ℝ) / 2)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

theorem exists_defect {l} (k : Kills l) : ∃ T : (Fin 7 → ℂ) →L[ℂ] Fin 7 → ℂ, (∀ z, T (polar z) = 0) ∧ ∃ C ≥ 0, ∀ {f f' B E},
    ‖f‖ ≤ B ∧ ‖T f‖ ≤ E → ‖f'‖ ≤ B ∧ ‖T f'‖ ≤ E → ‖∑ i, l i * (f i * conj (f' i))‖ ≤ C * (B * E) := by
  obtain ⟨π, e⟩ := polar.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨T, t⟩ : ∃ T : (Fin 7 → ℂ) →L[ℂ] Fin 7 → ℂ, ∀ f, T f = f - π f := ⟨LinearMap.toContinuousLinearMap (.id - polar.range.subtype ∘ₗ π), fun _ => rfl⟩
  refine ⟨T, fun z => ?_, (∑ i, |l i|) * (2 + ‖T‖), by positivity, fun {f f' B E} h h' => ?_⟩
  · rw [t, sub_eq_zero]; exact congr(($e.symm ⟨polar z, z, rfl⟩).1)
  have le (f f' : Fin 7 → ℂ) : ‖∑ i, l i * (f i * conj (f' i))‖ ≤ (∑ i, |l i|) * (‖f‖ * ‖f'‖) := by
    grw [norm_sum_le, sum_mul]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    gcongr <;> apply norm_le_pi_norm
  have zero : ∑ i, l i * ((π f).1 i * conj ((π f').1 i)) = 0 := by
    obtain ⟨_, ⟨p, q, s⟩, rfl⟩ := π f
    obtain ⟨_, ⟨p', q', s'⟩, rfl⟩ := π f'
    have m (p q) (z : ℂ) (h : p ≤ 2 ∧ q ≤ p := by decide) := congr(z * $(k 0 p h.1 q h.2))
    have := congr($(m 0 0 (p * conj p')) + $(m 1 0 (p * conj q' + q * conj p')) + $(m 1 1 (p * conj s' + s * conj p')) +
      $(m 2 0 (q * conj q')) + $(m 2 1 (q * conj s' + s * conj q')) + $(m 2 2 (s * conj s')))
    simp only [Complex.ofReal_sum, mul_sum, ← sum_add_distrib, Complex.ofReal_zero, mul_zero, zero_add] at this
    refine (sum_congr rfl fun i _ => ?_).trans this
    simp [polar, -Complex.ofReal_exp]; ring
  have : ∑ i, l i * (f i * conj (f' i)) = ∑ i, l i * (T f i * conj (f' i)) + ∑ i, l i * ((f - T f) i * conj (T f' i)) := by
    rw [← sub_eq_zero, ← zero, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [t, Pi.sub_apply, map_sub]; ring
  have b := (norm_nonneg _).trans h.1
  have e := (norm_nonneg _).trans h.2
  grw [this, norm_add_le, le, le, h.2, h'.2, h'.1, norm_sub_le, T.le_opNorm, h.1]
  exact le_of_eq (by ring)

def height (j D : ℝ) (χ : 𝓞 F → ℂ) : ℝ := (if χ ^ 3 = χ then 1 else 0) * (exp (0.001 * j) / D) + exp (-0.69 * j)

theorem model_le (w : Weight a g) : ∃ C ≥ 0, ∀ j ≥ 0, ∀ y ≥ 2.9 * j, ∀ ψ : Hecke F, ψ.Primitive → ∀ D ≥ 1, ∀ ℓ ≥ log D, ∀ E ≥ 1, ∀ R ≥ 1,
    cond ψ * E ≤ R * exp j → ‖fun i : Fin 7 => model a g ψ ℓ (y + i)‖ ≤ C * R ^ 2 * height j D ψ.fin ∧
      ∃ z, ‖(fun i : Fin 7 => model a g ψ ℓ (y + i)) - polar z‖ ≤ C * R ^ 2 * exp (-1.39 * j) / E := by
  obtain ⟨C, h⟩ := w.polar 0.001 (by norm_num) (by norm_num)
  refine ⟨1001 * |C|, by positivity, fun j p y ge ψ prim D d ℓ l E e R r le => ?_⟩
  obtain ⟨P, P', p₀, p₁, quad, h⟩ := h ψ prim
  have c : 0 ≤ cond ψ := mul_nonneg (by positivity) (zero_le_one.trans (one_le_archSize ..))
  have l₀ := (Real.log_nonneg d).trans l
  have pow (α : ℝ) (h : 0 ≤ α ∧ α ≤ 2) : cond ψ ^ α * E ^ α ≤ R ^ 2 * exp (α * j) := by
    obtain ⟨_, _⟩ := h
    grw [← Real.mul_rpow c (by positivity), le, Real.mul_rpow (by positivity) (by positivity), mul_comm α, Real.exp_mul, ← Real.rpow_two]
    gcongr
  have pow' (α h) := (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow e (And.left h))).trans (pow α h)
  let φ := Complex.exp ((-(drift ψ * ℓ) : ℝ) * I)
  let main (u : ℝ) := φ * (P * exp (-ℓ) + (P'.1 + P'.2 * (u - ℓ : ℝ)) * exp (-(u + ℓ) / 2))
  have err (u) (ge : 2.9 * j ≤ u) : ‖model a g ψ ℓ u - main u‖ ≤ |C| * R ^ 2 * exp (-1.39 * j) / E := by
    have : cond ψ ^ (3 / 2 + 0.001 : ℝ) ≤ R ^ 2 * exp ((3 / 2 + 0.001) * j) / E := by
      grw [le_div_iff₀ (by positivity), ← pow _ (by norm_num), ← Real.self_le_rpow_of_one_le e (by norm_num)]
    trans ‖Complex.exp ((-(drift ψ * u) : ℝ) * I) * exp (-u)‖ * (C * cond ψ ^ (3 / 2 + 0.001 : ℝ) * exp (0.001 * (u - ℓ)))
    · grw [← h, ← norm_mul]
      refine (congrArg _ ?_).le
      simp only [model, main, φ, sub_sub_eq_add_sub]
      rw [show -(drift ψ * ℓ) = -(drift ψ * u) + drift ψ * (u - ℓ) by ring, show -ℓ = -u + (u - ℓ) by ring,
        show -(u + ℓ) / 2 = -u + (u - ℓ) / 2 by ring]
      simp only [Real.exp_add, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
      ring
    grw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg (by positivity)]
    nth_grw 1 [le_abs_self C]
    grw [this, ← show -u + (3 / 2 + 0.001) * j + 0.001 * (u - ℓ) ≤ -1.39 * j by linarith, Real.exp_add, Real.exp_add]
    exact le_of_eq (by ring)
  have big (i : Fin 7) : 2.9 * j ≤ y + i := le_add_of_le_of_nonneg ge (by positivity)
  refine ⟨(pi_norm_le_iff_of_nonempty _).2 fun i => ?_, φ • (P * exp (-ℓ), (exp (-(y + ℓ) / 2) : ℂ) • (P'.1 + P'.2 * (y - ℓ), P'.2)),
    (pi_norm_le_iff_of_nonempty _).2 fun i => le_trans (le_of_eq ?_) ((err _ (big i)).trans (by gcongr; linarith [abs_nonneg C]))⟩
  · specialize big i
    generalize y + i = u at big
    grw [le_abs_self C, pow' _ (by norm_num)] at p₀ p₁
    have first : ‖P * exp (-ℓ)‖ ≤ |C| * R ^ 2 * ((if ψ.fin ^ 3 = ψ.fin then 1 else 0) * (exp (0.001 * j) / D)) := by
      split_ifs with q
      · grw [norm_mul, Complex.norm_of_nonneg (by positivity), p₀, Real.exp_neg, ← Real.le_exp_of_log_le l]
        exact le_of_eq (by ring)
      · simp [not_not.1 (mt quad q)]
    have second : ‖(P'.1 + P'.2 * (u - ℓ : ℝ)) * exp (-(u + ℓ) / 2)‖ ≤ 1000 * |C| * R ^ 2 * exp (-0.69 * j) := by
      have : 1 + ‖u - ℓ‖ ≤ 1000 * exp (0.001 * (u + ℓ)) := by
        grw [← Real.add_one_le_exp, norm_sub_le, Real.norm_of_nonneg l₀, Real.norm_of_nonneg] <;> linarith
      grw [norm_mul, Complex.norm_of_nonneg (by positivity), norm_add_le, norm_mul, norm_fst_le, norm_snd_le, ← mul_one_add, Complex.norm_real, this, p₁,
        ← show (3 / 4 + 0.001) * j + 0.001 * (u + ℓ) + -(u + ℓ) / 2 ≤ -0.69 * j by linarith, Real.exp_add, Real.exp_add]
      exact le_of_eq (by ring)
    grw [norm_le_norm_add_norm_sub' _ (main u), err u big, div_le_self (by positivity) e, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_add_le, second,
      show -1.39 * j ≤ -0.69 * j by linarith, height]
    linarith [norm_nonneg (P * exp (-ℓ))]
  · refine congrArg (‖model a g ψ ℓ (y + i) - ·‖) (a₁ := polar _ i) ?_
    simp only [main, show -(y + i + ℓ) / 2 = -(y + ℓ) / 2 + -(i : ℝ) / 2 by ring, Real.exp_add]
    simp [polar, -Complex.ofReal_exp]; ring

theorem map_linear_le {A} (r : Resolution a 𝔞 A) (k : HasCompactSupport g) {x : _ × _} {𝔠 χ ξ} (d : x.1 ≠ ⊥) (n : x.2 ≠ ⊥) (m : χ ∈ chars 𝔠)
    (T : (Fin 7 → ℂ) →L[ℂ] Fin 7 → ℂ) {y M : ℝ} (h : ∀ ψ : Hecke F, ψ.Primitive → ψ.𝔪 = 𝔠 → ψ.fin = χ → ∀ ℓ ≥ log (Ideal.absNorm x.1),
      ‖T fun i => model a g ψ ℓ (y + i)‖ ≤ M * (1 + archSize ψ 0 / size ξ) ^ A) : ‖T fun i => linear r g x 𝔠 χ ξ (y + i)‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun p => ?_
  obtain ⟨ψ, good, ℓ, l, le⟩ := linear_le r k d n m ξ univ (LinearMap.toMatrix' T.1 p) fun i => y + i
  have e (f : Fin 7 → ℂ) : ∑ i, LinearMap.toMatrix' T.1 p i * f i = T f p := congrFun (LinearMap.toMatrix'_mulVec T.1 f) p
  have := one_le_archSize ψ 0; have := size_pos ξ
  rw [e, e] at le
  exact le_of_mul_le_mul_right (le.trans ((norm_le_pi_norm _ p).trans (h ψ good.1 good.2.1 good.2.2.1 ℓ l))) (by positivity)

theorem product_le (w : Weight a g) (r : Resolution a 𝔞 2) {l} (k : Kills l) : ∃ C ≥ 0, ∀ j ≥ 0, ∀ y ≥ 2.9 * j, ∀ 𝔮 ≠ ⊥, ∀ R ≥ 1, ∀ ξ ξ' : Point F,
    Ideal.absNorm 𝔮 * size ξ ≤ R * exp j → Ideal.absNorm 𝔮 * size ξ' ≤ R * exp j → ∀ x ∈ triples (F := F) 𝔮, ∀ χ ∈ chars x.2,
      ‖∑ i, l i * (linear r g x.1 x.2 χ ξ (y + i) * conj (linear r g x.1 x.2 χ ξ' (y + i)))‖ ≤
        C * exp (-1.39 * j) / (x.1.1.absNorm * x.1.2.absNorm) * R ^ 4 * height j x.1.1.absNorm χ := by
  obtain ⟨T, zero, C, p, bil⟩ := exists_defect k
  obtain ⟨M, q, mod⟩ := model_le w
  refine ⟨C * M ^ 2 * ‖T‖, by positivity, fun j pos y ge 𝔮 n R one ξ ξ' s s' x t χ m => ?_⟩
  obtain rfl := (mem_triples n).1 t
  simp only [ne_eq, Ideal.mul_eq_bot, not_or] at n
  have d := one_le_absNorm n.1.1
  suffices h : ∀ ξ, (x.1.1 * x.1.2 * x.2).absNorm * size ξ ≤ R * exp j →
      ‖fun i : Fin 7 => linear r g x.1 x.2 χ ξ (y + i)‖ ≤ M * R ^ 2 * height j x.1.1.absNorm χ ∧
      ‖T fun i => linear r g x.1 x.2 χ ξ (y + i)‖ ≤ ‖T‖ * M * R ^ 2 * exp (-1.39 * j) / (x.1.1.absNorm * x.1.2.absNorm) from
    (bil (h ξ s) (h ξ' s')).trans_eq (by ring)
  intro ξ s
  have := size_pos ξ
  have key (ψ : Hecke F) (p) (e : ψ.𝔪 = x.2) (ℓ l) := mod j pos y ge ψ p _ d ℓ l _ (one_le_mul_of_one_le_of_one_le d (one_le_absNorm n.1.2))
    (R * (1 + archSize ψ 0 / size ξ)) (one_le_mul_of_one_le_of_one_le one (le_add_of_nonneg_right (by have := one_le_archSize ψ 0; positivity))) (by
      have := one_le_archSize ψ 0
      grw [mul_right_comm R, ← s, ← le_add_of_nonneg_left zero_le_one, cond, e]
      exact le_of_eq (by simp only [map_mul, Nat.cast_mul]; field_simp))
  refine ⟨map_linear_le r w.compact n.1.1 n.1.2 m (.id ..) fun ψ p e f ℓ l => (key ψ p e ℓ l).1.trans_eq (by rw [f]; ring),
    map_linear_le r w.compact n.1.1 n.1.2 m T fun ψ p e _ ℓ l => ?_⟩
  obtain ⟨z, h⟩ := (key ψ p e ℓ l).2
  grw [← sub_zero (T _), ← zero z, ← map_sub, T.le_opNorm, h]
  exact le_of_eq (by ring)

variable (F) in
theorem sum_height (c : ℝ) : ∃ C ≥ 0, ∀ j ≥ 0, ∀ D ≥ 1, ∀ X ≤ exp (j + c) / D,
    ∑ 𝔠 ∈ ideals F X, D / totient 𝔠 * ∑ χ ∈ chars 𝔠, height j D χ ≤ C * exp (0.34 * j) := by
  obtain ⟨C, p, quad⟩ := sum_quadratic F
  obtain ⟨M, q, card⟩ := card_ideals_le F
  refine ⟨C * exp |c| ^ (0.3 : ℝ) + M * exp c, by positivity, fun j pos D d X le => ?_⟩
  trans ∑ 𝔠 ∈ ideals F X, (#{χ ∈ chars 𝔠 | χ ^ 3 = χ} / totient 𝔠 * exp (0.001 * j) + #(chars 𝔠) / totient 𝔠 * (D * exp (-0.69 * j)))
  · refine sum_le_sum fun 𝔠 _ => le_of_eq ?_
    simp only [height, sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul]
    field_simp
  rw [sum_add_distrib, add_mul, ← sum_mul, ← sum_mul]
  refine add_le_add ?_ ?_
  · have : X ≤ exp (j + |c|) := by grw [le, div_le_self (by positivity) d, ← le_abs_self]
    grw [sum_le_sum_of_subset_of_nonneg (ideals_mono this) fun _ _ _ => by positivity, quad _ (Real.one_le_exp (by positivity)),
      ← show j * 0.3 + 0.001 * j ≤ 0.34 * j by linarith, Real.exp_add, Real.exp_add, Real.mul_rpow (by positivity) (by positivity), Real.exp_mul j]
    exact le_of_eq (by ring)
  · grw [sum_le_card_nsmul _ _ 1 fun 𝔠 m => by grw [card_chars_le (mem_ideals.1 m).1, div_self_le_one], nsmul_one, ideals_mono le, card _ (by positivity),
      ← show j + -0.69 * j ≤ 0.34 * j by linarith, Real.exp_add, Real.exp_add]
    exact le_of_eq (by field_simp)

end Sums
open Sums

theorem short (w : Weight a g) (r : ∀ A, Nonempty (Resolution a 𝔞 A)) : Short a 𝔞 g := by
  intro l k c
  obtain ⟨r⟩ := r 2
  obtain ⟨C, p, prod⟩ := product_le w r k
  obtain ⟨M, q, sum⟩ := sum_height F c
  refine ⟨(∑' x, r.w x) * (C * M), fun j pos y ge => ⟨fun 𝔮 => ∑ x ∈ triples 𝔮,
    r.w x.1 * C * exp (-1.39 * j) * (x.1.1.absNorm / totient x.2 * ∑ χ ∈ chars x.2, height j x.1.1.absNorm χ),
    fun 𝔮 => sum_nonneg fun x _ => by have := r.nonneg x.1; unfold height; positivity, ?_, fun 𝔮 m R one ξ ξ' s s' => ?_⟩⟩
  · rw [sum_triples, mul_assoc]
    refine sum_le_total r (by positivity) fun x m => ?_
    simp only [mem_product, mem_ideals] at m
    have d := one_le_absNorm m.1.1; have := r.nonneg x
    dsimp only
    grw [← mul_sum, sum j pos _ d _ (by grw [← one_le_absNorm m.2.1, mul_one]), show -1.05 * j = -1.39 * j + 0.34 * j by ring, Real.exp_add]
    exact le_of_eq (by ring)
  have n := (mem_ideals.1 m).1
  simp only [pair_eq r w.compact n, mul_sum _ _ (l _ : ℂ), mul_left_comm (l _ : ℂ) (Sums.weight r _ : ℂ), sum_comm (s := univ), ← mul_sum _ _ (Sums.weight r _ : ℂ)]
  grw [norm_sum_le, sum_mul]
  refine sum_le_sum fun x t => ?_
  have := weight_nonneg r x
  grw [norm_mul, Complex.norm_of_nonneg this, norm_sum_le, sum_le_sum (prod j pos y ge 𝔮 n R one ξ ξ' s s' x t), ← mul_sum]
  simp only [← (mem_triples n).1 t, ne_eq, Ideal.mul_eq_bot, not_or] at n
  have := absNorm_pos n.1.1; have := absNorm_pos n.1.2
  exact le_of_eq (by unfold Sums.weight; field_simp)

end Automorphic.Fourth
