import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.TaylorPolynomial
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Weight
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.WeightsMetrics

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {f : AffineLeaf → Cl}

def onBase (r : ℕ) (A : (Hs → Cl) → Hs → Cl) (f : AffineLeaf → Cl) (y : AffineLeaf) : Cl := ∑ e ∈ exponents r, A (fibreCoeff e f) y.1 * ∏ j, y.2 j ^ e j

theorem fibreCoeff_onBase {r e} (m : e ∈ exponents r) (A f) : fibreCoeff e (onBase r A f) = A (fibreCoeff e f) := by
  ext z
  rw [fibreCoeff, fibrePol_eq (p := ∑ e ∈ exponents r, .monomial e (A (fibreCoeff e f) z)) (by simp [onBase, MvPolynomial.eval_monomial])]
  simp [-mem_exponents, MvPolynomial.coeff_sum, m]

theorem fibreCoeff_mem_sec {R B} (m : f ∈ Sec 𝕜 (region AffineLeaf R) fun _ => B) (e) : fibreCoeff e f ∈ Sec 𝕜 (region Hs R) fun _ => B :=
  ⟨isFn_fibreCoeff m.1 e, fun z k => by
    simpa using (fibreCoeff_le_iff m.1 z (ρ := 1)).2 (fun ζ l => m.2 _ (mem_region_aff.2 ⟨k, l.trans (one_le_pow₀ one_lt_ell.le)⟩)) e⟩

theorem isOper_onBase (r : ℝ) {A : σ → (Hs → Cl) → Hs → Cl} (a : IsOper A) : IsOper fun i => onBase (expo r i) (A i) where
  linear := a.linear.imp fun _ h => h.mono fun i h 𝕜 l =>
    { isFn k := by
        have := fun e => (h 𝕜 l).isFn (isFn_fibreCoeff k e)
        unfold onBase; fun_prop
      add {f g} p q := by
        have this (e) : fibreCoeff e (f + g) = fibreCoeff e f + fibreCoeff e g := by ext; simp [fibreCoeff, fibrePol_add p q]
        ext; simp [onBase, this, (h 𝕜 l).add (isFn_fibreCoeff p _) (isFn_fibreCoeff q _), add_mul, Finset.sum_add_distrib]
      smul {c f} m p := by
        have this (e) : fibreCoeff e (c • f) = c • fibreCoeff e f := by ext; simp [fibreCoeff, fibrePol_smul p]
        ext; simp [onBase, this, (h 𝕜 l).smul m (isFn_fibreCoeff p _), mul_assoc, Finset.mul_sum] }
  le R := by
    obtain ⟨⟨R', s, a⟩, t, b⟩ := And.intro (a.le R) ((IsCount.expo (σ := σ) r).pow_le_size (ℓ ^ R))
    refine ⟨R', s + t, ?_⟩
    filter_upwards [a, b] with i a b 𝕜 f m y k
    rw [mem_region_aff] at k
    refine nnnorm_sum_le_of_forall_le fun e l => (nnnorm_monomial_le (pi_nnnorm_le_iff.1 k.2) _ _).trans ?_
    grw [size_add, a 𝕜 _ (fibreCoeff_mem_sec m e) _ k.1, pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (mem_exponents.1 l).le, b]

theorem exists_bdd_onBase {M : Lam.Label K AffineLeaf Aff AffineTransversal} {w₀ w r H : ℝ} {t} (m : t ∈ thetas M w₀ w) (p : 0 < w₀) (q : 0 < H) (l : r ≤ H) :
    ∃ b, ∀ R : ℕ, M.Bdd R (b + 6 * (w₀ + H) * R) (M.app (fun i => onBase (expo r i) fun f => f) t) := by
  obtain ⟨-, τ, h⟩ := mem_thetas.1 (thetas_mono (le_abs_self w) m)
  let b := τ + |w| * 3 / Real.log ℓ
  refine ⟨b, fun R => Cuts.Le.bdd (ρ := stair fun R => b + 6 * (w₀ + H) * R) ?_
    (.of_forall fun i _ _ y k => by simp only [stair]; gcongr; exact Lam.level_le.2 k)⟩
  refine h.app ((IsMetric.size τ).mul (isMetric_weight ..)).toIsWeight (isOper_onBase r .id) (.of_forall fun 𝕜 R₀ ε e => ⟨R₀, ?_⟩)
  filter_upwards [pow_exponent_le_size (σ := σ) (s := w₀) (t := 2 * w₀) (by linarith) (by linarith),
    pow_exponent_le_size (σ := σ) (s := r) (t := 3 * H) (by linarith) (by linarith)] with i u v g _ f m y k
  refine le_mul_of_one_le_of_le (one_le_size.2 e.le) (nnnorm_sum_le_of_forall_le fun e l => ?_)
  obtain ⟨y₁, y₂⟩ := mem_region_aff.1 (Lam.level_le.1 (le_refl (Lam.level y)))
  unfold stair; generalize Lam.level y = R at y₁ y₂
  have o : (1 : ℝ≥0) ≤ ℓ ^ R := one_le_pow₀ one_lt_ell.le
  have c := (fibreCoeff_le_iff m.1 y.1 (ρ := (ℓ ^ R)⁻¹) (B := Lam.size b i * ((ℓ ^ R) ^ 3) ^ expo w₀ i)).2 (fun ζ s => by
    have : (height y.1 * ‖ζ‖ : ℝ) ≤ 1 := NNReal.coe_le_one.2 ((mul_le_mul' (mem_region_iff_height.1 y₁) s).trans mul_inv_le_one)
    have : growth (y.1, ζ) ≤ 3 := by grw [growth_le]; dsimp only; grw [this]; simp
    refine (m.2 (y.1, ζ) (mem_region_aff.2 ⟨(mem_region_aff.1 k).1, s.trans ((inv_le_one_of_one_le₀ o).trans (one_le_pow₀ one_lt_ell.le))⟩)).trans ?_
    simp only [weight_eq, b]
    grw [this, canon_le, mem_region_iff_height.1 y₁, size_add, mul_assoc, mul_comm (_ ^ _)]) e
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (one_pos.trans_le o) _)] at c
  grw [nnnorm_monomial_le (pi_nnnorm_le_iff.1 y₂), c, pow_le_pow_right₀ o (mem_exponents.1 l).le]
  calc _ = Lam.size b i * (ℓ ^ expo w₀ i) ^ (3 * R) * (ℓ ^ expo r i) ^ (2 * R) := by ring
    _ ≤ _ := by grw [u, v]; simp only [size_pow, ← size_add, Lam.size_le_size]; push_cast; linarith

end SteinbergRankThree.Coordinates.Theta
