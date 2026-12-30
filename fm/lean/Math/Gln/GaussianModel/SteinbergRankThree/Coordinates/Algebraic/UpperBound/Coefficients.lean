import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.PolynomialApproximation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.TaylorPolynomial
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.BinomialJets

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology Maass Half Real Matrix
open Lam (expo)
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {w₀ w w' η : ℝ} {m : ℕ} {z : Hs} {f g : AffineLeaf → Cl} {J : Type} {i : σ}

variable (z η m w i) in
def coefficients (f : AffineLeaf → Cl) (u : Jet Hs (expo η i) × Idx (fun _ => m) w i) : Cl :=
  jetOf _ z (fun y => coef₃ y.vec m (u.2 ·) (fibrePol f y)) u.1

theorem isFn_coef (h : IsFn 𝕜 f) (m k) : IsFn 𝕜 fun y : Hs => coef₃ y.vec m k (fibrePol f y) := (isColumn_vec isFn_id).coef₃ m k (isFnPol_fibrePol h)

theorem coefficients_add (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) : coefficients w η m z i (f + g) = coefficients w η m z i f + coefficients w η m z i g := by
  ext; simp [coefficients, fibrePol_add h k, jetOf_add (isFn_coef h _ _) (isFn_coef k _ _)]

theorem coefficients_smul (h : IsFn 𝕜 f) (c : Cl) : coefficients w η m z i (c • f) = c • coefficients w η m z i f := by
  ext; simp [coefficients, fibrePol_smul h, jetOf_const_mul c (isFn_coef h _ _)]

theorem actOn_mulVec {ι κ : σ → Type} [Fintype (ι i)] {n : σ → ℕ} {b : Hs → ∀ i, Matrix (κ i) (ι i) Cl} {x : ι i → Hs → Cl} {p}
    (h : ∀ u, IsFn 𝕜 fun y => b y i p u) (k : ∀ u, IsFn 𝕜 (x u)) (d) :
    (actOn (fun i => jetMul (n i) z) b i *ᵥ fun u => jetOf _ z (x u.2) u.1) (d, p) = jetOf _ z (fun y => ∑ u, b y i p u * x u y) d := by
  rw [jetOf_sum fun u _ => (h u).mul (k u), Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun u _ => by rw [← jetMul_mulVec (h u) (k u)]; rfl

theorem boxCoeff_sub_le (h : IsFn 𝕜 f) {R} (r : z ∈ region Hs R) {A : J → Addr → ℝ} {a p} (k : p ∈ jetsOf m (σ.N i) (A a)) {B : ℝ}
    (l : ∀ y ∈ region Hs R, size y.vec m 1 (fibrePol f y - truncateBinomials y.vec m (w * unitDeg (fun _ => m) i) (fibrePol f y)) ≤ B) (d : Jet Hs (expo η i)) :
    ‖boxCoeff z (fun y => f (slide (matL p.1) y)) d.1 p.2 - (thinJetTests σ z η m w A a i *ᵥ coefficients w η m z i f) (d, p)‖ ≤
      B * ℓ ^ ((R + 1) * expo η i) := by
  have fn (u) : IsFn 𝕜 fun y : Hs => Many.point y.vec (fun _ => m) w A a i p u := by
    simp only [Many.point_apply, k, ite_true]
    exact (((isColumn_vec isFn_id).binom₃ ..).shifted fun _ => (isColumn_vec isFn_id).isFn _).coeff _
  have e : (thinJetTests σ z η m w A a i *ᵥ coefficients w η m z i f) (d, p) =
      jetOf _ z (fun y => ∑ u, Many.point y.vec (fun _ => m) w A a i p u * coef₃ y.vec m (u ·) (fibrePol f y)) d :=
    actOn_mulVec (b := fun y => Many.point y.vec (fun _ => m) w A a) fn (fun u => isFn_coef h m (u ·)) d
  have fn₁ := isFn_fibreCoeff (f := fun y => f (slide (matL p.1) y)) (𝕜 := 𝕜) (by fun_prop) p.2
  have fn₂ : IsFn 𝕜 fun y : Hs => ∑ u, Many.point y.vec (fun _ => m) w A a i p u * coef₃ y.vec m (u ·) (fibrePol f y) :=
    .sum fun u _ => (fn u).mul (isFn_coef h _ _)
  refine le_of_eq_of_le ?_ (norm_jetOf_le (fn₁.sub fn₂) (fun y r => ?_) r d)
  · rw [e, jetOf_sub fn₁ fn₂]; rfl
  convert size_one_le_iff.1 (l y r) _ k.1 p.2 using 2
  rw [map_sub, MvPolynomial.coeff_sub, fibreCoeff, fibrePol_slide h]
  exact congrArg _ ((Many.point_mulVec A a i (polyInverse y.vec _ w i (fibrePol f y)) p).trans (by simp [k, poly_polyInverse]))

variable (σ) in
theorem exists_coefficients (p : 0 ≤ w) (l : w < w') (w₀ η x) (z : Hs) (A : J → Addr → ℝ) :
    ∃ C, ∀ t : ℝ, ∀ᶠ m in atTop, ∃ R, ∀ᶠ i in σ.𝒰, ∀ 𝕜 : Coef, 𝕜.Has z → ∃ θ : Sec 𝕜 (region AffineLeaf R) (weight w₀ w i x) →ₗ[𝕜.int] _ → Cl,
      ∀ f, θ f ∈ 𝕜.cube _ 1 ∧ ∀ a, (∀ r, ‖(thinJetTests σ z η m w' A a i *ᵥ θ f) r‖ ≤ exp (-(log ℓ * t) * σ.N i)) →
        ∀ p ∈ jetsOf m (σ.N i) (A a), ∀ d : Jet Hs (expo η i), ‖boxCoeff z (fun y => f.1 (slide (matL p.1) y)) d.1 p.2‖ ≤ Lam.size (C - t) i := by
  obtain ⟨R₀, r⟩ := exists_region z
  obtain ⟨C, coef⟩ := exists_coef_le σ p w₀ w' x R₀
  obtain ⟨D, loss⟩ := IsOrder.exists_pow_le (expo (σ := σ) η) (h := ⟨Lam.IsCount.expo η⟩) (R₀ + 1)
  obtain ⟨n, big⟩ := ((tendsto_natCast_atTop_atTop.const_mul_atTop (log_pos Bop.one_lt)).eventually_ge_atTop (C + D)).exists
  refine ⟨n, fun t => (eventually_size_sub_truncateBinomials_le σ p l w₀ x R₀ (log ℓ * (n - t) - D)).mono fun m h => ?_⟩
  obtain ⟨R, h, le⟩ := (h.and (eventually_ge_atTop (R₀ + m))).exists
  refine ⟨R, ?_⟩
  filter_upwards [h, coef m R le, loss] with i h coef loss 𝕜 has
  have norm (x : Cl) : ‖(ℓ : Cl) ^ (n * σ.N i) * x‖ = ‖x‖ / Lam.size n i := by simp [Lam.size_natCast, div_eq_inv_mul]
  have pos : (0 : ℝ) < Lam.size n i := Lam.size_pos ..
  refine ⟨(ℓ : Cl) ^ (n * σ.N i) • ⟨⟨fun f => coefficients w' η m z i f, fun f g => coefficients_add f.2.1 g.2.1⟩, fun c f => coefficients_smul f.2.1 c⟩,
    fun f => ⟨fun u => ⟨mul_mem (pow_mem (natCast_mem ..) _) ((isFn_coef f.2.1 _ _).coeff_mem has _), (norm _).trans_le ?_⟩, fun a tests q k d => ?_⟩⟩
  · rw [norm_one, div_le_one pos]
    refine (norm_jetOf_le (isFn_coef f.2.1 _ _) (coef 𝕜 f f.2 u.2) r u.1).trans ?_
    grw [loss, ← exp_add, ← add_mul, big, Lam.size_eq_exp]
  rw [← sub_add_cancel (boxCoeff ..) ((thinJetTests σ z η m w' A a i *ᵥ coefficients w' η m z i f) (d, q))]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · grw [boxCoeff_sub_le f.2.1 r k (h 𝕜 f f.2), loss, ← exp_add, Lam.size_eq_exp]; exact le_of_eq (by ring_nf)
  have := tests (d, q)
  rw [LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm, div_le_iff₀ pos] at this
  exact this.trans_eq (by simp only [Lam.size_eq_exp, ← exp_add]; ring_nf)

theorem tendsto_card (e : 0 < η) (p : 0 < w) (m : ℕ) :
    Tendsto (fun i : σ => (Fintype.card (Jet Hs (expo η i) × Idx (fun _ => m) w i) / σ.N i ^ Fintype.card (Var AffineLeaf) : ℝ)) σ.𝒰
      (𝓝 (η ^ 2 / 2 * (w ^ 3 * ℓ ^ (9 * m)))) := by
  have a := ((tendsto_card_jet (P := Hs)).comp (Lam.tendsto_exponent_atTop (σ := σ) e)).mul ((Lam.tendsto_exponent_div e.le).pow 2)
  have b := ((tendsto_nat_ceil_mul_div_atTop (a := w * ℓ ^ (3 * m)) (by positivity)).comp σ.tendsto_cast).pow 3
  convert (a.mul b).congr' ((Lam.scaledExponent_pos e).mono fun i h => ?_) using 2
  · simp; ring
  simp [unitDeg, mul_assoc, mul_comm (σ.N i : ℝ)]; field_simp

end SteinbergRankThree.Coordinates.Theta.Upper
