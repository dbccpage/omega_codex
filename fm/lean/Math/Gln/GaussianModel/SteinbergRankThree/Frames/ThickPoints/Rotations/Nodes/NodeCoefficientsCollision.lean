import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.LinearForms

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter
open scoped NNReal

variable [Datum] {σ : Scale}

theorem exists_trials {p w : Hs} {ρ 𝕜 F} (hp : p ∈ region Hs ρ) (h : F ∈ Sec 𝕜 (region (Hs × Hs) ρ) 1) (hw : w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))) :
    ∃ (c : (Var Quad →₀ ℕ) → Cl) (X : _ → Trial p ρ), (∀ a, ‖c a‖₊ ≤ 1) ∧ (∀ a, (X a).w = w) ∧
      ∀ y ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2)), ∀ z ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2)), ∀ e,
        HasSum (fun a => c a * (taylor (.chart p (y, z)) (X a).F).coeff e) ((taylor (y, z) F).coeff e) := by
  have m : (p, p) ∈ region _ ρ := mem_region_prod.2 ⟨hp, hp⟩
  have f (a) : IsFn ⊥ (monomialAt (0 : Quad) a) := isFn_monomialAt (fun _ => zero_mem _) a
  have l0 : (ℓ : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : Nat.Prime ℓ).ne_zero
  refine ⟨fun a => (taylor (p, p) F).coeff a * (ℓ ^ (ρ + 1)) ^ a.degree,
    fun a => ⟨w, fun x => (((ℓ : Cl) ^ (ρ + 1)) ^ a.degree)⁻¹ * monomialAt 0 a x, hw,
      (isFn_const (inv_mem (pow_mem (pow_mem (natCast_mem ..) _) _))).mul (f a), fun x k => (nnnorm_monomial_le k _ _).trans ?_⟩,
    fun a => ?_, fun _ => rfl, fun y hy z hz e => (Hermite.hasSum_coeff (B := 1) h.1 h.2 m (y := (y, z)) (Sum.rec hy hz) e).congr_fun fun a => ?_⟩
  · rw [nnnorm_inv, nnnorm_pow, nnnorm_pow, nnnorm_ell]; exact inv_mul_le_one
  · have l := inv_pow_mul_height_lt m ρ.lt_add_one
    rw [nnnorm_mul, nnnorm_pow, nnnorm_pow, nnnorm_ell]
    exact (h.1.cauchy l).1 (fun y k => h.2 y (disc_subset_region m l k)) a
  · dsimp only
    rw [(f a).taylor_const_mul, map_smul, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ l0)), Hermite.coeff_monomialAt,
      Hermite.coeff_monomialAt (y, z) (p, p) a e]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [show coord (0 : Quad) j = 0 from rfl, sub_zero]; cases j <;> rfl)

theorem exists_counts {s τ η : ℝ} (s0 : 0 < s) (hs : 3 * s ≤ τ) (η0 : 0 < η) (hη : η ≤ τ) :
    ∃ n J : ℕ, 2 * τ ≤ n * (η / 10) ∧ 0 < J ∧ 2 * τ ≤ J * s ∧ (J * (n + 1) ^ 4 : ℕ) * η ^ 4 ≤ (τ / s) ^ 14 * τ ^ 4 := by
  have τ0 := η0.trans_le hη
  have k {x : ℝ} (h : 0 < x) : ∃ n : ℕ, 0 < n ∧ 2 * τ ≤ n * x ∧ n * x ≤ 2 * τ + x := ⟨⌈2 * τ / x⌉₊, by positivity, (div_le_iff₀ h).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ h.ne']⟩
  obtain ⟨n, -, a, b⟩ := k (x := η / 10) (by positivity)
  obtain ⟨J, J0, c, d⟩ := k s0
  refine ⟨n, J, a, J0, c, ?_⟩
  have three : 3 ≤ τ / s := (le_div_iff₀ s0).2 hs
  have e : J ≤ 3 * (τ / s) := by rw [← mul_div_assoc, le_div_iff₀ s0]; linarith
  calc _ = J * ((n + 1) * η) ^ 4 := by push_cast; ring
    _ ≤ 3 * (τ / s) * (27 * τ) ^ 4 := by gcongr ?_ * ?_ ^ 4; linarith
    _ = 3 ^ 13 * (τ / s) * τ ^ 4 := by ring
    _ ≤ _ := by rw [pow_succ _ 13]; gcongr

variable (σ) in
theorem exists_collision : ∃ C : ℕ, ∀ {s τ η : ℝ}, 0 < s → 3 * s ≤ τ → 0 < η → η ≤ τ → ∀ {ρ : ℕ}, ∀ p ∈ region Hs ρ, ∀ M : ℝ,
    ∃ (Δ : Finset Dˣ) (𝕜 : Coef) (c : σ → ℕ), Δ.card * η ^ 4 ≤ (τ / s) ^ C * τ ^ 4 ∧ IsCount c ∧ ∀ᶠ i in σ.𝒰,
      ∀ (a : Var Hs →₀ ℕ) (α : Var (Hs × Hs) →₀ ℕ), α.degree + expo s i ≤ a.degree → a.degree < expo (2 * τ) i →
        ∃ r : Dˣ → Jet (Hs × Hs) (expo η i) → Hs → Cl, (∀ δ β, Grows 𝕜 (c i) (r δ β)) ∧
          ∀ 𝕜', ∀ F ∈ Sec 𝕜' (region (Hs × Hs) ρ) 1, ∀ w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2)),
            ‖monomialAt p a w * (taylor (p, w) F).coeff α - ∑ δ ∈ Δ, ∑ β, r δ β w * jetOf _ (unitMat δ • p, unitMat δ • w) F β‖₊ ≤ size M i := by
  classical
  refine ⟨14, fun s0 hs η0 hη ρ p hp M => ?_⟩
  obtain ⟨n, J, hn, J0, hJ, count⟩ := exists_counts s0 hs η0 hη
  obtain ⟨Δ, l, 𝕜, c, hc, H⟩ := reach_monomial (σ := σ) hp η0 hn J0 hJ M
  refine ⟨Δ, 𝕜, c, by grw [l, count], hc, H.mono fun i H a α h h' => ?_⟩
  obtain ⟨ι, _, r, L, g, m, H⟩ := H _ ⟨a, α, h, h', rfl⟩
  choose δ m stays β e using m
  obtain rfl := funext e
  let node (u) : Dˣ × Jet (Hs × Hs) _ := (δ u, ⟨(β u).1, (β u).2⟩)
  refine ⟨fun δ β w => ∑ u with node u = (δ, β), r u w, fun _ _ => .sum fun u _ => g u, fun 𝕜' F hF w hw => ?_⟩
  obtain ⟨b, X, hb, hX, S⟩ := exists_trials hp hF hw
  have sum (φ : Dˣ → Jet (Hs × Hs) _ → Cl) : ∑ δ ∈ Δ, ∑ β, (∑ u with node u = (δ, β), r u w) * φ δ β = ∑ u, r u w * φ (node u).1 (node u).2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := node) (t := Δ ×ˢ .univ) fun u _ => Finset.mem_product.2 ⟨m u, Finset.mem_univ _⟩, Finset.sum_product]
    simp +contextual [Finset.sum_mul, Finset.sum_filter]
  rw [sum]
  refine nnnorm_le_of_hasSum (((S p mem_disc_self w hw α).mul_left _).sub <|
    hasSum_sum fun u _ => (S _ (stays u p mem_disc_self) _ (stays u w hw) (β u).1).mul_left _) fun d => ?_
  simp only [mul_left_comm _ (b d), ← Finset.mul_sum, ← mul_sub]
  grw [nnnorm_mul, hb, one_mul]
  simpa only [hX, jetOf] using H (X d)

end SteinbergRankThree.Rotations
