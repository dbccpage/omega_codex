import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.IsolatingFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology Maass Half Lam
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {r : ℝ≥0}

theorem taylorPoly_le_of_disc {f : P → Cl} {z y : P} {B R} (a : IsFn 𝕜 f) (p : 0 < r) (h : r * height z < 1) (b : ∀ y ∈ disc z r, ‖f y‖₊ ≤ B)
    (m : z ∈ region P R) (k : y ∈ region P R) {n N} (l : n ≤ N) : ‖taylorPoly n z f y‖₊ ≤ B * ((ℓ : ℝ≥0) ^ R / r) ^ N := by
  have o : 1 ≤ (ℓ : ℝ≥0) ^ R / r :=
    (one_le_div p).2 (((le_mul_of_one_le_right' (one_le_height z)).trans h.le).trans (one_le_pow₀ one_lt_ell.le))
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  have e : ‖monomialAt z d.1 y‖₊ ≤ (r * ((ℓ : ℝ≥0) ^ R / r)) ^ d.1.degree := by
    rw [mul_div_cancel₀ _ p.ne', Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [monomialAt, nnnorm_prod, nnnorm_pow]
    gcongr with v
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (k.1 v) (by simpa using m.1 v))
  grw [nnnorm_mul, e, mul_pow, ← mul_assoc]
  exact mul_le_mul' ((a.cauchy h).1 b _) (pow_le_pow_right₀ o (d.2.le.trans l))

theorem exists_taylor_inverse {θ : σ → P → Cl} {z : P} {n : σ → ℕ} {t} (m : IsMult θ) (p : 0 < r) (h : r * height z < 1)
    (b : ∀ i, ∀ y ∈ disc z r, ‖θ i y‖₊ ≤ ‖θ i z‖₊) (l : ∀ᶠ i in σ.𝒰, Lam.size t i ≤ ‖θ i z‖₊) (c : IsCount n) :
    ∃ g, IsMult g ∧ ∀ᶠ i in σ.𝒰, taylorPoly (n i) z (g i * θ i) = taylorPoly (n i) z 1 := by
  obtain ⟨𝕜, a, k⟩ := (m.eventually_isFn.and (Coef.eventually_has z)).exists
  let u i y := 1 - (θ i z)⁻¹ * θ i y
  let g i y := (θ i z)⁻¹ * ∑ j ∈ Finset.range (n i), u i y ^ j
  have f : ∀ᶠ i in σ.𝒰, IsFn 𝕜 (u i) ∧ IsFn 𝕜 (g i) := a.mono fun i a => by
    have : IsFn 𝕜 fun _ : P => (θ i z)⁻¹ := isFn_const (inv_mem (a.has k ()))
    have : IsFn 𝕜 fun _ : P => (1 : Cl) := isFn_const (one_mem _)
    dsimp only [u, g]; constructor <;> fun_prop
  refine ⟨fun i => taylorPoly (n i) z (g i), ⟨⟨𝕜, f.mono fun i f => (isLinear_taylorPoly k _).isFn f.2⟩, fun R => ?_⟩, ?_⟩
  · obtain ⟨R', x⟩ := exists_region z
    obtain ⟨s, q⟩ := c.pow_le_size ((ℓ : ℝ≥0) ^ (R ⊔ R') / r)
    refine ⟨-t + s, ?_⟩
    filter_upwards [f, l, q] with i f l q y w
    grw [Lam.size_add, ← q]
    refine taylorPoly_le_of_disc f.2 p h (fun y d => ?_) (region_mono le_sup_right x) (region_mono le_sup_left w) le_rfl
    rw [nnnorm_mul, nnnorm_inv, Lam.size_neg]
    refine mul_le_of_le_of_le_one (inv_anti₀ (Lam.size_pos ..) l) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => ?_)
    simp only [nnnorm_pow, u, sub_eq_add_neg]
    exact pow_le_one' ((IsUltrametricDist.nnnorm_add_le_max ..).trans (by simpa using inv_mul_le_one_of_le₀ (b i y d) zero_le)) _
  filter_upwards [a, f, l] with i a f l
  have e : θ i * g i = 1 - u i ^ n i := funext fun y => by simp only [Pi.sub_apply, Pi.pow_apply, Pi.one_apply, ← mul_neg_geom_sum]; simp [g, u]; ring
  have o : taylorPoly (n i) z (u i ^ n i) = 0 := taylorPoly_eq_zero.2 fun d q => by
    have : θ i z ≠ 0 := nnnorm_pos.1 ((Lam.size_pos ..).trans_le l)
    rw [f.1.taylor_pow]
    exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 q).trans_le
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (by rw [f.1.constantCoeff_taylor]; simp [u, this])))
  rw [mul_comm, taylorPoly_mul a f.2, e, (isLinear_taylorPoly k _).sub (f := 1) (f' := u i ^ n i) (isFn_const (one_mem _)) (f.1.pow _), o, sub_zero]

theorem eventually_pow_exponent_le_size_of_tendsto {u : σ → ℝ≥0} {k : ℝ} (h : Tendsto u σ.𝒰 (𝓝 0)) (p : 0 < k) (t) : ∀ᶠ i in σ.𝒰, u i ^ expo k i ≤ Lam.size t i := by
  obtain ⟨m, l⟩ := exists_lt_nsmul p (-t)
  filter_upwards [h.eventually_le_const (pow_pos (inv_pos.2 ell_pos) m), eventually_exponent_nat_mul m k,
    inv_pow_exponent_le_size (s := m * k) (t := t) (by simpa [neg_lt] using l)] with i a b c
  grw [a, ← pow_mul, ← b, c]

structure Isolates (θ : σ → Hs → Cl) (z : Hs) (V : Set G) (k w : ℝ) : Prop where
  pos : 0 < k
  isMult : IsMult θ
  decays : ∃ t, ∀ᶠ i in σ.𝒰, ∀ y, ‖θ i y‖₊ ≤ Lam.size t i * (height y)⁻¹ ^ (2 * k * σ.N i) * canon y ^ expo w i
  unit (η) : ∃ g, IsMult g ∧ ∀ᶠ i in σ.𝒰, taylorPoly (expo η i) z (g i * θ i) = taylorPoly (expo η i) z 1
  null {γ : Γ} {η} : γ ≠ 1 → Γ.toG γ ∈ V → η ≤ k → IsNull fun i => taylorPoly (expo η i) z fun y => θ i (γ • y)

theorem exists_isolating_uniform (z : Hs) : ∃ V ∈ 𝓝 (1 : G), ∃ n > 0, ∃ r > (0 : ℝ≥0), r * height z < 1 ∧ ∃ (𝕜 : Coef) (B : ℝ≥0), ∀ κ > (0 : ℝ≥0),
    ∃ f : Hs → Cl, IsFn 𝕜 f ∧ (∀ y, ‖f y‖₊ ≤ B * (height y)⁻¹ ^ 3 * canon y ^ n) ∧ (∀ y ∈ disc z r, ‖f y‖₊ = canon z ^ n) ∧
      ∀ γ ≠ (1 : Γ), Γ.toG γ ∈ V → ∀ y ∈ disc z (κ * r), ‖f (γ • y)‖₊ ≤ κ ^ 2 * canon (γ • y) ^ n := by
  obtain ⟨R, x⟩ := exists_region z
  obtain ⟨V, v, n, pn, c, pc, r, pr, h⟩ := exists_isolating R
  obtain ⟨𝕜, h⟩ := h 1 z x
  obtain ⟨g, B, a, b, d, -⟩ := h 1 one_pos
  obtain ⟨m, l⟩ := exists_lt_nsmul pc 3
  obtain ⟨r', pr', s⟩ := exists_pos_mul_lt one_pos (height z)
  have one {B y} {f : Hs → Cl} (h : ‖f y‖₊ ≤ canon y ^ n * (1 ⊓ B) ^ c) : ‖f y‖₊ ≤ canon y ^ n :=
    h.trans (mul_le_of_le_one_right' (NNReal.rpow_le_one inf_le_left pc.le))
  refine ⟨V, v, n * (m + 2), by positivity, r ⊓ r', lt_min pr pr', by grw [inf_le_right, mul_comm]; exact s, 𝕜, B ^ 3, fun κ p => ?_⟩
  obtain ⟨f, _, a', b', d', e⟩ := h κ p
  refine ⟨fun y => g y ^ m * f y ^ 2, by fun_prop, fun y => ?_, fun y k => ?_, fun γ o q y k => ?_⟩ <;> simp only [nnnorm_mul, nnnorm_pow]
  · have : ((1 ⊓ B / height y) ^ c) ^ m ≤ (B / height y) ^ 3 := by
      refine le_trans ?_ (pow_le_pow_left' (inf_le_right (a := 1)) 3)
      rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _) (inf_le_left (a := (1 : ℝ≥0))) (by simp) (by simpa [mul_comm] using l.le)
    grw [one (b' y), b y, mul_pow, this]; apply le_of_eq; ring
  · rw [d y (disc_mono inf_le_left k), d' y (disc_mono inf_le_left k)]; ring
  grw [one (b _), e γ o (by simpa) y (disc_mono (by grw [inf_le_left]) k)]; apply le_of_eq; ring

variable (σ) in
theorem exists_isolates (z : Hs) : ∃ V ∈ 𝓝 (1 : G), ∃ C > (0 : ℝ), ∀ k > 0, ∃ θ : σ → Hs → Cl, Isolates θ z V k (C * k) := by
  obtain ⟨V, v, n, pn, r, pr, s, 𝕜, B, h⟩ := exists_isolating_uniform z
  obtain ⟨κ, pκ, lκ, t⟩ : ∃ κ : σ → ℝ≥0, (∀ i, 0 < κ i) ∧ (∀ i, κ i ≤ 1) ∧ Tendsto κ σ.𝒰 (𝓝 0) :=
    ⟨fun i => (σ.N i)⁻¹, by simp [σ.N_pos], fun _ => Nat.cast_inv_le_one _,
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_natCast_atTop_iff.1 σ.tendsto_cast)⟩
  choose f a b d e using fun i => h _ (pκ i)
  refine ⟨V, v, n, by positivity, fun k p => ⟨fun i y => f i y ^ expo k i, ?_⟩⟩
  have m : IsMult fun i y => f i y ^ expo k i := ⟨⟨𝕜, .of_forall fun i => (a i).pow _⟩, fun R =>
    ((show IsWeight fun (i : σ) (_ : G) (y : Hs) => (B * (height y)⁻¹ ^ 3 * canon y ^ n) ^ expo k i by ordinary).le R 1).imp fun _ h =>
      h.mono fun i h y q => by grw [nnnorm_pow, b]; exact h y q⟩
  refine ⟨p, m, ((IsCount.expo k).pow_le_size (σ := σ) B).imp fun t l => ?_, fun η => ?_, fun {γ η} o q l R u => ?_⟩
  · filter_upwards [l, eventually_exponent_nat_mul n k, eventually_mul_lt_exponent (show 2 / 3 * k < k by linarith)] with i l e g y
    grw [nnnorm_pow, b, mul_pow, mul_pow, l, e, ← pow_mul, ← pow_mul, ← NNReal.rpow_natCast _ (3 * _)]
    gcongr _ * ?_ * _
    exact NNReal.rpow_le_rpow_of_exponent_ge (by simp) (inv_le_one_of_one_le₀ (by simp)) (by push_cast; linarith)
  · obtain ⟨t, l⟩ := (IsCount.expo k).size_le_pow (σ := σ) (pow_pos (canon_pos z) n)
    exact exists_taylor_inverse m pr s (fun i y k => by simp [d, k]) (by simpa [d] using l) (.expo η)
  obtain ⟨R', x⟩ := exists_region z
  obtain ⟨S, w⟩ := (isFn_gamma_smul (𝕜 := ⊥) isFn_id γ).exists_mapsTo R'
  obtain ⟨E, c⟩ : ∃ E, ∀ y ∈ region Hs R', canon (γ • y) ^ n ≤ E :=
    ⟨((ℓ ^ S) ^ 3) ^ n, fun y k => by grw [canon_le, ← mem_region_iff_height.1 (w k)]⟩
  filter_upwards [eventually_pow_exponent_le_size_of_tendsto (by simpa using t.mul_const (E * ℓ ^ (R ⊔ R') / r)) p u, scaledExponent_mono l] with i g l y j
  have s : κ i * r * height z < 1 := by grw [lκ, one_mul]; exact s
  grw [taylorPoly_le_of_disc (𝕜 := 𝕜) (B := (κ i ^ 2 * E) ^ expo k i) (((a i).pow _).comp (isFn_gamma_smul isFn_id γ)) (mul_pos (pκ i) pr) s
    (fun y k => by grw [nnnorm_pow, e i γ o q y k, c y (disc_subset_region x s k)]) (region_mono le_sup_right x) (region_mono le_sup_left j) l,
    ← g, ← mul_pow]
  gcongr 1; have := pκ i; apply le_of_eq; field_simp

end SteinbergRankThree.Coordinates.Theta.Forms
