import Gln.GaussianModel.RankTwo.Foundations.Cuts.Sum
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Real
variable {K : Lin} [Tensor K] {P : Type} {X Y Z R V : Samp K P} {w : Weight P} {G g g' : P → ℝ} {b : ℕ} {t τ η η' δ δ' x r ρ v μ ε θ φ γ c Λ : ℝ}

inductive MeanWidth (w : Weight P) (V : Samp K P) (τ : ℝ) : ℕ → ℝ → (P → ℝ) → Samp K P → Prop
  | zero (η : ℝ) (X : Samp K P) : MeanWidth w V τ 0 η (fun _ => 0) X
  | succ {b : ℕ} {η s : ℝ} {G : P → ℝ} {X Y : Samp K P} :
    X.CutsTo w V τ η Y s → MeanWidth w V τ b (s * η) G Y → MeanWidth w V τ (b + 1) η (fun z => τ * X.rank z + G z / s) X

theorem MeanWidth.bdd (h : MeanWidth w V τ b η G X) : Bdd G := by induction h <;> fun_prop

def Reaches (X : Samp K P) (w : Weight P) (V : Samp K P) (t η : ℝ) (g : P → ℝ) (δ : ℝ) : Prop :=
  ∃ Y s f, X.CutsTo w V t η Y s ∧ Bdd f ∧ (∀ z, 0 ≤ f z) ∧ w f ≤ δ ∧ ∀ z, g z ≤ Y.rank z / s + f z

private theorem mul_le_of_near {D q a γ ζ f : ℝ} (h : D ≤ q + a) (k : γ ≤ ζ + f) (l : γ ≤ ρ) (D0 : 0 ≤ D) (q0 : 0 ≤ q := by positivity)
    (a0 : 0 ≤ a := by positivity) (ζ0 : 0 ≤ ζ := by positivity) (f0 : 0 ≤ f := by positivity) (ρ0 : 0 ≤ ρ := by positivity) :
    D * γ ≤ q * ζ + a * ρ + D * f := by
  obtain m | m := le_total ζ ρ
  · linear_combination D * k + ζ * h + a * m
  · linear_combination D * l + ρ * h + q * m + D * f0

theorem MeanWidth.reaches (h : MeanWidth w V τ b η G X) (kx : X.RankLE w x) (x0 : 0 < x) (e : η = ε * x * w V.rank) (cut : R.HasCut w V τ r ε)
    (kz : Z.RankLE w ρ) (ρ0 : 0 < ρ) (φ0 : 0 ≤ φ) (θ0 : 0 ≤ θ) (τ0 : 0 ≤ τ) (c0 : 0 ≤ c)
    (reach : ∀ t, Z.Reaches w V t (c * ε * ρ * w V.rank) (fun _ => ρ * (1 - exp (θ * t) * φ)) (c * ε * ρ * w.mass)) (t : ℝ) :
    (X * R * Z).Reaches w V t ((b + 1) * (c + 2) * ε * (x * r * ρ) * w V.rank)
      (fun z => r * ρ * (X.rank z - exp (θ * t) * φ * (X.rank z - θ / exp (θ * τ) ^ b * G z))) ((b + 1) * (c + 2) * ε * (x * r * ρ) * w.mass) := by
  have ⟨r0, ε0, kr, short⟩ := cut.generates
  have := V.mean_rank_nonneg w; have := w.mass_nonneg
  have top t : ρ * (1 - exp (θ * t) * φ) ≤ ρ := by linear_combination ρ * exp (θ * t) * φ0
  induction h generalizing x t with
  | zero η X =>
    obtain ⟨Y, s, f, k, d, p, m, le⟩ := reach t
    refine ⟨_, s, fun z => ((r - R.rank z)⁺ * ρ + r * f z) * X.rank z, (k.mul_left (kx.mul kr)).mono le_rfl ?_, by fun_prop, fun z => ?_, ?_, fun z => ?_⟩
    · push_cast; linear_combination 2 * x * r * ρ * w V.rank * ε0
    · have := p z; have := X.rank_nonneg z; positivity
    · refine (kx.mean_mul_le fun z => by have := p z; positivity).trans ?_
      simp only [w.map_add, w.mul_const, w.const_mul]; unfold shortfall at short; push_cast
      linear_combination x * (ρ * short + r * m + r * ρ * w.mass * ε0)
    · have := p z; have := X.rank_nonneg z; have := R.rank_nonneg z; have := Y.rank_nonneg z; have := k.pos
      simp only [rank_mul]
      linear_combination X.rank z * mul_le_of_near (sub_le_iff_le_add'.1 (le_posPart (r - R.rank z))) (le z) (top t) r0.le
  | @succ b η s G X Y h _ ih =>
    have s0 := h.pos
    subst e
    obtain ⟨-, R', s', h', g⟩ := cut
    have := h'.pos
    obtain ⟨⟨Y₁, s₁, f₁, k₁, d₁, p₁, m₁, le₁⟩, Z₁, s₂, f, k, d, p, m, le⟩ :=
      And.intro (ih (h.isPart.rankLE kx) (by positivity) (by ring) (t - τ)) (reach (t - τ))
    obtain ⟨U, S, u, l⟩ := (h.mul_right kr).cut_concat (h'.mul_left kx) (η₁ := (b + 1) * (c + 2) * ε * (x * r * ρ) * w V.rank)
      (δ := ((b + 1 : ℕ) + 1) * (c + 2) * ε * (x * r * ρ) * w V.rank) (k₁.mono le_rfl (by linarith)) k (kx.mul kr) kz
      (by push_cast; linear_combination (b * (c + 2) + 2 * c + 2) * x * r * ρ * w V.rank * ε0) (by push_cast; linear_combination 2 * x * r * ρ * w V.rank * ε0)
    refine ⟨U, S, fun z => f₁ z / s + (((s' * r - R'.rank z)⁺ / s' + (R.rank z - r)⁺) * ρ + r * f z) * X.rank z, by simpa using u, by fun_prop,
      fun z => ?_, ?_, fun z => ?_⟩
    · have := p z; have := p₁ z; have := X.rank_nonneg z; positivity
    · rw [w.map_add]
      refine (add_le_add le_rfl (kx.mean_mul_le fun z => by have := p z; positivity)).trans ?_
      have a : (w fun z => (s' * r - R'.rank z)⁺) ≤ _ := g.shortfall_le
      simp only [w.map_add, w.mul_const, w.const_mul, w.div_const, show (w fun z => (R.rank z - r)⁺) = 0 from kr]
      grw [m₁, m, a]; push_cast
      linear_combination (b + 1) * (c + 2) * ε * x * r * ρ * w.mass * mul_inv_cancel₀ s0.ne' + x * r * ρ * w.mass * (ε * mul_inv_cancel₀ h'.pos.ne' + ε0)
    · have := p z; have := X.rank_nonneg z; have := Y.rank_nonneg z; have := Z₁.rank_nonneg z; have := k.pos
      have y : Y.rank z / s ≤ X.rank z := (div_le_iff₀' s0).2 (h.isPart.rank_le z)
      have n := mul_le_of_near (D := (X.rank z - Y.rank z / s) * r) (q := ((X * R').rank z / s' - (Y * R).rank z / s)⁺)
        (a := ((s' * r - R'.rank z)⁺ / s' + (R.rank z - r)⁺) * X.rank z) (by
          grw [← le_posPart (_ / s' - _), rank_mul, rank_mul]
          linear_combination X.rank z / s' * le_posPart (s' * r - R'.rank z) + Y.rank z / s * le_posPart (R.rank z - r) + (R.rank z - r)⁺ * y -
            X.rank z * r * mul_inv_cancel₀ h'.pos.ne') (le z) (top _) (mul_nonneg (sub_nonneg.2 y) r0.le)
      have one : θ / exp (θ * τ) ^ b ≤ θ := div_le_self θ0 (one_le_pow₀ (one_le_exp (by positivity)))
      have eq : exp (θ * τ) * (θ / exp (θ * τ) ^ (b + 1)) = θ / exp (θ * τ) ^ b := by field_simp; ring
      beta_reduce at le₁ ⊢
      rw [show θ * t = θ * (t - τ) + θ * τ by ring, exp_add]
      linear_combination l z + n + le₁ z / s + r * f z / s * Y.rank_nonneg z +
        r * ρ * exp (θ * (t - τ)) * φ * (X.rank z * (add_one_le_exp (θ * τ) + τ * one) + (τ * X.rank z + G z / s) * eq)

theorem MeanWidth.hasCut_pow (h : MeanWidth w V τ b (ε * x * w V.rank) G X) (g : X.Generates w x ε) (cut : R.HasCut w V τ r ε)
    (wide : (w fun z => (x * t - G z)⁺) ≤ ε * (x * t) * w.mass) (le : t ≤ b * τ) (γ1 : γ ≤ 1) (k : ℕ) (γ0 : 0 ≤ γ := by positivity)
    (t0 : 0 < t := by positivity) (τ0 : 0 ≤ τ := by positivity) :
    ((X * R) ^ k).HasCut w V (k * ((1 - γ) * t)) ((x * r) ^ k) ((3 * b + 5) ^ k * ε + exp (-(γ ^ 2 * t / (4 * (b * τ)))) ^ k) := by
  have ⟨⟨r0, ε0, kr, _⟩, x0, _, kx, short⟩ := And.intro cut.generates g
  have := V.mean_rank_nonneg w; have := w.mass_nonneg; have T0 := t0.trans_le le
  obtain ⟨θ, θ0, eq⟩ : ∃ θ ≥ 0, θ * (b * τ) = γ / 2 := ⟨γ / 2 / (b * τ), by positivity, div_mul_cancel₀ _ T0.ne'⟩
  obtain ⟨κ, eκ⟩ : ∃ κ, θ / exp (θ * τ) ^ b = κ := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [← eκ]; positivity
  have half : κ * t ≤ 1 / 2 := by grw [← eκ, div_le_self θ0 (one_le_pow₀ (one_le_exp (by positivity))), le, eq, γ1]
  have φ0 : 0 ≤ 1 - κ * t := by linarith
  have key (k : ℕ) : ∀ u, ((X * R) ^ k).Reaches w V u ((3 * b + 5) ^ k * ε * (x * r) ^ k * w V.rank)
      (fun _ => (x * r) ^ k * (1 - exp (θ * u) * (1 - κ * t) ^ k)) ((3 * b + 5) ^ k * ε * (x * r) ^ k * w.mass) := by
    induction k with
    | zero =>
      intro u
      obtain ⟨Y, s, c, l⟩ : ∃ Y s, CutsTo 1 w V u 0 Y s ∧ ∀ z, 1 - exp (θ * u) ≤ Y.rank z / s := by
        obtain n | n := le_total u 0
        · exact ⟨1, 1, ((IsPart.refl 1).cutsTo cut.size_pos le_rfl).mono n, by simp [exp_nonneg]⟩
        obtain ⟨Y, s, c, -⟩ := DimLE.exists_cutsTo (X := 1) (d := rk V.source) (η := 0) (by simpa using dimLE_sampled_excess_share w V.source ⊥ V.kernel) u n cut.size_pos
        exact ⟨Y, s, c, fun z => (sub_nonpos.2 (one_le_exp (by positivity))).trans (div_nonneg (by simp) c.pos.le)⟩
      exact ⟨Y, s, fun _ => 0, by simpa using c.mono le_rfl (by positivity : 0 ≤ ε * w V.rank), by fun_prop, by simp, by simp; positivity, by simpa using l⟩
    | succ k ih =>
      intro u
      obtain ⟨Y, s, f, c, d, p, m, l⟩ := h.reaches kx x0 rfl cut ((kx.mul kr).pow k) (by positivity) (by positivity) θ0 τ0 (by positivity) ih u
      have one : (1 : ℝ) ≤ (3 * b + 5) ^ k := one_le_pow₀ (by norm_cast; omega)
      have := h.bdd
      rw [← pow_succ'] at c
      refine ⟨Y, s, fun z => f z + r * (x * r) ^ k * ((x - X.rank z)⁺ + (X.rank z - x)⁺ + 2 * κ * (x * t - G z)⁺),
        c.mono le_rfl (by linear_combination (2 * b + 2) * ε * (x * r) ^ (k + 1) * w V.rank * one + 2 * (3 * b + 5) ^ k * (x * r) ^ (k + 1) * w V.rank * ε0),
        by fun_prop, fun z => add_nonneg (p z) (by positivity), ?_, fun z => ?_⟩
      · simp only [w.map_add, w.const_mul, show (w fun z => (X.rank z - x)⁺) = 0 from kx]; unfold shortfall at short
        linear_combination m + r * (x * r) ^ k * (short + 2 * κ * wide + ε * x * w.mass * (2 * half + (2 * b + 4) * one))
      · specialize l z
        simp only [eκ, pow_succ (1 - κ * t), ← mul_assoc (exp _)] at l ⊢
        have E0 : 0 ≤ exp (θ * u) * (1 - κ * t) ^ k := by positivity
        generalize exp (θ * u) * (1 - κ * t) ^ k = E at *
        obtain n | n := le_total 2 E
        · have := p z; have := c.pos; have := Y.rank_nonneg z
          exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linear_combination n / 2 + E * half)).trans (by positivity)
        have a : (1 - E) * (x - X.rank z) ≤ (x - X.rank z)⁺ + (X.rank z - x)⁺ := by
          have := le_posPart (x - X.rank z); have := le_posPart (X.rank z - x); have := posPart_nonneg (x - X.rank z); have := posPart_nonneg (X.rank z - x)
          obtain o | o := le_total x (X.rank z)
          exacts [by linarith [mul_le_mul_of_nonneg_right n (sub_nonneg.2 o)], by linarith [mul_nonneg E0 (sub_nonneg.2 o)]]
        linear_combination l + r * (x * r) ^ k * (a + κ * (E * le_posPart (x * t - G z) + (x * t - G z)⁺ * n))
  obtain ⟨Y, s, f, c, d, p, m, l⟩ := key k (k * ((1 - γ) * t))
  have s0 := c.pos
  have small : exp (θ * (k * ((1 - γ) * t))) * (1 - κ * t) ^ k ≤ exp (-(γ ^ 2 * t / (4 * (b * τ)))) ^ k := by
    have a : θ * (1 - γ / 2) ≤ κ := by grw [← eκ, one_sub_le_exp_neg, exp_neg, ← exp_nat_mul, mul_left_comm, eq, ← div_eq_mul_inv]
    rw [mul_left_comm, exp_nat_mul, ← mul_pow]; gcongr
    grw [one_sub_le_exp_neg (κ * t), ← exp_add, exp_le_exp, ← a, le_neg, div_le_iff₀ (by positivity)]
    linear_combination -(2 * γ * t * eq)
  refine ⟨(kx.mul kr).pow k, Y, s, c.mono le_rfl (by gcongr; exact le_add_of_nonneg_right (by positivity)), (c.isPart.rankLE ((kx.mul kr).pow k)).generates ?_⟩
  replace l := w.mono l
  simp only [w.map_add, w.div_const, w.const] at l
  linear_combination s * (l + m + w.mass * (x * r) ^ k * small) + w Y.rank * mul_inv_cancel₀ s0.ne'

theorem MultLE.exists_meanWidth [Complete K] [IsRich K] (h : (X * V).MultLE w μ η) (kv : V.RankLE w v) (τ Λ : ℝ) (b : ℕ) (τ0 : 0 ≤ τ := by positivity)
    (l : 0 ≤ Λ := by positivity) (μ0 : 0 ≤ μ := by positivity) (p : 0 < V.size := by positivity) :
    ∃ G, MeanWidth w V τ b η G X ∧ b * τ * X.hull w Λ ≤ (b * (τ + V.size⁻¹) * v * μ + Λ) * w G := by
  suffices ∃ G d, MeanWidth w V τ b η G X ∧ d ≤ w X.rank ∧ b * τ * d ≤ w G ∧ τ * X.hull w Λ ≤ (τ + V.size⁻¹) * v * μ * w G + τ * Λ * d from
    let ⟨G, d, m, _, a, c⟩ := this; ⟨G, m, by linear_combination (b : ℝ) * c + Λ * a⟩
  induction b generalizing X η with
  | zero => exact ⟨_, _, .zero η X, le_rfl, by simp, by rw [w.const]; linear_combination τ * X.hull_le_mul w Λ⟩
  | succ b ih =>
    obtain ⟨Y, s, c, k⟩ := h.dimLE.exists_cutsTo τ
    obtain ⟨G, d, m, a₁, a₂, a₃⟩ := ih (h.isPart (c.isPart.mul_right V))
    have s0 := c.pos
    have a : d / s ≤ w X.rank := (div_le_iff₀' s0).2 (a₁.trans (c.isPart.mean_le w))
    rw [rank_mul'] at k
    refine ⟨_, _, .succ c m, a, ?_, ?_⟩ <;> simp only [w.map_add, w.const_mul, w.div_const]
    · push_cast; linear_combination a₂ / s + τ * a
    · linear_combination (a₃ + τ * (k + c.isPart.hull_le_add w Λ)) / s + τ * (τ + V.size⁻¹) * μ * kv.mean_mul_le X.rank_nonneg +
        τ * ((τ + V.size⁻¹) * μ * (w fun z => X.rank z * V.rank z) - X.hull w Λ) * mul_inv_cancel₀ s0.ne'

end RankTwoForms.Samp
