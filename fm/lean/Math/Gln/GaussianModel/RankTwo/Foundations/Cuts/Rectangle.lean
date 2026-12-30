import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass
variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {X Y V V' : Samp K P} {w : Weight P} {a b s x v v' μ ε γ θ C : ℝ}

theorem SurvivingShareLE.generates {η : ℝ} (d : X.SurvivingShareLE w V a η (γ * (x * w.mass))) (mult : (X * V).MultLE w μ η) (kx : X.RankLE w x) (kv : V.RankLE w v)
    (low : (1 - γ) * (a * v * μ) * (x * w.mass) ≤ X.hull w (a * v * μ)) (fine : V.size⁻¹ ≤ γ * a) (c : X.CutsTo w V ((1 - θ) * a) η Y s)
    (k : s * X.size - Y.size ≤ s * ((1 - θ + γ) * (a * v * μ) * (x * w.mass))) (a0 : 0 < a := by positivity) (x0 : 0 < x := by positivity)
    (v0 : 0 < v := by positivity) (μ0 : 0 < μ := by positivity) (θ0 : 0 < θ := by positivity) (γ0 : 0 ≤ γ := by positivity) :
    Y.Generates w (s * x) (4 * γ / θ) := by
  have := c.pos; have := w.mass_nonneg; have := Y.mean_rank_nonneg w
  have ky := c.isPart.rankLE kx
  refine ky.generates (le_of_mul_le_mul_left (a := a * v * μ * θ) ?_ (by positivity))
  have e : 4 * γ / θ * θ = 4 * γ := by field_simp
  linear_combination d.le_mean mult kv c (by nlinarith) (a * v * μ) + c.isPart.hull_le_add w (a * v * μ) + k + s * low + v * μ * w Y.rank * fine +
    γ * a * v * μ * ky.mean_le - a * v * μ * s * x * w.mass * e

theorem SurvivingShareLE.hasCut (d : X.SurvivingShareLE w V a (ε * (x * v * w.mass)) (γ * (x * w.mass))) (mult : (X * V).MultLE w μ (ε * (x * v * w.mass))) (kx : X.RankLE w x)
    (kv : V.HasRank w v) (low : (1 - γ) * (a * v * μ) * (x * w.mass) ≤ X.hull w (a * v * μ)) (fine : V.size⁻¹ ≤ γ * a) (le : ε ≤ γ) (θ1 : θ ≤ 1)
    (p : 0 < V.size := by positivity) (a0 : 0 < a := by positivity) (x0 : 0 < x := by positivity) (v0 : 0 < v := by positivity)
    (μ0 : 0 < μ := by positivity) (θ0 : 0 < θ := by positivity) (γ0 : 0 ≤ γ := by positivity) : X.HasCut w V ((1 - θ) * a) x (4 * γ / θ) := by
  have := sub_nonneg.2 θ1; have := w.mass_nonneg
  obtain ⟨Y, s, c, k⟩ := mult.dimLE.exists_cutsTo ((1 - θ) * a)
  have := c.pos
  have e : ε ≤ 4 * γ / θ := by grw [le, θ1]; linarith
  refine ⟨kx, Y, s, c.mono le_rfl (by rw [kv.mean_eq]; linear_combination x * v * w.mass * e), d.generates mult kx kv.le low fine c ?_⟩
  grw [k, (kx.mul kv.le).mean_le, fine]; linarith

theorem hasDoubleCut_of_rectangle (d : ∀ η ≥ ε, (X * V').SurvivingShareLE w V a (η * (x * v' * v * w.mass)) (C * η * (x * v' * w.mass)))
    (d' : ∀ η ≥ ε, (X * V).SurvivingShareLE w V' b (η * (x * v * v' * w.mass)) (C * η * (x * v * w.mass)))
    (mult : (X * V * V').MultLE w μ (ε * (x * v * v' * w.mass))) (kx : X.RankLE w x) (kv : V.HasRank w v) (kv' : V'.HasRank w v')
    (low : (1 - γ) * (a * v * (b * v' * μ)) * (x * w.mass) ≤ X.hull w (a * v * (b * v' * μ))) (fine : V.size⁻¹ ≤ γ * a) (fine' : V'.size⁻¹ ≤ γ * b)
    (C1 : 1 ≤ C) (le : C ^ 4 * ε ≤ γ) (γ1 : γ ≤ 1) (θ1 : θ ≤ 1) (p : 0 < V.size := by positivity) (p' : 0 < V'.size := by positivity)
    (a0 : 0 < a := by positivity) (b0 : 0 < b := by positivity) (x0 : 0 < x := by positivity) (v0 : 0 < v := by positivity)
    (v0' : 0 < v' := by positivity) (μ0 : 0 < μ := by positivity) (θ0 : 0 < θ := by positivity) (ε0 : 0 ≤ ε := by positivity) :
    X.HasDoubleCut w V V' ((1 - θ) * a) ((1 - θ) * b) x (9 * γ / θ ^ 2) := by
  have := sub_nonneg.2 θ1; have := w.mass_nonneg
  have γ0 : 0 ≤ γ := le.trans' (by positivity)
  have e (i j : ℕ) (l : i ≤ j := by omega) : C ^ i * ε ≤ C ^ j * ε := by gcongr
  have e₀ (i : ℕ) : ε ≤ C ^ i * ε := by simpa using e 0 i
  have m₁ := (d' ε le_rfl).multLE mult kv'.le
  obtain ⟨Y, s, c, k⟩ := m₁.dimLE.exists_cutsTo ((1 - θ) * a)
  have := c.pos
  have ky := c.isPart.rankLE kx
  have my := mult.isPart ((c.isPart.mul_right V).mul_right V')
  have m₂ := ((d _ (e₀ 1)).cutsTo ((c.mul_right kv'.le).mono le_rfl (by linarith))).multLE
    (mul_right_comm Y V V' ▸ my.mono le_rfl (by linear_combination s * x * v * v' * w.mass * e₀ 1)) kv.le (by linear_combination a * θ0.le)
  obtain ⟨Z, s', c', k'⟩ := m₂.dimLE.exists_cutsTo ((1 - θ) * b)
  have := c'.pos
  have kz := c'.isPart.rankLE ky
  have m₃ := (((d' _ (e₀ 2)).isPart (c.isPart.mul_right V)).cutsTo ((c'.mul_right kv.le).mono le_rfl (by linarith))).multLE
    ((my.isPart ((c'.isPart.mul_right V).mul_right V')).mono le_rfl (by grw [← e₀ 2])) kv'.le (by linear_combination b * θ0.le)
  have m₄ := ((((d _ (e₀ 3)).mono (η' := C ^ 3 * ε * (x * v * w.mass) * v') (δ' := γ * (x * w.mass) * v') le_rfl (by linarith)
    (by linear_combination x * v' * w.mass * le)).of_mul kv').cutsTo (c.mono le_rfl (by linear_combination x * v * w.mass * e 1 3))).isPart c'.isPart
    |>.multLE (m₃.mono (μ' := (θ + γ) * b * v' * μ) (by linear_combination v' * μ * fine')) kv.le (by linear_combination a * θ0.le)
  have big (i : ℕ) (l : i ≤ 4 := by omega) : C ^ i * ε ≤ 9 * γ / θ ^ 2 := by grw [e i 4, le, θ1]; linarith
  refine ⟨kx, Y, s, c.mono le_rfl (by rw [kv.mean_eq]; linear_combination x * v * w.mass * big 1), ky, Z, s',
    c'.mono le_rfl (by rw [kv'.mean_eq]; linear_combination s * x * v' * w.mass * big 2),
    kz.generates (le_of_mul_le_mul_left (a := a * v * (b * v' * μ) * θ ^ 2) ?_ (by positivity))⟩
  rw [show a - (1 - θ) * a = θ * a by ring] at k' m₄
  have h := m₄.dimLE.hull_le (a * v * (b * v' * μ))
  have := Z.mean_rank_nonneg w
  grw [(kx.mul kv.le).mean_le, fine, fine'] at k
  grw [(ky.mul kv'.le).mean_le, fine, fine'] at k'
  grw [fine] at h
  have eq : 9 * γ / θ ^ 2 * θ ^ 2 = 9 * γ := by field_simp
  linear_combination h + (c'.isPart.trans c.isPart).hull_le_add w (a * v * (b * v' * μ)) + k' + s' * k + s * s' * low +
    a * v * (b * v' * μ) * ((2 * θ * γ + γ ^ 2) * kz.mean_le + s * s' * x * w.mass * (γ * θ1 + 3 * γ * γ1 - eq))

end RankTwoForms.Samp
