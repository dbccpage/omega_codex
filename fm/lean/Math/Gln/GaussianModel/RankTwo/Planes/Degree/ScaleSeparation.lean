import Gln.GaussianModel.RankTwo.Planes.LegScaling
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Finset Filter
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {P Q P' Q' : Problem} {h ε δ θ l : ℝ}

namespace Rules
variable (Y : Rules W)

noncomputable def loss (V : L.Div) (P Q : Problem) : ℝ :=
  Y.defect V P + Y.defect V Q + (dist (Y.val P) (Y.val Q) - distAt V (Y.val P) (Y.val Q))

theorem sum_loss {J : Type} (S : Finset J) (V : J → L.Div) (p : P.Size l) (q : Q.Size l) (m : ∀ j ∈ S, Modulus W (V j))
    (d : (S : Set J).Pairwise fun j k => V j ⊓ V k = 0) : ∑ j ∈ S, ddeg (V j) * Y.loss (V j) P Q ≤ 6 * Y.C * l := by
  simp only [loss, mul_add, sum_add_distrib]
  linarith [Y.sum_defect S V p m d, Y.sum_defect S V q m d, Y.ht_le p, Y.ht_le q,
    sum_distAt_liouville (fun j h => (m j h).nonneg) d (Y.bdl P) (Y.bdl Q)]

theorem exists_common_size (P Q : Problem) (o : P.α = 0 ∧ Q.α = 0 := by simp [*]) : ∃ l, P.Size l ∧ Q.Size l :=
  ⟨_, (P.exists_size (.inl o.1)).choose_spec.mono le_sup_left, (Q.exists_size (.inl o.2)).choose_spec.mono le_sup_right⟩

theorem eventually_loss (k : 0 < θ) (e : 0 < ε) (o : P.α = 0 ∧ Q.α = 0 := by simp [*]) :
    ∀ᶠ p in cofinite, ∀ t : Leg, Y.loss (power W p (t * θ)) (P.scale t t) (Q.scale t t) ≤ ε := by
  obtain ⟨l, y, z⟩ := exists_common_size P Q o
  filter_upwards [((tendsto_divisorDegree_power W k).atTop_mul_const e).eventually_ge_atTop (6 * Y.C * l)] with p big t
  have m := modulus_power (W := W) (p := p) (mul_pos t.pos k)
  have := Y.sum_loss {()} _ (y.scale t) (z.scale t) (fun _ _ => m) (by simp)
  rw [sum_singleton] at this
  exact le_of_mul_le_mul_left (this.trans (by rw [← smul_power, map_smul, smul_eq_mul]; nlinarith [t.pos])) m.pos

theorem frequently_loss (k : 0 < θ) (e : 0 < ε) (b : ℝ) (o : P.α = 0 ∧ Q.α = 0 := by simp [*]) : ∃ p : RayPrime, b ≤ p ∧ Y.loss (power W p (θ / p)) P Q ≤ ε := by
  obtain ⟨l, y, z⟩ := exists_common_size P Q o
  obtain ⟨S, n, m, le⟩ := exists_weight_bound₂ W (tendsto_prime.eventually_ge_atTop b) k (6 * Y.C * l / ε)
  have d p := div_pos k (prime_pos p)
  have o p (_ : p ∈ S) := (modulus_power (W := W) (p := p) (d p)).pos
  obtain ⟨p, i, h⟩ := exists_le_of_sum o (sum_pos o n)
    ((Y.sum_loss S _ y z (fun p _ => modulus_power (d p)) fun p _ q _ => power_inf (d p).le (d q).le).trans ((div_le_iff₀' e).1 le))
  exact ⟨p, m p i, h⟩

theorem of_loss (m : Modulus W V) (k : Y.loss V P Q ≤ δ) :
    Y.defect V P ≤ δ ∧ Y.defect V Q ≤ δ ∧ dist (Y.val P) (Y.val Q) ≤ distAt V (Y.val P) (Y.val Q) + δ := by
  have := distAt_le_dist m.toPosDiv (Y.val P) (Y.val Q)
  have := Y.defect_nonneg V P
  have := Y.defect_nonneg V Q
  grind [loss]

theorem dist_le_of_loss (m : Modulus W V) (e : 0 ≤ ε) (c : Congruent W V (ε ^ 2 / Y.C) P P') (c' : Congruent W V (ε ^ 2 / Y.C) Q Q')
    (p : Y.ex P ≤ ε ^ 2) (q : Y.ex Q ≤ ε ^ 2) (k : Y.loss V P Q ≤ ε ^ 2) : dist (Y.val P) (Y.val Q) ≤ dist (Y.val P') (Y.val Q') + 6 * ε + ε ^ 2 := by
  obtain ⟨a, b, d⟩ := Y.of_loss m k
  have n := mul_div_cancel₀ (ε ^ 2) Y.C_pos.ne'
  have v := m.toPosDiv
  have x := le_of_sq_le_sq (b := 3 * ε) ((Y.distAt_le m c).trans (by nlinarith)) (by positivity)
  have y := le_of_sq_le_sq (b := 3 * ε) ((Y.distAt_le m c').trans (by nlinarith)) (by positivity)
  have z := distAt_le_dist v (Y.val P') (Y.val Q')
  simp only [distAt_eq v] at x y z d
  linarith [dist_triangle4_right (red V (Y.val P)) (red V (Y.val Q)) (red V (Y.val P')) (red V (Y.val Q'))]

end Rules

theorem Coordinate.moves_scale (Y : Coordinate W) : Y.Moves → ∃ c > 0, ∀ δ > 0, ∃ (B B' : G) (r : Leg), (1 : ℝ) ≤ r ∧ ∀ w,
    Y.ex ⟨B, r * w, w, 0⟩ ≤ δ ∧ Y.ex ⟨B', r * w, w, 0⟩ ≤ δ ∧ c ≤ dist (Y.val ⟨B, r * w, w, 0⟩) (Y.val ⟨B', r * w, w, 0⟩) := by
  refine fun ⟨c, o, H⟩ => ⟨c / 2, half_pos o, fun δ d => ?_⟩
  have C := Y.C_pos
  obtain ⟨ε, e, e₁, e₂, e₃⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ δ ∧ ε ≤ c / 32 := ⟨1 ⊓ δ ⊓ (c / 32), by positivity, by simp⟩
  have ee : ε ^ 2 ≤ ε := by nlinarith
  obtain ⟨B, B', s, w, l, x, y, far⟩ := H (ε ^ 2) (by positivity)
  refine ⟨B, B', s / w, by rwa [Leg.coe_div, one_le_div w.pos], fun w' => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, w' = t * w := ⟨w' / w, by simp⟩
  rw [mul_left_comm, div_mul_cancel, Y.ex_scale, Y.ex_scale]
  refine ⟨by linarith, by linarith, ?_⟩
  have k : 0 < ε ^ 2 / Y.C := by positivity
  obtain ⟨T, -, H⟩ := (atTop_basis.comap _).eventually_iff.1 <| eventually_beside
    (Y.eventually_loss (P := ⟨B, s, w, 0⟩) (Q := ⟨B', s, w, 0⟩) (mul_pos k w.pos) (pow_pos e 2)) k
  obtain ⟨u, big, a⟩ := Y.frequently_loss (P := ⟨B, s, w, 0⟩) (Q := ⟨B', s, w, 0⟩) (mul_pos k w.pos) (pow_pos e 2) (T / t)
  obtain ⟨v, b, near⟩ := @H (t * u.leg) (show T ≤ (t * u.leg : Leg) by rwa [Leg.coe_mul, u.coe_leg, ← div_le_iff₀' t.pos])
  have both B v := Congruent.both' W B v (s := u.leg⁻¹ * s) (w := u.leg⁻¹ * w) k.le
  simp only [Leg.coe_mul, ← mul_min_of_nonneg _ _ (Leg.pos _).le, min_eq_right l, mul_left_comm (ε ^ 2 / Y.C)] at both
  rw [← inv_mul_eq_div _ (_ * (w : ℝ)), ← u.coe_leg, ← Leg.coe_inv] at a
  replace b := Y.dist_le_of_loss (modulus_power (by positivity)) e.le (both B v) (both B' v) (by rwa [Y.ex_scale]) (by rwa [Y.ex_scale]) (b _)
  replace both B := (both B u).symm
  simp only [mul_inv_cancel_left] at both
  replace a := Y.dist_le_of_loss (modulus_power (by positivity)) e.le (both B) (both B') x y a
  have z B := le_of_sq_le_sq ((Y.dist_near (.scale_of_beside (P := ⟨B, u.leg⁻¹ * s, u.leg⁻¹ * w, 0⟩) near)).trans_eq (mul_div_cancel₀ _ C.ne')) e.le
  simp only [Problem.scale_mk, mul_assoc t, mul_inv_cancel_left] at z
  grw [a, b, dist_triangle4_right _ _ (Y.val ⟨B, t * s, t * w, 0⟩) (Y.val ⟨B', t * s, t * w, 0⟩), z, z] at far
  linarith

end RankTwoForms.Planes
