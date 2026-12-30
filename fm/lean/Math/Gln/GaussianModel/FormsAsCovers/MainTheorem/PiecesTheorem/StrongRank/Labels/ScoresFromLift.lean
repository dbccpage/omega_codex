import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.MeanValue

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Lift
variable {ι : Type} [Fintype ι] {z γ f : ι → ℝ} {G n h s r r₀ ε m l δ a x y k E : ℝ}

theorem growth_end {R v : Bool → ℝ} {J : ι → Bool → ℝ} {ρ b e : ℝ} (pos : 1 ≤ G ∧ 1 ≤ n ∧ 0 < r₀ ∧ r₀ ≤ r) (sign : |s| ≤ 1) (eq : ε = s * G * (2 * n) / r) (heft : ∑ i, |z i| ≤ h) (a0 : 0 ≤ a)
    (δ0 : 0 ≤ δ) (growth : ∀ i, |J i true - l * J i false - γ i * m| ≤ δ) (small : ρ ≤ δ ∧ b ≤ δ ∧ e ≤ δ + r * a)
    (near : letI y (c) := R c - (∑ i, z i * J i c + ε * (r * m * v c)) / G / (2 * n); |x - (1 * y true - l / n * (n * y false))| ≤ (1 + 4 * n) * ((ρ + |ε| * (b + e) / G) / (2 * n))) :
    x + m * (∑ i, z i / (G * (2 * n)) * γ i + s * (v true - l * v false)) ≤ R true - l * R false + (δ * (h + (1 + 4 * n) * (1 + 2 / r₀)) + (1 + 4 * n) * a) := by
  obtain ⟨G1, n1, r0, le⟩ := pos; have r1 := r0.trans_le le
  have first : (∑ i, z i * (γ i * m - (J i true - l * J i false))) / (G * (2 * n)) ≤ h * δ := by
    grw [Finset.sum_le_sum (g := (|z ·| * δ)) fun i _ => (le_abs_self _).trans (by grw [abs_mul, abs_sub_comm, growth i]), ← Finset.sum_mul, ← heft]
    exact div_le_self (by positivity) (by nlinarith only [G1, n1])
  have second : (ρ + |ε| * (b + e) / G) / (2 * n) ≤ δ + (2 * δ / r₀ + a) := by
    grw [small.1, small.2.1, small.2.2, show |ε| = |s| * (G * (2 * n) / r) by rw [eq, mul_assoc, mul_div_assoc, abs_mul, abs_of_pos (a := _ / r) (by positivity)], sign, add_div,
      div_le_self δ0 (by linarith only [n1]), le]
    exact le_of_eq (by field)
  replace near := (le_of_abs_le near).trans (mul_le_mul_of_nonneg_left second (by positivity))
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (z _) l, ← mul_assoc (z _) (γ _), ← Finset.mul_sum, ← Finset.sum_mul] at first
  simp only [div_mul_eq_mul_div (z _), ← Finset.sum_div]
  refine le_of_sub_nonpos (le_of_eq_of_le ?_ (sub_nonpos.2 (add_le_add first near))); rw [eq]; field

theorem test_end {u e e' c : ℝ} (pos : 1 ≤ G ∧ 1 ≤ n ∧ 0 < r₀ ∧ r₀ ≤ r) (sign : |s| ≤ 1) (eq : ε = s * G * (2 * n) / r) (h0 : 0 ≤ h) (a0 : 0 ≤ a) (δ0 : 0 ≤ δ) (k0 : 0 ≤ k) (E0 : 0 < E)
    (small : e ≤ δ + r * a ∧ e' ≤ δ + r ^ 2 * a) (near : E * x + k * E / r * ((∑ i, z i * (r * m * f i) + ε * (r ^ 2 * m * u) - (h * e + |ε| * e')) / (G * (2 * n))) ≤ E * y + c) :
    x + k * (m * (∑ i, z i / (G * (2 * n)) * f i + s * u)) ≤ y + (k * δ * (h / r₀ + 1 / r₀ ^ 2) + c / E + k * (h + 1) * a) := by
  obtain ⟨G1, n1, r0, le⟩ := pos; have r1 := r0.trans_le le
  have loss : (h * e + |ε| * e') / (G * (2 * n)) / r ≤ δ * (h / r₀ + 1 / r₀ ^ 2) + (h + 1) * a := by
    grw [small.1, small.2, show |ε| = |s| * (G * (2 * n) / r) by rw [eq, mul_assoc, mul_div_assoc, abs_mul, abs_of_pos (a := _ / r) (by positivity)], sign, add_div _ _ (G * _),
      div_le_self (a := h * _) (b := G * _) (by positivity) (by nlinarith only [G1, n1]), le]
    exact le_of_eq (by field)
  simp only [mul_left_comm (z _) (r * m), ← Finset.mul_sum] at near
  simp only [div_mul_eq_mul_div (z _), ← Finset.sum_div]
  refine le_of_sub_nonpos (le_of_eq_of_le ?_ (sub_nonpos.2 (add_le_add (mul_le_mul_of_nonneg_left loss k0) (div_le_div_of_nonneg_right near E0.le)))); rw [eq]; field

theorem exists_most {ρ : ℝ → ℝ} (cut : Fibres.IsCutoff 0 ρ) (n : ℕ) [Grand.HasField n] : ∃ b, ∀ s x, Fibres.cutoffAt n ρ s x < b := by
  have := cut.lipschitz.continuous
  obtain ⟨b, le⟩ := (show Continuous fun y => ρ y * Real.exp ((Grand.frank n - 1) / 2 * -y) by fun_prop).bddAbove_range_of_hasCompactSupport
    (.intro (isCompact_closedBall 0 (1 / 4)) fun y out => mul_eq_zero_of_left (not_not.1 (out <| cut.near ·)) _)
  exact ⟨b + 1, fun s x => (le ⟨s - x, by rw [Fibres.cutoffAt, ← neg_sub s x]⟩).trans_lt (lt_add_one b)⟩

end FormsAsCovers.Summit.Prime.Lift

namespace FormsAsCovers.Summit.Prime.Term.Stand.TestedTerm
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Closed
variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝕃 : Lin} [World 𝕃] [Arith 𝕃]
  {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow} {𝓦 : Integers.Cover (thetaCode 𝕃) Z}
  {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k}
  {κ₀} {S : Settled i₀ κ₀ E}
attribute [local instance] Settled.field
variable {𝒮 : Stand A pull towerLevels S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ)

set_option maxHeartbeats 1600000 in
theorem scores_of_lift {z : Fin (d + 1) → ℝ} {G h s q r₀ E ε δ₁ δ₂ ρ b c α D B T₁ T₂ : ℝ} {cut : Bool → ℕ} {R : Bool → ℝ} {J : Fin (d + 1) → Bool → ℝ} {v : Bool → _ → ℝ} {u e₁ e₂ e₃ : _ → ℝ}
    (nums : 1 ≤ G ∧ ∑ i, |z i| ≤ h ∧ 0 < r₀ ∧ r₀ ≤ q ∧ 0 < E ∧ |s| ≤ 1 ∧ 0 ≤ δ₂) (eq : ε = s * G * (2 * (d + 1)) / q) (card : ∀ b, cut b = cond b 0 d + 1)
    (top : t.T.V.excess 𝒮.𝒬.M.l ⊤ = R true - 𝒮.𝒬.M.l * R false) (growth : ∀ k, |J k true - 𝒮.𝒬.M.l * J k false - (x.neutral k).γ * (t.T.m' / x.m)| ≤ δ₁) (small : ρ ≤ δ₁ ∧ b ≤ δ₁)
    (errors : ∀ N, letI a := t.T.m' * w.gapAt 𝒮.home.hosts towerLevels D j N; e₂ N ≤ δ₁ + q * a ∧ e₁ N ≤ δ₂ + q * a ∧ e₃ N ≤ δ₂ + q ^ 2 * a)
    (room : δ₁ * (h + (1 + 4 * (d + 1)) * (1 + 2 / r₀)) ≤ T₁ ∧ 𝒮.π.k * δ₂ * (h / r₀ + 1 / r₀ ^ 2) + (c + α) / E ≤ T₂) (large : ((1 + 4 * (d + 1)) / 𝒮.π.k + (h + 1)) * D ≤ B)
    (whole : ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (e : 𝒰.map π = tripleUltrafilter) (a : (𝒮.home.ground w.zone count apart).Cell 𝒰), (a.along π e).Within r → (a.along π e).IsPower →
      ∃ (a' : (𝒮.home.ground w.zone count apart).Cell 𝒰) (Z : _), a.Embeds a' ∧ (t.T.V.tuple t.T.V.poles).IsLift a' e Z ∧ letI O := (t.above fixed).frame; letI m := t.T.m' / x.m
        letI y (i) := cut i * (R i - (∑ k, z k * J k i + ε * (q * m * v i a.slow)) / G / (2 * (d + 1)))
        |O.tilt (a'.along π e) (Ground.Cell.limit Z) - (y true - O.l * y false)| ≤ (cut true + 4 * cut false) * ((ρ + |ε| * (b + e₂ a.slow) / G) / (2 * (d + 1))) ∧
        E * (t.test pos).t (a'.along π e) ⊥ Z + 𝒮.π.k * E / q *
          ((∑ k, z k * (q * m * t.side j k a.slow) + ε * (q ^ 2 * m * u a.slow) - (h * e₁ a.slow + |ε| * e₃ a.slow)) / (G * (2 * (d + 1)))) ≤ E * (t.test pos).t (a'.along π e) ⊥ ⊤ + c + α) :
    t.LiftGrowthAndTest fixed pos j (z · / (G * (2 * (d + 1)))) s (fun N => v true N - 𝒮.𝒬.M.l * v false N) u (T₁ + 𝒮.gap w B j ·) (T₂ + 𝒮.gap w B j ·) := fun {_ _ _ π} e a within power => by
  obtain ⟨a', Z, emb, lift, first, second⟩ := whole e a within power
  obtain ⟨⟨G1, heft, r0, le, E0, sign, δ0⟩, ⟨m0, mass⟩, k0, -⟩ := And.intro nums (And.intro t.mass_mem.1 𝒮.π.pos)
  have h0 := heft.trans' (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have g0 := (𝒮.gapAt_mem w (le_refl D) j a.slow).1
  have gap {y} (l : y ≤ 𝒮.π.k * ((1 + 4 * (d + 1)) / 𝒮.π.k + (h + 1))) : y * (t.T.m' * w.gapAt 𝒮.home.hosts towerLevels D j a.slow) ≤ 𝒮.gap w B j a.slow := by
    have := m0.trans mass
    grw [Stand.gap, ← (𝒮.gapAt_mem w large j a.slow).2, gapAt_mul _ (by positivity), l, mass]
    exact le_of_eq_of_le (by ring) (le_mul_of_one_le_left (by positivity) one_le_two)
  rw [mul_add, mul_div_cancel₀ _ k0.ne'] at gap
  have all : 1 ≤ G ∧ (1 : ℝ) ≤ d + 1 ∧ 0 < r₀ ∧ r₀ ≤ q := ⟨G1, by simp, r0, le⟩
  have splits := (t.Φ.sites w.zone count apart t.inf).splits
  replace whole : (t.T.V.tuple t.T.V.poles).IsTrue (a'.along π e) ⊤ := .value Set.countable_empty (Set.disjoint_empty _) .top
  simp only [card, Bool.cond_true, Bool.cond_false, zero_add, Nat.cast_one, Nat.cast_add] at first
  refine ⟨a', Z, emb, lift, ?_, (Lift.test_end all sign eq h0 (mul_nonneg m0 g0) δ0 k0.le E0 (errors _).2 (second.trans_eq (add_assoc ..))).trans
    (add_le_add ((t.test pos).top_le splits whole) (add_le_add room.2 (gap (le_add_of_nonneg_left (by positivity)))))⟩
  exact (Lift.growth_end (v := (v · a.slow)) all sign eq heft (mul_nonneg m0 g0) ((abs_nonneg _).trans (growth 0)) growth ⟨small.1, small.2, (errors _).1⟩ first).trans
    (add_le_add top.ge (add_le_add room.1 (gap (le_add_of_nonneg_right (by positivity)))))

end FormsAsCovers.Summit.Prime.Term.Stand.TestedTerm
