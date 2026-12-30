import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Slicing
import Gln.GaussianModel.MaassForms.Variety.Volume.BrokenLines

noncomputable section

namespace FormsAsCovers.Blur.Long.Ruled
open Filter Topology
open Maass.Varieties.Volume (Under tangent exists_root exists_chord under_single)

variable {S : Type} [CommMonoid S] {D₀ : ℕ}

class Cuts (R : Ruled S D₀) : Prop where
  split (e : ℕ) {Y : S} {Λ ζ : ℝ} : R.Tame Y → 0 < Λ → 0 < ζ → ∃ (K Q : S) (σ : ℝ), R.Tame K ∧ R.Tame Q ∧ 0 ≤ σ ∧ σ ≤ 1 ∧
    Below e (σ • R.cls K + (1 - σ) • R.cls Q) (R.cls Y + ζ • R.rulings) ∧ σ * (Λ - R.hull e K Λ) ≤ ζ ∧
    ∀ u, 0 ≤ u → (1 - σ) * (u - R.hull e Q u) ≤ u - R.hull e Y u ∧ R.hull e Y u ≤ σ * R.hull e K u + (1 - σ) * Λ
  step {e : ℕ} {Y : S} {δ : ℚ} {c Λ ε : ℝ} : e < D₀ → R.Tame Y → 0 < δ → 0 < c → 0 < Λ → 0 < ε → ∃ (X Z : S) (p r σ : ℝ), R.Tame X ∧ R.Tame Z ∧
    0 ≤ p ∧ 0 ≤ r ∧ p + r ≤ 1 ∧ 1 - ε ≤ p + r ∧ (1 - σ) * c ≤ R.hull e Y c + ε ∧
    (∀ u, 0 ≤ u → R.hull (e + 1) Y u ≤ p * R.hull (e + 1) X u + σ * (δ * c) + (1 - p) * Λ) ∧ p * (Λ - R.hull (e + 1) X Λ) ≤ ε ∧
    (∀ u, 0 ≤ u → r * (u - R.hull (e + 1) Z u) ≤ u - R.hull (e + 1) Y u) ∧
    Below (e + 1) (p • R.cls X + r • R.cls Z + ((σ - (1 - p)) * δ) • R.ruling e) (R.cls Y)

variable {𝓕 : Ruled S D₀} [𝓕.Cuts] {X Y : S} {ξ ξ' : 𝓕.TameFormalSums} {b q δ η θ ρ : ℝ} {s l t : ℕ} {α : Type} {J : Finset α} {c L : α → ℝ}

theorem eventually_mul_lt (a : ℝ) (p : 0 < b) : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), a * ζ < b :=
  (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds

theorem sum_le_of_layers {G : 𝓕.TameFormalSums → ℝ} (p : ∀ j ∈ J, 0 ≤ c j ∧ 0 ≤ L j)
    (concave : ∀ ξ, Nef ξ → ∃ M, ∀ (ζ σ : ℝ) α β, 0 < ζ → 0 ≤ σ → σ ≤ 1 → Nef α → Nef β → Below s (σ • α + (1 - σ) • β) (ξ + ζ • 𝓕.rulings) →
      σ * G α + (1 - σ) * G β ≤ G ξ + M * ζ)
    (layer : ∀ u, 0 ≤ u → ∃ C, 0 ≤ C ∧ ∀ Y, 𝓕.Tame Y → ∑ j ∈ J, c j * min u (L j) ≤ G (𝓕.cls Y) + C * (u - 𝓕.hull s Y u))
    (x : 𝓕.Tame X) : ∑ j ∈ J, c j * 𝓕.hull s X (L j) ≤ G (𝓕.cls X) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨μ, μ0, small⟩ := exists_pos_mul_lt e (∑ j ∈ J, c j)
  suffices h : ∀ (N : ℕ) u, 0 ≤ u → (∀ j ∈ J, L j ≤ u + N * μ) → ∃ C, 0 ≤ C ∧ ∀ Y, 𝓕.Tame Y →
      ∑ j ∈ J, c j * 𝓕.hull s Y (L j) ≤ G (𝓕.cls Y) + ε + C * (u - 𝓕.hull s Y u) by
    obtain ⟨N, n⟩ := (J.eventually_all.2 fun j _ => (tendsto_natCast_atTop_atTop.atTop_mul_const μ0).eventually_ge_atTop (L j)).exists
    obtain ⟨C, -, h⟩ := h N 0 le_rfl (by simpa)
    simpa using h X x
  intro N
  induction N with (intro u u0 le; obtain ⟨C, c0, h⟩ := layer u u0; refine ⟨C, c0, fun Y y => ?_⟩)
  | zero =>
    have : ∑ j ∈ J, c j * 𝓕.hull s Y (L j) ≤ ∑ j ∈ J, c j * min u (L j) := Finset.sum_le_sum fun j m =>
      mul_le_mul_of_nonneg_left ((HullFunction.le _ Y (p j m).2).trans (by simpa using le j m)) (p j m).1
    linarith [h Y y]
  | succ N next =>
    obtain ⟨D, d0, next⟩ := next (u + μ) (by positivity) fun j m => (le j m).trans_eq (by push_cast; ring)
    obtain ⟨M, concave⟩ := concave _ (.cls Y)
    refine le_of_forall_pos_le_add fun ε' e' => ?_
    obtain ⟨ζ, z, tiny⟩ := exists_pos_mul_lt e' (∑ j ∈ J, c j + D + M)
    obtain ⟨K, Q, σ, k, q, s0, s1, below, full, r⟩ := Cuts.split s y (Λ := u + μ) (by positivity) z
    have s2 := sub_nonneg.2 s1
    have : ∑ j ∈ J, c j * 𝓕.hull s Y (L j) ≤ σ * ∑ j ∈ J, c j * 𝓕.hull s K (L j) + (1 - σ) * ∑ j ∈ J, c j * min u (L j) +
        ((1 - σ) * μ + ζ) * ∑ j ∈ J, c j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j m => ?_
      suffices h : 𝓕.hull s Y (L j) ≤ σ * 𝓕.hull s K (L j) + (1 - σ) * (min u (L j) + μ) + ζ by linarith [mul_le_mul_of_nonneg_left h (p j m).1]
      obtain o | o := le_total u (L j)
      · rw [min_eq_left o]; linarith [(r _ (p j m).2).2]
      rw [min_eq_right o]
      linarith [(𝓕.hull s).le Y (p j m).2, mul_nonneg s2 μ0.le,
        mul_le_mul_of_nonneg_left ((𝓕.hull s).le_add (Λ' := u + μ) K (p j m).2 (by linarith)) s0]
    linarith [concave ζ σ _ _ z s0 s1 (.cls K) (.cls Q) below, mul_le_mul_of_nonneg_left (next K k) s0, mul_le_mul_of_nonneg_left (h Q q) s2,
      mul_le_mul_of_nonneg_left small.le s2, mul_le_mul_of_nonneg_left full d0, mul_le_mul_of_nonneg_left (r u u0).1 c0]

variable (𝓕) in
def Markov (l : ℕ) : Prop := ∀ ⦃Y⦄ ⦃η u : ℝ⦄, 𝓕.Tame Y → 0 < η → 0 < u →
  u ≤ w l (𝓕.cls Y + η • 𝓕.rulings) + (l + 1) * (u - 𝓕.hull l Y u)

variable (𝓕) in
def Mixed (l : ℕ) (g : ℝ → ℝ) (ξ : 𝓕.TameFormalSums) : Prop := ∃ (X Y : S) (p q : ℝ), 𝓕.Tame X ∧ 𝓕.Tame Y ∧ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧
  g = (fun u => p * 𝓕.hull l X u + q * 𝓕.hull l Y u) ∧ ξ = p • 𝓕.cls X + q • 𝓕.cls Y

theorem Markov.exists_step (h : Markov 𝓕 t) (n : t + 1 ≤ D₀) (q0 : 0 < q) (q1 : q < 1) (b0 : 0 < b) (b1 : b < 1) (e : 0 < η) :
    ∃ γ₀ > 0, ∀ {Y u ζ}, 𝓕.Tame Y → 0 < u → ζ ≤ γ₀ * u → u - 𝓕.hull (t + 1) Y u < ζ → ∃ γ ≥ γ₀, ∃ (g ξ : _) (δ : ℝ), Mixed 𝓕 (t + 1) g ξ ∧ 0 ≤ δ ∧
      b * u - g (b * u) ≤ 2 * ζ ∧ u - g u ≤ γ * u + 2 * ζ ∧
      Below (t + 1) (ξ + δ • 𝓕.ruling t) (𝓕.cls Y + ζ • 𝓕.rulings) ∧ q ^ 2 * γ * u ≤ δ * w t (𝓕.cls Y + η • 𝓕.rulings) := by
  have q2 := sub_pos.2 q1
  have b2 := sub_pos.2 b1
  obtain ⟨σ₀, s0, s1⟩ := exists_pos_mul_lt q2 (t + 1)
  obtain ⟨γ, g0, g1⟩ := exists_pos_mul_lt (show 0 < (1 - q) * (1 - b) by positivity) 4
  refine ⟨σ₀ * γ, by positivity, fun {Y u ζ} y u0 z deficit => ?_⟩
  obtain ⟨Λ, l0, m⟩ : ∃ Λ, 0 < Λ ∧ Λ * q = w t (𝓕.cls Y + η • 𝓕.rulings) := ⟨_, div_pos (w_pos (by omega) (.cls Y) e) q0, div_mul_cancel₀ _ q0.ne'⟩
  obtain ⟨δ, lo, hi⟩ := exists_rat_btwn (show γ * u / Λ < 2 * γ * u / Λ by gcongr; linarith)
  have d0 : (0 : ℝ) < δ := lo.trans' (by positivity)
  rw [div_lt_iff₀ l0] at lo
  rw [lt_div_iff₀ l0] at hi
  have low : 𝓕.hull t Y Λ < (1 - σ₀) * Λ :=
    lt_of_mul_lt_mul_left (a := (t + 1 : ℝ)) (by linarith [h y e l0, mul_lt_mul_of_pos_right s1 l0]) (by positivity)
  have z0 := (sub_nonneg.2 ((𝓕.hull (t + 1)).le Y u0.le)).trans_lt deficit
  obtain ⟨ε, (e0 : 0 < ε), e₁, e₂⟩ := (eventually_mem_nhdsWithin.and ((eventually_mul_lt 1 (sub_pos.2 low)).and (eventually_mul_lt (u + 1) (sub_pos.2 deficit)))).exists
  obtain ⟨X, Z, p, r, σ, x, x', p0, r0, sum, near, share, loss, full, quot, below⟩ := Cuts.step n y (δ := δ) (mod_cast d0) l0 (mul_pos b0 u0) e0
  have s2 : σ₀ ≤ σ := le_of_mul_le_mul_right (by linarith) l0
  have s3 := s0.trans_le s2
  have large : σ₀ * (γ * u) ≤ σ * (δ * Λ) := by gcongr
  have loss := loss u u0.le
  have small : 1 - p ≤ (1 - q) * σ := le_of_mul_le_mul_right (by
    linear_combination loss + p * (𝓕.hull (t + 1)).le X u0.le + deficit + z + large + 2 * σ * hi + σ * u * g1) (mul_pos b2 u0)
  refine ⟨σ * (δ * Λ) / u, (le_div_iff₀ u0).2 (by linarith), _, _, (σ - (1 - p)) * δ, ⟨X, Z, p, r, x, x', p0, r0, sum, rfl, rfl⟩,
    mul_nonneg (by nlinarith) d0.le, ?_, ?_, below.trans (.of_le (le_add_of_nonneg_right (𝓕.nef_rulings.smul z0.le).1)), ?_⟩
  · linear_combination full + quot (b * u) (by positivity) + (𝓕.hull (t + 1)).le_add Y (Λ := b * u) (Λ' := u) (by positivity) (by nlinarith) +
      b * u * near + ε * u * b1 + e₂ + z0
  · rw [div_mul_cancel₀ _ u0.ne']
    linear_combination loss + quot u u0.le + u * near + e₂ + deficit + e0 + mul_le_mul_of_nonneg_left b1.le (mul_nonneg (show 0 ≤ 1 - p by linarith) u0.le)
  · rw [← m, mul_assoc, div_mul_cancel₀ _ u0.ne']
    linear_combination δ * Λ * q * small

omit [𝓕.Cuts] in
theorem mul_w_le (n : t + 1 ≤ D₀) (x : Nef ξ) (y : Nef ξ') (d : 0 ≤ δ) (b : Below (t + 1) (ξ' + δ • 𝓕.ruling t) ξ) :
    δ * w t ξ ≤ (t + 1) * root (t + 1) ξ ^ t * (root (t + 1) ξ - root (t + 1) ξ') := by
  have e := t.add_one_ne_zero
  have lim : Tendsto (fun a : ℝ => δ * ((1 - a) ^ t * w t ξ)) (𝓝[>] 0) (𝓝 (δ * w t ξ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with a ⟨a0, a1⟩
  have a2 := (sub_pos.2 a1).le
  have z := (x.smul a2).add (y.smul a0.le)
  have step := w_step n x z (mul_nonneg a0.le d) ((b.smul a0.le).congr (by module))
  have low := w_mono (Nat.le_of_succ_le n) z (.of_le (le_add_of_nonneg_right (y.smul a0.le).nonneg))
  have p := add_nonneg (mul_nonneg a2 (root_nonneg (t + 1) ξ)) (mul_nonneg a0.le (root_nonneg (t + 1) ξ'))
  have c := (tangent t (root_nonneg (t + 1) ξ) p).trans (pow_le_pow_left₀ p (root_concave n e x y a2 a0.le) _)
  rw [w_smul (Nat.le_of_succ_le n) x a2] at low
  rw [← root_pow e, ← root_pow e] at step
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left low (mul_nonneg a0.le d)]) a0

omit [𝓕.Cuts] in
theorem root_shift (n : l ≤ D₀) (e : l ≠ 0) (x : Nef ξ) (p : 0 < η) (d : 0 ≤ δ) :
    root l (ξ + η • 𝓕.rulings + δ • 𝓕.rulings) ≤ root l (ξ + η • 𝓕.rulings) + root l (ξ + η • 𝓕.rulings) * (η⁻¹ * δ) := by
  convert root_ample_le (δ := η⁻¹ * δ) n e x p.le (by positivity) using 1
  · congr 1; match_scalars <;> field_simp
  · ring

variable (𝓕) in
def Holds (l : ℕ) (η θ ρ b : ℝ) : Prop := ∀ ⦃α : Type⦄ ⦃J : Finset α⦄ ⦃c L X⦄, Under l J c L → ∑ j ∈ J, c j * L j ≤ ρ → 𝓕.Tame X →
  ∑ j ∈ J, c j * 𝓕.hull l X (L j) ≤ θ * root l (𝓕.cls X + η • 𝓕.rulings) + b

omit [𝓕.Cuts] in
theorem Holds.mixed {g} (h : Holds 𝓕 (t + 1) η θ ρ b) (n : t + 1 ≤ D₀) (e : 0 ≤ η) (t0 : 0 ≤ θ) (b0 : 0 ≤ b) (u : Under (t + 1) J c L) (le : ∑ j ∈ J, c j * L j ≤ ρ)
    (m : Mixed 𝓕 (t + 1) g ξ) : ∑ j ∈ J, c j * g (L j) ≤ θ * root (t + 1) (ξ + η • 𝓕.rulings) + b := by
  obtain ⟨X, Y, p, q, x, y, p0, q0, sum, rfl, rfl⟩ := m
  have a (X) := nef_ample (.cls (R := 𝓕) X) e
  have := (root_add n (by simp) ((a X).smul p0) ((a Y).smul q0)).trans <| root_mono n (nef_ample (((Nef.cls X).smul p0).add ((Nef.cls Y).smul q0)) e)
    ((Below.of_le (𝓕.nef_rulings.smul (mul_nonneg (sub_nonneg.2 sum) e)).1).congr (by module))
  rw [root_smul n (by simp) (a X) p0, root_smul n (by simp) (a Y) q0] at this
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (c _), ← Finset.mul_sum]
  linear_combination p * h u le x + q * h u le y + θ * this + b * sum

theorem Markov.layer (h : Markov 𝓕 t) (n : t + 1 ≤ D₀) (e : 0 < η) (t1 : 1 < θ) : ∃ κ > 0, ∀ {b r}, Holds 𝓕 (t + 1) η θ ρ b → 0 ≤ b → 0 < r → r ≤ ρ →
    ∃ ζ > 0, ∀ Y, 𝓕.Tame Y → r ^ (t + 1) - 𝓕.hull (t + 1) Y (r ^ (t + 1)) < ζ →
      θ * root (t + 1) (𝓕.cls Y + η • 𝓕.rulings) ≤ r → (1 + κ) * r ≤ θ * root (t + 1) (𝓕.cls Y + η • 𝓕.rulings) + b := by
  have t0 : 0 < θ := by linarith
  obtain ⟨q, gap, q0, q1⟩ : ∃ q : ℝ, 0 < θ * q ^ 2 - (q ^ t)⁻¹ ∧ q ∈ Set.Ioo 0 1 :=
    (((ContinuousAt.tendsto (x := (1 : ℝ)) (f := fun q : ℝ => θ * q ^ 2 - (q ^ t)⁻¹) (by fun_prop (disch := simp))).eventually_const_lt
      (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨γ, _, step⟩ := h.exists_step n q0 q1 (pow_pos q0 (t + 1)) (pow_lt_one₀ q0.le q1 (by simp)) e
  obtain ⟨γ, g0, rfl⟩ : ∃ g, 0 < g ∧ g * (t + 1) = γ := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨κ, k0, k⟩ := exists_pos_mul_lt (mul_pos g0 gap) 2
  refine ⟨κ, k0, fun {b r} holds b0 r0 le => ?_⟩
  obtain ⟨c, d, c0, d0, under, -, top, slope, -⟩ := exists_chord t (mul_pos q0 r0).le (mul_lt_of_lt_one_left r0 q1)
  obtain ⟨ζ, (z : 0 < ζ), z₁, z₂, z₃⟩ := (eventually_mem_nhdsWithin.and <| (eventually_mul_lt 1 (show 0 < γ * (t + 1) * r ^ (t + 1) by positivity)).and <|
    (eventually_mul_lt η⁻¹ (sub_pos.2 t1)).and (eventually_mul_lt (2 * (c + d) + r * η⁻¹) (mul_pos k0 r0))).exists
  refine ⟨ζ, z, fun Y y deficit low => ?_⟩
  obtain ⟨γ', large, g, ξ, δ, x, δ0, u₁, u₂, below, gain⟩ := step y (by positivity) (by linarith) deficit
  obtain ⟨γ, g0, k, rfl⟩ : ∃ g, 0 < g ∧ 2 * κ < g * (θ * q ^ 2 - (q ^ t)⁻¹) ∧ g * (t + 1) = γ' :=
    have o := (le_div_iff₀ (by positivity)).2 large
    ⟨_, g0.trans_le o, k.trans_le (by gcongr), div_mul_cancel₀ _ (by positivity)⟩
  have nx : Nef ξ := by obtain ⟨X, Y, p, q, -, -, p0, q0, -, -, rfl⟩ := x; exact ((Nef.cls X).smul p0).add ((Nef.cls Y).smul q0)
  have ny := nef_ample (nef_ample (.cls (R := 𝓕) Y) e.le) z.le
  have shift := root_shift n (by simp) (.cls (R := 𝓕) Y) e z.le
  have loss := (gain.trans (mul_le_mul_of_nonneg_left (w_mono (Nat.le_of_succ_le n) ny (.of_le (le_add_of_nonneg_right (𝓕.nef_rulings.smul z.le).nonneg))) δ0)).trans
    (mul_w_le n ny (nef_ample nx e.le) δ0 (below.congr (by module)))
  have holds := holds.mixed n e.le t0.le b0 under (by simpa [top]) x
  have p := root_nonneg (t + 1) (𝓕.cls Y + η • 𝓕.rulings)
  have p' := root_nonneg (t + 1) (𝓕.cls Y + η • 𝓕.rulings + ζ • 𝓕.rulings)
  generalize root (t + 1) (𝓕.cls Y + η • 𝓕.rulings) = R at *
  generalize root (t + 1) (𝓕.cls Y + η • 𝓕.rulings + ζ • 𝓕.rulings) = R' at *
  generalize root (t + 1) (ξ + η • 𝓕.rulings) = S at *
  have lt : R' ≤ r := by linarith [mul_le_mul_of_nonneg_left z₂.le p]
  have volume : q ^ 2 * γ * r ≤ R' - S := by
    have : 0 < R' - S := pos_of_mul_pos_right (loss.trans_lt' (by positivity)) (by positivity)
    have : (t + 1) * R' ^ t * (R' - S) ≤ (t + 1) * r ^ t * (R' - S) := by gcongr
    exact le_of_mul_le_mul_left (a := (t + 1) * r ^ t) (by linear_combination loss + this) (by positivity)
  have functions : d * (t + 1) * r ^ t ≤ (q ^ t)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; linear_combination slope
  rw [← mul_pow] at u₁
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at holds
  linear_combination holds - top + c * u₁ + d * u₂ + γ * r * functions + θ * volume + θ * shift + η⁻¹ * ζ * low + z₃ + r * k

theorem Markov.sum_le (h : Markov 𝓕 t) (n : t + 1 ≤ D₀) (e : 0 < η) (u : Under (t + 1) J c L) (x : 𝓕.Tame X) :
    ∑ j ∈ J, c j * 𝓕.hull (t + 1) X (L j) ≤ root (t + 1) (𝓕.cls X + η • 𝓕.rulings) := by
  refine (le_iff_forall_one_lt_le_mul₀ (root_nonneg ..)).2 fun θ t1 => ?_
  have t0 : 0 < θ := by linarith
  have pos (ξ : 𝓕.TameFormalSums) := mul_nonneg t0.le (root_nonneg (t + 1) ξ)
  obtain ⟨ρ, r0, le⟩ := exists_ge_ge 0 (∑ j ∈ J, c j * L j)
  obtain ⟨κ, k0, layer⟩ := h.layer (ρ := ρ) n e t1
  suffices h : ∀ m : ℕ, Holds 𝓕 (t + 1) η θ ρ (ρ / (1 + κ) ^ m) by
    simpa [mul_comm θ] using ge_of_tendsto' (((tendsto_pow_atTop_atTop_of_one_lt (lt_add_of_pos_right 1 k0)).const_div_atTop ρ).const_add _) fun m => h m u le x
  intro m
  induction m with intro α J c L X under le x
  | zero =>
    have := Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left ((𝓕.hull (t + 1)).le X (under.1 j m).2) (under.1 j m).1
    exact le_add_of_nonneg_of_le (pos _) (by simpa using this.trans le)
  | succ m holds =>
    have b0 : 0 ≤ ρ / (1 + κ) ^ (m + 1) := by positivity
    refine sum_le_of_layers (G := fun ξ => θ * root (t + 1) (ξ + η • 𝓕.rulings) + ρ / (1 + κ) ^ (m + 1)) under.1
      (fun ξ y => ⟨θ * root (t + 1) (ξ + η • 𝓕.rulings) * η⁻¹, fun ζ σ α β z s0 s1 a b below => ?_⟩) (fun u u0 => ?_) x
    · have := ((root_concave n (by simp) (nef_ample a e.le) (nef_ample b e.le) s0 (sub_nonneg.2 s1)).trans
        (root_mono n (nef_ample (nef_ample y e.le) z.le) (below.congr (by module)))).trans (root_shift n (by simp) y e z.le)
      linear_combination θ * this
    obtain z | p := (under.sum_nonneg u0).eq_or_lt
    · exact ⟨0, le_rfl, fun Y _ => by simpa [← z] using add_nonneg (pos _) b0⟩
    obtain ⟨ζ, z, layer⟩ := layer holds (by positivity) p (le.trans' (Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left (min_le_right ..) (under.1 j m).1))
    have ru := under.pow_le u0
    generalize ∑ j ∈ J, c j * min u (L j) = r at *
    refine ⟨r / ζ, by positivity, fun Y y => ?_⟩
    obtain o | o := le_or_gt ζ (u - 𝓕.hull (t + 1) Y u)
    · exact le_add_of_nonneg_of_le (add_nonneg (pos _) b0) ((div_mul_cancel₀ r z.ne').ge.trans (by gcongr))
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (sub_nonneg.2 (HullFunction.le _ Y u0)))
    obtain o' | o' := le_total r (θ * root (t + 1) (𝓕.cls Y + η • 𝓕.rulings))
    · linarith
    have := layer Y y (by linarith [(𝓕.hull (t + 1)).le_add Y (by positivity) ru]) o'
    rw [show ρ / (1 + κ) ^ m = (1 + κ) * (ρ / (1 + κ) ^ (m + 1)) by field_simp; ring] at this
    exact le_of_mul_le_mul_left (a := 1 + κ) (by linarith [mul_nonneg k0.le (pos (𝓕.cls Y + η • 𝓕.rulings))]) (by positivity)

theorem markov (n : l ≤ D₀) : Markov 𝓕 l := by
  induction l with intro Y η u y e u0
  | zero => simp; linarith [y.hull_zero u0.le]
  | succ t h =>
    obtain ⟨r, r0, rfl⟩ := exists_root t u0
    have a := (h (Nat.le_of_succ_le n)).sum_le n e (under_single _ r0) y
    rw [Finset.sum_singleton, inv_mul_le_iff₀ (by positivity)] at a
    rw [← root_pow (by simp), Nat.cast_succ]
    linear_combination tangent t r0.le (root_nonneg (t + 1) (𝓕.cls Y + η • 𝓕.rulings)) + (t + 1) * a +
      (𝓕.hull (t + 1)).le Y u0.le

theorem sum_le_root (n : l ≤ D₀) (ne : l ≠ 0) (e : 0 < η) (u : Under l J c L) (x : 𝓕.Tame X) :
    ∑ j ∈ J, c j * 𝓕.hull l X (L j) ≤ root l (𝓕.cls X + η • 𝓕.rulings) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ne
  exact (markov (Nat.le_of_succ_le n)).sum_le n e u x

end FormsAsCovers.Blur.Long.Ruled
