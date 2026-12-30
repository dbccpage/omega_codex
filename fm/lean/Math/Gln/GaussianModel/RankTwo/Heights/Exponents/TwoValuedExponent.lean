import Gln.GaussianModel.RankTwo.Heights.Exponents.InitialAndTerminalSteps

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology Points Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {G : Set MainLog} {C t ε η : ℝ}

theorem exists_step {f : ℕ → MainLog → ℝ} {n : ℕ} (c : ∀ k, Continuous (f k)) (mem : ∀ k u, f k u ∈ Icc 0 t) (anti : ∀ k u, f (k + 1) u ≤ f k u) (p : 0 < t) (e : 0 < η)
    (big : 1 ≤ n * η ^ 2) : ∃ k < n, 𝓛.Likely η fun u => f k u - f (k + 1) u ≤ η * t := by
  obtain ⟨w, uniform⟩ := exists_isUniform 𝓛.lt
  have := uniform.isMean; have b (k) := Bdd.of_mem (mem k)
  obtain ⟨k, m, h⟩ := Finset.exists_le_of_sum_le (s := .range n) (f := fun k => w (f k) - w (f (k + 1))) (g := fun _ => η * (η * t))
    (Finset.nonempty_range_iff.2 (by rintro rfl; norm_num at big)) (by
      rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linear_combination t * big + (w.mem_Icc (mem 0)).2 + (w.mem_Icc (mem n)).1)
  refine ⟨k, Finset.mem_range.1 m, .of_mean (fun u => sub_nonneg.2 (anti k u)) (by positivity) fun v u => ?_⟩
  simpa only [Weight.map_sub, u.eq (c _) (b _), uniform.eq (c _) (b _)] using h

theorem exists_steep (sec : 𝓛.Sections C) (h : 𝓛.Seeded V ε G) : Moderate fun η ξ => ∀ t > (0 : ℝ), ∃ σ : NeutralLattice 𝓛, ∃ c ∈ Icc t (t / ξ), Small 𝓛 (t / ξ) σ.sys ∧
    𝓛.Likely (η + η + η) fun u => u ∈ G → ∃ (U : Set 𝓛.Q.P) (e : 𝓛.Q.P → ℝ), (∀ z, e z ∈ Icc 0 c) ∧ (𝓛.Q.w fun z => |gap (σ.law u z) c - e z|) ≤ 2 * η * t ∧
      (𝓛.Q.w fun z => gap (σ.law u z) (c - e z)) ≤ 2 * η * t ∧ (𝓛.Q.w fun z => |max (t - e z) 0 - (t - t * U.indicator 1 z)|) ≤ η * t ∧
      (𝓛.Q.w fun z => |U.indicator 1 z - V.indicator 1 (𝓛.Q.plane z)|) ≤ 3 * (ε + 3 * η) := by
  refine ((exists_seed sec h).slack (6 * (1 + C)) 3).mono fun η ξ e _ x _ ⟨θ, x', _, le, small, seed⟩ t p => ?_
  have one := sec.one_le
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 1 ≤ n * η ^ 2 ∧ n * η ^ 2 ≤ 2 := ⟨⌈1 / η ^ 2⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; nlinarith⟩
  have n0 : (0 : ℝ) < n := by nlinarith
  replace small : 3 * n * (1 + C) * ξ ≤ θ := by grw [← le] at hi; linear_combination n / 2 * small + θ / 2 * hi
  obtain ⟨m, s, s0, eq, tiny, var⟩ := exists_scale (b := 3 * n * t) (δ := η * t) (η := η / (2 * n)) (by positivity) (by positivity) (by positivity)
  obtain ⟨ρ, size, seed⟩ := seed s s0
  obtain ⟨σ, Z, scalar, sys_eq, tight⟩ := ρ.exists_pow sec m s0 tiny e
  obtain ⟨k, l, step⟩ := exists_step (𝓛 := 𝓛) (f := fun k u => 𝓛.Q.w fun z => max (min (m * (s - gap (ρ.law u z) s) - (n + k - 1 / 2) * t) t) 0)
    (fun k => ρ.continuous_mean (((((lipschitzWith_smul (m : ℝ)).comp ((LipschitzWith.const s).sub .id)).sub (.const _)).min_const t).max_const 0) s0)
    (fun _ _ => 𝓛.Q.w.mem_Icc (by simp [p.le])) (fun _ _ => 𝓛.Q.w.mono fun _ => by gcongr; simp) p e lo
  have top : (n + k + 1) * t ≤ 2 * n * t := by gcongr; norm_cast; omega
  have bottom : 0 ≤ k * t := by positivity
  have pos := mul_pos n0 p
  refine ⟨σ, (n + k + 1) * t, ⟨by linarith, top.trans (by field_simp; nlinarith [mul_pos n0 x])⟩,
    sys_eq ▸ .mono (z := m * (s / θ + C * s)) ⟨fun i => ((size.1 i).mul (scalar.2 i)).pow m,
      ((scalar.degrees_mul size.2).mono fun _ => le_add_of_nonneg_right (by positivity)).pow m⟩ ?_,
    ((seed.and tight).and step).mono fun u ⟨⟨seed, tight⟩, step⟩ mem => ?_⟩
  · rw [show m * (s / θ + C * s) = m * s * (1 + C * θ) / θ by field_simp, eq]; field_simp; grw [← small, show θ ≤ 1 by linarith, mul_one]
  have range (z) : m * (s - gap (ρ.law u z) s) ∈ Icc 0 (3 * n * t) := by
    have ⟨a, b⟩ := ρ.gap_mem u z s0.le
    exact ⟨by linear_combination (m : ℝ) * b, by linear_combination (m : ℝ) * a + eq⟩
  replace seed : (𝓛.Q.w fun z => |3 * (n * t) - m * (s - gap (ρ.law u z) s) - 3 * (n * t) * V.indicator 1 (𝓛.Q.plane z)|) ≤ n * t * (3 * (ε + 3 * η)) := by
    simp only [show 3 * (n * t) = m * s by linarith, mul_assoc (m : ℝ), ← mul_sub, sub_sub_cancel, abs_mul, Nat.abs_cast, Weight.const_mul]
    linear_combination (m : ℝ) * seed mem + (ε + 3 * η) * eq
  obtain ⟨ψ, same⟩ : ∃ ψ : _ → ℝ, ∀ z, m * (s - gap (ρ.law u z) s) = ψ z := ⟨_, fun _ => rfl⟩
  simp only [same, ← Weight.map_sub] at range seed tight step
  have := Bdd.of_mem range
  have near {s : _ → ℝ} (l : ∀ z, s z ∈ Icc 0 (2 * n * t)) := ((tight.mono var).gap (by positivity) (fun z => (range z).1) l).trans_eq
    (show _ = 2 * η * t by field_simp; ring)
  rw [show (n + k - 1 / 2) * t = (n + k + 1) * t - 3 * t / 2 by ring, show (n + (k + 1 : ℕ) - 1 / 2) * t = (n + k + 1) * t - t / 2 by push_cast; ring] at step
  replace bottom : n * t + t ≤ (n + k + 1) * t := by linarith
  rw [mul_assoc 2 (n : ℝ)] at top near
  generalize (n + k + 1) * t = c, n * t = a at *
  clear * - range seed step near this top bottom pos p
  have bdd {α : Type} (V : Set α) : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
  replace range (z) := (range z).1
  refine ⟨{z | ψ z < c - t / 2}, fun z => max (c - ψ z) 0, by grind, near (by grind),
    le_trans (𝓛.Q.w.mono fun z => ?_) (near (s := fun z => c - max (c - ψ z) 0) (by grind)), le_trans (𝓛.Q.w.mono fun z => ?_) step,
    le_of_mul_le_mul_left ((𝓛.Q.w.const_mul ..).ge.trans (le_trans (𝓛.Q.w.mono fun z => ?_) seed)) pos⟩ <;> clear seed step near
  · grind
  · simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply, mul_ite]; grind
  · by_cases x : ψ z < c - t / 2 <;> by_cases y : 𝓛.Q.plane z ∈ V <;> simp [x, y] <;> grind

theorem exists_sharp (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) (even : 𝓛.Even) (h : 𝓛.Seeded V ε G) : Moderate fun η ξ =>
    ∀ r : ℝ, 1 ≤ ξ * r → ∀ b > (0 : ℝ), ∀ z > (0 : ℝ), ∀ ζ > (0 : ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ τ : NeutralLattice 𝓛, Shape 𝓛 r δ (b / ξ) (b / ξ * (1 + log r) ^ 2) z τ.sys ∧
      𝓛.Likely η fun u => u ∈ G → ∃ φ : Lattices.Lat → ℝ, Measurable φ ∧ (∀ Λ, φ Λ ∈ Icc 0 1) ∧
        (∀ s : _ → ℝ, (∀ z, s z ∈ Icc 0 b) → (𝓛.Q.w fun z => |gap (τ.law u z) (s z) - max (s z - b * φ (𝓛.Q.plane z)) 0|) ≤ ζ) ∧
        (𝓛.Q.w fun z => min (φ (𝓛.Q.plane z)) (1 - φ (𝓛.Q.plane z))) ≤ η ∧ (𝓛.Q.w fun z => |φ (𝓛.Q.plane z) - V.indicator 1 (𝓛.Q.plane z)|) ≤ 3 * ε + η := by
  refine ((exists_steep sec h).trans ((moderate_le 1 2).trans ((NeutralLattice.exists_opposes_any F B sec).slack (1 + C) 2))).step 29 1
    fun η θ ξ _ _ e _ θ_le x _ ⟨α, _, α_le, steep, β, _, β_le, sq, γ, g, _, _, small, colon⟩ r big b b0 z _ ζ _ => ?_
  rw [pow_one] at θ_le; rw [one_mul] at sq
  have := sec.one_le; have : 0 < β := by linarith
  have := this.trans_le β_le
  obtain ⟨t, p, amplify⟩ := exists_amplify (δ := ζ / 2) (η := ζ / 2 / b) sec even b0 (by positivity) (by positivity) e
  obtain ⟨σ, c, ⟨lo, hi⟩, size, steep⟩ := steep t p
  have c0 := p.trans_le lo
  filter_upwards [colon r (by nlinarith) c c0 (t * (z / b)) (by positivity)] with δ colon
  obtain ⟨ρ, shape, colon⟩ := colon σ (size.mono (by gcongr))
  have l : c / γ ≤ t * (γ ^ 2)⁻¹ := by grw [hi]; field_simp; linarith
  have l' : (γ ^ 2)⁻¹ + C ≤ ξ⁻¹ := by field_simp; grw [← small, show γ ≤ 1 by linarith]; linarith
  obtain ⟨τ, shape, tight⟩ := amplify ρ r δ _ ((γ ^ 2)⁻¹ * (1 + log r) ^ 2) _ (shape.mono l (by grw [l, mul_assoc]) le_rfl)
  refine ⟨τ, shape.mono (by linear_combination b * (l' + sec.one_le) + b0.le) ?_ (by field_simp; rfl),
    (((steep.and colon).and tight).of_le (by linarith)).mono fun u ⟨⟨a, o⟩, φ, meas, mem, tight, near⟩ m => ?_⟩
  · grw [div_eq_mul_inv, mul_assoc, ← l', add_mul]; gcongr; nlinarith [log_nonneg (show 1 ≤ r by nlinarith), sq_nonneg (log r)]
  obtain ⟨U, f, range, a₁, a₂, a₃, a₄⟩ := a m
  have := Bdd.of_mem mem; have := Bdd.of_mem range
  have bdd {α : Type} (V : Set α) : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
  have key : (𝓛.Q.w fun z => |φ (𝓛.Q.plane z) - U.indicator 1 z|) ≤ 20 * θ := le_of_mul_le_mul_left (by
    grw [near _ (bdd U), 𝓛.Q.w.mono fun z => abs_sub_le (gap (ρ.law u z) t) (max (t - f z) 0) (t - t * U.indicator 1 z), Weight.map_add, o.gap range ⟨p.le, lo⟩]
    linarith [show β * c ≤ θ * t by grw [hi, sq, ← α_le]; field_simp; rfl]) p
  refine ⟨φ, meas, mem, fun s l => (tight.gap (by positivity) (fun _ => mul_nonneg b0.le (mem _).1) l).trans_eq (by field_simp; ring),
    le_trans (𝓛.Q.w.mono fun z => ?_) (key.trans (by linarith)), ?_⟩
  · by_cases h : z ∈ U <;> simp only [indicator_of_mem, indicator_of_notMem, h, not_false_eq_true, Pi.one_apply] <;> clear * - <;> grind
  · grw [𝓛.Q.w.mono fun z => abs_sub_le (φ (𝓛.Q.plane z)) (U.indicator 1 z) (V.indicator 1 (𝓛.Q.plane z)), Weight.map_add]; linarith

end RankTwoForms.Heights.Exponents
