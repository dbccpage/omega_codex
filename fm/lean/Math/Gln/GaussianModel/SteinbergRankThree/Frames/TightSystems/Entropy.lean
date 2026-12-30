import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.JetInclusions
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.FrameHulls
import Gln.GaussianModel.MaassForms.Variety.Degree.ProductDistribution

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Profile G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}

private theorem integral_inv_max {κ : ℝ} (k : 1 ≤ κ) :
    IntervalIntegrable (fun τ : ℝ => (max τ κ⁻¹)⁻¹) volume 0 1 ∧ ∫ τ : ℝ in 0..1, (max τ κ⁻¹)⁻¹ = 1 + Real.log κ := by
  have p : 0 < κ := by positivity
  have c : Continuous fun τ : ℝ => (max τ κ⁻¹)⁻¹ := .inv₀ (by fun_prop) fun _ => by positivity
  refine ⟨c.intervalIntegrable .., ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 κ⁻¹) (c.intervalIntegrable ..),
    intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => κ) (inv_pos.2 p).le fun τ t => by simp [t.2.le],
    intervalIntegral.integral_congr_Ioo_of_le (g := fun τ => τ⁻¹) (inv_le_one_of_one_le₀ k) fun τ t => by simp [t.1.le],
    integral_inv_of_pos (inv_pos.2 p) one_pos]
  simp [p.ne']

private theorem integral_le_log {f : ℝ → ℝ} {κ ρ a : ℝ} (i : IntervalIntegrable f volume 0 1) (k : 1 ≤ κ) (r : 1 ≤ ρ) (p : 0 ≤ a)
    (h : ∀ τ ∈ Set.Ioo 0 1, f τ ≤ τ⁻¹ ∧ f τ ≤ κ + a * τ⁻¹ ∧ f τ ≤ a * ρ) : ∫ τ in 0..1, f τ ≤ 1 + Real.log κ + a * (1 + Real.log ρ) := by
  have ⟨i₁, e₁⟩ := integral_inv_max k
  have ⟨i₂, e₂⟩ := integral_inv_max r
  rw [← e₁, ← e₂, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i₁ (i₂.const_mul a)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one i (i₁.add (i₂.const_mul a)) fun τ t => ?_
  have ⟨x, y, z⟩ := h τ t
  rcases max_choice τ κ⁻¹ with e | e <;> rw [e]
  · exact le_add_of_le_of_nonneg x (by positivity)
  · rcases max_choice τ ρ⁻¹ with e | e <;> simp only [e, inv_inv] <;> linarith

variable (v)

theorem jetVar_nonneg (E X) : 0 ≤ v.jetVar E X := div_nonneg (v.acts_nonneg ..) (Sys.rank_nonneg X)

theorem jetVar_mul_le (e : S.IsCell E) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) :
    v.jetVar E (X * Y) ≤ v.jetVar E X + v.jetVar E Y := by
  obtain ⟨N, A, N', A', R, -, oN, oA, oN', oA', rfl, rfl⟩ := X.exists_pair Y
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have ⟨n', a', p'⟩ := Sys.over_sys.1 y
  have h := v.acts_mul e a n' a' ((On R).inf oN oA) oA oN' oA'
  have k := v.acts_mul e a' n a ((On Rᶜ).inf oN' oA') oA' (by rwa [compl_compl]) (by rwa [compl_compl])
  simp only [pow_unit] at h k
  rw [inf_comm _ N, sup_comm A'] at k
  rw [sys_mul oN oA oN' oA', jetVar_sys e (v.field.sup a a'), jetVar_sys e a, jetVar_sys e a', excess_inf_sup_of_on_compl₂ oN oA oN' oA', Degree.kernel_mul oN oA oN' oA']
  grw [v.acts_sup_le e (v.field.sup a a'), h, k]
  exact le_of_eq (by field_simp)

theorem jetVar_pow_le (e : S.IsCell E) (x : X.Over v.const v.field) (m : ℕ) : v.jetVar E (X ^ m) ≤ m * v.jetVar E X := by
  induction m with
  | zero => rw [_root_.pow_zero, Sys.one_def, jetVar_sys e v.field.bot]; simp [v.acts_bot e v.field.bot]
  | succ m h => rw [_root_.pow_succ]; push_cast; linarith [v.jetVar_mul_le e (x.pow m) x]

theorem jetEnt_nonneg (E X) : 0 ≤ v.jetEnt E X := intervalIntegral.integral_nonneg zero_le_one fun _ t =>
  div_nonneg (Real.iInf_nonneg fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg (inv_nonneg.2 t.1) (v.acts_nonneg ..))) (Sys.rank_nonneg X)

theorem jetEnt_le_mul (e : S.IsCell E) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) : v.jetEnt E X ≤ v.jetEnt E (X * Y) :=
  jetEnt_le_of_into e x (x.mul y) (into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) X y)

theorem thin_jetEnt_pow_le (u : S.nhd ∈ 𝓝ˢ (tsupport ψ)) (n : ψ ≠ 0) (x : X.Over v.const v.field) :
    ∃ c, ∀ᶠ α : Profile G in thin G, ∀ m : ℕ, m ^ 2 * v.jetVar α X ≤ 1 → v.jetEnt ψ (X ^ m) ≤ c - Real.log α.area := by
  have e : S.IsCell ψ := ⟨subset_of_mem_nhdsSet u, n⟩
  obtain ⟨E, i, s, -⟩ := ψ.exists_outside u one_pos
  have p : 0 < E.area := e.pos.trans_le (Divisor.area_mono i.le)
  have r : 1 ≤ X.size / X.rank := (one_le_div x.3).2 X.rank_le_size
  refine ⟨3 + Real.log E.area + 2 * Real.log (2 * (X.size / X.rank)), ?_⟩
  filter_upwards [S.thin_isCell, i.margin_left, tendsto_area_thin.eventually (ge_mem_nhds p)] with α c margin small m h
  wlog m0 : 1 ≤ m
  · have k : v.jetEnt ψ 1 ≤ ∫ _ : ℝ in 0..1, (1 : ℝ) := cost_jetEnt_eq_integral e .one ▸
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integrable_normalisedTruncatedJetCostRank e .one) intervalIntegrable_const fun τ t =>
        (div_le_one t.1).2 (by simpa using normalisedTruncatedJetCostRank_le_size (v := v) e .one ⟨t.1.le, t.2.le⟩)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at k
    rw [show m = 0 by omega, _root_.pow_zero]
    linarith [Real.log_le_log c.pos small, Real.log_nonneg (x := 2 * (X.size / X.rank)) (by linarith)]
  have m1 : (1 : ℝ) ≤ m := mod_cast m0
  have y := x.pow m
  rw [cost_jetEnt_eq_integral e y]
  refine (integral_le_log (a := 2 / m) (ρ := (2 * (X.size / X.rank)) ^ m) (integrable_normalisedTruncatedJetCostRank e y) ((one_le_div c.pos).2 small)
    (one_le_pow₀ (by linarith)) (by positivity) fun τ ⟨t0, t1⟩ => ⟨?_, ?_, ?_⟩).trans ?_
  · grw [normalisedTruncatedJetCostRank_le_one e y ⟨t0.le, t1.le⟩, one_div]
  · have k : v.jetVar α (X ^ m) ≤ 1 / m := (v.jetVar_pow_le c x m).trans ((le_div_iff₀ (by positivity)).2 (by linarith))
    grw [normalisedTruncatedJetCostRank_le_jetVar e s c margin y ⟨t0.le, t1⟩, k]
    exact le_of_eq (by field_simp)
  · have k : (m : ℝ) ≤ 2 ^ m := mod_cast m.lt_two_pow_self.le
    grw [normalisedTruncatedJetCostRank_le_size e y ⟨t0.le, t1.le⟩, Sys.size_pow, Sys.rank_pow, ← div_pow, mul_div_cancel_right₀ _ t0.ne', mul_pow, ← k, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    exact le_mul_of_one_le_left (by positivity) one_le_two
  · rw [Real.log_div p.ne' c.pos.ne', Real.log_pow, mul_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith [div_le_self zero_le_two m1]

theorem exists_into_jets (p : 0 < ε) : ∃ δ > 0, ∀ {E} {X Y Z X' Y' Z' : Sys Ω}, S.IsCell E → X.Over v.const v.field → Y.Over v.const v.field →
    Z.Over v.const v.field → Into v.const δ X Y → v.jetEnt E (Z * Y) ≤ v.jetEnt E Z + δ → v.IsJetSys E Z Z' → v.IsJetSys E (Z * X) X' →
      v.IsJetSys E (Z * Y) Y' → Into v.const ε Z' X' ∧ Into v.const ε X' Y' := by
  refine ⟨ε / 8, by positivity, fun {E X Y Z X' Y' Z'} e x y z i gain jz jx jy => ?_⟩
  obtain ⟨W, w, exact, there, back⟩ := JetsInto.exists_exact (δ := 3 * ε / 8) e x y z i (by linarith)
  have lo := v.jetEnt_le_mul e z w
  have hi := jetEnt_le_of_into e (z.mul w) (z.mul y) (exact.mul_left Z)
  have a : v.JetsInto E (ε / 8) Z (Z * W) :=
    .of_jetEnt e z (z.mul w) (into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) Z w) (by linarith)
  have b : v.JetsInto E (ε / 8) (Z * W) (Z * Y) := .of_jetEnt e (z.mul w) (z.mul y) (exact.mul_left Z) (by linarith)
  exact ⟨a.trans e back (z.mul w) jz jx ε (by linarith), there.trans e b (z.mul w) jx jy ε (by linarith)⟩

theorem thin_has_jets (p : 0 < ε) : ∃ δ > 0, ∀ {ψ : Profile G}, S.nhd ∈ 𝓝ˢ (tsupport ψ) → ψ ≠ 0 → ∀ᶠ β in thin G, ∀ {w T} {Y Y' Z : Sys Ω},
    S.bound * ψ.peak ≤ w → v.Has δ w β Y → T ∈ v.frames → S.Fits T β → Z.Over v.const v.field → Into v.const δ Y (v.bundle T β Z) →
      v.IsJetSys ψ Y Y' → v.Has ε w ψ Y' := by
  obtain ⟨η, h0, h1, he⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε / 20 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have sq0 : 0 < η ^ 2 := by positivity
  refine ⟨η ^ 2, sq0, fun {ψ} u n => ?_⟩
  have e : S.IsCell ψ := ⟨subset_of_mem_nhdsSet u, n⟩
  have a0 := e.pos
  obtain ⟨E, i, s, -, big⟩ := ψ.exists_outside u (mul_pos h0 a0)
  obtain ⟨d, d0, little⟩ := ψ.exists_lower_area (mul_pos h0 a0)
  have star : Tendsto Divisor.star (thin G) (thin G) := by simpa using (⊥ : Level G).tendsto_star
  filter_upwards [S.thin_isCell, star.eventually S.thin_isCell, i.margin_left, star.eventually (ψ.inside_lower d0).margin_left,
    tendsto_area_thin.eventually (gt_mem_nhds a0), v.thin_into_pad e h0] with β c c' outer inner small pad w T Y Y' Z wide has m f z free j
  have b0 := c.pos
  have y := has.over
  obtain ⟨T₀, m₀, rfl, f₀, into⟩ := has.into (2 * η ^ 2) (by linarith)
  obtain ⟨T', m', fE, f'⟩ := (v.fresh_mem.and ((v.fresh_fits s).and (v.fresh_fits c.small))).exists
  obtain ⟨Z', z', widen⟩ := v.exists_into_bundle m m' f f' c.ne_zero z sq0
  have x := v.over_pad m₀ f₀ c.ne_zero
  have fits : S.Fits T₀ ψ := ⟨f₀.mem, e.small, wide⟩
  obtain ⟨b, eq⟩ : ∃ b, β.area = b * ψ.area := ⟨_, (div_mul_cancel₀ _ a0.ne').symm⟩
  have p0 : 0 < b := pos_of_mul_pos_left (eq ▸ b0) a0.le
  have p1 : b < 1 := (mul_lt_iff_lt_one_left a0).1 (eq ▸ small)
  have hi {τ} (t0 : 0 ≤ τ) (t1 : τ ≤ b) : v.normalisedTruncatedJetCostRank ψ τ Y ≤ (1 + η) * (τ / b) + 2 * η ^ 2 := by
    grw [normalisedTruncatedJetCostRank_le_of_into e y (v.over_bundle m' f' c.ne_zero z') (free.trans widen) ⟨t0, t1.trans_lt p1⟩,
      cost_jetHull_bundle_le_area_ratio e m' fE f' c.ne_zero outer z' ⟨t0, t1.trans p1.le⟩, big, eq]
    exact le_of_eq (by field_simp; ring)
  have lo {τ} (t0 : 0 ≤ τ) (t1 : τ ≤ b) : (1 - η) * (τ / b) ≤ v.normalisedTruncatedJetCostRank ψ τ (v.pad T₀ β) := by
    grw [← cost_area_ratio_le_jetHull_pad e m₀ (fits.mono (ψ.lower_le_self d)) f₀ ⟨f₀.mem, c'.small, by simpa using f₀.wide⟩ c.ne_zero inner ⟨t0, t1.trans_lt p1⟩
      (by grw [eq, t1]), ← little, eq]
    exact le_of_eq (by field_simp)
  have s0 : 0 ≤ η * b := by positivity
  have s1 : η * b ≤ b := mul_le_of_le_one_left p0.le h1
  have main := JetsInto.cost_of_normalisedTruncatedJetRank (g := fun _ => 6 * η / b) e x y into s0 s1 p1.le intervalIntegrable_const fun τ t => by
    have k : η * η ≤ η * (τ / b) := mul_le_mul_of_nonneg_left ((le_div_iff₀ p0).2 t.1.le) h0.le
    linear_combination hi (s0.trans t.1.le) t.2.le + lo (s0.trans t.1.le) t.2.le + 4 * k
  obtain ⟨B, jB⟩ := v.exists_isJets e (v.field_K m₀ β)
  have low := hi s0 s1
  have high := (lo p0.le le_rfl).trans (normalisedTruncatedJetCostRank_le_of_into e x y into ⟨p0.le, p1⟩)
  have middle : ∫ _ in η * b..b, 6 * η / b = 6 * η - 6 * η ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp
  rw [mul_div_cancel_right₀ _ p0.ne'] at low
  rw [div_self p0.ne'] at high
  have k := (pad T₀ m₀ fits B jB).2.trans (main ⟨_, _, B, rfl, by rwa [inf_of_le_right (T₀.K_le ..)], rfl⟩ j (19 * η) (by nlinarith))
  refine ⟨?_, n, fun δ l => ⟨T₀, m₀, rfl, fits, k.mono (by linarith)⟩⟩
  have pos := k.rank_pos_iff.1 (v.over_pad m₀ fits n).3
  obtain ⟨N, A, C, rfl, jC, rfl⟩ := j
  have ⟨n, a, _⟩ := Sys.over_sys.1 y
  exact Sys.over_sys.2 ⟨n, jC.field e (v.field.inf (v.const_le n) a), by simpa using pos⟩

end SteinbergRankThree.Surface.Var
