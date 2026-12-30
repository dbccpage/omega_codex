import Gln.GaussianModel.TensorProducts.Hodge.Tube

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.Limit Real Filter Theory

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q Q₀ B₀ B₁ M T e t : ι → ℝ} {n : ℕ} [NeZero n] {c : P → Chain n} {D₀ D₁ D₂ : Datum P ι}

structure IsPair (R : ι → ℝ) (c : P → Chain n) (M e Q : ι → ℝ) (D₁ D₂ : Datum P ι) : Prop where
  first : IsDatum R c M D₁
  second : IsDatum R c Q D₂
  le (i) : M i ≤ Q i
  width : Width R e
  lower (i) : (e i)⁻¹ * (D₁.K i + D₂.K i) + M i ≤ D₁.mass n i + D₂.mass n i
  upper (i) : M i * (D₁.mass n i + D₂.mass n i + 1) ≤ D₁.K i + D₂.K i

theorem IsDatum.eventually_x_le_of_isDatum (h : IsDatum R c M D₁) : ∀ᶠ Q in GaussianTensorProducts.wide R, ∀ {D₂}, IsDatum R c Q D₂ → ∀ i p, (c p).z = 0 → D₁.x i p ≤ D₂.x i p :=
  let ⟨_, b, one, k⟩ := h.stop.clean
  (wide_ge b).mono fun _ l _ d i p z => ((k i p z).mono (inv_anti₀ (one_pos.trans_le (one i)) (l i)) le_rfl).le (d.stop.dirty i p z)

theorem exists_pair (h : IsChains c) (b : Bounded R M) (one : ∀ i, 1 ≤ M i) : ∃ e, Width R e ∧ ∀ᶠ Q in wide R, ∃ D₁ D₂, IsPair R c M e Q D₁ D₂ ∧
    ∀ i p, (c p).z = 0 → D₁.x i p ≤ D₂.x i p := by
  obtain ⟨D, d⟩ := exists_datum h b one
  have m : Width R (D.mass n) := ⟨d.mass_pos, d.bounded_mass, by simpa [Datum.mass] using (d.width.inv.pow n).mul d.height.inv⟩
  have bK := d.bK; have bi := m.inv; have bm := m.bounded
  have w : Width R fun i => 2 * (D.K i * (D.mass n i)⁻¹ + 2 * M i + 1) := .of_one_le (by bounded) fun i => by
    linarith [mul_nonneg (d.nonneg i) (m.symm.pos i).le, one i]
  refine ⟨_, w, ?_⟩
  filter_upwards [d.eventually_x_le_of_isDatum, wide_ge b, wide_bounded] with Q later le bQ
  obtain ⟨D₂, k⟩ := exists_datum h bQ fun i => (one i).trans (le i)
  have := k.bK; have := k.bounded_mass
  obtain ⟨Λ, bΛ, l1, l⟩ := exists_wide (wide_ge (R := R) (K := fun i => (D₂.K i + D₂.mass n i + 2 * M i) * (D.mass n i)⁻¹) (by bounded))
  replace l (i) := (mul_inv_le_iff₀ (m.pos i)).1 (l i)
  have mass (i b) : (D.scale Λ b).mass n i = Λ i * D.mass n i := mul_assoc ..
  refine ⟨_, D₂, ⟨d.scale (b := fun i => 2 * M i * (Λ i * D.mass n i)) bΛ (by bounded) l1 fun i => ?_, k, le, w, fun i => ?_, fun i => ?_⟩, later k⟩
  · have := one i; have := l1 i; have := m.pos i; positivity
  · have : (2 * (D.K i * (D.mass n i)⁻¹ + 2 * M i + 1))⁻¹ * (Λ i * D.K i + 2 * M i * (Λ i * D.mass n i) + D₂.K i) ≤ Λ i * D.mass n i / 2 := by
      rw [inv_mul_le_iff₀ (w.pos i)]
      linear_combination l i + (k.mass_pos i).le + 2 * one i - Λ i * D.K i * mul_inv_cancel₀ (m.pos i).ne'
    rw [mass, Datum.scale_K]; linarith [l i, k.mass_pos i, k.nonneg i]
  rw [mass, Datum.scale_K]
  have : D₂.mass n i + 1 ≤ Λ i * D.mass n i := by linarith [l i, k.nonneg i, one i]
  nlinarith [one i, k.nonneg i, d.nonneg i, l1 i]

protected theorem IsPair.flow (h : IsPair R c (fun i => T i * M i) e (fun i => T i * Q i) D₁ D₂) (k : ∀ t p, c (flow t p) = dilation n t • c p)
    (b : Bounded R T) (l : ∀ i, exp |t i| ≤ T i) (one : ∀ i, 1 ≤ M i) : IsPair R c M (fun i => T i * e i) Q (D₁.flow c t) (D₂.flow c t) := by
  have t1 (i) : 1 ≤ T i := le_trans (by simp) (l i)
  have w := Width.of_one_le b t1
  have bt : Bounded R fun i => exp |t i| := b.of_nonneg (fun _ => (exp_pos _).le) l
  have le (i) := le_of_mul_le_mul_left (h.le i) (w.pos i)
  refine ⟨h.first.flow k bt one fun i => by have := one i; grw [l], h.second.flow k bt (fun i => (one i).trans (le i)) fun i => by
    have := (one i).trans (le i); grw [l], le, w.mul h.width, fun i => ?_, fun i => ?_⟩
  all_goals
    have := h.first.mass_pos i; have := h.second.mass_pos i; have := one i
    rw [mass_flow, mass_flow, ← mul_add, Datum.flow_K, Datum.flow_K]
  · have : (T i)⁻¹ ≤ exp (-t i) := exp_neg _ ▸ inv_anti₀ (exp_pos _) ((exp_le_exp.2 (le_abs_self _)).trans (l i))
    grw [← this, le_inv_mul_iff₀ (w.pos i), ← h.lower, mul_add, mul_inv, mul_assoc, mul_inv_cancel_left₀ (w.pos i).ne']
  grw [← h.upper, neg_le_abs, l]; nlinarith [t1 i]

theorem IsPair.le_ratio (h : IsPair R c M e Q D₁ D₂) (i) : M i ≤ e i := by
  have a := (inv_mul_le_iff₀ (h.width.pos i)).1 ((le_add_of_nonneg_right (h.first.level.pos i).le).trans (h.lower i))
  nlinarith [h.upper i, h.first.mass_pos i, h.second.mass_pos i, h.first.one i]

theorem IsDatum.exists_weights (d : IsDatum R c Q₀ D₀) : ∀ᶠ M in GaussianTensorProducts.wide R, ∀ {e Q D₁ D₂}, IsPair R c M e Q D₁ D₂ → ∃ a b : ι → ℝ, Bounded R a ∧ Bounded R b ∧
    ∀ i, 0 ≤ a i ∧ D₀.K i * exp π ≤ b i ∧ a i + b i = D₁.K i + D₂.K i - D₀.K i ∧
      a i * (e i)⁻¹ ^ n + b i * (Q₀ i)⁻¹ ^ n = D₁.mass n i + D₂.mass n i - D₀.mass n i := by
  have := d.bK; have := d.bounded_mass; have := d.level.bounded
  filter_upwards [wide_ge (K := fun i => D₀.mass n i + D₀.K i * exp π) (by bounded), wide_ge d.bK, wide_ge (K := fun i => 2 * Q₀ i ^ n) (by bounded)]
    with M l₁ l₂ l₃ e Q D₁ D₂ h
  have := h.first.bK; have := h.first.bounded_mass; have := h.second.bK; have := h.second.bounded_mass; have := h.width.inv
  have small (i) : (e i)⁻¹ ^ n ≤ (e i)⁻¹ := pow_le_of_le_one (h.width.symm.pos i).le (inv_le_one_of_one_le₀ ((h.first.one i).trans (h.le_ratio i))) (NeZero.ne n)
  have large (i) : 2 * (M i)⁻¹ ≤ (Q₀ i)⁻¹ ^ n := by have := d.level.pos i; grw [← l₃, mul_inv, inv_pow]; simp
  have gap (i) : (M i)⁻¹ ≤ (Q₀ i)⁻¹ ^ n - (e i)⁻¹ ^ n := by linarith [small i, large i, inv_anti₀ (h.first.level.pos i) (h.le_ratio i)]
  have pos (i) := (h.first.level.symm.pos i).trans_le (gap i)
  have : Bounded R fun i => ((Q₀ i)⁻¹ ^ n - (e i)⁻¹ ^ n)⁻¹ :=
    h.first.level.bounded.of_nonneg (fun i => (inv_pos.2 (pos i)).le) fun i => inv_le_of_inv_le₀ (h.first.level.pos i) (gap i)
  obtain ⟨b, bb, eq⟩ : ∃ b : ι → ℝ, Bounded R b ∧ ∀ i, b i * ((Q₀ i)⁻¹ ^ n - (e i)⁻¹ ^ n) =
      D₁.mass n i + D₂.mass n i - D₀.mass n i - (e i)⁻¹ ^ n * (D₁.K i + D₂.K i - D₀.K i) := by
    refine ⟨_, ?_, fun i => div_mul_cancel₀ _ (pos i).ne'⟩; bounded
  refine ⟨fun i => D₁.K i + D₂.K i - D₀.K i - b i, b, by bounded, bb, fun i => ⟨sub_nonneg.2 ?_, ?_, by ring, by linarith [eq i]⟩⟩ <;>
    refine le_of_mul_le_mul_right ?_ (pos i)
  · have a : M i * (D₁.mass n i + D₂.mass n i) ≤ D₁.K i + D₂.K i - D₀.K i := by linarith [h.upper i, l₂ i]
    have := h.first.mass_pos i; have := h.second.mass_pos i; have p := h.first.level.pos i
    have := mul_le_mul (large i) a (by positivity) (pow_pos (d.level.symm.pos i) n).le
    rw [mul_assoc, inv_mul_cancel_left₀ p.ne'] at this
    linarith [eq i, d.mass_pos i]
  have p := pow_pos (h.width.symm.pos i) n
  refine (mul_le_of_le_one_right (mul_nonneg (d.nonneg i) (exp_pos _).le)
    ((sub_le_self _ p.le).trans (pow_le_one₀ (d.level.symm.pos i).le (inv_le_one_of_one_le₀ (d.one i))))).trans ?_
  linarith [eq i, l₁ i, h.lower i, mul_nonneg p.le (d.nonneg i), mul_le_mul_of_nonneg_right (small i) (add_nonneg (h.first.nonneg i) (h.second.nonneg i))]

theorem IsDatum.excess (d : IsDatum R c Q₀ D₀) (cl₀ : Clears n R B₀ Q₀) (b₁ : Bounded R B₁) : ∀ᶠ M in GaussianTensorProducts.wide R, ∀ {e Q D₁ D₂}, IsPair R c M e Q D₁ D₂ →
    ∃ (F : ι → P → ℝ) (C : ι → ℝ), (∀ i, F i ∈ units P) ∧ BoundedSize R F ∧ Bounded R C ∧
      (∀ {𝒯 : Theory R P}, LiesInTubes 𝒯 c B₁ → ∃ v, Upright 𝒯 v ∧ ∀ i, ∀ p ∈ 𝒯.good i, v i p ≤ D₁.value c i p + D₂.value c i p - D₀.value c i p - F i p) ∧
      ∀ {𝒯 : Theory R P}, LiesInTubes 𝒯 c B₀ → ∃ v, Upright 𝒯 v ∧ ∀ i, ∀ p ∈ 𝒯.good i, D₁.value c i p + D₂.value c i p - D₀.value c i p - F i p ≤
        C i * (after (c p) (D₂.x i p) (e i)⁻¹ - after (c p) (D₂.x i p) (M i)) + v i p := by
  filter_upwards [d.exists_weights, wide_clears n b₁, wide_ge d.bW] with M weights cl₁ wide e Q D₁ D₂ h
  obtain ⟨a, b, ba, bb, k⟩ := weights h
  have d₁ := h.first
  have d₂ := h.second.mono d₁.one h.le
  have cM := (cl₀.mono d.wide).mono wide
  have := h.width.inv; have := d.level.inv
  have key (i p) : D₁.value c i p + D₂.value c i p - D₀.value c i p -
      (D₁.unit c i p + D₂.unit c i p - D₀.unit c i p - a i * (c p).G (bell n (e i)⁻¹) - b i * (c p).G (bell n (Q₀ i)⁻¹)) =
      D₁.error c D₂.x M i p + D₂.error c D₂.x M i p - D₀.error c D₂.x M i p + a i * early (c p) (D₂.x i p) (e i)⁻¹ + b i * early (c p) (D₂.x i p) (Q₀ i)⁻¹ +
        a i * (e i)⁻¹ ^ n * (after (c p) (D₂.x i p) (e i)⁻¹ - after (c p) (D₂.x i p) (M i)) +
        b i * (Q₀ i)⁻¹ ^ n * (after (c p) (D₂.x i p) (Q₀ i)⁻¹ - after (c p) (D₂.x i p) (M i)) := by
    rw [G_bell (h.width.symm.pos i) (D₂.x i p), G_bell (d.level.symm.pos i) (D₂.x i p)]; unfold Datum.error
    linear_combination D₂.x i p * (k i).2.2.1 + after (c p) (D₂.x i p) (M i) * (k i).2.2.2
  have za (i) := mul_nonneg (k i).1 (pow_pos (h.width.symm.pos i) n).le
  have zb (i) := mul_nonneg ((mul_nonneg (d.nonneg i) (exp_pos _).le).trans (k i).2.1) (pow_pos (d.level.symm.pos i) n).le
  have l₁ (i) := inv_anti₀ (d.level.pos i) ((d.wide i).trans ((wide i).trans (h.le_ratio i)))
  have l₂ (i) := (inv_le_one_of_one_le₀ (d.one i)).trans (d₁.one i)
  obtain ⟨K, -, one, tidy⟩ := d₂.stop.clean
  have pos (i) := inv_pos.2 (one_pos.trans_le (one i))
  refine ⟨_, fun i => a i * (e i)⁻¹ ^ n + b i * (Q₀ i)⁻¹ ^ n, fun i => ?_, (((d₁.unit_size.add d₂.unit_size).sub d.unit_size).sub
    ((h.width.symm.size d.stop.chains).mul ba)).sub ((d.level.symm.size d.stop.chains).mul bb), by bounded, fun t => ?_, fun t => ?_⟩
  · exact sub_mem (sub_mem (sub_mem (add_mem (d₁.unit_mem i) (d₂.unit_mem i)) (d.unit_mem i)) (Submodule.smul_mem _ (a i) (d.stop.chains.unit i _)))
      (Submodule.smul_mem _ (b i) (d.stop.chains.unit i _))
  · have y := t.round d₂ cl₁
    obtain ⟨v, up, le⟩ := d.error_le t.obeying y wide
    refine ⟨_, ((t.error d₁ cl₁ y d₁.level cl₁ d₁.wide).add (t.error d₂ cl₁ y d₁.level cl₁ d₂.wide)).sub up, fun i p m => ?_⟩
    have s : Tidy _ _ _ := tidy i p (t.z m)
    linarith [key i p, le i p m, mul_nonneg (k i).1 (s.early_nonneg (t.z m) (h.width.symm.pos i)),
      mul_le_mul_of_nonneg_right (k i).2.1 (s.early_nonneg (t.z m) (d.level.symm.pos i)),
      mul_le_mul_of_nonneg_left (s.after_anti (t.z m) (pos i) (h.width.symm.pos i) ((l₁ i).trans (l₂ i))) (za i),
      mul_le_mul_of_nonneg_left (s.after_anti (t.z m) (pos i) (d.level.symm.pos i) (l₂ i)) (zb i)]
  have y := t.round d₂ cM
  have cW := cl₀.mono d.wide
  have e₀ : Upright _ (D₀.error c D₂.x M) := ((t.error d cl₀ y d.width cW fun _ => le_rfl).add (((t.wide d₂ cM y d₁.level cM d₂.wide).sub
    (t.wide d₂ cM y d.width cW fun i => (wide i).trans (d₂.wide i))).const_mul d.bounded_mass)).of_eq fun _ _ _ => by unfold Datum.error; ring
  refine ⟨_, ((((t.error d₁ cM y d₁.level cM d₁.wide).add (t.error d₂ cM y d₁.level cM d₂.wide)).sub e₀).add
    ((t.narrow d₂ cM y h.width (cM.mono h.le_ratio)).const_mul ba)).add ((t.narrow d₂ cM y d.level cl₀).const_mul bb), fun i p m => ?_⟩
  linarith [key i p, mul_le_mul_of_nonneg_left (Tidy.after_anti (tidy i p (t.z m)) (t.z m) (pos i) (h.width.symm.pos i) (l₁ i)) (zb i)]

end GaussianTensorProducts.Hodge
