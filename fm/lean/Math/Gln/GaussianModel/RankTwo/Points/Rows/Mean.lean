import Gln.GaussianModel.RankTwo.Points.Rows.LongestModule
import Gln.GaussianModel.RankTwo.Points.Line.Bezout
import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations Maass Planes Filter Topology Finset Lin.Sub Lattices MeasureTheory
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {I : Type} {l : Filter I} {p : I → ℕ} {ι : Type} [Finite ι] {A : I → G → Qbar → L.Sub ι}
  {Λ d γ R Θ k η : ℝ}

theorem IsFormula.hasLim (h : IsFormula W l p A) (B : I → G) (z : I → Qbar) : HasLim fun i => A i (B i) (z i) := let ⟨_, s, a⟩ := h.on; .of_on s fun _ => a ..

theorem IsFormula.eventually_dist (h : IsFormula W l p A) (B) (o : 0 < γ) : ∀ᶠ B' in 𝓝 B, ∀ i z, dist (A i B' z) (A i B z) < γ := by
  obtain ⟨C, h⟩ := h.holder
  have : ContinuousAt (fun B' => C * √(Lattices.move (B' * B⁻¹))) B := by fun_prop
  exact (this.eventually (gt_mem_nhds (a := γ) (by simpa))).mono fun B' k i z => lt_of_le_of_lt (by simpa using h i (B' * B⁻¹) B z) k

theorem IsFormula.continuous (h : IsFormula W l p A) (i z) : Continuous (A i · z) :=
  Metric.continuous_iff'.2 fun B _ o => (h.eventually_dist B o).mono fun _ h => h i z

theorem TiltLe.nonneg [l.NeBot] (t : TiltLe l p A Λ d) (o : 0 ≤ Λ) (q : ∀ i, 0 < p i) : 0 ≤ d := by
  obtain ⟨i, t⟩ := (t 1).exists
  obtain ⟨ζ, t, z⟩ := (t.and (eventually_gt_atTop 1)).exists
  have := Real.log_pos (Nat.one_lt_cast.2 z); have := q i
  exact nonneg_of_mul_nonneg_left ((tiltHt_nonneg (by positivity) _).trans t) (by positivity)

theorem TiltLe.uniform (t : TiltLe l p A Λ d) (h : IsFormula W l p A) (z : 0 ≤ Λ) (o : 0 < γ) {K : Set G} (c : IsCompact K) : ∀ᶠ i in l, ∀ B ∈ K,
    ∀ᶠ ζ : ℕ in atTop, tiltHt (Λ * (p i * Real.log ζ)) (A i B ζ) ≤ (d + γ) * (p i * Real.log ζ) := by
  obtain ⟨δ, o, s⟩ := exists_pos_mul_lt o Λ
  refine c.induction_on (by simp) (fun _ _ s h => h.mono fun _ h B m => h B (s m)) (fun _ _ a b => (a.and b).mono fun _ h B m => m.elim (h.1 B) (h.2 B))
    fun B _ => ⟨_, nhdsWithin_le_nhds (h.eventually_dist B o), (t B).mono fun i t B' m => t.mono fun ζ t => ?_⟩
  grw [tiltHt_le_add (by positivity) _ (A i B ζ), t, (m i ζ).le, ← s.le]; linarith

theorem TiltLe.goodLine {A : I → G → Qbar → L.Sub Unit} (t : TiltLe l p A (R ^ 2 / γ + R) d) (h : IsFormula W l p A) (r : 0 ≤ R) (o : 0 < γ) (C : ℝ) : ∃ e > 0, ∃ b : ℕ, ∀ᶠ i in l, 0 < p i →
    ∀ B, Lattices.size B ≤ C → ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale → (∀ z, On Φ.sitesᶜ (A i B z)) → ∀ ε > 0, ε * Q.scale ≤ e →
      ∀ m : ℕ, m * (ε * Q.scale) ≤ R → GoodLine Φ (A i B) ε ((d + 9 * γ) * (p i / Q.scale)) (b * p i) (p i * m) := by
  obtain ⟨s, ⟨n, rat⟩, hs⟩ := (h.rational.and (eventually_gt_atTop 0)).exists
  have small (c : ℝ) {a} (o : 0 < a) : ∀ᶠ u in 𝓝 (0 : ℝ), c * (n * √u) < a :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨u, hu, u₁, u₂, u₃⟩ := ((gt_mem_nhds one_pos).and ((small 1 one_pos).and (small (R ^ 2 / γ + 3 * R) o))).exists_gt
  obtain ⟨e, he, e₁⟩ := exists_pos_mul_lt o (n * (s / s⁻¹ / u ^ 2))
  obtain ⟨b, hb⟩ := exists_nat_ge (n * (s / s⁻¹ / u ^ 2))
  refine ⟨e ⊓ γ ⊓ u * s⁻¹, by positivity, b, ?_⟩
  filter_upwards [rat, t.uniform h (by positivity) o (isCompact_size_le C)] with i rat t hp B c Q _ Φ σ off ε hε thin m mass
  obtain ⟨⟨t₁, t₂⟩, t₃⟩ := by simpa only [le_inf_iff] using thin
  obtain ⟨T, card, reg⟩ := (rat B).exists_regular hu u₁.le
  have hn := (rat B).nonneg
  refine ⟨T, by rify; grw [card, ← hb]; exact le_of_eq (by ring), fun κ _ S U cs sub dis => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P, P * Q.scale = p i := ⟨_, div_mul_cancel₀ _ σ.ne'⟩
  have P₁ : 1 ≤ P * Q.scale := hP ▸ Nat.one_le_cast.2 hp
  have P₀ : 0 < P := by nlinarith
  have ms : #S * ε ≤ R * P := by grw [cs, ← mass, Nat.cast_mul, ← hP]; linarith
  have mu : #U * ε ≤ R * P := by grw [sub, ms]
  have ρ : 0 ≤ Line.limitRk (A i B) := ge_of_tendsto' (rat B).tendsto fun _ => rk_nonneg _
  refine ((rat B).bezout Φ κ (x := γ * P) (Λ := (R ^ 2 / γ + R) * P) (d := (d + γ) * P) (M := R * P) σ (Class.top _) off (fun _ => le_top)
    ⟨Set.injOn_id _, hε, fun _ _ => hε.le, fun _ _ => le_rfl⟩ (by simpa) u₁.le t₃ (by positivity) (by positivity) (le_of_eq (by field_simp))
    ((t B c).mono fun ζ t => by simpa only [← hP, mul_assoc] using t).frequently).trans ?_
  grw [← card_nsmul_le_sum U _ (1 - Line.limitRk (A i B) - n * √u) fun z m => by linarith [(abs_le.1 (reg z (disjoint_left.1 dis m)).2).2]]
  have a₁ : n * (s / s⁻¹ / u ^ 2) * (ε * Q.scale) * P ≤ γ * P := by grw [t₁, e₁.le]
  have a₂ : (γ * P + 2 * ε) * (1 - Line.limitRk (A i B) + n * √u) ≤ (γ * P + 2 * ε) * 2 := by gcongr; linarith
  have a₃ : ε ≤ γ * P := by nlinarith
  rw [← hP, mul_div_cancel_right₀ _ σ.ne', nsmul_eq_mul, show rk (⊤ : L.Sub Unit) = 1 by simp]
  linear_combination a₁ + a₂ + 4 * a₃ + P * u₃.le + 2 * (n * √u) * mu

def edgeMean (p : RayPrime) (f : Lattices.Lat × Lattices.Lat → ℝ) : ℝ := (∫ Λ, ∑ j, f (Λ, neighbourLattice₂ p Λ j)) / (p.1 + 1)

theorem exists_edgeMean_le (o : 0 < γ) : ∃ C, ∀ {p : RayPrime} {f : _ → ℝ} {a b : ℝ}, 0 ≤ a → 0 ≤ b → (∀ x, f x ∈ Set.Icc 0 b) →
    (∀ Λ, altitude Λ ≤ C → ∑ j, f (Λ, neighbourLattice₂ p Λ j) ≤ a * p) → edgeMean p f ≤ a + γ * b := by
  obtain ⟨c, -, h⟩ := volume_altitude
  obtain ⟨C, z, k⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_pow_atTop two_ne_zero).const_div_atTop c).eventually_le_const o)).exists
  refine ⟨C, fun {p f a b} ha hb m l => (div_le_iff₀ (by positivity)).2 ?_⟩
  have s : MeasurableSet {Λ | C ≤ altitude Λ} := measurableSet_le measurable_const measurable_altitude
  have i := (integrable_const (μ := volume) ((p.1 + 1) * b)).indicator s
  refine (integral_mono_of_nonneg (.of_forall fun _ => sum_nonneg fun _ _ => (m _).1) ((integrable_const (a * p)).add i) (.of_forall fun Λ => ?_)).trans ?_
  · obtain u | u := le_or_gt C (altitude Λ)
    · exact le_add_of_nonneg_of_le (by positivity) ((sum_le_card_nsmul _ _ _ fun _ _ => (m _).2).trans (by simp [u]))
    · simpa [u.not_ge] using l Λ u.le
  rw [integral_add' (integrable_const _) i, integral_indicator_const _ s, smul_eq_mul]
  grw [h C z, k]; simp; linarith

variable [Sheaves L] [Places L]

variable (W) in
theorem price_exists_exc_red_bezout_bound (t : Tendsto p l atTop) (hΘ : 0 < Θ) (M : ℝ) (hk : 0 ≤ k) (hη : 0 < η) : ∃ Λ > 0, ∀ {A : I → G → Qbar → L.Sub Unit} {d}, 0 ≤ d →
    IsFormula W l p A → TiltLe l p A Λ d → ∃ e > 0, ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale → (∀ i B z, On Φ.sitesᶜ (A i B z)) →
    ∀ ε > 0, ε * Q.scale ≤ e → ∀ n : ℕ, n * (ε * Q.scale) ≤ M → ∀ᶠ i in l, ∀ D : Depth W, D.p = p i → ∀ Y Z, On Φ.sitesᶜ Y → On Φ.sitesᶜ Z →
      (D.scalar Φ (k * D.Θ / Q.scale)).image Y ≤ Z → ∃ φ, D.IsBound Φ (A i) Y Z ε (ε + Θ / Q.scale) n φ ∧
      (edgeMean D.p fun x => slopes D.p fun j => (Q.scale * φ x - Θ * exc Y (Z ⊔ D.red (A i (basis x.1) (gaussRoot D.p ^ j))))⁺) ≤ k * d + η := by
  obtain ⟨γ, o, small⟩ := exists_pos_mul_lt hη (9 * k + Θ + 4)
  obtain ⟨C, mean⟩ := exists_edgeMean_le o
  refine ⟨(|M| + Θ + 2) ^ 2 / γ + (|M| + Θ + 2), by positivity, fun {A d} hd h tilt => ?_⟩
  obtain ⟨e, he, b, good⟩ := tilt.goodLine h (by positivity) o C
  refine ⟨e ⊓ γ ⊓ 1, by positivity, fun {Q} _ Φ σ off ε hε thin n mass => ?_⟩
  obtain ⟨⟨t₁, t₂⟩, t₃⟩ := by simpa only [le_inf_iff] using thin
  obtain ⟨q, q₁, q₂⟩ : ∃ q : ℕ, ε + Θ / Q.scale ≤ q * ε ∧ q * ε ≤ Θ / Q.scale + 2 * ε :=
    ⟨⌈(ε + Θ / Q.scale) / ε⌉₊, (div_le_iff₀ hε).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; linarith⟩
  have cancel (x) := div_mul_cancel₀ x σ.ne'
  have short : Q.scale * (ε + Θ / Q.scale) ≤ Θ + 1 := by linarith [cancel Θ]
  filter_upwards [good, ((tendsto_natCast_atTop_atTop.comp t).const_mul_atTop o).eventually_ge_atTop ((Θ + 1) * (1 + (b + q)))] with i good big D hp Y Z y z kill
  have pos := D.pos
  obtain ⟨φ, bound, sum⟩ := D.exists_error (n := n) (b := b * D.p) (E := (d + 9 * γ) * ((D.p : ℕ) / Q.scale)) (off i) y z hε.le (by positivity)
    (h.continuous i) q₁ q₂ (by positivity) (by positivity) (by positivity) kill (by positivity)
  simp only [← hp, Function.comp] at good big
  refine ⟨φ, bound, (mean (a := k * (d + 9 * γ) + 3 * γ) (b := Θ + 1) (by positivity) (by positivity) (fun x => ?_) fun Λ c => ?_).trans (by linarith)⟩
  · refine Weight.mem_Icc _ fun j => ⟨posPart_nonneg _, sup_le ((sub_le_self _ ?_).trans ?_) ?_⟩
    exacts [mul_nonneg hΘ.le (exc_nonneg ..), by grw [(bound.mem x).2, short], by positivity]
  have sum := mul_le_mul_of_nonneg_left (sum Λ (good D.p.2.pos _ c Φ σ (off i _) ε hε t₁ (n + q) (by
    push_cast; linear_combination mass + Q.scale * q₂ + cancel Θ + 2 * t₃ + le_abs_self M))) σ.le
  simp only [mul_sum, ← Weight.const_mul, posPart_def, mul_max_of_nonneg _ _ σ.le, mul_zero, mul_sub, ← mul_assoc Q.scale (Θ / _), mul_div_cancel₀ _ σ.ne',
    cancel, mul_div_cancel_right₀ _ pos.ne'] at sum
  have few : ((b * D.p + D.p * q : ℕ) : ℝ) / (D.p.1 ^ D.p.1 : ℕ) * (D.p : ℕ) ≤ b + q := by
    have := D.p.2.pos
    grw [← Nat.pow_le_pow_right D.p.2.pos D.p.2.two_le]; push_cast; field_simp; rfl
  exact sum.trans (by linear_combination big + short + mul_le_mul few short (by positivity) (by positivity) + 2 * (D.p : ℕ) * t₂ +
    k * (d + 9 * γ) * cancel (D.p : ℕ))

end RankTwoForms.Points.Rows
