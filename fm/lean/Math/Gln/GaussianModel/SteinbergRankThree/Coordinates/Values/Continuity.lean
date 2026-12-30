import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Value

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] {p q : Pattern K} {ε : ℝ}

namespace Pattern

def Precedes (ε : ℝ) (p q : Pattern K) : Prop := ∀ τ ∈ Icc 0 1, p.degreeAt τ ≤ q.degreeAt (τ + ε) ∧
  ∀ b, ∃ a, p.sub a ≤ q.sub b ∧ ∀ u, q.thickAt (τ + ε) b u ≤ max (p.thickAt τ a u) 0

theorem Precedes.pull (h : p.Precedes ε q) (g u) : (p.pull g u).Precedes ε (q.pull g u) := fun τ m =>
  ⟨(h τ m).1, fun b => let ⟨a, s, t⟩ := (h τ m).2 b; ⟨a, s, fun _ => t _⟩⟩

theorem Precedes.scale (h : p.Precedes ε q) (s t) : (p.scale s t).Precedes ε (q.scale s t) := fun τ m => by
  refine ⟨by simpa [Real.exp_pos] using (h τ m).1, fun b => ?_⟩
  obtain ⟨a, l, k⟩ := (h τ m).2 b
  refine ⟨a, l, fun u => ?_⟩
  have := mul_le_mul_of_nonneg_left (k u) (Real.exp_nonneg t)
  simp only [mul_max_of_nonneg _ _ (Real.exp_nonneg t), mul_zero, thickAt, ← mul_assoc] at this; exact this

theorem Precedes.map {K' : Lin} [Tensor K'] (h : p.Precedes ε q) (j : SitedFieldEmbedding K K') : (p.map j).Precedes ε (q.map j) := fun τ m =>
  ⟨(h τ m).1, fun b => let ⟨a, s, t⟩ := (h τ m).2 b; ⟨a, show j _ ≤ j _ by simpa using s, t⟩⟩

structure Near (ε : ℝ) (p q : Pattern K) : Prop where
  nonneg : 0 ≤ ε
  label : p.label = q.label
  le : p.Precedes ε q
  ge : q.Precedes ε p

theorem Near.pull (h : p.Near ε q) (g u) : (p.pull g u).Near ε (q.pull g u) := ⟨h.1, h.2, h.le.pull g u, h.ge.pull g u⟩

theorem Near.scale (h : p.Near ε q) (s t) : (p.scale s t).Near ε (q.scale s t) := ⟨h.1, h.2, h.le.scale s t, h.ge.scale s t⟩

theorem Near.map {K' : Lin} [Tensor K'] (h : p.Near ε q) (j : SitedFieldEmbedding K K') : (p.map j).Near ε (q.map j) :=
  ⟨h.1, congrArg (Label.image · j.toEmb) h.2, h.le.map j, h.ge.map j⟩

variable (p) in
theorem eventually_near (e : 0 < ε) : ∀ᶠ x : Addrˣ × Addr × ℝ × ℝ in 𝓝 (1, 0), ((p.pull x.1 x.2.1).scale x.2.2.1 x.2.2.2).Near ε p := by
  have k : ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc 0 2, Real.exp s * τ < τ + ε / 2 ∧ τ + ε / 2 < Real.exp s * (τ + ε) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => .and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
  have f (a) : IsFamily fun (x : Addrˣ × Addr × ℝ × ℝ) u => Real.exp x.2.2.2 * p.thick a (u * x.1 + x.2.1) :=
    ((p.isThickness a).family.pull continuous_fst continuous_snd.fst).mul (by fun_prop) fun _ => Real.exp_nonneg _
  filter_upwards [(continuous_snd.snd.fst.tendsto _).eventually k, (continuous_snd.snd.snd.tendsto _).eventually k,
    eventually_all.2 fun a => (f a).eventually_le (1, 0) (half_pos e)] with ⟨g, v, s, t⟩ hs ht l
  simp only [Prod.snd_zero, Prod.fst_zero, Real.exp_zero, Units.val_one, mul_one, one_mul, add_zero, le_max_iff] at hs ht l
  have d := p.degree_pos; have h := p.height_pos
  refine ⟨e.le, rfl, ?_, ?_⟩ <;> rintro τ ⟨lo, hi⟩ <;> have lo' := add_nonneg lo e.le <;>
    obtain ⟨s₁, s₂⟩ := hs (1 + τ) ⟨by linarith, by linarith⟩ <;> obtain ⟨t₁, t₂⟩ := ht τ ⟨lo, by linarith⟩ <;>
    refine ⟨by simp only [degreeAt, scale_degree, pull_degree, max_eq_left lo, max_eq_left lo']; nlinarith, fun a => ⟨a, le_rfl, fun u => ?_⟩⟩ <;>
    simp only [thickAt, Pattern.scale, Pattern.pull, max_eq_left lo, max_eq_left lo', le_max_iff]
  · exact (l a u).1.imp (fun _ => by nlinarith) fun _ => by nlinarith
  · exact (l a u).2.imp (fun _ => by nlinarith) fun _ => by nlinarith

variable [Complete K] [IsRich K]

theorem Near.dist_valueOver (h : p.Near ε q) (𝒜 : Adic σ F K) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) (ζ) :
    dist (p.valueOver 𝒜 z ζ) (q.valueOver 𝒜 z ζ) ≤ 2 * ε := by
  have k {p q : Pattern K} (l : p.Precedes ε q) {τ} (a : 0 < τ) (b : τ + ε < 1) :=
    (l τ ⟨a.le, by linarith [h.1]⟩).elim (p.stepAt_le 𝒜 hz ζ)
  simpa using p.uniform.dist_le_of_shift (p.hasIntegral 𝒜 hz ζ) (h.label ▸ q.hasIntegral 𝒜 hz ζ) (p.stepAt_mono 𝒜 hz ζ) (q.stepAt_mono 𝒜 hz ζ)
    h.1 fun τ a b => ⟨k h.le a b, k h.ge a b⟩

variable [AdicAction σ K]

theorem Near.dist_value (h : p.Near ε q) (z ζ) : dist (p.value z ζ) (q.value z ζ) ≤ 2 * ε := by
  obtain ⟨𝕜, z', ζ', e, e'⟩ := exists_columns z ζ
  rw [p.value_eq e e', q.value_eq e e']; exact h.dist_valueOver _ (indep_of_coe e) _

variable (p)

theorem eventually_dist_value (e : 0 < ε) : ∀ᶠ x : Addrˣ × Addr × ℝ × ℝ in 𝓝 (1, 0), ∀ g u s t z ζ,
    dist (((p.pull (g * x.1) (u * x.1 + x.2.1)).scale (s + x.2.2.1) (t + x.2.2.2)).value z ζ) (((p.pull g u).scale s t).value z ζ) ≤ ε := by
  filter_upwards [p.eventually_near (half_pos e)] with x h g u s t z ζ
  simpa only [pull_scale, pull_pull, scale_scale, mul_div_cancel₀ ε two_ne_zero] using ((h.pull g u).scale s t).dist_value z ζ

theorem eventually_dist_coord (e : 0 < ε) : ∀ᶠ h in 𝓝 1, ∀ g z, dist (p.coord (g * h) z) (p.coord g z) ≤ ε := by
  have c : Continuous fun h => Real.log (modulus h) := continuous_modulus.log fun h => (modulus_pos h).ne'
  have t : Tendsto (fun h => (h, (0 : Addr), -Real.log (modulus h), (0 : ℝ))) (𝓝 1) (𝓝 (1, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [t.eventually (p.eventually_near (half_pos e))] with h k g z
  rw [coord_mul]; exact (((k.pull g 0).scale _ 0).dist_value z 0).trans (by linarith)

variable {X : Type*} [TopologicalSpace X] {g : X → Addrˣ} {u : X → Addr} {s t : X → ℝ}

theorem equicontinuous_value (hg : Continuous g) (hu : Continuous u) (hs : Continuous s) (ht : Continuous t) :
    Equicontinuous fun (y : Hs × (Fin 3 → Cl)) x => ((p.pull (g x) (u x)).scale (s x) (t x)).value y.1 y.2 := fun a =>
  Metric.equicontinuousAt_iff_right.2 fun ε e => by
    have c : Tendsto (fun x => ((g a)⁻¹ * g x, u x - u a * ((g a)⁻¹ * g x).1, s x - s a, t x - t a)) (𝓝 a) (𝓝 (1, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [c.eventually (p.eventually_dist_value (half_pos e))] with x h y
    refine lt_of_le_of_lt ?_ (half_lt_self e)
    rw [dist_comm]; simpa only [mul_inv_cancel_left, add_sub_cancel] using h (g a) (u a) (s a) (t a) y.1 y.2

theorem continuous_value (hg : Continuous g) (hu : Continuous u) (hs : Continuous s) (ht : Continuous t) (z ζ) :
    Continuous fun x => ((p.pull (g x) (u x)).scale (s x) (t x)).value z ζ := (p.equicontinuous_value hg hu hs ht).continuous (z, ζ)

theorem equicontinuous_coord : Equicontinuous fun z g => p.coord g z :=
  (p.equicontinuous_value continuous_id continuous_zero (continuous_modulus.log fun h => (modulus_pos h).ne').neg continuous_zero).comp (·, 0)

theorem continuous_coord (z) : Continuous fun g => p.coord g z := p.equicontinuous_coord.continuous z

end SteinbergRankThree.Coordinates.Pattern
