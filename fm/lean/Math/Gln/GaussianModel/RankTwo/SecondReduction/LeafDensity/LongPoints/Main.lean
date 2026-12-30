import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.Excess
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.ApproximateConstancy
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.Jets

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology MeasureTheory ProbabilityTheory
open GaussianFoundations.Motives (Qbar)

theorem integral_le_of_leaves {φ : G → ℝ} {c R : ℝ} (r : 0 < R) (i : Integrable φ (boxLaw 0 R 1))
    (h : ∀ g, ∃ ψ : Adele → ℝ, Continuous ψ ∧ (∀ θ, φ (g * slide θ) ≤ ψ θ) ∧ ∫ θ in Adele.cell 1, ψ θ ≤ c) : ∫ g, φ g ∂boxLaw 0 R 1 ≤ c := by
  rw [boxLaw_eq, cond_cell_one] at i ⊢
  have := isProbability_markBall (c := 0) r
  have j := i.comp_measurable measurable_horo
  rw [integral_map measurable_horo.aemeasurable i.1, integral_prod _ (by exact j)]
  refine (integral_mono_ae j.integral_prod_left (integrable_const c) (j.prod_right_ae.mono fun y i => ?_)).trans (by simp)
  obtain ⟨ψ, k, l, h⟩ := h (horo y 0)
  exact (integral_mono i k.onCell fun θ => by simpa [← horo_add] using l θ).trans h

theorem integral_le_of_most {φ : G → ℝ} {a c n R : ℝ} {B : Set G} (r : 0 < R) (m : MeasurableSet B) (p : 0 ≤ a) (i : Integrable φ (boxLaw 0 R 1)) (top : ∀ g, φ g ≤ n)
    (h : ∀ g, ∃ ψ : Adele → ℝ, Continuous ψ ∧ (∀ θ, 0 ≤ ψ θ) ∧ (∀ θ, g * slide θ ∉ B → φ (g * slide θ) ≤ a + 2 * ψ θ) ∧ ∫ θ in Adele.cell 1, ψ θ ≤ c) :
    ∫ g, φ g ∂boxLaw 0 R 1 ≤ a + 2 * c + (boxLaw 0 R 1).real B * n := by
  have := isProbability_box (c := 0) r one_pos
  have j := (integrable_const (μ := boxLaw 0 R 1) n).indicator m
  rw [← sub_le_iff_le_add, ← smul_eq_mul, ← integral_indicator_const _ m, ← integral_sub' i j]
  refine integral_le_of_leaves r (i.sub j) fun g => ?_
  obtain ⟨ψ, k, z, l, h⟩ := h g
  refine ⟨fun θ => a + 2 * ψ θ, by fun_prop, fun θ => ?_, ?_⟩
  · by_cases b : g * slide θ ∈ B <;> simp [b, l]; linarith [z θ, top (g * slide θ)]
  · rw [integral_add (integrable_const _) (k.const_mul 2).onCell, integral_const_mul]; simpa

variable {τ τ' : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} [F.Principal] {Q : Square Θ} [Q.Crossings] [Q.Taylor]
  [Q.Reciprocity] {Y : Coordinate W} [Q.HasMembers Y] {Z : Width τ'} {P : (τ' → Qbar) → Prop} [PolyClosed P] [Z.Linear] {𝒜 : Orbits.Ordinary Z P F.K}
  {x : Orbits.Row ℕ 𝒜} {m : Member} {b c η : ℝ}

theorem exists_markedPointValue_bound (u : F.HasUnit Q c) {D : ℕ →₀ ℝ} (z : 0 ≤ D) (n : ℕ) (e : 0 < η) : ∃ θ, ∃ ξ > 0, ∀ g m a, m.scale 0 ≤ m.scale 1 → θ ≤ ξ * m.scale 1 →
    Y.ex (m.mirror.problem ⟨g, 1, 1, 0⟩) ≤ ξ → letI A k := F.value Y.toRules (F.fixed g k) m; x.HasJets A (1 / 2) →
      dist (x.jets (Fin n) A n) ((ValuedField.red (markedPointValue F Y.toRules g m)).pow (Fin n)) ≤ (n + 1) * η + 2 * dist (x.window (Fin n) A D a n) (x.jets (Fin n) A n) := by
  obtain ⟨θ, p, ω, o, J⟩ := x.exists_steady (κ := Fin n) z e
  obtain ⟨ξ, q, H⟩ := exists_steady u Y p (lt_min o e)
  refine ⟨θ, ξ, q, fun g m a l d k j => ?_⟩
  obtain ⟨H, H'⟩ := H g m l d k
  have r : 1 - rk (F.value Y.toRules (F.fixed g 0) m) = 1 / 2 := by rw [Far.value, F.rk_member, sub_half]
  have J := J _ _ a (j.on 0) (r ▸ j) fun k => (H 0 k).trans (min_le_left ..)
  rw [Nat.card_fin] at J
  refine (dist_triangle ..).trans ((add_le_add_left J _).trans ?_)
  grw [dist_pow, H', min_le_right, Nat.card_fin]; linarith

theorem eventually_integral_boxLaw_le_of_circles (u : F.HasUnit Q c)
    (h : x.Circles (fun (y : {s : Leg // (1 : ℝ) ≤ s} × G) θ k => F.value Y.toRules (F.fixed (y.2 * slide θ) k) (m * .ofLegs 1 y.1)) (fun _ => 1 / 2) b) (n : ℕ) (e : 0 < η) :
    ∀ᶠ s in atTop.comap Leg.toReal, ∀ᶠ R in atTop, ∫ g, dist (x.jets (Fin n) (fun k => F.value Y.toRules (F.fixed g k) (m * .ofLegs 1 s)) n)
      ((ValuedField.red (markedPointValue F Y.toRules g (m * .ofLegs 1 s))).pow (Fin n)) ∂boxLaw 0 R 1 ≤ η := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (2 * n + 17)
  obtain ⟨a, rate, a₀, big⟩ := ((((tendsto_id.const_div_atTop (n : ℝ)).mul_const (b + 2)).eventually_le_const (u := δ) (by simpa)).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop (n : ℝ)))).exists
  have := Orbits.fine_neBot (α := ℕ) (add_pos a₀ a₀).le
  obtain ⟨D, z, w⟩ := (Orbits.eventually_fine.2 ((h.uniform (a + a)).mono fun _ h D t k =>
    And.intro t.nonneg (h D t k.le (κ := Fin n) n.cast_nonneg (by simp) a₀ big le_rfl k.ge))).exists
  obtain ⟨θ, ξ, q, H⟩ := exists_markedPointValue_bound (Y := Y) (x := x) u z n d
  have t := (tendsto_comap (f := Leg.toReal)).const_mul_atTop (m.pos 1)
  filter_upwards [tendsto_comap.eventually_ge_atTop 1, t.eventually_ge_atTop (m.scale 0), (t.const_mul_atTop q).eventually_ge_atTop θ, eventually_lattices Y m.mirror q d]
    with s s₁ s₂ s₃ ⟨T, A, mA, v, bad⟩
  filter_upwards [eventually_gt_atTop 0, ((tendsto_lattice 1 mA).add (tendsto_mark one_pos T)).eventually_le_const (u := δ) (by simpa)] with R r v
  have mB : MeasurableSet ((↑) ⁻¹' A ∪ {g | markLen (mark g) < T}) := (measurable_mk mA).union (measurableSet_lt (by fun_prop) measurable_const)
  refine not_lt.1 fun k => k.not_ge <| (integral_le_of_most (a := (n + 1) * δ) (c := 8 * δ) r mB (by positivity) (.of_integral_ne_zero (e.trans k).ne')
    (fun _ => dist_le_card ..) fun g => ?_).trans ?_
  · have C := h.circle (⟨s, s₁⟩, g)
    have w := (w (⟨s, s₁⟩, g) 0).trans (mul_le_mul_of_nonneg_left rate (by norm_num))
    simp only [zero_add] at w
    refine ⟨_, (C.continuous_window (κ := Fin n) z a n).dist (C.continuous_jets n.cast_nonneg (by simp)), fun _ => dist_nonneg, fun t k => ?_, w⟩
    exact H (g * slide t) (m * Member.ofLegs 1 s) a (by simpa using s₂) (by simpa using s₃)
      (by simpa [Member.problem] using not_lt.1 (mt (bad (g * slide t)) k)) (C.hasJets t)
  · simp only [mul_one] at v
    grw [measureReal_union_le, Set.preimage, v, Nat.card_fin]; linarith only [l]

end RankTwoForms.Integers.Dense
