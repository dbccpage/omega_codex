import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.CongruentPairs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.FiniteOrderAngles
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.NearlyConstantJets
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.ApproximateConstancy
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

noncomputable section
namespace RankTwoForms.Integers.Orbits.Apart
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology RankTwoForms.Integers.Dense MeasureTheory
open ValuedField hiding move red

theorem exists_arc {U : Set Adele} (u : U ∈ 𝓝 0) : ∃ δ > 0, ∀ {f : Adele → ℝ} {e : ℝ} {a : FldInt}, Continuous f → 0 ≤ f → a ≠ 0 →
    ∫ θ in Adele.cell 1, f θ < δ * e → ∃ θ, f θ ≤ e ∧ ∃ t ∈ U, (t : Angle) = a • (θ : Angle) := by
  obtain ⟨V, sub, o, m⟩ := mem_nhds_iff.1 u
  replace o := Angle.isOpenQuotientMap_coe.isOpenMap _ o
  refine ⟨_, ENNReal.toReal_pos (o.measure_ne_zero volume ⟨_, _, m, rfl⟩) (measure_ne_top _ _), fun {f e a} c z n h => ?_⟩
  have k := (Angle.preserving_smul n).comp Angle.preserving_coe
  by_contra no
  have := (setIntegral_ge_of_const_le (μ := volume.restrict (Adele.cell 1)) (c := e) (k.measurable o.measurableSet) (measure_ne_top _ _)
    (fun θ ⟨t, m, e⟩ => le_of_not_ge fun l => no ⟨θ, l, t, sub m, e⟩) (Integrable.integrableOn c.onCell)).trans (setIntegral_le_integral c.onCell (.of_forall z))
  rw [k.measureReal_preimage o.nullMeasurableSet] at this
  exact h.not_ge this

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ξ ε c : ℝ} {φ : Adele} {y : Fld}

theorem Differs.exists_arcs {Y : Rules W} (n : Angle.frac y = φ) : Differs Y (slide φ) → ∃ c > 0, ∀ ξ > 0, ∃ δ > 0, ∀ r₀ : ℝ, ∃ r : Leg, r₀ ≤ r ∧ ∃ (w : Leg) (g : G),
    ∀ (f : Adele → ℝ) e, Continuous f → 0 ≤ f → ∫ θ in Adele.cell 1, f θ < δ * e →
      ∃ θ, f θ ≤ e ∧ Pair Y ξ c ⟨g * slide θ, w * r, w * 1, 0⟩ ⟨g * slide φ * slide θ, w * r, w * 1, 0⟩ := fun ⟨c, p, h⟩ => by
  refine ⟨_, half_pos p, fun ξ x => ?_⟩
  obtain ⟨ξ', x, up⟩ := exists_up Y x (half_pos p)
  obtain ⟨B, s, w, l, h⟩ := h ξ' x
  have near (B : G) := (Continuous.tendsto' (f := fun t : Adele => B * slide t) (by fun_prop) 0 B (by simp)).eventually (eventually_near s w (half_pos x) B)
  obtain ⟨δ, d, arc⟩ := exists_arc ((near B).and (near (B * slide φ)))
  refine ⟨δ, d, fun r => ?_⟩
  obtain ⟨i, o, fix⟩ := n ▸ exists_period y
  obtain ⟨p, ⟨_, e⟩, u, big⟩ := (fix.and_eventually ((up ((add_halves c).symm ▸ h) _ (mul_pos (half_pos x) s.pos)).and
    ((((tendsto_pow_atTop o.ne').comp tendsto_prime).atTop_mul_const (div_pos s.pos w.pos)).eventually_ge_atTop r))).exists
  refine ⟨p.leg ^ i * s / w, by rwa [Leg.coe_div, Leg.coe_mul, Leg.coe_pow, p.coe_leg, mul_div_assoc], w, B * (dil (p.leg ^ i))⁻¹, fun f E cont z lt => ?_⟩
  obtain ⟨θ, le, t, near, k⟩ := arc cont z (pow_ne_zero i p.gen_ne_zero) lt
  have a := congruent_angle W l (half_pos x).le (B * (dil (p.leg ^ i))⁻¹) k.symm
  have b := congruent_angle W l (half_pos x).le (B * (dil (p.leg ^ i))⁻¹) (p := p) (i := i) (φ := φ + θ) (ψ := φ + t) (by rw [Angle.coe_add, Angle.coe_add, smul_add, e, k])
  simp only [inv_mul_cancel_right, slide_add, ← mul_assoc] at a b
  rw [mul_div_cancel, mul_one]
  exact ⟨_, le, u (((Congruent.near near.1).trans a).mono (add_halves _).le) (((Congruent.near near.2).trans b).mono (add_halves _).le)⟩

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Far W} [F.Principal] {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Reciprocity] {υ : ℝ} (u : F.HasUnit Q υ)
  {Y : Coordinate W} [H : Q.HasMembers Y]

variable (F Y) in
abbrev kernels (m : Member) (g : G) (k : ℕ) : F.K.Sub Unit := F.value Y.toRules (F.fixed g k) m

include u

variable (Y) in
theorem exists_uniform (e : 0 < ε) : ∃ ξ > 0, ∀ {θ} g m, 0 < θ → m.scale 0 ≤ m.scale 1 → θ ≤ ξ * m.scale 1 → Y.ex (m.mirror.problem ⟨g, 1, 1, 0⟩) ≤ ξ →
    (∀ k, excMod θ (kernels F Y m g 0) (kernels F Y m g k) ≤ ε) ∧
      dist (ValuedField.red (kernels F Y m g 0)) (ValuedField.red (F.limit.lim fun _ => Y.val (m.mirror.problem ⟨g, 1, 1, 0⟩))) ≤ ε := by
  obtain ⟨ξ, o, h⟩ := exists_drift u Y (half_pos e)
  refine ⟨ξ, o, fun {θ} g m p l d x => ⟨fun k => ?_, ?_⟩⟩
  · have n (k : ℕ) : Near 0 (m.problem ⟨g * slide (k : Adele) * fricke, 1, 1, 0⟩) (m.mirror.problem ⟨g, 1, 1, 0⟩) := by
      simpa [Member.problem, mul_assoc] using Near.mirror.trans (Near.lower (B := m.g * g) (s := m.leg 1) (w := m.leg 0) l k)
    have v k := h _ m θ p d ((Y.ex_eq (n k)).trans_le x)
    simp only [Rules.member, Y.val_eq (n _)] at v
    rw [kernels, kernels, value_fixed, value_fixed, ← excMod_mirror u (H.isFn ..) (H.isFn ..) p, H.mirror_fn, H.mirror_fn, m.mirror_mirror]
    simp only [Anchor.mirror, neg_zero]
    grw [excMod_triangle _ (F.limit.lim fun _ => Y.val (m.mirror.problem ⟨g, 1, 1, 0⟩)) _ p, excMod_le_distMod _ _ p.le, excMod_le_distMod _ _ p.le, v, distMod_comm, v, add_halves]
  · have q := mul_pos o (m.mirror.pos 1)
    rw [kernels, value_fixed]; simpa [Rules.member] using ((dist_red_le_distMod _ _ q).trans (h g m.mirror _ q le_rfl x)).trans (half_le_self e.le)

theorem dist_red_lim_val (B B' : G) (s w t : Leg) :
    dist (ValuedField.red (F.limit.lim fun _ => Y.val ⟨B, t * s, t * w, 0⟩)) (ValuedField.red (F.limit.lim fun _ => Y.val ⟨B', t * s, t * w, 0⟩)) =
      dist (Y.val ⟨B, s, w, 0⟩) (Y.val ⟨B', s, w, 0⟩) := by
  have m (B) := H.mem (P := ⟨B, t * s, t * w, 0⟩) rfl
  have e (B B') := tendsto_nhds_unique (tendsto_excMod_zero ..) (tendsto_nhds_of_eventually_eq <| eventually_mem_nhdsWithin.mono fun θ o =>
    (excMod_eq_taylor u (.const (m B)) (.const (m B')) o).trans (Q.taylor_const (div_pos o u.pos) ..))
  rw [dist_eq_excess_add_excess, e, e, ← dist_eq_excess_add_excess, ← (Θ.tr (posn t.log)).dist_eq (H.mem (P := ⟨B, s, w, 0⟩) rfl) (H.mem (P := ⟨B', s, w, 0⟩) rfl),
    H.tr_val _ rfl, H.tr_val _ rfl]; rfl

theorem Differs.exists_jets (n : Angle.frac y = φ) (d : Differs Y.toRules (slide φ)) {C : ℝ} (z : 0 < C) : ∃ δ > 0, ∃ (r : Leg) (g : G),
    ∀ [Countable F.I] {P : F.Polys} {x : Row ℕ P.low}, Frames.Scaled x → Disjoint P.low.sites Y.sites → ∀ t > 0,
      (∀ g : G, x.Circle (fun θ => kernels F Y (.ofLegs (.real t) (.real t * r)) (g * slide θ)) (1 / 2) (C * t)) → ∃ θ, ∀ᶠ a in 𝓝[>] 0,
        δ * a ≤ exc (x.jets Unit (kernels F Y (.ofLegs (.real t) (.real t * r)) (g * slide (θ + φ))) a) (x.jets Unit (kernels F Y (.ofLegs (.real t) (.real t * r)) (g * slide θ)) a) := by
  obtain ⟨c, p, h⟩ := d.exists_arcs n
  obtain ⟨ξ, o, steady⟩ := exists_uniform u Y (ε := c / 20) (by positivity)
  obtain ⟨δ, d, h⟩ := h ξ o
  obtain ⟨N, N0, eN⟩ : ∃ N > 0, δ * (c / 20 * N) = 45 * C := ⟨900 * C / δ / c, by positivity, by field⟩
  obtain ⟨r, big, w, g, h⟩ := h (max 1 (N / ξ))
  obtain ⟨r1, big⟩ := max_le_iff.1 big
  rw [div_le_iff₀ o] at big
  refine ⟨c / 20, by positivity, r, g, fun {_ P x} sc dis t t0 circle => ?_⟩
  have m0 := mul_pos N0 t0
  have ct := mul_pos z t0
  choose f cont nonneg mean near using fun g => (circle g).exists_error sc m0 (le_card_ceil _) (e := 2 * (C * t)) (by linarith) (by linarith)
  obtain ⟨θ, small, pair⟩ := h (fun θ => f g θ + f (g * slide φ) θ) (c / 20 * (N * t)) (by fun_prop) (add_nonneg (nonneg _) (nonneg _)) (by
    grw [integral_add (cont _).onCell (cont _).onCell, mean, mean]; nlinarith)
  have e (g) : (Member.ofLegs (.real t) (.real t * r)).mirror.problem ⟨g, 1, 1, 0⟩ = ⟨g, .real t * r, .real t * 1, 0⟩ := by simp [Member.problem]
  have off (g) : On P.low.sitesᶜ (kernels F Y (.ofLegs (.real t) (.real t * r)) g 0) := On.compl (F.on_member ..) dis
  have one {g : G} (ex : Y.ex ⟨g * slide θ, w * r, w * 1, 0⟩ ≤ ξ) := steady (g * slide θ) (.ofLegs (.real t) (.real t * r)) m0 (by simpa only [Member.ofLegs_zero, Member.ofLegs_one, Leg.coe_mul] using le_mul_of_one_le_right (Leg.pos _).le r1)
    (by simp only [Member.ofLegs_one, Leg.coe_mul, Leg.coe_real t0]; nlinarith) (by rw [e]; rwa [Y.ex_scale] at ex ⊢)
  have rank (g) : rk (ValuedField.red (kernels F Y (.ofLegs (.real t) (.real t * r)) g 0)) = 1 / 2 := (Spec.rk_eq ..).trans (F.rk_member ..)
  have far := (pair.le.trans (dist_red_lim_val u _ _ _ _ (.real t / w)).ge).trans (dist_triangle4 _
    (ValuedField.red (kernels F Y (.ofLegs (.real t) (.real t * r)) (g * slide θ) 0)) (ValuedField.red (kernels F Y (.ofLegs (.real t) (.real t * r)) (g * slide φ * slide θ) 0)) _)
  simp only [← mul_assoc (_ / w), div_mul_cancel] at far
  grw [← e, ← e, (one pair.2).2, dist_comm, (one pair.1).2, dist_comm, dist_eq_two_mul_excess, rank, rank] at far
  refine ⟨θ, eventually_of_mem (inter_mem (Ioc_mem_nhdsGT m0) (Ioc_mem_nhdsGT one_pos)) fun a ⟨⟨a0, l⟩, _, a1⟩ => ?_⟩
  replace a1 : a ≤ Nat.card Unit := by simpa
  have thin {g : G} (ex) (s : f g θ ≤ c / 20 * (N * t)) := ((circle g).hasJets θ).excess_pow_jets_le_of_le (η := 3 * (c / 20)) (ValuedField.red.on (off _)) m0 a0.le l a1 (le_card_ceil _)
    ((near g θ _ _ (off _) (one ex).1).trans (by linarith))
  have := ((circle g).hasJets θ).mul_excess_le_excess_pow_add (ValuedField.red.on (off (g * slide θ))) (ValuedField.red.on (off (g * slide φ * slide θ))) a0.le a1
    (x.jets Unit (kernels F Y (.ofLegs (.real t) (.real t * r)) (g * slide φ * slide θ)) a)
  grw [thin pair.1 ((le_add_of_nonneg_right (nonneg ..)).trans small), thin pair.2 ((le_add_of_nonneg_left (nonneg ..)).trans small)] at this
  rw [rank] at this
  rw [add_comm θ, slide_add, ← mul_assoc]; nlinarith

end RankTwoForms.Integers.Orbits.Apart
