import Gln.Motives.AbelianVarieties.Covers.Curve.Twist
import Gln.Motives.AbelianVarieties.Covers.MetricGroup.SmallBallMeasure

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

namespace Wild
open Metric

theorem isOpen_thick (Λ : CompositumGroupData G₀ Γ) (r : ℝ) (y : Z Λ.G) : IsOpen (Λ.thick r {y}) := by
  have f := Λ.continuous
  have a : IsOpen {z : Z Λ.G | |z.t - y.t| < r} := isOpen_lt (by fun_prop) continuous_const
  have b : IsOpen {z : Z Λ.G | dist (Λ.φ z.g) (Λ.φ y.g) < r} := isOpen_lt (by fun_prop) continuous_const
  have k := Λ.isOpen_ker.preimage (f := fun z : Z Λ.G => z.g * y.g⁻¹) (by fun_prop)
  convert a.inter (b.inter k) using 1
  ext z
  simp [CompositumGroupData.thick, CompositumGroupData.Near, mul_inv_eq_one]

theorem mem_thick {Λ : CompositumGroupData G₀ Γ} {r : ℝ} {y z : Z Λ.G} : z ∈ Λ.thick r {y} ↔ Λ.Near r z y := by simp [CompositumGroupData.thick]

theorem exists_ball (μ : Measure 𝒵) [IsFiniteMeasure μ] {f : 𝒵 → G₀} (hf : Continuous f) (ρ : ℝ) :
    ∃ g, G₀.haar.real (closedBall 1 ρ) * μ.real univ ≤ μ.real {y | dist (f y) g ≤ ρ} := by
  have m : MeasurableSet {x : G₀ × 𝒵 | dist (f x.2) x.1 ≤ ρ} := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have e : ∫⁻ g, μ {y | dist (f y) g ≤ ρ} ∂G₀.haar = G₀.haar (closedBall 1 ρ) * μ univ := by
    refine (Measure.prod_apply m).symm.trans ((Measure.prod_apply_symm m).trans ?_)
    rw [← lintegral_const]
    refine lintegral_congr fun y => ?_
    rw [← Cover.Exact.Group.haar_closedBall (f y)]
    congr 1
    ext g
    simp [dist_comm]
  obtain ⟨g, l⟩ := exists_lintegral_le (e.trans_ne (by finiteness))
  refine ⟨g, ?_⟩
  rw [e] at l
  simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top _ _) l

theorem exists_frequently {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : ℕ → X → Prop} (h : ∃ᵐ x ∂μ, ∃ n, P n x) :
    ∃ n, ∃ᵐ x ∂μ, P n x := by
  by_contra n
  simp only [not_exists, not_frequently] at n
  exact h ((ae_all_iff.2 n).mono fun x k => not_exists.2 k)

theorem exists_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : ∃ δ > 0, δ ≤ a ∧ δ ≤ b ∧ δ ≤ c ∧ δ ≤ d :=
  ⟨min a (min b (min c d)), by positivity, by simp only [← le_min_iff, le_refl]⟩

theorem lift_of_mem {π : Onto 𝒵 𝒵'} {h : ℝ} {U : Set 𝒵'} {x} (m : π x ∈ U) : lift π h U x = h := by simp [lift, constIndicatorProfile, m]

theorem mem_of_lift {π : Onto 𝒵 𝒵'} {h : ℝ} {U : Set 𝒵'} {x} (n : lift π h U x ≠ 0) : π x ∈ U :=
  by_contra fun m => n (by simp [lift, constIndicatorProfile, m])

variable (π₀ : Onto 𝒵 (Z.flow G₀))

def far (ε t : ℝ) : Set 𝒵 := level 𝒵 t ∩ {y | ε ≤ dist (π₀ y).g 1}

theorem continuous_g : Continuous fun y => (π₀ y).g := Z.continuous_g.comp (map_continuous π₀.hom)

theorem g_mul (x y) : (π₀ (x * y)).g = (π₀ x).g * (π₀ y).g := congrArg Z.g (map_mul π₀.hom x y)

theorem t_eq (x) : (π₀ x).t = 𝒵.pos x := π₀.pos_hom x

theorem isCompact_far (ε t) : IsCompact (far π₀ ε t) :=
  (isCompact_level t).inter_right (isClosed_le continuous_const ((continuous_g π₀).dist continuous_const))

variable {π₀} {p : Nat.Primes} {v : L.Place} {ε t : ℝ} {j : ℕ}

theorem far_pos (o : Crossings.Over c p v) (n : 1 ≤ j) {u} (m : u ∈ c.stab v) (e : 𝒵.pos u = 0) (l : 2 * ε < dist (π₀ u).g 1) :
    0 < (c.κ v).real (far π₀ ε (j * Real.log p)) := by
  have P := o.length.pos
  have pos : 0 < j * Real.log p := mul_pos (by exact_mod_cast n) P
  obtain ⟨z, mz, ez, lz⟩ : ∃ z ∈ c.stab v, 𝒵.pos z = j * Real.log p ∧ ε < dist (π₀ z).g 1 := by
    obtain ⟨θ, mθ, eθ⟩ := o.length.multiple j
    obtain k | k := lt_or_ge ε (dist (π₀ θ).g 1)
    · exact ⟨θ, mθ, eθ, k⟩
    refine ⟨θ * u, mul_mem mθ m, by simp [e, eθ], ?_⟩
    have := dist_triangle_right ((π₀ θ).g * (π₀ u).g) ((π₀ θ).g * 1) 1
    rw [dist_mul_left, mul_one] at this
    rw [g_mul]; linarith
  refine ENNReal.toReal_pos (o.pos mz (fun e => one_notMem_level pos.ne' (e ▸ ez)) ?_).ne'
    (measure_ne_top_of_subset inter_subset_left (o.radon.level pos.ne'))
  filter_upwards [𝒵.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ P),
    ((continuous_g π₀).dist (continuous_const (y := 1))).continuousAt.eventually (lt_mem_nhds lz)] with y lt f k
  exact ⟨by simpa [ez, sub_eq_zero] using o.length.short _ (div_mem k mz) (by simpa), f.le⟩

theorem exists_compact (o : Crossings.Over c p v) (n : t ≠ 0) (ρ : ℝ) : ∃ S, IsCompact S ∧ S ⊆ far π₀ ε t ∩ c.stab v ∧
    (∀ x ∈ S, ∀ y ∈ S, dist (π₀ x).g (π₀ y).g ≤ 2 * ρ) ∧
    G₀.haar.real (closedBall 1 ρ) * (c.κ v).real (far π₀ ε t) ≤ (c.κ v).real S := by
  have := isFiniteMeasure_restrict.2 (measure_ne_top_of_subset (t := far π₀ ε t) inter_subset_left (o.radon.level n))
  obtain ⟨g, l⟩ := exists_ball ((c.κ v).restrict (far π₀ ε t)) (continuous_g π₀) ρ
  have cl : IsClosed {y | dist (π₀ y).g g ≤ ρ} := isClosed_le ((continuous_g π₀).dist continuous_const) continuous_const
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply cl.measurableSet] at l
  refine ⟨{y | dist (π₀ y).g g ≤ ρ} ∩ far π₀ ε t ∩ c.stab v, ((isCompact_far π₀ ε t).inter_left cl).inter_right (c.isClosed_stab v),
    fun y m => ⟨m.1.2, m.2⟩, fun x a y b => ?_, ?_⟩
  · linarith [dist_triangle_right (π₀ x).g (π₀ y).g g, a.1.1.out, b.1.1.out]
  · exact l.trans_eq (measureReal_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 o.ae_mem))).symm

variable [Arith c]

theorem meets (o : Crossings.Over c p v) (cut : ∀ B C w a, IsProfile B → IsProfile C → w ∈ Ioc (mass B) 1 → c.Vanishes C B v a →
      excessUpToDepth (kf c p C w) (kf c p B w) v a = 0) {Λ : CompositumGroupData G₀ Γ} {π : Onto 𝒵 (Z.flow Λ.G)} {S : Set 𝒵} {a : Z Λ.G} {r h Δ : ℝ}
    (k : IsCompact S) (one : 1 ∉ S) (hr : r ∈ Ioc (0 : ℝ) 1) (hh : 0 < h) (le : Δ ≤ h / 2) (le' : Δ * c.ord p v ≤ (c.κ v).real S * (h / 4))
    (near : ∀ y ∈ S, 𝒵.pos y = a.t ∧ dist (Λ.φ (π y).g) (Λ.φ a.g) ≤ r / 2 ∧ Λ.κ (π y).g = Λ.κ a.g) :
    Meets c Λ π p v a r h Δ := by
  intro z z0 w hw h' hh'
  have P : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos (two_le p)
  have := Real.log_two_gt_d9
  have band (s) (y : Z Λ.G) : ∀ x ∈ Λ.thick s {y}, (Z.flow Λ.G).pos x ∈ Icc (y.t - s) (y.t + s) := fun x m => by
    have := abs_lt.1 (mem_thick.1 m).1
    constructor <;> simp only [Z.flow_pos] <;> linarith [this.1, this.2]
  have b := open_lift (π := π) (isOpen_thick Λ (r / 1000) z) (band _ _) hh'.1.le
  have q := open_lift (π := π) (isOpen_thick Λ r (z * a)) (band _ _) hh.le
  have m := (inPeriod_lift (p := p) (π := π) (ξ := z.t - r / 1000) (isOpen_thick Λ (r / 1000) z).measurableSet
    (fun x m => ⟨(band _ _ x m).1, by linarith [(band _ _ x m).2, hr.2]⟩) hh'.1.le).mass_le
  have w1 : h * Real.log p ≤ w := hw.1
  refine cut _ _ w _ b.profile q.profile ⟨m.trans_lt (lt_of_lt_of_le ?_ w1), hw.2⟩
    (((binomial c).vanishes o.1.1 b q k one (by linarith) fun x pos y my => ?_).of_le le')
  · exact mul_lt_mul_of_pos_right (by linarith [hh'.2]) (log_pos p)
  have mx : π x ∈ Λ.thick (r / 1000) {z} := mem_of_lift pos.ne'
  obtain ⟨n₁, n₂, n₃⟩ := mem_thick.1 mx
  obtain ⟨e₁, e₂, e₃⟩ := near y my
  have mxy : π (x * y) ∈ Λ.thick r {z * a} := mem_thick.2 ⟨by
      rw [Z.t_mul, t_eq, 𝒵.pos_mul, e₁, add_sub_add_right_eq_sub, ← t_eq π]; linarith [hr.1], by
      rw [g_mul, Z.g_mul, map_mul, map_mul]
      exact (G₀.dist_mul_mul_le ..).trans_lt (by linarith [hr.1]), by
      rw [g_mul, Z.g_mul, map_mul, map_mul, n₃, e₃]⟩
  have e : lift π h' (Λ.thick (r / 1000) {z}) x = h' := lift_of_mem mx
  have e' : lift π h (Λ.thick r {z * a}) (x * y) = h := lift_of_mem mxy
  have x1 : 𝒵.pos x + 1 ≤ 𝒵.exp x := Real.add_one_le_exp _
  rw [t_eq] at n₁
  have : h / 4 / 𝒵.exp x ≤ h / 2 := by
    rw [div_le_iff₀ (𝒵.exp_pos x)]
    nlinarith [(abs_lt.1 n₁).1, hr.2]
  rw [e, e']; linarith [hh'.2]

theorem exists_far (n : ¬Unramified c π₀ p) :
    ∃ ε > 0, ∃ᵐ v ∂above c p, ∃ u ∈ c.stab v, 𝒵.pos u = 0 ∧ 2 * ε < dist (π₀ u).g 1 := by
  rw [unramified_iff, ← ae_above_iff, not_eventually] at n
  obtain ⟨k, h⟩ := exists_frequently (P := fun k v => ∃ u ∈ c.stab v, 𝒵.pos u = 0 ∧ 1 / ((k : ℝ) + 1) < dist (π₀ u).g 1) (n.mono fun v h => by
    simp only [not_forall] at h
    obtain ⟨u, m, e, ne⟩ := h
    obtain ⟨k, l⟩ := exists_nat_one_div_lt (dist_pos.2 fun g : (π₀ u).g = 1 => ne (Z.ext ((t_eq π₀ u).trans e) g))
    exact ⟨k, u, m, e, l⟩)
  exact ⟨1 / ((k : ℝ) + 1) / 2, by positivity, h.mono fun v ⟨u, m, e, l⟩ => ⟨u, m, e, by linarith⟩⟩

end Wild

variable [Arith c]

theorem wild (coords : HasCoords G₀) (π₀ : Onto 𝒵 (Z.flow G₀)) : ∃ k : ℕ, ∀ p : Nat.Primes, Drawn c p → ¬Unramified c π₀ p →
    ∃ ε > 0, ∀ j : ℕ, 1 ≤ j → ∃ δ > (0 : ℝ), ∃ T, MeasurableSet T ∧ ENNReal.ofReal δ ≤ above c p T ∧ ∀ᵐ v ∂above c p, v ∈ T →
      ∀ r ∈ Ioc 0 δ, ∃ u ∈ c.stab v, 𝒵.pos u = j * Real.log p ∧ ε ≤ dist (π₀ u).g 1 ∧
        ∀ (Γ : Type) [Group Γ] (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G)), (∀ z, Λ.φ (π z).g = (π₀ z).g) →
          (∀ y ∈ c.stab v, 𝒵.pos y = 0 → Λ.κ (π y).g = 1) → ∀ k' ≥ k, ∀ h ∈ Ioc 0 δ,
            Meets c Λ π p v (π u) r h (δ * (r / Λ.E) ^ k' * h) := by
  obtain ⟨n, f, C, lip, anti⟩ := coords
  obtain ⟨k, fat⟩ := Cover.Exact.polynomialBallMeasure_of_antilipschitz lip.continuous (K := C + 1) (by positivity) fun a b =>
    (anti.le_mul_dist a b).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  obtain ⟨ρ, (ρ0 : 0 < ρ), fat⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 fat
  refine ⟨k, fun p d ram => ?_⟩
  obtain ⟨ε, ε0, fr⟩ := Wild.exists_far ram
  refine ⟨ε, ε0, fun j hj => ?_⟩
  have ov : ∀ᵐ v ∂above c p, Crossings.Over c p v := ae_above_iff.2 (ae_over c p)
  have pos : 0 < j * Real.log p := mul_pos (by exact_mod_cast hj) (log_pos p)
  obtain ⟨m, hm⟩ := Wild.exists_frequently (P := fun m v => c.ord p v ≤ m * (c.κ v).real (Wild.far π₀ ε (j * Real.log p)))
    ((fr.and_eventually ov).mono fun v ⟨⟨u, a, b, l⟩, o⟩ => by
      simpa only [nsmul_eq_mul] using Archimedean.arch (c.ord p v) (Wild.far_pos o hj a b l))
  have μ0 := ENNReal.toReal_pos (frequently_ae_iff.1 hm) (measure_ne_top _ _)
  obtain ⟨δ, δ0, δ₁, δ₂, δ₃, δ₄⟩ := Wild.exists_le one_half_pos ρ0 (by positivity : (0 : ℝ) < 1 / (4 * 4 ^ k * (m + 1))) μ0
  refine ⟨δ, δ0, _, measurableSet_le (Crossings.measurable_ord c p)
    ((Crossings.measurable_κ c (Wild.isCompact_far ..).measurableSet).ennreal_toReal.const_mul _), ENNReal.ofReal_le_of_le_toReal δ₄, ?_⟩
  filter_upwards [ov, ae_ord_pos, ae_cut d] with v o op cut (hv : c.ord p v ≤ m * (c.κ v).real _) r hr
  obtain ⟨S, cS, sub, diam, le⟩ := Wild.exists_compact (π₀ := π₀) (ε := ε) o pos.ne' (r / 4)
  have r0 := hr.1
  replace le := (mul_le_mul_of_nonneg_right (fat ⟨by linarith, by linarith [hr.2]⟩ : (r / 4) ^ k ≤ _) measureReal_nonneg).trans le
  have key : (r / 4) ^ k * c.ord p v ≤ (m + 1) * (c.κ v).real S := by
    grw [hv, mul_left_comm, le]
    exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
  obtain ⟨u, mu⟩ : S.Nonempty := nonempty_iff_ne_empty.2 fun e => key.not_gt (by simp only [e, measureReal_empty, mul_zero]; positivity)
  refine ⟨u, (sub mu).2, (sub mu).1.1, (sub mu).1.2, fun Γ _ Λ π real gal k' hk h hh => ?_⟩
  have h0 := hh.1
  have r1 : r ≤ 1 := by linarith [hr.2]
  have E := Λ.two_le
  have pw : (r / Λ.E) ^ k' ≤ r ^ k :=
    (pow_le_pow_left₀ (by positivity) (div_le_self r0.le (by linarith)) _).trans (pow_le_pow_of_le_one r0.le r1 hk)
  refine Wild.meets o cut cS (fun m => one_notMem_level pos.ne' (sub m).1.1) ⟨r0, r1⟩ h0 ?_ ?_ fun y my => ?_
  · grw [pw, pow_le_one₀ r0.le r1, δ₁]; linarith
  · rw [← div_le_iff₀' (by positivity)] at key
    grw [pw, δ₃, ← key]
    exact le_of_eq (by rw [div_pow]; field_simp)
  · have e : 𝒵.pos y = 𝒵.pos u := (sub my).1.1.out.trans (sub mu).1.1.out.symm
    refine ⟨e.trans (Wild.t_eq π u).symm, by rw [real, real]; linarith [diam y my u mu], ?_⟩
    have := gal (u⁻¹ * y) (mul_mem (inv_mem (sub mu).2) (sub my).2) (by simp [e])
    rw [← mul_inv_cancel_left u y, Wild.g_mul, map_mul, this, mul_one]

end AbelianMotives.Cloth
