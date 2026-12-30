import Gln.GaussianModel.Foundations.Motives.Crossings.PrimeLengths
import Gln.GaussianModel.Foundations.Motives.Crossings.Width

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open Motives (Onto ReductionLE)
open scoped Pointwise ENNReal
variable {Z Z' : Flow} {a t : ℝ} {S U : Set Z} {z : Z} {p : Nat.Primes} {j : ℕ} {B C : Z → ℝ}
  {L : Lin} [World L] [Sheaves L] [Places L] {v v₀ : L.Place}

theorem redLE_of_excTo {X Y : L.Sub Unit} (p : 0 < a) (h : excessUpToDepth X Y v a = 0) : ReductionLE v a X Y := by
  have e t : 2 * (Nat.card Unit - tailOf (.fst + .snd) (X.prod Y) v t) - rk X - rk Y = 2 * excessAtDepth X Y v t + (rk Y - rk X) := by rw [excessAtDepth]; ring
  rw [ReductionLE, Integers.locDist, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => rk Y - rk X) measurableSet_Ioo fun t m => by
      simp only [e, excTo_eq_zero.1 h _ ⟨(mul_pos m.1 p).le, mul_lt_of_lt_one_left p m.2⟩, mul_zero, zero_add]]
  simp

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c]

theorem ae_conj_period (l : Z.HasLength (c.stab v₀) (Real.log p)) (n : j ≠ 0) :
    ∀ᵐ v, Over c p v → ∀ u ∈ c.stab v, Z.pos u = j * Real.log p → u ∈ classes (c.stab v₀) (j * Real.log p) := by
  have P := l.pos; have pos : 0 < j * Real.log p := by positivity
  have k := isCompact_classes (c.isClosed_stab v₀) (j * Real.log p)
  have le := (orbits_point (c.place v₀) l).le_measure c.crosses_total P.le pos (fun _ => l.multiple j) (weight_one (binomial c _ _) pos.le)
  filter_upwards [ae_null c ((measurableSet_level (j * Real.log p)).diff k.measurableSet) (ae_le_set.1 (ae_eq_of_subset_of_measure_ge (fun _ => pos_of_classes)
    ((total_level c p n).trans_le (by simpa [iUnion_const] using! le)) k.nullMeasurableSet (c.crosses_total.radon.level pos.ne')).symm.le)] with v z h u m e
  refine by_contra fun no => (h.pos m (fun z => one_notMem_level pos.ne' (z ▸ e)) ?_).ne' z
  filter_upwards [k.isClosed.compl_mem_nhds no, Z.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ P)] with z no lt k
  exact ⟨by simpa [e, sub_eq_zero] using h.length.short _ (div_mem k m) (by simpa), no⟩

theorem ae_conj_inertia (l : Z.HasLength (c.stab v₀) (Real.log p)) : ∀ᵐ v, Over c p v → ∀ u ∈ c.stab v, Z.pos u = 0 → u ∈ classes (c.stab v₀) 0 := by
  filter_upwards [ae_all_iff.2 fun j => eventually_imp_distrib_left.2 (ae_conj_period (j := j) l)] with v all h u m e
  obtain ⟨x, mx, ex⟩ := h.length.mem; obtain ⟨y, my, ey⟩ := l.mem
  refine (isCompact_classes (c.isClosed_stab v₀) 0).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε q => ?_)
  obtain ⟨j, near, n⟩ := (((mapClusterPt_one_atTop_pow ((⟨_, Z.pos_phase x⟩, ⟨_, Z.pos_phase y⟩) : Z.ker × Z.ker)).frequently
    (ball_mem_nhds 1 (half_pos q))).and_eventually (eventually_ne_atTop 0)).exists
  obtain ⟨g, w, mw, ew, k⟩ := all j n h (x ^ j * u) (mul_mem (pow_mem mx j) m) (by simp [e, ex])
  refine ⟨_, ⟨g, (y ^ j)⁻¹ * w, mul_mem (inv_mem (pow_mem my j)) mw, by simp [ew, ey], rfl⟩, ?_⟩
  have d {x} (e : Z.pos x = Real.log p) (g) : dist (g * x ^ j * g⁻¹) (Z.real (j * Real.log p)) = dist (Z.phase x ^ j) 1 := by
    rw [← dist_mul_right _ _ g, inv_mul_cancel_right, Z.real_comm, dist_mul_left, ← map_pow, ← dist_mul_left (Z.real (Z.pos (x ^ j))) _ 1, Z.real_mul_phase]; simp [e]
  rw [show g * ((y ^ j)⁻¹ * w) * g⁻¹ = (g * y ^ j * g⁻¹)⁻¹ * (x ^ j * u) by rw [← k]; group, ← dist_mul_left (g * y ^ j * g⁻¹), mul_inv_cancel_left, dist_mul_right]
  obtain ⟨(h₁ : dist (Z.phase x ^ j) 1 < _), (h₂ : dist (Z.phase y ^ j) 1 < _)⟩ := max_lt_iff.1 near
  have := d ex 1; simp only [one_mul, inv_one, mul_one] at this
  linarith [dist_triangle_right (g * y ^ j * g⁻¹) (x ^ j) (Z.real (j * Real.log p)), d ey g]

theorem dist_conj (g u : Z) : dist (g * u * g⁻¹) 1 = dist u 1 := by simpa using (dist_mul_right (g * u) (g * 1) g⁻¹).trans (dist_mul_left g u 1)

variable (c) in
theorem exists_discriminant {δ : ℝ} (q : 0 < δ) : ∃ m : ℝ, ∀ p v, Over c p v → ∀ u ∈ c.stab v, Z.pos u = 0 → 4 * δ ≤ dist u 1 →
    Real.log p * c.ord p v ≤ (c.κ v).real (level Z 0 \ ball 1 δ) * m := by
  obtain ⟨s, -, cover⟩ := (isCompact_level (Z := Z) 0).elim_nhds_subcover (closedBall · δ) fun _ _ => closedBall_mem_nhds _ q
  refine ⟨6 * s.card, fun p v h u m e far => ?_⟩
  have P := log_pos p; have pos := mul_pos P (h.ord_pos h.length)
  rw [log_mul_ord] at pos ⊢
  let T (x : Z) := level Z (Z.pos x) ∩ closedBall x δ
  have cpt x : IsCompact (T x) := (isCompact_level _).inter_right isClosed_closedBall
  have off : 1 ∉ T u := fun k => by linarith [mem_closedBall'.1 k.2]
  have l' := (mul_inv_cancel₀ ((measureReal_ne_zero_iff (h.radon.finite (cpt u) (subset_compl_singleton_iff.2 off)).ne).2
    (h.pos m (by rintro rfl; simp at far; linarith) (by
      filter_upwards [closedBall_mem_nhds u q, Z.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ P)] with z b lt k
      exact ⟨by simpa [sub_eq_zero] using h.length.short _ (div_mem k m) (by simpa), b⟩)).ne')).ge
  generalize ((c.κ v).real (T u))⁻¹ = y at l'
  have ne : s.Nonempty := (mem_iUnion₂.1 (cover e)).imp fun _ h => h.1
  obtain ⟨r, er, pr⟩ : ∃ r : ℝ, r = s.card * (2 * ((c.κ v).real (level Z (Real.log p)))⁻¹) ∧ 0 < r := ⟨_, rfl, by positivity⟩
  obtain ⟨j, n, le⟩ := ((eventually_ge_atTop 1).and (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const P)).const_div_atTop y).eventually (ge_mem_nhds pr))).exists
  have l := le_level h.1.1 ((two_le p).trans (exp_log p).ge) (mul_inv_cancel₀ pos.ne').ge n
  have nz : j * Real.log p ≠ 0 := by positivity
  dsimp only [Function.comp] at le
  generalize j * Real.log p = t at *
  obtain ⟨x, l⟩ : ∃ x, 1 ≤ (c.κ v).real (level Z t ∩ closedBall x δ) * r := by
    have sub : level Z t = ⋃ x ∈ s, level Z t ∩ closedBall (Z.real t * x) δ := subset_antisymm (fun z (k : _ = t) => by
      obtain ⟨x, m, d⟩ := mem_iUnion₂.1 (cover (Z.pos_phase z))
      exact mem_biUnion m ⟨k, by rwa [mem_closedBall, ← dist_mul_left (Z.real (Z.pos z)), Z.real_mul_phase, k] at d⟩) (by simp)
    nth_rw 1 [sub] at l
    grw [measureReal_biUnion_finset_le, Finset.sum_mul] at l
    obtain ⟨x, -, l⟩ := Finset.exists_le_of_sum_le (f := fun _ => (s.card : ℝ)⁻¹) ne (le_trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_le_one) l)
    exact ⟨Z.real t * x, by rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.2 ne.card_pos)] at l; rw [er]; linarith⟩
  have k := (isCompact_level t).inter_right (isClosed_closedBall (x := x) (ε := δ))
  have lev : level Z t ∩ closedBall x δ * T u ⊆ level Z t := mul_subset_iff.2 fun a i b j => by rw [mem_preimage, Z.pos_mul, i.1, j.1, e, add_zero]; rfl
  have sub : level Z t ∩ closedBall x δ * T u * (level Z t ∩ closedBall x δ)⁻¹ ⊆ level Z 0 \ ball 1 δ := by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hd, rfl⟩
    refine ⟨show _ = _ by rw [Z.pos_mul, Z.pos_mul]; linarith [show _ = _ from ha.1, show _ = _ from hb.1, (Z.pos_inv d).symm.trans hd.1], fun k => ?_⟩
    have := Z.dist_mul_mul_le (a * b) d (x * u) x⁻¹
    rw [← dist_inv_inv d, inv_inv] at this
    linarith [Z.dist_mul_mul_le a b x u, ha.2.out, hb.2.out, hd.2.out, mem_ball.1 k, dist_conj x u, dist_triangle_left (x * u * x⁻¹) 1 (a * b * d)]
  have exp z (m : z ∈ level Z t) : Real.exp t ≤ Z.exp z := (congrArg Real.exp m).ge
  have l₁ := (binomial c).mul h.1.1 k (cpt u) (one_notMem_level nz ·.1) off (one_notMem_level nz <| lev ·) (Real.exp_pos t) (exp · ·.1) l l'
  rw [← h.real_inv inter_subset_left, mul_assoc] at l
  have l₂ := (binomial c).mul h.1.1 (k.mul (cpt u)) k.inv (one_notMem_level nz <| lev ·) (by simp [nz.symm]) (fun m => (sub m).2 (mem_ball_self q))
    (Real.exp_pos t) (exp · <| lev ·) l₁ l
  grw [le, mul_div_cancel_left₀ _ (Real.exp_ne_zero t), measureReal_mono sub (h.radon.finite ((isCompact_level 0).diff isOpen_ball) (by simpa)).ne, er] at l₂
  field_simp at l₂; linarith

variable (c) in
theorem eventually_inertia (n : U ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ v, Z.HasLength (c.stab v) (Real.log p) ∧ ∀ u ∈ c.stab v, Z.pos u = 0 → u ∈ U := by
  obtain ⟨δ, q, sub⟩ := Metric.mem_nhds_iff.1 n
  have q := div_pos q four_pos
  obtain ⟨m, h⟩ := exists_discriminant c q
  have k := (isCompact_level (Z := Z) 0).diff (isOpen_ball (x := 1) (ε := δ / 4))
  have i := (regular_real c k.measurableSet (c.crosses_total.finite k (·.2 (mem_ball_self q))).ne (abs_nonneg m)).integrable
  have top : Tendsto (fun p : Nat.Primes => Real.log p) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite))
  refine (top.eventually_gt_atTop (∫ v, (c.κ v).real (level Z 0 \ ball 1 (δ / 4)) * |m|)).mono fun p l => ?_
  by_contra! no
  refine l.not_ge (le_trans (by simp [integral_const_mul, integral_ord]) (integral_mono_ae ((integrable_ord c p).const_mul (Real.log p)) i ?_))
  filter_upwards [ae_over c p] with v o
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · rw [← z, mul_zero]; positivity
  obtain ⟨u, k, e, far⟩ := no v (o z).length
  grw [h p v (o z) u k e (by linarith [not_lt.1 (mt (sub <| mem_ball.2 ·) far)]), ← le_abs_self]

theorem Over.crosses {h : ℝ} (o : Over c p v) (b : IsOpenProfile B) (q : IsOpenProfile C) (nz : t ≠ 0) (n : 0 ≤ h)
    (l : ∀ θ ∈ c.stab v, Z.pos θ = t → ∀ z, 0 < B z → B z + h / Z.exp z ≤ C (z * θ⁻¹)) :
    c.Vanishes C B v (h / Real.exp t * (c.κ v).real (level Z t)) := by
  convert (binomial c).vanishes o.1.1 b q ((isCompact_level t).inter_right (c.isClosed_stab v)).inv (by simp [nz.symm]) n
    (fun z p y m => by simpa using l _ m.2 m.1 z p) using 1
  rw [← measureReal_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 o.ae_mem)), ← o.real_inv inter_subset_left]
  field_simp; rfl

theorem Over.redLE {h : ℝ} (o : Over c p v) {w : ℕ} (q : IsOpenProfile C) (b : IsOpenProfile B) (m : mass C < w) (n : 0 < h)
    (l : ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → ∀ z, 0 < B z → B z + h / Z.exp z ≤ C (z * θ⁻¹)) :
    ReductionLE v (h * Real.log p / p * c.ord p v) (c.kernel w C) (c.kernel w B) := by
  have := log_pos p; have := two_le p; have := o.ord_pos o.length
  obtain ⟨θ, k, e⟩ := o.length.mem
  have le : mass B ≤ mass C := mass_shift (φ := C) θ ▸ mass_mono b.profile (q.shift θ).profile fun z =>
    (le_or_gt (B z) 0).elim (·.trans (q.1 _)) fun p => le_of_add_le_of_nonneg_left (l θ k e z p) (div_pos n (Z.exp_pos z)).le
  refine redLE_of_excTo (by positivity) (((o.crosses b q (log_pos p).ne' n.le l).of_le ?_).excessUpToDepth_kernel_eq_zero b.profile q.profile (le.trans_lt m))
  rw [← log_mul_ord, exp_log]; apply le_of_eq; ring

variable (c) (q : Onto Z Z')

def Unramified (p : Nat.Primes) : Prop := ∃ v, Z.HasLength (c.stab v) (Real.log p) ∧ ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1

theorem eventually_unramified (lie : Z'.Lie) : ∀ᶠ p in cofinite, Unramified c q p := by
  obtain ⟨V, n, h⟩ := lie
  filter_upwards [eventually_inertia c (q.hom.continuous.tendsto' 1 1 (map_one q.hom) n)] with p ⟨v, l, k⟩
  exact ⟨v, l, fun u m e => (h ((c.stab v ⊓ Z.ker).map q.hom.toMonoidHom) (image_subset_iff.2 fun u m => k u m.1 m.2)).le ⟨u, ⟨m, e⟩, rfl⟩⟩

theorem unramified_iff : Unramified c q p ↔ ∀ᵐ v, 0 < c.ord p v → ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1 := by
  refine ⟨fun ⟨v₀, l, h⟩ => ?_, fun h => ((frequently_ord c p).and_eventually (h.and (ae_over c p))).exists.imp fun v ⟨p, h, o⟩ => ⟨(o p).length, h p⟩⟩
  filter_upwards [ae_over c p, ae_conj_inertia l] with v o k p u m e
  obtain ⟨g, w, m', e', rfl⟩ := k (o p) u m e
  simp [h w m' e']

structure IsFrob (p : Nat.Primes) (f : L.Place → Z') : Prop where
  measurable : Measurable f
  eq : ∀ᵐ v, 0 < c.ord p v → ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → q θ = f v

variable {c q} in
theorem Over.κ_preimage (o : Over c p v) {x} (e : ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → q θ = x) (U : Set Z') :
    c.κ v (q ⁻¹' U ∩ level Z (Real.log p)) = U.indicator (fun _ => .ofReal (Real.log p * c.ord p v)) x := by
  rw [measure_congr (s := q ⁻¹' U ∩ _) (t := {_z | x ∈ U} ∩ level Z (Real.log p)) (o.ae_mem.mono fun z m => propext (and_congr_left fun k => by rw [← e z m k]; rfl))]
  by_cases m : x ∈ U <;> simp [m, log_mul_ord, o.radon.level (log_pos p).ne']

theorem exists_frob (p : Nat.Primes) : ∃ f, Measurable f ∧ (∀ v, Z'.pos (f v) = Real.log p) ∧ (Unramified c q p → IsFrob c q p f) := by
  classical
  by_cases u : Unramified c q p; swap; exact ⟨fun _ => Z'.real (Real.log p), by simp [u]⟩
  obtain ⟨s, a, m, h⟩ := (((unramified_iff c q).1 u).and (ae_over c p)).exists_measurable_mem
  have this v (k : v ∈ s ∩ {v | 0 < c.ord p v}) : ∃ x, Z'.pos x = Real.log p ∧ ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → q θ = x :=
    let ⟨x, m, e⟩ := ((h v k.1).2 k.2).length.mem
    ⟨q x, (q.pos_hom x).trans e, fun θ m' e' => by simpa [div_eq_one] using (h v k.1).1 k.2 _ (div_mem m' m) (by simp [e, e'])⟩
  choose! f e k using this
  have me : Measurable ((s ∩ {v | 0 < c.ord p v}).piecewise f fun _ => Z'.real (Real.log p)) := fun U o => by
    rw [piecewise_preimage]
    convert (m.inter (measurable_ord c p (measurableSet_Ioi (a := 0)))).ite (measurable_κ c ((q.hom.continuous.measurable o).inter
      (measurableSet_level (Real.log p))) (measurableSet_singleton 0).compl) (measurable_const (a := Z'.real (Real.log p)) o) using 1
    refine congrArg (· ∪ _) (ext fun v => and_congr_left fun m => ?_)
    change _ ↔ c.κ v (q ⁻¹' U ∩ _) ≠ 0
    simp [((h v m.1).2 m.2).κ_preimage (k v m), mul_pos (log_pos p) m.2]
  refine ⟨_, me, fun v => ?_, fun _ => ⟨me, mem_of_superset a fun v m p => ?_⟩⟩
  · unfold piecewise; split_ifs with m; exacts [e v m, by simp]
  · rw [piecewise_eq_of_mem]; exacts [k v ⟨m, p⟩, ⟨m, p⟩]

namespace IsFrob
variable {c q} {f : L.Place → Z'} (h : IsFrob c q p f)
include h

theorem law : ENNReal.ofReal (Real.log p) • (volume.withDensity fun v => .ofReal (c.ord p v)).map f = (c.κTotal.restrict (level Z (Real.log p))).map q := by
  have me : Measurable q := q.hom.continuous.measurable
  ext U m
  rw [Measure.smul_apply, Measure.map_apply h.1 m, Measure.map_apply me m, Measure.restrict_apply (me m), total_apply c ((me m).inter (measurableSet_level _)),
    withDensity_apply _ (h.1 m), ← lintegral_indicator (h.1 m), smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [h.2, ae_over c p] with v e o
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · rw [measure_inter_null_of_null_right _ ((measureReal_eq_zero_iff ((c.radon_κ v).level (log_pos p).ne')).1 (by simp [← log_mul_ord, ← z]))]; simp [← z]
  · rw [(o z).κ_preimage (e z)]; by_cases k : f v ∈ U <;> simp [k, ENNReal.ofReal_mul (log_pos p).le]

theorem conj (g : Z') : (volume.withDensity fun v => .ofReal (c.ord p v)).map (fun v => g * f v * g⁻¹) =
    (volume.withDensity fun v => .ofReal (c.ord p v)).map f := by
  obtain ⟨g, rfl⟩ := q.surjective g
  have me : Measurable q := q.hom.continuous.measurable
  have e := congrArg (Measure.map fun z => q g * z * (q g)⁻¹) h.law
  have e' := h.law
  rw [← c.crosses_total.conj g, Measure.restrict_map (by fun_prop) (measurableSet_level _), Measure.map_map me (by fun_prop)] at e'
  rw [Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) h.1, Measure.map_map (by fun_prop) me] at e
  replace e := e.trans (.trans (by congr 1 <;> [ext; (congr 1; ext)] <;> simp) e'.symm)
  ext U
  exact (ENNReal.mul_right_inj (by simpa using log_pos p) ENNReal.ofReal_ne_top).1 (congrArg (· U) e)

theorem one_class (u : Unramified c q p) : ∃ g, ∀ᵐ v, 0 < c.ord p v → IsConj g (f v) := by
  obtain ⟨v₀, l, u⟩ := u; obtain ⟨x, m, e⟩ := l.mem
  refine ⟨q x, ?_⟩
  filter_upwards [ae_over c p, ae_conj_period l one_ne_zero, h.2] with v o k h p
  obtain ⟨y, m', e'⟩ := (o p).length.mem
  obtain ⟨g, w, mw, ew, rfl⟩ := k (o p) y m' (by simpa)
  have : q w = q x := by simpa [div_eq_one] using u _ (div_mem mw m) (by simp [e, ew])
  exact isConj_iff.2 ⟨q g, by simp [← h p _ m' e', this]⟩

theorem image_stab : ∀ᵐ v, 0 < c.ord p v → q '' c.stab v = Subgroup.zpowers (f v) := by
  filter_upwards [ae_over c p, h.2] with v o h p
  obtain ⟨x, m, e⟩ := (o p).length.mem
  refine subset_antisymm (image_subset_iff.2 fun u k => ?_) (range_subset_iff.2 fun n => ⟨x ^ n, zpow_mem m n, by simp [h p x m e]⟩)
  refine ((o p).length.dvd u k).imp fun n d => .symm ?_
  simpa [h p x m e, div_eq_one] using h p (u / x ^ n * x) (mul_mem (div_mem k (zpow_mem m n)) m) (by simp [e, d])

end IsFrob
end GaussianFoundations.Crossings
