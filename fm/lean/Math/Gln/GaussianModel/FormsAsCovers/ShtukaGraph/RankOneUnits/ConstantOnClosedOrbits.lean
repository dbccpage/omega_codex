import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.FlowRescalesDivisor
import Gln.GaussianModel.RankTwo.Square.Crossings.ValuesPerPrime
import Gln.GaussianModel.Foundations.Motives.Crossings.Main

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Galois Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Set
open Real (exp log)
open Grand (Auto)
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : Curve L Z} {ι κ : Type} [Finite ι] [Finite κ] {v v' : L.Place} {θ : Z} {p : Nat.Primes} {X : L.Sub ι}

variable (c) in
def Shares (v v' : L.Place) (θ : Z) : Prop := ∀ 𝒴 : c.Family, 𝒴.share v 1 = 𝒴.share v' θ

namespace Shares
variable (h : Shares c v v' θ)
include h

theorem dist_unit {X Y : L.Sub Unit} (x : c.Alg X) (y : c.Alg Y) : dist (val v X) (val v Y) = dist (val v' (c.tr θ X)) (val v' (c.tr θ Y)) := by
  obtain ⟨A, a, s⟩ := Class.closure_iff_seq.1 x; obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 y
  have s' := ((c.tr θ).tendsto_iff (.of_forall fun n => c.alg_of_expr (a n)) x).2 s
  have t' := ((c.tr θ).tendsto_iff (.of_forall fun n => c.alg_of_expr (b n)) y).2 t
  refine tendsto_nhds_unique ((((val v).continuous.tendsto _).comp s).dist (((val v).continuous.tendsto _).comp t))
    (((((val v').continuous.tendsto _).comp s').dist (((val v').continuous.tendsto _).comp t')).congr fun n => ?_)
  obtain ⟨g, o⟩ := exists_on_compl c.σ.countable ((A n).prod (B n))
  rw [Lax.map_prod] at o
  have := h ⟨Bool, fun i => perm g (bif i then A n else B n), fun i => c.C.expr_perm g (i.rec (b n) (a n)), fun i => by
    cases i
    · convert (On _).comap (f := .inr) o; ext; simp
    · convert (On _).comap (f := .inl) o; ext; simp⟩
  have : rk (val v (A n) ⊔ val v (B n)) = rk (val v' (c.tr θ (A n)) ⊔ val v' (c.tr θ (B n))) := by
    simpa [Curve.Family.share, Curve.Family.span, val_perm, ← Hom.map_sup, c.alg_of_expr (a n), c.alg_of_expr (b n)] using this
  simp [dist_eq_two_mul_excess, exc, this]

theorem rk_map (f : Mat ι κ) (x : c.Alg X) : rk ((val v X).map f) = rk ((val v' (c.tr θ X)).map f) := by
  have k : c.C (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have e (v : L.Place) (X : L.Sub ι) : 2 * rk ((val v X).map f) = dist (val v X) (val v (ker f)) + rk X - rk (ker f : L.Sub ι) := by
    rw [← (val v).rk_eq X, ← (val v).rk_eq (ker f), show val v (ker f) = ker f from (val_comap v f (Class.bot _)).trans (by rw [Lax.map_bot]), dist_eq_rk]
    linarith [rk_sup_add_inf (val v X) (ker f), rk_exact f (val v X)]
  suffices dist (val v X) (val v (ker f)) = dist (val v' (c.tr θ X)) (val v' (c.tr θ (ker f))) by
    rw [c.tr_const k] at this; linarith [e v X, e v' (c.tr θ X), c.rk_tr θ X]
  cases isEmpty_or_nonempty ι
  · rw [show X = ker f by ext x; simp [Subsingleton.elim x 0], dist_self, dist_self]
  obtain ⟨S, s, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on (ker f : L.Sub ι)))
  obtain ⟨Φ, p, m, o⟩ := c.C.ample.exists_packing ι s
  have n := c.C.neutral m; have φ := c.alg_of_const m
  have tr {W : L.Sub ι} (z : c.Alg W) : c.tr θ (pack Φ W) = pack Φ (c.tr θ W) := by
    rw [pack, pack, (c.tr θ).map_map _ (Class.inf _ φ (Class.comap _ z)), (c.tr θ).map_inf φ (Class.comap _ z), (c.tr θ).map_comap _ z, c.tr_const m]
  have := h.dist_unit (Class.pack _ φ x) (Class.pack _ φ (c.alg_of_const k))
  rwa [tr x, tr (c.alg_of_const k), RankTwoForms.Square.dist_val_pack p n (On.indep_compl a o) (On.indep_compl b o),
    RankTwoForms.Square.dist_val_pack p n (On.indep_compl (c.on_tr θ a) o) (On.indep_compl (c.on_tr θ b) o), div_left_inj' (mod_cast Nat.card_pos.ne')] at this

end Shares

variable [MovingDivisors c] [Graphs c] [GraphBoxes c] [Crossings.Arith c]

variable (c p) in
theorem exists_gauge {x : ℝ} (l : 1 < x) : ∃ X : L.Sub (Unit ⊕ Unit), (c.Alg X ∧ Bdl X) ∧ ∃ β > 0, ∀ u v, Over c p v →
    (∀ a ∈ Ico 0 (log p * c.ord p v * Z.exp u), tailOf (.fst + .snd) (c.tr u X) v a = β) ∧
      tailOf (.fst + .snd) (c.tr u X) v (log p * c.ord p v * (x * Z.exp u)) = 0 := by
  have lp := Crossings.log_pos p
  obtain ⟨δ, pos, small, lt⟩ := ((eventually_lt_nhds (show (0 : ℝ) < log p / 4 by positivity)).and (ContinuousAt.eventually_lt
    (f := fun δ => exp δ * (δ + (δ + 1 * exp δ))) (g := fun _ => x) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  have h : 0 ≤ δ + 1 * exp δ := by positivity
  have m h t : Rules.mass (disc Z h δ t) = 2 * δ * h := by rw [mass_intervalSlab] <;> linarith
  obtain ⟨F, w⟩ := (Cross.wide_gt (C := c.square) (2 * δ * δ + 2 * δ * (δ + 1 * exp δ))).exists
  have W := F.width_pos
  have A t := plain_disc (δ := δ) (t := t) F h; have B t := plain_disc (δ := δ) (t := t) F pos.le
  refine ⟨_, ⟨Class.prod _ (A (log p)).1 (B 0).1, Bdl.prod (A _).2.1 (B _).2.1⟩, 2 * δ * δ / F.width, by positivity, fun u v o => ?_⟩
  rw [(c.tr u).map_prod (A _).1 (B _).1, tr_disc F h, tr_disc F pos.le, add_zero, Flow.exp]
  generalize Z.pos u = t
  have a : IsProfile (disc Z _ δ (t + log p)) := isProfile_band h; have b : IsProfile (disc Z δ δ t) := isProfile_band pos.le
  have k : Rules.mass (disc Z δ δ t ⊔ disc Z (δ + 1 * exp δ) δ (t + log p)) ≤ F.width := by
    linarith [Rules.mass_sup_add_inf b a, Rules.mass_nonneg (b.inf a), m δ t, m (δ + 1 * exp δ) (t + log p)]
  have e d : tailOf (.fst + .snd) ((F.K (disc Z (δ + 1 * exp δ) δ (t + log p))).prod (F.K (disc Z δ δ t))) v d =
      c.crossTail (disc Z δ δ t) (disc Z (δ + 1 * exp δ) δ (t + log p)) v d / F.width := by
    have q := excAt_kernel (v := v) (a := d) F b a k
    simp only [excessAtDepth, Nat.card_unique, Nat.cast_one] at q
    rw [eq_div_iff W.ne']; linarith [rk_K_eq F b ((m ..).trans_le (le_of_add_le_of_nonneg_left w.le (by positivity)))]
  simp only [e]
  refine ⟨fun d i => by rw [vanishes_disc o.toIsLimit pos.le zero_le_one lp.ne' d (by rwa [← log_mul_ord, one_mul]), m], ?_⟩
  rw [← o.real_Ioo (r := log p / 2) ⟨by positivity, by linarith⟩, bound_disc o.toIsLimit pos.le h (by linarith) (by linarith) lt, zero_div]

omit [MovingDivisors c] [Graphs c] [GraphBoxes c] [Crossings.Arith c] in
theorem isShift_tr (c : Curve L Z) (θ : Z) : Graphs.IsShift ((c.tr θ).restrict (inf_le_left (b := Bdl))) where
  bdl m := m.2
  isBundleCondition m := (c.bundle_translate_and_height m.1 m.2 θ).1
  copy g X m := ⟨⟨c.alg_perm.2 m.1, by simpa using m.2⟩, c.tr_perm θ g X⟩
  packing ι _ _ := (c.C.ample.exists_packing ι countable_empty).imp fun _ k =>
    ⟨k.1, c.C.neutral k.2.1, ⟨c.alg_of_const k.2.1, c.finiteHeight_of_const k.2.1⟩, c.tr_const (u := θ) k.2.1⟩

omit [MovingDivisors c] [Graphs c] [GraphBoxes c] [Crossings.Arith c] in
theorem Shares.twin (h : Shares c v v' θ) {F F' : L.Sheaf ι} : Twin ((c.tr θ).restrict (inf_le_left (b := Bdl))) F F' → share F v = share F' v' := by
  rintro ⟨_, _, X, f, x, rfl, rfl⟩
  rw [share_map v f x.2, h.rk_map f x.1]; exact (share_map v' f (c.bundle_translate_and_height x.1 x.2 θ).1).symm

omit [MovingDivisors c] [Graphs c] [GraphBoxes c] [Crossings.Arith c] in
theorem twin_tr (θ : Z) (f : Mat ι κ) (x : c.Alg X ∧ Bdl X) : Twin ((c.tr θ).restrict (inf_le_left (b := Bdl))) ((sheaf X).map f) ((sheaf (c.tr θ X)).map f) :=
  ⟨ι, ‹_›, X, f, x, rfl, congrArg (fun X : L.Sub ι => (sheaf X).map f) rfl⟩

variable (c p) in
theorem exists_crosses : ∃ Y : L.Sub (Unit ⊕ Unit), (c.Alg Y ∧ Bdl Y) ∧ ∃ t, ∀ z v, Over c p v → Graphs.Crosses ((sheaf (c.tr z Y)).map (.fst + .snd)) t v := by
  obtain ⟨Y, y, β, pos, g⟩ := exists_gauge c p one_lt_two
  refine ⟨Y, y, β / 2, fun z v o => ?_⟩
  have := o.ord_pos o.length; have := Z.exp_pos z; have := Crossings.log_pos p
  obtain ⟨n, l⟩ := exists_nat_ge (log p * c.ord p v * (2 * Z.exp z))
  rw [Graphs.Crosses, ← tailOf_eq _ (c.bundle_translate_and_height y.1 y.2 z).1, (g z v o).1 0 ⟨le_rfl, by positivity⟩]
  exact ⟨by linarith, n, by linarith [antitone_tailOf (.fst + .snd) (c.tr z Y) v l, (g z v o).2]⟩

theorem Shares.exists_ratio (h : Shares c v v' θ) (o : Over c p v) (o' : Over c p v') : ∃ r > (0 : ℝ), ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X},
    c.Alg X ∧ Bdl X → ∀ b, tailOf f X v (r * b) = tailOf f (c.tr θ X) v' b := by
  obtain ⟨Y, y, t, cross⟩ := exists_crosses c p
  have one := cross 1 v o; rw [c.tr_one] at one
  have tw := twin_tr θ (.fst + .snd) y; have two := cross θ v' o'
  have := (isShift_tr c θ).exists_ratio (v := v) (v' := v') (fun t => h.twin t) tw one two
  obtain ⟨r, r0, k⟩ := this
  refine ⟨r, r0, ?_⟩
  intro ι κ _ _ f X x b
  have := k (twin_tr θ f x) b
  simpa only [tailOf_eq f x.2, tailOf_eq f (c.bundle_translate_and_height x.1 x.2 θ).1] using this

theorem Shares.tail_eq (h : Shares c v v' θ) (o : Over c p v) (o' : Over c p v') (f : Mat ι κ) (x : c.Alg X ∧ Bdl X) (a : ℝ) :
    tailOf f X v (a * c.ord p v) = tailOf f (c.tr θ X) v' (Z.exp θ * a * c.ord p v') := by
  have lp := Crossings.log_pos p; have u := o.ord_pos o.length; have u' := o'.ord_pos o'.length; have e := Z.exp_pos θ
  obtain ⟨r, r0, k⟩ := h.exists_ratio o o'
  have both {t : ℝ} (l : 1 < t) : c.ord p v ≤ r * (Z.exp θ * c.ord p v') * t ∧ r * (Z.exp θ * c.ord p v') ≤ c.ord p v * t := by
    obtain ⟨Y, y, β, pos, g⟩ := exists_gauge c p l
    have a := g 1 v o; have b := g θ v' o'; have := one_pos.trans l
    simp only [c.tr_one, Flow.exp_one, mul_one] at a
    constructor <;> by_contra! n
    · exact pos.ne' ((a.1 _ ⟨by positivity, by nlinarith⟩).symm.trans ((k _ y _).trans b.2))
    refine pos.ne' ((b.1 (log p * c.ord p v * t / r) ⟨by positivity, (div_lt_iff₀ r0).2 (by nlinarith)⟩).symm.trans ?_)
    rw [← k _ y, mul_div_cancel₀ _ r0.ne', a.2]
  have lim {a b : ℝ} (h : ∀ t > 1, a ≤ b * t) : a ≤ b :=
    (ge_of_tendsto ((continuous_const_mul b).continuousWithinAt (s := Ioi 1) (x := 1)) (eventually_mem_nhdsWithin.mono h)).trans_eq (mul_one b)
  rw [← k f x, (lim fun _ l => (both l).1).antisymm (lim fun _ l => (both l).2)]; congr 1; ring

theorem mul_le_of_slices {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure ℝ} [SFinite ν] {S : Set (Ω × ℝ)} (m : MeasurableSet S)
    {N e : ℝ≥0∞} (h : ∀ᵐ v ∂μ, ν (Prod.mk v ⁻¹' S) = N) (k : ∀ t, μ ((·, t) ⁻¹' S) ≤ e) : N * μ univ ≤ e * ν univ := by
  rw [← lintegral_const, ← lintegral_congr_ae h, ← Measure.prod_apply m, Measure.prod_apply_symm m, ← lintegral_const]
  exact lintegral_mono k

theorem min_le_of_slices {Ω : Type} [MeasurableSpace Ω] {μ μ' : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (z : ν univ ≠ 0) {S : Set (Ω × ℝ)} (m : MeasurableSet S) {N e : ℝ≥0∞} (h : ∀ᵐ v ∂μ, ν (Prod.mk v ⁻¹' S) = N) (h' : ∀ᵐ v ∂μ', ν (Prod.mk v ⁻¹' S) = N)
    (k : ∀ t, μ ((·, t) ⁻¹' S) ≤ e) (k' : ∀ t, μ' ((·, t) ⁻¹' Sᶜ) ≤ e) : min (μ univ) (μ' univ) ≤ e + e := by
  have x := mul_le_of_slices m h k
  have y := mul_le_of_slices (N := ν univ - N) m.compl (h'.mono fun v e => by
    rw [preimage_compl, measure_compl (measurable_prodMk_left m) (measure_ne_top ν _), e]) k'
  refine (ENNReal.mul_le_mul_iff_left z (measure_ne_top ν _)).1 ?_
  calc _ ≤ (N + (ν univ - N)) * min (μ univ) (μ' univ) := by rw [mul_comm]; gcongr; exact le_add_tsub
    _ ≤ N * μ univ + (ν univ - N) * μ' univ := by rw [add_mul]; gcongr <;> simp
    _ ≤ _ := by rw [add_mul]; exact add_le_add x y

variable (c p) in
def deep (A : L.Sub (Unit ⊕ Unit)) (a : ℝ) : Set (L.Place × ℝ) := {x | 1 / 2 < tailOf .snd (c.tr (Z.real x.2) A) x.1 (exp x.2 * a * c.ord p x.1)}

omit [Crossings.Arith c] in
theorem measurableSet_deep (A a) : MeasurableSet (deep c p A a) := by
  have := measurable_ord c p
  have k := measurable_uncurry_of_continuous_of_measurable (u := fun t (x : L.Place × ℝ) => tailOf .snd (c.tr (Z.real t) A) x.1 x.2)
    (fun x => (continuous_tailOf .snd x.1 x.2).comp ((c.continuous_tr A).comp Z.isometry_real.continuous)) fun _ => by fun_prop
  have m : Measurable fun x : L.Place × ℝ => (x.2, x.1, exp x.2 * a * c.ord p x.1) := by fun_prop
  have := measurableSet_lt (measurable_const (a := 1 / 2)) (k.comp m)
  simpa only [deep, Function.comp_apply, Function.uncurry_apply_pair] using this

variable (c p) in
def IsCyclic : Prop := ∀ᵐ v, 0 < c.ord p v → ∃ w : c.Periodic, w.place = v ∧ Z.pos w.period = log p

theorem Shares.deep_iff (s : Shares c v v' θ) (o : Over c p v) (o' : Over c p v') {A} (h : Plain c A) (a t) :
    (v, t) ∈ deep c p A a ↔ (v', t + Z.pos θ) ∈ deep c p A a := by
  have e := congrArg (c.tr (Z.real (t + Z.pos θ)) ·) (h.2.2 (Z.real t * θ * (Z.real (t + Z.pos θ))⁻¹) (by simp))
  simp only [c.tr_tr, inv_mul_cancel_right] at e
  simp only [deep, mem_ofPred_eq]
  rw [s.tail_eq o o' _ ⟨c.alg_tr _ h.1, (c.bundle_translate_and_height h.1 h.2.1 _).1⟩, c.tr_tr, e, Flow.exp, Real.exp_add, ← mul_assoc, mul_comm (exp t)]

theorem exists_time (zeros : c.Zeros) (per : IsCyclic c p) {A} (h : Plain c A) (a) :
    ∃ N, ∀ᵐ v, 0 < c.ord p v → volume.restrict (Ioc 0 (log p)) (Prod.mk v ⁻¹' deep c p A a) = N := by
  have lp := Crossings.log_pos p
  have good : ∀ᵐ v, 0 < c.ord p v → ∃ w : c.Periodic, w.place = v ∧ Z.pos w.period = log p ∧ Over c p w.place := by
    filter_upwards [ae_over c p, per] with v o k z
    obtain ⟨w, e, l⟩ := k z
    exact ⟨w, e, l, e ▸ o z⟩
  obtain ⟨w, -, ℓ, o₀⟩ := let k := ((frequently_ord c p).and_eventually good).exists.choose_spec; k.2 k.1
  have q : Function.Periodic (fun t => (w.place, t) ∈ deep c p A a) (log p) := fun t => by
    have s : Shares c w.place w.place w.period := fun 𝒴 => by simpa using (𝒴.share_mul (w.stab_eq.ge (Subgroup.mem_zpowers _)) 1).symm
    rw [← ℓ]; exact propext (s.deep_iff o₀ o₀ h a t).symm
  refine ⟨volume (Prod.mk w.place ⁻¹' deep c p A a ∩ Ioc 0 (0 + log p)), good.mono fun v g z => ?_⟩
  obtain ⟨u, rfl, l, o⟩ := g z
  obtain ⟨θ, k⟩ := zeros.orbit u w (l.trans ℓ.symm)
  have s : Shares c u.place w.place θ := fun 𝒴 => by simpa using k 𝒴 1
  have e := (isAddFundamentalDomain_Ioc lp (Z.pos θ)).measure_set_eq (isAddFundamentalDomain_Ioc lp 0) (A := Prod.mk w.place ⁻¹' deep c p A a)
    (measurable_prodMk_left (measurableSet_deep A a)) fun j => Set.ext fun t => (q.map_vadd_zmultiples j t).to_iff
  rw [← e, ← measure_preimage_add_right volume (Z.pos θ), Measure.restrict_apply' measurableSet_Ioc]
  congr 1; ext t; simp [s.deep_iff o o₀ h a t]

variable (c) in
def IsSteady (V : L.Div) : Prop := ∀ ε > 0, ∃ A, Plain c A ∧ ∀ t, ∃ x : Auto L, dist (c.tr (Z.real t) A) x.1.graph ≤ ε ∧ HasZeros ε (exp t • V) x

theorem withDensity_le {Ω : Type} [MeasureSpace Ω] {S T : Set Ω} (m : MeasurableSet S) {f g : Ω → ℝ} (i : Integrable g) (n : 0 ≤ g)
    (h : ∀ᵐ v, v ∈ S → f v ≤ g v) : (volume.restrict T).withDensity (fun v => .ofReal (f v)) S ≤ .ofReal (∫ v, g v) := by
  grw [ofReal_integral_eq_lintegral_ofReal i (.of_forall n), withDensity_apply _ m, ← lintegral_indicator m, setLIntegral_le_lintegral]
  exact lintegral_mono_ae (h.mono fun v h => indicator_apply_le' (fun i => ENNReal.ofReal_le_ofReal (h i)) fun _ => bot_le)

theorem IsSteady.le_or_le {V : L.Div} (h : IsSteady c V) (n : 0 ≤ V) (zeros : c.Zeros) (per : IsCyclic c p) {a : ℝ} (z : 0 ≤ a) :
    (∀ᵐ v, 0 < c.ord p v → a * c.ord p v ≤ order V v) ∨ ∀ᵐ v, 0 < c.ord p v → order V v ≤ a * c.ord p v := by
  have lp := Crossings.log_pos p; have mo := measurable_ord c p; have mv : Measurable (order V) := measurable_order V
  have io := integrable_ord c p; have iv : Integrable (order V) := integrable_order V
  have mo' := measurableSet_lt (measurable_const (a := 0)) mo
  let μ (s : ℝ) : Measure L.Place := (volume.restrict {v | 0 < c.ord p v}).withDensity fun v => .ofReal (s * (a * c.ord p v - order V v))
  have fin s : IsFiniteMeasure (μ s) := isFiniteMeasure_withDensity_ofReal (((io.const_mul a).sub iv).const_mul s).restrict.2
  suffices min (μ 1 univ) (μ (-1) univ) = 0 by
    have k s (e : μ s univ = 0) : ∀ᵐ v, 0 < c.ord p v → s * (a * c.ord p v - order V v) ≤ 0 :=
      (ae_restrict_iff' mo').1 (((withDensity_eq_zero_iff (by fun_prop)).1 (Measure.measure_univ_eq_zero.1 e)).mono fun _ => ENNReal.ofReal_eq_zero.1)
    exact (min_eq_bot.1 this).imp (fun e => (k _ e).mono fun _ h o => by linarith [h o]) fun e => (k _ e).mono fun _ h o => by linarith [h o]
  have lim : Continuous fun ε : ℝ => ENNReal.ofReal (36 * ε * ddeg V) + .ofReal (36 * ε * ddeg V) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop)).add (ENNReal.continuous_ofReal.comp (by fun_prop))
  refine le_zero_iff.1 ((ge_of_tendsto (lim.continuousWithinAt (s := Ioi 0) (x := 0)) ?_).trans_eq (by simp))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by simp)] with ε e
  obtain ⟨A, plain, h⟩ := h ε e.1
  obtain ⟨N, time⟩ := exists_time zeros per plain a
  have k s : ∀ᵐ v ∂μ s, _ := (withDensity_absolutelyContinuous ..).ae_le ((ae_restrict_iff' mo').2 time)
  have m := measurableSet_deep (c := c) (p := p) A a
  suffices small : ∀ t, μ 1 ((·, t) ⁻¹' deep c p A a) ≤ .ofReal (36 * ε * ddeg V) ∧ μ (-1) ((·, t) ⁻¹' (deep c p A a)ᶜ) ≤ .ofReal (36 * ε * ddeg V) from
    min_le_of_slices (by simpa) m (k 1) (k (-1)) (small · |>.1) (small · |>.2)
  intro t
  obtain ⟨x, d, h⟩ := h t
  have t0 := Real.exp_pos t; have b := (c.bundle_translate_and_height plain.1 plain.2.1 (Z.real t)).1
  obtain ⟨cork, l⟩ := h.median (smul_div_nonneg t0.le n) e.2 b d
  rw [map_smul, smul_eq_mul, mul_left_comm, ← div_le_iff₀' t0, ← integral_div] at l
  have i := ((integrable_quantile cork).sub (integrable_order (exp t • V))).abs.div_const (exp t)
  refine ⟨(withDensity_le (measurable_prodMk_right m) i (fun _ => by dsimp; positivity) ?_).trans (ENNReal.ofReal_le_ofReal l),
    (withDensity_le (measurable_prodMk_right m.compl) i (fun _ => by dsimp; positivity) ?_).trans (ENNReal.ofReal_le_ofReal l)⟩
  all_goals
    filter_upwards [ae_lt_quantile_iff ((sheaf (c.tr (Z.real t) A)).map .snd), order_smul n t0.le] with v q o mem
    have := ord_nonneg c p v
    simp only [mem_preimage, mem_compl_iff, deep, mem_ofPred_eq, tailOf_eq _ b, ← q _ cork (exp t * a * c.ord p v) (by positivity)] at mem
    rw [le_div_iff₀ t0, Pi.sub_apply, o, le_abs]
    first | exact .inl (by linarith) | exact .inr (by linarith)

end FormsAsCovers.Graph.Base
