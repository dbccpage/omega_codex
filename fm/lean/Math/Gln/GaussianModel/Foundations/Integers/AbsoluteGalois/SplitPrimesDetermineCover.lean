import Gln.GaussianModel.Foundations.Integers.Periods
import Gln.GaussianModel.Foundations.Integers.Chebotarev
import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral

noncomputable section
namespace GaussianFoundations.Integers.Absolute
open Filter Topology Galois Places MeasureTheory Set
variable {Y Z : Flow} {ε : ℝ}

theorem dist_one_comm (x y : Z) : dist (x * y) 1 = dist (y * x) 1 := by
  rw [← dist_mul_right _ _ x, ← dist_mul_left x (y * x), mul_assoc, mul_one, one_mul]

def phaseOf (a : Y →ₜ* Z) : Y →ₜ* Z := .comp ⟨Z.phase, Z.continuous_phase⟩ a

theorem phaseOf_apply (a : Y →ₜ* Z) (y) : phaseOf a y = Z.real (-Z.pos (a y)) * a y := rfl

theorem eq_one_of_frobenius {p₀ : ℕ} {Fr : ℕ → Y} (euler : Zeros.EulerProducts p₀ Fr) (pos : ∀ p, Y.pos (Fr p) = Real.log p) (α β : Y →ₜ* Z)
    (a0 : ∀ y, Z.pos (α y) = 0) (b0 : ∀ y, Z.pos (β y) = 0)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, dist (β (Fr p)) 1 < δ → dist (α (Fr p)) 1 < ε) {g} (g0 : Y.pos g = 0) (e : β g = 1) :
    α g = 1 := by
  refine eq_of_forall_dist_le fun ε e0 => ?_
  obtain ⟨δ, d0, h⟩ := h (ε / 3) (by positivity)
  obtain ⟨r, r0, l⟩ := exists_between (show 0 < min (δ / 2) (ε / 3) by positivity)
  rw [lt_min_iff] at l
  let f y := max 0 (r - max |Y.pos y| (max (dist (β y) 1) |dist (α y) 1 - dist (α g) 1|))
  have near {y} (h : f y ≠ 0) : |Y.pos y| < r ∧ dist (β y) 1 < r ∧ |dist (α y) 1 - dist (α g) 1| < r := by simpa [f] using h
  have c : Continuous f := by fun_prop
  have s : HasCompactSupport f := .of_support_subset_isCompact (Y.isCompact_preimage_pos isCompact_Icc) fun _ h => abs_le.1 (near h).1.le
  have mass : 0 < ∫ y, f y := c.integral_pos_of_hasCompactSupport_nonneg_nonzero s (fun _ => le_max_left ..) (x := g) (by simpa [f, g0, e])
  have big := ((euler.2 f c s fun x y => by simp [f, add_comm, dist_one_comm (α x), dist_one_comm (β x)]).eventually_ne mass.ne').and
    ((tendsto_atTop_add_const_right _ (-r) tendsto_id).eventually (eventually_primesIn h (2 * r)))
  obtain ⟨n, back, ne, h⟩ := (((mapClusterPt_one_atTop_pow (G := Z.ker × Z.ker) (⟨_, a0 (Y.real 1)⟩, ⟨_, b0 (Y.real 1)⟩)).frequently
    (Metric.ball_mem_nhds _ r0)).and_eventually (tendsto_natCast_atTop_atTop.eventually big)).exists
  replace back : dist (α (Y.real 1) ^ n) 1 < r ∧ dist (β (Y.real 1) ^ n) 1 < r := max_lt_iff.1 back
  simp only [← map_pow, ← Y.real_nat_mul, mul_one] at back
  obtain ⟨p, m⟩ : ∃ p : Nat.Primes, f (Fr p * Y.real (-n)) ≠ 0 := by contrapose! ne; simp [ne]
  have tri (γ : Y →ₜ* Z) : |dist (γ (Fr p * Y.real (-n))) 1 - dist (γ (Fr p)) 1| ≤ dist (γ (Y.real n)) 1 :=
    (abs_dist_sub_le ..).trans_eq (by rw [← dist_mul_right _ _ (γ (Y.real n)), dist_comm, ← dist_mul_left (γ (Fr p)) _ 1]; simp [Y.real_neg])
  replace m := near m
  simp only [abs_lt, abs_le, Y.pos_mul, pos, Y.pos_real] at m tri
  have := h p (mem_primesIn.2 ⟨by simp only [id]; linarith, by simp only [id]; linarith⟩) (by linarith [tri β])
  linarith [tri α]

variable {L : Lin} [World L] {Θ : Theta L} {ι : Type} [Finite ι] {A B : Z → L.Sub ι} {Ω : SubField L}

variable (Θ) in
structure Equivariant (A : Z → L.Sub ι) : Prop where
  continuous : Continuous A
  injective : A.Injective
  act {Y : Flow} (M : Above Θ Y) : (∀ z, M.field (A z)) → ∀ w, ∃ u, Z.pos u = Y.pos w ∧ ∀ z, M.act w (A z) = A (z * u)

theorem Equivariant.exists_hom (h : Equivariant Θ A) (M : Above Θ Y) (m : ∀ z, M.field (A z)) :
    ∃ a : Y →ₜ* Z, (∀ w, Z.pos (a w) = Y.pos w) ∧ ∀ w z, M.act w (A z) = A (z * a w) := by
  choose a pos e using h.act M m
  refine ⟨⟨.mk' a fun v w => h.injective (by simpa [e] using M.act.mul_apply v w (m 1)), continuous_iff_continuousAt.2 fun w => ?_⟩, pos, e⟩
  have c : Continuous (A ∘ a) := (M.act.continuous (m 1)).congr (by simp [e])
  exact (Z.isCompact_preimage_pos (isCompact_closedBall (Y.pos w) 1)).tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset (Y.continuous_pos.tendsto w (Metric.closedBall_mem_nhds _ one_pos)) fun v k => by simpa [pos] using k)
    fun z _ k => h.injective (eq_of_nhds_neBot ((k.continuousAt_comp h.continuous.continuousAt).clusterPt.mono (c.tendsto w)))

theorem noSmallSubgroups_prod {G : Type} [Group G] [TopologicalSpace G] : NoSmallSubgroups G → NoSmallSubgroups (G × G) := fun ⟨V, n, h⟩ =>
  ⟨V ×ˢ V, prod_mem_nhds n n, fun S s => eq_bot_iff.2 fun _ m =>
    Prod.ext ((S.map_eq_bot_iff (f := .fst G G)).1 (h _ (image_subset_iff.2 fun _ m => (s m).1)) m)
      ((S.map_eq_bot_iff (f := .snd G G)).1 (h _ (image_subset_iff.2 fun _ m => (s m).2)) m)⟩

theorem Equivariant.exists_lie [Theory] [PrimeNumbers] [HasCopies L] (h : Equivariant Θ A) (k : Equivariant Θ B) (lie : Z.Lie)
    (gal : IsGaloisExt Θ.field Ω) (m : ∀ z, Ω (A z)) (n : ∀ z, Ω (B z)) :
    ∃ (Y : Flow) (M : Cover Θ Y), Y.Lie ∧ (∀ z, M.field (A z)) ∧ ∀ z, M.field (B z) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := gal
  obtain ⟨s, d⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨Y, N, -, mem⟩ := exists_cover_mem Θ.cover.toAbove E (X := Sum.elim (A ∘ s) (B ∘ s)) (by simp [m, n])
  replace m z : N.field (A z) := d.induction_on z ((N.field.closed ι).preimage h.continuous) fun i => mem (.inl i)
  replace n z : N.field (B z) := d.induction_on z ((N.field.closed ι).preimage k.continuous) fun i => mem (.inr i)
  obtain ⟨a, pos, ha⟩ := h.exists_hom N.toAbove m
  obtain ⟨b, -, hb⟩ := k.exists_hom N.toAbove n
  let f := a.prod b
  have ker {g} : g ∈ f.toMonoidHom.ker ↔ a g = 1 ∧ b g = 1 := Prod.ext_iff
  obtain ⟨M, mem, -⟩ := N.exists_quotient (Y.toQuotient f.toMonoidHom.ker (isClosed_singleton.preimage f.continuous)
    fun g e => by simp [← pos, ker.1 e])
  refine ⟨_, M, ?_, fun z => mem.2 ⟨m z, fun g e => ?_⟩, fun z => mem.2 ⟨n z, fun g e => ?_⟩⟩
  · exact noSmallSubgroups_of_injective ⟨QuotientGroup.kerLift f.toMonoidHom, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 f.continuous⟩
      (QuotientGroup.kerLift_injective _) (noSmallSubgroups_prod lie)
  all_goals simp [ha, hb, ker.1 (Flow.toQuotient_eq_one.1 e)]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

def splitting (D : PrimeDivisors L Nat.Primes) (A : Z → L.Sub ι) (p : Nat.Primes) : ℝ :=
  ∫ v, dist (val v (A (Z.real (-Real.log p)))) (val v (A 1)) ∂placesOver D p

theorem eventually_integral_lt {f : Nat.Primes → L.Place → ℝ} {C : ℝ} {P : Nat.Primes → Prop} (i : ∀ p, Integrable (f p) (placesOver D p))
    (b : ∀ p v, f p v ≤ C) (h : ∀ᶠ x in likely D, P x.1 → f x.1 x.2 ≤ 0) (e : 0 < ε) : ∀ᶠ p in cofinite, P p → ∫ v, f p v ∂placesOver D p < ε := by
  filter_upwards [(((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (likely_iff.1 h)).mul_const C).eventually_lt_const (u := ε) (by simpa)] with p l m
  have s := measurableSet_toMeasurable (placesOver D p) {v | ¬(P p → f p v ≤ 0)}
  refine (integral_mono (i p) ((integrable_const C).indicator s) fun v => le_indicator_apply (fun _ => b p v)
    fun n => not_not.1 (mt (subset_toMeasurable _ _ ·) n) m).trans_lt ?_
  rwa [integral_indicator_const _ s, measureReal_def, measure_toMeasurable]

variable [Theory] [ThetaPeriods] [HasCopies L]

theorem Equivariant.splitting_small (h : Equivariant Θ A) (M : Cover Θ Y) (m : ∀ z, M.field (A z)) {a : Y →ₜ* Z} (pos : ∀ w, Z.pos (a w) = Y.pos w)
    (act : ∀ w z, M.act w (A z) = A (z * a w)) {Fr : ℕ → Y} (log : ∀ p, Y.pos (Fr p) = Real.log p)
    (per : ∀ᶠ x in likely Θ.primes, ∃ u ∈ M.act.periods x.2, IsConj (Fr x.1) u) (e : 0 < ε) :
    (∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, dist (phaseOf a (Fr p)) 1 < δ → splitting Θ.primes A p < ε) ∧
      ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, splitting Θ.primes A p < δ → dist (phaseOf a (Fr p)) 1 < ε := by
  let d (p : Nat.Primes) (v : L.Place) := dist (val v (A (Z.real (-Real.log p)))) (val v (A 1))
  have i p : Integrable (d p) (placesOver Θ.primes p) := integrable_dist_val ..
  have s p : ∫ v, d p v ∂placesOver Θ.primes p = splitting Θ.primes A p := rfl
  have key : ∀ᶠ x in likely Θ.primes, ∃ g, Z.pos g = 0 ∧ dist g 1 = dist (phaseOf a (Fr x.1)) 1 ∧ d x.1 x.2 = dist (val x.2 (A g)) (val x.2 (A 1)) := by
    filter_upwards [per] with x ⟨u, per, c⟩
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    refine ⟨phaseOf a (w * Fr x.1 * w⁻¹), Z.pos_phase _, by rw [map_mul, dist_one_comm, ← map_mul, inv_mul_cancel_left], congrArg (dist · _) ?_⟩
    rw [← per _ _ (m _), act, phaseOf_apply, pos]; simp [log]
  constructor
  · obtain ⟨δ, d0, near⟩ := Metric.continuous_iff.1 h.continuous 1 _ (half_pos e)
    refine ⟨δ, d0, (eventually_integral_lt (f := fun p v => d p v - ε / 2) (P := fun p => dist (phaseOf a (Fr p)) 1 < δ)
      (fun p => (i p).sub (integrable_const _)) (fun _ _ => sub_le_sub_right (Galois.dist_le_card ..) _)
      (key.mono fun x ⟨g, _, r, q⟩ l => ?_) (half_pos e)).mono fun p k l => ?_⟩
    · linarith [near g (r ▸ l), (val x.2).dist_le (A g) (A 1)]
    · have := k l; simp [integral_sub (i p) (integrable_const _), s] at this; linarith
  · obtain ⟨δ, d0, near⟩ := exists_near_one h.continuous h.injective (Metric.ball_mem_nhds _ e)
    have d3 : 0 < δ / 3 := by positivity
    refine ⟨_, d3, (eventually_integral_lt (f := fun p v => 2 * δ / 3 - d p v) (P := fun p => ¬dist (phaseOf a (Fr p)) 1 < ε)
      (fun p => (integrable_const _).sub (i p)) (fun _ _ => sub_le_self _ dist_nonneg) ?_ d3).mono fun p k l => by_contra fun n => ?_⟩
    · filter_upwards [key, eventually_forall_dist Z.isCompact_ker h.continuous (fun u => M.unramified (m u) (m 1)) d3] with x ⟨g, g0, r, q⟩ defect n
      linarith [defect g g0, not_lt.1 (mt (near g g0) (r ▸ n : ¬dist g 1 < ε))]
    · have := k n; simp [integral_sub (integrable_const _) (i p), s] at this; linarith

theorem Equivariant.mem_of_splitting [PrimeNumbers] [HasFrobenius] (h : Equivariant Θ A) (k : Equivariant Θ B) (lie : Z.Lie)
    (gal : IsGaloisExt Θ.field Ω) (m : ∀ z, Ω (A z)) (n : ∀ z, Ω (B z)) (e : splitting Θ.primes A = splitting Θ.primes B) (z) :
    (Θ.field ⊔ fieldOf B) (A z) := by
  obtain ⟨Y, M, lie, m, n⟩ := h.exists_lie k lie gal m n
  obtain ⟨a, pa, ha⟩ := h.exists_hom M.toAbove m
  obtain ⟨b, pb, hb⟩ := k.exists_hom M.toAbove n
  obtain ⟨p₀, Fr, log, per, euler⟩ := HasFrobenius.out M lie
  refine M.facts.intermediate le_sup_left (sup_le M.le (fieldOf_le.2 ⟨M.act.constants_le, n⟩)) (m z) fun g fix => ?_
  have g0 := Y.mem_ker.1 g.2
  have b1 : b g = 1 := k.injective (by simpa [hb] using fix _ _ (SubField.sup_right (fieldOf_self B 1)))
  have := eq_one_of_frobenius euler log (phaseOf a) (phaseOf b) (fun _ => Z.pos_phase _) (fun _ => Z.pos_phase _) (fun ε e0 => by
    obtain ⟨η, p, h⟩ := (h.splitting_small M m pa ha log per e0).2
    obtain ⟨δ, q, k⟩ := (k.splitting_small M n pb hb log per p).1
    exact ⟨δ, q, (h.and k).mono fun _ h l => h.1 (e ▸ h.2 l)⟩) g0 (by simp [phaseOf_apply, b1])
  simp [ha, show a g = 1 by simpa [phaseOf_apply, pa, g0] using this]

end GaussianFoundations.Integers.Absolute
