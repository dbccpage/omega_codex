import Gln.GaussianModel.Foundations.Motives.FlagCodes.HighProbability
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Defs
import Gln.GaussianModel.Foundations.Motives.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms
import Gln.GaussianModel.Foundations.Motives.Reductions.Order
import Gln.GaussianModel.Foundations.Motives.FlagCodes.LimitGroup

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set Galois GaussianFoundations.Flag
open Integers (PrimePlace placesOver Acts locDist)
variable {L : Lin} [World L] {Z : Flow} {N : SubField L} (ρ : Acts Z N) {y z : L.SubspaceFlag} {u u' : Z} {ε : ℝ}

open Classical in
def move (u : Z) (y : L.SubspaceFlag) : L.SubspaceFlag := if h : y.In (N ·) then ⟨fun t => ρ u (y t), fun _ _ l => (ρ u).mono (h _) (h _) (y.antitone l),
  y.law, inferInstance, y.law_univ, fun t => (y.law_Ici t).trans ((ρ u).rk_eq (h t)).symm, y.memLp⟩ else y

variable {ρ}

theorem move_apply (h : y.In (N ·)) (t) : move ρ u y t = ρ u (y t) := by rw [move, dif_pos h]; rfl
theorem move_in (h : y.In (N ·)) : (move ρ u y).In (N ·) := fun t => move_apply h t ▸ ρ.mem u (h t)

theorem move_move (h : y.In (N ·)) : move ρ u' (move ρ u y) = move ρ (u * u') y :=
  Flag.ext fun t => by rw [move_apply (move_in h), move_apply h, move_apply h, ρ.mul_apply _ _ (h t)]

theorem law_move (h : y.In (N ·)) : (move ρ u y).law = y.law := law_eq _ fun t => by rw [move_apply h, law_Ici]; exact ((ρ u).rk_eq (h t)).symm

theorem d2_move (h : y.In (N ·)) (k : z.In (N ·)) : d2 (move ρ u y) (move ρ u z) = d2 y z := by
  rw [d2, d2, joint_eq _ _ (J := joint y z) fun s t => ?_]
  rw [joint_quadrant, move_apply h, move_apply k]
  exact ((ρ u).rk_eq (N.inf (h s) (k t))).symm.trans (congrArg rk ((ρ u).map_inf (h s) (k t)))

theorem smul_in (ρ : Acts Z N) (h : y.In (N ·)) (τ : Aut L) : (τ • y).In (N ·) := fun t => N.map (N.inf (N.comap (h t)) (ρ.constants_le τ.2.1))

theorem move_smul (h : y.In (N ·)) (τ : Aut L) : move ρ u (τ • y) = τ • move ρ u y := Flag.ext fun t => by
  have g : N (Aut.graph τ) := ρ.constants_le τ.2.1
  rw [move_apply (smul_in ρ h τ), Aut.smul_apply, Aut.smul_apply, move_apply h]
  refine ((ρ u).map_map _ (N.inf (N.comap (h t)) g)).trans (congrArg _ (((ρ u).map_inf (N.comap (h t)) g).trans ?_))
  exact congrArg₂ _ ((ρ u).map_comap _ (h t)) (ρ.const u τ.2.1)

theorem exists_steps (ρ : Acts Z N) (h : y.In (N ·)) (e : 0 < ε) : ∃ z : L.SubspaceFlag, z.In (N ·) ∧ z.IsFinite ∧ d2 z y ≤ ε ∧ ∃ b > 0, z.LawSupportedIn (Icc (-b) b) ∧
    ∃ δ > 0, ∀ (u) (d : L.Sub Unit → L.Sub Unit → ℝ), (∀ X Y, d X Y ≤ dist X Y) → (∀ t, d (z t) (ρ u (z t)) ≤ δ) →
      (b - -b) * (2 * ∫ t, d (z t) (move ρ u z t)) ≤ ε ^ 2 := by
  obtain ⟨z, f, d, -, -, i⟩ := exists_isFinite y e
  have n := i _ (isLat_class N.toClass) h
  obtain ⟨S, s⟩ := f.exists_finset_lawSupportedIn
  obtain ⟨b, p, l⟩ := S.finite_toSet.isBounded.subset_closedBall_lt 0 0
  have s : z.LawSupportedIn (Icc (-b) b) := s.mono (by simpa [Real.closedBall_eq_Icc] using l)
  refine ⟨z, n, f, d, b, p, s, ε ^ 2 / (8 * b ^ 2), by positivity, fun u d l k => ?_⟩
  suffices ∫ t, d (z t) (move ρ u z t) ≤ (b + b) * (ε ^ 2 / (8 * b ^ 2)) by rw [sub_neg_eq_add]; grw [this]; field_simp; norm_num
  by_cases i : Integrable fun t => d (z t) (move ρ u z t)
  swap; · rw [integral_undef i]; positivity
  refine (integral_mono (g := (Icc (-b) b).indicator fun _ => ε ^ 2 / (8 * b ^ 2)) i (by simp [integrable_indicator_iff]) fun t => ?_).trans_eq
    (by simp [p.le])
  rw [lawSupportedIn_Icc_iff] at s
  simp only [move_apply n, indicator_apply]; split_ifs with m
  · exact k t
  refine (l ..).trans ?_
  obtain m | m := not_and_or.1 m
  · simp [top_unique (s.1 ▸ z.antitone (le_of_not_ge m))]
  · simp [s.2 t (not_le.1 m)]

theorem lawSupportedIn_move {S} (h : y.In (N ·)) (s : y.LawSupportedIn S) : (move ρ u y).LawSupportedIn S := by rwa [LawSupportedIn, law_move h]

theorem continuous_move (h : y.In (N ·)) : Continuous fun u => Sq.mk (move ρ u y) := Metric.continuous_iff'.2 fun a ε e => by
  obtain ⟨z, n, f, d, b, p, s, δ, q, k⟩ := exists_steps ρ (move_in (ρ := ρ) (u := a) h) (ε := ε / 4) (by positivity)
  filter_upwards [((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually ((f.eventually_all (p := fun X u => dist (ρ u X) X < δ)).2 (forall_mem_range.2 fun t =>
    Metric.tendsto_nhds.1 ((ρ.continuous (n t)).tendsto' 1 _ (ρ.one_apply (n t))) δ q))] with u c
  have l := k (a⁻¹ * u) dist (fun _ _ => le_rfl) fun t => (dist_comm ..).trans_le (c _ ⟨t, rfl⟩).le
  rw [(integrates_dist ..).eq] at l
  have := le_of_sq_le_sq ((d2_sq_le_dist s (lawSupportedIn_move (ρ := ρ) (u := a⁻¹ * u) n s)).trans (by nlinarith : _ ≤ (ε / 4) ^ 2)) (by positivity)
  have m := d2_move (ρ := ρ) (u := a⁻¹ * u) n (move_in (ρ := ρ) (u := a) h)
  rw [move_move h, mul_inv_cancel_left] at m
  have t := dist_triangle4 (Sq.mk (move ρ a y)) ⟨z⟩ ⟨move ρ (a⁻¹ * u) z⟩ ⟨move ρ u y⟩
  rw [dist_comm]; simp only [Sq.dist_eq] at t ⊢; linarith [d2_comm z (move ρ a y)]

theorem continuous_smul {X : Type*} [TopologicalSpace X] {τ : X → Aut L} {y : X → L.SubspaceFlag} (h : IsLocallyConstant τ) (c : Continuous fun x => Sq.mk (y x)) :
    Continuous fun x => Sq.mk (τ x • y x) := Metric.continuous_iff'.2 fun a ε e => by
  filter_upwards [h.eventually_eq a, Metric.continuous_iff'.1 c a ε e] with x e d; simpa [e] using d

variable (Z) in
structure Line where
  toFun : ℝ → Z
  continuous : Continuous toFun
  add (s t) : toFun (s + t) = toFun s * toFun t
  pos (ξ) : Z.pos (toFun ξ) = ξ

namespace Line
variable (l : Line Z)

def colours : Z →* Z.ker × Z.ker :=
  let c : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  c.prod (c.comp (.mk' (fun z => l.toFun (Z.pos z)) (by simp [l.add])))

def group : Subgroup (Z.ker × Z.ker) := l.colours.range.topologicalClosure

instance : CompactSpace l.group := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

def hom : Z →ₜ* l.group := ⟨l.colours.codRestrict _ fun z => subset_closure ⟨z, rfl⟩, .subtype_mk (.prodMk (Z.continuous_phase.subtype_mk _)
  ((Z.continuous_phase.comp (l.continuous.comp Z.continuous_pos)).subtype_mk _)) _⟩

theorem denseRange : DenseRange l.hom := Subtype.dense_iff.2 (closure_mono fun _ ⟨z, e⟩ => ⟨_, ⟨z, rfl⟩, e⟩)

variable (ρ) in
def Holds (Y : ℝ → L.SubspaceFlag) : Prop := (Y 0).In (N ·) ∧ ∀ ξ, move ρ (l.toFun ξ) (Y 0) = Y ξ

end Line

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} (T : CurveInverseLimit F ρ) {l : Line Z} {γ : GalQ →* Aut L}

def arm (γ : GalQ →* Aut L) (y : L.SubspaceFlag) (g : l.group) : L.SubspaceFlag := γ (T.galois g.1.1) • move ρ (g.1.2 / g.1.1) y

theorem continuous_mk_arm (c : IsLocallyConstant γ) (h : y.In (N ·)) : Continuous fun g : l.group => Sq.mk (arm T γ y g) :=
  continuous_smul (c.comp_continuous (by fun_prop)) ((continuous_move h).comp (f := fun g : l.group => (g.1.2 / g.1.1 : Z)) (by fun_prop))

theorem arm_hom_eq_smul_move (u) : arm T γ y (l.hom u) = γ (T.galois u) • move ρ (l.toFun (Z.pos u) / u) y := by
  change γ (T.galois (Z.phase u)) • move ρ (Z.phase (l.toFun (Z.pos u)) / Z.phase u) y = _
  have e t : T.galois (Z.real t) = 1 := by simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => T.galois (Z.real t)) (by fun_prop) t 0
  rw [← map_div]; simp [Z.phase_apply, l.pos, -map_div, e]

variable (D) in
def smallThicknessLargePrimeFilter : Filter ((ℝ × Nat.Primes) × L.Place) := probably ((𝓝[>] 0).curry cofinite) (placesOver D ·.2)

variable (D) in
abbrev thinDist (x : (ℝ × Nat.Primes) × L.Place) : L.SubspaceFlag → L.SubspaceFlag → ℝ := rampDist x.2 (x.1.1 * Real.log x.1.2 * D.ord x.1.2 x.2)

variable [Averages L]

theorem abs_rampDist_sub (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ rampDist v a y y' + rampDist v a z z' := by
  have t := rampDist_triangle (L := L) v a; have c := rampDist_comm (L := L) v a
  rw [abs_le]; constructor <;> linarith [t y y' z, t y' z' z, t y' y z', t y z z', c y y', c z z']

theorem abs_rampDist_sub_le (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ d2 y y' + d2 z z' :=
  (abs_rampDist_sub ..).trans (add_le_add (rampDist_le_l2Dist ..) (rampDist_le_l2Dist ..))

theorem integrable_rampDist (p Δ) (y z : L.SubspaceFlag) : Integrable (fun v => rampDist v (Δ * D.ord p v) y z) (placesOver D p) :=
  .of_bound (measurable_id.rampDist ((Places.measurable_order _).const_mul Δ)).aestronglyMeasurable (d2 y z)
    (.of_forall fun _ => by simpa [abs_of_nonneg] using rampDist_le_l2Dist ..)

theorem smallThicknessLargePrimeFilter_typical (y z : L.SubspaceFlag) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, |d2 y z - thinDist D x y z| ≤ 5 * ε := by
  obtain ⟨y', s, a, -⟩ := exists_simple y e
  obtain ⟨z', s', b, -⟩ := exists_simple z e
  refine probably_iff.2 fun c k => eventually_curry_iff.2 (eventually_nhdsWithin_of_forall fun h (p : 0 < h) => ?_)
  have t (C : ℝ) := (tendsto_const_nhds (x := C).div_atTop (Integers.tendsto_log_prime.const_mul_atTop p)).sqrt
  filter_upwards [((t (2 * y'.height.toReal)).add (t (2 * z'.height.toReal))).eventually_le_const (u := ε * c) (by simp; positivity)] with q l
  have := d2_le_integral_rampDist D q (mul_pos p (Integers.log_prime_pos q)) s.height_ne_top s'.height_ne_top
  have i := integrable_rampDist (D := D) q (h * Real.log q) y' z'
  refine markov ((integrable_const (d2 y' z')).sub i) e (by rw [integral_sub' (integrable_const _) i, integral_const, probReal_univ, one_smul]; linarith)
    (.of_forall fun v => ⟨sub_nonneg.2 (rampDist_le_l2Dist ..), fun l => ?_⟩)
  rw [Pi.sub_apply] at l
  rw [abs_of_nonneg (sub_nonneg.2 (rampDist_le_l2Dist ..))]
  linarith [le_of_abs_le (abs_rampDist_sub_le v (h * Real.log q * D.ord q v) y' z' y z), d2_triangle y y' z, d2_triangle y' z' z, d2_comm y y']

variable [Stepanov L]

theorem smallThicknessLargePrimeFilter_orbit (h : y.In (N ·)) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ k : ℕ, thinDist D x y (move ρ (T.frob (x.1.2, x.2) ^ k) y) ≤ 3 * ε := by
  obtain ⟨z, n, f, d, b, p, s, δ, q, key⟩ := exists_steps ρ h e
  have step : ∀ X ∈ range z, ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ k : ℕ,
      locDist x.2 (4 * b * x.1.1 * Real.log x.1.2 * D.ord x.1.2 x.2) X (ρ (T.frob (x.1.2, x.2) ^ k) X) ≤ δ :=
    forall_mem_range.2 fun t => probably_iff.2 fun c k => eventually_curry_iff.2 <| by
      obtain ⟨h₀, p₀, o⟩ := T.orbit (n t) (lt_min q k)
      filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul (4 * b)).tendsto' 0 0 (by simp)).eventually_le_const p₀)] with h (l : _ ≤ _)
      filter_upwards [o] with p o
      refine (measure_mono fun v m => ?_).trans (o.trans (by gcongr; simp))
      refine (not_forall.1 m).imp fun k m => (min_le_left ..).trans_lt ((not_le.1 m).trans_le (Integers.monotone_locDist _ _ _ ?_))
      have := Places.order_nonneg (D.div p) v
      gcongr
  have pos : ∀ᶠ x in smallThicknessLargePrimeFilter D, 0 < x.1.1 ∧ LiesOver D x.1.2 x.2 := probably_of_ae
    (eventually_curry_iff.2 (eventually_nhdsWithin_of_forall fun _ h => .of_forall fun p => (ae_liesOver D p).mono fun _ => And.intro h))
  filter_upwards [f.eventually_all.2 step, pos] with x l ⟨h₁, o⟩ k
  have := o.pos
  have := Integers.log_prime_pos x.1.2
  have l := key _ _ (Integers.locDist_le _ _) fun t => l _ ⟨t, rfl⟩ k
  generalize T.frob (x.1.2, x.2) ^ k = u at *
  have s' := lawSupportedIn_move (ρ := ρ) (u := u) n s
  have : thinDist D x z (move ρ u z) ≤ ε := le_of_sq_le_sq ((rampDist_sq_le _ _ s s').trans (le_trans (mul_le_mul_of_nonneg_left
    (rampDist₁_le_reduced o.regular s s' (by positivity) (by positivity) (le_of_eq (by ring))) (by linarith)) l)) e.le
  have m : |thinDist D x _ _ - thinDist D x _ _| ≤ _ := abs_rampDist_sub_le _ _ z (move ρ u z) y (move ρ u y)
  rw [d2_move n h, abs_le] at m; linarith

theorem smallThicknessLargePrimeFilter_compact {K : Set (Sq (L.Sub Unit))} (c : IsCompact K) (n : ∀ y ∈ K, y.1.In (N ·)) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ y ∈ K, ∀ z ∈ K, ∀ k k' : ℕ,
    |d2 y.1 z.1 - thinDist D x (move ρ (T.frob (x.1.2, x.2) ^ k) y.1) (move ρ (T.frob (x.1.2, x.2) ^ k') z.1)| ≤ ε := by
  have e : 0 < ε / 15 := by positivity
  obtain ⟨S, sub, f, cov⟩ := c.finite_cover_balls e
  filter_upwards [f.eventually_all.2 fun y m => smallThicknessLargePrimeFilter_orbit T (n y (sub m)) e,
    f.eventually_all.2 fun y _ => f.eventually_all.2 fun z _ => smallThicknessLargePrimeFilter_typical (D := D) y.1 z.1 e] with x o t y hy z hz k k'
  obtain ⟨y', my, dy⟩ := mem_iUnion₂.1 (cov hy)
  obtain ⟨z', mz, dz⟩ := mem_iUnion₂.1 (cov hz)
  have a := o y' my k; have b := o z' mz k'; have t := t y' my z' mz
  generalize T.frob (x.1.2, x.2) ^ k = u at a ⊢
  generalize T.frob (x.1.2, x.2) ^ k' = u' at b ⊢
  have h₁ : |thinDist D x _ _ - thinDist D x _ _| ≤ _ := abs_rampDist_sub_le _ _ (move ρ u y.1) (move ρ u' z.1) (move ρ u y'.1) (move ρ u' z'.1)
  have h₂ : |thinDist D x _ _ - thinDist D x _ _| ≤ _ := abs_rampDist_sub _ _ y'.1 z'.1 (move ρ u y'.1) (move ρ u' z'.1)
  have h₃ := dist_dist_dist_le y z y' z'
  rw [d2_move (n y hy) (n _ (sub my)), d2_move (n z hz) (n _ (sub mz))] at h₁
  simp only [Metric.mem_ball, Sq.dist_eq, Real.dist_eq, abs_le] at dy dz t h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem thinly_dist_arm_le (c : IsLocallyConstant γ) {Y Y' : ℝ → L.SubspaceFlag} (h : l.Holds ρ Y) (h' : l.Holds ρ Y') (u : Z) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ k k' : ℕ,
    |d2 (arm T γ (Y 0) (l.hom (u * T.frob (x.1.2, x.2) ^ k))) (arm T γ (Y' 0) (l.hom (u * T.frob (x.1.2, x.2) ^ k'))) - thinDist D x
      (γ (F (x.1.2, x.2) ^ k) • Y (Z.pos u + k * Real.log x.1.2)) (γ (F (x.1.2, x.2) ^ k') • Y' (Z.pos u + k' * Real.log x.1.2))| ≤ ε := by
  let K (y : L.SubspaceFlag) := (fun a : GalQ × Z => Sq.mk (γ a.1 • move ρ a.2 y)) '' univ ×ˢ (Z.pos ⁻¹' {Z.pos u})
  have cpt {y : L.SubspaceFlag} (n : y.In (N ·)) : IsCompact (K y) := (isCompact_univ.prod (Z.isCompact_preimage_pos isCompact_singleton)).image
    (continuous_smul (c.comp_continuous continuous_fst) (continuous_move n).snd')
  have mem {y : L.SubspaceFlag} (n : y.In (N ·)) : ∀ z ∈ K y, z.1.In (N ·) := forall_mem_image.2 fun _ _ => smul_in ρ (move_in n) _
  have fr : ∀ᶠ x in smallThicknessLargePrimeFilter D, γ (T.galois (T.frob (x.1.2, x.2))) = γ (F (x.1.2, x.2)) :=
    probably_of_ae (eventually_curry_iff.2 (.of_forall fun _ => T.map_frob γ c))
  filter_upwards [smallThicknessLargePrimeFilter_compact T ((cpt h.1).union (cpt h'.1)) (fun z m => m.elim (mem h.1 z) (mem h'.1 z)) e, fr] with x t fr k k'
  have p : _ = Real.log x.1.2 := T.pos_frob (x.1.2, x.2)
  generalize T.frob (x.1.2, x.2) = θ at t fr p ⊢
  have key {Y : ℝ → L.SubspaceFlag} (h : l.Holds ρ Y) (k : ℕ) : ∃ y ∈ K (Y 0), arm T γ (Y 0) (l.hom (u * θ ^ k)) = γ (T.galois u) • move ρ u⁻¹ y.1 ∧
      γ (F (x.1.2, x.2) ^ k) • Y (Z.pos u + k * Real.log x.1.2) = move ρ (θ ^ k) y.1 := by
    refine ⟨_, ⟨(F (x.1.2, x.2) ^ k, l.toFun (Z.pos u + k * Real.log x.1.2) / θ ^ k), by simp [l.pos, p], rfl⟩, ?_⟩
    simp only [arm_hom_eq_smul_move, move_smul (move_in h.1), move_move h.1, div_mul_cancel, h.2]
    simp [fr, p, mul_smul, div_eq_mul_inv, mul_assoc]
  obtain ⟨y, m, a, b⟩ := key h k
  obtain ⟨y', m', a', b'⟩ := key h' k'
  rw [a, a', b, b', Aut.d2_smul, d2_move (mem h.1 y m) (mem h'.1 y' m')]
  exact t y (.inl m) y' (.inr m') k k'

end GaussianFoundations.Motives.Arms
