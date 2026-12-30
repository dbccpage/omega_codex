import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.WindowLaws
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Defs
import Gln.Reciprocity.FontaineMazur.WittVectors.RegularFamilies
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.OnePoint
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Main
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Archimedean
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

variable {K L : Type} [Group K] [TowerGroup K] [Field L] [CharZero L] [IsGalois ℚ L] {T : Tower K L G} {𝒱 : Set T.Place} {m : ℝ}

namespace BlindLowDigitIndependence

open MeasureTheory Principle

local instance isGalois_rat : @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra := IsGalois.self ℚ

theorem isRegular_legs (primes : P = T.primes) {l M : ℝ} {f : Ω → ℤ} (h : Wide X l f) (N : Level L) (large : l + 16 ≤ M) :
    T.IsRegular (T.gauge N 0) 1 M fun x => Point.filt (legs W x.u l f) := by
  have l0 := h.nonneg
  have eq (a : ℝ) : Point.filt (legs W a l f) =
      W.window (fun _ : Unit => dilate a (interval 0 l)) fun o _ => f ((Placement.std Ω 0).get o) := by
    rw [← Point.read_std, h.read_legs W]
    simp only [interval, dilate_window, ← Real.exp_add, zero_add, add_comm l]
  refine Witt.isRegular_of_primes T 0 (F := ℚ) (fun a _ => Point.filt (legs W a l f)) one_pos (by linarith) (fun _ _ _ _ => rfl)
    (fun _ => ?_) (fun a b _ le => ?_) fun η pos => ?_
  · lift M to ℝ≥0 using by linarith
    refine (W.exists_near_window h.full (ε := 1 / 6) (by norm_num)).imp fun C near a => ?_
    obtain ⟨y, near, height⟩ := near a
    refine ⟨_, ?_, y.isBounded_truncate M, height.truncate M⟩
    have tails := Witt.dist_truncate_le_of_tails (R := M) one_half_pos (Witt.tails_of_isGaussian (W.isGaussian_window (h.full.dilate a)))
      (by rw [← eq, Point.norm_filt, h.norm_sq W]; linarith)
    rw [← eq] at near tails
    generalize Point.filt (legs W a l f) = x at near tails ⊢
    linarith [dist_triangle x y (y.truncate M), FontaineMazurTheory.Boxes.dist_truncate_le_add y x M, dist_comm x y]
  · refine le_of_sq_le_sq ((h.dist_sq_le W h a b).trans ?_) zero_le_one
    rw [add_sub_add_right_eq_sub, abs_sub_comm]
    linarith [inv_anti₀ two_pos (show 2 ≤ M by linarith)]
  have low : IsLow (interval 0 l) := fun j μ hμ => by
    rw [interval, ModP.DigitProfile.window_apply]
    split_ifs with mem
    exacts [by simpa using mem.2.1.le, hμ.le]
  filter_upwards [W.eventually_frobenius_rat (fun _ => low) pos h.full] with q small g a _
  have one : (T.places.field (T.emb.comp (algebraMap ℚ L))).galois q g = P q := by
    rw [primes, ← T.places_primes, ← (T.places.field (T.emb.comp (algebraMap ℚ L))).galois.sum_eq notMem_ramified_rat]
    exact (Fintype.sum_eq_single g fun g' ne => (ne (DFunLike.ext _ _ fun x => (eq_ratCast g' x).trans (eq_ratCast g x).symm)).elim).symm
  rw [one, eq, eq]
  exact le_of_add_le_of_nonneg_right (small a) (defect_nonneg (smul_nonneg (Real.exp_pos a).le (P.nonneg q)) ..)

omit [Registers G] in
theorem le_kernel_interval {v : T.Place} (real : T.IsRealPlace v) (le : m ≤ T.archMass v) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    .ofReal (m * r) ≤ T.kernel v (rectangle (Set.Icc s (s + r)) .univ) := by
  refine le_trans ?_ (measure_mono (rectangle_mono subset_rfl (Set.subset_univ (T.gal.ker : Set K))))
  rw [real.kernel_eq measurableSet_Icc fun _ h => hs.trans_le h.1]
  refine le_of_eq_of_le (by simp [ENNReal.ofReal_mul' hr]) (setLIntegral_mono' (f := fun _ => .ofReal m) measurableSet_Icc fun t h => ?_)
  exact ENNReal.ofReal_le_ofReal (le.trans (le_div_self real.pos.le (by simpa using hs.trans_le h.1) (sub_le_self _ (Real.exp_pos _).le)))

theorem exists_principle (primes : P = T.primes) (band : IsBand 𝒱) (pos : 0 < m) (real : ∀ v ∈ 𝒱, T.IsRealPlace v ∧ m ≤ T.archMass v) :
    ∃ C : ℕ, ∃ c ≥ (0 : ℝ), ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {l s r : ℝ} {f : Ω → ℤ}, Wide X l f → 0 < s → 0 < r →
      ∀ᶠ a in atTop, ∀ u : G.points.Point Ω, ∃ t ∈ Set.Icc s (s + r), ⟪u, legs W (a + t) l f⟫ ≤
        (G.pairingAt (exp (a + (log (m * r) - C * log (c + l))) • T.depth 𝒱)).pair u (legs W a l f) + 320 * ‖u‖ + 1 := by
  obtain ⟨C, principle⟩ := one_point
  obtain ⟨c, -, curves⟩ := T.exists_curves_zero
  have N : Level L := .ofField L ℚ
  obtain ⟨S, measures, -, bounded⟩ := curves N
  have above : ∀ᶠ B in atTop, 16 ≤ B ∧ S.BoundedBy B := by
    filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (c + NumberField.logRootDiscr N.Fixed),
      (eventually_all_finset (Primes.ramified N.Fixed)).2 fun p _ => eventually_ge_atTop (p : ℝ)] with B h₀ h₁ h₂
    exact ⟨h₀, bounded B h₁ h₂⟩
  obtain ⟨B, above⟩ := eventually_atTop.1 above
  have large := (above B le_rfl).1
  refine ⟨C, B, by linarith, fun {Ω _ _ l s r f} h hs hr => ?_⟩
  have l0 := h.nonneg
  replace bounded := (above (B + l) (by linarith)).2
  filter_upwards [principle (x := 1) (δ := exp (log (m * r) - C * log (B + l))) (Φ := rectangle (Set.Icc s (s + r)) .univ)
    band.measurable band.pos
    ⟨le_rfl, bounded.two_le, ⟨S, _, bounded, measures⟩, bounded.doubling, isRegular_legs W primes h N (by linarith)⟩
    (isAway_rectangle isCompact_Icc isClosed_univ fun mem => (hs.not_ge mem.1).elim).1
    (fun φ mem => hs.trans_le (mem.1.1.trans ((le_abs_self _).trans (Gauge.abs_u_le _ φ))))
    (fun v hv => le_kernel_interval (real v hv).1 (real v hv).2 hs hr.le) (Real.exp_pos _)
    (by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log (by linarith)]; simp [div_eq_inv_mul])]
    with a passes u
  by_contra! lt
  have := passes (Point.filt u) _ fun φ mem => (lt φ.u mem.1).le.trans_eq (by rw [mul_one]; rfl)
  rw [mul_one, ← Real.exp_add, ← Ground.pairingAt_pair
    ((smul_nonneg (Real.exp_pos _).le band.depth_pos.le).lt_of_ne' (smul_ne_zero (Real.exp_ne_zero _) band.depth_pos.ne')),
    mul_one, Point.norm_filt, show (Pt.central a : Pt K).u = a from rfl] at this
  linarith

variable {δ : Λ} {f g : ℕ → ℝ}

theorem small_of_eventually (h : levels.Small g) (le : ∀ᶠ k in atTop, f k ≤ g k) : levels.Small f :=
  fun ε pos => (le.and (h ε pos)).mono fun _ h => h.1.trans h.2

theorem bounded_of_eventually (h : levels.Bounded g) (le : ∀ᶠ k in atTop, f k ≤ g k) : levels.Bounded f :=
  Exists.imp (fun _ h => small_of_eventually h (le.mono fun _ le => sub_le_sub_right le _)) h

theorem gap_mono (pos : 0 < δ) {d d' : ℝ} (le : d ≤ d') (x y : G.points.Point Ω) :
    (G.pairingAt (exp d • δ)).gap x y ≤ (G.pairingAt (exp d' • δ)).gap x y :=
  Points.Pairing.gap_map_le_gap _ _ id (fun a b => Real.sqrt_le_sqrt (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (pairingAt_anti pos.le (Real.exp_pos d) (Real.exp_le_exp.2 le) a b) zero_le_two) _)) x y

theorem small_exchange (pos : 0 < δ) {A : ℕ → Type} [∀ k, Finite (A k)] [∀ k, Nonempty (A k)] {x : ∀ k, G.points.Point (A k)}
    (bounded : levels.Bounded fun k => ‖x k‖ ^ 2) (y : ∀ k, G.points.Point (A k)) {d d' : ℕ → ℝ}
    (le : ∀ᶠ k : ℕ in atTop, d' k + log (k + 1) ≤ d k) :
    levels.Small fun k => (G.pairingAt (exp (d k) • δ)).pair (x k) (y k) - (G.pairingAt (exp (d' k) • δ)).pair (y k) (x k) := by
  obtain ⟨C, hC⟩ := bounded
  have deep (d : ℝ) : 0 < exp d • δ := (smul_nonneg (Real.exp_pos _).le pos.le).lt_of_ne' (smul_ne_zero (Real.exp_ne_zero _) pos.ne')
  refine small_of_eventually (levels.small_const (|C| + 1)) ?_
  filter_upwards [le, hC 1 one_pos] with k le (norm : ‖x k‖ ^ 2 - C * k ≤ 1 * k)
  have swap := pairing_swap (deep (d k)).le (Point.filt (y k)) (Point.filt (x k)) (Real.exp_pos (d' k - d k)).le
  have size0 := size_pos pos
  have eq (d : ℝ) (x y : G.points.Point (A k)) :
      pairing (exp d • δ) (Point.filt x) (Point.filt y) = exp d * size δ * (G.pairingAt (exp d • δ)).pair x y := by
    rw [Ground.pairingAt_pair (deep d), size_smul, mul_div_cancel₀ _ (by positivity)]
  rw [smul_smul, ← Real.exp_add, sub_add_cancel, eq, eq, size_smul, Point.norm_filt] at swap
  have ratio : exp (d' k - d k) * ‖x k‖ ^ 2 ≤ |C| + 1 := by
    grw [show d' k - d k ≤ -log (k + 1) by linarith, Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith [le_abs_self C, abs_nonneg C, k.cast_nonneg (α := ℝ)]
  refine le_trans ?_ ((half_le_self (by positivity)).trans ratio)
  generalize (G.pairingAt (exp (d' k) • δ)).pair (y k) (x k) = p at swap ⊢
  rw [show exp (d' k) = exp (d' k - d k) * exp (d k) by rw [← Real.exp_add, sub_add_cancel]] at swap
  exact le_of_mul_le_mul_left (a := exp (d' k - d k) * exp (d k) * size δ) (by linear_combination swap) (by positivity)

end BlindLowDigitIndependence

open BlindLowDigitIndependence in
variable {W} in
theorem HasWindowTests.isBlind_of_hasTests (tests : HasWindowTests W (T.depth 𝒱)) (primes : P = T.primes) (band : Poles.IsBoundedBelowRealPlaces T 𝒱) :
    IsBlindLowDigitIndependent W (T.depth 𝒱) := by
  obtain ⟨m, pos, real⟩ := band.real
  replace band : Principle.IsBand 𝒱 := ⟨band.measurable, band.pos⟩
  intro n N l long bounded room
  obtain ⟨C, c, c0, principle⟩ := exists_principle W primes band pos real
  let f (k) := spaced (n k) (N k) (2 ^ n k)
  have good : ∀ᶠ k in atTop, Wide X (l k) (f k) ∧ (0 : ℝ) < N k := by
    filter_upwards [room, long.le, eventually_gt_atTop 0] with k ⟨l0, le⟩ ⟨_, kN⟩ k0
    exact ⟨((wide_value l0 (by nlinarith [Real.log_two_gt_d9])).const_mul (by positivity)).add_left _, Nat.cast_pos.2 (k0.trans_le kN)⟩
  choose! a₀ principle using fun k (h : Wide X (l k) (f k) ∧ (0 : ℝ) < N k) =>
    eventually_atTop.1 (principle (s := log (N k) + 1) (r := N k / 8) h.1 (by positivity) (by linarith [h.2]))
  obtain ⟨b₀, tests⟩ := eventually_atTop.1 (tests long)
  filter_upwards [eventually_ge_atTop a₀, eventually_ge_atTop b₀] with a ha hb d hd
  have logs : levels.Small fun k : ℕ => log (k + 1) := (levels.bounded_size.add levels.small_one.bounded).small_log fun k =>
    add_nonneg (levels.size_nonneg k) zero_le_one
  have cost : levels.Small fun k => log (c + |l k|) :=
    ((levels.small_const c).bounded.add (bounded_of_eventually bounded (room.mono fun _ h => (abs_of_nonneg h.1).le))).small_log
      fun _ => by positivity
  obtain ⟨e, small, e0, he⟩ := ((hd.add (logs.const_mul 2)).add
    (((cost.const_mul C).add (levels.small_const (-log (m / 8)))).max (levels.small_const 0))).exists_nonneg
  obtain ⟨u, normU, near, acute⟩ := tests (fun k => a k + e k + (log (N k) + 1)) fun k => by
    linarith [hb k, e0 k, Real.log_natCast_nonneg (N k)]
  choose! t mem passes using fun k h => principle k h (a k + e k) (le_add_of_le_of_nonneg (ha k) (e0 k)) (u k)
  let y (k) := legs W (a k + e k) (l k) (f k)
  have normY : levels.Bounded fun k => ‖y k‖ ^ 2 := bounded_of_eventually bounded (good.mono fun k h => (h.1.norm_sq W _).le)
  have normNoise : levels.Bounded fun k => ‖negFirstVariableNoise G (Ball (n k)) (Ball (N k))‖ ^ 2 := (long.low.const_mul (log 2)).mono fun k => by
    rw [negFirstVariableNoise, G.points.norm_sum_zero, G.points.norm_neg_sq, Nat.card_zmod, Nat.cast_pow, Real.log_pow, mul_comm]; rfl
  have moved : levels.Short fun k => dist (y k) (legs W (a k) (l k) (f k)) := small_of_eventually (small.add small) <|
    good.mono fun k h => (h.1.dist_sq_le W h.1 _ _).trans (by simp [abs_of_nonneg (e0 k)])
  have sources := acute (fun k => a k + e k + t k) l bounded <| by
    filter_upwards [good, room] with k h ⟨l0, le⟩
    obtain ⟨t0, t1⟩ := mem k h
    exact ⟨l0, by linarith, by linarith⟩
  have first := small_exchange band.depth_pos normU y (d := fun k => a k + e k + (log (m * (N k / 8)) - C * log (c + l k)))
    (d' := fun k => d k + log (k + 1)) <| good.mono fun k h => by
      have := (add_le_add_right (le_max_left _ _) _).trans (he k)
      rw [abs_of_nonneg h.1.nonneg] at this
      rw [show m * (N k / 8) = m / 8 * N k by ring, Real.log_mul (by positivity) h.2.ne']
      linarith
  have second := small_exchange band.depth_pos normY (fun _ => negFirstVariableNoise G _ _) (d' := d) (.of_forall fun _ => le_rfl)
  refine small_of_eventually ((sources.add (first.add second)).add (((near.mul normY).add (moved.mul normNoise)).add
    (((levels.short_const 320).mul normU).add levels.small_one))) (good.mono fun k h => ?_)
  have shallow : d k + log (k + 1) ≤ a k + e k + (log (N k) + 1) := by
    linarith [(add_le_add_right (le_max_right _ _) _).trans (he k), Real.log_nonneg (le_add_of_nonneg_left k.cast_nonneg)]
  linarith [passes k h, (G.pairingAt (exp (d k + log (k + 1)) • T.depth 𝒱)).pair_le_pair_add_gap (y k) (u k) (negFirstVariableNoise G _ _),
    mul_le_mul_of_nonneg_left (gap_mono band.depth_pos shallow (u k) (negFirstVariableNoise G _ _)) (EuclideanCone.norm_nonneg (y k)),
    le_of_abs_le ((G.pairingAt (exp (d k) • T.depth 𝒱)).abs_pair_sub_le_right (negFirstVariableNoise G _ _) (y k) (legs W (a k) (l k) (f k)))]

end FontaineMazurTheory.Local.Infinity.Legs
