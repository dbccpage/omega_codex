import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Main

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 Grand.Chain Real Set NumberField GraphBandOrders FormsAsCovers.Tube MeasureTheory Filter Topology
open Grand.Limit (Divisors units)
open scoped Matrix
variable {n : ℕ} {P : Type}

namespace GraphBandOrders
variable {c : Chain n} {r t : ℝ} {φ : Test (Fin n) ℝ} {F : SchwartzMap (Euc (Fin n)) ℝ} {g : Euc (Fin n) → ℝ}

theorem exists_definite (φ : Test (Fin n) ℝ) : ∃ A : Test (Fin n) ℝ, ∀ x, |φ x| ≤ A x ∧ 0 ≤ Test.mirror A x ∧ Test.mirror (Test.mirror A) x = A x := by
  have N : (φ.level : ℚ) ≠ 0 := mod_cast φ.level_ne_zero
  obtain ⟨M, pos, even, definite, l⟩ := Label.exists_majorant (fun x : Fin n → 𝔸 => real ((φ.level : ℚ) • x)) (‖φ ·‖) fun k => ⟨φ.gauge k, fun x => by
    have : 1 + ‖real ((φ.level : ℚ) • x)‖ ≤ φ.level * (1 + ‖real x‖) := by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, mul_one_add]; exact add_le_add (mod_cast NeZero.one_le) norm_nsmul_le
    grw [this, mul_pow, mul_assoc, Test.gauge, ← φ.le_seminorm k x]⟩
  have p : IsPair M _ := ⟨⟨_, rfl⟩, even, fun _ => rfl⟩
  refine ⟨shrink φ.level (Test.cell M 0 1), fun x => ⟨?_, ?_, by rw [mirror_shrink N, mirror_shrink (inv_ne_zero N), inv_inv, Label.mirror_mirror_cell even]⟩⟩
  · rw [shrink_apply N, Test.cell_apply _ _ one_ne_zero]; split_ifs with m
    · exact l x
    · exact abs_nonpos_iff.2 (by_contra fun z => m (by rw [sub_zero, map_smul, smul_mem_lattice_iff N, mul_one]; exact Scalar.lives dvd_rfl φ.level_ne_zero x z))
  · rw [mirror_shrink N, shrink_apply (inv_ne_zero N), Label.mirror_cell_one even]; split_ifs; exacts [definite _, le_rfl]

theorem le_upto (z : c.z = 0) (T : t ∈ c.times 1) (pos : ∀ x, 0 ≤ φ x) : φ 0 * (t - c.anomaly φ.level) ≤ c.upto (c.radius 1 t) φ := by
  have N : (φ.level : ℚ) ≠ 0 := mod_cast φ.level_ne_zero
  have fit : (Window.sym φ.level).Fits φ := Window.fits_of_level dvd_rfl dvd_rfl
  have := Label.le_before (N := .of (φ.level * φ.level) 1) (φ := shrink φ.level φ) z T
    ⟨fun {x} o => by simpa using (smul_mem_lattice_iff (y := finite x) N).1 (fit.support (shrink_apply N φ x ▸ o)), fun a b => by
      rw [shrink_apply N, shrink_apply N]; exact fit.periodic (by simp [a]) (by simpa [smul_sub] using smul_mem_lattice φ.level b)⟩ (by simp [shrink_apply N, pos])
  rw [c.before_eq_upto 1 T, c.upto_shrink N, shrink_apply N, smul_zero] at this
  have l := c.upto_sub ((c.beginsSharp z).scale_le (c.atomic_radius T) φ.level_ne_zero) φ ▸ integral_nonneg pos
  linarith

theorem Turns.second_half_cell_eq_zero [NeZero n] (h : Turns c) (h' : Turns c.mirror) (f : IsFinite c) (p : IsPair F g) (z : g 0 = 0) : c.late (Test.cell F 0 1) = 0 := by
  by_cases l : HasRealLine c.core
  · exact second_half_eq_zero fun ξ m => by simp [p.mirror_apply, h.perp_real l m, z]
  have q := p.dilate two_pos
  obtain ⟨G, e⟩ := q.schwartz
  rw [← e] at q
  have one := (h.hasSum h' f (F := F - G) (p.sub q) (by simp [e]) (by simp [z])).unique (h.hasSum_mul_theta_angle f.1 (p.sub q) (by simp [e]) (by simp [z]))
  have two : c.late (Test.cell F 0 1 - (2 ^ n : ℝ) • shrink 2⁻¹ (Test.cell G 0 1)) = 0 := second_half_eq_zero fun ξ m => by
    simp only [map_sub, Test.mirror.map_smul, mirror_shrink (inv_ne_zero two_ne_zero), inv_inv, Test.sub_apply, Test.smul_apply, shrink_apply two_ne_zero,
      p.mirror_apply, q.mirror_apply, real_two]
    by_cases o : finite ξ ∈ 𝔸.lattice (Fin n) 1 <;> simp only [h.double l m, o] <;> simp
  rw [map_sub, map_smul, c.tailPart_shrink_of_integral_zero _ (by simp [q.integral_cell, z]), smul_eq_mul] at two
  rw [Test.cell_sub, map_sub c.late] at one
  have := one_lt_pow₀ (one_lt_two (α := ℝ)) (NeZero.ne n)
  exact mul_left_cancel₀ (sub_pos.2 this).ne' (by linear_combination 2 ^ n * one - two)

theorem exists_early [NeZero n] (two : n ≤ 2) (R : ℝ) : ∃ φ : Test (Fin n) ℝ, ∀ c : Chain n, Turns c → Turns c.mirror → IsFinite c → ∀ t < c.G φ,
    t ∈ c.times 1 ∧ ∀ u ∈ points c t, ‖u‖ ≤ R → u = 0 := by
  have p := (((isPair_gauss (d := n).dilate two_pos).mul (2 ^ n)).sub isPair_gauss).sub (isPair_seed.mul 11)
  obtain ⟨F, e⟩ := p.schwartz
  obtain ⟨G, e'⟩ := p.symm.schwartz
  rw [← e, ← e'] at p
  have pos : 0 < F 0 := by simpa [e] using one_lt_pow₀ (one_lt_two (α := ℝ)) (NeZero.ne n)
  have zero : G 0 = 0 := by simp [e']
  have neg (x : Euc (Fin n)) (h : 1 ≤ ‖x‖) : F x ≤ 0 ∧ G x ≤ 0 := by
    have k : GraphBandOrders.gauss ((2⁻¹ : ℝ) • x) = exp (3 / 4 * π * ‖x‖ ^ 2) * GraphBandOrders.gauss x := by simp [GraphBandOrders.gauss, norm_smul, ← exp_add]; ring
    have a : 11 / 2 ≤ exp (3 / 4 * π * ‖x‖ ^ 2) := by grw [← h, ← pi_gt_three, ← quadratic_le_exp_of_nonneg] <;> norm_num
    have b : (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two two
    simp only [e, e', seed, k, mul_inv_cancel_left₀ (pow_ne_zero n (two_ne_zero' ℝ))]
    constructor <;> nlinarith [gauss_pos x, mul_pos (pow_pos two_pos n) (gauss_pos ((2 : ℝ) • x))]
  have le {f g} (p : IsPair f g) (h : ∀ x : Euc (Fin n), 1 ≤ ‖x‖ → f x ≤ 0) {σ} (l : σ ≤ 0) (O) : theta f σ O ≤ f 0 :=
    hasSum_le (fun v => by split_ifs with z; exacts [by simp [z], h _ ((one_le_norm z).trans (le_norm_node l O v))]) (p.hasSum σ O) (hasSum_ite_eq 0 _)
  have dense {σ} (l : 0 ≤ σ) (O) : theta F σ O ≤ 0 := by grw [p.theta_eq, le p.symm (fun x h => (neg x h).2) (neg_nonpos.2 l), zero, mul_zero]
  have all (σ O) : theta F σ O ≤ F 0 := (le_total σ 0).elim (le p (fun x h => (neg x h).1) · O) fun l => (dense l O).trans pos.le
  refine ⟨(F 0)⁻¹ • Test.cell (moved F (-(R * n)) (.refl ..)) 0 1, fun c h h' f t lt => ?_⟩
  have q := p.moved (-(R * n)) (.refl ..)
  have int : ∫ x, Test.cell (moved F (-(R * n)) (.refl ..)) 0 1 x = 0 := by simpa [q.integral_cell]
  have late := h.second_half_cell_eq_zero h' f q (by simpa)
  have mass (s) : c.mass 1 s (Test.cell (moved F (-(R * n)) (.refl ..)) 0 1) ≤ F 0 ∧
      (0 < c.mass 1 s (Test.cell (moved F (-(R * n)) (.refl ..)) 0 1) → s ∈ c.times 1 ∧ ∀ u ∈ points c s, ‖u‖ ≤ R → u = 0) := by
    by_cases T : s ∈ c.times 1; swap
    · simp [c.mass_of_notMem 1 T, pos.le]
    by_cases o : points c s = ⊥
    · rw [mass_eq f.1 T, o, AddSubgroup.coe_bot, tsum_singleton]; simp [T]
    obtain ⟨σ, O, m, k, -⟩ := h.lattice f.1 T o
    rw [h.mass_eq m, theta_moved]
    refine ⟨all .., fun l => ⟨T, fun u m small => ?_⟩⟩
    obtain ⟨v, rfl⟩ := k.le m
    have : R < -σ / n := (lt_div_iff₀ (mod_cast NeZero.pos n)).2 (by linarith [lt_of_not_ge fun k => l.not_ge (dense k _)])
    obtain rfl : v = 0 := by_contra fun z => by grw [norm_node, ← one_le_norm z] at small; linarith [add_one_le_exp (-σ / n)]
    exact node_zero
  have val : Test.cell (moved F (-(R * n)) (.refl ..)) 0 1 0 = F 0 := by simp
  generalize Test.cell (moved F (-(R * n)) (.refl ..)) 0 1 = φ at *
  obtain ⟨s, l, k⟩ : ∃ s > t, 0 < c.mass 1 s φ := by
    by_contra! none
    have a : ∫ s in Iic t, (c.mass 1 s φ - F 0) ≤ 0 := integral_nonpos fun s => sub_nonpos.2 (mass s).1
    rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ pos, c.G_eq 1 t int, before, val] at lt
    linarith [setIntegral_nonpos (μ := volume) measurableSet_Ioi none]
  exact ((mass s).2 k).imp (c.isLowerSet_times 1 l.le) fun k u m => k u (points_mono c l.le m)

end GraphBandOrders

theorem exists_flat_bound [Divisors P] {c : P → Chain n} {S : Set P} {y y' : P → ℝ} (unit : ∀ φ, (fun p => (c p).G φ) ∈ units P) (f : FlatOn S y) (f' : FlatOn S y')
    (h : ∀ p ∈ S, IsFinite (c p) ∧ ∀ t < y p, ∀ t' < y' p, t ∈ (c p).times 1 ∧ t' ∈ (c p).mirror.times 1 ∧ (c p).radius 1 t + (c p).mirror.radius 1 t' ≤ 0)
    (φ) : ∃ U, FlatOn S U ∧ ∀ p ∈ S, |(c p).G φ| ≤ U p := by
  have k (ψ : Test (Fin n) ℝ) (pos : ∀ x, 0 ≤ ψ x ∧ 0 ≤ Test.mirror ψ x) : ∃ U, FlatOn S U ∧ ∀ p ∈ S, 0 ≤ U p ∧ ψ 0 * y p + Test.mirror ψ 0 * y' p ≤ (c p).G ψ + U p := by
    refine ⟨fun p => ψ 0 * (c p).anomaly ψ.level + Test.mirror ψ 0 * (c p).mirror.anomaly (Test.mirror ψ).level,
      ((FlatOn.of_unit (unit _)).const_mul _).add (.const_mul (by simpa only [anomaly, mirror_G] using .of_unit (unit _)) _), fun p m => ?_⟩
    obtain ⟨z, k⟩ := h p m
    obtain ⟨a, b⟩ := pos 0
    refine ⟨by dsimp only; grw [anomaly_eq z.1 ψ.level_ne_zero, anomaly_eq z.2 (Test.level_ne_zero _), ← fibreWeight_nonneg, ← fibreWeight_nonneg]; simp,
      sub_nonpos.1 (le_zero_of_small (C := ψ 0 + Test.mirror ψ 0) fun ε e _ => ?_)⟩
    obtain ⟨T, T', l⟩ := k _ (sub_lt_self _ e) _ (sub_lt_self _ e)
    have := (c p).mirror.upto_sub (le_neg_iff_add_nonpos_left.2 l) (Test.mirror ψ) ▸ integral_nonneg fun x => (pos x).2
    linarith [le_upto z.1 T fun x => (pos x).1, le_upto z.2 T' fun x => (pos x).2, (c p).upto_add_mirror ((c p).radius 1 (y p - ε)) ψ]
  obtain ⟨p⟩ := Divisors.nonempty P
  obtain ⟨ψ, e⟩ : ∃ ψ : Exponent n, ∀ c : Chain n, c.G φ = c.G ψ :=
    ⟨⟨φ - φ 0 • origin n - Test.mirror φ 0 • Test.mirror (origin n), by simp [integral_origin (c p).dim_ne_zero],
      by rw [← Test.mirror_apply_zero]; simp [↓map_sub, ↓map_smul, integral_origin (c p).dim_ne_zero]⟩, by simp⟩
  obtain ⟨A, a⟩ := exists_definite ψ.val
  obtain ⟨B, b⟩ := exists_definite (Test.mirror ψ.val)
  obtain ⟨M, le⟩ : ∃ M : Test (Fin n) ℝ, ∀ x, |ψ.val x| ≤ M x ∧ |Test.mirror ψ.val x| ≤ Test.mirror M x :=
    ⟨A + Test.mirror B, fun x => by have := a x; have := b x; simp only [map_add, Test.add_apply]; constructor <;> linarith⟩
  simp only [abs_le] at le
  obtain ⟨U, u, l⟩ := k (M + ψ) fun x => by have := le x; simp only [map_add, Test.add_apply]; constructor <;> linarith
  obtain ⟨W, w, l'⟩ := k (M - ψ) fun x => by have := le x; simp only [map_sub, Test.sub_apply]; constructor <;> linarith
  refine ⟨_, ((FlatOn.of_unit (unit M)).add (u.add w)).sub ((f.const_mul (M 0)).add (f'.const_mul (Test.mirror M 0))), fun p m => ?_⟩
  simp only [map_add, map_sub, Test.add_apply, Test.sub_apply, ψ.apply_zero, Test.mirror_apply_zero ψ.val, ψ.integral_eq] at l l'
  have := l p m; have := l' p m
  rw [e, abs_le]; constructor <;> linarith

theorem exists_G_eq (h : GL (Fin n) 𝔸) (φ) : ∃ ψ, ∀ c : Chain n, c.G φ = (h⁻¹ • c).G ψ :=
  ⟨h⁻¹ • φ - φ 0 • h⁻¹ • origin n - (∫ x, φ x) • h⁻¹ • Test.mirror (origin n), fun c => by simpa using smul_G (h⁻¹ • c) h φ⟩

open FormsAsCovers.Tests

theorem GraphBandOrders.flatOn_of [Divisors P] {Z : Set P} {u} : Flat.FlatAt Z u → FlatOn Z u
  | ⟨⟨H, a, e⟩, K, b, k⟩ => ⟨H, K, a, b, fun _ m => ⟨e m, neg_eq_iff_eq_neg.1 (k m)⟩⟩

theorem GraphBandOrders.exists_radius {c : Chain n} {g} (s : Stays (Horoball.move c g)) : ∃ r, Horoball.At c g r ∧ Horoball.At c.mirror (Horoball.dual g) (-r) := by
  obtain ⟨t, a, b⟩ := exists_between s.start_lt
  obtain ⟨r, R, rfl⟩ := s.mem_times b
  have R' := (s.flip_time R ⟨a, b⟩).1
  exact ⟨r, Horoball.at_move.1 ⟨s.sharp, R, (Horoball.mem_stay R).1 (s.mem a.le b)⟩, by simpa using (Horoball.stays_dual s).sharp, by simpa using R',
    (Horoball.ball_move_eq fun _ => Horoball.ball_move_mirror).1 ((Horoball.mem_stay R').1 (Chain.flip_time _ 1 R ▸ (s.flip_mem (s.mem a.le b) a).1))⟩

theorem GraphBandOrders.before_arrive [NeZero n] {c : Chain n} {G r t} {g : Flat.Label n} (a : Horoball.At c G r) (e : G.1 = (Matrix.of g)ᵀ)
    (l : t < Flat.arrive c (Flat.comb g (Flat.int 1))) : t ∈ c.times 1 ∧ c.radius 1 t ≤ r := by
  rw [show Flat.comb g (Flat.int 1) = G.1 *ᵥ Horoball.int 1 by ext; simp [e, Flat.int, Flat.comb, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct]] at l
  have lt := l.trans_le (csInf_le (bddBelow_points c fun z => one_ne_zero (Horoball.int_eq_zero.1 (Matrix.mulVec_injective_of_isUnit G.isUnit (by simpa using z))))
    ((Horoball.mem_points a.atomic).2 (a.eq.ge (Horoball.mem_lat.2 ⟨1, rfl⟩))))
  have T := c.isLowerSet_times 1 lt.le (a.atomic.time_mem 1)
  exact ⟨T, (c.strictMonoOn_radius 1 T (a.atomic.time_mem 1) lt).le.trans (a.atomic.radius_time 1).le⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
attribute [local instance] HasField.neZero

theorem IsChains.exists_flat_le [RankOne n] [Divisors P] {c : P → Chain n} (k : IsChains c) (φ) :
    ∃ U, FlatOn {p | IsFinite (c p)} U ∧ ∀ p, IsFinite (c p) → |(c p).G φ| ≤ U p := by
  have U := (Flat.IsUnits.mk k.unit k.bound).smul (squareFrame n)⁻¹
  obtain ⟨ψ, e⟩ := exists_G_eq (squareFrame n) φ
  obtain ⟨R, long⟩ := Horoball.exists_long (0 : Fin n) one_pos
  obtain ⟨χ, early⟩ := GraphBandOrders.exists_early (le_two n) (n * max R 1)
  have key {c : Chain n} (h : Turns c) (h' : Turns c.mirror) (f : IsFinite c) {t} (l : t < c.G χ) (u) (m : u ∈ Horoball.ball c (c.radius 1 t)) (s : ‖u‖ ≤ max R 1) : u = 0 := by
    obtain ⟨T, k⟩ := early c h h' f t l
    exact congrArg WithLp.ofLp (k _ (c.time_radius T ▸ (Horoball.mem_points (c.atomic_radius T)).2 m) <| (Test.norm_le_sum_abs _).trans <|
      (Finset.sum_le_sum fun i _ => (norm_le_pi_norm u i).trans s).trans (by simp))
  simp only [e]
  refine exists_flat_bound U.unit (.of_unit (U.unit χ)) (.of_unit (U.mirror.unit χ)) (fun p z => ?_) ψ
  have z : IsFinite (square (c p)) := by simpa [IsFinite] using z
  have a := turns (k.fixed p)
  have b := turns_mirror (k.fixed p)
  refine ⟨z, fun t l t' l' => ?_⟩
  have T := (early _ a b z t l).1
  have T' := (early _ b a z.symm t' l').1
  exact ⟨T, T', long _ _ _ z.1 z.2 (atomic_radius _ T) (atomic_radius _ T') (fun u m s _ => key a b z l u m (le_max_of_le_left s))
    fun u m s => key b a z.symm l' u m (le_max_of_le_right s.le)⟩

theorem isAffine_near [PairPlaces n P] (h : GL (Fin n) 𝔸) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Flat.Near (fun p : P => view (pair p).chain h) ε Z g → IsAffine Z := by
  have U : Flat.IsUnits fun p : P => view (pair p).chain h := (Flat.IsUnits.mk (PairPlaces.chains P).unit (PairPlaces.chains P).bound).smul _
  obtain ⟨δ, flat', pos⟩ := ((U.mirror.flat_arrive (t := 1) one_ne_zero).and eventually_mem_nhdsWithin).exists
  have near : ∀ᶠ g in 𝓝 Flat.std, (Flat.frame g).1 = (Matrix.of g : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    ((continuous_id.matrix_transpose.matrix_det.continuousAt (x := Matrix.of Flat.std)).eventually_ne (y := 0) (by
      simp [show Matrix.of Flat.std = (1 : Matrix (Fin n) (Fin n) ℝ) by ext; simp [Flat.std, Matrix.one_eq_pi_single]])).mono fun g z => by
        exact congrArg Units.val (dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).2 z.isUnit))
  filter_upwards [U.flat_arrive (t := 1) one_ne_zero, nhdsWithin_le_nhds (eventually_closedBall_subset
    (near.and (Flat.tendsto_dual.eventually (near.and (Metric.closedBall_mem_nhds _ pos)))))] with ε flat small Z g N u m
  have dual {p} (m : p ∈ Z) : Flat.frame (Flat.dual (g p)) = Horoball.dual (Flat.frame (g p)) := by
    obtain ⟨a, b, -⟩ := small (N.dist_le m)
    ext1; rw [b]; simp [Horoball.dual, Flat.dual, a]
  have fin {p} (m : p ∈ Z) : IsFinite (pair p).chain := 
    Stays.sharp_view (h := h * Flat.frameOf (g p)) (by rw [Flat.view_frameOf]; exact N.stays m)
  obtain ⟨φ, e⟩ := PairPlaces.exists_exponent m
  obtain ⟨ψ, eq⟩ := exists_G_eq (h * ratGL (coords n).mat) φ.1.val
  obtain ⟨A, a, l⟩ := exists_flat_bound U.unit (flatOn_of (flat Z g N))
    (flatOn_of (flat' Z (fun p => Flat.dual (g p)) ⟨fun m => (small (N.dist_le m)).2.2, fun m => by rw [Flat.seen, dual m]; exact Horoball.stays_dual (N.stays m)⟩))
    (fun p m => ⟨by simp [IsFinite, view_mirror_z, (fin m).1, (fin m).2], by
      obtain ⟨a, b, -⟩ := small (N.dist_le m)
      obtain ⟨r, i, j⟩ := exists_radius (N.stays m)
      intro t l t' l'
      have p := before_arrive i a l
      have q := before_arrive j (dual m ▸ b) l'
      exact ⟨p.1, q.1, by linarith⟩⟩) ψ
  obtain ⟨B, b, l'⟩ := (PairPlaces.dets P).exists_flat_le φ.2.val
  have det {p} (m : p ∈ Z) : IsFinite (pair p).det := by
    have k {c : Chain n} {c' : Chain (base n)} (e : ∀ a : (Fld n)ˣ, c'.fieldAnomaly a = c.fieldAnomaly a) : c'.z = c.z := by
      have := (c'.fieldAnomaly_rat (k := 2) (Rat.cast_ofNat 2).symm).symm.trans ((e (.mk0 2 two_ne_zero)).trans (c.fieldAnomaly_rat (k := 2) (by simp)))
      simp [Chain.z, this]
    simpa only [IsFinite, ← fieldMirror_z, k (pair p).first, k (pair p).second] using fin m
  exact ⟨_, a.add (b.mono fun _ => det), fun p m => e p ▸ (abs_add_le ..).trans (add_le_add ((congrArg abs (eq _)).trans_le (l p m)) (l' p (det m)))⟩

end FormsAsCovers.Graph
