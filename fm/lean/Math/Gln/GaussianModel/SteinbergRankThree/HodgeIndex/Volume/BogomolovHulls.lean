import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Ruzsa

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ε η Λ σ : ℝ}

namespace Variety

variable (V) in
def Compares (ε : ℝ) (y q : Sys Ω × ℝ) : Prop := ∃ (M : Sys Ω) (m : ℝ), M.Over V.const ⊤ ∧ 0 < m ∧
  (y.1 * M).hull V.const (2 * (y.2 * m)) ≤ (y.1 * M).hull V.const (y.2 * m) + ε * (y.2 * m) ∧ q.2 * m * (1 - ε) ≤ (q.1 * M).hull V.const (q.2 * m)

theorem Compares.sub {X Y : Sys Ω} {κ δ : ℝ} {q} (h : V.Compares δ (X, κ) q) (x : X.Over V.const V.field) (y : Y.Over V.const V.field)
    (s : Y.IsSub V.const X) (k0 : 0 < κ) (q0 : 0 < q.2) (e : 0 < ε) (le : δ * X.rank ≤ ε * Y.rank) : V.Compares ε (Y, κ) q := by
  obtain ⟨M, m, o, m0, hi, lo⟩ := h
  have : δ ≤ ε := le_of_mul_le_mul_right (by grw [le, s.rank_le]) x.pos
  refine ⟨M, m, o, m0, ?_, le_trans (by gcongr) lo⟩
  have h := (s.mul_right o.source).unnormalisedHull_sub_le (x.top.mul o).source (mul_pos k0 m0).le (Λ' := 2 * (κ * m)) (by linarith [mul_pos k0 m0])
  simp only [(x.top.mul o).raw_eq_rank_mul_hull, (y.top.mul o).raw_eq_rank_mul_hull, Sys.rank_mul] at h hi ⊢
  have := x.pos
  have := o.pos
  exact le_of_mul_le_mul_right (by linear_combination h + X.rank * M.rank * hi + κ * m * M.rank * le) (mul_pos y.pos o.pos)

variable (V) in
theorem eventually_compares (e : 0 < ε) (e1 : ε ≤ 1) (w : 0 < η) {η' : ℝ} (w' : 0 < η') (R : ℝ) (f : Filter ℝ := atTop) [V.Scales f] :
    ∀ᶠ t in f, ∀ X, V.Narrow X (R * t) (ε / 8) →
    ∀ᶠ p in V.pads (η * t), ∀ᶠ q in V.pads (η' * t), V.Compares ε (p.1 * X, p.2) q := by
  obtain ⟨r, r0, r1⟩ : ∃ r > 0, (1 + r * (η + 8 * R / ε)) ^ 2 ≤ 1 + ε / 4 :=
    (((show Continuous fun r : ℝ => (1 + r * (η + 8 * R / ε)) ^ 2 by fun_prop).tendsto 0).eventually_le_const (by simpa)).exists_gt
  obtain ⟨n, n0, a, b⟩ := ((eventually_gt_atTop 0).and ((V.eventually_pad_pow (ε := ε / 4) (by positivity) (mul_pos w r0) f).and
    (V.eventually_pad_pow e (mul_pos w' r0) f))).exists
  filter_upwards [V.scale_div r0 (a.and b), V.scale_pos f] with t ⟨a, b⟩ t0 X ⟨_, G, g, cov⟩
  simp only [mul_assoc η, mul_assoc η', mul_div_cancel₀ _ r0.ne'] at a b
  have z : 0 < t / r / n := by positivity
  have := V.pads_neBot z
  obtain ⟨m, ⟨om, -⟩, a, b, c⟩ := ((V.pad_over z).and (a.and (b.and (V.bound (σ := ε / 8) (Λ := 2 * (t / r) ^ 2) n g (mul_pos w t0) z
    (by positivity) (by linarith) (by positivity))))).exists
  filter_upwards [V.pad_over (mul_pos w t0), a, c] with p ⟨op, p0⟩ a c
  refine b.mono fun q b => ⟨_, _, (om.pow n).top, by positivity, ?_, b⟩
  dsimp only
  grw [mul_right_comm p.1, mul_left_comm 2, (cov.mul_left (op.mul (om.pow n))).hull_le (Λ := p.2 * (2 * (t / r) ^ 2)) (by positivity), c,
    ← Sys.hull_le_mul V.polarised_const_rich (op.mul (om.pow n)).source ‹X.Over _ _› (by positivity), ← a]
  linear_combination (norm := (apply le_of_eq; field)) p.2 * (t / r) ^ 2 * r1

end Variety

namespace Family
variable {𝓢} {𝓕 : Family V 𝓢} {X Y : ℕ → Sys Ω} {κ : ℕ → ℝ}

open Finset in
theorem radius_le (x : 𝓕.Rational X) {δ : ℝ} (d : 0 < δ) (n : ℕ) : Ruzsa.radius (𝓕.hull X) δ 0 n ≤ δ + √(𝓕.vol X) := by
  let w (i : ℕ) := ((2 * i + 1) * δ)⁻¹
  have abel (f : ℝ → ℝ) (z : f 0 = 0) : ∑ a ∈ insertNone (range n), a.elim (w n) (fun i => w i - w (i + 1)) * f ((a.elim n (· + 1) * δ) ^ 2) =
      ∑ i ∈ range n, (f (((i + 1) * δ) ^ 2) - f ((i * δ) ^ 2)) / ((2 * i + 1) * δ) := by
    simp only [sum_insertNone, Option.elim, w]
    induction n with
    | zero => simp [z]
    | succ n i => rw [sum_range_succ, sum_range_succ, ← i]; push_cast; ring
  simp only [Ruzsa.radius, add_zero, mul_zero, zero_mul, mul_one, add_le_add_iff_left, ← abel _ x.over.isHull.zero]
  refine sum_hull_le x ?_ (fun _ _ => sq_nonneg _) fun u u0 => ?_
  · rintro (_ | i) - <;> simp only [Option.elim, w, sub_nonneg]
    · positivity
    · gcongr; simp
  obtain ⟨s, s0, rfl⟩ : ∃ s ≥ 0, s ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt u0⟩
  rw [abel (min (s ^ 2)) (min_eq_right u0), Real.sqrt_sq s0]
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub (fun i : ℕ => min s (i * δ)) n).trans_le (by simp [s0.le]))
  have z : 0 ≤ i * δ := by positivity
  rw [div_le_iff₀ (by positivity), Nat.cast_succ, add_one_mul, add_one_mul, mul_assoc 2]
  generalize i * δ = x at z
  have sq {y : ℝ} (h : 0 ≤ y) : min (s ^ 2) (y ^ 2) = min s y ^ 2 := (pow_left_monotoneOn.map_min s0 h).symm
  rw [sq z, sq (by positivity)]
  obtain h | h := le_total s x
  · simp [h, le_add_of_le_of_nonneg h d.le]
  rw [min_eq_right h]
  nlinarith [min_le_right s (x + δ), le_min h (le_add_of_nonneg_right d.le)]

theorem hullIn_le_sqrt (y : 𝓕.Rational Y) (z : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) (h : ∀ ε > 0, ∃ᶠ i in 𝓕.late, V.Compares ε (Y i.1, κ i.1) i.2) (l : 0 ≤ Λ) :
    𝓕.hullIn Y κ Λ ≤ √(Λ * 𝓕.vol Y) := by
  obtain rfl | l0 := l.eq_or_lt
  · simp
  obtain ⟨a, a0, rfl⟩ : ∃ a > 0, a ^ 2 = Λ := ⟨_, Real.sqrt_pos.2 l0, Real.sq_sqrt l⟩
  have h₁ {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) (j : ℕ) : 𝓕.hullIn Y κ (a ^ 2) ≤ a * (1 + a / ((j + 1) * δ)) * Ruzsa.radius (𝓕.hull Y) δ ε j := by
    have t (x : ℝ) := tendsto_term y.over.sourced (sq_nonneg x)
    refine le_of_tendsto_of_tendsto_of_frequently ((tendsto_hullIn y.over z l).comp 𝓕.tendsto_fst_ultrafilter)
      (((tendsto_finsetSum _ fun i _ => ((((t _).sub (t _)).add_const _).div_const _).add_const _).const_add _).const_mul _) ((h ε e).mp ?_)
    filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually (y.over.and z), 𝓕.eventually_over_and_pos] with ⟨n, q⟩ ⟨y, z⟩ ⟨o, q0⟩ ⟨M, m, om, m0, hi, lo⟩
    have u := 𝓕.sq_unit_pos n
    have c (x : ℝ) : x * 𝓕.unit n ^ 2 * (m / 𝓕.unit n ^ 2) = x * m := by rw [mul_assoc, mul_div_cancel₀ _ u.ne']
    exact Ruzsa.hull_le_radius V.polarised_const_rich y.top om o.top (mul_pos z u) (mul_pos q0 u) (div_pos m0 u) e.le (by rwa [c]) (by rwa [c]) a0 d j
  have h₂ {δ : ℝ} (d : 0 < δ) (j : ℕ) : 𝓕.hullIn Y κ (a ^ 2) ≤ a * (1 + a / ((j + 1) * δ)) * Ruzsa.radius (𝓕.hull Y) δ 0 j :=
    ge_of_tendsto (x := 𝓝[>] 0) (Continuous.continuousWithinAt (f := fun ε => a * (1 + a / ((j + 1) * δ)) * Ruzsa.radius (𝓕.hull Y) δ ε j)
      (by unfold Ruzsa.radius; fun_prop)) (eventually_nhdsWithin_of_forall fun _ e => h₁ d e j)
  rw [Real.sqrt_mul l, Real.sqrt_sq a0.le]
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e a
  refine (ge_of_tendsto' ((((((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const d).const_div_atTop a).const_add 1).const_mul
    a).mul_const (δ + √(𝓕.vol Y))) fun j => by grw [h₂ d j, radius_le y d]).trans (by linarith)

theorem Rational.hullIn_le_sqrt (x : 𝓕.Rational X) (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), ∀ Y, ∀ σ > 0,
    𝓕.HasShare Y (fun n => (p n).1 * X n) σ → ∀ Λ ≥ 0, 𝓕.hullIn Y (fun n => (p n).2) Λ ≤ √(Λ * 𝓕.vol Y) := by
  have := 𝓕.scales
  have (j : ℕ) (z : 0 < (j : ℝ)⁻¹) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), ∀ᶠ q in V.pads ((j : ℝ)⁻¹ * 𝓕.unit n),
      V.Compares (j : ℝ)⁻¹ (p.1 * X n, p.2) q := by
    obtain ⟨R, r⟩ := x.exists_narrow (ε := (j : ℝ)⁻¹ / 8) (by positivity)
    filter_upwards [r, 𝓕.large.eventually (V.eventually_compares z j.cast_inv_le_one w z R 𝓢)] with n r h using h _ r
  filter_upwards [eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 fun z => pads_of_eventually (this j z), 𝓕.eventually_isPad w]
    with p h pad Y σ s y Λ l
  have r := y.rational (pad.rational.mul x) s
  refine Family.hullIn_le_sqrt r pad.pos (fun ε e no => ?_) l
  obtain ⟨j, no, z, lt⟩ := (tendsto_inv_nat.eventually ((𝓕.eventually_iff_eventually_pads.1 no).and (Ioo_mem_nhdsGT (mul_pos e s)))).exists
  obtain ⟨n, no, h, lt, x, o, p0, y⟩ := (no.and ((h j z).and (((y.share.const_mul ε).eventually_const_lt lt).and ((pad.over.mul x.over).and
    (r.over.and (pad.pos.and y.sub)))))).exists
  have := 𝓕.pads_neBot z n
  obtain ⟨q, no, h, -, q0⟩ := (no.and (h.and (𝓕.pad_over z n))).exists
  exact no (h.sub x o y p0 q0 e ((le_div_iff₀ x.pos).1 (lt.le.trans_eq (mul_div_assoc' ..))))

theorem Rational.hullAt_le (x : 𝓕.Rational X) : ∃ C, ∀ᶠ j : ℕ in atTop, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ Λ ≥ 0, 𝓕.hullAt (X ^ j) (η * j) Λ ≤ C * j * √Λ := by
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨D, d⟩ := x.narrow (1 / 4) (by simp)
  refine ⟨6 * (|C| + |D|), (eventually_gt_atTop 0).mono fun j j0 η ⟨w, w1⟩ Λ l => le_of_forall_gt_imp_ge_of_dense fun b lt => ?_⟩
  have z : 0 < η * j := by positivity
  have y := x.pow j
  refine hullAt_le_of_eventually y.over.sourced z l (eventually_of_pads ?_)
  filter_upwards [y.hullIn_le_sqrt z, 𝓕.eventually_isPad z, pads_of_eventually (.of_forall fun n => c _ (mul_pos z (𝓕.unit_pos n)))] with p h pad c
  have r : 𝓕.Rational fun n => (p n).1 * (X ^ j) n := pad.rational.mul y
  have v := (Power.above_low r.over).le (C := (|C| + |D|) * j) <| Eventually.frequently <| ((tendsto_id.const_mul_atTop' j0).eventually d).mono fun i d => by
    filter_upwards [c, d] with n c d
    have := 𝓕.unit_pos n
    rw [Pi.pow_apply, mul_pow, ← pow_mul]
    refine (((Polarised.Narrow.of_width c.1 le_rfl).pow i).mul d).mono ?_ (by simp)
    simp only [id, Nat.cast_mul]
    linear_combination j * i * 𝓕.unit n * (η * le_abs_self C + |C| * w1 + le_abs_self D)
  refine (tendsto_hullIn r.over pad.pos l).eventually_le_const (((h _ 1 one_pos (.refl r.over) Λ l).trans ?_).trans_lt lt)
  rw [Real.sqrt_mul l, mul_comm, Power.vol_eq_low r]
  gcongr
  exact (Real.sqrt_le_left (by positivity)).2 (by linarith [sq_nonneg ((|C| + |D|) * j)])

end Family
end SteinbergRankThree.Hodge
