import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SpanningField

noncomputable section
namespace RankTwoForms.Bases.Spanning
open GaussianFoundations GaussianFoundations.Galois Maass Real Filter Topology Member

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C : ℕ} (A : Spanning h C) {X N : Sys Ω} {s : Multiset Member}
  {K δ w ℓ ε : ℝ} {t : Set (Sys Ω)}

structure Absorbs (X : Sys Ω) (a : Fin 2 → ℝ) (σ : ℝ) (t : Set (Sys Ω)) : Prop where
  alg : A.Alg X
  deg_le (i) : deg h X i ≤ a i
  ent_le : ∀ N ∈ t, A.Alg N → ∀ e : Fin 2 → ℝ, (∀ i, a i + deg h N i ≤ e i) → ent k (X * N) ≤ σ + (log (e 0) + log (e 1))

theorem log_grow (e : 0 ≤ ε) (p : 0 < w) : log ((1 + ε) * w) ≤ log w + ε := by
  rw [log_mul (by positivity) p.ne']; linarith [log_le_sub_one_of_pos (x := 1 + ε) (by positivity)]

structure IsScaleDegreeBounded (K δ w : ℝ) (s : Multiset Member) (ℓ : ℝ) : Prop where
  tame : Tame K s
  pos : 0 < ℓ
  small : ℓ ≤ δ * w
  le : ∀ m ∈ s, ∀ i, ℓ ≤ m.scale i
  deg (i) : halfWeightedDegree s i ≤ w

theorem isScaleDegreeBounded_bdd (k2 : 2 ≤ K) (d0 : 0 < δ) (d1 : δ ≤ 1) (w0 : 0 < w) :
    ∃ B, ∀ s ℓ, IsScaleDegreeBounded K δ w s ℓ → ent k (A.prod s) + (2 + δ) * log ℓ - C * log (s.card + δ⁻¹) ≤ B := by
  refine ⟨(2 + δ) * log w + C * (log K - log (δ / (C + 1))) + δ + 2, fun s ℓ ⟨t, p, l, le, d⟩ => ?_⟩
  have o : 1 ≤ w / ℓ := (one_le_div p).2 (by nlinarith)
  have z := log_nonneg o
  have i := (one_le_inv₀ d0).2 d1
  have c : 1 ≤ s.card + δ⁻¹ := le_add_of_nonneg_of_le s.card.cast_nonneg i
  have k1 : 1 ≤ K := by linarith
  have a : K ≤ K * (s.card + δ⁻¹) * (1 + log (w / ℓ)) := by grw [← c, ← z]; simp
  have e := A.ent_prod (s := s.map (· * of ℓ⁻¹ ℓ⁻¹)) (k2.trans a) (by grw [← k1, ← z]; simpa using d0.le) o (by grw [← k1, ← c]; simp)
    ((t.mul (inv_pos.2 p)).mono a) (Multiset.forall_mem_map_iff.2 fun m a i => by
      simpa [scale_diag, p, ← div_eq_mul_inv, one_le_div, div_le_div_iff_of_pos_right, le m a] using ((le_degree a i).trans (degree_le_weightedDegree ..)).trans (d i))
  have b := log_le_self (x := δ / (C + 1) * (1 + log (w / ℓ))) (by positivity)
  have u : C * (δ / (C + 1)) ≤ δ := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  simp (disch := positivity) only [log_mul, A.ent_mul] at e b
  linear_combination e + (C : ℝ) * b + (1 + log (w / ℓ)) * u + (2 + δ) * log_div w0.ne' p.ne'

theorem exists_efficient {Z : Multiset Member} (W : ℝ) (k2 : 2 ≤ K) (t : Tame K Z) (w0 : 0 < w) (e : 0 < ε) : ∃ s, Tame K s ∧ (∀ i, halfWeightedDegree s i ≤ w) ∧
    ∀ z ≤ Z, ∀ n : ℕ, 1 ≤ n → ∀ v ≤ W, (∀ i, w + halfWeightedDegree z i ≤ v) →
      ent k ((A.prod s * A.prod z) ^ n) ≤ ent k (A.prod s) + 2 * (log v - log w) + (C + 3) * log n + ε := by
  obtain ⟨δ, d0, d1, de, dz⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ * (1 + (log W - log w) + C * Z.card) ≤ ε ∧ ∀ m ∈ Z, ∀ i, δ * w ≤ m.scale i := by
    have u (c) {b : ℝ} (p : 0 < b) : ∀ᶠ δ in 𝓝 0, δ * c ≤ b := ((continuous_mul_const c).tendsto 0).eventually_le_const (by simpa)
    exact ((eventually_le_nhds one_pos).and ((u _ e).and (Z.finite_toSet.eventually_all.2 fun m _ => eventually_all.2 fun i => u _ (m.pos i)))).exists_gt
  obtain ⟨B, b⟩ := A.isScaleDegreeBounded_bdd k2 d0 d1 w0
  let f (p : {p : Multiset Member × ℝ // IsScaleDegreeBounded K δ w p.1 p.2}) := ent k (A.prod p.1.1) + (2 + δ) * log p.1.2 - C * log (p.1.1.card + δ⁻¹)
  have : Nonempty {p : Multiset Member × ℝ // IsScaleDegreeBounded K δ w p.1 p.2} := ⟨(0, δ * w), .zero, by positivity, le_rfl, by simp, fun _ => w0.le⟩
  obtain ⟨⟨⟨s, ℓ⟩, r⟩, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup f) d0)
  refine ⟨s, r.tame, r.deg, fun z le n n1 v vW d => ?_⟩
  have wv : w ≤ v := by linarith [d 0, weightedDegree_nonneg z 0]
  have v0 := w0.trans_le wv
  have n1' : (1 : ℝ) ≤ n := by simpa
  have l0 : 0 < ℓ := r.pos
  have c0 : 0 < w / (n * v) := by positivity
  have r' : IsScaleDegreeBounded K δ w ((n • (s + z)).map (· * of (w / (n * v)) (w / (n * v)))) (ℓ * (w / (n * v))) := by
    refine ⟨(r.tame.add fun m a => t m (Multiset.mem_of_le le a)).nsmul.mul c0, by positivity,
      (mul_le_of_le_one_right l0.le (div_le_one_of_le₀ (by nlinarith) (by positivity))).trans r.small, Multiset.forall_mem_map_iff.2 fun m a i => ?_, fun i => ?_⟩
    · simpa [scale_diag, c0] using (Multiset.mem_add.1 (Multiset.mem_of_mem_nsmul a)).elim (r.le m · i) fun a => r.small.trans (dz m (Multiset.mem_of_le le a) i)
    · grw [halfWeightedDegree_map_mul c0, weightedDegree_nsmul, halfWeightedDegree_add, r.deg i, d i]; exact le_of_eq (by field)
  have key {s ℓ} (r : IsScaleDegreeBounded K δ w s ℓ) := le_ciSup (f := f) ⟨B, Set.forall_mem_range.2 fun p => b _ _ p.2⟩ ⟨(s, ℓ), r⟩
  replace key := key r'
  have c : log (n * (s.card + z.card) + δ⁻¹) ≤ log (n * (s.card + δ⁻¹)) + δ * Z.card := by
    grw [← log_grow (by positivity) (by positivity), ← Multiset.card_le_card le]
    exact log_le_log (by positivity) (by
      linear_combination δ⁻¹ * n1' + (n * s.card * z.card : ℝ) * d0.le - (n * z.card : ℝ) * mul_inv_cancel₀ d0.ne')
  simp (disch := positivity) only [f, Multiset.card_map, Multiset.card_nsmul, Multiset.card_add, Nat.cast_mul, Nat.cast_add, A.ent_mul, prod_nsmul, prod_add,
    log_mul, log_div] at key best c
  linear_combination key + best.le + (C : ℝ) * c + de + δ * log_le_log v0 vW + log n * d1

variable [Complete Ω]

theorem exists_ladder {u x : ℝ} (u0 : 0 < u) (x0 : 0 < x) (x1 : x ≤ 1 / 3) (j : ℕ) : ∃ G, Tame (36 / x ^ 2 ^ j) G ∧ weight G ≤ 500 * x * u ∧
    (∀ i, (x ^ 2 ^ j) ^ 2 * u + halfWeightedDegree G i ≤ (1 + 2 * x ^ 2) * (x ^ 2 * u)) ∧ ∀ s, (∀ i, halfWeightedDegree s i ≤ (x ^ 2 ^ j) ^ 2 * u) →
      ent k (A.prod s) + 2 * log (x ^ 2 * u) ≤ ent k (A.prod (s + G)) + 2 * log ((x ^ 2 ^ j) ^ 2 * u) + 21 * x ^ 2 := by
  induction j generalizing x with
  | zero => exact ⟨0, .zero, by simp; positivity, fun _ => by simp [x0, u0, sq_nonneg], fun _ _ => by simp; positivity⟩
  | succ j ih =>
  have x2 : x ^ 2 ≤ 1 / 9 := by nlinarith
  obtain ⟨G, t, w, d, e⟩ := ih (pow_pos x0 2) (by linarith)
  obtain ⟨v, f, d', t'⟩ := A.exists_pair (D := x ^ 2 * u) x0 x1 (by positivity)
  rw [pow_succ' 2, pow_mul]
  refine ⟨G + v, t.add (t'.mono ?_), ?_, fun i => ?_, fun s l => ?_⟩
  · rw [← pow_mul]; gcongr; exact pow_le_of_le_one x0.le (by linarith) (by positivity)
  · grw [weight_add, w, t'.weight_le (by positivity) d', show 1 + x ^ 2 / 2 ≤ 2 by linarith,
      show 4 * (1 + 36 / x) * (2 * (x ^ 2 * u)) = 8 * (x + 36) * x * u by field]
    linear_combination 508 * x * u * x1 + 128 / 3 * u * x0.le
  · rw [halfWeightedDegree_add]; linear_combination d i + d' i + 2 * x ^ 4 * u * pow_le_pow_left₀ (b := 1 / 2) (sq_nonneg x) (by linarith) 2
  have y := f.ent_le (u := fun _ => x ^ 2 * (x ^ 2 * u)) A.rich (A.alg (s + G)).rat (fun _ => le_rfl) fun _ => mul_le_of_le_one_left (by positivity) (by linarith)
  have b (i) : deg h (A.prod (s + G)) i / (x ^ 2 * (x ^ 2 * u)) ≤ 1 + 2 * (x ^ 2) ^ 2 := by
    grw [div_le_iff₀ (by positivity), A.deg_prod, halfWeightedDegree_add]; linarith [d i, l i]
  rw [Fin.sum_univ_two, log_div (by positivity) (by positivity), ← prod_add, add_assoc s] at y
  replace e := e s l
  rw [show (x ^ 2) ^ 2 * u = x ^ 2 * (x ^ 2 * u) by ring] at e
  linear_combination y + e + b 0 + b 1 + 25 * x ^ 2 * x2 + 11 / 9 * sq_nonneg x

theorem exists_multiple (f : t.Finite) : ∃ W, A.Alg W ∧ ∀ N ∈ t, A.Alg N → ∀ X : Sys Ω, X.Over k F → ent k (X * N) ≤ ent k (X * W) := by
  classical
  refine ⟨∏ N ∈ f.toFinset with A.Alg N, N, .prod (by simp), fun N m a X x => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (a := N) (by simp [m, a]), ← mul_assoc]
  exact ent_le_mul A.rich (x.mul a.1).1 (Alg.prod (A := A) (by simp)).1

theorem exists_absorbs {η d : ℝ} (e0 : 0 < η) (e1 : η ≤ 1) (d0 : 0 < d) (f : t.Finite) : ∃ s, weight s ≤ 6000 / η * d ∧
    (∀ n : ℕ, 1 ≤ n → ent k (A.prod s ^ n) ≤ ent k (A.prod s) + (C + 3) * log n + η) ∧
      A.Absorbs (A.prod s) (fun _ => d) (ent k (A.prod s) - 2 * log d + η) t := by
  obtain ⟨x, rfl⟩ : ∃ x, η = 10 * x := ⟨η / 10, by ring⟩
  have x0 : 0 < x := by linarith
  have x2 : 47 * x ^ 2 ≤ 10 * x := by nlinarith
  obtain ⟨u, u0, du⟩ : ∃ u > 0, (1 + 2 * x ^ 2) * (x ^ 2 * u) = d := ⟨d / ((1 + 2 * x ^ 2) * x ^ 2), by positivity, by field⟩
  obtain ⟨W, aw, mult⟩ := A.exists_multiple f
  obtain ⟨Z, c, c0, cost⟩ := aw.exists_prod
  obtain ⟨ε, ε0, εx⟩ : ∃ ε > 0, (1 + c) * ε = x ^ 2 := ⟨x ^ 2 / (1 + c), by positivity, by field⟩
  obtain ⟨T, dT, zT, nT⟩ : ∃ T, d ≤ T ∧ (∀ i, d + halfWeightedDegree Z i ≤ ε * T) ∧ ∀ N ∈ t, ∀ i, d + deg h N i ≤ T := ((eventually_ge_atTop d).and
    ((eventually_all.2 fun _ => (tendsto_id.const_mul_atTop ε0).eventually_ge_atTop _).and
      (f.eventually_all.2 fun _ _ => eventually_all.2 fun _ => eventually_ge_atTop _))).exists
  have T0 := d0.trans_le dT
  obtain ⟨z, z0, l⟩ := Degree.exists_small (b := 0) (fun z => max (z - 1) (max (z ^ 2 - ε) (z ^ 2 * T - u))) (by simp [ε0, u0])
  simp only [max_lt_iff, sub_neg] at l
  have ty : Tendsto (fun j : ℕ => x ^ 2 ^ j) atTop (𝓝[>] 0) :=
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one x0 (by linarith)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨j, ⟨k2, tz⟩, small⟩ := (((ty.inv_tendsto_nhdsGT_zero.const_mul_atTop (r := 36 / z) (by positivity)).eventually ((eventually_ge_atTop 2).and (Tame.eventually Z))).and
    (((Continuous.tendsto (f := fun y => 4 * (y + 36 / z) * y * u) (by fun_prop) 0).comp (ty.mono_right nhdsWithin_le_nhds)).eventually_le_const (u := d) (by simpa))).exists
  obtain ⟨G, tg, wg, dg, climb⟩ := A.exists_ladder u0 x0 (by linarith) j
  have y0 := pow_pos x0 (2 ^ j)
  have y1 : x ^ 2 ^ j ≤ 1 / 3 := (pow_le_of_le_one x0.le (by linarith) (by positivity)).trans (by linarith)
  simp only [Pi.inv_apply, Function.comp, ← div_eq_mul_inv, div_div, du] at k2 tz small dg
  generalize x ^ 2 ^ j = y at *
  have w0 : 0 < y ^ 2 * u := by positivity
  have wd : y ^ 2 * u ≤ d := by linarith [dg 0, weightedDegree_nonneg G 0]
  have ze : (z * y) ^ 2 ≤ ε := by grw [y1]; linarith [l.2.1, sq_nonneg z]
  have bw : (z * y) ^ 2 * T ≤ y ^ 2 * u := by linear_combination y ^ 2 * l.2.2.le
  obtain ⟨V, fine, dv, tv⟩ := A.exists_pair (mul_pos z0 y0) (by grw [l.1, one_mul, y1]) T0
  obtain ⟨s, ts, ds, best⟩ := A.exists_efficient ((1 + 2 * ε) * T) k2 (((tg.mono (by gcongr; grw [l.1, one_mul])).add tv).add tz) w0 ε0
  have dx (i) : deg h (A.prod (s + G)) i ≤ d := by grw [A.deg_prod, halfWeightedDegree_add, ds, dg]
  have ld := du ▸ log_grow (ε := 2 * x ^ 2) (w := x ^ 2 * u) (by positivity) (by positivity)
  replace climb := climb s ds
  refine ⟨s + G, ?_, fun n n1 => ?_, A.alg _, dx, fun N m a e le => ?_⟩
  · have : 4 * (1 + 36 / (z * y)) * (y ^ 2 * u) = 4 * (y + 36 / z) * y * u := by field
    grw [weight_add, ts.weight_le (by positivity) ds, this, small, wg, div_mul_eq_mul_div, le_div_iff₀ e0]
    linear_combination d * e1 + 5000 * du + 999 * d0.le + 10000 * x ^ 4 * u0.le
  · have := best G (by simp [add_assoc]) n n1 d (by nlinarith only [dT, T0, ε0]) dg
    rw [← prod_add] at this; linarith [mul_nonneg c0 ε0.le, sq_nonneg x]
  have up := best _ le_rfl 1 le_rfl _ le_rfl fun i => by
    simp only [halfWeightedDegree_add]; linear_combination dg i + dv i + zT i + T / 2 * (ze + ε0.le)
  have lo := fine.ent_add_le (u := fun _ => y ^ 2 * u) A.rich (A.alg s).rat (fun _ => bw) (fun _ => wd.trans dT) fun i => (A.deg_prod s i).trans (ds i)
  have back := fine.ent_add_le A.rich ((A.alg (s + G)).mul a).rat (fun i => by linarith [deg_nonneg h N i]) (nT N m) fun i => by
    grw [(A.alg _).rat.deg_mul a.rat, dx]
  have o := (A.alg (s + G)).1.mul fine.over
  have el (i) := log_le_log (add_pos_of_pos_of_nonneg d0 (deg_nonneg h N i)) (le i)
  grw [ent_le_mul A.rich ((A.alg s).1.mul fine.over).1 (A.alg G).1, mul_right_comm, ← prod_add] at lo
  rw [mul_right_comm] at back
  rw [pow_one, Nat.cast_one, log_one, prod_add, prod_add, ← mul_assoc, ← mul_assoc, ← A.prod_add (s := s)] at up
  simp only [Fin.sum_univ_two] at lo back
  linear_combination back + el 0 + el 1 + mult N m a _ o + cost _ o + ent_le_mul A.rich o.1 (A.alg Z).1 + c * lo +
    (1 + c) * (up + 2 * log_grow (ε := 2 * ε) (by positivity) T0 + 17 * ze) + climb + 2 * ld + 22 * εx + x2

end RankTwoForms.Bases.Spanning
