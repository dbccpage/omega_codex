import Gln.GaussianModel.TensorProducts.Base.GoodBands
import Gln.GaussianModel.TensorProducts.Base.Infinity.ConvexBands
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules

noncomputable section
namespace GaussianTensorProducts.Base
open Grand Grand.𝔸 Grand.Limit Real Set MeasureTheory Theory
open FormsAsCovers.Graph (timesAt)
open FormsAsCovers.Graph.GraphBandOrders (IsPair theta exists_Ico densityTime_ne_zero isPair_gauss)
open Infinity (line line_apply line_eq turns hasSum_theta)
open scoped SchwartzMap

local notation "V" => Euc (Fin 1)

section
variable {c : Chain 1} {t σ w x B : ℝ} {u : V} {F G : 𝓢(V, ℝ)}

theorem norm_eq (u : V) : ‖u‖ = |u 0| := (congrArg _ (line_eq u)).symm.trans (line.norm_map _)

theorem mem_lattice_iff (h : t ∈ timesAt c σ) : u ∈ points c t ↔ ∃ k : ℤ, u 0 = k * exp (-σ) := by
  obtain ⟨-, -, g, d, e⟩ := h
  have ap (v : Fin 1 → ℤ) : WithLp.toLp 2 (g.mulVec (FormsAsCovers.Tube.ι v)) = u ↔ u 0 = v 0 * g 0 0 := by
    simp [PiLp.ext_iff, Matrix.mulVec, dotProduct, FormsAsCovers.Tube.ι, mul_comm, eq_comm]
  rw [← SetLike.mem_coe, e, ← d, Matrix.det_fin_one]
  refine ((exists_congr ap).trans (Equiv.funUnique (Fin 1) ℤ).exists_congr_left).trans ?_
  obtain k | k := abs_choice (g 0 0) <;> rw [k]
  exacts [.rfl, (Equiv.neg ℤ).exists_congr (by simp)]

theorem exp_le_norm (h : t ∈ timesAt c σ) (m : u ∈ points c t) (z : u ≠ 0) : exp (-σ) ≤ ‖u‖ := by
  obtain ⟨k, e⟩ := (mem_lattice_iff h).1 m
  rw [← norm_ne_zero_iff] at z
  rw [norm_eq, e, abs_mul, abs_exp] at z ⊢
  exact le_mul_of_one_le_left (exp_nonneg _) (mod_cast Int.one_le_abs (by simpa using z))

theorem line_mem (h : t ∈ timesAt c σ) : line (exp (-σ)) ∈ points c t := (mem_lattice_iff h).2 ⟨1, by simp⟩

theorem lt_of_clean (k : Clean c w x) (l : t < x) (h : t ∈ timesAt c σ) : w < exp (-σ) :=
  not_le.1 fun le => by simpa using (k t l).2 _ (line_mem h) (by simpa)

theorem exists_position (T : t ∈ c.times 1) (m : u ∈ points c t) (z : u ≠ 0) (l : ‖u‖ ≤ 1) (s : c.z = 0) : ∃ σ ≥ 0, t ∈ timesAt c σ :=
  let ⟨σ, _, h, _⟩ := (turns c).lattice s T fun e => z (AddSubgroup.mem_bot.1 (e ▸ m))
  ⟨σ, by simpa using (exp_le_norm h m z).trans l, h⟩

theorem abs_integral_le {S : Set ℝ} {f b : ℝ → ℝ} (meas : MeasurableSet S) (z : ∀ σ, 0 ≤ b σ) (h : ∀ t ∈ S, f t = 0 ∨ ∃ σ, t ∈ timesAt c σ ∧ |f t| ≤ b σ)
    (sum : ∀ T : Finset ℝ, (∀ σ ∈ T, densityTime c σ ≠ 0) → ∑ σ ∈ T, densityTime c σ * b σ ≤ B) : |∫ t in S, f t| ≤ B := by
  have M (σ) : MeasurableSet (timesAt c σ) := have ⟨_, _, e⟩ := exists_Ico c σ; e ▸ measurableSet_Ico
  have : Countable {σ | densityTime c σ ≠ 0} := ((Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) M
    fun _ _ n => disjoint_left.2 fun _ a b => n (FormsAsCovers.Graph.GraphBandOrders.position_eq a b)).mono fun σ n => pos_iff_ne_zero.2 (ENNReal.toReal_ne_zero.1 n).1).to_subtype
  refine (norm_integral_le_lintegral_norm f).trans (ENNReal.toReal_le_of_le_ofReal (by simpa using sum ∅) ?_)
  grw [setLIntegral_mono' meas (g := fun t => ∑' σ : {σ | densityTime c σ ≠ 0}, (timesAt c σ).indicator (fun _ => ENNReal.ofReal (b σ)) t), setLIntegral_le_lintegral]
  · rw [lintegral_tsum fun _ => aemeasurable_const.indicator (M _)]
    refine ENNReal.summable.tsum_le_of_sum_le fun T => ?_
    grw [← sum (T.map (.subtype _)) fun _ => T.property_of_mem_map_subtype, Finset.sum_map,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..) (z _)]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [lintegral_indicator_const (M _), ENNReal.ofReal_mul' (z _), mul_comm, densityTime, ofReal_measureReal (let ⟨_, _, e⟩ := exists_Ico c σ; by simp [e])]; rfl
  · intro t m
    obtain e | ⟨σ, k, l⟩ := h t m
    · simp [e]
    exact le_trans (by rw [indicator_of_mem k]; exact ENNReal.ofReal_le_ofReal l) (ENNReal.le_tsum ⟨σ, densityTime_ne_zero.2 ⟨t, k⟩⟩)

theorem cell_value_eq_zero_of_finite (s : c.z = 0) (s' : c.mirror.z = 0) (p : IsPair F G) (z : G 0 = 0) : c.late (Test.cell F 0 1) = 0 := by
  by_cases l : Chain.HasRealLine c.core
  · exact FormsAsCovers.Graph.GraphBandOrders.second_half_eq_zero fun ξ m => by simp [p.mirror_apply, (turns c).perp_real l m, z]
  have q := p.dilate two_pos
  obtain ⟨F', k⟩ := q.schwartz
  rw [← k] at q
  have two : (2⁻¹ : ℚ) ≠ 0 := by simp
  have a := FormsAsCovers.Graph.GraphBandOrders.second_half_eq_zero (c := c) (φ := Test.cell F 0 1 - (2 : ℝ) • Chain.shrink 2⁻¹ (Test.cell F' 0 1)) fun ξ m => by
    simp only [map_sub, Test.mirror.map_smul, Chain.mirror_shrink two, inv_inv, Test.sub_apply, Test.smul_apply, Chain.shrink_apply two_ne_zero, p.mirror_apply,
      q.mirror_apply, FormsAsCovers.Graph.GraphBandOrders.real_two]
    by_cases o : finite ξ ∈ 𝔸.lattice (Fin 1) 1 <;> simp only [(turns c).double l m, o] <;> simp
  rw [map_sub, map_smul, c.tailPart_shrink_of_integral_zero _ (by simp [q.integral_cell, z]), smul_eq_mul] at a
  have r : IsPair ⇑(F - F') _ := p.sub q
  have b := ((turns c).hasSum (turns _) ⟨s, s'⟩ r (by simp [k]) (by simp [z])).unique ((turns c).hasSum_mul_theta_angle s r (by simp [k]) (by simp [z]))
  rw [Test.cell_sub, c.late.map_sub] at b
  linarith

theorem exists_theta_le (p : IsPair F G) (K : ℕ) : ∃ C, ∀ σ ≥ 0, |theta F (-σ) (.refl ..) - F 0| ≤ C * exp (-(K * σ)) := by
  obtain ⟨C, C0, h⟩ := F.decay (K + 2) 0
  refine ⟨C * ∑' k : ℤ, 1 / (k : ℝ) ^ 2, fun σ z => ?_⟩
  rw [mul_right_comm]
  refine ((hasSum_theta p (x := exp σ) (by simp) _).sub (hasSum_ite_eq 0 (F 0))).norm_le_of_bounded
    ((summable_one_div_int_pow.2 one_lt_two).hasSum.mul_left _) fun k => ?_
  split_ifs with e
  · simp [e]
  have one : (1 : ℝ) ≤ |(k : ℝ)| := mod_cast Int.one_le_abs e
  have := h (line (exp σ * k))
  rw [norm_iteratedFDeriv_zero, line.norm_map, norm_eq_abs, abs_mul, abs_exp, pow_add] at this
  rw [sub_zero, exp_neg, mul_one_div, ← div_eq_mul_inv, div_div, le_div_iff₀' (by positivity), exp_nat_mul, ← sq_abs (k : ℝ)]
  refine this.trans' ?_; gcongr
  exacts [le_mul_of_one_le_right (exp_nonneg _) one, le_mul_of_one_le_left (abs_nonneg _) (one_le_exp z)]

theorem exists_envelope (p : IsPair F G) : ∃ E : ℝ → ℝ, (∀ σ, 0 ≤ E σ) ∧ (∀ K : ℕ, ∃ C, ∀ σ, E σ ≤ C * exp (-(K * |σ|))) ∧
    ∀ σ O, (σ ≤ 0 → |theta F σ O - F 0| ≤ E σ) ∧ (0 ≤ σ → |theta F σ O - exp σ * G 0| ≤ E σ) := by
  refine ⟨fun σ => |theta F (-|σ|) (.refl ..) - F 0| + exp |σ| * |theta G (-|σ|) (.refl ..) - G 0|, fun _ => by positivity, fun K => ?_, fun σ O => ?_⟩
  · obtain ⟨C, a⟩ := exists_theta_le p K; obtain ⟨D, b⟩ := exists_theta_le p.symm (K + 1)
    refine ⟨C + D, fun σ => ?_⟩
    dsimp only; grw [a _ (abs_nonneg σ), b _ (abs_nonneg σ), mul_left_comm, ← exp_add]; push_cast; exact le_of_eq (by ring_nf)
  rw [Infinity.theta_eq p]
  refine ⟨fun l => le_add_of_le_of_nonneg (by rw [abs_of_nonpos l, neg_neg]) (by positivity), fun l => le_add_of_nonneg_of_le (abs_nonneg _) ?_⟩
  rw [abs_of_nonneg l, p.theta_eq, ← mul_sub, abs_mul, abs_exp]

end

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R L : ι → ℝ} {𝒯 : Theory R P}

variable (P R) in
theorem exists_integral_le {E : ℝ → ℝ} (z : ∀ σ, 0 ≤ E σ) (dec : ∀ K : ℕ, ∃ C, ∀ σ, E σ ≤ C * exp (-(K * |σ|))) : ∃ (C : ℝ) (δ : ι → ℝ), Negligible R δ ∧
    ∀ i (p : P) {S : Set ℝ} {f : ℝ → ℝ} {M L : ℝ}, MeasurableSet S → 0 ≤ M → log (big (R i)) ≤ L →
      (∀ t ∈ S, f t = 0 ∨ ∃ σ, t ∈ timesAt (det p) σ ∧ (|f t| ≤ E σ ∨ |σ| ≤ L ∧ |f t| ≤ M + E σ)) → |∫ t in S, f t| ≤ (M + C) * ceiling L p + δ i * majorant p := by
  obtain ⟨B, -, total⟩ := Infinity.exists_sum_le
  obtain ⟨A, A0, tau⟩ := exists_tau_le P
  obtain ⟨C, sup⟩ := dec 0
  simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one] at sup
  obtain ⟨δ, small, pos, tail⟩ := exists_negligible (R := R) (Q := fun i δ => ∀ σ, log (big (R i)) ≤ |σ| → A * exp (A * |σ|) * E σ ≤ δ * exp (-|σ|))
    (fun i a b l h σ k => by grw [h σ k, l]) fun K => by
      obtain ⟨D, l⟩ := dec (K + ⌈A⌉₊ + 1)
      have D0 : 0 ≤ D := by simpa using (z 0).trans (l 0)
      refine ⟨A * D, fun i σ k => ?_⟩
      rw [← exp_log (big_pos (R i)), ← exp_nat_mul, div_mul_eq_mul_div, mul_div_assoc, ← exp_sub]
      grw [l, mul_mul_mul_comm, ← exp_add]; gcongr; push_cast
      nlinarith [Nat.le_ceil A, abs_nonneg σ, K.cast_nonneg (α := ℝ)]
  refine ⟨C, _, small.mul_bounded (.const B), fun i p S f M L meas M0 l h => ?_⟩
  have L0 := neg_le_self ((log_nonneg (one_le_big (R i))).trans l)
  have C0 := (z 0).trans (sup 0); have h0 := majorant_pos p; have d0 := pos i
  have p0 (σ) := plateau_nonneg (σ := σ) L0 one_pos
  have p1 {σ} (k : |σ| ≤ L) := plateau_eq_one one_pos (abs_le.1 k).1 (abs_le.1 k).2
  refine abs_integral_le (c := det p) (b := fun σ => M * plateau (-L) L 1 σ + E σ) meas (fun σ => add_nonneg (mul_nonneg M0 (p0 σ)) (z σ))
    (fun t m => (h t m).imp_right (.imp fun σ => .imp_right ?_)) fun T m => ?_
  · rintro (k | ⟨u, k⟩); exacts [le_add_of_nonneg_of_le (mul_nonneg M0 (p0 σ)) k, by rwa [p1 u, mul_one]]
  have count : ∑ σ ∈ T, exp (-|σ|) ≤ B := by
    obtain ⟨τ, o⟩ := Infinity.exists_order (det p)
    have o : Infinity.IsOrder (det p) τ := by simpa using o 0
    simpa using total _ _ o 0 T fun σ k => o.eq_dwell (.inl (z_of_tau (m σ k))) ▸ m σ k
  grw [Finset.sum_le_sum (g := fun σ => (M + C) * (GaussianTensorProducts.tau p σ * plateau (-L) L 1 σ) + δ i * majorant p * exp (-|σ|)), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, count, (summable_tau_mul (plateau_compact L0 one_pos) p).sum_le_tsum T fun σ _ => mul_nonneg (tau_nonneg ..) (p0 σ), mul_right_comm]
  · rfl
  intro σ _
  have t0 := tau_nonneg p σ
  obtain k | k := le_total |σ| L
  · exact le_add_of_le_of_nonneg (by rw [p1 k]; nlinarith [sup σ]) (by positivity)
  have := mul_le_mul_of_nonneg_right (tau p σ) (z σ)
  nlinarith [mul_le_mul_of_nonneg_right (tail i σ (l.trans k)) h0.le, mul_nonneg C0 (mul_nonneg t0 (p0 σ))]

theorem vertical_sub_of_cvx {u v : ι → P → ℝ} {c e : ι → ℝ} (h : 𝒯.HasVerticalGraphs L) (g : 𝒯.Actual v) (b : Bounded R c) (k : Negligible R e)
    (l : ∀ i, ∀ p ∈ 𝒯.good i, z' p = 0 → |u i p - v i p| ≤ c i * ceiling (L i) p + e i * majorant p) : 𝒯.Cvx u → 𝒯.Vertical fun i p => u i p - v i p
  | ⟨H, _, s, near⟩ => by
    obtain ⟨δ, d, -, le⟩ := NegligibleOn.exists_pos near
    refine (h.vertical_of_near (s.sub g.size) b (k.add d) fun i p m z => ?_).near (near.sub .refl)
    have : |u i p - H i p| ≤ _ := le i p m
    linarith [l i p m z, abs_sub_le (H i p) (u i p) (v i p), abs_sub_comm (H i p) (u i p)]

variable (P R) in
theorem exists_isCut : ∃ (L : ι → ℝ) (x : ι → P → ℝ), (∀ i, 1 ≤ L i) ∧ Bounded R (fun i => exp (L i)) ∧ IsStop R (fun _ => det) (fun _ => 2) x ∧
    (∀ i p t, z p = 0 → ∀ u ∈ points (det p) t, u ≠ 0 → ‖u‖ ≤ 1 → x i p - t ≤ ceiling (L i) p) ∧
    ∀ {𝒯 : Theory R P}, 𝒯.HasVerticalGraphs L → 𝒯.Sharp (fun _ => det) → 𝒯.IsCut (fun _ => det) (fun _ => 3) x := by
  obtain ⟨x, st⟩ := ((dets P).family R).exists_stop (.const (2 : ℝ)) fun _ => two_pos
  obtain ⟨K, bK, one, clean⟩ := st.clean
  obtain ⟨L, bL, L1, Lr, range⟩ : ∃ L : ι → ℝ, Bounded R (fun i => exp (L i)) ∧ (∀ i, 1 ≤ L i) ∧ (∀ i, log (big (R i)) ≤ L i) ∧
      ∀ i p t σ, z p = 0 → t < x i p → t ∈ timesAt (det p) σ → σ ≤ L i := by
    have a (i) := log_nonneg (one i); have b (i) := log_nonneg (one_le_big (R i)); have c (i) := one_pos.trans_le (one i)
    refine ⟨fun i => log (K i) + log (big (R i)) + 1, by simp only [exp_add, exp_log (c _), exp_log (big_pos _)]; bounded, fun i => by linarith [a i, b i],
      fun i => by linarith [a i], fun i p t σ z l m => ?_⟩
    linarith [(log_lt_iff_lt_exp (inv_pos.2 (c i))).2 (lt_of_clean (clean i p z) l m), log_inv (K i), b i]
  have early {F G : 𝓢(V, ℝ)} (pair : IsPair F G) : ∃ c e : ι → ℝ, Bounded R c ∧ Negligible R e ∧ ∀ i p, z p = 0 →
      |(det p).before 1 (x i p) (Test.cell F 0 1) - F 0 * x i p| ≤ c i * ceiling (L i) p + e i * majorant p := by
    obtain ⟨E, E0, dec, le⟩ := exists_envelope pair
    obtain ⟨C, δ, d, h⟩ := exists_integral_le P R E0 dec
    refine ⟨fun i => exp (L i) * |G 0| + |F 0| + C, δ, by bounded, d, fun i p z => ?_⟩
    rw [Chain.before, FormsAsCovers.Graph.GraphBandOrders.cell_zero, add_sub_cancel_left, integral_Iic_eq_integral_Iio]
    refine h i p measurableSet_Iio (by positivity) (Lr i) fun t l => ?_
    refine (forall_or_exists_not fun σ => t ∉ timesAt (det p) σ).imp (fun k => sub_eq_zero.2 ((turns _).mass_of_not z (clean i p z t l).1 k)) (.imp fun σ m => ?_)
    rw [not_not] at m; rw [(turns _).mass_eq m]
    refine ⟨m, (le_total σ 0).imp (le σ _).1 fun k => ⟨(abs_of_nonneg k).trans_le (range i p t σ z l m), ?_⟩⟩
    grw [abs_sub_le _ (exp σ * G 0), (le σ _).2 k, abs_sub, abs_mul, abs_exp, add_comm]; gcongr; exact range i p t σ z l m
  refine ⟨L, x, L1, bL, st, fun i p t z u m ne l => ?_, fun {𝒯} h sharp => ?_⟩
  · have L0 := neg_le_self (zero_le_one.trans (L1 i))
    refine le_trans (((le_max_left _ 0).trans (le_abs_self _)).trans_eq (by simp)) (abs_integral_le (c := det p) (S := Ico t (x i p)) (f := fun _ => 1) measurableSet_Ico
      (fun σ => plateau_nonneg (σ := σ) L0 one_pos) (fun s k => .inr ?_)
      fun T _ => (summable_tau_mul (plateau_compact L0 one_pos) p).sum_le_tsum T fun σ _ => mul_nonneg (tau_nonneg ..) (plateau_nonneg L0 one_pos))
    obtain ⟨σ, pos, at'⟩ := exists_position (clean i p z s k.2).1 (FormsAsCovers.Tube.points_mono _ k.1 m) ne l z
    exact ⟨σ, at', by rw [plateau_eq_one one_pos (by linarith) (range i p s σ z k.2 at'), abs_one]⟩
  have good : 𝒯.Actual x := by
    have pair := ((isPair_gauss (d := 1)).dilate two_pos |>.mul 2).sub isPair_gauss
    obtain ⟨F, f⟩ := pair.schwartz; obtain ⟨G, g⟩ := pair.symm.schwartz
    rw [← f, ← g] at pair
    have f0 : F 0 = 1 := by norm_num [f]
    have g0 : G 0 = 0 := by simp [g]
    obtain ⟨c, e, b, k, before⟩ := early pair
    obtain ⟨E, E0, dec, le⟩ := exists_envelope pair
    obtain ⟨C, δ, d, after⟩ := exists_integral_le P R E0 dec
    have unit := (Actual.unit (𝒯 := 𝒯) (st.chains.unit · (Test.cell F 0 1)) (st.chains.size fun _ => .const _)).neg
    have vert := vertical_sub_of_cvx h unit (b.add (.const C)) (k.add d) (fun i p m z' => ?_) (st.cvx 𝒯)
    · exact ((Actual.of_convex (fun i => (st.convex i).sub_unit (neg_mem (st.chains.unit i _))) (st.size.neg.sub unit.size) vert).add unit).neg.congr fun _ _ => by simp
    have z := h.sharp i p m
    have a := abs_le.1 (before i p z)
    have b := abs_le.1 <| after i p (f := fun t => (det p).mass 1 t (Test.cell F 0 1)) (measurableSet_Ioi (a := x i p)) le_rfl (Lr i) fun t l =>
      (em' (t ∈ (det p).times 1)).imp ((det p).mass_of_notMem 1 · _) fun T => by
        obtain ⟨u, m, ne, short⟩ := st.dirty i p z ((det p).isLowerSet_times 1 l.le T)
        obtain ⟨σ, pos, at'⟩ := exists_position T (FormsAsCovers.Tube.points_mono _ l.le m) ne (by linarith) z
        exact ⟨σ, at', .inl (by simpa [(turns _).mass_eq at', g0] using (le σ _).2 pos)⟩
    rw [(det p).G_eq 1 (x i p) (pair.integral_cell.trans g0), cell_value_eq_zero_of_finite z z' pair g0]; rw [f0] at a
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨F, f⟩ := (isPair_gauss (d := 1)).schwartz
  have level (_ : ι) : (Test.cell F 0 1).level = 1 := Test.level_cell_one F
  have pos (_ : ι) (v) : 0 ≤ Test.cell F 0 1 v := by rw [Test.cell_apply, f]; split_ifs; exacts [(FormsAsCovers.Graph.GraphBandOrders.gauss_pos _).le, le_rfl, one_ne_zero]
  have tail : ∃ W δ : ι → ℝ, Bounded R W ∧ Negligible R δ ∧ ∀ i v, W i ≤ ‖real v‖ → Test.cell F 0 1 v ≤ δ i :=
    ⟨_, _, Bounded.self.big, negligible_exp_neg (T := fun i => big (R i)) ⟨1, by simp [abs_le_big]⟩ (fun _ => (big_pos _).le) pi_pos, fun i v l => by
      rw [Test.cell_apply, f]; split_ifs
      exacts [exp_le_exp.2 (by rw [neg_mul]; gcongr; nlinarith [one_le_big (R i)]), exp_nonneg _, one_ne_zero]⟩
  obtain ⟨M, bM, -, cvx⟩ := st.exists_hodge level (fun _ => .const _) pos tail
  obtain ⟨c, e, b, k, before⟩ := early (F := F) (G := F) (f ▸ isPair_gauss)
  have rest := good.const_mul ((Bounded.const (F 0)).sub bM)
  refine st.isCut sharp level (fun _ => .const _) pos tail good.good ((((cvx 𝒯 sharp).good_of_vertical rest.good (vertical_sub_of_cvx h rest b k
    (fun i p m _ => le_of_eq_of_le (by ring_nf) (before i p (h.sharp i p m))) (cvx 𝒯 sharp))).add (good.const_mul bM).good).congr fun _ _ _ => sub_add_cancel ..)
    (.const _) (.const (exp (π * (3 + 1) ^ 2))) fun _ v m l => ?_
  rw [Test.cell_apply, ite_eq_left (by simpa), f, FormsAsCovers.Graph.GraphBandOrders.gauss, ← exp_add]
  exacts [one_le_exp (by grw [← l]; simp), one_ne_zero]

end GaussianTensorProducts.Base
