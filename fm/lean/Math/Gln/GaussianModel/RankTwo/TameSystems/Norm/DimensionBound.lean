import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Variances
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.FrameIndependence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms Finset
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X V : ∀ n, Sys (Ω n)} {a q : Fin 2 → ℝ} {b r t w y δ ε Λ R : ℝ} {α : Type} {s : Finset α} {c L : α → ℝ}

section Scaled
variable (x : 𝓕.Rational X) (a0 : ∀ i, 0 < a i)
include x a0

theorem Rational.sum_hull_le_deg (c0 : ∀ j ∈ s, 0 ≤ c j) (h : ∀ r, 0 ≤ r → ∑ j ∈ s, c j * min (r ^ 2) (L j ^ 2) ≤ r) :
    ∑ j ∈ s, c j * 𝓕.hull X (L j ^ 2 * (a 0 * a 1)) ≤ (a 1 * 𝓕.deg X 0 + a 0 * 𝓕.deg X 1) / 2 := by
  have p := a0 0; have q := a0 1
  obtain ⟨e, e0, eq⟩ : ∃ e > 0, a 0 * a 1 = e ^ 2 := ⟨√(a 0 * a 1), by positivity, (Real.sq_sqrt (by positivity)).symm⟩
  have k := bogomolov (s := s) (c := fun j => c j / e) (Λ := fun j => L j ^ 2 * (a 0 * a 1)) x (fun j m => ⟨div_nonneg (c0 j m) e0.le, by positivity⟩) fun r r0 => by
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ e0).1 (h (r / e) (by positivity)))
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [eq, Fintype.card_fin, show r ^ 2 = (r / e) ^ 2 * e ^ 2 by field_simp, ← min_mul_of_nonneg _ _ (sq_nonneg e)]
    generalize min ((r / e) ^ 2) (L j ^ 2) = m
    field_simp
  replace k := (k.trans_eq (volume_eq_vol (.cls X))).trans (Nef.cls X).vol_le
  simp only [div_mul_eq_mul_div, ← sum_div, Fintype.card_fin, Fin.prod_univ_two, degree_cls x, div_pow, ← eq, div_le_iff₀ (mul_pos p q)] at k
  have := 𝓕.deg_nonneg X 0; have := 𝓕.deg_nonneg X 1
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (a 1 * 𝓕.deg X 0 - a 0 * 𝓕.deg X 1)]) (by positivity)).2

theorem Rational.sum_hull_le_upper (y0 : 0 ≤ y) (c0 : ∀ j ∈ s, 0 ≤ c j) (h : ∀ r, 0 ≤ r → ∑ j ∈ s, c j * min (r ^ 2) (L j ^ 2) ≤ r) (e : ∑ j ∈ s, c j * y ^ 2 = y) :
    ∑ j ∈ s, c j * (𝓕.hull X (L j ^ 2 * (a 0 * a 1)) - 𝓕.hull X (y ^ 2 * (a 0 * a 1))) ≤ a 0 * a 1 * 𝓕.meanUpper X a y := by
  have p := a0 0; have q := a0 1
  have l (y : ℝ) : 0 ≤ y ^ 2 * (a 0 * a 1) := by positivity
  have w (i) := (tendsto_width_free (𝓕 := 𝓕) (mem_univ i)).add_const (𝓕.upper X i (y * a i))
  rw [← hullOver_univ x.over (l y)]
  refine (le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun j _ => ((tendsto_hullOver univ x.over (l y)).const_sub _).const_mul _)
    ((((w 0).const_mul (a 1)).add ((w 1).const_mul (a 0))).div_const 2) fun T => ?_).trans_eq (by simp [meanUpper]; field_simp)
  obtain ⟨K, σ, k⟩ := T.exists_minimises univ x.over (l y)
  have z := T.rational.mul x
  have up (i) : 𝓕.upper (T.sys * X) i (y * a i) ≤ T.width i + 𝓕.upper X i (y * a i) := by
    simpa [T.even.deg_eq] using T.rational.upper_mul x i le_rfl (mul_nonneg y0 (a0 i).le)
  trans σ * (∑ j ∈ s, c j * 𝓕.hullOver univ K (L j ^ 2 * (a 0 * a 1)) - (∑ j ∈ s, c j * y ^ 2) * (a 0 * a 1))
  · rw [sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun j m => by linarith [mul_le_mul_of_nonneg_left ((hullOver_univ x.over (l _)).ge.trans (k.hullOver_le x.over (l y) (l (L j)))) (c0 j m)]
  grw [← up 0, ← up 1, e]
  obtain rfl | s0 := (ge_of_tendsto' k.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)).eq_or_lt
  · have := z.upper_nonneg 0 (mul_nonneg y0 p.le); have := z.upper_nonneg 1 (mul_nonneg y0 q.le)
    rw [zero_mul]; positivity
  have r : 𝓕.Rational K := (z.of_share (half_pos s0) (by
    filter_upwards [k.isSub, z.over, k.share.eventually_const_le (half_lt_self s0)] with n k o l using ⟨k, (le_div_iff₀ o.pos).1 l⟩)).1
  simp only [hullOver_univ r.over (l _)]
  grw [r.sum_hull_le_deg a0 c0 h, ← z.upper_sub s0 k.isSub k.share 0 (mul_nonneg y0 p.le), ← z.upper_sub s0 k.isSub k.share 1 (mul_nonneg y0 q.le),
    r.deg_le_upper 0 (mul_nonneg y0 p.le), r.deg_le_upper 1 (mul_nonneg y0 q.le)]
  exact le_of_eq (by ring)

theorem Rational.sum_steps_le (y0 : 0 ≤ y) (d : 0 < δ) (n : ℕ) :
    ∑ l ∈ range n, (𝓕.hull X ((y + (l + 1) * δ) ^ 2 * (a 0 * a 1)) - 𝓕.hull X ((y + l * δ) ^ 2 * (a 0 * a 1))) / (2 * y + (2 * l + 1) * δ) ≤
      a 0 * a 1 * 𝓕.meanUpper X a y := by
  let w (l : ℕ) := if l < n then (2 * y + (2 * l + 1) * δ)⁻¹ else 0
  obtain ⟨v, le, e⟩ : ∃ v, (2 * y + δ)⁻¹ ≤ v ∧ (y = 0 ∨ v * y = 1) := by
    obtain z | z := y0.eq_or_lt'
    exacts [⟨_, le_rfl, .inl z⟩, ⟨y⁻¹, inv_anti₀ z (by linarith), .inr (inv_mul_cancel₀ z.ne')⟩]
  let c : ℕ → ℝ | 0 => v - w 0 | l + 1 => w l - w (l + 1)
  have abel (f : ℕ → ℝ) : ∑ l ∈ range (n + 1), c l * f l = v * f 0 + ∑ l ∈ range n, (f (l + 1) - f l) / (2 * y + (2 * l + 1) * δ) := by
    have this (m : ℕ) : ∑ l ∈ range (m + 1), c l * f l = v * f 0 + ∑ l ∈ range m, (f (l + 1) - f l) * w l - w m * f m := by
      induction m with
      | zero => simp [c, sub_mul]
      | succ m h => rw [sum_range_succ, h, sum_range_succ]; simp only [c]; ring
    rw [this, show w n = 0 by simp [w], zero_mul, sub_zero]
    exact congrArg _ (sum_congr rfl fun l m => by simp [w, mem_range.1 m, div_eq_mul_inv])
  have := x.sum_hull_le_upper a0 (s := range (n + 1)) (c := c) (L := fun l => y + l * δ) y0 ?_ (fun r r0 => ?_) ?_
  · simpa [abel] using this
  · rintro (_ | l) m <;> simp only [c, w, sub_nonneg]
    · refine le_trans ?_ le; split_ifs; exacts [by simp, by positivity]
    · rw [ite_eq_left (show l < n by simpa using m)]; split_ifs; exacts [by gcongr; simp, by positivity]
  · have m (l : ℕ) : min (r ^ 2) ((y + l * δ) ^ 2) = min r (y + l * δ) ^ 2 :=
      ((pow_left_monotoneOn (M₀ := ℝ) (n := 2)).map_min r0 (show 0 ≤ y + l * δ by positivity)).symm
    simp only [abel, m]
    grw [sum_le_sum (g := fun l => min r (y + (l + 1 : ℕ) * δ) - min r (y + l * δ)) fun l _ => ?_, sum_range_sub fun l => min r (y + l * δ)]
    · suffices v * min r y ^ 2 ≤ min r y by simp only [Nat.cast_zero, zero_mul, add_zero]; linarith [min_le_left r (y + n * δ)]
      obtain e | e := e
      · simp [e, r0]
      have p : 0 ≤ v := le_trans (by positivity) le
      linear_combination v * min r y * min_le_right r y + min r y * e
    · have p : 0 ≤ min r (y + (l + 1) * δ) - min r (y + l * δ) := sub_nonneg.2 (by gcongr; simp)
      rw [div_le_iff₀ (by positivity), Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (add_le_add (min_le_right r (y + (l + 1) * δ)) (min_le_right r (y + l * δ))) p]
  · rw [abel]; obtain e | e := e <;> simp [sq, ← mul_assoc, e]

theorem Rational.hull_sub_le_upper (r0 : 0 ≤ r) (l : r ≤ R) :
    𝓕.hull X (R ^ 2 * (a 0 * a 1)) - 𝓕.hull X (r ^ 2 * (a 0 * a 1)) ≤ a 0 * a 1 * ((r + R) * 𝓕.meanUpper X a r) := by
  obtain rfl | l := l.eq_or_lt
  · have := x.sum_steps_le a0 r0 one_pos 0
    rw [sum_range_zero] at this; linarith [mul_nonneg r0 this]
  have := x.sum_steps_le a0 r0 (sub_pos.2 l) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, mul_zero, one_mul, add_sub_cancel, zero_mul, add_zero] at this
  linarith [(div_le_iff₀ (by linarith)).1 this]

theorem Rational.hull_sub_le_riemannSum_meanUpper (y0 : 0 ≤ y) (d : 0 < δ) (n : ℕ) : 𝓕.hull X ((y + n * δ) ^ 2 * (a 0 * a 1)) - 𝓕.hull X (y ^ 2 * (a 0 * a 1)) ≤
    a 0 * a 1 * (δ * 𝓕.meanUpper X a y + riemannLowerSum y δ n (𝓕.meanUpper X a)) := by
  let H (y : ℝ) := 𝓕.hull X (y ^ 2 * (a 0 * a 1))
  let S (y n) := ∑ l ∈ range n, (H (y + (l + 1) * δ) - H (y + l * δ)) / (2 * y + (2 * l + 1) * δ)
  have k {y} (y0 : 0 ≤ y) (n) : S y n ≤ _ := x.sum_steps_le a0 y0 d n
  suffices H (y + n * δ) - H y ≤ (2 * y + δ) * S y n + a 0 * a 1 * (2 * δ * ∑ k ∈ range n, 𝓕.meanUpper X a (y + (k + 1) * δ)) by
    rw [riemannLowerSum]; linear_combination this + (2 * y + δ) * k y0 n
  induction n generalizing y with
  | zero => simp [S]
  | succ n h =>
    have p := add_nonneg y0 d.le
    have e (l : ℝ) : y + (l + 1) * δ = y + δ + l * δ := by ring
    have f : S y (n + 1) = S (y + δ) n + (H (y + δ) - H y) / (2 * y + δ) := by
      simp only [S, sum_range_succ']
      exact congrArg₂ _ (sum_congr rfl fun l _ => by simp only [Nat.cast_succ, e]; ring) (by simp)
    rw [f, mul_add, mul_div_cancel₀ _ (by positivity), sum_range_succ']
    simp only [Nat.cast_succ, e, Nat.cast_zero, zero_mul, add_zero]
    linear_combination h p + 2 * δ * k p n

theorem Rational.hull_le_above (y0 : 0 ≤ y) (h : ∀ i, Norms.Above (𝓕.upper X i) (y * a i) (q i)) (l : 0 ≤ Λ) :
    𝓕.hull X Λ ≤ 𝓕.hull X (y ^ 2 * (a 0 * a 1)) + a 0 * a 1 * (q 0 / (2 * a 0 ^ 2) + q 1 / (2 * a 1 ^ 2)) := by
  have p := mul_pos (a0 0) (a0 1)
  have k : Norms.Above (𝓕.meanUpper X a) y _ := (((h 0).scale (a0 0)).add ((h 1).scale (a0 1))).of_le y0 (by simp [meanUpper])
  generalize q 0 / _ + _ = Q at k
  refine Degree.le_of_small (fun δ => 𝓕.hull X (y ^ 2 * (a 0 * a 1)) + a 0 * a 1 * (δ * 𝓕.meanUpper X a y + Q)) fun δ d => ?_
  obtain ⟨n, g⟩ := ((((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ y
    (tendsto_natCast_atTop_atTop.atTop_mul_const d))).atTop_mul_const p).eventually_ge_atTop Λ).exists
  rw [Function.comp_apply] at g
  linarith [hull_mono x.over l g, x.hull_sub_le_riemannSum_meanUpper a0 y0 d n, mul_le_mul_of_nonneg_left (k δ d n) p.le]

end Scaled

theorem Rational.hull_le_above' (x : 𝓕.Rational X) (y0 : 0 ≤ y) (h : ∀ i, Norms.Above (𝓕.upper X i) y (q i)) (l : 0 ≤ Λ) :
    𝓕.hull X Λ ≤ 𝓕.hull X (y ^ 2) + (q 0 + q 1) / 2 := by
  simpa [add_div] using x.hull_le_above (a := 1) (q := q) (by simp) y0 (by simpa only [Pi.one_apply, mul_one]) l

theorem UpperLe.hull_le (x : 𝓕.UpperLe X b) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ b ^ 2 / 2 := by
  obtain ⟨p, h, le⟩ := x.split
  have := x.1.hull_le_above' le_rfl h l
  rw [zero_pow two_ne_zero] at this
  linarith [price_hull_le_parameter₂ x.1.over le_rfl]

theorem UpperLe.dim_le (x : 𝓕.UpperLe X b) : 𝓕.dim X ≤ b ^ 2 / 2 := ciSup_le fun m => x.hull_le m.cast_nonneg

theorem UpperLe.hull_le_dim (x : 𝓕.UpperLe X b) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.dim X :=
  le_ciSup_of_le ⟨_, Set.forall_mem_range.2 fun m : ℕ => x.hull_le m.cast_nonneg⟩ ⌈Λ⌉₊ (hull_mono x.1.over l (Nat.le_ceil Λ))

theorem UpperLe.tendsto_hull (x : 𝓕.UpperLe X b) : Tendsto (𝓕.hull X) atTop (𝓝 (𝓕.dim X)) := by
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => (eventually_ge_atTop 0).mono fun _ p => (x.hull_le_dim p).trans_lt l⟩
  obtain ⟨m, l⟩ := exists_lt_of_lt_ciSup l
  exact (eventually_ge_atTop (m : ℝ)).mono fun _ g => l.trans_le (hull_mono x.1.over m.cast_nonneg g)

theorem Spread.dim_le_hull (x : 𝓕.Spread X w) (l : ∀ i, 2 * 𝓕.deg X i ≤ r) : 𝓕.dim X ≤ 𝓕.hull X (r ^ 2) + w := ciSup_le fun m => by
  obtain ⟨p, h, le⟩ := x.split
  linarith [x.1.hull_le_above' (by linarith [l 0, 𝓕.deg_nonneg X 0]) (fun i => x.1.above_deg (h i) (l i)) m.cast_nonneg, x.nonneg]

theorem UpperLe.late (x : 𝓕.UpperLe X b) (e : 0 < ε) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * X) T.κ Λ ≤ 𝓕.dim X + ε := by
  obtain ⟨y, h, g⟩ := ((x.eventually_above (half_pos e)).and (eventually_ge_atTop 2)).exists
  filter_upwards [eventually_absorbed_sys_mul _ x.1.over, eventually_width_le_of_mem univ one_pos,
    (tendsto_hullOver_pad univ x.1.over (sq_nonneg y)).eventually_le_const (lt_add_of_pos_right _ (half_pos e))] with T ab w near Λ
  have z := T.rational.mul x.1
  refine ab.hullIn_le_of_hull T.κ_pos z.over fun Λ l => ?_
  rw [hullOver_univ z.over (sq_nonneg y), hullOver_univ x.1.over (sq_nonneg y)] at near
  linarith [z.hull_le_above' (by linarith) (fun i => h i _ _ T.even (by linarith [w i (mem_univ i)])) l, x.hull_le_dim (sq_nonneg y)]

theorem UpperLe.dim_box_le (x : 𝓕.UpperLe X b) (v : 𝓕.Box V fun _ => t) : 𝓕.dim (V * X) ≤ t ^ 2 + t * (𝓕.deg X 0 + 𝓕.deg X 1) + b ^ 2 / 2 := by
  have s := v.even.spread.mul (w := b ^ 2 - ∑ i, 𝓕.deg X i ^ 2) ⟨x.1, by simpa only [add_sub_cancel] using x.3⟩
  have := s.upperLe.dim_le
  rw [Real.sq_sqrt (add_nonneg (by positivity) s.nonneg)] at this
  simp only [Fin.sum_univ_two, deg_mul v.even.rational x.1, v.even.deg_eq] at this
  linarith

end
end Maass.Varieties
