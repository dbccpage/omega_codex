import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Minimisers
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.LeastMultiplicity

noncomputable section

namespace SteinbergRankThree.Hodge.Power
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

theorem sum_le_of_layers {α : Type} {s : Finset α} {c Λ : α → ℝ} {h σ r : ℝ → ℝ} (c0 : ∀ a ∈ s, 0 ≤ c a) (l : ∀ a ∈ s, 0 ≤ Λ a)
    (root : ∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u) (zero : h 0 = 0) (share : ∀ t ≥ 0, 0 ≤ σ t ∧ σ t * √t ≤ r t)
    (step : ∀ t ≥ 0, ∀ t' ≥ t, σ t' ≤ σ t ∧ h t' ≤ h t + (t' - t) * σ t ∧ r t' + (σ t - σ t') * √t ≤ r t) : ∑ a ∈ s, c a * h (Λ a) ≤ r 0 := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e (σ 0 * ∑ a ∈ s, c a)
  have key (i : ℕ) : r (i * δ) + ∑ a ∈ s, c a * (h (min (i * δ) (Λ a)) - σ (i * δ) * (min (i * δ) (Λ a) - δ)) ≤ r 0 + ε := by
    induction i with
    | zero =>
      rw [Finset.sum_congr rfl (g := fun a => c a * (σ 0 * δ)) fun a m => by simp [l a m, zero], ← Finset.sum_mul, Nat.cast_zero, zero_mul]
      linarith
    | succ i ih =>
      rw [Nat.cast_succ, add_one_mul]
      have t0 : 0 ≤ i * δ := by positivity
      generalize i * δ = t at *
      obtain ⟨anti, -, loss⟩ := step t t0 (t + δ) (by linarith)
      have := Finset.sum_le_sum (s := s) fun a m => mul_le_mul_of_nonneg_left (a := c a) (b := h (min (t + δ) (Λ a)) - σ (t + δ) * (min (t + δ) (Λ a) - δ))
        (c := h (min t (Λ a)) - σ t * (min t (Λ a) - δ) + (σ t - σ (t + δ)) * min t (Λ a)) (by
          obtain o | o := le_total (Λ a) t
          · rw [min_eq_right o, min_eq_right (by linarith)]; linear_combination δ * anti
          · rw [min_eq_left o]
            linear_combination (step t t0 (min (t + δ) (Λ a)) (le_min (by linarith) o)).2.1 +
              mul_le_mul_of_nonneg_left (min_le_left (t + δ) (Λ a)) (sub_nonneg.2 anti)) (c0 a m)
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (σ t - _), ← Finset.mul_sum] at this
      linarith [mul_le_mul_of_nonneg_left (root t t0) (sub_nonneg.2 anti)]
  obtain ⟨i, big⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const d).eventually ((eventually_all_finset s).2 fun a _ => eventually_ge_atTop (Λ a))).exists
  have t0 : 0 ≤ i * δ := by positivity
  obtain ⟨s0, top⟩ := share _ t0
  grw [← key i, ← top, ← root _ t0, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a m => ?_
  rw [min_eq_right (big a m)]
  linear_combination σ (i * δ) * δ * c0 a m

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K : ℕ → Sys Ω} {u σ : ℝ} {α : Type} {s : Finset α}

theorem le_low_mul_of_hull (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (u0 : 0 ≤ u) (f : 𝓕.hull X u = u) (g : 𝓕.hull Y u = u) {a : ℕ} (a0 : 0 < a) (b : ℕ) :
    (a + b) ^ 2 * u ≤ low 𝓕 (X ^ a * Y ^ b) := by
  have r : ∀ i, 𝓕.Rational (![X, Y] i) := Fin.forall_fin_two.2 ⟨x, y⟩
  have p0 (i) : 0 ≤ (![a, b] i : ℝ) / (a + b) := by positivity
  obtain ⟨W, w⟩ := exists_mix (fun i => (r i).over) p0 (by simp; field)
  have h := positivePartCovers_mix w (fun i => (r i).over) (fun _ => tendsto_const_nhds) (-1)
  have z : 𝓕.Rational W := h.rational (by rintro (_ | i) -; exacts [.mix w fun i => (r i).over, (r i).over])
    (by rintro (_ | i) - p; exacts [absurd p (by simp), r i]) none (by simp) (by simp)
  have := low_le_of_outweighs h (by rintro (_ | i) -; exacts [z, r i]) .one (e := (·.elim 0 ![a, b])) (e' := (·.elim (a + b) 0)) (t := a + b)
    (by positivity) (by rintro (_ | i) - <;> apply le_of_eq <;> simp <;> field)
  simp [low_pow z] at this
  grw [← this, ← le_low_of_hull z (u := u)]
  rw [hull_mix w (fun i => (r i).over) (fun _ => tendsto_const_nhds) u0]
  exact le_of_eq (by simp [f, g]; field)

theorem le_low_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (u0 : 0 ≤ u) (f : u ≤ low 𝓕 X) (g : u ≤ low 𝓕 Y) {a : ℕ} (a0 : 0 < a) (b : ℕ) :
    (a + b) ^ 2 * u ≤ low 𝓕 (X ^ a * Y ^ b) := by
  refine (eventually_const (f := 𝓕.slow)).1 ?_
  filter_upwards [x.up, y.up, slow_low_le_hull x.over, slow_low_le_hull y.over, slow_low ((x.pow a).mul (y.pow b))] with k x y p q e
  grw [← e, le_low_mul_of_hull x y u0 (x.over.isHull.of_le p u0 f) (y.over.isHull.of_le q u0 g) a0 b]
  exact le_of_eq (congrArg _ (funext fun n => by simp [mul_pow, pow_right_comm]))

theorem sqrt_low_add_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : √(low 𝓕 X) + √(low 𝓕 Y) ≤ √(low 𝓕 (X * Y)) := by
  obtain z | p := (low_nonneg 𝓕 X).eq_or_lt'
  · simpa [z, mul_comm] using Real.sqrt_le_sqrt (low_le_mul y x)
  obtain z | q := (low_nonneg 𝓕 Y).eq_or_lt'
  · simpa [z] using Real.sqrt_le_sqrt (low_le_mul x y)
  refine le_of_tendsto ((tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg _)).add (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg _))) ?_
  have pos {v : ℝ} (p : 0 < v) := (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (Real.sqrt_pos.2 p))).eventually_gt_atTop 0
  filter_upwards [pos p, pos q, eventually_gt_atTop 0] with t a0 b0 t0
  have le (X) : (⌊√(low 𝓕 X) * t⌋₊ / t) ^ 2 ≤ low 𝓕 X :=
    (Real.le_sqrt (by positivity) (low_nonneg ..)).1 ((div_le_iff₀ t0).2 (Nat.floor_le (by positivity)))
  have f := le X
  have g := le Y
  simp only [Function.comp, id] at a0 b0
  generalize ⌊√(low 𝓕 X) * t⌋₊ = a at *
  generalize ⌊√(low 𝓕 Y) * t⌋₊ = b at *
  have := le_low_mul (u := (a * b / t) ^ 2) (x.pow b) (y.pow a) (sq_nonneg _) (by rw [low_pow x]; linear_combination (b : ℝ) ^ 2 * f)
    (by rw [low_pow y]; linear_combination (a : ℝ) ^ 2 * g) a0 b
  rw [← pow_mul', ← pow_mul, ← mul_pow X, low_pow (x.mul y), Nat.cast_mul] at this
  exact Real.le_sqrt_of_sq_le (by linear_combination (norm := (apply le_of_eq; field)) this / ((a : ℝ) * b) ^ 2)

theorem sum_sqrt_low_le {X : α → ℕ → Sys Ω} (x : ∀ a ∈ s, 𝓕.Rational (X a)) (e : α → ℕ) :
    ∑ a ∈ s, e a * √(low 𝓕 (X a)) ≤ √(low 𝓕 (∏ a ∈ s, X a ^ e a)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s m ih =>
    rw [Finset.forall_mem_cons] at x
    grw [Finset.sum_cons, Finset.prod_cons, ← sqrt_low_add_le (x.1.pow _) (.prod fun a m => (x.2 a m).pow _), ih x.2, low_pow x.1]
    simp

theorem sum_sqrt_low_nonneg {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) {b} (m : b ∈ s) (p : 0 < c b) (x : 𝓕.Rational (X b))
    (neg : ∀ a ∈ s, 0 < c a → a = b) (o : ∀ a ∈ s, c a ≠ 0 → 𝓕.Over (X a)) : 0 ≤ ∑ a ∈ s, c a * √(low 𝓕 (X a)) := by
  classical
  wlog z : ∀ a ∈ s, c a ≠ 0 generalizing s
  · rw [← Finset.sum_filter_of_ne (p := (c · ≠ 0)) fun _ _ => left_ne_zero_of_mul]
    exact this h.filter (by simp [m, p.ne']) (fun a m => neg a (Finset.mem_filter.1 m).1) (fun a m => o a (Finset.mem_filter.1 m).1) (by simp)
  have r (a) (i : a ∈ s) : 𝓕.Rational (X a) := (z a i).lt_or_gt.elim
    (h.rational (fun a i => o a i (z a i)) (fun a i p => neg a i p ▸ x) a i) fun p => neg a i p ▸ x
  refine le_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (-c b * ∑ a ∈ s, √(low 𝓕 (X a)))) ((eventually_gt_atTop 0).mono fun j j0 => ?_)
  let e : α → ℕ := Pi.single b j
  have := low_le_of_outweighs h r .one (e := e) (e' := fun a => ⌊e a - j / c b * c a⌋₊) (t := j / c b) (by positivity) fun a i =>
    le_sub_iff_add_le.1 (Nat.floor_le (by
      obtain rfl | ne := eq_or_ne a b
      · simp [e, p.ne']
      · simpa [e, ne] using mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 (mt (neg a i) ne))))
  rw [one_mul, one_mul, show ∏ a ∈ s, X a ^ e a = X b ^ j by simp [e, Pi.single_apply, m], low_pow x] at this
  replace := (sum_sqrt_low_le r _).trans (Real.sqrt_le_sqrt this)
  replace := (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor _).le (Real.sqrt_nonneg _)).trans this
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [show ∑ a ∈ s, e a * √(low 𝓕 (X a)) = √(j ^ 2 * low 𝓕 (X b)) by simp [e, Pi.single_apply, m]] at this
  linear_combination (norm := (apply le_of_eq; field)) c b / j * this

theorem sqrt_low_pieces {N A C : ℕ → Ω.Sub Unit} (x : 𝓕.Rational fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    σ * √(low 𝓕 fun n => sys (C n) (A n)) + (1 - σ) * √(low 𝓕 fun n => sys (N n) (A n ⊔ C n)) ≤ √(low 𝓕 fun n => sys (N n) (A n)) := by
  have h := hasShare_sys c share
  have := sum_sqrt_low_nonneg (positivePartCovers_pieces x.over c share) (Finset.mem_univ 0) one_pos x
    (by simp [Fin.forall_fin_succ, h.nonneg, h.le_one]) fun a _ => over_pieces x.over c share a
  simp only [Fin.sum_univ_three, Matrix.cons_val] at this
  linarith

theorem sqrt_low_sub (h : 𝓕.HasShare K X σ) (x : 𝓕.Rational X) (u0 : 0 ≤ u) (full : 𝓕.hull X u = u) :
    σ * √(low 𝓕 K) + (1 - σ) * √u ≤ √(low 𝓕 X) := by
  obtain ⟨C, c, e, t⟩ := h.exists_source
  have x' : 𝓕.Rational fun n => sys (X n).source (X n).kernel := by simpa
  have r := x'.pieces c t
  refine le_trans (add_le_add ?_ ?_) ((sqrt_low_pieces x' c t).trans (by simp))
  · obtain rfl | p := h.nonneg.eq_or_lt
    · simp
    grw [low_le_of_covers (covers_of_eq e) (r.1 p) (h.over x.over p)]
  obtain rfl | p := h.le_one.eq_or_lt
  · simp
  have p' := sub_pos.2 p
  have := hull_quotient (A' := fun n => (X n).kernel ⊔ C n) x'.over (.of_forall fun _ => le_sup_left) ((t.const_sub 1).congr' (by
    filter_upwards [x'.over, c] with n x c; rw [Hulls.exc_sup_eq_sub_of_le c.2, one_sub_div (Sys.over_sys.1 x).2.2.ne'])) u0
  simp only [Sys.sys_source, full] at this
  grw [le_low_of_hull (u := u) (r.2 p) (by nlinarith)]

theorem sum_hull_le_low {c Λ : α → ℝ} (x : 𝓕.Rational X) (c0 : ∀ a ∈ s, 0 ≤ c a) (l : ∀ a ∈ s, 0 ≤ Λ a)
    (root : ∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u) : ∑ a ∈ s, c a * 𝓕.hull X (Λ a) ≤ √(low 𝓕 X) := by
  obtain ⟨p, b, late⟩ := exists_base fun _ : Unit => x.over
  let Y (n) := (p n).1 * X n
  have y : 𝓕.Rational Y := b.rational.mul x
  let C (t n) := minimiser V.const ((p n).2 * 𝓕.unit n ^ 2 * t) (Y n).source (Y n).kernel
  let K (t n) := sys (C t n) (Y n).kernel
  have best {t} (t0 : 0 ≤ t) : ∀ᶠ n in 𝓕.𝒰, IsMinimiser V.const ((p n).2 * 𝓕.unit n ^ 2 * t) (Y n).source (Y n).kernel (C t n) := by
    filter_upwards [y.over, b.pos] with n y z using isMinimiser y.source (by positivity) _
  have (t) (t0 : 0 ≤ t) : ∃ σ, 𝓕.IsSequenceMinimiser p X (K t) t σ :=
    (exists_hasShare (K := K t) (X := Y) ((best t0).mono fun n h => by simpa using Sys.isSub_sys h.mem h.le (Y n).kernel)).imp fun _ h =>
      ⟨h, (best t0).mono fun n h => le_of_eq (Eq.trans (by rw [excess_of_ge₂ h.le, Sys.size_sys, Sys.rank_sys]; rfl) h.eq.symm)⟩
  choose! σ k using this
  have rat {t} (t0 : 0 ≤ t) := (k t t0).toHasShare.rational y
  have full {t} (t0 : 0 ≤ t) := (k t t0).hull_eq b (late ()) x.over t0
  refine (sum_le_of_layers (σ := σ) (r := fun t => σ t * √(low 𝓕 (K t))) c0 l root x.over.isHull.zero (fun t t0 => ⟨(k t t0).nonneg, ?_⟩)
    fun t t0 t' o => ?_).trans ?_
  · obtain z | z := (k t t0).nonneg.eq_or_lt'
    · simp [z]
    gcongr; exact le_low_of_hull (rat t0 z) (full t0 z).ge
  · have t1 : 0 ≤ t' := le_trans t0 o
    obtain ⟨τ, h⟩ := exists_hasShare (𝓕 := 𝓕) (K := K t') (X := K t) (by
      filter_upwards [best t1, b.pos] with n h z
      exact Sys.isSub_sys h.mem (minimiser_mono h.source h.source (by positivity) (by gcongr) le_rfl le_rfl) _)
    have e := tendsto_nhds_unique (k t' t1).share (h.trans (k t t0).toHasShare).share
    refine ⟨e ▸ mul_le_of_le_one_left (k t t0).nonneg h.le_one, ?_, ?_⟩
    · rw [← (late ()).hull_eq t0, ← (late ()).hull_eq t1]
      refine le_of_tendsto_of_tendsto (tendsto_hullIn y.over b.pos t1) ((tendsto_hullIn y.over b.pos t0).add ((k t t0).share.const_mul _)) ?_
      filter_upwards [best t0, b.pos, y.over] with n h z y
      have := 𝓕.unit_pos n
      have := y.pos
      change (Y n).hull _ _ / _ ≤ (Y n).hull _ _ / _ + _ * (_ / (Y n).rank)
      grw [Sys.hull, Sys.hull, h.tangent (by positivity), Sys.rank_sys]
      exact le_of_eq (by field)
    obtain z | z := (k t t0).nonneg.eq_or_lt'
    · simp [z, e]
    simp only [e]
    linear_combination σ t * sqrt_low_sub h (rat t0 z) t0 (full t0 z)
  · rw [← low_mul_null x b.null, mul_comm X]
    exact le_trans (by simp) (sqrt_low_sub (k 0 le_rfl).toHasShare y le_rfl y.over.isHull.zero)

end SteinbergRankThree.Hodge.Power
