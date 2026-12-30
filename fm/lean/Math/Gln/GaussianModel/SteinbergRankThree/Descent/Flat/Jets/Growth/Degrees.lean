import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Projection

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Family Variety Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {P X : ℕ → Sys Ω} {Y : Sys Ω} {h : V.Cl} {m m' : ℕ → ℕ} {a t t' w δ ε R : ℝ}

theorem mul_inter_le (x : 𝓕.Rational X) (y : V.Finite Y) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t))
    (l' : Tendsto (fun n => m' n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t')) : t * 𝓕.inter X (fun n => Y ^ m' n) ≤ t' * 𝓕.inter X fun n => Y ^ m n := by
  have r := (pure_pow y (hasVolume y) l).1.rational
  have r' := (pure_pow y (hasVolume y) l').1.rational
  have t0 : 0 ≤ t' := ge_of_tendsto' l' fun n => div_nonneg (by simp) (𝓕.unit_pos n).le
  by_contra! lt
  have z := (inter_nonneg x r').lt_of_ne' fun e => lt.not_ge (by simpa [e] using mul_nonneg t0 (inter_nonneg x r))
  rw [← div_lt_iff₀ z, mul_div_assoc] at lt
  obtain ⟨c, lo, hi⟩ := (((continuous_const_mul t').tendsto _).eventually_lt_const lt).exists_gt
  have k := (tendsto_nat_floor_mul_div_atTop ((div_nonneg (inter_nonneg x r) z.le).trans lo.le)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨j, j0, lo, hi⟩ := ((eventually_gt_atTop 0).and ((k.eventually_const_lt lo).and ((k.const_mul t').eventually_lt_const hi))).exists
  simp only [Function.comp] at lo hi
  generalize ⌊c * j⌋₊ = i at lo hi
  rw [div_lt_div_iff₀ z (by positivity)] at lo
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hi
  have cover : 𝓕.Covers ((fun n => Y ^ m n) ^ j) ((fun n => Y ^ m' n) ^ i) := covers_of_zero <|
    ((l'.mul_const _).eventually_lt (l.mul_const _) hi).mono fun n k => by
      simp only [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (𝓕.unit_pos n)] at k
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (show m' n * i ≤ m n * j from mod_cast k.le)
      simpa only [Pi.pow_apply, ← pow_mul, e, pow_add] using Sys.covers_mul V.polarised_const_rich (y.over.pow (m' n * i)) (y.over.pow d)
  have := cover.inter_le x (r.pow j) (r'.pow i).over
  rw [inter_pow x r, inter_pow x r'] at this; linarith

variable (𝓕) in
theorem exists_line (y : V.Finite Y) (t0 : 0 ≤ t) : ∃ N, 𝓕.Pure N ∧ 𝓕.vol N = (t • V.cls Y) ⬝ (t • V.cls Y) ∧ 𝓕.proj N = t • V.cls Y ∧
    (∀ X, 𝓕.Rational X → 𝓕.inter N X = (t • V.cls Y) ⬝ 𝓕.proj X) ∧ (∀ n, V.Finite (N n)) ∧
      ∀ h, Tendsto (fun n => h ⬝ V.cls (N n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (h ⬝ (t • V.cls Y))) := by
  have l : Tendsto (fun n => ⌊t * 𝓕.unit n⌋₊ / 𝓕.unit n) 𝓕.𝒰 (𝓝 t) := (tendsto_nat_floor_mul_div_atTop t0).comp 𝓕.large
  have one : Tendsto (fun n => ⌈𝓕.unit n⌉₊ / 𝓕.unit n) 𝓕.𝒰 (𝓝 1) := tendsto_nat_ceil_div_atTop.comp 𝓕.large
  obtain ⟨p, v⟩ := pure_pow y (hasVolume y) l
  have e (X) (x : 𝓕.Rational X) : 𝓕.inter (fun n => Y ^ ⌊t * 𝓕.unit n⌋₊) X = (t • V.cls Y) ⬝ 𝓕.proj X := by
    rw [smul_dot, cls_dot_proj x y, inter_comm p.rational x, inter_comm (𝓕.rational_line y) x]
    exact (one_mul _).symm.trans ((mul_inter_le x y one l).antisymm (mul_inter_le x y l one))
  refine ⟨_, p, by simp [v]; ring, proj_eq p.rational fun Z z => ?_, e, fun _ => y.pow _, fun h => ?_⟩
  · rw [inter_comm (𝓕.rational_line z) p.rational, e _ (𝓕.rational_line z), proj_line z, dot_comm]
  · simpa [cls_pow y, div_mul_eq_mul_div] using l.mul_const (h ⬝ V.cls Y)

variable (nef : Nef h) (one : h ⬝ h = 1)
include nef

theorem degree_nonneg (x : 𝓕.Rational X) : 0 ≤ h ⬝ 𝓕.proj X := by simpa using nef.dot_le (proj_nonneg x)

include one

omit nef in
variable (𝓕) in
theorem timelike_fixed : Timelike (𝓕.fixed h) ∨ Timelike (-𝓕.fixed h) := by
  have p : 0 < 𝓕.fixed h ⬝ 𝓕.fixed h := by simp [one]
  obtain l | l := lt_or_gt_of_ne fun e : axis ⬝ 𝓕.fixed h = 0 => p.not_ge (by rw [dot_self, e]; simp)
  exacts [.inr ⟨by simp [one], by simpa⟩, .inl ⟨p, l⟩]

theorem sqrt_le_degree (x : 𝓕.Rational X) : √(𝓕.vol X) ≤ h ⬝ 𝓕.proj X := (Real.sqrt_le_left (degree_nonneg nef x)).2 <| by
  obtain t | t := timelike_fixed 𝓕 one <;> simpa [one, dot_cls x x, inter_self x, dot_proj x] using t.index (𝓕.cls X)

variable (𝓕) in
theorem exists_near (a0 : 0 ≤ a) (e : 0 < ε) : ∃ N, 𝓕.Rational N ∧ a ^ 2 ≤ 𝓕.hull N (a ^ 2) ∧ h ⬝ 𝓕.proj N ≤ a + ε := by
  by_contra! no
  have {α : V.Cl} (n : Nef α) : α ⬝ α ≤ a ^ 2 ∨ a + ε ≤ h ⬝ α :=
    n.induction (by rw [Set.ofPred_or]; apply IsClosed.union <;> apply isClosed_le <;> fun_prop) fun Y y t t0 => by
      obtain ⟨N, p, v, c, -⟩ := exists_line 𝓕 y t0
      exact (le_total _ _).imp_right fun l => c ▸ (no N p.rational (by rw [p.hull_eq (sq_nonneg a), v, min_eq_right l])).le
  have := this (nef.smul (t := a + ε / 2) (by positivity))
  simp only [smul_dot, dot_smul, one] at this
  obtain k | k := this <;> nlinarith

theorem vol_le_sq (x : 𝓕.Rational X) (f : ∀ᶠ n in 𝓕.𝒰, V.Finite (X n)) (l : ∀ t > w, ∀ᶠ n in 𝓕.𝒰, h ⬝ V.cls (X n) ≤ t * 𝓕.unit n) : 𝓕.vol X ≤ w ^ 2 := by
  have time := nef.timelike (by simp [one])
  obtain ⟨C, C0, norm⟩ := exists_norm_le_dot time
  refine ge_of_tendsto (x := 𝓝[>] w) ((Continuous.tendsto' (f := fun t => t ^ 2 + (t - w)) (by fun_prop) w _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t lt => ?_)
  obtain ⟨n, le, v⟩ := ((l t lt).and (vol_le_cls (B := C * t) x ((f.and (l t lt)).mono fun n k => ⟨k.1, by grw [norm _ (nef_cls _), k.2, mul_assoc]⟩)
    (sub_pos.2 lt))).exists
  have i := (time.index _).trans (pow_le_pow_left₀ (nef.dot_nonneg (nef_cls _)) le 2)
  exact le_of_mul_le_mul_right (by rw [one] at i; linarith) (𝓕.sq_unit_pos n)

theorem degree_le (x : 𝓕.Rational X) (l : ∀ᶠ n in 𝓕.𝒰, V.Finite (X n) ∧ h ⬝ V.cls (X n) ≤ w * 𝓕.unit n) : h ⬝ 𝓕.proj X ≤ w := by
  have key {α : V.Cl} (n : Nef α) : α ⬝ α + 2 * (α ⬝ 𝓕.proj X) ≤ (h ⬝ α + w) ^ 2 :=
    n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y y t t0 => by
      obtain ⟨N, p, v, -, e, f, lim⟩ := exists_line 𝓕 y t0
      rw [← v, ← e X x]
      refine (vol_add_inter_le p.rational x).trans (vol_le_sq nef one (p.rational.mul x) (l.mono fun n k => (f n).mul k.1) fun s lt => ?_)
      filter_upwards [l, (lim h).eventually_le_const (lt_sub_iff_add_lt.2 lt)] with n k le
      rw [div_le_iff₀ (𝓕.unit_pos n)] at le
      rw [Pi.mul_apply, cls_mul (f n) k.1, dot_add]; linarith [k.2]
  by_contra! lt
  obtain ⟨a, a0, big⟩ := exists_pos_lt_mul (sub_pos.2 lt) (w ^ 2 / 2)
  have := key (nef.smul a0.le)
  simp only [smul_dot, dot_smul, one] at this; linarith

theorem hull_le_degree (p : 𝓕.Rational P) (x : 𝓕.Rational X) (w0 : 0 < w) (R0 : 0 ≤ R) (d : 0 ≤ δ) (full : w ^ 2 - 2 * w * δ ≤ 𝓕.hull P (w ^ 2))
    (le : h ⬝ 𝓕.proj P ≤ w + δ) : 𝓕.hull (P * X) ((w + R) ^ 2) ≤ w ^ 2 + 2 * (w + R) * (h ⬝ 𝓕.proj X + 2 * δ) := by
  have s : 0 < 2 * w + R := by positivity
  have k := (sum_hull_le (s := .univ) (c := ![w / (w * (2 * w + R)), (w + R) / (w * (2 * w + R))]) (Λ := ![(w + R) ^ 2, w ^ 2]) (p.mul x)
    (fun a _ => by fin_cases a <;> dsimp <;> positivity) (fun a _ => by fin_cases a <;> exact sq_nonneg _) fun u u0 => by
      obtain ⟨r, r0, rfl⟩ : ∃ r ≥ 0, r ^ 2 = u := ⟨√u, u.sqrt_nonneg, Real.sq_sqrt u0⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (mul_pos w0 s), Real.sqrt_sq r0]
      obtain a | a := le_total r w
      · grw [min_le_left, min_le_left]; linear_combination (2 * w + R) * r * a
      obtain b | b := le_total r (w + R)
      · grw [min_le_left, min_le_right]; linear_combination w * mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)
      · grw [min_le_right, min_le_right]; linear_combination w * (2 * w + R) * b).trans (sqrt_le_degree nef one (p.mul x))
  simp only [Fin.sum_univ_two, Matrix.cons_val, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (mul_pos w0 s), proj_mul p x, dot_add] at k
  exact le_of_mul_le_mul_left (by linear_combination k + (w + R) * full.trans (hull_le_mul p.over x.over (sq_nonneg w)) +
    w * (2 * w + R) * le + w * R * (d + degree_nonneg nef x)) w0

end SteinbergRankThree.Hodge.Growth
