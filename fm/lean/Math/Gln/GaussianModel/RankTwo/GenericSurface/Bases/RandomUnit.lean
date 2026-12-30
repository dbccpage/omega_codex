import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SurfaceFamily
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.UpperBound

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Real Filter Topology Member Finset

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω}

structure Ready (k F : SubField Ω) (f : ℝ → ℝ) (X T : Sys Ω) (κ P R e : ℝ) (p : Sys Ω × ℝ) : Prop where
  «over» : X.Over k F ∧ T.Over k F ∧ p.1.Over k F
  pos : 0 < κ ∧ 0 < p.2
  upper : ∀ x ∈ Set.Icc 0 R, padHull k (T, κ) X x ≤ f x + e
  lower : ∀ x ∈ Set.Icc 0 R, f x ≤ padHull k p X x + e
  up (K : Sys Ω) : K.IsSub k (T * X) →
    padHull k p (T * X) (P * R) ≤ K.rank / (T * X).rank * padHull k p K (P * R) + ((T * X).size - K.size) / (T * X).rank / κ + e
  lo (K : Sys Ω) : K.IsSub k (T * X) → padHull k (T, κ) X R ≤ K.rank / (T * X).rank * padHull k p K R + ((T * X).size - K.size) / (T * X).rank / κ + e

theorem Spanning.Between.abs_le [Complete Ω] {h : Fin 2 → Height k F} {C} {A : Spanning h C} {ε η q d a κ R e E θ Λ : ℝ} {p p' f} {X T : Sys Ω}
    (β : A.Between ε η (4 * E ^ 2) q d a p) (low : ∀ l ∈ β.good, Below k ε p' (β.L.piece l * A.prod β.s', q ^ l / d ^ 2))
    (r : Ready k F f X T κ (4 * E ^ 2) R e p) (r' : Ready k F f X T κ (4 * E ^ 2) R e p') (hf : ∀ x ≥ 0, f x ∈ Set.Icc 0 x)
    (ε0 : 0 ≤ ε) (e0 : 0 ≤ e) (d0 : 0 < d) (q2 : q ≤ 2) (E1 : 1 < E) (t1 : θ ≤ 1 / 2) (big : 2 * C + 10 ≤ θ * log E) (z : 0 ≤ Λ) (le : 2 * E * Λ ≤ R)
    {ν} (eν : exp (ent k (A.prod β.s)) = ν) :
    |(A.prod (β.s + β.s') * X).hull k (Λ * (ν / d ^ 2)) / (ν / d ^ 2) - ∑ l ∈ β.L.all, β.L.w l * (q ^ l / ν * f (Λ / (q ^ l / ν)))| ≤
      θ * Λ + 5 * E * e + 2 * E * (ε * R * (4 * E ^ 2 + 2)) := by
  have ν1 : 1 ≤ ν := eν ▸ one_le_exp (ent_nonneg (A.alg _).1)
  have q0 := β.L.pos; have q1 := β.L.ratio.le
  have R0 : 0 ≤ R := le.trans' (by positivity)
  have b := (A.alg β.s').1
  obtain ⟨W, sub, most, win⟩ : ∃ W ⊆ β.L.all, 1 - θ ≤ ∑ l ∈ W, β.L.w l ∧ ∀ l ∈ W, E⁻¹ ≤ q ^ l / ν ∧ q ^ l / ν ≤ E := by
    refine ⟨_, filter_subset _ _, β.L.markov (fun _ _ _ => abs_nonneg _) (log_pos E1) (β.deviation.trans big), fun l m => ?_⟩
    have := _root_.abs_le.1 (mem_filter.1 m).2.2
    constructor <;> rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity), ← eν, log_exp]
    exacts [log_inv E ▸ this.1, this.2]
  have mem (l) (m : l ∈ W) : Λ / (q ^ l / ν) ∈ Set.Icc 0 R := ⟨by positivity, by grw [← (win l m).1, div_inv_eq_mul]; nlinarith only [le, z, E1]⟩
  have bd (l : ℕ) : q ^ l / ν * f (Λ / (q ^ l / ν)) ∈ Set.Icc 0 Λ :=
    have h := hf (Λ / (q ^ l / ν)) (by positivity); ⟨mul_nonneg (by positivity) h.1, (le_div_iff₀' (by positivity)).1 h.2⟩
  rw [abs_sub_le_iff]; constructor
  swap
  · have s := β.L.sum_good (good := β.good ∩ W) (η := ε + θ) (u := E * e + ε * Λ)
      (f := fun l => q ^ l / ν * f (Λ / (q ^ l / ν)) - (β.L.piece l * (A.prod β.s' * X)).hull k (Λ * (ν / d ^ 2)) / (ν / d ^ 2)) (inter_subset_right.trans sub)
      (by linarith [β.most, β.L.sum_all, sum_union_inter (s₁ := β.good) (s₂ := W) (f := β.L.w),
        sum_le_sum_of_subset_of_nonneg (union_subset β.sub sub) fun l _ _ => β.L.w_nonneg l]) le_rfl (by positivity) z (fun l _ m => by
        rw [mem_inter] at m
        grw [r'.lower _ (mem l m.2), low l m.1 X r.1.1.top _ (by positivity), ← (win l m.2).2, padHull]
        dsimp only; rw [show Λ / (q ^ l / ν) * (q ^ l / d ^ 2) = Λ * (ν / d ^ 2) by field, mul_assoc]
        exact le_of_eq (by field)) fun l _ => (sub_le_self _ (div_nonneg (Sys.hull_nonneg (by positivity)) (by positivity))).trans (bd l).2
    have u := β.L.sum_hull (Λ := Λ * (ν / d ^ 2)) (b.mul r.1.1) (by positivity) (Nat.zero_le (β.L.n + 1))
    simp only [← range_eq_Ico, β.L.sum_all, β.L.slice_all, one_mul] at u
    simp only [mul_sub (β.L.w _), sum_sub_distrib, ← mul_div_assoc (β.L.w _), ← sum_div] at s
    have : Λ ≤ E * (R * (4 * E ^ 2 + 2)) := by grw [← le, ← sq_nonneg E, ← E1, ← E1]; linarith
    rw [A.prod_add, mul_assoc]
    linear_combination s + u / (ν / d ^ 2) + 2 * ε * this + 4 * E * e0
  obtain ⟨m, mn, mE, wm⟩ : ∃ m ≤ β.L.n + 1, q ^ m / ν ≤ 2 * E ∧ W ⊆ range m := by
    obtain ⟨m, a, b⟩ := W.exists_max_image id (nonempty_of_sum_ne_zero (most.trans_lt' (by linarith)).ne')
    exact ⟨m + 1, mem_range.1 (sub a), by rw [pow_succ', mul_div_assoc]; gcongr; exact (win m a).2, fun l a => mem_range_succ_iff.2 (b l a)⟩
  have μ : ν ≤ 2 * E * ∑ l ∈ range m, β.L.w l * q ^ l := by
    grw [← sum_le_sum_of_subset_of_nonneg wm fun l _ _ => mul_nonneg (β.L.w_nonneg l) (by positivity),
      ← β.L.mean_le fun l a _ => (le_div_iff₀ (by positivity)).1 (win l a).1, ← sum_mul, ← most, t1]
    exact le_of_eq (by field)
  have μ' : ν ≤ 2 * E * q ^ m := by
    grw [μ, β.L.mean_le fun l a _ => pow_le_pow_right₀ q1 (mem_range.1 a).le, ← sum_mul,
      sum_le_sum_of_subset_of_nonneg (range_mono mn) fun l _ _ => β.L.w_nonneg l, β.L.sum_all, one_mul]
  have key := β.hull_le (Λ := Λ * (ν / d ^ 2)) r.1.2.2 r'.1.2.2 r.2.2 r'.2.2 low (r.1.2.1.mul r.1.1) ε0 e0 d0 r.2.1 R0 (by positivity) (by positivity)
    (by linear_combination Λ / d ^ 2 * μ' + q ^ m / d ^ 2 * le) mn (by linear_combination (div_le_iff₀ (by positivity)).1 mE + 2 * E * μ) r.up r'.lo
  grw [mul_left_comm _ T, mul_comm T (_ * X), ← Sys.hull_le_mul A.rich ((A.alg _).1.mul r.1.1).1 r.1.2.1 (by positivity)] at key
  obtain ⟨g, eg⟩ : ∃ g : ℕ → ℝ, ∀ l, min (Λ / (q ^ l / ν)) R - (T * X).hull k (min (Λ / (q ^ l / ν)) R * κ) / κ = g l := ⟨_, fun _ => rfl⟩
  have s := β.L.sum_good (u := E * e) (f := fun l => Λ - q ^ l / ν * f (Λ / (q ^ l / ν)) - if l ∈ range m then q ^ l / ν * g l else 0) sub most le_rfl (by positivity) z
    (fun l _ a => by
      have u := r.upper _ (mem l a)
      dsimp only [padHull] at u
      grw [ite_eq_left (wm a), ← eg, min_eq_left (mem l a).2, u, ← (win l a).2]; exact le_of_eq (by generalize f _ = t; field)) fun l _ => by
      have k0 := r.2.1
      have : 0 ≤ g l := eg l ▸ sub_nonneg.2 ((div_le_iff₀ k0).2 ((r.1.2.1.mul r.1.1).hull_le (by positivity)))
      exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (bd l).1)
  simp only [mul_sub (β.L.w _), sum_sub_distrib, mul_ite, mul_zero, sum_ite_mem, inter_eq_right.2 (range_mono mn), ← sum_mul, β.L.sum_all] at s
  rw [sum_congr rfl (g := fun l => β.L.w l * (q ^ l / ν * g l) * (ν / d ^ 2)) fun l _ => by
    rw [show Λ * (ν / d ^ 2) / (q ^ l / d ^ 2) = Λ / (q ^ l / ν) by field, eg]; field, ← sum_mul, show q ^ m / d ^ 2 = q ^ m / ν * (ν / d ^ 2) by field] at key
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linear_combination key + ν / d ^ 2 * (s + (2 * e + ε * R * (4 * E ^ 2 + 2)) * mE)

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X : ∀ n, Sys (Ω n)} {C : ℕ} {ε P R : ℝ}

theorem eventually_ready (x : 𝓕.Over X) (P0 : 0 ≤ P) (R0 : 0 ≤ R) (e : 0 < ε) : ∀ᶠ T in squares 𝓕, ∀ᶠ p in squares 𝓕, ∀ᶠ n in 𝓕.𝒰,
    Ready (𝓕.const n) (𝓕.field n) (𝓕.hull X) (X n) (T.1 n) (T.2 n) P R ε (p.1 n, p.2 n) := by
  have e2 := half_pos e; have e4 := half_pos e2; have z := mul_nonneg P0 R0
  obtain ⟨δ, d0, mul⟩ := hull_mul_le x z e4
  obtain ⟨γ, g0, g⟩ := Degree.exists_small (fun γ => max (γ * R) (γ * (P * R))) (b := ε / 4) (by simpa)
  rw [max_lt_iff] at g
  filter_upwards [squares_isPad 𝓕 d0, eventually_grid (l := squares 𝓕) (f := fun T => 𝓕.hullIn (T.1 * X) T.2) (g := fun _ => 𝓕.hull X) R e4
    ((squares_isPad 𝓕 d0).mono fun T ⟨_, _, t⟩ _ _ z l =>
    ⟨hullIn_le_add (t.box.even.over.mul x) t.unit_pos z l, hull_mono x z l⟩) fun _ z => (squares_hull x z.1 (half_pos e4)).mono fun _ => le_of_lt]
    with ⟨T, κ⟩ ⟨b, bd, t⟩ up
  have o := t.box.even.over.mul x
  replace up {Λ} (m : Λ ∈ Set.Icc 0 R) := (tendsto_hullIn o t.unit_pos m.1).eventually_le_const (u := 𝓕.hull X Λ + ε / 2) (by linarith only [up Λ m, e])
  filter_upwards [squares_isPad 𝓕 d0, eventually_squares_backports t g0, squares_hull o z e4] with ⟨S, u⟩ ⟨_, _, s⟩ later few
  have os := s.box.even.over
  grw [show 𝓕.hull (T * X) (P * R) ≤ _ from mul_comm X T ▸ mul T t.box.even.rational (by simpa [t.box.even.deg_eq] using bd)] at few
  have low {Λ δ} (z : 0 ≤ Λ) (d : 0 < δ) := ((tendsto_hullIn (os.mul x) s.unit_pos z).add_const δ).eventually_const_le (lt_add_of_le_of_pos (s.hull_le x z) d)
  filter_upwards [low z e4, low R0 e4, x, later.1, os, later.le, (tendsto_hullIn (os.mul o) s.unit_pos z).eventually_le_const few, up ⟨R0, le_rfl⟩,
    eventually_grid (f := fun n => padHull (𝓕.const n) (T n, κ n) (X n)) (g := fun _ => 𝓕.hull X) R e
      (Eventually.mono o fun n o _ _ z l => ⟨(padHull_lip (p := (T n, κ n)) (X := X n) o (t.unit_pos n) z l).1, hull_mono x z l⟩) fun _ => up,
    eventually_grid (g := fun n => padHull (𝓕.const n) (S n, u n) (X n)) (f := fun _ => 𝓕.hull X) R e
      (Eventually.mono (os.mul x) fun n o _ _ z l => ⟨by simpa [hullOver_univ x, z, z.trans l] using hullOver_le_add (s := .univ) x z l,
        (padHull_lip (p := (S n, u n)) (X := X n) o (s.unit_pos n) z l).2⟩)
      fun _ m => low m.1 e2] with n lo lo' x ot os later few top upper lower
  have k0 := t.unit_pos n; have u0 := s.unit_pos n
  replace later {K : Sys (Ω n)} (sub : K.IsSub (𝓕.const n) (T n * X n)) {Λ} (z : 0 ≤ Λ) : padHull (𝓕.const n) (S n, u n) (X n) Λ ≤
      K.rank / (T n * X n).rank * padHull (𝓕.const n) (S n, u n) K Λ + ((T n * X n).size - K.size) / (T n * X n).rank / κ n + γ * Λ := by
    dsimp only [padHull] at later k0 u0 ⊢
    grw [later _ K x.top sub _ (by positivity)]; exact le_of_eq (by field)
  refine ⟨⟨x, ot, os⟩, ⟨k0, u0⟩, upper, lower, fun K sub => ?_, fun K sub => ?_⟩
  · have := later sub z; dsimp only [padHull, Pi.mul_apply] at this lo few ⊢; linarith only [this, lo, few, g.2]
  · have := later sub R0; dsimp only [padHull, Pi.mul_apply] at this lo' top ⊢; linarith only [this, lo', top, g.1]

theorem Ready.scale {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {f X T S κ e u} {v : ℝ} (r : Ready k F f X T κ P R e (S, u)) (v0 : 0 < v) :
    Ready k F (fun x => v * f (x / v)) X T (κ / v) P (R * v) (e * v) (S, u / v) := by
  have h (S u X x) : padHull k (S, u / v) X x = v * padHull k (S, u) X (x / v) := by simp only [padHull, div_div_eq_mul_div]; ring_nf
  have m {x} (m : x ∈ Set.Icc 0 (R * v)) : x / v ∈ Set.Icc 0 R := ⟨div_nonneg m.1 v0.le, (div_le_iff₀ v0).2 m.2⟩
  refine ⟨r.1, ⟨div_pos r.2.1 v0, div_pos r.2.2 v0⟩, fun _ a => ?_, fun _ a => ?_, fun K s => ?_, fun K s => ?_⟩ <;>
    simp only [h, ← mul_assoc P, mul_div_cancel_right₀ _ v0.ne', div_div_eq_mul_div]
  exacts [by linear_combination v * r.upper _ (m a), by linear_combination v * r.lower _ (m a), by linear_combination v * r.up K s, by linear_combination v * r.lo K s]

theorem exists_product (A : ∀ n, Spanning (𝓕.term n).height C) {t : Finset (∀ n, Sys (Ω n))} (o : ∀ X ∈ t, 𝓕.Over X) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, ∃ (s : _) (κ : ℝ) (m : ℕ) (w μ : Fin m → ℝ), weight s ≤ ε * 𝓕.unit n ∧ 1 ≤ ε * κ ∧ (∀ a, 0 ≤ w a ∧ 0 < μ a) ∧ ∑ a, w a = 1 ∧
      ∑ a, w a * |log (μ a)| ≤ 2 * C + 10 ∧
      ∀ X ∈ t, ∀ Λ ∈ Set.Icc 0 ε⁻¹, |((A n).prod s * X n).hull (𝓕.const n) (Λ * κ) / κ - ∑ a, w a * (μ a * 𝓕.hull X (Λ / μ a))| ≤ ε := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧ θ ≤ ε ^ 2 / 3 := ⟨_, by positivity, min_le_left _ (ε ^ 2 / 3), min_le_right ..⟩
  obtain ⟨E, E1, big⟩ := ((eventually_gt_atTop 1).and ((tendsto_log_atTop.const_mul_atTop t0).eventually_ge_atTop (2 * C + 10))).exists
  obtain ⟨γ, g0, g⟩ := Degree.exists_small (b := 0) (fun γ => max (γ - 1) (2 * E * (γ * (2 * E * ε⁻¹) * (4 * E ^ 2 + 2)) - ε / 3)) (by simpa)
  simp only [max_lt_iff, sub_neg] at g
  obtain ⟨η, -, q, -, q2, c, c0, c1, between⟩ := exists_between (P := 4 * E ^ 2) g0 g.1.le (by nlinarith)
  obtain ⟨T, r⟩ := (t.eventually_all.2 fun X m =>
    eventually_ready (P := 4 * E ^ 2) (R := 2 * E * ε⁻¹) (ε := ε / (15 * E)) (o X m) (by positivity) (by positivity) (by positivity)).exists
  obtain ⟨Y, y, b, b0, ready⟩ := t.eventually_all.2 r
  obtain ⟨a, a0, ab, a1, ae⟩ : ∃ a > 0, a ≤ b ∧ a ≤ 1 ∧ a ≤ ε := ⟨min b (min 1 ε), by positivity, by simp⟩
  obtain ⟨S, u, s, absorbs, β⟩ := exists_isPad_absorbed_of_eventually A (fun _ => a0) y fun n => between (A n) _ (mul_pos a0 (𝓕.unit_pos n))
  replace β (n) := (β n).some
  obtain ⟨S', u', s', absorbs', low⟩ := exists_isPad_absorbed_of_eventually A (fun _ => mul_pos c0 a0) y fun n =>
    ((β n).good.eventually_all.2 fun l m => (β n).lower ((β n).pad l m)).filter_mono (by rw [mul_assoc])
  filter_upwards [t.eventually_all.2 (ready _ _ _ ab s absorbs), t.eventually_all.2 (ready _ _ _ (by nlinarith) s' absorbs')] with n r r'
  have v := 𝓕.unit_pos n; have q0 := (β n).L.pos
  refine ⟨_, exp (ent (𝓕.const n) ((A n).prod (β n).s)) / (c * a) ^ 2, (β n).L.n + 1, ((β n).L.w ·), fun l => q ^ l.1 / exp (ent (𝓕.const n) ((A n).prod (β n).s)),
    (β n).weight.trans (by gcongr), ?_, fun _ => ⟨Chain.w_nonneg .., by positivity⟩, by simp [← Finset.sum_range], ?_, fun X m Λ l => ?_⟩
  · grw [← one_le_exp (ent_nonneg ((A n).alg _).1), c1, one_mul, pow_le_of_le_one a0.le a1 two_ne_zero, ae]; simp [e.ne']
  · simpa [Finset.sum_range, log_div, q0.ne'] using (β n).deviation
  have key := (β n).abs_le (Λ := Λ * 𝓕.unit n ^ 2) (low n) ((r X m).scale (pow_pos v 2)) ((r' X m).scale (pow_pos v 2))
    (fun x z => ⟨mul_nonneg (by positivity) (hull_nonneg (o X m) (by positivity)), (le_div_iff₀' (by positivity)).1 (price_hull_le_parameter₂ (o X m) (by positivity))⟩)
    g0.le (by positivity) (by positivity) (by linarith [g.1]) E1 t1 big (mul_nonneg l.1 (by positivity)) (by grw [l.2, ← mul_assoc]) rfl
  have ν0 := exp_pos (ent (𝓕.const n) ((A n).prod (β n).s))
  dsimp only [Varieties.const] at ν0 ⊢
  generalize exp (ent (𝓕.term n).const ((A n).prod (β n).s)) = ν at *
  have h (x : ℝ) : x / (ν / (c * (a * 𝓕.unit n)) ^ 2) = 𝓕.unit n ^ 2 * (x / (ν / (c * a) ^ 2)) := by field
  have h' (x : ℝ) : Λ * 𝓕.unit n ^ 2 / x / 𝓕.unit n ^ 2 = Λ / x := by field
  rw [show Λ * 𝓕.unit n ^ 2 * (ν / (c * (a * 𝓕.unit n)) ^ 2) = Λ * (ν / (c * a) ^ 2) by field] at key
  simp only [h, h', ← mul_left_comm (𝓕.unit n ^ 2), ← mul_sum, ← mul_sub, abs_mul, abs_sq, Finset.sum_range] at key
  refine le_of_mul_le_mul_left (key.trans ?_) (pow_pos v 2)
  have : θ * Λ + 5 * E * (ε / (15 * E)) ≤ 2 / 3 * ε := by grw [l.2, te]; exact le_of_eq (by field)
  linear_combination 𝓕.unit n ^ 2 * (this + g.2.le)

end RankTwoForms.Bases
