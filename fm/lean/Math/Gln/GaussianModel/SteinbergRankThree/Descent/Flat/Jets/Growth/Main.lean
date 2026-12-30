import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.Degrees
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.Minkowski
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.LinearGrowth
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.Fatou

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Family Variety Filter Topology

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {X Z : ℕ → Sys Ω} {h : V.Cl} {c d r ε : ℝ}

structure Gauge (h : V.Cl) : Prop where
  sharp : V.IsSharp
  tame : V.IsTame
  nef : Nef h
  one : h ⬝ h = 1
  width : ∃ C, ∀ X w, V.Width X w → h ⬝ V.cls X ≤ C * w

namespace Gauge
variable (g : Gauge h)
include g

theorem eventually_filled (x : 𝓕.Rational X) (l : c < 𝓕.vol X) (e : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∃ W, 𝓕.Rational W ∧ h ⬝ 𝓕.proj W ≤ ε * J ∧ c * J ^ 2 ≤ 𝓕.hull (X ^ J * W) (𝓕.vol X * J ^ 2) := by
  obtain ⟨C, width⟩ := g.width
  obtain ⟨D, pad⟩ := V.pad_width
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt e (C * D)
  have v := vol_nonneg x
  filter_upwards [Power.eventually_le_hullAt_pow (c := (c + 𝓕.vol X) / 2) x.over z v (by rw [← Power.vol_eq_low x, min_self]; linarith), eventually_gt_atTop 0] with J k J0
  rw [le_div_iff₀ (by positivity)] at k
  have w : 0 < η * J := by positivity
  obtain ⟨p, full, wide⟩ := ((frequently_le_hull (c := c * J ^ 2) g.sharp g.tame (x.pow J).over w (by positivity) (k.trans_lt' (by gcongr; linarith))).and_eventually
    (pads_of_eventually (.of_forall fun n => pad _ (mul_pos w (𝓕.unit_pos n))))).exists
  have r : 𝓕.Rational fun n => (p n).1 := .of_width (wide.mono fun n k => (mul_assoc D _ _).symm ▸ k.1)
  refine ⟨_, r, degree_le g.nef g.one r (wide.mono fun n k => ⟨.of_width k.1, ?_⟩), by rwa [mul_comm (X ^ J)]⟩
  have := 𝓕.unit_pos n
  linear_combination width _ _ k.1 + J * 𝓕.unit n * small.le

theorem le_hull_of_sqrt (x : 𝓕.Rational X) (d0 : 0 < d) (l : d < √(𝓕.vol X)) : ∃ R ≥ 0, ∀ᶠ w : ℝ in atTop, ∀ P, 𝓕.Rational P → ∀ δ ∈ Set.Icc (0 : ℝ) 1,
    w ^ 2 - 2 * w * δ ≤ 𝓕.hull P (w ^ 2) → h ⬝ 𝓕.proj P ≤ w + δ → w ^ 2 - 2 * w * δ + 2 * w * d ≤ 𝓕.hull (P * X) ((w + R) ^ 2) := by
  have v := Real.sq_sqrt (vol_nonneg x)
  generalize √(𝓕.vol X) = B at l v
  obtain ⟨b, lo, hi⟩ := exists_between l
  have b0 := d0.trans lo; have B0 := d0.trans l
  obtain ⟨φ, φ0, φ1, small⟩ := ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (x₀ := 0) (f := fun φ : ℝ => (1 + 17 * φ ^ 2 + 4 * φ) * d)
    (g := fun φ => (1 - φ) ^ 3 * b) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨N, many⟩ := exists_lt_nsmul (show 0 < (φ ^ 2) ^ 3 by positivity) 2
  obtain ⟨W, k⟩ := (g.eventually_filled (c := B ^ 2 - φ * (B ^ 2 - b ^ 2)) (ε := φ ^ 4 * d / 4) x
    (v ▸ sub_lt_self _ (mul_pos φ0 (sub_pos.2 (by gcongr)))) (by positivity)).choice
  have top := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (pow_pos φ0 2)
  obtain ⟨j, k⟩ := eventually_atTop.1 ((top.eventually_ge_atTop 1).and (((top.atTop_mul_const (mul_pos (pow_pos φ0 2) d0)).eventually_gt_atTop 10).and k))
  refine ⟨B * (2 ^ N * j : ℕ), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (8 * (B * (2 ^ N * j : ℕ)))] with w w0 wide P p δ ⟨δ0, δ1⟩ full degree
  by_contra! slow
  obtain ⟨J, i, K, σ, ⟨σ0, σ1⟩, o, h₁, h₂⟩ := exists_linear (W := W) (N := N) p.over x.over (sq_nonneg w) (by gcongr; exact le_add_of_nonneg_right (by positivity))
    (by positivity) (pow_pos φ0 2) (pow_le_one₀ φ0.le φ1.le) (k j le_rfl).1 (by simpa using many) full slow fun J i => by
      obtain ⟨-, long, r, le, -⟩ := k J (Finset.mem_Icc.1 i).1
      refine ⟨r.over, (hull_le_degree g.nef g.one p r w0 (by positivity) δ0 full degree).trans_lt ?_⟩
      grw [le, show B * (2 ^ N * j : ℕ) ≤ w by linarith only [wide, w0]]
      linear_combination w * long + 10 * w * δ1
  rw [Finset.mem_Icc] at i
  obtain ⟨-, long, r, -, filled⟩ := k J i.1
  have J0 : 0 < (J : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun z => by norm_num [z] at long)
  grw [← i.2, ← l] at wide
  replace long : 10 < φ ^ 2 * J * d := long.trans_le (by gcongr; exact mul_le_of_le_one_left d0.le (pow_le_one₀ φ0.le φ1.le))
  have large : w ^ 2 ≤ σ * 𝓕.hull K (w ^ 2) + 8 * φ ^ 2 * J * w * d := by linear_combination h₁ + 2 * w * (δ1 + long.le + 9 * zero_le_one' ℝ)
  have rest := sub_pos.2 φ1
  replace o := o (σ0.lt_of_ne <| by
    rintro rfl
    exact lt_irrefl (0 : ℝ) (by linear_combination large + φ ^ 2 * w * wide + w ^ 2 * (1 + φ) * φ1))
  have near : ((1 - φ) * w) ^ 2 ≤ w ^ 2 - 8 * φ * J * w * d := by linear_combination φ * w * wide + w ^ 2 * φ * φ1.le
  obtain ⟨a, near, e⟩ : ∃ a, (1 - φ) * w ≤ a ∧ a ^ 2 = w ^ 2 - 8 * φ * J * w * d := ⟨_, Real.le_sqrt_of_sq_le near, Real.sq_sqrt ((sq_nonneg _).trans near)⟩
  have gap : 0 < 8 * φ * J * w * d := by positivity
  have y := ((x.pow J).mul r).over
  obtain ⟨τ, ⟨τ0, -⟩, h₃, h₄⟩ := exists_gain (a := a) (A := w) (b := b * J) (B := B * J) (θ := φ) g.sharp g.tame o y (near.trans' (by positivity)) (by positivity)
    (le_of_sq_le_sq (by linarith only [e, gap]) w0.le) (by gcongr) (by rw [← v] at filled; simp only [mul_pow]; linarith only [filled])
  grw [hull_mono (Λ' := (w + B * (2 ^ N * j : ℕ)) ^ 2) (o.mul y) (sq_nonneg _) (by gcongr; exact i.2), e, ← near] at h₄
  have share : 1 - φ ≤ σ * τ := le_of_mul_le_mul_left (by linear_combination large + σ * h₃ + a ^ 2 * σ1 + (1 - σ * τ) * e) gap
  exact lt_irrefl (0 : ℝ) (by linear_combination h₁ + h₂ + σ * h₄ + 2 * w * J * (small + (1 - φ) ^ 2 * b * share + 4 * φ * d * σ1))

theorem le_hull (x : 𝓕.Rational X) (l : d < h ⬝ 𝓕.proj X) : ∃ R ≥ 0, ∀ᶠ w : ℝ in atTop, ∀ P, 𝓕.Rational P → ∀ δ ∈ Set.Icc (0 : ℝ) 1,
    w ^ 2 - 2 * w * δ ≤ 𝓕.hull P (w ^ 2) → h ⬝ 𝓕.proj P ≤ w + δ → w ^ 2 + 2 * w * (d - 4 * δ) ≤ 𝓕.hull (P * X) ((w + R) ^ 2) := by
  obtain ⟨c, lo, hi⟩ := exists_between l
  obtain ⟨N, n, pos, big⟩ : ∃ N, 𝓕.Rational N ∧ 0 < h ⬝ 𝓕.proj N + c ∧ (h ⬝ 𝓕.proj N + c) ^ 2 < 𝓕.vol N + 2 * 𝓕.inter N X := by
    by_contra! no
    have {α : V.Cl} (n : Nef α) : h ⬝ α + c ≤ 0 ∨ α ⬝ α + 2 * (α ⬝ 𝓕.proj X) ≤ (h ⬝ α + c) ^ 2 :=
      n.induction (by rw [Set.ofPred_or]; apply IsClosed.union <;> apply isClosed_le <;> fun_prop) fun Y y t t0 => by
        obtain ⟨N, p, v, e, i, -⟩ := exists_line 𝓕 y t0
        rw [← v, ← i X x, ← e]
        exact (le_or_gt _ _).imp_right (no N p.rational)
    obtain ⟨a, a0, pos, big⟩ := ((eventually_ge_atTop 0).and ((eventually_gt_atTop (-c)).and
      ((tendsto_id.atTop_mul_const (sub_pos.2 hi)).eventually_gt_atTop (c ^ 2 / 2)))).exists
    obtain k | k := this (g.nef.smul a0) <;> simp only [smul_dot, dot_smul, g.one, id] at k big <;> linarith
  have o (a) : 𝓕.Over (![N, X] a) := by fin_cases a; exacts [n.over, x.over]
  obtain ⟨Z, mix⟩ := exists_mix (p := fun _ => 1 / 2) o (by simp) (by simp)
  have weigh := positivePartCovers_mix mix o fun _ => tendsto_const_nhds
  have r (a) : 𝓕.Rational (![N, X] a) := by fin_cases a; exacts [n, x]
  have z : 𝓕.Rational Z := (weigh (-1)).rational (fun a _ => by cases a; exacts [Over.mix mix o, o _])
    (fun a _ p => by cases a; exacts [absurd p (by simp), r _]) none (by simp) (by simp)
  have inter {M} (m : 𝓕.Rational M) : 𝓕.inter M (N * X) ≤ 2 * 𝓕.inter M Z := by
    have := (weigh 1).inter_nonneg (fun a _ => by cases a; exacts [z, r _]) m
    simp only [Fintype.sum_option, Fin.sum_univ_two, Option.elim, Matrix.cons_val] at this
    rw [inter_mul m n x]; linarith
  obtain ⟨R, R0, k⟩ := g.le_hull_of_sqrt z (half_pos pos) <| Real.lt_sqrt_of_sq_lt <| by
    linarith [inter z, inter (n.mul x), inter_self z, inter_self (n.mul x), inter_comm z (n.mul x), vol_add_inter_le n x]
  refine ⟨R, R0, ?_⟩
  filter_upwards [k, eventually_gt_atTop 0, (tendsto_id.atTop_mul_const (sub_pos.2 lo)).eventually_ge_atTop (R * (h ⬝ 𝓕.proj N + 2))]
    with w k w0 (wide : _ ≤ w * _) P p δ i full degree
  have e : 𝓕.hull (P * Z) _ = _ := hull_mix (Y := fun a => P * ![N, X] a) (mix.mono fun n k => k.mul_left (P n)) (fun a => p.over.mul (o a))
    (fun _ => tendsto_const_nhds) (sq_nonneg (w + R))
  simp only [Fin.sum_univ_two, Matrix.cons_val] at e
  linear_combination 2 * (k P p δ i full degree + e + wide) + hull_le_degree g.nef g.one p n w0 R0 i.1 full degree + 4 * R * i.2

theorem le_of_mix {s : ℕ → Set (Sys Ω)} (z : 𝓕.Rational Z)
    (mix : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (X : ι → Sys Ω), (∀ i, 0 ≤ p i ∧ X i ∈ s n) ∧ ∑ i, p i = 1 ∧
      ∀ M : Sys Ω, M.Over V.const ⊤ → ∀ Λ ≥ 0, ∑ i, p i * (X i * M).hull V.const Λ ≤ (Z n * M).hull V.const Λ + ε * Λ)
    (ne : ∀ n, (s n).Nonempty) (all : ∀ X, (∀ n, X n ∈ s n) → 𝓕.Rational X ∧ r ≤ h ⬝ 𝓕.proj X) : r ≤ h ⬝ 𝓕.proj Z := by
  have select {Q : ℕ → Sys Ω → Prop} (k : ∀ᶠ n in 𝓕.𝒰, ∃ X ∈ s n, Q n X) : ∃ X, (𝓕.Rational X ∧ r ≤ h ⬝ 𝓕.proj X) ∧ ∀ᶠ n in 𝓕.𝒰, Q n (X n) := by
    have (n : ℕ) : ∃ X ∈ s n, (∃ X ∈ s n, Q n X) → Q n X := by obtain ⟨X, x⟩ := ne n; grind only
    choose X m q using this
    exact ⟨X, all X m, k.mono q⟩
  have o : ∀ᶠ n in 𝓕.𝒰, ∀ X ∈ s n, X.Over V.const V.field := by
    by_contra! no
    obtain ⟨X, x, k⟩ := select (Q := fun _ X => ¬X.Over V.const V.field) no
    exact (k.and x.1.over).exists.elim fun _ k => k.1 k.2
  have e0 := degree_nonneg g.nef z
  by_contra! lt
  obtain ⟨c, lo, hi⟩ := exists_between lt
  obtain ⟨d, mid, hi⟩ := exists_between hi
  obtain ⟨δ, δ0, δ1, lo, hi⟩ := ((eventually_le_nhds one_pos).and ((ContinuousAt.eventually_lt (x₀ := 0) (f := fun δ : ℝ => (1 + δ) * (h ⬝ 𝓕.proj Z + 2 * δ) + δ)
    (g := fun _ => c) (by fun_prop) (by fun_prop) (by simpa)).and (eventually_lt_nhds (show 0 < (r - d) / 5 by linarith)))).exists_gt
  choose P p full degree using fun a : ℕ => exists_near (a := a + 1) 𝓕 g.nef g.one (by positivity) δ0
  have near (a : ℕ) := (sub_le_self _ (show 0 ≤ 2 * (a + 1) * δ by positivity)).trans (full a)
  let f (a : ℕ) (X : Sys Ω) := 𝓕.term (P a * fun _ => X) ((a + 1 + δ * (a + 1)) ^ 2)
  have d0 : 0 < d + 1 := by linarith
  have (a : ℕ) : ∀ᶠ i in 𝓕.late, f a (Z i.1) i ≤ (a + 1) ^ 2 + 2 * (a + 1) * (c - δ) ∧ ∀ X ∈ s i.1, (a + 1) ^ 2 - 2 * (a + 1) ≤ f a X i := by
    have w : 0 < (a + 1 : ℝ) := by positivity
    have l := sq_nonneg (a + 1 + δ * (a + 1))
    filter_upwards [(tendsto_term ((p a).mul z).over.sourced l).eventually_le_const (u := (a + 1) ^ 2 + 2 * (a + 1) * (c - δ))
      (by linear_combination hull_le_degree g.nef g.one (p a) z w (mul_pos δ0 w).le δ0.le (near a) (degree a) + 2 * (a + 1) * lo),
      (tendsto_term (p a).over.sourced l).eventually_const_le ((sub_lt_self _ (mul_pos two_pos w)).trans_le
        ((full a).trans (hull_mono (p a).over (sq_nonneg _) (pow_le_pow_left₀ w.le (le_add_of_nonneg_right (by positivity)) 2)))),
      𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually (o.and (p a).over)] with i hi lo ⟨q, q0⟩ o
    exact ⟨hi, fun X m => lo.trans (div_le_div_of_nonneg_right
      ((Sys.hull_le_mul V.polarised_const_rich (q.mul o.2).source (o.1 X m) (by positivity)).trans_eq (by rw [mul_assoc i.2.1]; rfl)) (by positivity))⟩
  choose η η0 late using fun a => (eventually_mem_nhdsWithin.and (𝓕.eventually_iff_eventually_pads.1 (this a))).exists
  let B (a n : ℕ) := {X ∈ s n | ∃ᶠ q in V.pads (η a * 𝓕.unit n), f a X (n, q) ≤ (a + 1) ^ 2 + 2 * (a + 1) * d}
  obtain ⟨Y, often⟩ := exists_selection (𝒰 := 𝓕.𝒰) (B := B) (div_pos (sub_pos.2 mid) d0) fun K => by
    obtain ⟨ε, e, small⟩ := ((eventually_all_finset (.range K)).2 fun (a : ℕ) _ =>
      ((continuous_mul_const ((a + 1 + δ * (a + 1)) ^ 2)).tendsto' 0 0 (by simp)).eventually_le_const (show 0 < 2 * (a + 1) * δ by positivity)).exists_gt
    filter_upwards [mix ε e, (eventually_all_finset (.range K)).2 fun a _ => (late a).and (p a).over] with n ⟨ι, _, t, X, m, one, cover⟩ late
    refine ⟨_, isMean_sum (fun i => (m i).1) one X, fun a k => ?_⟩
    have out (i) := eventually_imp_distrib_left.2 fun b : X i ∉ B a n => not_frequently.1 fun k => b ⟨(m i).2, k⟩
    have := 𝓕.pads_neBot (η0 a) n
    obtain ⟨q, out, ⟨hi, lo⟩, q₁, q0⟩ := ((eventually_all.2 out).and ((late a k).1.and (𝓕.pad_over (η0 a) n))).exists
    have u := mul_pos q0 (𝓕.sq_unit_pos n)
    have mean : ∑ i, t i * f a (X i) (n, q) ≤ f a (Z n) (n, q) + ε * (a + 1 + δ * (a + 1)) ^ 2 := by
      have := cover _ ((q₁.mul (late a k).2).mono le_rfl le_top) _ (mul_nonneg u.le (sq_nonneg (a + 1 + δ * (a + 1))))
      simp only [mul_comm _ (q.1 * P a n), mul_assoc q.1] at this
      simp only [f, term, Pi.mul_apply, ← mul_div_assoc, ← Finset.sum_div]
      rw [div_le_iff₀ u, add_mul (_ / _), div_mul_cancel₀ _ u.ne']; linarith only [this]
    have markov : ∑ i, (t i * ((a + 1) ^ 2 + 2 * (a + 1) * d) - @ite _ (X i ∈ B a n) (Classical.propDecidable _) (t i) 0 * (2 * (a + 1) * (d + 1))) ≤ ∑ i, t i * f a (X i) (n, q) :=
      Finset.sum_le_sum fun i _ => by
        have := (m i).1
        split_ifs with b
        exacts [by linear_combination t i * lo _ (m i).2, by linear_combination t i * le_of_not_ge (out i b)]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, one] at markov
    rw [div_le_iff₀ d0]
    exact le_of_mul_le_mul_left (a := 2 * (a + 1 : ℝ)) (by linarith! only [markov, mean, hi, small a k]) (by positivity)
  obtain ⟨X, ⟨x, le⟩, same⟩ := select (Q := fun n X => Y n = X) (often.exists.elim fun _ k => k.mono fun _ k => ⟨_, k.1, rfl⟩)
  obtain ⟨R, R0, k⟩ := g.le_hull (d := d + 5 * δ) x (by linarith)
  obtain ⟨a, often, k, wide⟩ := (often.and_eventually ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually
    (k.and ((tendsto_id.const_mul_atTop δ0).eventually_ge_atTop R)))).exists
  have y := ((p a).mul x).over
  replace k := (k _ (p a) δ ⟨δ0.le, δ1⟩ (near a) (degree a)).trans (hull_mono (Λ' := (a + 1 + δ * (a + 1)) ^ 2) y (sq_nonneg _) (by gcongr; exact wide))
  obtain ⟨n, e, often, k⟩ := (same.and (often.and (eventually_lt_term (c := (a + 1) ^ 2 + 2 * (a + 1) * d) y.sourced (η0 a) (sq_nonneg _)
    (k.trans_lt' (by gcongr; linarith only [δ0]))))).exists
  exact (e ▸ often).2 (k.mono fun _ => not_le.2)

end Gauge
end SteinbergRankThree.Hodge.Growth
