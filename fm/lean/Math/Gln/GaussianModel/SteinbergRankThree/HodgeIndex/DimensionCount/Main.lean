import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.DimensionCount.Bogomolov

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety Hulls Hodge.Count
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {Z B : Sys Ω} {α β : V.Cl} {c w ε Λ : ℝ}

namespace Count

theorem eventually_min_self_intersection_le_own (z : V.Finite Z) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ q in V.pads (η * m),
    ∀ X, V.Finite X → min (V.cls Z ⬝ V.cls Z) Λ - ε ≤ own V m q (X * Z ^ m) Λ := by
  filter_upwards [hasVolume z Λ l ε e, self_mem_nhdsWithin] with η h (n : 0 < η)
  filter_upwards [h, eventually_gt_atTop 0] with m h m0
  filter_upwards [h, V.pad_over (show 0 < η * m by positivity)] with q h ⟨o, k⟩ X x
  grw [own, mul_comm X, ← mul_assoc q.1, ← Sys.hull_le_mul V.polarised_const_rich (o.mul (z.pow m).over).source x.over (by positivity)]
  linarith [(abs_le.1 h).1]

theorem eventually_le_quotient (sharp : V.IsSharp) (z : V.Finite Z) (b : V.Finite B) (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ X N A C, V.Finite X →
    sys N A = X * Z ^ m → V.const C → C ≤ N →
      exc N (A ⊔ C) * (V.cls (Z * B) ⬝ V.cls Z) ≤ V.cls (Z * B) ⬝ V.chern (sys N (A ⊔ C)) / m + 2 * ε * exc N A := by
  have u0 := V.cls_dot_nonneg (Z * B) (Z * B)
  obtain ⟨η, lo, hi, (n : 0 < η)⟩ :=
    ((eventually_min_self_intersection_le_own (z.mul b) u0 e).and ((eventually_rank_mul_own_le_chern sharp (nef_cls (Z * B)) u0 le_rfl e).and self_mem_nhdsWithin)).exists
  filter_upwards [lo, eventually_gt_atTop 0] with m lo m0 X N A C x eq c le
  replace m0 : (0 : ℝ) < m := by simpa
  have f : V.Finite (sys N A) := eq ▸ x.mul (z.pow m)
  obtain ⟨k, -, r⟩ := Sys.over_sys.1 f.over
  rw [chern, dot_smul, Sys.rank_sys]
  obtain s | s := (exc_nonneg N (A ⊔ C)).eq_or_lt'
  · rw [s, zero_mul, zero_mul]; positivity
  have y := f.quot c le s
  have := V.pads_neBot (mul_pos n m0)
  obtain ⟨q, lo, hi, o, q0⟩ := (lo.and ((hi m m0 _ fun _ => y.mul (b.pow m)).and (V.pad_over (mul_pos n m0)))).exists
  replace lo := lo X x
  rw [min_self, mul_pow, ← mul_assoc, ← eq] at lo
  rw [chern, dot_smul, mul_div_assoc, mul_comm ε, ← mul_add, mul_le_mul_iff_right₀ (y.mul (b.pow m)).over.pos, cls_mul y (b.pow m), cls_pow b,
    dot_add, dot_smul] at hi
  have u : V.cls (Z * B) ⬝ V.cls (Z * B) = V.cls (Z * B) ⬝ V.cls Z + V.cls (Z * B) ⬝ V.cls B := by rw [← dot_add, cls_mul z b]
  generalize V.cls (Z * B) ⬝ V.cls (Z * B) = v at *
  have d := Sys.deficit_mul_quot k (o.mul (b.pow m).over) (show 0 ≤ q.2 * m ^ 2 * v by positivity) (le_sup_left : A ≤ A ⊔ C)
  rw [own, mul_left_comm q.1] at lo hi
  have share : exc N (A ⊔ C) ≤ exc N A := by linarith [exc_sup_eq_sub_of_le le A, exc_nonneg C A]
  linear_combination (norm := (apply le_of_eq; field)) d / (q.2 * m ^ 2) + exc N A * lo + exc N (A ⊔ C) * (hi + u.ge) + ε * share

theorem eventually_level (sharp : V.IsSharp) (z : V.Finite Z) (b : Nef β) (big : 0 < β ⬝ β) (one : β ⬝ V.cls Z = 1) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ X, V.Finite X → Level ((m : ℝ)⁻¹ • β) (β ⬝ V.cls X / m + 2 * ε) (X * Z ^ m) := by
  obtain ⟨t, t0, lt⟩ := exists_between (lt_min one_pos e)
  rw [lt_min_iff] at lt
  have dense : (1 - t) • β ∈ closure {ζ | ∃ B, V.Finite B ∧ ∃ r ≥ (0 : ℝ), r • V.cls (Z * B) = ζ} := by
    refine (b.smul (sub_pos.2 lt.1).le).induction isClosed_closure fun B b r r0 => mem_closure_of_tendsto (b := atTop)
      (f := fun j : ℕ => (r / j) • V.cls Z + r • V.cls B) (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat r).smul_const (V.cls Z)).add_const (r • V.cls B)) ?_
    filter_upwards [eventually_gt_atTop 0] with j j0
    exact ⟨_, b.pow j, r / j, by positivity, by simp [cls_mul z (b.pow j), cls_pow b, smul_smul, j0.ne']⟩
  have time : Timelike (t • β) := (b.smul t0.le).timelike (by rw [dot_smul, smul_dot]; positivity)
  obtain ⟨_, ⟨B, f, r, r0, rfl⟩, time, near⟩ := ((mem_closure_iff_frequently.1 dense).and_eventually
    ((((continuous_sub_left β).tendsto' _ _ (by module)).eventually time.eventually).and
      (((show Continuous (· ⬝ V.cls Z) by fun_prop).tendsto _).eventually_const_le (u := 1 - ε) (by simp [one, lt.2])))).exists
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 * r)
  filter_upwards [eventually_le_quotient sharp z f d, eventually_gt_atTop 0] with m h m0 X x
  rintro _ ⟨C, N, A, c, le, rfl, eq⟩
  have y := x.mul (z.pow m)
  have chain := b.dot_le (chern_add_le (eq ▸ y) c le)
  have k := ((nef_cls (sys N (A ⊔ C))).smul (sys N (A ⊔ C)).rank_nonneg).dot_le (sub_nonneg.1 time.nonneg)
  rw [← chern, dot_comm, dot_comm _ β] at k
  rw [dot_add, chern.eq_def V (sys N A), dot_smul, Sys.rank_sys, eq, cls_mul x (z.pow m), cls_pow z, dot_add, dot_smul, one] at chain
  simp only [← eq, Sys.rank_sys, smul_dot] at k near ⊢
  have := exc_nonneg N A; have := exc_nonneg N (A ⊔ C)
  linear_combination (norm := (apply le_of_eq; field)) (chain + k) / (m : ℝ) + r * h X N A C x eq c le + exc N (A ⊔ C) * near + exc N A * small.le +
    (ε - 1) * exc_sup_eq_sub_of_le le A + ε * exc_nonneg C A

theorem eventually_sub_le (sharp : V.IsSharp) (z : V.Finite Z) (a : Nef α) (b : Nef β) (big : 0 < β ⬝ β) (one : β ⬝ V.cls Z = 1) (two : β ⬝ α = 2)
    (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ X Y : Sys Ω, V.Finite X → Y.IsSub V.const (X * Z ^ m) →
      ∀ᶠ q in V.pads (η * m), Y.rank * own V m q Y Λ ≤ α ⬝ V.chern Y / m + (Λ * (β ⬝ V.cls X / m) + ε) * (X * Z ^ m).rank := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (3 * Λ + 6)
  filter_upwards [eventually_le_of_level sharp a b two l d d] with η h
  filter_upwards [h, eventually_level sharp z b big one d, eventually_gt_atTop 0] with m h level m0 X Y x sub
  have f := x.mul (z.pow m)
  have := f.over.pos
  rw [chern, dot_smul]
  obtain r | r := Y.rank_nonneg.eq_or_lt'
  · have := b.dot_nonneg (nef_cls X)
    exact .of_forall fun _ => by rw [r, zero_mul, zero_mul]; positivity
  filter_upwards [h Y ((β ⬝ V.cls X / m + 3 * δ) * (X * Z ^ m).rank / Y.rank) (f.of_isSub sub r) fun G g narrow K k => by
    have h := level _ (g.mul x) K (mul_assoc G X _ ▸ k.trans (sub.mul_left g.over.source))
    rw [mul_assoc G, cls_mul g x, dot_add] at h
    rw [Sys.rank_mul G] at h ⊢
    have := g.over.pos
    linear_combination (norm := (apply le_of_eq; field)) h + G.rank * (X * Z ^ m).rank * narrow] with q h
  linear_combination (norm := (apply le_of_eq; field)) Y.rank * h + (X * Z ^ m).rank * small.le + 6 * δ * sub.rank_le

end Count

theorem Variety.eventually_rawHull_le₂ (sharp : V.IsSharp) (z : V.Finite Z) (a : Nef α) (b : Nef β) (big : 0 < V.cls Z ⬝ V.cls Z)
    (unit : β ⬝ β = 1) (one : β ⬝ α = 1) (slope : β ⬝ V.cls Z = c) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ X, V.Finite X → β ⬝ V.cls X ≤ w * m → ∀ᶠ p in V.pads (η * m), letI W := p.1 * X * Z ^ m
      letI bound Y := p.2 * m ^ 2 * (2 * c * (α ⬝ V.chern Y) / m + (Λ * w / c + ε) * W.rank)
      W.raw V.const (p.2 * m ^ 2 * Λ) ≤ bound W ∧
        ∀ Y : Sys Ω, Y.IsSub V.const W → p.2 * m ^ 2 * min (V.cls Z ⬝ V.cls Z) Λ * W.rank ≤ W.size - Y.size + bound Y := by
  have c0 : 0 < c := (Real.sqrt_pos.2 big).trans_le (by simpa [unit, slope] using b.sqrt_mul_le (nef_cls Z))
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 + Λ + Λ / c)
  have count := eventually_sub_le sharp z (a.smul (t := 2 * c) (by positivity)) (b.smul (inv_pos.2 c0).le) (by simp [unit, c0])
    (by simp [slope, c0.ne']) (by simp [one, c0.ne']) l d
  simp only [smul_dot] at count
  filter_upwards [count, eventually_narrow β d, self_mem_nhdsWithin] with η whole narrow (n : 0 < η)
  obtain ⟨θ, part, control, full, (t : 0 < θ)⟩ :=
    (count.and ((eventually_controls V n d).and ((eventually_min_self_intersection_le_own z l d).and self_mem_nhdsWithin))).exists
  filter_upwards [whole, part, control, full, eventually_gt_atTop 0] with m whole part control full m0 X x deg
  replace m0 : (0 : ℝ) < m := by simpa
  have y := x.mul (z.pow m)
  filter_upwards [whole X _ x (.refl y.over.source), control, narrow m m0] with p whole control ⟨f, k, narrow⟩
  replace part := fun Y => part _ Y (f.mul x)
  simp only [mul_assoc p.1, cls_mul f x, dot_add] at part ⊢
  have := (f.mul y).over.pos
  refine ⟨?_, fun Y sub => ?_⟩
  · have := y.over.pos
    rw [own, chern, dot_smul] at whole
    rw [(f.mul y).over.raw_eq_rank_mul_hull, chern, dot_smul, cls_mul f y, dot_add]
    linear_combination (norm := (apply le_of_eq; field)) p.2 * m ^ 2 * (p.1 * (X * Z ^ m)).rank * (whole / (X * Z ^ m).rank + Λ / c / m * deg +
      2 * c / m * a.dot_nonneg (nef_cls p.1) + small.le + (by positivity : 0 ≤ (1 + Λ + Λ / c) * δ))
  have := V.pads_neBot (mul_pos t m0)
  obtain ⟨q, part, control, full⟩ := ((part Y sub).and (control.and full)).exists
  linear_combination (norm := (apply le_of_eq; field)) p.2 * m ^ 2 * (part + rank_mul_own_sub_le control m0 f.over k y.over sub l +
    (p.1 * (X * Z ^ m)).rank * (full X x + Λ / c / m * deg + Λ / c * narrow + small.le))

end SteinbergRankThree.Hodge
