import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.PackingKernel
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.Relations

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Hulls

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {P : Packing} {X N D W B : ℕ → Sys Ω} {L Z : ℕ → List V.points.Pt → Sys Ω}
  {p : ℕ → Sys Ω × ℝ} {c u v δ ε θ Λ : ℝ}

theorem cut_mono {m} {W X S : Sys Ω} (h : Hodge.IsCut V.const δ m W X S) (l : δ ≤ ε) : Hodge.IsCut V.const ε m W X S :=
  have ⟨T, N, A, C, d, o, x, w, c, s, e⟩ := h
  ⟨T, N, A, C, d, o, x, w, c, s, fun i => (e i).trans (mul_le_mul_of_nonneg_right l (mul_nonneg X.rank_nonneg (pow_nonneg W.rank_nonneg _)))⟩

theorem cut_rank_le {W X S : Sys Ω} (h : Hodge.IsCut V.const δ 1 W X S) : S.rank ≤ X.rank * (W.size - W.rank + δ * W.rank) := by
  obtain ⟨T, N, A, N', A', C, n, a, n', a', rfl, rfl, c, l, rfl, e⟩ := isCut_one.1 h
  have := excess_kernel_inf_sup (S := Tᶜ) (M := N) (B := A) n' a' (Class.bot _) (by simpa) (by simpa)
  rw [bot_sup_eq, inf_comm N', sup_comm, excess_bot₂] at this
  grw [Sys.rank_sys, excess_le_add_inf₂ C A (A ⊔ A'), e, l, this]
  simp only [Sys.rank_sys, Sys.size_sys, excess_eq_rank_sub_rank_inf₂ N']
  linarith

def Serre (𝓕 : Family V) (N : ℕ → Sys Ω) : Prop := ∀ W B, 𝓕.IsPencil W N → 𝓕.Rational B → (∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Spans V.const ε (B n) (W n) (N n)) →
  ∃ O S, 𝓕.Null O ∧ 𝓕.IsCut 1 W (O * N * B) S 1

theorem frequently_trans (R : Family V → (ℕ → ℕ) → Prop) (h : ∃ᶠ k in 𝓕.slow, ∃ᶠ k' in 𝓕.slow, R ((𝓕.scale k).scale k') (k * k')) :
    ∃ᶠ k in 𝓕.slow, R (𝓕.scale k) k :=
  frequently_slow_of_mul ((h.and_eventually slow_pos).mono fun _ ⟨h, p⟩ => (h.and_eventually slow_pos).mono fun _ ⟨h, q⟩ => 𝓕.scale_scale p q ▸ h)

variable [Complete Ω]

theorem slow_line (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, (∀ j, (𝓕.scale k).Pure ((fun n => X n ^ k n) ^ j)) ∧ (𝓕.scale k).vol (fun n => X n ^ k n) = 𝓕.vol X := by
  filter_upwards [eventually_countable_forall.2 fun j => (x.pow j).slow_pure, x.slow_pure] with k h v
  exact ⟨fun j => by simpa only [Pi.pow_def, pow_right_comm _ j] using (h j).1, v.2⟩

theorem eventually_raw_pad_mul_le (b : 𝓕.IsBase p) (s : 𝓕.Late p X) (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : 𝓕.hull X Λ < c) : ∀ᶠ n in 𝓕.𝒰,
    ((p n).1 * X n).raw V.const ((p n).2 * 𝓕.unit n ^ 2 * Λ) ≤ c * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * X n).rank := by
  have o : 𝓕.Over fun n => (p n).1 * X n := b.over.mul x
  filter_upwards [(tendsto_hullIn o b.pos l).eventually_le_const ((s.hull_eq l).trans_lt h), o, b.pos] with n h o z
  have := 𝓕.unit_pos n
  rw [div_le_iff₀ (by positivity)] at h
  rw [o.raw_eq_rank_mul_hull]
  linarith [mul_le_mul_of_nonneg_right h o.pos.le]

theorem eventually_few_of_hull_le (b : 𝓕.IsBase p) (s : 𝓕.Late p X) (x : 𝓕.Over X) (l : 0 < Λ) (h : 𝓕.hull X (2 * Λ) ≤ 𝓕.hull X Λ) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, MinimisersAreRelations V ((p n).2 * 𝓕.unit n ^ 2 * (2 * Λ)) ε ((p n).1 * X n) := by
  have o : 𝓕.Over fun n => (p n).1 * X n := b.over.mul x
  have t := (tendsto_hullIn (Λ := 2 * Λ) o b.pos (by positivity)).sub (tendsto_hullIn o b.pos l.le)
  rw [s.hull_eq l.le, s.hull_eq (by positivity)] at t
  filter_upwards [t.eventually_le_const ((sub_nonpos.2 h).trans_lt (mul_pos e l)), o, b.pos] with n h o z N A R q m
  have κ := mul_pos z (𝓕.sq_unit_pos n)
  have t := m.tangent (mul_pos κ l).le
  have := o.pos
  simp only [← Sys.raw_sys_eq_unnormalisedHull, q, o.raw_eq_rank_mul_hull] at t
  generalize (p n).2 * 𝓕.unit n ^ 2 = c at *
  linear_combination (norm := (apply le_of_eq; field)) (t / c + ((p n).1 * X n).rank * h) / Λ

namespace Packing.Thin
variable {t : ℚ} (h : P.Thin 𝓕)
include h

theorem square (t0 : 0 < t) (x : 𝓕.Rational X) (pure : ∀ j : ℕ, ∀ Λ ≥ 0, 𝓕.hull (X ^ j) Λ = min (j ^ 2 * v) Λ) (u0 : 0 ≤ u) (lt : u < v)
    (i : P.IsIdeal 𝓕 t X L) (i' : P.IsIdeal 𝓕 ↑(2 * t) X Z) (one : ∀ᶠ E in P.generic 𝓕, u ≤ 𝓕.hull (fun n => L n (E n)) u)
    (two : ∀ᶠ E in P.generic 𝓕, 4 * u ≤ 𝓕.hull (fun n => L n (E n) * L n (E n)) (4 * u)) (e : 0 < ε) :
    ∀ᶠ p in bases 𝓕, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n, ((p n).1 * X n * X n).raw V.const ((p n).2 * 𝓕.unit n ^ 2 * (2 * (4 * v))) ≤
      ((p n).1 * L n E * X n).raw V.const ((p n).2 * 𝓕.unit n ^ 2 * (2 * (4 * v))) +
        (5 * (v - u) - 4 * t ^ 2 + 7 * ε) * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * X n * X n).rank := by
  have v0 := u0.trans_lt lt
  have l : 0 ≤ 2 * (4 * v) := by positivity
  obtain ⟨G, g⟩ : ∃ G : ℕ → Sys Ω, ∀ᶠ n in 𝓕.𝒰, (G n).IsSub V.const (X n) ∧ (G n).size = (X n).rank ∧ (G n).rank = (X n).rank := by
    apply Eventually.choice (r := fun n (G : Sys Ω) => G.IsSub V.const (X n) ∧ G.size = (X n).rank ∧ G.rank = (X n).rank)
    filter_upwards [x.over] with n o
    obtain ⟨C, c, l, -, r⟩ := exists_trivial o.1 o.2 Set.countable_empty (by simp) (by simp)
    exact ⟨sys C (X n).kernel, by simpa using Sys.isSub_sys c l (X n).kernel, by rwa [Sys.size_sys, Sys.rank_sys]⟩
  have r : 𝓕.Rational G := HasShare.rational ⟨g.mono fun _ => And.left, tendsto_const_nhds.congr' (by
    filter_upwards [g, x.over] with n g o using by rw [g.2.2, div_self o.pos.ne'])⟩ x one_pos
  have add (n) : P.order 𝓕 ↑(2 * t) n = P.order 𝓕 t n + P.order 𝓕 t n := by simp only [order]; push_cast; ring
  filter_upwards [bases_isBase 𝓕, eventually_bases_dominate (x.over.pow 1), eventually_bases_dominate (x.over.pow 2), i.le_rawHull_packing_kernel u0 (show _ ≤ 2 * (4 * v) by linarith) e one,
    (i.mul i).le_rawHull_packing_kernel (by positivity) (show _ ≤ 2 * (4 * v) by linarith) e two, h.eventually_codimAtPointsGeCost (by positivity) (x.mul r) (i'.mul_right r.over)]
    with p b s s' one two costs
  obtain ⟨δ, d, costs⟩ := costs (4 * t ^ 2 - ε) (by push_cast; linarith)
  obtain ⟨τ, τ0, τ1, τ2⟩ : ∃ τ > 0, τ ≤ δ / 3 ∧ τ ≤ ε / (2 * (4 * v)) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  rw [le_div_iff₀ (by positivity)] at τ2
  filter_upwards [one, two, costs, g, b.pos, (i.mul_left b.over).vanishes τ τ0, i.vanishes τ τ0,
    eventually_raw_pad_mul_le (c := v + ε) b s (x.over.pow 1) l (by grw [pure _ _ l, min_le_left]; simpa),
    eventually_raw_pad_mul_le (c := 4 * v + ε) b s' (x.over.pow 2) l (by grw [pure _ _ l, min_le_left]; push_cast; linarith),
    eventually_few_of_hull_le (Λ := 4 * v) b s' (x.over.pow 2) (by positivity) (by rw [pure _ _ l, pure _ _ (by positivity)]; norm_num) τ0]
    with n one two costs g z w w' one' two' few
  have κ := mul_pos z (𝓕.sq_unit_pos n)
  generalize (p n).2 * 𝓕.unit n ^ 2 = c at *
  simp only [pow_one, pow_two X, Pi.mul_apply, ← mul_assoc (p n).1, add] at two costs w one' two' few
  have := (X n).rank_nonneg
  have := (p n).1.rank_nonneg
  filter_upwards [one, two, w.square w' g.1 (by positivity) few costs (by
    simp only [Sys.rank_mul, g.2.2]; linear_combination 3 * (p n).1.rank * (X n).rank ^ 2 * τ1)] with E one two sq
  simp only [Sys.rank_mul, g.2] at one two one' two' sq ⊢
  linear_combination sq + two + two' + (X n).rank * (one + one') + 2 * c * (p n).1.rank * (X n).rank ^ 2 * τ2

theorem exists_cut (t0 : 0 < t) (pen : 𝓕.IsPencil W N) (r : 𝓕.Rational B) (spans : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Spans V.const ε (B n) (W n) (N n))
    (pure : ∀ j, 𝓕.Pure (N ^ j)) (d : 𝓕.Null D) (θ0 : 0 < θ) (u0 : 0 ≤ u) (eq : 𝓕.vol N - u = (1 + θ) * t ^ 2)
    (i : P.IsIdeal 𝓕 t (D * N) L) (i' : P.IsIdeal 𝓕 ↑(2 * t) (D * N) Z) (one : ∀ᶠ E in P.generic 𝓕, u ≤ 𝓕.hull (fun n => L n (E n)) u)
    (two : ∀ᶠ E in P.generic 𝓕, 4 * u ≤ 𝓕.hull (fun n => L n (E n) * L n (E n)) (4 * u)) : ∃ O, 𝓕.Null O ∧ ∀ᶠ n in 𝓕.𝒰,
      ∃ S, Hodge.IsCut V.const θ 1 (W n) (O n * N n * B n) S ∧ (1 - 17 * θ) * ((O n * N n * B n).rank * (W n).rank) ≤ S.rank := by
  have lt : u < 𝓕.vol N := sub_pos.1 (by rw [eq]; positivity)
  have v0 := u0.trans_lt lt
  have x := d.rational.mul pen.right
  replace pure (j : ℕ) (Λ) (l : Λ ≥ 0) : 𝓕.hull ((D * N) ^ j) Λ = min (j ^ 2 * 𝓕.vol N) Λ := by
    rw [mul_pow, (d.pow j).mul_hull (pen.right.over.pow j) l, (pure j).hull_eq l, vol_pow pen.right]
  obtain ⟨e, -, z, spans⟩ := exists_slow_pos spans
  obtain ⟨T, double⟩ := ((spans.and (r.over.and (pen.right.over.and (pen.sub.and pen.rank)))).mono fun _ h =>
    exists_double h.1 h.2.1 h.2.2.1.source h.2.2.2.1.source h.2.2.2.2).choice
  have q : ∀ᶠ n in 𝓕.𝒰, (sys (W n).source ⊥).Over V.const V.const := by
    filter_upwards [pen.sub, pen.rank, pen.right.over] with n s r o
    exact Sys.over_sys.2 ⟨s.source, Class.bot _, (r ▸ o.pos).trans_le (excess_mono₃ le_rfl bot_le)⟩
  have rT : 𝓕.Rational T := HasShare.rational ⟨double.mono fun _ => And.left, tendsto_const_nhds.congr' (by
    filter_upwards [double, q, r.over] with n g q o
    exact ((div_eq_one_iff_eq (q.top.mul o.top).pos.ne').2 (by simp [g.2.1, Sys.size])).symm)⟩ ((null_const q).rational.mul r) one_pos
  have y := x.mul (d.rational.mul rT)
  obtain ⟨p, b, s, sq, cheap, costs⟩ := ((bases_isBase 𝓕).and ((eventually_bases_dominate (x.over.pow 2)).and
    ((h.square (ε := θ * t ^ 2) t0 x pure u0 lt i i' one two (by positivity)).and
      ((h.eventually_subsystemCodimAtPointsLe t0 y).and (h.eventually_codimAtPointsGeCost t0 y (i.mul_right (d.over.mul rT.over))))))).exists
  obtain ⟨δ, δ0, costs⟩ := costs (t ^ 2 - θ * t ^ 2) (sub_lt_self _ (by positivity))
  obtain ⟨τ, τ0, τ1⟩ : ∃ τ > 0, τ ≤ min (δ / 2) (min (θ / 2) (θ * t ^ 2 / (2 * (4 * 𝓕.vol N)))) := ⟨_, by positivity, le_rfl⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (c := 2 * _) (by positivity)] at τ1
  refine ⟨_, b.null.mul (d.mul d), ?_⟩
  filter_upwards [double, sq, cheap τ τ0, costs, b.pos, pen.size, z.eventually_le_const τ0, ((i.mul_left b.over).mul_right d.over).vanishes τ τ0,
    eventually_few_of_hull_le (Λ := 4 * 𝓕.vol N) b s (x.over.pow 2) (by positivity) (by rw [pure _ _ (by positivity), pure _ _ (by positivity)]; norm_num) τ0]
    with n ⟨_, rank, double⟩ sq ⟨ε, small, cheap⟩ costs p0 size z v few
  have κ := mul_pos p0 (𝓕.sq_unit_pos n)
  generalize (p n).2 * 𝓕.unit n ^ 2 = c at *
  simp only [pow_two (D * N), Pi.mul_apply, ← mul_assoc (G := Sys Ω), eq] at sq cheap costs v few
  obtain ⟨S, cut, share⟩ := double v (by positivity) few cheap costs (by linarith) sq
  rw [show ((fun n => (p n).1) * (D * D)) n * N n = (p n).1 * D n * N n * D n by simp only [Pi.mul_apply]; ac_rfl]
  refine ⟨S, cut_mono cut (by linarith), ?_⟩
  generalize (p n).1 * D n * N n * D n = G at share ⊢
  have := G.rank_nonneg; have := (B n).rank_nonneg; have := (W n).rank_nonneg
  simp only [Sys.rank_mul, rank, size] at share ⊢
  linear_combination (norm := (apply le_of_eq; field)) share / (t ^ 2 * c) + G.rank * (B n).rank * (W n).rank * (2 * small + 2 * τ1.2.1 + θ0.le + τ1.2.2 / t ^ 2)

theorem slow_serre (pure : ∀ j, 𝓕.Pure (N ^ j)) (ker : ∀ j : ℕ+, ∃ t : ℚ, 0 < t ∧ 256 * (t : ℝ) ^ 2 ≤ 𝓕.vol N ∧ ∃ D K, 𝓕.Null D ∧
    P.IsIdeal 𝓕 t (D * N) K ∧ ∀ᶠ E in P.generic 𝓕, 𝓕.vol N - (1 + (j : ℝ)⁻¹) * t ^ 2 ≤ 𝓕.vol fun n => K n (E n)) :
    ∀ᶠ k in 𝓕.slow, Serre (𝓕.scale k) fun n => N n ^ k n := by
  have x : 𝓕.Rational N := by simpa using (pure 1).rational
  have (j : ℕ+) : ∀ᶠ k in 𝓕.slow, ∀ W B, (𝓕.scale k).IsPencil W (fun n => N n ^ k n) → (𝓕.scale k).Rational B →
      (∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Spans V.const ε (B n) (W n) (N n ^ k n)) → ∃ O, (𝓕.scale k).Null O ∧ ∀ᶠ n in 𝓕.𝒰,
        ∃ S, Hodge.IsCut V.const (j : ℝ)⁻¹ 1 (W n) (O n * N n ^ k n * B n) S ∧
          (1 - 17 * (j : ℝ)⁻¹) * ((O n * N n ^ k n * B n).rank * (W n).rank) ≤ S.rank := by
    obtain ⟨t, t0, small, D, K, d, i, v⟩ := ker j
    have u0 : 0 ≤ 𝓕.vol N - (1 + (j : ℝ)⁻¹) * t ^ 2 := by grw [Nat.cast_inv_le_one]; linarith [sq_nonneg (t : ℝ)]
    have r := i.rational (d.rational.mul x)
    have two := slow_le_hull_generic (K := fun n E => K n E * K n E) (r.mono fun _ r => r.mul r) (mul_nonneg zero_le_four u0)
      ((v.and r).mono fun E ⟨v, r⟩ => le_of_le_of_eq (by push_cast; linarith) ((vol_pow r 2).symm.trans (congrArg _ (pow_two _)))).frequently
    filter_upwards [h.slow, slow_line x, d.slow, i.slow, h.slow_ideal (t := 2 * t) (by positivity) pure one_pos le_rfl (by push_cast; linarith),
      slow_le_hull_generic r u0 v.frequently, two] with k h ⟨pure, v⟩ d i ⟨D', Z, d', i', _⟩ one two W B pen r spans
    replace d := d.scale k
    have a := i.mul_left d'.over
    have b := i'.mul_left d.over
    simp only [Pi.mul_apply, mul_pow] at a two
    rw [← Pi.mul_def, ← mul_assoc] at a
    rw [mul_left_comm, ← mul_assoc] at b
    have o := i.hasShare.mono fun _ s => s.over i.over one_pos
    refine h.exists_cut t0 pen r spans pure (d'.mul d) (by positivity) u0 (by rw [v, sub_sub_cancel]) a b ?_ ?_
    · filter_upwards [one, o] with E h o using h.trans (d'.mul_hull o u0).ge
    · filter_upwards [two, o] with E h o
      simp only [mul_mul_mul_comm (D' _)]
      exact h.trans ((d'.mul d').mul_hull (o.mul o) (by positivity)).ge
  filter_upwards [eventually_countable_forall.2 this] with k h W B pen r spans
  choose O d c using fun j : ℕ => h j.succPNat W B pen r spans
  obtain ⟨j, d, t, c⟩ := ((Family.Null.diagonal (.of_forall d)).and (slow_tendsto.and (slow_of_eventually (.of_forall c)))).exists
  obtain ⟨S, c⟩ := c.choice
  have g := (d.rational.mul pen.right).mul r
  replace t : Tendsto (fun n => ((j n).succPNat : ℝ)⁻¹) 𝓕.𝒰 (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp t)
  have pos : ∀ᶠ n in 𝓕.𝒰, 0 < (O (j n) n * N n ^ k n * B n).rank * (W n).rank := by
    filter_upwards [g.over, pen.rank, pen.right.over] with n g r o using mul_pos g.pos (r ▸ o.pos)
  refine ⟨_, S, d, fun δ p => (c.and (t.eventually_le_const p)).mono fun _ h => cut_mono h.1.1 h.2, ?_⟩
  simp only [pow_one, Pi.mul_apply]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => 1 - 17 * ((j n).succPNat : ℝ)⁻¹) (h := fun n => 1 + ((j n).succPNat : ℝ)⁻¹)
    (by simpa using (t.const_mul 17).const_sub 1) (by simpa using t.const_add 1) ?_ ?_ <;> filter_upwards [c, pos, pen.size] with n c p s
  exacts [(le_div_iff₀ p).2 c.2, (div_le_iff₀ p).2 ((cut_rank_le c.1).trans (by rw [s]; linarith))]

end Packing.Thin

theorem exists_thickness (p : 0 < c) : ∃ t : ℚ, 0 < t ∧ c / 2 ≤ (t : ℝ) ^ 2 ∧ (t : ℝ) ^ 2 ≤ c :=
  (exists_rat_pow_btwn two_ne_zero (half_lt_self p) p).imp fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

theorem serre_of_spans (x : 𝓕.Rational X) (v : 0 < 𝓕.vol X) : ∃ᶠ k in 𝓕.slow, Serre (𝓕.scale k) fun n => X n ^ k n := by
  refine frequently_trans (fun 𝓕 k => Serre 𝓕 fun n => X n ^ k n) (Eventually.frequently ?_)
  simp only [Pi.mul_apply, pow_mul]
  wlog pure : ∀ j, 𝓕.Pure (X ^ j) generalizing 𝓕 X
  · filter_upwards [slow_line x, x.up] with k ⟨pure, e⟩ x
    refine frequently_trans (𝓕 := 𝓕.scale k) (fun 𝓕 k' => Serre 𝓕 fun n => (X n ^ k n) ^ k' n) ?_
    simpa only [Pi.mul_apply, pow_mul] using (this x (e ▸ v) pure).frequently
  obtain ⟨P, h⟩ := Packing.exists_thin 𝓕
  choose t t0 _ small using fun j : ℕ+ => exists_thickness (c := (j : ℝ)⁻¹ ^ 2 * 𝓕.vol X / 256) (by positivity)
  filter_upwards [h.slow, slow_line x, x.slow_pure, eventually_countable_forall.2 fun j => h.slow_ideal (θ := (j : ℚ)⁻¹) (t0 j) pure (by positivity)
    (Nat.cast_inv_le_one _) (by push_cast; linarith [small j, sq_nonneg (t j : ℝ)])] with k h ⟨pure, e⟩ ⟨one, _⟩ words
  refine (h.slow_serre pure fun j => ⟨t j, t0 j, by grw [e, small, Nat.cast_inv_le_one]; linarith, ?_⟩).frequently
  obtain ⟨D, Z, d, i, z⟩ := words j
  obtain ⟨p, b, Q, K, q, i, -, w⟩ := ((bases_isBase _).and (h.exists_kernel (t0 j) (d.rational.mul one.rational) i)).exists
  refine ⟨_, K, (b.null.mul d).mul (null_const (q.mono fun _ h => h.over)), by convert i using 2; simp only [Pi.mul_apply]; ac_rfl, ?_⟩
  filter_upwards [w, z] with E w z
  have θ0 : 0 < (j : ℝ)⁻¹ := by positivity
  have θ1 := sub_nonneg.2 (Nat.cast_inv_le_one (α := ℝ) j)
  grw [e, ← w _ ⟨θ1, by linarith⟩ _ v (by rw [d.mul_hull one.rational.over v.le, one.hull_eq v.le, e, min_self]) (by simpa using z)]
  rw [sub_le_sub_iff_left, div_le_iff₀ (by positivity)]
  linear_combination (j : ℝ)⁻¹ * t j ^ 2 * θ1

theorem serre (x : 𝓕.Rational X) (v : 0 < 𝓕.vol X) : ∃ᶠ k in 𝓕.slow,
    ∀ W, (𝓕.scale k).IsPencil W (fun n => X n ^ k n) → ∃ G S, (𝓕.scale k).Rational G ∧ (𝓕.scale k).IsCut 1 W G S 1 :=
  (serre_of_spans x v).mono fun _ h W w =>
    let ⟨_, B, _, _, _, _, b, s⟩ := w.spans; let ⟨_, S, o, c⟩ := h W B w b s; ⟨_, S, (o.rational.mul w.right).mul b, c⟩

end SteinbergRankThree.Hodge.Form
