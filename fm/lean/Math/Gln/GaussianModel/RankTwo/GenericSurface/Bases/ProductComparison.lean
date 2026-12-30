import Gln.GaussianModel.RankTwo.GenericSurface.Bases.PresurfaceIsGeneric

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Real Filter Topology Member Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C : ℕ} {X T V M : Sys Ω} {κ κ' ε η θ P q u v Λ : ℝ}

def Below (k : SubField Ω) (ε : ℝ) (p p' : Sys Ω × ℝ) : Prop := ∀ N : Sys Ω, N.Over k ⊤ → ∀ Λ ≥ 0, padHull k p N Λ ≤ padHull k p' N Λ + ε * Λ

variable [Complete Ω]

theorem below (r : k.Rich) (t : T.Over k F) (o : V.Over k F) (m : M.Over k F) (e0 : 0 < ε) (e1 : ε ≤ 1) (p : 1 ≤ P) (η0 : 0 ≤ η) (small : 3 * P * η ≤ (ε / 9) ^ 6)
    (k0 : 0 < κ) (k1 : 0 < κ') (u0 : 0 < u) (v0 : 0 < v) (full : Near k T (κ * u) η) (hi : Near k (T * M) (κ * v) η)
    (few : ∀ Λ ≥ 0, (V * T).hull k Λ ≤ κ' * u + η * Λ) (lo : (1 - η) * (κ' * v) ≤ (V * M).hull k (P * (κ' * v))) : Below k ε (V, κ') (T, κ) := by
  obtain ⟨ε, rfl⟩ : ∃ e, ε = 9 * e := ⟨ε / 9, by ring⟩
  replace e0 : 0 < ε := by linarith
  have l {a b : ℕ} (l : a ≤ b) : ε ^ b ≤ ε ^ a := pow_le_pow_of_le_one e0.le (by linarith) l
  have pη := le_mul_of_one_le_left η0 p
  have η2 : η ≤ ε ^ 2 := by linarith [@l 2 6 (by simp)]
  have e (x) : κ' / κ * (κ * x) = κ' * x := by field
  obtain ⟨X, ζ, x, z, large, tame⟩ := Petridis.exists_large_tame (L := 2 * P / ε ^ 4) r t.top o.top m.top e0 (by linarith) (div_pos k1 k0) (mul_pos k0 u0)
    (mul_pos k0 v0) p (le_of_eq (by field)) (by grw [← full.ge (by positivity) le_rfl, η2])
    (by grw [e, mul_comm T, few _ (by positivity)]
        have : η * (2 * P / ε ^ 4) ≤ ε ^ 2 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
        linear_combination κ' * u * this)
    (by grw [e, mul_comm M, ← lo, η2])
    (by grw [hi.le (by positivity), ← hi.ge (by positivity) le_rfl]; linear_combination κ * v * (small + pη + @l 4 6 (by simp)))
  intro N n Λ l
  have tn := t.top.mul n
  obtain ⟨K, s, cost, -⟩ := Sys.exists_minimiser (Λ := Λ * κ) tn.1 (by positivity)
  have key := tame.hull_le (Λ := Λ * κ') r x t.top o.top (by positivity) (by positivity) large n s (by positivity)
  have b := tn.hull_le (Λ := Λ * κ) (by positivity)
  have c := div_nonneg K.rank_nonneg tn.pos.le
  replace cost : ((T * N).size - K.size) / (T * N).rank = (T * N).hull k (Λ * κ) - Λ * κ * (K.rank / (T * N).rank) := by rw [Sys.hull_eq_div, cost]; ring
  grw [cost, mul_comm N, Sys.hull_le (Sys.source_mem_mul s.source o.1) (by positivity)] at key
  rw [padHull, padHull, div_le_iff₀ k1]
  linear_combination key + Λ * κ' * (z + ε * c) + ε * (κ' / κ) * b + ε * e Λ - (1 + ε) * e (Λ * (K.rank / (T * N).rank))

namespace Chain
variable (L : Chain k F X q) {good s : Finset ℕ}

theorem sum_good {f : ℕ → ℝ} (g : good ⊆ L.all) (w : 1 - η ≤ ∑ l ∈ good, L.w l) (sub : s ⊆ L.all) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (a : ∀ l ∈ s, l ∈ good → f l ≤ u) (b : ∀ l ∈ s, f l ≤ v) : ∑ l ∈ s, L.w l * f l ≤ u + η * v := by
  grw [L.mean_le (g := fun l => u + v - if l ∈ good then v else 0) (by grind),
    sum_le_sum_of_subset_of_nonneg sub fun l _ _ => mul_nonneg (L.w_nonneg l) (by grind)]
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_mem, inter_eq_right.2 g, ← sum_mul, L.sum_all]
  linear_combination v * w

theorem sum_near (g : good ⊆ L.all) (w : 1 - η ≤ ∑ l ∈ good, L.w l) (sub : s ⊆ L.all) (m : M.Over k F) (k0 : 0 ≤ κ) (e : 0 ≤ ε) (z : 0 ≤ Λ)
    (n : ∀ l ∈ good, Near k (L.piece l * M) (q ^ l * κ) ε) :
    |∑ l ∈ s, L.w l * (L.piece l * M).hull k Λ - ∑ l ∈ s, L.w l * min (q ^ l * κ) Λ| ≤ ε * Λ + η * Λ := by
  grw [← sum_sub_distrib, abs_sum_le_sum_abs]
  simp only [← mul_sub, abs_mul, abs_of_nonneg (L.w_nonneg _)]
  have := L.pos
  exact L.sum_good g w sub (by positivity) z (fun l _ a => n l a Λ z) fun l _ =>
    abs_sub_le_of_nonneg_of_le (Sys.hull_nonneg z) (Sys.hull_le (Sys.source_mem_mul (L.slice_in ..).1 m.1) z) (by positivity) (min_le_right ..)

theorem split {m : ℕ} (o : M.Over k F) (t0 : 0 < θ) (t1 : θ ≤ 1) (z : 0 ≤ Λ) (le : m ≤ L.n + 1)
    (e : ent k (X * M) ≤ ∑ l ∈ L.all, L.w l * ent k (L.piece l * M) + 5 * θ ^ 2) :
    (∑ l ∈ range m, L.w l) * (L.slice 0 m * M).hull k Λ ≤ ∑ l ∈ range m, L.w l * (L.piece l * M).hull k Λ + 11 * θ * Λ := by
  have x := L.over.mul o
  have key : (X * M).hull k Λ ≤ ∑ l ∈ L.all, L.w l * (L.piece l * M).hull k Λ + 11 * θ * Λ := by
    obtain l | l := le_total Λ 1
    · grw [← L.mean_le fun _ _ p => (((L.over_piece p).mul o).hull_of_le_one z l).ge, x.hull_le z, ← sum_mul]; simp; positivity
    have p (l) := profile (Sys.source_mem_mul (L.slice_in l (l + 1)).1 o.1)
    have g := area_gap (Λ' := (1 + θ) * Λ) (profile x.1) (L.profile_sum le_rfl p)
      (fun u l => by simpa using L.sum_hull o (zero_le_one.trans l) (Nat.zero_le (L.n + 1))) l (by nlinarith)
    have b := L.mean_le (s := L.all) fun _ _ p => ((L.over_piece p).mul o).hull_le_add (Λ' := (1 + θ) * Λ) z (by nlinarith)
    simp only [ent, mean, mul_sub, sum_sub_distrib, mul_one, L.sum_all] at e
    simp only [mul_add, sum_add_distrib, ← sum_mul, L.sum_all] at b
    rw [area_sum _ _ p, show Λ⁻¹ - ((1 + θ) * Λ)⁻¹ = θ / ((1 + θ) * Λ) by field, ← mul_div_assoc, div_le_iff₀ (by positivity)] at g
    exact le_of_mul_le_mul_left (by linear_combination g + θ * b + (1 + θ) * Λ * e + 5 * θ ^ 2 * Λ * t1) t0
  have a := L.sum_hull o z le
  have b := Sys.hull_mul_add_quot (L.step_mem m) L.over.1 o z (L.step_zero ▸ L.step_anti m.zero_le) X.kernel
  rw [← sum_range_add_sum_Ico _ le] at key
  rw [L.sum_w le] at a
  nth_rw 1 [range_eq_Ico, L.sum_w m.zero_le]
  replace b := (div_le_iff₀' L.over.pos).2 b
  simp only [slice, L.step_zero, L.step_last, sup_bot_eq, Sys.rank_sys, Sys.sys_source] at key a b ⊢
  linear_combination key + a + b

end Chain

namespace Spanning
variable (A : Spanning h C)

structure Between (ε η P q d a : ℝ) (p : Sys Ω × ℝ) where
  (s s' : Multiset Member)
  L : Layers k F (A.prod s) q
  good : Finset ℕ
  sub : good ⊆ L.all
  most : 1 - ε ≤ ∑ l ∈ good, L.w l
  weight : weight (s + s') ≤ a
  deviation : ∑ l ∈ L.all, L.w l * |log (q ^ l) - ent k (A.prod s)| ≤ 2 * C + 10
  deg_le (i) : d + deg h (A.prod s') i ≤ a
  list : Set (Sys Ω)
  finite : list.Finite
  pad : ∀ l ∈ good, A.Pad (L.piece l) (q ^ l / d ^ 2) (fun _ => d) 0 η list
  lower {O κ} : A.Pad O κ (fun _ => d) 0 η list → ∀ᶠ p' in A.late fun _ => d, Below k ε p' (O * A.prod s', κ)
  upper {O κ} : A.Pad O κ (fun _ => d) 0 η list → Below k ε (O * A.prod s', κ) p
  mean : ∀ m ≤ L.n + 1, q ^ m ≤ P * ∑ l ∈ range m, L.w l * q ^ l →
    Below k ε (L.slice 0 m * A.prod s', (∑ l ∈ range m, L.w l * q ^ l) / (∑ l ∈ range m, L.w l) / d ^ 2) p

theorem eventually_nonempty_between {d a : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) (p1 : 1 ≤ P) (t0 : 0 < θ) (te : θ ≤ ε) (small : 3 * P * (27 * θ * P) ≤ (ε / 9) ^ 6)
    (q1 : 1 < q) (lq : log q ≤ (θ ^ 2 / 16) ^ 3) (d0 : 0 < d) (da : 3 * d + 36 * d / θ ^ 2 ≤ θ ^ 2 * a)
    (wa : (300 / θ ^ 2) ^ 3 * d + 4 * (1 + 36 / (θ / 6)) * (36 * d / θ ^ 2 + d) ≤ a) : ∀ᶠ p in A.late fun _ => a, Nonempty (A.Between ε (θ ^ 2) P q d a p) := by
  have t1 := te.trans e1
  have t2 := pow_le_of_le_one t0.le t1 two_ne_zero
  have a0 : 0 < a := wa.trans_lt' (by positivity)
  have ta := mul_le_of_le_one_left a0.le (t2.trans t1)
  have D0 : 0 < 36 * d / θ ^ 2 := by positivity
  have dD : (θ / 6) ^ 2 * (36 * d / θ ^ 2) = d := by field
  generalize 36 * d / θ ^ 2 = D at *
  obtain ⟨s', fine, dv, tv⟩ := A.exists_pair (x := θ / 6) (by positivity) (by linarith) D0
  replace dv (i) : halfWeightedDegree s' i ≤ D + d := by linarith [dv i]
  have sb : A.Suits (A.prod s') (fun _ => D) d θ ((θ / 6) ^ 4) := ⟨A.alg _, t0, t1, by positivity, ⟨_, _, dD ▸ fine, by positivity, by field_simp; norm_num⟩,
    fun i => (A.deg_prod _ i).trans (dv i)⟩
  obtain ⟨E, E0, aE⟩ : ∃ E > 0, θ ^ 2 * E = 4 * a := ⟨4 * a / θ ^ 2, by positivity, by field⟩
  obtain ⟨M, δ, -, sm⟩ := A.exists_suits (fun _ => E0) d0 t0 t1 t0
  generalize M 0 * M 1 = M at sm
  have η : 15 * θ ≤ 27 * θ * P := by nlinarith only [t0, p1]
  have lm {b} (lo : d ≤ b) (hi : b ≤ a) : ∀ᶠ p in A.late fun _ => b, Near k (p.1 * M) (p.2 * (E * E)) (27 * θ * P) :=
    (A.eventually_isApproximatePadding (fun _ => d0.trans_le lo) (lt_min sm.δ0 (pow_pos t0 2)) (Set.finite_singleton M)).mono fun p ⟨_, ⟨c, P, l⟩, _⟩ =>
      (P.near_one sm (by simp) (by simp) (fun i => lo.trans (l i).1) rfl fun i => by linarith [(l i).2.1]).mono η
  filter_upwards [A.eventually_alg_and_pos fun _ => a0, A.eventually_exists_suits (fun _ => a0) d0 t0 t1, lm (by linarith) le_rfl,
    A.eventually_isApproximatePadding (ε := 27 * θ * P) (fun _ => a0) (by positivity) Set.finite_empty] with ⟨T, κ⟩ ⟨_, k0⟩ ⟨_, st⟩ tm ⟨_, _, tn⟩
  dsimp only at k0 st tm tn
  rw [Fin.prod_univ_two] at tn
  obtain ⟨t, fin, tb, tt, tM⟩ : ∃ t : Set _, t.Finite ∧ A.prod s' ∈ t ∧ T * A.prod s' ∈ t ∧ M * A.prod s' ∈ t := ⟨{A.prod s', T * A.prod s', M * A.prod s'}, by simp⟩
  obtain ⟨s, w, pow, ab, H⟩ := A.exists_layers (pow_pos t0 2) (t2.trans t1) d0 fin
  obtain ⟨L⟩ := nonempty_layers (A.alg s).1 (h 0).le q1
  obtain ⟨good, sub, most, H⟩ := H q lq L
  replace lq : log q ≤ θ ^ 2 / 16 := lq.trans (pow_le_of_le_one (by positivity) (by linarith) three_ne_zero)
  have nt {O κ} (o : A.Pad O κ (fun _ => d) 0 (θ ^ 2) t) := o.near st st.δ0.le le_rfl (fun _ => le_rfl) sb.alg tt fun i => by linarith [sb.deg_le i]
  have nm {O κ} (o : A.Pad O κ (fun _ => d) 0 (θ ^ 2) t) := o.near sm sm.δ0.le le_rfl (fun _ => le_rfl) sb.alg tM fun i => by linarith [sb.deg_le i]
  simp only [mul_right_comm _ _ (A.prod s')] at nt nm
  have up {V : Sys Ω} {κ'} (o : V.Over k F) (k1 : 0 < κ') := below A.rich st.alg.1 o sm.alg.1 e0 e1 p1 (by positivity) small k0 k1 (by positivity) (by positivity) tn tm
  refine ⟨s, s', L, good, sub, by linarith, by grw [weight_add, w, tv.weight_le (by positivity) dv, wa], by linarith [L.deviation A.rich pow],
    fun i => by linarith [sb.deg_le i], t, fin, H, fun {O _} o => ?_, fun o => have k1 := o.unit_pos; up (o.alg.mul sb.alg).1 k1 (fun _ => ((nt o).mono η).le)
      (((nm o).mono η).ge (by positivity) (le_mul_of_one_le_left (by positivity) p1)), fun m le big => ?_⟩
  · filter_upwards [lm le_rfl (by linarith), A.eventually_isApproximatePadding (fun _ => d0) (lt_min sb.δ0 (pow_pos t0 2)) (Set.finite_singleton (A.prod s' * O))]
      with p pm ⟨_, ⟨c, Q, b⟩, _⟩
    have k1 := Q.unit_pos
    have n := (Q.near sb (by simp) (by simp) (fun i => (b i).1) o.alg rfl fun i => by linarith [(b i).2.1, o.deg_le i]).mono η
    rw [mul_right_comm, mul_assoc] at n
    exact below A.rich (o.alg.mul sb.alg).1 Q.alg.1 sm.alg.1 e0 e1 p1 (by positivity) small o.unit_pos k1 (by positivity) (by positivity)
      ((o.near_one sb sb.δ0.le le_rfl (fun _ => le_rfl) tb fun _ => by linarith).mono η) ((nm o).mono η) (fun _ => n.le)
      (pm.ge (by positivity) (le_mul_of_one_le_left (by positivity) p1))
  have ql {l} (a : l ∈ range m) := pow_le_pow_right₀ q1.le (mem_range.1 a).le
  have μσ := L.mean_le (s := range m) fun _ a _ => ql a
  have ne {W : Sys Ω} {c : ℝ} (o : W.Over k F) (n : ∀ l ∈ good, Near k (L.piece l * A.prod s' * W) (q ^ l / d ^ 2 * (c * c)) (15 * θ)) {Λ} (z : 0 ≤ Λ) :=
    abs_le.1 (L.sum_near (κ := c ^ 2 / d ^ 2) (ε := 15 * θ) sub most (range_mono le) (sb.alg.1.mul o) (by positivity) (by positivity) z fun l a => by
      rw [← mul_assoc]; convert n l a using 1; ring)
  have few {Λ} (z : 0 ≤ Λ) := L.split (sb.alg.mul st.alg).1 t0 t1 z le <| by
    obtain ⟨ρ, η, f, r0, b⟩ := st.fine
    have y := f.sum_ent (u := fun _ => d) A.rich ab.1.rat (fun _ => le_rfl) (fun _ => by linarith) L
    grw [L.mean_le fun l _ p => ent_le_mul A.rich ((L.over_piece p).mul st.alg.1).1 sb.alg.1, Fin.sum_univ_two, log_div a0.ne' d0.ne'] at y
    simp only [mul_comm (A.prod s'), mul_assoc] at y ⊢
    linarith only [y, ab.3 _ tt (st.alg.mul sb.alg) (fun _ => (1 + θ ^ 2) * a) fun i => by linarith [st.alg.rat.deg_mul sb.alg.rat i, st.deg_le i, sb.deg_le i],
      log_grow (sq_nonneg θ) a0, (div_le_one d0).2 (ab.2 0), (div_le_one d0).2 (ab.2 1), b, mul_nonneg r0 st.δ0.le, lq, sq_nonneg θ]
  have z : 0 ≤ q ^ m * (E ^ 2 / d ^ 2) := by positivity
  have lo := (ne sm.alg.1 (fun l a => nm (H l a)) z).1
  have hi {Λ} (z : 0 ≤ Λ) := (sub_le_sub_left (L.mean_le fun _ _ _ => min_le_left ..) _).trans (ne st.alg.1 (fun l a => nt (H l a)) z).2
  have sh := L.sum_hull (sb.alg.mul sm.alg).1 z m.zero_le
  have sw := L.sum_w m.zero_le
  rw [← range_eq_Ico] at sh sw
  grw [sh, sum_congr rfl fun l a => congrArg (L.w l * ·) (min_eq_left (mul_le_mul_of_nonneg_right (ql a) (by positivity)))] at lo
  simp only [← mul_assoc, ← sum_mul] at lo hi few μσ
  generalize ∑ l ∈ range m, L.w l * q ^ l = μ at *
  generalize ∑ l ∈ range m, L.w l = σ at *
  have qm : 0 < q ^ m := by positivity
  have μ0 : 0 < μ := by nlinarith only [qm, big, p1]
  have σ0 : 0 < σ := by nlinarith only [qm, μ0, μσ]
  have σP : 1 ≤ P * σ := le_of_mul_le_mul_right (by linear_combination big + P * μσ) qm
  have σ1 : σ ≤ 1 := by grw [sw, L.rank_slice m.zero_le, div_le_one L.over.pos, ← exc_nonneg (L.step m)]; simp [Sys.rank]
  refine up (.mul ⟨(L.slice_in ..).1, (L.slice_in ..).2, (div_pos_iff_of_pos_right L.over.pos).1 (sw ▸ σ0)⟩ sb.alg.1) (by positivity)
    (fun Λ z => le_of_mul_le_mul_left ?_ σ0) (le_of_mul_le_mul_left ?_ σ0)
  · linear_combination few z + hi z + Λ * t2 + 27 * θ * Λ * σP - a ^ 2 / d ^ 2 * mul_div_cancel₀ μ σ0.ne'
  · grw [← Sys.hull_mono z (by linear_combination E ^ 2 / d ^ 2 * (big + P * le_div_self μ0.le σ0 σ1))]
    linear_combination lo + E ^ 2 / d ^ 2 * (q ^ m * t2 + 16 * θ * big + 11 * θ * P * μ0.le + (1 - 27 * θ * P) * mul_div_cancel₀ μ σ0.ne')

end Spanning

omit [Tensor Ω] [Complete Ω] in
theorem exists_between (e0 : 0 < ε) (e1 : ε ≤ 1) (p1 : 1 ≤ P) : ∃ η > 0, ∃ q > 1, q ≤ 1 + ε ∧ ∃ c > 0, c ≤ 1 ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C} (A : Spanning h C), ∀ a > 0,
      ∀ᶠ p in A.late fun _ => a, Nonempty (A.Between ε η P q (c * a) a p) := by
  obtain ⟨θ, t0, t⟩ := Degree.exists_small (b := 0) (fun θ => max (θ - ε) (3 * P * (27 * θ * P) - (ε / 9) ^ 6)) (by simp [e0])
  obtain ⟨c, c0, c1⟩ := Degree.exists_small (b := 0) (fun d => max (d - 1) (max (3 * d + 36 * d / θ ^ 2 - θ ^ 2)
    ((300 / θ ^ 2) ^ 3 * d + 4 * (1 + 36 / (θ / 6)) * (36 * d / θ ^ 2 + d) - 1))) (by simp [t0])
  simp only [max_lt_iff, sub_neg] at t c1
  have q : 1 < 1 + min ε ((θ ^ 2 / 16) ^ 3) := lt_add_of_pos_right _ (by positivity)
  exact ⟨_, pow_pos t0 2, _, q, by simp, c, c0, c1.1.le, fun A a a0 => A.eventually_nonempty_between e0 e1 p1 t0 t.1.le t.2.le q
    ((log_le_sub_one_of_pos (by positivity)).trans (by simp)) (by positivity) (by linear_combination a * c1.2.1.le) (by linear_combination a * c1.2.2.le)⟩

end RankTwoForms.Bases
