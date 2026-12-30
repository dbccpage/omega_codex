import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Stability

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Petridis Sys

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {B T Z M X P R E U : Sys Ω} {t ε ρ u v c L Λ Δ : ℝ}

theorem exists_tame' (r : k.Rich) (o : T.Over k ⊤) (v : Z.Over k ⊤) (c0 : 0 ≤ c) (t t' : ℝ) : ∃ (X X' : Sys Ω) (z : ℝ), 0 ≤ z ∧ X.IsSub k T ∧ X'.IsSub k T ∧
    Tame k Z z t X ∧ Tame k Z z t' X' ∧ c * z ≤ (T * Z).raw k c ∧ t * (X'.size - X.size) ≤ (X' * Z).raw k c ∧
      t * (T.size - X.size) + (t' - t) * (T.size - X'.size) ≤ (T * Z).raw k c := by
  obtain ⟨P, B, N, A, U, u, p, b, n, a, rfl, rfl⟩ := Sys.exists_pair Z T
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k c (N ⊓ P) (A ⊔ B) J := ⟨_, isMinimiser (k.inf (over_sys.1 o).1 (over_sys.1 v).1) c0 _⟩
  obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on J)))
  have s : (W ∩ Uᶜ).Countable := w.mono Set.inter_subset_left
  have d : Disjoint (W ∩ Uᶜ) U := disjoint_compl_left.mono_left Set.inter_subset_right
  replace j₁ : On (W ∩ Uᶜ ∪ U) J := On.mono j₁ (by grind)
  choose X x m using exists_best k s u (On.inter n₁ n) p j₁
  have sub (t) : (sys (X t) A).IsSub k (sys N A) := isSub_sys (m t).mem.1 (m t).mem.2.2 A
  have tame (t) := tame_of_best r s u d (On.inter a₁ a) p b j₁ (over_sys.1 v).1 j.mem (x t) (m t)
  refine ⟨_, _, _, exc_nonneg .., sub t, sub t', tame t, tame t', ?_⟩
  have h₁ := (m t).le (m t').mem
  have h₂ := (m t').le (Y := N) ⟨(over_sys.1 o).1, n, le_rfl⟩
  rw [sys_mul_of_disjoint disjoint_compl_left n a p b, sys_mul_of_disjoint disjoint_compl_left (m t').mem.2.1 a p b]
  simp only [scaledRankSubExcess, size_sys, raw_sys_eq_unnormalisedHull] at h₁ h₂ ⊢
  have := exc_nonneg (X t ⊓ P) J
  exact ⟨j.mul_share_le, by linarith [j.excess_le_rawHull (k.inf (m t').mem.1 (over_sys.1 v).1) (inf_le_inf_right P (m t').mem.2.2)],
    by linarith [j.corank_le_unnormalisedHull]⟩

omit [Complete Ω] in
theorem raw_mul_le_of_isSub {z} (h : Tame k Z z t X) (x : k X.source) (o : k Z.source) (m : M.Over k ⊤) (s : E.IsSub k (X * M)) (l : 0 ≤ Λ) :
    (X * M * Z).raw k Λ ≤ (E * Z).raw k Λ + Λ * (z * M.rank) + t * ((X * M).size - E.size) := by
  simpa only [Sys.rank_mul_hull (source_mem_mul (source_mem_mul x m.source) o) l, Sys.rank_mul_hull (source_mem_mul s.source o) l] using h M E m s Λ l

theorem exists_full_tame (r : k.Rich) (ot : T.Over k ⊤) (o : Z.Over k ⊤) (m : M.Over k ⊤) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (r0 : 0 < ρ)
    (u0 : 0 < u) (v0 : 0 < v) (big : 2 ≤ (ε ^ 2) ^ 2 * L) (full : (1 - ε ^ 2) * u ≤ T.hull k u)
    (few : (T * Z).hull k (L * (ρ * u)) ≤ (1 + ε ^ 2) * (ρ * u)) (lo : (1 - ε ^ 2) * (ρ * v) ≤ (M * Z).hull k (ρ * v))
    (hi : (T * M).hull k (2 * v) ≤ (T * M).hull k v + (ε ^ 2) ^ 2 * v) :
    ∃ E : Sys Ω, E.IsSub k (Z * T) ∧ (1 - 9 * ε) * (ρ * u) * (Z * T).rank ≤ E.raw k (L * (ρ * u)) ∧ ∀ X : Sys Ω, X.Over k ⊤ → ∀ Λ ≥ 0,
      (E * X).raw k (ρ * Λ) ≤ ρ * ((T * X).hull k Λ + 2 * ε * Λ) * ((Z * T).rank * X.rank) := by
  have l : 0 < L := pos_of_mul_pos_right (a := (ε ^ 2) ^ 2) (by linarith) (by positivity)
  have e2 : ε ^ 2 ≤ ε / 2 := by nlinarith
  have t0 := ot.pos
  have o0 := o.pos
  obtain ⟨X, B, z, z0, x, b, h, h', c₁, c₂, c₃⟩ := exists_tame' (c := L * (ρ * u)) r ot o (by positivity) ((1 - 2 * ε ^ 2) * ρ * Z.rank) ((1 + ε) * ρ * Z.rank)
  obtain ⟨ζ, ζ0, rfl⟩ : ∃ ζ ≥ 0, z = ζ * T.rank * Z.rank := ⟨z / (T.rank * Z.rank), by positivity, by field_simp⟩
  rw [(ot.mul o).raw_eq_rank_mul_hull, rank_mul] at c₁ c₃
  have z1 : L * ζ ≤ 1 + ε ^ 2 := le_of_mul_le_mul_right (a := ρ * u * T.rank * Z.rank) (by linear_combination T.rank * Z.rank * few + c₁) (by positivity)
  have z2 : ζ ≤ (ε ^ 2) ^ 2 := by
    have : L * ζ ≤ 2 := by linarith
    linear_combination ζ / 2 * big + (ε ^ 2) ^ 2 / 2 * this
  have a := h.rank_le (P := 1) r x ot o m (by positivity) (by linarith) r0 v0 le_rfl (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [mul_one])
  have q : (1 - 3 * ε ^ 2) * u * T.rank ≤ T.size - X.size := by linear_combination x.cost_raw_le_size_sub_add_mul_rank u0.le + T.rank * full - ot.raw_eq_rank_mul_hull u + u * a
  have c : (1 - 2 * ε ^ 2) * (T.size - X.size) + (ε + 2 * ε ^ 2) * (T.size - B.size) ≤ (1 + ε ^ 2) * u * T.rank :=
    le_of_mul_le_mul_right (a := ρ * Z.rank) (by linear_combination c₃ + T.rank * Z.rank * few) (by positivity)
  have e3 : 0 ≤ 1 - 2 * ε ^ 2 := by linarith
  have q' : T.size - B.size ≤ 6 * ε * u * T.rank := le_of_mul_le_mul_right
    (by linear_combination c + (1 - 2 * ε ^ 2) * q + 2 * ε ^ 2 * b.size_le + 6 * ε ^ 3 * u * T.rank * e0.le) e0
  rw [mul_comm Z, rank_mul]
  refine ⟨B * Z, b.mul_right o.source,
    by linear_combination c₂ + ρ * Z.rank * ((1 - 2 * ε ^ 2) * (q + q') + u * T.rank * (5 * e2 + (1 / 2 + 12 * ε ^ 2 + 6 * ε ^ 3) * e0)), fun N n Λ p => ?_⟩
  obtain ⟨K, s, e, -⟩ := exists_minimiser (source_mem_mul b.source n.source) p
  have := n.pos
  have := K.rank_nonneg
  have z3 : ζ ≤ ε := z2.trans (by rw [← pow_mul]; exact pow_le_of_le_one e0.le (by linarith) (by simp))
  have f := raw_le_mul_rank (source_mem_mul s.source o.source) (mul_nonneg r0.le p)
  have g := e.ge.trans ((b.mul_right n.source).raw_le_raw p)
  rw [(ot.mul n).raw_eq_rank_mul_hull] at g
  rw [rank_mul] at f g
  rw [mul_right_comm B]
  linear_combination raw_mul_le_of_isSub h' b.source o.source n s (mul_nonneg r0.le p) + f +
    ρ * Z.rank * ((1 + ε) * g + Λ * K.rank * e0.le + T.rank * N.rank * (Λ * z3 + ε * (ot.mul n).hull_le p))

def Keeps (k : SubField Ω) (ε t : ℝ) (p q : Sys Ω × ℝ) : Prop := ∃ E : Sys Ω, E.IsSub k (q.1 * p.1) ∧
  (1 - 9 * ε) * (q.2 * t ^ 2) * (q.1 * p.1).rank ≤ E.raw k (2 / ε ^ 4 * (q.2 * t ^ 2)) ∧ ∀ X : Sys Ω, X.Over k ⊤ → ∀ Λ ≥ 0,
    (E * X).raw k (q.2 / p.2 * Λ) ≤ q.2 / p.2 * ((p.1 * X).hull k Λ + 2 * ε * Λ) * ((q.1 * p.1).rank * X.rank)

theorem exists_keeps (V : Variety Ω) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 2) : ∃ δ > 0, ∀ θ ∈ Set.Ioc 0 δ, ∀ᶠ t in atTop, ∀ Z, V.Width Z (δ * t) →
    ∀ᶠ p in V.pads t, ∀ᶠ q in V.pads (θ * t), Keeps V.const e t p (q.1 * Z, q.2) := by
  have small (a b : ℝ) (b0 : 0 < b) : ∃ δ > 0, (1 + δ * a) ^ 2 ≤ 1 + b :=
    (((show Continuous fun δ : ℝ => (1 + δ * a) ^ 2 by fun_prop).tendsto 0).eventually_le_const (by simpa)).exists_gt
  have le (n : ℕ) : e ^ n ≤ 1 := pow_le_one₀ e0.le (by linarith)
  obtain ⟨δ, d0, d⟩ := small (1 + 4 / e ^ 6) (e ^ 2 / 2) (by positivity)
  obtain ⟨r, r0, r1⟩ := small 1 (e ^ 4 / 4) (by positivity)
  refine ⟨δ, d0, fun θ ⟨θ0, θ1⟩ => ?_⟩
  obtain ⟨n, n0, a, b⟩ := ((eventually_gt_atTop 0).and ((V.eventually_pad_pow (ε := e ^ 4 / 2) (by positivity) r0).and
    (V.eventually_pad_pow (ε := e ^ 2) (by positivity) (mul_pos θ0 r0)))).exists
  filter_upwards [(tendsto_id.atTop_div_const r0).eventually (a.and b), eventually_gt_atTop 0] with t ⟨a, b⟩ t0 Z z
  simp only [id, mul_assoc θ, mul_div_cancel₀ _ r0.ne'] at a b
  have w : 0 < t / r / n := by positivity
  have := V.pads_neBot w
  obtain ⟨m, ⟨om, -⟩, a, b, c⟩ := ((V.pad_over w).and (a.and (b.and (V.bound (σ := e ^ 4 / 8) (Λ := 2 * (t / r) ^ 2) n V.width_one t0 w
    (by positivity) (by linarith [le 4]) (by positivity))))).exists
  filter_upwards [V.pad_over t0, a, c, V.full (δ := e ^ 2 * t ^ 2) t0 (by positivity),
    V.bound (σ := e ^ 6 / 4) (Λ := 2 / e ^ 4 * t ^ 2) 1 z (mul_pos θ0 t0) t0 (by positivity) (by linarith [le 6]) (by positivity)]
    with p ⟨op, p0⟩ a c full few
  filter_upwards [V.pad_over (mul_pos θ0 t0), b, few] with q ⟨oq, q0⟩ b few
  have u (x) : q.2 / p.2 * (p.2 * x) = q.2 * x := by field
  rw [Keeps, ← u (t ^ 2)]
  exact exists_full_tame (ρ := q.2 / p.2) (u := p.2 * t ^ 2) (v := p.2 * (t / r) ^ 2) (L := 2 / e ^ 4)
    V.polarised_const_rich op.top (oq.mul (V.width_over z)).top (om.pow n).top e0 e1 (by positivity) (by positivity) (by positivity) (le_of_eq (by field)) (by linarith)
    (by
      grw [u, mul_left_comm _ q.2, show p.1 * (q.1 * Z) = q.1 * p.1 ^ 1 * Z by rw [pow_one]; ac_rfl, few, θ1]
      linear_combination (norm := (apply le_of_eq; field)) q.2 * t ^ 2 * d)
    (by
      grw [u, show m.1 ^ n * (q.1 * Z) = q.1 * m.1 ^ n * Z by ac_rfl, ← Sys.hull_le_mul V.polarised_const_rich (oq.mul (om.pow n)).source (V.width_over z) (by positivity)]
      linarith)
    (by
      rw [mul_one] at c
      grw [mul_left_comm 2, c, ← a]
      linear_combination (norm := (apply le_of_eq; field)) p.2 * (t / r) ^ 2 * r1)

theorem exists_section (r : k.Rich) (swaps : k.Swaps F) (o : U.Over k F) :
    ∃ Q : Sys Ω, Q.IsSub k U ∧ ∀ Y : Sys Ω, k Y.source → ∀ Λ ≥ 0, (Y * Q).raw k Λ = Y.raw k Λ * U.rank := by
  obtain ⟨M, B, rfl⟩ := U.exists_rep
  obtain ⟨m, b, -⟩ := over_sys.1 o
  obtain ⟨P, p, l, z, -, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 swaps b) m
  refine ⟨_, isSub_sys p l B, fun Y y Λ l => ?_⟩
  rw [mul_comm, unnormalizedHull_mul_congr (A' := ⊥) p y l (by simpa [inf_comm]), mul_comm, unnormalizedHull_mul_const r y (by simpa) (kernel_mem_sys.2 (Class.bot _)) l]
  simp [e]

theorem rawHull_mul_le₂ {z} (h : Tame k X z t B) (r : k.Rich) (b : k B.source) (x : k X.source) (o : k R.source) (p : P.Over k ⊤) (s : (B * P).IsSub k R)
    (s' : E.IsSub k R) (t0 : 0 ≤ t) (l : 0 ≤ Λ) (le : Λ ≤ c) :
    (P * X).raw k Λ * B.rank ≤ (E * X).raw k Λ + Λ * (z * P.rank) + (t + X.rank) * (R.raw k (2 * c) - E.raw k c) := by
  obtain ⟨C, N, A, kc, i, rfl, rfl⟩ := s'
  have c0 := l.trans le
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k (2 * c) N A J := ⟨_, isMinimiser (by simpa using o) (by positivity) _⟩
  obtain ⟨Y, y, y', gap⟩ := exists_inf s (isSub_sys (k.sup kc j.mem) (sup_le i j.le) A)
  have a : (sys (C ⊔ J) A * X).raw k Λ ≤ (sys C A * X).raw k Λ + Λ * (exc J A * X.rank) := by
    obtain ⟨M, D, U, c, a, j', -, m, d, rfl⟩ := X.exists_apart₄ C A J A
    rw [sys_mul c a m d, sys_mul (Class.sup _ c j') a m d, raw_sys_eq_unnormalisedHull, raw_sys_eq_unnormalisedHull, Indep.sup_inf (by sites) (by sites), rank_sys, ← excess_inf_sup_of_on_compl₂ j' a m d]
    grw [unnormalisedHull_sup_le l, unnormalisedHull_le_mul (k.inf j.mem (source_mem_sys.1 x)) l]
  have f := rawHull_le (N := C) (A := A) c0 j.mem
  have e := j.eq
  have g := unnormalizedHull_le_mul r (source_mem_mul p.source x) b l
  have := X.rank_nonneg
  have := exc_nonneg J A
  rw [exc.eq_def C J] at f
  rw [excess_of_ge₂ j.le] at e
  rw [← mul_rotate] at g
  simp only [size_sys, raw_sys_eq_unnormalisedHull] at gap ⊢
  linear_combination g + raw_mul_le_of_isSub h b x p y l + (y'.mul_right x).raw_le_raw l + a + t * (gap + c * this) + (t + X.rank) * (f - e) +
    X.rank * (exc J A * le + rk_mono (sup_le i j.le))

theorem exists_tame_of_hull (r : k.Rich) (o : T.Over k ⊤) (x : X.Over k ⊤) (u0 : 0 < u) (t0 : 0 < t) (full : (1 - ε) * u ≤ T.hull k u)
    (few : (T * X).hull k (t * u) ≤ ε * (t * u)) :
    ∃ (B : Sys Ω) (z : ℝ), B.IsSub k T ∧ (1 - 2 * ε) * T.rank ≤ B.rank ∧ z ≤ ε * (T.rank * X.rank) ∧ Tame k X z (t * X.rank) B := by
  obtain ⟨B, _, z, -, b, -, h, -, c, -, c'⟩ := exists_tame' r o x (mul_pos t0 u0).le (t * X.rank) (t * X.rank)
  rw [(o.mul x).raw_eq_rank_mul_hull, rank_mul] at c c'
  have := o.pos
  have := x.pos
  exact ⟨B, z, b, le_of_mul_le_mul_left (a := t * X.rank * u)
    (by linear_combination c' + T.rank * X.rank * few + t * X.rank * (b.cost_raw_le_size_sub_add_mul_rank u0.le + T.rank * full - o.raw_eq_rank_mul_hull u)) (by positivity),
    le_of_mul_le_mul_left (by linear_combination c + T.rank * X.rank * few) (mul_pos t0 u0), h⟩

end SteinbergRankThree.Hodge.Pads
