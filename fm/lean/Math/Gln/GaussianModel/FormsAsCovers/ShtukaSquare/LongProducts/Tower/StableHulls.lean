import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Tower.SystemHull
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Count Filter Topology QuaternionForms FormsAsCovers.Blur.True
open Grand.Volume (Exact Rep)
open scoped Pointwise

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d} {a t : σ → ℚ} {Λ ε u v κ : ℝ} {B C : ℕ → Set F} {e : ℚ} {r : ℕ}

local notation "⟦" e "⟧ₛ" => (fun _ : σ => (e : ℚ))

omit [Fintype σ] in
theorem pos_const (p : 0 < e) : Pos ⟦e⟧ₛ := fun _ => p

theorem eventually_pos (p : Pos t) : ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ Pos (t - ⟦e⟧ₛ) :=
  eventually_mem_nhdsWithin.and (eventually_all.2 fun j => mem_of_superset (Ioo_mem_nhdsGT (p j)) fun _ h => sub_pos.2 h.2)

theorem exists_diagonal {α : Type} [Countable α] {p : α → ℚ → ℕ → ℕ → Prop} (h : ∀ a, ∀ᶠ e in 𝓝[>] 0, ∀ᶠ n in late, ∀ᶠ i in late, p a e n i) :
    ∃ (e : ℕ → ℚ) (i : ℕ → ℕ), (∀ n, 0 < e n) ∧ ∀ a, ∀ᶠ n in late, p a (e n) n (i n) := by
  obtain ⟨S, -, large⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset α)
  obtain ⟨e, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  obtain ⟨m, t, slow⟩ := exists_slow (l := late.toFilter) (p := fun m n => ∀ a ∈ S m, (∀ᶠ n in late, ∀ᶠ i in late, p a (e m) n i) → ∀ᶠ i in late, p a (e m) n i)
    fun m => (S m).eventually_all.2 fun _ _ => eventually_imp_distrib_left.2 id
  refine ⟨e ∘ m, (exists_fast (p := fun a q => p a (e (m q.1)) q.1 q.2) fun a => eventually_pair_iff_eventually_eventually.2 ?_).imp fun _ => .intro fun _ => pos _⟩
  filter_upwards [slow, (large.comp t).eventually_ge_atTop {a}, ((tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall pos⟩).comp t).eventually (h a)] with n h o
  exact h _ le_rfl a (Finset.singleton_subset_iff.1 o)

theorem len_const (p : 0 < e) : X.len (real ⟦e⟧ₛ) = X.v * e ^ (d * Fintype.card σ) := by simp [X.len_real (pos_const p), monomial, pow_mul]

theorem exists_wide (X : Tower K F late σ d) (p : 0 < e) (o : u < 1) : ∃ a > 0, u * X.len (real (⟦a⟧ₛ + ⟦e⟧ₛ)) < X.len (real ⟦a⟧ₛ) := by
  obtain ⟨a, q, h⟩ := ((eventually_gt_atTop 0).and (((tendsto_natCast_div_add_atTop (e : ℝ)).pow (d * Fintype.card σ)).eventually_const_lt (u := u) (by simpa))).exists
  refine ⟨a, by positivity, ?_⟩
  rw [div_pow, lt_div_iff₀ (by positivity)] at h
  rw [Pi.add_def, len_const (by positivity), len_const (by positivity), mul_left_comm]
  exact mul_lt_mul_of_pos_left (by simpa) X.v_pos

namespace Systems
variable (𝓣 : Systems X) {N Z : ℕ → Sys (lin F)}

def H (t : σ → ℚ) (N : ℕ → Sys (lin F)) (Λ : ℝ) : ℝ := limUnder late.toFilter fun n => 𝓣.h t (N n) Λ

def hull (N : ℕ → Sys (lin F)) (Λ : ℝ) : ℝ := ⨅ t : {t : σ → ℚ // Pos t}, 𝓣.H t N Λ

section
variable (x : Count.Systems 𝓣.k late N) (l : 0 ≤ Λ)
include x l

theorem tendsto_H (p : Pos t) : Tendsto (fun n => 𝓣.h t (N n) Λ) late (𝓝 (𝓣.H t N Λ)) := tendsto_limUnder_of_mem (x.mono fun _ o => 𝓣.h_mem p o l)

theorem hull_le (p : Pos t) : 𝓣.hull N Λ ≤ 𝓣.H t N Λ :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun t => ge_of_tendsto (𝓣.tendsto_H x l t.2) (x.mono fun _ o => (𝓣.h_mem t.2 o l).1)⟩ ⟨t, p⟩ le_rfl

end

instance : Nonempty {t : σ → ℚ // Pos t} := ⟨_, pos_const one_pos⟩

@[simp] theorem hull_zero (N) : 𝓣.hull N 0 = 0 := by simp [hull, H, h, tendsto_const_nhds.limUnder_eq]

theorem hull_mono (x : Count.Systems 𝓣.k late N) (l : 0 ≤ Λ) (o : Λ ≤ u) : 𝓣.hull N Λ ≤ 𝓣.hull N u := le_ciInf fun t => (𝓣.hull_le x l t.2).trans <|
  le_of_tendsto_of_tendsto (𝓣.tendsto_H x l t.2) (𝓣.tendsto_H x (l.trans o) t.2) (x.mono fun _ m => hullIn_mono (𝓣.systems t.2 m) (unit_pos X) l o)

theorem controls {T Z M : Sys (lin F)} (p : Pos t) (o : T.Over 𝓣.k ⊤) (z : Z.Over 𝓣.k ⊤) (m : M.Over 𝓣.k ⊤) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (u0 : 0 < u) (v0 : 0 < v) (k0 : 0 < κ)
    (full : (1 - ε ^ 2) * u ≤ T.hull 𝓣.k (u * κ) / κ) (few : 𝓣.h t (Z * T) (2 / ε ^ 4 * u) < (1 + ε ^ 2) * u) (lo : (1 - ε ^ 2) * v < 𝓣.h t M v)
    (hi : (M * T).hull 𝓣.k (2 * v * κ) / κ < (M * T).hull 𝓣.k (v * κ) / κ + ε ^ 4 * v) : ∀ᶠ j in late, Controls 𝓣.k ε (X.κ j / κ) T (Z * 𝓣.T t j) := by
  filter_upwards [(𝓣.tendsto p (z.mul o) (by positivity)).eventually_le_const few, (𝓣.tendsto p (m.mul z) v0.le).eventually_const_le (lo.trans_le (𝓣.h_le_mul p m z v0.le))] with j few lo
  have q := unit_pos X j
  have un (y : ℝ) : X.κ j / κ * (y * κ) = y * X.κ j := by field_simp
  rw [div_add' _ _ _ k0.ne', div_lt_div_iff_of_pos_right k0, mul_comm M] at hi
  rw [div_le_iff₀ q, mul_right_comm Z] at few
  rw [le_div_iff₀ q, mul_rotate M] at lo
  rw [le_div_iff₀ k0] at full
  simp only [mul_assoc _ _ κ, mul_assoc _ _ (X.κ j : ℝ)] at full few lo hi
  exact Count.controls (Exact.rich _) o (z.mul (𝓣.of p j).over) m e0 e1 (by positivity) (by positivity) (by positivity) full (by rwa [un]) (by rwa [un]) hi.le

variable [NeZero d] [Nonempty σ] [Serves K F]

theorem h_scalars {N Z n} (s : Scalars X a C) (z : 𝓣.IsSpannedBy Z (C n)) (p : Pos t) (o : Sys.Over N 𝓣.k ⊤) (l : 0 < Λ) : 𝓣.h t (N * Z) Λ ≤ 𝓣.h (a + t) N Λ :=
  le_of_forall_pos_le_add fun _ e => (𝓣.h_terms (Scalars.terms ⟨fun _ => s.1 n, fun _ => s.2 n, fun _ => s.3 n⟩) (fun _ => z) p (pos_add s.nonneg p) o l e).exists.choose_spec

section
variable (x : Count.Systems 𝓣.k late N) (l : 0 < Λ)
include x l

theorem H_scalars (s : Scalars X a C) (z : ∀ n, 𝓣.IsSpannedBy (Z n) (C n)) (p : Pos t) : 𝓣.H t (N * Z) Λ ≤ 𝓣.H (a + t) N Λ :=
  le_of_tendsto_of_tendsto (𝓣.tendsto_H (x.mul (.of_forall fun n => (z n).over)) l.le p) (𝓣.tendsto_H x l.le (pos_add s.nonneg p)) <| x.mono fun n o =>
    𝓣.h_scalars s (z n) p o l

theorem H_mono (p : Pos t) (q : Pos (a - t)) : 𝓣.H t N Λ ≤ 𝓣.H a N Λ := by
  simpa using 𝓣.H_scalars (Z := 1) x l (𝓣.shifts q).scalars (fun _ => by simpa using AutomorphicFormDictionary.IsSpannedBy.one.smul (𝓣.shifts q).2.1) p

theorem tendsto_hull : Tendsto (fun e => 𝓣.H ⟦e⟧ₛ N Λ) (𝓝[>] 0) (𝓝 (𝓣.hull N Λ)) := tendsto_order.2
  ⟨fun _ o => eventually_mem_nhdsWithin.mono fun _ p => o.trans_le (𝓣.hull_le x l.le (pos_const p)),
    fun _ o => let ⟨t, o⟩ := exists_lt_of_ciInf_lt o; (eventually_pos t.2).mono fun _ p => (𝓣.H_mono x l (pos_const p.1) p.2).trans_lt o⟩

end

section
variable (s : Full X a C) (z : ∀ n, 𝓣.IsSpannedBy (Z n) (C n)) (l : 0 < Λ)
include s z l

theorem H_full (b : ∀ n, 𝓣.IsSpannedBy (N n) (B n) ∧ (B n).ncard ≤ r) (p : Pos t) : 𝓣.H t (N * Z) Λ = 𝓣.H (a + t) N Λ := by
  have x : Count.Systems 𝓣.k late N := .of_forall fun n => (b n).1.over
  have q := pos_add s.nonneg p
  refine (𝓣.H_scalars x l s.1 z p).antisymm (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt e ((Λ + 1) * r)
  obtain ⟨A, sub, gen⟩ := s.gen p pos
  refine le_of_tendsto_of_tendsto (𝓣.tendsto_H x l.le q) ((𝓣.tendsto_H (x.mul (.of_forall fun n => (z n).over)) l.le p).add_const _) (sub.mono fun n sub => ?_)
  have := 𝓣.h_le (ε := δ) q p .one (z n) (b n).1 (b n).2 l (gen.mono fun i h => by
    rw [one_tens, ← image_od_mul_eq_tens fun c m => (s.shifts n c m).2, excess_image_oddEmbedding (X.finite ..) ((s.finite n).mul (X.finite ..))]; grw [← sub, h])
  rw [mul_one] at this; exact this.trans (by grw [small]; rfl)

theorem H_len (p : Pos t) : 𝓣.H t Z Λ = min (X.len (real (a + t))) Λ := by
  rw [← one_mul Z, 𝓣.H_full (N := 1) s z l (fun _ => ⟨.one, le_rfl⟩) p, H]
  simp [𝓣.h_one (pos_add s.nonneg p) l, tendsto_const_nhds.limUnder_eq]

theorem hull_len : 𝓣.hull Z Λ = min (X.len (real a)) Λ := tendsto_nhds_unique_of_eventuallyEq (𝓣.tendsto_hull (.of_forall fun n => (z n).over) l)
  ((tendsto_len X a).min tendsto_const_nhds) (eventually_mem_nhdsWithin.mono fun _ p => 𝓣.H_len s z l (pos_const p))

end

theorem eventually_wide (s : Full X a C) (z : ∀ n, 𝓣.IsSpannedBy (Z n) (C n)) (p : Pos t) (l : 0 < v) (e : 0 < ε) (lt : (1 - ε ^ 2) * v < X.len (real a)) :
    ∀ᶠ n in late, (1 - ε ^ 2) * v < 𝓣.h t (Z n) v :=
  have x : Count.Systems 𝓣.k late Z := .of_forall fun n => (z n).over
  (𝓣.tendsto_H x l.le p).eventually_const_lt ((lt_min lt (by linarith [mul_pos (pow_pos e 2) l])).trans_le (𝓣.hull_len s z l ▸ 𝓣.hull_le x l.le p))

theorem exists_reads {s : Set (Fam 𝓣.k late)} (c : s.Countable) : ∃ (P : ℕ → Sys (lin F)) (κ : ℕ → ℝ), (∀ n, ∃ Z, Rep 𝓣.k (P n) Z ∧ 1 ∈ Z) ∧ (∀ n, 0 < κ n) ∧
    (∀ t, Pos t → ∀ Λ ≥ 0, ∀ u, X.len (real t) < u → ∀ᶠ n in late, 𝓣.h t (P n) Λ < u) ∧ ∀ N ∈ s, ∀ Λ ≥ 0, hullIn 𝓣.k late (P * N) κ Λ = 𝓣.hull N Λ := by
  have := c.to_subtype
  obtain ⟨e, i, pos, h⟩ := exists_diagonal (p := Sum.elim (fun (a : {t : σ → ℚ // Pos t} × ℕ × ℕ) e _ i => 𝓣.h a.1 (𝓣.T ⟦e⟧ₛ i) (a.2.1 + 1) < X.len (real a.1) + 1 / (a.2.2 + 1))
    fun (a : s × {q : ℚ // (0 : ℝ) < q} × ℕ) e n i => dist ((a.1.1.1 n * 𝓣.T ⟦e⟧ₛ i).hull 𝓣.k (a.2.1 * X.κ i) / X.κ i) (𝓣.hull a.1.1 a.2.1) < 1 / (a.2.2 + 1)) <| by
    rintro (⟨t, L, j⟩ | ⟨N, q, j⟩) <;> have z := Nat.one_div_pos_of_nat (α := ℝ) (n := j)
    · filter_upwards [eventually_mem_nhdsWithin, (tendsto_len X t).eventually_lt_const (lt_add_of_pos_right _ z)] with e p lt
      simpa using 𝓣.h_pad t.2 (pos_const p) .one L.cast_add_one_pos (u := X.len (real t) + 1 / (j + 1))
        (by rw [add_comm, 𝓣.h_one (t.2.add (pos_const p)) L.cast_add_one_pos]; exact min_lt_of_left_lt lt)
    filter_upwards [eventually_mem_nhdsWithin, Metric.tendsto_nhds.1 (𝓣.tendsto_hull N.1.2 q.2) _ z] with e p h
    filter_upwards [N.1.2, 𝓣.tendsto_H N.1.2 q.2.le (pos_const p) (Metric.isOpen_ball.mem_nhds h)] with n o h using 𝓣.tendsto (pos_const p) o q.2.le (Metric.isOpen_ball.mem_nhds h)
  have o n := (𝓣.of (pos_const (pos n)) (i n)).over
  have z n := unit_pos X (i n)
  refine ⟨_, _, fun n => 𝓣.row (pos_const (pos n)) (i n), z, fun t p Λ l u lt => ?_, fun N m Λ l => ?_⟩
  · obtain ⟨j, small⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    exact (h (.inl (⟨t, p⟩, ⌊Λ⌋₊, j))).mono fun n h =>
      ((hullIn_mono (𝓣.systems p (o n)) (unit_pos X) l (Nat.lt_floor_add_one Λ).le).trans_lt h).trans (lt_sub_iff_add_lt'.1 small)
  have x := Count.Systems.mul (.of_forall o) N.2
  have eq (q : ℚ) (p : (0 : ℝ) < q) := tendsto_nhds_unique (b := 𝓣.hull N q) (tendsto_hullIn x z p.le) <| Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun j _ =>
    (h (.inr (⟨N, m⟩, ⟨q, p⟩, j))).mono fun n h => by rwa [Pi.mul_apply, mul_comm _ (N.1 n)]
  obtain rfl | p := l.eq_or_lt
  · simp
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (le_of_forall_pos_le_add fun ε e => ?_)
  · obtain ⟨q, a, b⟩ := exists_rat_btwn (max_lt p (sub_lt_self Λ e))
    rw [max_lt_iff] at a
    linarith [eq q a.1, hullIn_le_add x z a.1.le b.le, 𝓣.hull_mono N.2 a.1.le b.le]
  · obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_add_of_pos_right Λ e)
    linarith [eq q (p.trans a), hullIn_le_add x z l a.le, 𝓣.hull_mono N.2 l a.le]

omit [NeZero d] [Nonempty σ] [Serves K F] in
theorem exists_fam (s : Scalars X a C) : ∃ Z : Fam 𝓣.k late, ∀ n, 𝓣.IsSpannedBy (Z.1 n) (C n) := by
  choose Z z _ using fun n => 𝓣.exists_of (s.finite n) (s.unit n)
  exact ⟨⟨Z, .of_forall fun n => (z n).over⟩, z⟩

set_option maxHeartbeats 800000 in
theorem exists_counting : ∃ 𝓢 : Counting 𝓣.k late, 𝓢.hull = 𝓣.hull := by
  refine Counting.exists_of_bases ?_
  choose! C _ full using fun (e : ℚ) (p : 0 < e) => (𝓣.shifts (pos_const p)).scalars.exists_full (pos_const p)
  choose! Γ of using fun e p => 𝓣.exists_fam (full e p).1
  intro s c
  obtain ⟨P, κ, row, pos, narrow, reads⟩ := 𝓣.exists_reads (s := s ∪ .image2 (Γ · * ·) .univ (insert 1 s ∪ .range Γ))
    (c.union (Set.countable_univ.image2 ((c.insert 1).union (Set.countable_range Γ)) _))
  have o n := (row n).elim fun _ r => r.1.over r.2
  have lim {N : Fam 𝓣.k late} (m) {Λ} (l : 0 < Λ) := reads N m Λ l.le ▸ tendsto_hullIn (Count.Systems.mul (.of_forall o) N.2) pos l.le
  have thin {e ε} (p : 0 < e) (z : 0 < ε) := (tendsto_len X ⟦e⟧ₛ).eventually_lt_const (lt_mul_left (len_pos (pos_const p)) (lt_add_of_pos_right 1 (pow_pos z 2)))
  have most {ε u : ℝ} (z : 0 < ε) (p : 0 < u) : (1 - ε ^ 2) * u < min u u ∧ min u (2 * u) < min u u + ε ^ 4 * u := by
    rw [min_self]; exact ⟨by linarith [mul_pos (pow_pos z 2) p], min_lt_of_left_lt (lt_add_of_pos_right _ (by positivity))⟩
  refine ⟨P, κ, row, pos, fun N x Λ l => le_ciInf fun t => ?_, fun N m => ⟨reads N (.inl m), fun fin Y τ c Λ sub share corank t0 l => ?_⟩⟩
  · obtain rfl | l := l.eq_or_lt
    · simpa using 𝓣.hull_le x l t.2
    obtain ⟨e, p, lt⟩ := (eventually_pos t.2).exists
    have q := pos_const (σ := σ) p
    refine (le_of_small (f := fun ε => 𝓣.H ⟦e⟧ₛ N Λ + 9 * ε * Λ) (fun ε e0 e1 => ?_) (by fun_prop)).trans (by simpa using 𝓣.H_mono x l q lt)
    obtain ⟨a, a0, wide⟩ := exists_wide X p (sub_lt_self 1 (pow_pos e0 2))
    obtain ⟨δ, δ0, small⟩ := (eventually_mem_nhdsWithin.and (thin p e0)).exists
    replace δ0 := pos_const (σ := σ) δ0
    have u0 := len_pos (X := X) q
    have v0 := len_pos (X := X) ((pos_const a0).add q)
    have y := Count.Systems.mul (.of_forall o) x
    have big {Λ} (l : 0 < Λ) := 𝓣.H_len (full a a0) (of a a0) l q ▸ 𝓣.tendsto_H (Γ a).2 l.le q
    refine (𝓣.hull_le y l.le δ0).trans (le_of_tendsto_of_tendsto (𝓣.tendsto_H y l.le δ0) ((𝓣.tendsto_H x l.le q).add_const _) ?_)
    filter_upwards [x, narrow _ (q.add δ0) (2 / ε ^ 4 * X.len (real ⟦e⟧ₛ)) (by positivity) _ small, 𝓣.eventually_wide (full a a0) (of a a0) δ0 v0 e0 wide,
      (big (mul_pos two_pos v0)).eventually_lt ((big v0).add_const _) (most e0 v0).2] with n x few lo hi
    have g := (of a a0 n).over
    refine ge_of_tendsto ((𝓣.tendsto q x l.le).add_const _) ?_
    filter_upwards [(𝓣.h_one q u0 ▸ 𝓣.tendsto q .one u0.le).eventually_const_le (most e0 u0).1, 𝓣.h_pad δ0 q (o n) (by positivity) few,
      (𝓣.tendsto q g (by positivity)).eventually_lt ((𝓣.tendsto q g v0.le).add_const _) hi] with i full few hi
    rw [one_mul] at full
    have := unit_pos X i
    refine le_of_tendsto (𝓣.tendsto δ0 ((o n).mul x) l.le) ((𝓣.controls δ0 (𝓣.of q i).over (o n) g e0 e1 u0 v0 this full few lo hi).mono fun j h => ?_)
    have z := unit_pos X j
    have le := h.hull_le (Λ := Λ * X.κ i) (𝓣.of q i).over ((o n).mul (𝓣.of δ0 j).over) e0.le (by positivity) x (by positivity)
    rw [show (X.κ j / X.κ i : ℝ) * (Λ * X.κ i) = Λ * X.κ j by field_simp, mul_right_comm (P n), mul_comm (𝓣.T _ i)] at le
    exact (div_le_iff₀ z).2 (le.trans_eq (by field_simp))
  have x := Count.Systems.mul (.of_forall o) N.2
  obtain rfl | l := l.eq_or_lt
  · simpa using ge_of_tendsto corank (sub.mono fun n s => div_nonneg (div_nonneg (sub_nonneg.2 s.size_le) (Sys.rank_nonneg _)) (pos n).le)
  have y := (IsPart.of_tendsto x sub share t0).systems x
  refine (le_of_small (f := fun ε => τ * (𝓣.hull Y Λ + ε) + (10 * ε * Λ + (1 + ε) * (ε + c))) (fun ε e0 e1 => ?_) (by fun_prop)).trans_eq (by simp)
  obtain ⟨L, L0, tight⟩ := fin ε e0
  obtain ⟨t, (p : 0 < t), h₁, h₂, h₃⟩ := (eventually_mem_nhdsWithin.and <| ((𝓣.tendsto_hull y l).eventually_le_const (lt_add_of_pos_right _ e0)).and <|
    ((𝓣.tendsto_hull N.2 L0).eventually_le_const (lt_add_of_pos_right _ e0)).and ((𝓣.tendsto_hull N.2 L0).eventually_le_const (lt_add_of_le_of_pos tight (mul_pos e0 L0)))).exists
  obtain ⟨e, p, lt⟩ := (eventually_pos (pos_const (σ := σ) p)).exists
  obtain ⟨a, a0, wide⟩ := exists_wide X p (sub_lt_self 1 (pow_pos e0 2))
  obtain ⟨δ, ⟨δ0, lt⟩, small⟩ := ((eventually_pos lt).and (thin p e0)).exists
  replace δ0 := pos_const (σ := σ) δ0
  have q := pos_const (σ := σ) p
  have u0 := len_pos (X := X) q
  have v0 := len_pos (X := X) ((pos_const a0).add q)
  have up {N Λ} (x : Count.Systems 𝓣.k late N) (l : 0 < Λ) := (𝓣.H_scalars x l (full e p).1 (of e p) δ0).trans (𝓣.H_mono x l (q.add δ0) (sub_sub _ ⟦e⟧ₛ _ ▸ lt))
  have near := (𝓣.hull_le (N * Γ e).2 L0.le δ0).trans (up N.2 L0)
  have t := lim (N := Γ e * N) (.inr ⟨e, trivial, N, .inl (.inr m), rfl⟩) L0
  have big {Λ} (l : 0 < Λ) := lim (N := Γ a * Γ e) (.inr ⟨a, trivial, _, .inr ⟨e, rfl⟩, rfl⟩) l
  simp +contextual only [Submonoid.coe_mul, 𝓣.hull_len (Z := (Γ a).1 * Γ e) ((full a a0).mul (full e p)) fun n => (of a a0 n).scalars (of e p n) fun c m => ((full a a0).shifts n c m).2] at big
  refine (𝓣.hull_le N.2 l.le δ0).trans ((le_of_tendsto_of_tendsto (𝓣.tendsto_H N.2 l.le δ0) ((share.mul (𝓣.tendsto_H (y.mul (Γ e).2) l.le δ0)).add
    ((((t.div_const L).const_add (8 * ε)).mul_const Λ).add (((t.sub (lim (.inl m) L0)).add corank).const_mul (1 + ε)))) ?_).trans ?_)
  swap
  · rw [mul_comm (Γ e)]
    linear_combination τ * (up y l + h₁) + Λ * (div_le_iff₀ L0).2 ((near.trans h₃).trans (add_mul ..).ge) + (1 + ε) * (near + h₂)
  filter_upwards [N.2, y, sub, narrow _ (q.add δ0) (2 / ε ^ 4 * X.len (real ⟦e⟧ₛ)) (by positivity) _ small, 𝓣.eventually_wide (full a a0) (of a a0) δ0 v0 e0 wide,
    (𝓣.hull_len (full e p) (of e p) u0 ▸ lim (N := Γ e) (.inr ⟨e, trivial, 1, by simp⟩) u0).eventually_const_le (most e0 u0).1,
    (big (mul_pos two_pos v0)).eventually_lt ((big v0).add_const _) (most e0 v0).2] with n (x : (N.1 n).Over _ _) y sub few lo whole hi
  have w := (of e p n).over
  have := pos n
  have := ((o n).mul x).pos
  refine le_of_tendsto_of_tendsto (𝓣.tendsto δ0 x l.le) (((𝓣.tendsto δ0 (y.mul w) l.le).const_mul _).add_const _) <|
    (𝓣.controls δ0 ((o n).mul w) .one (of a a0 n).over e0 e1 u0 v0 (pos n) whole
      (by rw [one_mul]; exact (𝓣.h_scalars (full e p).1 (of e p n) δ0 (o n) (by positivity)).trans_lt few) lo (by rwa [mul_left_comm _ (P n)])).mono fun j h => ?_
  have z := unit_pos X j
  rw [one_mul] at h
  have le := h.le_of_mul (Λ := Λ * X.κ j) (Exact.rich _) (o n) w (𝓣.of δ0 j).over x e0.le (by positivity) sub (by positivity) (mul_pos L0 (pos n))
  simp only [mul_comm (𝓣.T _ j), mul_comm _ (Y n)] at le
  refine (div_le_iff₀ z).2 (le.trans_eq ?_)
  simp only [Pi.mul_apply, Submonoid.coe_mul]; field

end Systems
end FormsAsCovers.Blur.Long
