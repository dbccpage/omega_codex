import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.SeparatedSlopes

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G J : Type} [Group G] {T : Y.Toric G} {ε δ τ w : ℝ}
  {e f g : Y.Pt → Bop K} {N B k : ℕ}

theorem weighted_piece [Fintype J] [DecidableEq J] {r : J → _} (u : ∀ j, IsRay n (r j)) (w0 : 0 < w) (d : 0 < δ) (me : e ∈ Y.forms (w • std n 1))
    {f : (J → Fin N) → Y.Pt → Bop K} (m : ∀ α, f α ∈ Y.forms (w • std n 1)) (hi : ∀ α j, f α ∈ Above T (r j) (5 * δ * α j - 2 * δ))
    (lo : ∀ α j, f α ∈ Above T (-r j) (-(5 * δ * α j) - 2 * δ)) (gap : 8 * w < k * δ) (big : k + 6 ≤ (B : ℝ)) (α) (s : Finset J) (p : ℕ)
    (h : weighted e (∑ α, f α) ≤ 1 / B ^ (2 * · + 2 * (n - 1) + 4)^[s.card] p) : weighted e (∑ β with ∀ j ∈ s, β j = (α : J → Fin N) j, f β) ≤ 1 / B ^ p := by
  induction s using Finset.induction generalizing p with
  | empty => simpa using h
  | insert j s o ih =>
    rw [Finset.card_insert_of_notMem o, Function.iterate_succ_apply] at h
    replace h := ih _ h
    simp only [Finset.forall_mem_insert, and_comm (a := _ = α j), ← Finset.filter_filter]
    generalize (Finset.univ.filter fun β : J → Fin N => ∀ j ∈ s, β j = α j) = S at h ⊢
    have B6 : (6 : ℝ) ≤ B := by linarith [k.cast_nonneg (α := ℝ)]
    have B0 : (0 : ℝ) < B := by linarith
    have this (t : ℕ) : weighted e (∑ β ∈ S with t ≤ β j, f β) ≤ 1 / B ^ p / 2 := by
      refine ((u j).weighted_le (T := T) (a := 5 * δ * t - 2 * δ) (b := -(5 * δ * (t - 1)) - 2 * δ) (g := -∑ β ∈ S with ¬t ≤ β j, f β) (k := k) (M := B ^ (p + 2)) w0 me
        (sum_mem fun β l => ⟨m β, above_mono (hi β j) (by grw [(Finset.mem_filter.1 l).2])⟩)
        (neg_mem (sum_mem fun β l => ⟨m β, above_mono (lo β j) (by gcongr; exact le_sub_iff_add_le.2 (mod_cast not_le.1 (Finset.mem_filter.1 l).2))⟩))
        (by linarith) (pow_pos (mod_cast B0) _)).trans ?_
      grw [sub_neg_eq_add, Finset.sum_filter_add_sum_filter_not, h, show k + 2 ≤ (B : ℝ) by linarith, show k ≤ (B : ℝ) by linarith]
      calc _ = 1 / (B : ℝ) ^ p * (3 / B) := by push_cast; field_simp; ring
        _ ≤ 1 / (B : ℝ) ^ p * (3 / 6) := by gcongr
        _ = _ := by ring
    rw [show ∑ β ∈ S with β j = α j, f β = ∑ β ∈ S with (α j : ℕ) ≤ β j, f β - ∑ β ∈ S with (α j + 1 : ℕ) ≤ β j, f β by
      simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]; congr! 1; split_ifs <;> first | omega | simp]
    refine le_trans ?_ ((add_le_add (this (α j)) (this (α j + 1))).trans_eq (add_halves _))
    simp only [weighted, ← Weight.map_add, ← mul_add]
    exact Weight.mono _ fun y => mul_le_mul_of_nonneg_left (Bop.rank_sub_le ..) (Bop.rank_nonneg _)

variable (T)
include T

theorem exists_narrow : ∃ P : ℕ, ∀ {N B : ℕ} {δ : ℝ} {e f}, 0 < N → 0 < δ → 8 * (N * (10 * n)) + 7 ≤ B → e ∈ Y.forms ((N * (10 * n) * δ) • std n 1) →
    f ∈ Y.forms ((N * (10 * n) * δ) • std n 1) → (Y.gauss.mean fun y => (e y).rank * (1 - (f y).rank)) ≤ 1 / B ^ P →
      ∃ b ∈ Y.forms (δ • std n 1), 1 - Y.gauss.rank b ≤ (30 * n) ^ (2 * (n - 1)) * Y.gauss.rank f ∧ weighted e b ≤ 1 / B := by
  let J := Fin 2 × {i : Fin n // i ≠ 0}
  have card : Fintype.card J = 2 * (n - 1) := by simp [J]
  refine ⟨(2 * · + 2 * (n - 1) + 4)^[Fintype.card J] (2 * (n - 1) + 1), fun {N B δ e f} N0 d big me mf small => ?_⟩
  have := NeZero.of_pos N0
  have n1 : (1 : ℝ) ≤ n := mod_cast NeZero.pos n
  have N1 : (1 : ℝ) ≤ N := mod_cast N0
  replace big : 8 * (N * (10 * n)) + 7 ≤ (B : ℝ) := mod_cast big
  let Z (j : J) : Filling.Divisor n := .single (.coord j.1 0) 1 - .single (.coord j.1 j.2) 1
  let r (j : J) (k) (i : Fin n) : ℝ := if k = j.1 ∧ i = j.2 then 1 else 0
  have ray (j) : IsRay n (r j) := ⟨fun k i => by simp only [r]; split <;> simp, by simp [r, j.2.2.symm]⟩
  obtain ⟨D, zero, le, height⟩ : ∃ D : (J → Fin N) → Filling.Divisor n, (∀ α, deg (D α) = 0) ∧ (∀ α, D α + δ • std n 1 ≤ (N * (10 * n) * δ) • std n 1) ∧
      ∀ α j (s : ℝ), (T.vertex 1 (s • r j)).height (D α) = -(s * (5 * δ * α j)) := by
    have H : 0 ≤ std n 1 := Filling.Divisor.std_nonneg (w := 1) fun _ => zero_le_one
    refine ⟨fun α => ∑ j, (5 * δ * α j) • Z j, fun α => by simp only [map_sum, map_smul]; simp [Z], fun α => ?_, fun α j s => ?_⟩
    · have this (j) : (5 * δ * α j) • Z j ≤ (5 * δ * N) • std n 1 := smul_le_smul (by gcongr; exact (α j).2.le) ((sub_le_self _ (by simp)).trans <| by
        rw [Filling.Divisor.std_apply]; exact Finset.single_le_sum (f := fun k => Finsupp.single (Wall.coord k (0 : Fin n)) (1 : ℝ)) (by simp) (by simp)) (by positivity) H
      refine (add_le_add (Finset.sum_le_sum fun j _ => this j) le_rfl).trans ?_
      rw [Finset.sum_const, ← smul_assoc, ← add_smul, Finset.card_univ, card]
      exact smul_le_smul_of_nonneg_right (by simp [Nat.cast_sub (NeZero.pos n)]; nlinarith) H
    have (i : J) : (T.vertex 1 (s • r j)).height (Z i) = if i = j then -s else 0 := by simp [Z, r, j.2.2.symm, Prod.ext_iff, Subtype.ext_iff, neg_ite, J]
    simp only [map_sum, map_smul, this]; simp [mul_comm]
  choose u v inv _ using fun α => Y.exists_unit (zero α) Set.countable_empty
  obtain ⟨S, c, o⟩ := Y.exists_sites (a := Option.elim' f u) (Option.forall.2 ⟨⟨_, mf⟩, fun α => ⟨_, (inv α).1.1⟩⟩)
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := J → Fin N) c
  let x (α) := u α * fun _ => P.w α
  have mx (α) : x α ∈ Y.forms (D α) := Y.mul_mem' (inv α).1.1 (Y.const_mem _)
  have ample := (Filling.Divisor.ample_std (n := n)).smul d
  obtain ⟨b, mb, -, z, rank⟩ := Y.gauss.exists_common_kernel (c := fun _ : Unit => f * ∑ α, x α) Set.countable_empty
    (fun _ => ⟨Y.mul_mem mf (sum_mem fun α _ => Y.forms_mono (le_sub_iff_add_le.2 (le α)) (mx α)), fun _ => by rw [Set.compl_empty]; exact on_univ _⟩) ample
  refine ⟨b, mb, rank.trans ?_, ?_⟩
  · rw [show (N * (10 * n) * δ) • std n 1 + ((N * (10 * n) * δ) • std n 1 - δ • std n 1) + δ • std n 1 = (20 * n * N : ℝ) • δ • std n 1 by module,
      Filling.Divisor.volume_smul (by positivity), mul_div_cancel_right₀ _ ample.volume_pos.ne']
    have : 1 - Y.gauss.rank f * P.q.rank ≤ Y.gauss.mean fun y => rk (inter fun _ : Unit => (Bop.val ((f * ∑ α, x α) y)).ker) :=
      le_of_eq_of_le (by simp [Frames.List.rank]) <| Weight.mono _ (f := fun y => 1 - (f y).rank * P.q.rank) fun y => by
        have e : (f * ∑ α, x α) y = f y * P.q * ∑ α, x α y := by
          simp only [Pi.mul_apply, Finset.sum_apply, Finset.mul_sum, mul_assoc, x, fun α => (P.on_q.commute (b := u α y) (o (some α) y) disjoint_compl_left).left_comm, P.q_w]
        have := (Bop.rank_mul_le_left (f y * P.q) (∑ α, x α y)).trans_eq (Bop.On.rank_mul (a := f y) (o none y) P.on_q disjoint_compl_right)
        rw [← e] at this
        have k := (Bop.val ((f * ∑ α, x α) y)).rk_ker_add_range
        generalize (f * ∑ α, x α) y = c at this k
        simp [inter, Bop.rank] at this k ⊢; linarith
    have q := P.rank_q
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, card, Fintype.card_fin, Nat.cast_pow] at q
    have := sub_le_comm.1 this
    have f0 := Y.gauss.rank_nonneg f
    grw [this, mul_pow, mul_mul_mul_comm, q, mul_one]; gcongr; norm_num
  have piece (α) := Y.mul_mem (mx α) mb
  have dg (α) : deg (D α + δ • std n 1) = fun _ => δ := by ext; simp [zero]
  have each (α) := weighted_piece (T := T) (k := 8 * (N * (10 * n)) + 1) (B := B) ray (by positivity) d me (fun α => Y.forms_mono (le α) (piece α))
    (fun α j => above_of_mem (piece α) (dg α) d.le (ray j).1 (by simp [height, (ray j).height]))
    (fun α j => above_of_mem (piece α) (dg α) d.le (ray j).neg.1 fun s => by
      rw [smul_neg, ← neg_smul, map_add, map_smul, height, (ray j).height]; simp) (by push_cast; linarith) (by push_cast; linarith) α .univ (2 * (n - 1) + 1) <| by
    refine le_trans (Weight.mono_ae _ ?_) small
    filter_upwards [Y.gauss.ae_le (z ())] with y (z : f y * (∑ α, x α) y * b y = 0)
    have := Bop.le_rank_mul (f y) ((∑ α, x α) y * b y)
    rw [← mul_assoc, z, Bop.rank_zero] at this
    exact mul_le_mul_of_nonneg_left (by rw [← Finset.sum_mul, Pi.mul_apply]; linarith) (Bop.rank_nonneg _)
  simp only [Finset.mem_univ, forall_const, ← funext_iff, Finset.filter_eq', ite_true, Finset.sum_singleton] at each
  refine le_trans ?_ ((Finset.sum_le_sum (s := .univ) fun α _ => each α).trans ?_)
  · simp only [weighted, ← Weight.map_sum, ← Finset.mul_sum]
    refine Weight.mono_ae _ ?_
    filter_upwards [Y.gauss.ae_le (eventually_all.2 fun α => (inv α).symm.3)] with y (i : ∀ α, v α y * u α y = 1)
    have e : b y = ∑ α, P.u α * v α y * (x α * b) y := by
      simp only [x, Pi.mul_apply, ← mul_assoc, mul_assoc _ (v _ y), i, mul_one, ← Finset.sum_mul, P.sum, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Bop.rank_nonneg _)
    exact (congrArg _ e).trans_le ((Finset.le_sum_of_subadditive Bop.rank (by simp) Bop.rank_add_le ..).trans (Finset.sum_le_sum fun _ _ => Bop.rank_mul_le_right ..))
  have B0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) big
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  grw [show (N : ℝ) ≤ B by nlinarith]; exact Eq.le (by field_simp; ring)

theorem exists_killer (h : e ∈ Y.ring) {t : ℕ} (t0 : 0 < t) (d : 0 < δ) (ε0 : 0 < ε) : ∃ b ∈ Y.forms (δ • std n 1),
    1 - Y.gauss.rank b ≤ (30 * n) ^ (2 * (n - 1)) * (4 * t * Y.gauss.rank e) ∧ Y.gauss.mean ({y | 1 ≤ t * (e y).rank}.indicator fun y => (b y).rank) ≤ ε := by
  obtain ⟨P, narrow⟩ := exists_narrow T
  obtain ⟨D, m⟩ := h
  have n0 := NeZero.pos n
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := std n (deg D) - D) (by simp) Set.countable_empty
  obtain ⟨N, N0, wide⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k =>
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < 10 * n)).atTop_mul_const d).eventually_ge_atTop (deg D k))).exists
  replace m := Y.forms_mono (std_le wide) (Y.mul_mem' m i.1.1)
  have power (L : ℕ) : ∃ p ∈ Y.forms ((↑(L * N) * (10 * n) * δ) • std n 1), ∀ᶠ y in Y.gauss.mean.ae, (p y).rank = (e y).rank ^ L := by
    induction L with
    | zero => exact ⟨1, by simpa using Y.one_mem le_rfl, by simp⟩
    | succ L ih =>
      obtain ⟨p, k, r⟩ := ih
      obtain ⟨π, q⟩ := exists_copy ⟨_, k⟩ fun _ : Unit => ⟨_, m⟩
      refine ⟨_, Y.mul_mem' k (Y.perm_mem π m) (by push_cast; module), ?_⟩
      filter_upwards [r, Y.gauss.ae_le i.3] with y r i using (q () y).trans congr($r * rk $(range_mul_unit i (e y)))
  let C := 8 * (N * (10 * n)) + 7
  obtain ⟨L, L0, poly, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_const_div_const_pow_of_one_lt P one_lt_two).eventually_le_const
    (by positivity : (0 : ℝ) < 1 / (2 * C ^ P))).and ((tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).eventually_le_const ε0))).exists
  obtain ⟨p, mp, r⟩ := power L
  obtain ⟨π, c, a⟩ := exists_copies (M := (2 * t) ^ L) ⟨_, mp⟩ (by positivity)
  obtain ⟨π', c', a'⟩ := exists_copies (M := (4 * t) ^ L) ⟨_, mp⟩ (by positivity)
  have mem {M} (π : Fin M → _) (c) : copies π c p ∈ Y.forms ((↑(L * N) * (10 * n) * δ) • std n 1) := sum_mem fun _ _ => Y.mul_mem' (Y.perm_mem _ mp) (Y.const_mem _)
  obtain ⟨b, mb, rank, z⟩ := narrow (B := C * L) (by positivity) d (by simp only [C]; nlinarith) (mem π c) (mem π' c') <| by
    refine (Weight.mono _ fun y => mul_le_mul_of_nonneg_right (rank_copies π c p y) (sub_nonneg.2 (copies π' c' p y).rank_le_one)).trans ?_
    simp only [mul_assoc, Weight.const_mul]
    grw [a']; push_cast
    rw [show (4 : ℝ) = 2 * 2 by norm_num]; simp only [mul_pow]
    field_simp at poly ⊢; linarith
  refine ⟨b, mb, rank.trans (mul_le_mul_of_nonneg_left ((Weight.mono_ae _ (g := fun y => 4 * t * (e y).rank) (r.mono fun y r => ?_)).trans_eq
    (Weight.const_mul ..)) (by positivity)), ?_⟩
  · obtain l | l := le_total 1 (4 * t * (e y).rank); · exact (Bop.rank_le_one _).trans l
    exact (rank_copies ..).trans (le_of_eq_of_le (by simp [r, mul_pow]) (pow_le_of_le_one (mul_nonneg (by positivity) (e y).rank_nonneg) l L0.ne'))
  refine (Weight.mono_ae _ (g := fun y => (copies π c p y).rank * (b y).rank + t ^ L * ((p y).rank * (1 - (copies π c p y).rank))) (r.mono fun y r => ?_)).trans ?_
  · have x := sub_nonneg.2 (copies π c p y).rank_le_one
    refine Set.indicator_apply_le' (fun l => ?_) fun _ => by have := (copies π c p y).rank_nonneg; have := (b y).rank_nonneg; have := (p y).rank_nonneg; positivity
    replace l := one_le_pow₀ (n := L) l.out
    rw [mul_pow, ← r] at l; nlinarith [(b y).rank_le_one]
  rw [weighted] at z
  grw [Weight.map_add, Weight.const_mul, z, a, ← small]
  calc _ = 1 / (↑(C * L) : ℝ) + 2 / 2 ^ L := by push_cast; rw [mul_pow]; field_simp
    _ ≤ 1 / (L : ℝ) + 2 / L := by gcongr; exacts [Nat.le_mul_of_pos_left _ (by positivity), mod_cast L.lt_two_pow_self.le]
    _ = _ := by ring

omit T [NeZero n] in
theorem exists_preimage (h : e ∈ Y.ring) (k : f ∈ Y.ring) (p : 0 < ε) :
    ∃ g ∈ Y.ring, (Y.gauss.mean fun y => |1 - (g y).rank - exc (Bop.val (e y)).range (Bop.val (f y)).range|) ≤ ε := by
  obtain ⟨⟨D, h⟩, E, k⟩ := And.intro h k
  obtain ⟨F, l, a⟩ := exists_ample Y (D ⊔ E)
  obtain ⟨t, c, t0⟩ := ((Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card Unit) (half_pos p)).and (eventually_gt_atTop 0)).exists
  obtain ⟨g, m, d⟩ := exists_form (δ := ε) ((Frames.List.Spanned.range (.of_mem (Y.forms_mono (le_sup_right.trans l) k))).preimage
    (.of_mem (Y.forms_mono (le_sup_left.trans l) h)) a t0) (by linarith)
  refine ⟨g, ⟨_, m⟩, le_trans (Weight.mono _ fun y => le_of_eq_of_le ?_ (abs_rk_sub_le ..)) d⟩
  rw [Lin.Map.range, ← FilledFibreForms.excess_preimage₄, abs_sub_comm]; simp [Bop.rank, exc]

theorem exists_annihilator_quotRank {A B : Y.Pt → K.Sub Unit} (a : ∀ ε > 0, ∃ E, Y.gauss.Spanned E ε A) (b : ∀ ε > 0, ∃ E, Y.gauss.Spanned E ε B) {t : ℕ} (t0 : 0 < t)
    (d : 0 < δ) (e : 0 < ε) : ∃ c ∈ Y.forms (δ • std n 1), 1 - Y.gauss.rank c ≤ (30 * n) ^ (2 * (n - 1)) * (4 * t * Y.gauss.mean fun y => exc (A y) (B y)) + ε ∧
      Y.gauss.mean ({y | 2 ≤ t * exc (A y) (B y)}.indicator fun y => (c y).rank) ≤ ε := by
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt e ((30 * n) ^ (2 * (n - 1)) * (16 * t) + (1 + 4 * t))
  obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
  obtain ⟨⟨f, mf, a⟩, g, mg, b⟩ := And.intro (exists_form a (half_lt_self p)) (exists_form b (half_lt_self p))
  obtain ⟨u, mu, x⟩ := exists_preimage ⟨_, mf⟩ ⟨_, mg⟩ p
  obtain ⟨v, mv, z⟩ := exists_preimage mu (zero_mem _) p
  have near : (Y.gauss.mean fun y => |(v y).rank - exc (A y) (B y)|) ≤ η + η + (η + η) := by
    refine le_trans ?_ (add_le_add (add_le_add a b) (add_le_add x z))
    simp only [← Weight.map_add]
    refine Weight.mono _ fun y => ?_
    grw [← dist_excess_le₂, Real.dist_eq, show exc _ (Bop.val ((0 : Y.Pt → Bop K) y)).range = (u y).rank by simp [Bop.rank]]; grind
  obtain ⟨c, mc, rank, small⟩ := exists_killer T mv t0 d p
  have : 0 ≤ (30 * n) ^ (2 * (n - 1)) * (16 * t) * η ∧ 0 ≤ (1 + 4 * t) * η := by constructor <;> positivity
  refine ⟨c, mc, ?_, ?_⟩
  · have q := (le_of_abs_le (Weight.abs_le _)).trans near
    rw [Weight.map_sub, sub_le_iff_le_add] at q
    grw [rank, Frames.List.rank, q]; linarith
  refine (Weight.mono _ (g := fun y => {y | 1 ≤ t * (v y).rank}.indicator (fun y => (c y).rank) y + t * |(v y).rank - exc (A y) (B y)|) fun y => ?_).trans
    (by grw [Weight.map_add, Weight.const_mul, small, near]; linarith)
  have := mul_le_mul_of_nonneg_left (neg_le_abs ((v y).rank - exc (A y) (B y))) t.cast_nonneg
  have : 0 ≤ t * |(v y).rank - exc (A y) (B y)| := by positivity
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> linarith [(c y).rank_nonneg, (c y).rank_le_one]

theorem kills : Y.Kills ((30 * n) ^ (2 * (n - 1)) * 24) := fun {A B D τ ε} a b ample τ0 e => by
  have m0 := Y.gauss.mean.nonneg (f := fun y => dist (A y) (B y)) fun _ => dist_nonneg
  obtain big | l := lt_or_ge 2 τ
  · obtain ⟨c, i, -, r, -⟩ := Y.gauss.exists_form (D := D) le_rfl
    rw [Y.gauss.span_lattice, le_mul_iff_one_le_right (Y.rk_frame_pos ample)] at r
    have this (y) : ¬τ ≤ dist (A y) (B y) := by linarith [dist_eq_rk (A y) (B y), rk_le_one (A y ⊔ B y), rk_nonneg (A y ⊓ B y)]
    exact ⟨c, i.1, (sub_nonpos.2 r).trans (by positivity), by simp [this, e.le]⟩
  obtain ⟨δ, le, d⟩ := ((eventually_all.2 fun k => nhdsWithin_le_nhds (eventually_le_nhds (half_pos (ample k)))).and (self_mem_nhdsWithin (s := .Ioi 0))).exists
  obtain ⟨t, t0, lo, hi⟩ : ∃ t : ℕ, 0 < t ∧ 4 ≤ t * τ ∧ t ≤ 6 / τ := ⟨⌈4 / τ⌉₊, by positivity, (div_le_iff₀ τ0).1 (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by field_simp; linarith)⟩
  obtain ⟨f, mf, rf, zf⟩ := exists_annihilator_quotRank T a b t0 d (half_pos e)
  obtain ⟨g, mg, rg, zg⟩ := exists_annihilator_quotRank T b a t0 d (half_pos e)
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := D - std n (deg D)) (by simp) Set.countable_empty
  refine ⟨f * g * u, Y.mul_mem' (Y.forms_mono (b := std n (deg D)) ?_ (Y.mul_mem mf mg)) i.1.1, ?_, ?_⟩
  · rw [← add_smul, ← map_smul, Filling.Divisor.std_apply, Filling.Divisor.std_apply]; gcongr with k; simp; linarith [le k]
  · have := Y.gauss.mean.mono_ae (f := fun y => (f y).rank + (g y).rank - 1) (g := fun y => ((f * g * u) y).rank)
      ((i.3.filter_mono Y.gauss.ae_le).mono fun y i => (Bop.le_rank_mul ..).trans (congrArg rk (range_mul_unit i _)).ge)
    have k := mul_le_mul_of_nonneg_left hi (mul_nonneg (by positivity : (0 : ℝ) ≤ (30 * n) ^ (2 * (n - 1))) m0)
    simp only [Weight.map_sub, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, Frames.List.rank, dist_eq_excess_add_excess, div_eq_mul_inv _ τ] at *; linarith
  grw [← add_halves ε, ← add_le_add zf zg, ← Weight.map_add]
  refine Weight.mono _ fun y => ?_
  have := Bop.rank_mul_le_left (f y * g y) (u y)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, dist_eq_excess_add_excess, Pi.mul_apply]
  split_ifs <;> nlinarith [(f y).rank_nonneg, (g y).rank_nonneg, Bop.rank_mul_le_left (f y) (g y), Bop.rank_mul_le_right (f y) (g y), t.cast_nonneg (α := ℝ)]

end SteinbergForms.Filling.Map
