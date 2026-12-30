import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Bounds
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingsTheorem

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep Small toMap)
open Tame (wt)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {θ r m γ : ℝ} {U : Set Site}

theorem act_ball_le {f : K.Map κ ι} (h : f.act (ball 0) ≤ ball 0) (θ) : f.act (ball θ) ≤ ball θ := by grw [act_ball, h, twist_ball, add_zero]

theorem len_act_le_add {f : K.Map κ ι} {X Z} (h : f.act (ball 0) ≤ ball 0) (l : θ ≤ r) (x : X ≤ ball 0) (z : Z ≤ ball 0) :
    len (f.act X) (ball θ) ≤ len (f.act Z) (ball θ) + len X (Z ⊔ ball r) := by
  have := (act_mono f x).trans h; have := (act_mono f z).trans h
  have a := len_triangle (f.act X) (f.act Z ⊔ ball θ) (ball θ)
  have b := len_mono_right X (show Z ⊔ ball r ≤ f.submodulePreimage (f.act Z ⊔ ball θ) by grw [← act_le_iff, act_sup, act_ball_le h, ball_le_ball l])
  rw [len_sup, len_act_eq f X (_ ⊔ _) (by within)] at a; linarith

theorem len_act_ball_le {f : K.Map κ ι} {X} (h : f.act (ball 0) ≤ ball 0) (x : X ≤ ball 0) : len (f.act X) (ball θ) ≤ len X (ball θ) := by
  simpa using len_act_le_add h (le_refl θ) x bot_le

theorem len_lat_le (X Z : K.Sub ι) (p : 0 ≤ θ) : len (lat X) (lat Z ⊔ ball θ) ≤ θ * exc X Z := by
  simpa using len_le_mul_excess (Y := lat X) (Z := lat Z ⊔ ball θ) (A := Z) p (le_sup_of_le_right (by simp [twist_lat]))
    (le_sup_of_le_left (by rw [lat_inf_sub]; exact lat_mono inf_le_right))

theorem len_sup_triangle {X Z W : K.Mod ι} (x : X ≲ ball 0 := by within) (z : Z ≲ ball 0 := by within) :
    len X (W ⊔ ball θ) ≤ len X (Z ⊔ ball θ) + len Z (W ⊔ ball θ) :=
  (len_triangle X (Z ⊔ ball θ) _).trans_eq (by rw [len_sup_of_le le_sup_right])

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K}

theorem le_len_tensor {a b : Bop K} (x : Deep 0 a) (z : Deep 0 b) (u : U.Countable) (o : a.On U) (k : b.On Uᶜ) (p : 0 ≤ θ) :
    b.rank * a.len θ ≤ (a * b).len θ + a.rank * (θ * b.rank - b.len θ) := by
  obtain ⟨e, on, i, d, r⟩ := Bop.exists_proj_off u (show On Uᶜ (rg b) from Class.HasMap.image k (Class.top _))
  have le : e.lattice ≤ lat (rg b) := le_lat_iff.2 ⟨by simp [r], Bop.norm_le_one_iff.1 i⟩
  have := a.lattice_within; have := e.lattice_within; have := (a * b).lattice_within; have := (a * e).lattice_within
  have := o.lattice; have := k.lattice; have := on.lattice
  have E := ValuedField.len_mul_right a.lattice _ _ (show e.lattice ≲ b.lattice ⊔ ball θ by within)
  rw [mul_sup_eq, ← o.lattice_mul k disjoint_compl_right, ← o.lattice_mul on disjoint_compl_right, mul_ball_eq, freeRk_eq _ a.lattice_within, Bop.span_lattice] at E
  have l : twist θ a.lattice ≤ ball θ := by simpa using (twist θ).toLax.mono (Bop.deep_iff.1 x)
  have m := len_mono_right (a * e).lattice (sup_le_sup_left l (a * b).lattice) (by within [Bop.lattice_mul_le a i])
  have t := len_triangle (a * e).lattice ((a * b).lattice ⊔ ball θ) (ball θ)
  have v := len_eq_of_le_left (le_lat_span (Bop.deep_iff.1 z)) (ball θ)
  rw [len_lat_ball _ p, Bop.span_lattice] at v
  have := rk_nonneg (rg a)
  grw [len_sup, m, E, len_mono_left le (b.lattice ⊔ ball θ), eq_sub_of_add_eq v.symm] at t
  rwa [add_comm, show b.rank * _ = e.rank * a.len θ from congrArg (rk · * _) r.symm, ← Bop.IsProj.len_mul ⟨Bop.deep_zero_iff.2 i, d⟩ on o disjoint_compl_left,
    (on.commute o disjoint_compl_left).eq]

theorem exists_power {a} (h : a ∈ Y.ring) (l : ∀ y, (a y).rank ≤ r) (o : 0 < r) (p : 0 ≤ θ) : ∀ k : ℕ, ∃ b ∈ Y.ring, ∀ y, Deep 0 (a y) →
    Deep 0 (b y) ∧ (b y).rank ≤ r ^ k ∧ Small θ ((a y).count θ ^ k) (b y) ∧ r ^ k * (θ - k * (θ - (a y).len θ / r)) ≤ (b y).len θ
  | 0 => ⟨1, one_mem _, fun _ _ => ⟨.one, by simp, Bop.small_of_rank (by simp), by simp [Bop.len, len_ball_ball p]⟩⟩
  | k + 1 => by
    obtain ⟨⟨b, m, H⟩, U, u, on⟩ := And.intro (exists_power h l o p k) (Y.exists_on h.choose_spec)
    obtain ⟨g, off⟩ := Y.exists_off u m.choose_spec
    refine ⟨a * g • b, mul_mem h ⟨_, Y.perm_mem g m.choose_spec⟩, fun y d => ?_⟩
    obtain ⟨e, rank, small, big⟩ := H y d
    replace e := e.perm g; replace small := small.perm g; replace off : (g • b y).On Uᶜ := off y
    rw [← Bop.rank_perm g] at rank; rw [← (b y).len_perm g] at big
    simp only [Pi.mul_apply, Pi.smul_apply]; generalize g • b y = b at *
    have := (a y).rank_nonneg; have := b.rank_nonneg
    refine ⟨d.mul e, by grw [(on y).rank_mul off disjoint_compl_right, l, rank, pow_succ'], ?_, ?_⟩
    · obtain ⟨c, x, z, w⟩ := small.exists_off u off
      obtain ⟨V, sub, v, x⟩ := On.exists_countable x
      have s := (a y).small_count θ
      exact (((s.tensor (c := c) (θ := θ) (s := 0) (by simpa using e.sub (z.mono p)) v ((on y).mono (Set.subset_compl_comm.1 sub)) x).add
        ((d.mul z).small le_rfl)).mono le_rfl (by have := s.nonneg; grw [w, add_zero, pow_succ'])).of_eq (by simp [mul_sub])
    have t := le_len_tensor d e u (on y) off p
    have x := (Bop.small_of_rank (θ := θ) (l y)).len_le d; have z := (Bop.small_of_rank (θ := θ) (le_refl b.rank)).len_le e
    have : r ^ k * (a y).len θ + r * b.len θ - θ * r * r ^ k ≤ (a y * b).len θ := by nlinarith [l y]
    grw [← this, ← big]; apply le_of_eq; push_cast; field_simp; ring

theorem pow_mul_le {x : ℝ} (p : 0 ≤ x) : ∀ k : ℕ, x ^ k * (1 + k * (1 - x)) ≤ 1
  | 0 => by simp
  | k + 1 => by have := pow_mul_le p k; have : 0 ≤ x ^ k * (k + 1) * (1 - x) ^ 2 := (by positivity); push_cast; rw [pow_succ]; nlinarith

structure Keeps {G : Type} [Group G] (T : Y.Toric G) (𝓕 : Set (Weight Y.Pt)) (g : G × Matrix.SpecialLinearGroup (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ]) : Prop where
  le : Y.gauss.mean ∈ 𝓕
  mem : Y.gauss.mean.map (T.move g) ∈ 𝓕
  length {a} (t) : a ∈ Y.ring → Y.gauss.length 0 t (a ∘ T.move g) = Y.gauss.length 0 t a
  flat : ∀ᶠ y in Y.gauss.mean.ae, Flat (T.move g y)

variable {G : Type} [Group G] {T : Y.Toric G} {𝓕 : Set (Weight Y.Pt)} {g} (keeps : Keeps T 𝓕 g)
include keeps

theorem Keeps.exists_near {N : Y.Pt → K.Sub Unit} {e : Bop K} {ε} (h : Approx Y 𝓕 N) (i : Deep 0 e) (p : 0 < ε) : ∃ a ∈ Y.ring, ∃ d : Y.Pt → ℝ, Bdd d ∧
    Y.gauss.mean d ≤ 2 * ε ∧ (Y.gauss.mean fun y => d (T.move g y)) = Y.gauss.mean d ∧
      ∀ᶠ y in Y.large, Flat y → Deep 0 (a y) ∧ ∀ θ ≤ 1, |len ((Bop.val e).act (lat (N y))) (ball θ) - (e * a y).len θ| ≤ d y := by
  obtain ⟨_, -, b, j, near⟩ := exists_spanning h keeps.le p
  obtain ⟨t, -, _, a, k, le, big⟩ := exists_tight j zero_le_one p
  refine ⟨a, ⟨_, k.1⟩, fun y => dist (rg (b y)) (N y) + ((b y).rank - lenIn 0 1 (a y)), by fun_prop, ?_, ?_, ?_⟩
  · simp only [Weight.map_add, Weight.map_sub]; simp only [Frames.List.rank, Frames.List.length] at big; linarith
  · simp only [dist_eq_excess_add_excess, Weight.map_add, Weight.map_sub]
    exact congr($((Approx.val j.1).mean_excess_move T keeps.le h keeps.mem) + $(h.mean_excess_move T keeps.le (.val j.1) keeps.mem) + ($(T.rank_move j.1 g) - $(keeps.length 1 ⟨_, k.1⟩)))
  filter_upwards [le, deep_of_flat k.vanishes] with y le d f
  have sub : (a y).lattice ≤ lat (rg (b y)) := le_lat_iff.2 ⟨by simpa using span.mono (le f), Bop.deep_iff.1 (d f)⟩
  have := (a y).lattice_within
  refine ⟨d f, fun θ l => ?_⟩
  have x := len_act_le_add (Bop.deep_iff.1 i) l (lat_le_ball (N y)) (Bop.deep_iff.1 (d f))
  have z := len_act_le_add (Bop.deep_iff.1 i) l (Bop.deep_iff.1 (d f)) (lat_le_ball (N y))
  have v := len_eq_of_le_left sub (ball 1)
  grw [len_sup_triangle (X := lat (N y)) (Z := lat (rg (b y))), len_lat_le _ _ zero_le_one] at x
  grw [len_mono_left sub (lat (N y) ⊔ ball 1), len_lat_le _ _ zero_le_one] at z
  rw [len_lat_ball _ zero_le_one] at v; rw [abs_le, dist_eq_excess_add_excess, lenIn_deep (d f), Bop.len, Bop.len, Bop.lattice_mul, Bop.rank]
  constructor <;> linarith [exc_nonneg (N y) (rg (b y)), exc_nonneg (rg (b y)) (N y), len_nonneg (lat (rg (b y))) ((a y).lattice ⊔ ball 1)]

theorem Keeps.tails_unit {N : Y.Pt → K.Sub Unit} {e : Bop K} (h : Approx Y 𝓕 N) (i : Deep 0 e) (l : e.rank ≤ r) (p : 0 < m) (q : 0 < γ) {f : ℝ → _ → ℝ}
    (eq : ∀ θ y, len ((Bop.val e).act (lat (N y))) (ball θ) = f θ y) (many : m ≤ Y.gauss.mean.prob {y | r - γ ≤ f 1 y}) :
    m / 4 ≤ Y.gauss.mean.prob {y | r / 2 - (2 + 32 / m) * γ ≤ f 1 (T.move g y) - f 2⁻¹ (T.move g y)} := by
  obtain o | o := le_total r (4 * γ)
  · refine le_trans (by linarith) (many.trans (Weight.prob_mono _ fun y _ => ?_))
    have := len_mono_right ((Bop.val e).act (lat (N (T.move g y)))) (ball_le_ball two_inv_lt_one.le) ((e.act_within (.of_le (lat_le_ball _))).trans (by within))
    simp only [eq] at this; have : 0 < 32 / m * γ := by positivity
    rw [Set.mem_ofPred]; linarith
  have r0 : 0 < r := by linarith
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, k * (4 * γ) ≤ r ∧ r ≤ 2 * k * (4 * γ) := ⟨⌊r / (4 * γ)⌋₊, (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)),
    (div_le_iff₀ (by positivity)).1 (by linarith [Nat.div_two_lt_floor ((one_le_div (by positivity)).2 o)])⟩
  obtain ⟨a, ring, d, bd, small, same, near⟩ := keeps.exists_near h i (show 0 < m * γ / 64 by positivity)
  have rank (y) := (e.rank_mul_le_left (a y)).trans l
  obtain ⟨b, ring, H⟩ := exists_power (θ := 2⁻¹) (mul_mem (const_ring e) ring) rank r0 (by simp) k
  simp only [eq, abs_le] at near; simp only [Pi.mul_apply] at H
  have low := Y.gauss.mean.mono_ae (f := fun y => {y | r - γ ≤ f 1 y}.indicator (fun _ => 1) y / 4) (g := fun y => lenIn 0 2⁻¹ (b y) / r ^ k + d y / γ) <| by
    filter_upwards [ae_flat.mp (Y.gauss.ae_le near)] with y ⟨deep, near⟩
    obtain ⟨x, -, -, big⟩ := H y (i.mul deep)
    obtain ⟨u, v⟩ := near 1 le_rfl; have d0 : 0 ≤ d y := by linarith
    rw [lenIn_deep x, Set.indicator_apply]; split_ifs with s; swap; · have := (b y).len_nonneg 2⁻¹; rw [zero_div]; positivity
    have t := ((e * a y).len_sub_len_mem two_inv_lt_one.le).2
    grw [Bop.count_le_rank, rank] at t
    grw [← big, mul_div_cancel_left₀ _ (by positivity), ← show r / 2 - γ - d y ≤ (e * a y).len 2⁻¹ by rw [Set.mem_ofPred] at s; linarith]
    field_simp; nlinarith [mul_le_mul_of_nonneg_right lo d0, mul_le_mul_of_nonneg_right lo q.le, mul_nonneg r0.le d0]
  have up := Y.gauss.mean.mono_ae (f := fun y => lenIn 0 2⁻¹ (b (T.move g y)) / r ^ k) (g := fun y =>
      {y | r / 2 - (2 + 32 / m) * γ ≤ f 1 (T.move g y) - f 2⁻¹ (T.move g y)}.indicator (fun _ => 1) y / 2 + d (T.move g y) / γ + m / 16) <| by
    filter_upwards [keeps.flat.mp (Y.gauss.ae_le (T.tendsto_move g near))] with y ⟨deep, near⟩
    simp only [Set.indicator_apply, Set.mem_ofPred]; generalize T.move g y = y at *
    obtain ⟨x, -, s, -⟩ := H y (i.mul deep)
    obtain ⟨u, v⟩ := near 1 le_rfl; have d0 : 0 ≤ d y / γ := div_nonneg (by linarith) q.le
    have t := ((e * a y).len_sub_len_mem two_inv_lt_one.le).1
    have c0 := div_nonneg ((e * a y).small_count 2⁻¹).nonneg r0.le
    have c1 := pow_le_one₀ (n := k) c0 ((div_le_one r0).2 ((Bop.count_le_rank ..).trans (rank y)))
    grw [lenIn_deep x, s.len_le x (by simp), sub_zero, mul_div_assoc, ← div_pow]
    split_ifs with good; · linarith
    obtain big | big := le_total γ (d y); · linarith [(one_le_div q).2 big]
    have : 8 / m ≤ 1 + k * (1 - (e * a y).count 2⁻¹ / r) := by
      grw [show (e * a y).count 2⁻¹ ≤ r - 2 * (32 / m * γ) by linarith [(near 2⁻¹ two_inv_lt_one.le).2]]; field_simp; nlinarith
    have := (mul_le_mul_of_nonneg_left this (pow_nonneg c0 k)).trans (pow_mul_le c0 k)
    rw [← mul_div_assoc, div_le_one p] at this; linarith
  have E : (Y.gauss.mean fun y => lenIn 0 2⁻¹ (b (T.move g y))) = Y.gauss.mean _ := keeps.length 2⁻¹ ring
  simp only [Weight.map_add, Weight.div_const, Weight.const, Weight.IsMean.mass_eq, same, E] at low up
  have : Y.gauss.mean d / γ ≤ m / 32 := (div_le_iff₀ q).2 (by linarith)
  unfold Weight.prob at many ⊢; linarith

omit keeps in
theorem exists_packed [Nonempty ι] (u : U.Countable) : ∃ (e : Bop K) (c : ℝ), 0 < c ∧ Deep 0 e ∧ e.rank ≤ c * Nat.card ι ∧ ∃ w : Matrix (ι ⊕ ι) Unit (Bop K),
    ∀ _ : Fintype ι, ∀ N, On U N → ∀ θ, len ((Bop.val e).act (lat ((toMap w).preimage N))) (ball θ) = c * len ((lat N).map .fst) (ball θ) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨P⟩ := nonempty_packing (K := K) (ι := ι ⊕ ι) u
  have int {ι κ : Type} [Fintype ι] [Fintype κ] {a : Matrix ι κ (Bop K)} (h : ∀ i j, ‖a i j‖ ≤ 1) : (toMap a).act (ball 0) ≤ ball 0 := Bop.act_toMap_le (by simpa)
  let V := toMap (.of fun (_ : Unit) => P.u); let A := toMap (.of fun (_ : Unit) i => P.u (.inl i)); let B := toMap (.of fun i (_ : Unit) => P.w (.inl i))
  have wu (i j x) : Bop.val (P.w i) (Bop.val (P.u j) x) = if i = j then Bop.val P.q x else 0 := by
    split_ifs with e; exacts [e ▸ congr(Bop.val $(P.w_u i) x), congr(Bop.val $(P.w_u_ne e) x)]
  have uq (i x) : Bop.val (P.u i) (Bop.val P.q x) = Bop.val (P.u i) x := congr(Bop.val $(P.u_q i) x)
  have row {κ : Type} [Fintype κ] (f : κ → Bop K) (x) : toMap (.of fun (_ : Unit) => f) x = ∑ i, Bop.val (f i) fun _ => x i := by ext; simp [Bop.toMap_apply]
  have Aq : A.comp (diag ι (Bop.val P.q)) = A := by ext1; simp only [A, Lin.Map.comp_apply, row, diag_apply]; exact Finset.sum_congr rfl fun _ _ => uq ..
  have iA : A.act (ball 0) ≤ ball 0 := int fun _ _ => P.norm_u _
  have iB : B.act (ball 0) ≤ ball 0 := int fun _ _ => P.norm_w _
  have iE : (A.comp B).act (ball 0) ≤ ball 0 := by grw [act_comp, iB, iA]
  obtain ⟨e, eq⟩ := exists_toMap (.of_le iE)
  replace eq : Bop.val (e () ()) = A.comp B := by rw [← eq]; ext; simp
  refine ⟨e () (), P.q.rank, P.q.rank_nonneg.lt_of_ne' (right_ne_zero_of_mul_eq_one P.rank_q), by rwa [Bop.deep_iff, Bop.lattice, eq], ?_, .of fun i _ => P.w i, fun i N o θ => ?_⟩
  · grw [Bop.rank, Bop.rank, eq, ← Aq, mul_comm, ← Cover.Lengths.rk_diag, Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_comp, Lin.Map.rk_image_le]
    exact rk_mono (Lin.Map.image_mono _ le_top)
  obtain rfl := Subsingleton.elim i this
  have lies : Lies U (lat N) := by sites
  have WV : P.map.comp V = diag _ (Bop.val P.q) := by ext1; simp only [V, Lin.Map.comp_apply, row]; ext (i | i) <;> simp [wu, diag_apply, ite_apply]
  have : lat (P.map.preimage N) = V.act (lat N) := by
    refine le_antisymm (le_of_eq_of_le (b := V.act (P.map.act (lat (P.map.preimage N)))) ?_ (act_mono _ (le_inf ?_ ((act_mono _ (lat_le_ball _)).trans (int fun _ _ => P.norm_w _)))))
      (le_inf ?_ ((act_mono _ (lat_le_ball _)).trans (int fun _ _ => P.norm_u _)))
    · rw [← act_comp, show V.comp P.map = 1 from Lin.Map.ext fun x => by simpa only [V, Lin.Map.comp_apply, row, P.map_apply, map_sum, Lin.Map.sum_apply] using! congr(Bop.val $P.sum x), act_one]
    · rw [act_le_iff, preact_sub]; exact lat_le_sub _
    grw [← preact_sub, ← act_le_iff, ← act_comp, WV, diag_le_self P.on_q P.norm_q lies, lat_le_sub]
  have M := map_le_ball .fst (lat_le_ball N)
  have L : Lies U ((lat N).map .fst) := by sites
  have BV : B.comp V = (diag ι (Bop.val P.q)).comp (.ofMat .fst) := by ext x i; simpa [B, diag_apply, Bop.toMap_apply] using congr($WV x (.inl i))
  have BA : B.comp A = diag ι (Bop.val P.q) := by ext1; simp only [A, Lin.Map.comp_apply, row, map_sum]; ext; simp [B, Bop.toMap_apply, wu, diag_apply, ite_apply]
  rw [← Packing.map, this, eq, act_comp, ← act_comp V, BV, act_comp, act_ofMat, ← len_diag_proj P.on_q P.norm_q P.q_q L (.of_le M)]
  refine (len_act_ball_le iA ((diag_le_self P.on_q P.norm_q L).trans M)).antisymm ?_
  rw [← act_comp, Aq, ← BA, act_comp]; exact len_act_ball_le iB ((act_mono _ M).trans iA)

theorem Keeps.tails {A : Y.Pt → K.Sub ι} {L : K.Mod ι} (h : Approx Y 𝓕 A) (u : U.Countable) (o : ∀ y, On U (A y)) (l : L ≤ ball 0) (p : 0 < m) (q : 0 < γ)
    (many : m ≤ Y.gauss.mean.prob {y | len L (ball 1 ⊔ sub (A y)) ≤ γ}) :
    m / 4 ≤ Y.gauss.mean.prob {y | len L (ball 2⁻¹ ⊔ sub (A (T.move g y))) ≤ (2 + 32 / m) * γ} := by
  cases isEmpty_or_nonempty ι
  · exact le_trans (by linarith) (many.trans (Weight.prob_mono _ fun y _ => (len_of_le fun x _ => Subsingleton.elim 0 x ▸ zero_mem _).trans_le (by positivity)))
  have := Fintype.ofFinite ι
  obtain ⟨α, rfl⟩ := exists_act_ball (.of_le l)
  obtain ⟨Φ, eq⟩ := exists_toMap (f := α.comp (.ofMat .fst) - (scalarMap 1).comp (.ofMat (.snd : Mat (ι ⊕ ι) ι)))
    ((act_sub_le ..).trans_within (by simp only [act_comp, act_ofMat, ball_map_fst, ball_map_snd, act_scalarMap]; within))
  obtain ⟨V, v, on⟩ := exists_on (toMap Φ).graph
  obtain ⟨e, c, c0, deep, rank, w, H⟩ := exists_packed (K := K) (ι := ι) (u.union v)
  let Q (y) := α.submodulePreimage (ball 1 ⊔ sub (A y))
  have M (y) : (lat ((toMap Φ).preimage (A y))).map .fst = ball 0 ⊓ Q y := by
    ext x; rw [mem_map_fst, lat, ← preact_sub, ← ball_prod, eq]
    rw [Lin.Sub.mem_inf, mem_preact, show (ball 1 : K.Mod ι) = (scalarMap 1).act (ball 0) by simp, Lin.Sub.mem_sup]
    simp only [mem_act, ← eq_sub_iff_add_eq']
    simp [Lin.Sub.Rel, mem_preact, -preact_sub, -ball_prod]; tauto
  have slab (y) {s} (k : s ≤ 1) : len (α.act (ball 0)) (ball (1 - s) ⊔ sub (A y)) = (1 - s) * Nat.card ι - len (ball s ⊓ Q y) (ball 1) := by
    have := act_ball_le l s
    rw [← len_ball_ball (K := K) k, len_eq_of_le_right (ball s) (show ball 1 ≤ Q y from act_le_iff.1 (le_sup_of_le_left (act_ball_le l 1))), add_sub_cancel_right,
      ← len_act_eq _ _ _ (by within), ← len_twist s (α.act (ball 0)) _, ← act_ball]; simp
  have ap := h.preimage (g := (Φ * w).map fun c _ => c) (D := 0) fun _ _ => Y.const_mem _
  refine (keeps.tails_unit ap deep rank p (mul_pos c0 q) (f := fun θ y => c * len (ball 0 ⊓ Q y) (ball θ)) (fun θ y => ?_)
    (many.trans (Weight.prob_mono _ fun y k => ?_))).trans (Weight.prob_mono _ fun y k => ?_)
  · rw [← M, ← H _ _ (by have := o y; sites), ← toMap_eq, ← Lin.Map.preimage_comp, ← Bop.toMap_mul]; rfl
  · have := slab y zero_le_one
    simp only [Set.mem_ofPred, sub_zero] at *; nlinarith
  have := slab (T.move g y) two_inv_lt_one.le
  rw [Set.mem_ofPred, len_eq_of_le_right (ball 0 ⊓ Q _) (ball_le_ball two_inv_lt_one.le), inf_right_comm, ball_inf_ball, max_eq_right (by simp)] at k
  rw [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num] at this
  exact this.trans_le (le_of_mul_le_mul_left (by linarith) c0)

end SteinbergForms.Atom
