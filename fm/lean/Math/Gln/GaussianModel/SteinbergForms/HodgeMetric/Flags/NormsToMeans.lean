import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Heights
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups
open scoped BigOperators

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] {T : Y.Toric G} (v : Y.Vertex)
  {D F : Divisor n} {a : Y.Pt → Bop K} {s t θ ε κ γ : ℝ}

def share (t : ℝ) (a : Y.Pt → Bop K) : ℝ := v.mean fun y => (a y).count t

theorem count_mem (t) (c : Bop K) : c.count t ∈ Set.Icc 0 1 := ⟨c.count_nonneg t, (c.count_le_rank t).trans c.rank_le_one⟩

@[fun_prop] theorem bdd_count (t) (a : Y.Pt → Bop K) : Bdd fun y => (a y).count t := .of_le (fun _ => (count_mem ..).1) fun _ => (count_mem ..).2

theorem share_mem (t a) : share v t a ∈ Set.Icc 0 1 := v.mean.mem_Icc fun _ => count_mem ..

theorem le_length (a) (l : s ≤ t) : (t - s) * share v s a ≤ v.length s t a := by
  rw [share, ← v.mean.const_mul]
  exact v.mean.mono' (by fun_prop) (by fun_prop) fun _ => mul_rk_lead_le _ l

theorem length_le (a) (l : s ≤ t) : v.length s t a ≤ (t - s) * share v t a := by
  rw [share, ← v.mean.const_mul]
  exact v.mean.mono' (by fun_prop) (by fun_prop) fun _ => le_mul_rk_lead _ l

theorem length_anti (a t) (l : θ ≤ s) : v.length s t a ≤ v.length θ t a :=
  v.mean.mono' (by fun_prop) (by fun_prop) fun _ => by unfold lenIn; gcongr

theorem le_count_mul {S} {c d : Bop K} (o : c.On Sᶜ) (p : d.On S) (s t) : c.count s * d.count t ≤ (c * d).count (s + t) := by
  have x := o.lattice; have y := p.lattice
  simp only [Bop.count, o.lattice_mul p disjoint_compl_left]
  exact (Indep.rk_inf (by sites)).ge.trans (rk_mono (inf_le_lead_mul s t))

theorem count_mul_le {S : Set Site} {c d : Bop K} (k : S.Countable) (o : c.On Sᶜ) (p : d.On S) (h : c.Deep 0) (s t) :
    (c * d).count t ≤ c.count s * d.count t + d.count (t - s) := by
  obtain ⟨e, o', q, r, l⟩ := (c.small_count s).exists_left_off k o
  rw [show c * d = e * d * c + (1 - e) * c * d by rw [mul_assoc e, ← o.commute p disjoint_compl_left]; noncomm_ring]
  refine (Bop.count_add_le ..).trans (add_le_add ((h.count_mul_right (t := t) _).trans ?_) (l.count_mul_left _))
  rw [q.count_mul o' p disjoint_compl_left]
  exact mul_le_mul_of_nonneg_right r (d.count_nonneg t)

theorem exists_product (g : γ ∈ Set.Ioc 0 1) {k : ℕ} (f : Fin k → Y.Pt → Bop K) (h : ∀ i, v.Integral D (f i)) :
    ∃ A, v.Integral (k • D) A ∧ Off Y.sites A ∧ (∀ y θ, ∏ i, (f i y).count θ ≤ (A y).count (k * θ)) ∧
      ∀ y, (∀ i, (f i y).Deep 0) → ∀ θ > 0, ∀ x, γ ^ x * (A y).count (x * θ) ≤ ∏ i, ((f i y).count θ + γ) := by
  have g0 := g.1
  induction k with
  | zero =>
    refine ⟨1, by simpa using .one, .one, by simp [Bop.count], fun y _ θ p x => ?_⟩
    obtain l | l := lt_or_ge x 0
    · simp [Bop.count, mul_neg_of_neg_of_pos l p]
    · simpa [Bop.count, mul_nonneg l p.le] using Real.rpow_le_one g0.le g.2 l
  | succ k ih =>
    obtain ⟨A, m, o, lo, hi⟩ := ih (fun i => f i.succ) fun _ => h _
    obtain ⟨S, c, s⟩ := Y.exists_on m.mem
    obtain ⟨π, o'⟩ := Y.exists_off (Y.countable.union c) (h 0).mem
    refine ⟨π • f 0 * A, ((h 0).perm π).mul m (succ_nsmul' ..).symm, o'.left.mul o, fun y θ => ?_, fun y d θ p x => ?_⟩
    · rw [Fin.prod_univ_succ, Nat.cast_succ, add_one_mul, add_comm _ θ]
      refine le_trans ?_ (le_count_mul (o'.right y) (s y) ..)
      simpa using mul_le_mul_of_nonneg_left (lo y θ) ((f 0 y).count_nonneg θ)
    · have := hi y (fun _ => d _) θ p (x - 1)
      rw [Real.rpow_sub_one g0.ne', div_mul_eq_mul_div, div_le_iff₀ g0, sub_one_mul] at this
      grw [Fin.prod_univ_succ, Pi.mul_apply, count_mul_le c (o'.right y) (s y) ((d 0).perm π) θ, Pi.smul_apply, Bop.count_perm]
      linarith [mul_le_mul_of_nonneg_left (hi y (fun _ => d _) θ p x) ((f 0 y).count_nonneg θ)]

variable (T) in
theorem integral_move (g : G) (h : Y.gauss.Integral D a) : Y.gauss.Integral D (a ∘ T.move (g, 1)) := by
  refine ((Y.gauss.vanishes_iff_length ?_).2 fun s => ?_).integral
  · simpa [← Function.id_def] using T.move_mem (g, 1) h.mem
  · refine .trans ?_ ((Y.gauss.vanishes_iff_length h.mem).1 h.vanishes s)
    simpa [T.vertex_zero] using T.length_move (g, 1) 1 0 s _ h.mem

def window (θ : ℝ) (c : Bop K) : ℝ := θ⁻¹ * lenIn θ (2 * θ) c

theorem window_mem (p : 0 < θ) (c : Bop K) : window θ c ∈ Set.Icc (c.count θ) (c.count (2 * θ)) := by
  have l : θ ≤ 2 * θ := by linarith
  exact ⟨(le_inv_mul_iff₀ p).2 (le_of_eq_of_le (by unfold Bop.count; ring) (mul_rk_lead_le _ l)),
    (inv_mul_le_iff₀ p).2 ((le_mul_rk_lead _ l).trans_eq (by unfold Bop.count; ring))⟩

theorem window_mem_unit (p : 0 < θ) (c : Bop K) : window θ c ∈ Set.Icc 0 1 := Set.Icc_subset_Icc (count_mem ..).1 (count_mem ..).2 (window_mem p c)

@[fun_prop] theorem bdd_window (θ) (a : Y.Pt → Bop K) : Bdd fun y => window θ (a y) := by unfold window; fun_prop

theorem exists_translates (E : T.Ergodic) (h : a ∈ Y.forms D) (k : ℕ) (p : 0 < ε) : ∃ (m : ℕ) (g : Fin (m + 1) → G), ∀ b r, ∀ θ > 0, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    |(𝔼 u : Fin k → Fin (m + 1), (T.vertex b r).mean fun y => ∏ i, (window θ (a (T.move (g (u i), 1) y)) + γ)) -
      ((T.vertex b r).mean (fun y => window θ (a y)) + γ) ^ k| ≤ ε := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p (k * 2 ^ (k - 1))
  obtain ⟨m, g, e⟩ := E δ d
  refine ⟨m, g, fun b r θ t γ c => ?_⟩
  replace e := e b r D a h θ (2 * θ)
  generalize T.vertex b r = v at e
  have bdd : Bdd fun y => 𝔼 u : Fin k → Fin (m + 1), ∏ i, (window θ (a (T.move (g (u i), 1) y)) + γ) := by
    simp only [Finset.expect_eq_sum_div_card]; fun_prop
  have two {x : ℝ} (h : x ∈ Set.Icc 0 1) : |x + γ| ≤ 2 := abs_le.2 ⟨by linarith [h.1, c.1], by linarith [h.2, c.2]⟩
  rw [show (𝔼 u : Fin k → Fin (m + 1), v.mean fun y => ∏ i, (window θ (a (T.move (g (u i), 1) y)) + γ)) =
    v.mean fun y => 𝔼 u : Fin k → Fin (m + 1), ∏ i, (window θ (a (T.move (g (u i), 1) y)) + γ) by
      simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]; rw [v.mean.const_mul, v.mean.map_sum],
    show (v.mean (fun y => window θ (a y)) + γ) ^ k = v.mean fun _ => (v.mean (fun y => window θ (a y)) + γ) ^ k by simp]
  refine (v.mean.abs_sub_le bdd).trans ((v.mean.mono' (by fun_prop) (g := fun y => k * 2 ^ (k - 1) * θ⁻¹ *
    |(∑ j, lenIn θ (2 * θ) (a (T.move (g j, 1) y))) / (m + 1) - v.length θ (2 * θ) a|) (by fun_prop) fun y => ?_).trans ?_)
  · rw [← Fintype.piFinset_univ, ← Finset.expect_pow _ fun j => window θ (a (T.move (g j, 1) y)) + γ, Finset.expect_add_distrib, Fintype.expect_const]
    grw [abs_pow_sub_pow_le, two ⟨Finset.expect_nonneg fun _ _ => (window_mem_unit t _).1, Finset.expect_le Finset.univ_nonempty fun _ _ => (window_mem_unit t _).2⟩,
      two (v.mean.mem_Icc fun y => window_mem_unit t (a y))]
    simp only [window, ← Finset.mul_expect]
    rw [v.mean.const_mul, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 t)]
    exact le_of_eq (by simp [Finset.expect_eq_sum_div_card, Frames.List.length]; ring)
  · grw [v.mean.const_mul, e, ← l, abs_of_pos (by linarith)]
    exact le_of_eq (by field_simp; ring)

omit [SteinbergRankThree.Datum] in
theorem gens_le_sum {ι α : Type} [Finite ι] (S : Finset α) (X : α → K.Mod ι) {M : K.Mod ι} (w : M ≲ ball 0) (Z) :
    gens M Z ≤ ∑ b ∈ S, gens M (X b) + gens (M ⊓ S.inf X) Z := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons b S _ ih =>
    have := gens_triangle (M ⊓ S.inf X) (M ⊓ S.inf X ⊓ X b) Z
    rw [gens_inf] at this
    rw [Finset.sum_cons, Finset.inf_cons, inf_comm (X b), ← inf_assoc]
    linarith [gens_mono (inf_le_left : M ⊓ S.inf X ≤ M) (le_refl (X b))]

variable (T) in
def smallAt (F : Divisor n) (S : Finset SL(n, ℚ_[ℓ])) (r : SL(n, ℚ_[ℓ]) → Fin 2 → Fin n → ℝ) (t : SL(n, ℚ_[ℓ]) → ℝ) :=
  Y.gauss.lattice F ⊓ S.inf fun b => twist (t b) ((T.vertex b (r b)).lattice F)

variable [n.AtLeastTwo]

theorem weyl {S r t} (m : Y.gauss.Integral (F - D) a) (o : Off Y.sites a) (d : 0 ≤ deg (F - D)) (z : Y.gauss.height (F - D) = 0) (p : 0 < θ)
    (h : ∀ b ∈ S, ToricMetricLe T 1 0 b (r b) ∧ (T.vertex b (r b)).height (F - D) = 0 ∧ 0 < t b) : rk (Y.frame D) * share Y.gauss θ a ≤
      2 * (2 * rk (Y.frame F) * ∑ b ∈ S, share (T.vertex b (r b)) (2 * t b) a + gens (smallAt T F S r t) (twist (2 * θ) (Y.gauss.lattice F))) := by
  have := rk_nonneg (Y.frame D); have := rk_nonneg (Y.frame F)
  have l := Y.gauss.act_le_lattice m o
  have w := Y.gauss.bounded F
  have x := (Y.gauss.le_len_act m o (2 * θ)).trans (len_le_mul_gens (by positivity) (twist_le_twist le_rfl l))
  grw [Frames.List.depth, z, neg_zero, sub_zero, ← length_anti _ _ _ p.le, ← le_length _ _ (by linarith)] at x
  refine (show _ ≤ 2 * gens ((Y.act D F a).act (Y.gauss.lattice D)) (twist (2 * θ) (Y.gauss.lattice F)) from le_of_mul_le_mul_left (by linarith) p).trans ?_
  grw [gens_le_sum S (fun b => twist (t b) ((T.vertex b (r b)).lattice F)) (l.trans_within w), Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun b s => ?_) (gens_mono (inf_le_inf_right _ l) le_rfl (inf_le_left.trans_within (w.trans_le le_sup_right)))) two_pos.le
  obtain ⟨u, z, q⟩ := h b s
  replace m := u.integral d (T.vertex_zero ▸ m)
  replace u := T.vertex_zero ▸ u.lattice D
  generalize T.vertex b (r b) = v at *
  have l := v.act_le_lattice m o
  have w := v.bounded F
  have x := (mul_gens_le_len ((Y.act D F a).act (v.lattice D)) (twist (t b + t b) (v.lattice F)) q.le).trans (v.len_act_le m o _)
  grw [← twist_twist, gens_twist, Frames.List.depth, z, neg_zero, sub_zero, ← two_mul, length_le _ _ (by positivity)] at x
  exact (gens_mono (act_mono (Y.act D F a) u) le_rfl).trans (le_of_mul_le_mul_left (by linarith) q)

structure Rate (ε κ : ℝ) : Prop where
  pos : 0 < ε
  rate_pos : 0 < κ
  lt : 1 - ε / 2 < (ε / 2) ^ (4 * κ)

omit [SteinbergRankThree.Datum] in
theorem exists_rate (p : 0 < ε) : ∃ κ, Rate ε κ := by
  obtain ⟨κ, k, l⟩ := ((((Real.continuous_const_rpow (half_pos p).ne').comp (continuous_id.const_mul 4)).tendsto' 0 1 (by simp)).eventually_const_lt
    (by linarith : 1 - ε / 2 < 1)).exists_gt
  exact ⟨κ, p, k, l⟩

theorem Rate.exists_power (R : Rate ε κ) (E : T.Ergodic) (S : Finset SL(n, ℚ_[ℓ])) : ∃ k : ℕ, 0 < k ∧ ∀ {D a θ} {r} {Θ : _ → ℝ}, D.Ample → Y.gauss.Integral D a →
    Y.gauss.height D = 0 → 0 < θ → ε ≤ share Y.gauss θ a →
    (∀ b ∈ S, ToricMetricLe T 1 0 b (r b) ∧ (T.vertex b (r b)).height D = 0 ∧ 0 < Θ b ∧ share (T.vertex b (r b)) (Θ b) a + ε ≤ share Y.gauss θ a) →
    rk (Y.frame D) * ε ^ k / 4 ≤ gens (smallAt T ((k + 1) • D) S r fun b => k * κ * Θ b) (twist (4 * k * θ) (Y.gauss.lattice ((k + 1) • D))) := by
  obtain ⟨ε0, κ0, lt⟩ := R
  obtain ε1 | ε1 := lt_or_ge 1 ε
  · exact ⟨1, one_pos, fun _ _ _ _ l => ((l.trans (share_mem ..).2).not_gt ε1).elim⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, ε = 2 * γ := ⟨ε / 2, by ring⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero] at lt
  have γ0 : 0 < γ := by linarith
  have γ1 : 0 < 1 - γ := by linarith
  obtain ⟨k, k0, big⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_const_mul_const_pow_of_lt_one (2 * (n - 1)) (by positivity)
    ((div_lt_one (by positivity)).2 lt)).const_mul (4 * 2 ^ (2 * (n - 1)) * S.card : ℝ)).eventually_le_const (by simp : _ * (0 : ℝ) < 1 / 2))).exists
  refine ⟨k, k0, fun {D a θ r Θ} p m z θ0 l h => ?_⟩
  have R0 := Y.rk_frame_pos p
  obtain ⟨ρ0, ρ1⟩ := share_mem Y.gauss θ a
  have := rk_nonneg (Y.frame ((k + 1) • D))
  set η := gens (smallAt T ((k + 1) • D) S r fun b => k * κ * Θ b) (twist (4 * k * θ) (Y.gauss.lattice ((k + 1) • D)))
  set C := 4 * rk (Y.frame ((k + 1) • D)) / (γ ^ (4 * κ)) ^ k with hC
  have C0 : 0 ≤ C := by positivity
  suffices key : rk (Y.frame D) * share Y.gauss θ a ^ k ≤ C * (S.card * (share Y.gauss θ a * (1 - γ)) ^ k) + 2 * η by
    have : rk (Y.frame ((k + 1) • D)) ≤ (2 * k) ^ (2 * (n - 1)) * rk (Y.frame D) := by
      rw [Y.rk_frame, ← Nat.cast_smul_eq_nsmul ℝ, Divisor.volume_smul (by positivity), mul_left_comm, ← Y.rk_frame]
      gcongr; norm_cast; omega
    grw [hC, this] at key
    grw [l]
    have := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ rk (Y.frame D) * share Y.gauss θ a ^ k)
    simp only [mul_pow, div_eq_mul_inv, inv_pow] at key this
    linarith
  refine le_of_forall_pos_le_add fun e e0 => ?_
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e0 (rk (Y.frame D) + C * S.card)
  obtain ⟨j, g, mix⟩ := exists_translates E m.mem k δ0
  have one (u : Fin k → Fin (j + 1)) : rk (Y.frame D) * Y.gauss.mean (fun y => ∏ i, window θ (a (T.move (g (u i), 1) y))) ≤
      C * (∑ b ∈ S, (T.vertex b (r b)).mean fun y => ∏ i, (window (Θ b / 2) (a (T.move (g (u i), 1) y)) + γ)) + 2 * η := by
    obtain ⟨A, int, o, lo, hi⟩ := exists_product Y.gauss ⟨γ0, by linarith⟩ _ fun i => integral_move T (g (u i)) m
    have d : (k + 1) • D - D = k • D := by module
    have w := weyl (T := T) (S := S) (r := r) (t := fun b => k * κ * Θ b) (θ := k * (2 * θ)) (F := (k + 1) • D) (D := D) (by rwa [d]) o
      (by rw [d, map_nsmul]; exact nsmul_nonneg p.nonneg k) (by simp [d, z]) (by positivity) fun b s =>
        ⟨(h b s).1, by simp [d, (h b s).2.1], by have := (h b s).2.2.1; positivity⟩
    rw [show 2 * (k * (2 * θ)) = 4 * k * θ by ring, mul_add] at w
    refine le_trans (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono' (by fun_prop) (by fun_prop) fun y => le_trans ?_ (lo y _)) R0.le) (w.trans (add_le_add ?_ le_rfl))
    · gcongr; exacts [fun _ _ => (window_mem_unit θ0 _).1, (window_mem θ0 _).2]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun b s => ?_
    obtain ⟨le, z, Θ0, -⟩ := h b s
    suffices (γ ^ (4 * κ)) ^ k * share (T.vertex b (r b)) (2 * (k * κ * Θ b)) A ≤ _ from le_of_eq_of_le (by rw [hC]; field_simp; ring) (mul_le_mul_of_nonneg_left this C0)
    rw [share, ← Weight.const_mul, ← Real.rpow_mul_natCast γ0.le, show 2 * (k * κ * Θ b) = 4 * κ * k * (Θ b / 2) by ring]
    refine Weight.mono_ae _ ((eventually_all.2 fun i => (le.integral p.nonneg (T.vertex_zero ▸ integral_move T (g (u i)) m)).vanishes.ae).mono fun y x => ?_)
    refine (hi y (fun i => Bop.deep_iff.2 (by simpa [z] using x i)) _ (half_pos Θ0) _).trans ?_
    gcongr; exacts [fun _ _ => add_nonneg (Bop.count_nonneg ..) γ0.le, (window_mem (half_pos Θ0) _).1]
  have avg := Finset.expect_le_expect (s := .univ) fun u _ => one u
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_sum_comm] at avg
  have lo := (abs_sub_le_iff.1 (mix 1 0 θ θ0 0 (by simp))).2
  simp only [T.vertex_zero, add_zero] at lo
  have : share Y.gauss θ a ^ k ≤ Y.gauss.mean (fun y => window θ (a y)) ^ k :=
    pow_le_pow_left₀ ρ0 (Y.gauss.mean.mono' (by fun_prop) (by fun_prop) fun _ => (window_mem θ0 _).1) k
  grw [Finset.sum_le_card_nsmul S _ ((share Y.gauss θ a * (1 - γ)) ^ k + δ) fun b s => ?_, nsmul_eq_mul] at avg
  · nlinarith
  obtain ⟨-, -, Θ0, x⟩ := h b s
  have : (T.vertex b (r b)).mean (fun y => window (Θ b / 2) (a y)) ≤ share (T.vertex b (r b)) (Θ b) a :=
    Weight.mono' _ (by fun_prop) (by fun_prop) fun _ => (window_mem (half_pos Θ0) _).2.trans_eq (by congr 1; ring)
  have := pow_le_pow_left₀ (b := share Y.gauss θ a * (1 - γ)) (add_nonneg ((T.vertex b (r b)).mean.mem_Icc fun y => window_mem_unit (half_pos Θ0) (a y)).1 γ0.le) (by nlinarith) k
  linarith [(abs_sub_le_iff.1 (mix b (r b) _ (half_pos Θ0) γ ⟨γ0.le, by linarith⟩)).1]

end SteinbergForms.Cover.Flags
