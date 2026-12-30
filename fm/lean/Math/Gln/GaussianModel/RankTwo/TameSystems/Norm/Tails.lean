import Gln.GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation
import Gln.GaussianModel.MaassForms.Variety.Degree.EvenSystems

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y K : ∀ n, Sys (Ω n)} {N A N' A' : ∀ n, (Ω n).Sub Unit} {a : Fin 2 → ℝ} {i : Fin 2} {u v c σ : ℝ}
  {B B' : ∀ n, ((𝓕.term n).height i).L.Sub Unit}

theorem _root_.Maass.Norms.exists_reps (X : ∀ n, Sys (Ω n)) : ∃ N A : ∀ n, (Ω n).Sub Unit, (fun n => sys (N n) (A n)) = X :=
  ⟨_, _, funext fun n => (X n).sys_source⟩

theorem Rational.of_skew_eq (y : 𝓕.Rational Y) (x : 𝓕.Over X)
    (h : ∀ᶠ n in 𝓕.𝒰, ∀ i u v, 0 ≤ u → 0 ≤ v → Norms.skew ((𝓕.term n).height i) (X n) u v = Norms.skew ((𝓕.term n).height i) (Y n) u v) :
    𝓕.Rational X ∧ 𝓕.deg X = 𝓕.deg Y ∧ ∀ s i u, 0 ≤ u → 𝓕.sideTail s X i u = 𝓕.sideTail s Y i u := by
  have e (i) {u v} (p : 0 ≤ u) (q : 0 ≤ v) : 𝓕.skew X i u v = 𝓕.skew Y i u v :=
    𝓕.lim_congr (h.mono fun n h => congrArg (· / _) (h i _ _ (𝓕.mul_unit_nonneg_for_price p n) (𝓕.mul_unit_nonneg_for_price q n)))
  have t (i) (m : ℕ) : 𝓕.tilt X i m = 𝓕.tilt Y i m := by simpa using e i m.cast_nonneg m.cast_nonneg
  have d : 𝓕.deg X = 𝓕.deg Y := funext fun i => by simp only [deg, t]
  refine ⟨⟨x, by simpa only [t] using y.bdd⟩, d, fun s i u p => ?_⟩
  rw [sideTail, sideTail, d, iSup_congr fun m : ℕ => e i (cond_nonneg s p m.cast_nonneg) (cond_nonneg s m.cast_nonneg p)]

theorem sideTail_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) (s) : 𝓕.sideTail s X = 𝓕.sideTail s Y := by
  have : 𝓕.skew X = 𝓕.skew Y := by ext i u v; exact 𝓕.lim_congr (e.mono fun n e => by rw [e])
  unfold sideTail; rw [this, deg_congr e]

theorem upper_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.upper X = 𝓕.upper Y := sideTail_congr e true
theorem lower_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.lower X = 𝓕.lower Y := sideTail_congr e false

theorem Rational.isTail (x : 𝓕.Rational X) (s i) : IsTail (𝓕.sideTail s X i) := ⟨x.sideTail_nonneg s i, fun p l =>
  (sub_le_sub_iff_left _).1 <| le_of_tendsto_of_tendsto' (x.tendsto_sideTail s i p) (x.tendsto_sideTail s i (p.trans l)) fun m =>
    x.over.skew_mono i (cond_nonneg s p m.cast_nonneg) (cond_nonneg s m.cast_nonneg p) (cond_le s l le_rfl) (cond_le s le_rfl l)⟩

@[simp] theorem sideTail_zero (s X i) : 𝓕.sideTail s X i 0 = 𝓕.deg X i := by
  have (m : ℕ) : 𝓕.skew X i (cond s 0 m) (cond s (m : ℝ) 0) = 0 := (𝓕.lim_congr (.of_forall fun n => by
    have p := 𝓕.mul_unit_nonneg_for_price m.cast_nonneg n
    generalize ((𝓕.term n).height i).emb ((X n).source ⊓ (X n).kernel) = A
    cases s
    · simp [le_antisymm (by simpa [excess_eq_rank_sub_rank_inf₂] using skewHt_le p le_rfl Bdl.bot A) (skewHt_nonneg p le_rfl A)]
    · simp [le_antisymm (by simpa [excess_eq_rank_sub_rank_inf₂] using skewHt_le le_rfl p Bdl.top A) (skewHt_nonneg le_rfl p A)])).trans (𝓕.lim_const 0)
  simp only [sideTail, this, ciSup_const, sub_zero]

@[simp] theorem upper_zero (X i) : 𝓕.upper X i 0 = 𝓕.deg X i := sideTail_zero true X i
@[simp] theorem lower_zero (X i) : 𝓕.lower X i 0 = 𝓕.deg X i := sideTail_zero false X i

theorem Rational.upper_nonneg (x : 𝓕.Rational X) (i) (p : 0 ≤ u) : 0 ≤ 𝓕.upper X i u := x.sideTail_nonneg true i p
theorem Rational.lower_nonneg (x : 𝓕.Rational X) (i) (p : 0 ≤ u) : 0 ≤ 𝓕.lower X i u := x.sideTail_nonneg false i p
theorem Rational.upper_anti (x : 𝓕.Rational X) (i) (p : 0 ≤ u) (l : u ≤ v) : 𝓕.upper X i v ≤ 𝓕.upper X i u := (x.isTail true i).anti p l
theorem Rational.lower_anti (x : 𝓕.Rational X) (i) (p : 0 ≤ u) (l : u ≤ v) : 𝓕.lower X i v ≤ 𝓕.lower X i u := (x.isTail false i).anti p l
theorem Rational.upper_le_sub (x : 𝓕.Rational X) (i) (p : 0 ≤ u) : 𝓕.upper X i u ≤ 𝓕.deg X i - 𝓕.tilt X i u := x.sideTail_le_sub true i p
theorem Rational.lower_le_sub (x : 𝓕.Rational X) (i) (p : 0 ≤ u) : 𝓕.lower X i u ≤ 𝓕.deg X i - 𝓕.tilt X i u := x.sideTail_le_sub false i p

theorem Rational.tail_nonneg (x : 𝓕.Rational X) (p : 0 ≤ u) : 0 ≤ 𝓕.tail X u :=
  Finset.sum_nonneg fun i _ => (x.upper_nonneg i p).trans (x.upper_le_sub i p)

theorem Over.tail_anti (x : 𝓕.Over X) (p : 0 ≤ u) (l : u ≤ v) : 𝓕.tail X v ≤ 𝓕.tail X u :=
  Finset.sum_le_sum fun i _ => sub_le_sub_left (x.tilt_mono i p l) _

theorem Rational.tendsto_tail (x : 𝓕.Rational X) : Tendsto (𝓕.tail X) atTop (𝓝 0) := by
  unfold tail; simpa only [sub_self, Finset.sum_const_zero] using tendsto_finsetSum .univ fun i _ => (x.tendsto_deg i).const_sub (𝓕.deg X i)

theorem Rational.tendsto_upper (x : 𝓕.Rational X) (i) : Tendsto (𝓕.upper X i) atTop (𝓝 0) :=
  squeeze_zero' ((eventually_ge_atTop 0).mono fun _ => x.upper_nonneg i) ((eventually_ge_atTop 0).mono fun _ => x.upper_le_sub i)
    (by simpa using (x.tendsto_deg i).const_sub (𝓕.deg X i))

theorem Rational.sideTail_le_of_moves (x : 𝓕.Rational X) (s i) (p : 0 ≤ u) (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, letI e := ((𝓕.term n).height i).emb
    ∃ N A B, sys N A = X n ∧ IsSubbundlePair B (e N) ∧ dist B (e N ⊓ e A) ≤ ε * exc N A ∧ tailHt s B (e N) (u * 𝓕.unit n) ≤ (c + ε) * 𝓕.unit n * exc N A) :
    𝓕.sideTail s X i u ≤ c := by
  obtain ⟨ε, e, t, h⟩ := exists_slow_pos h
  obtain ⟨N, h⟩ := Filter.skolem.1 h
  obtain ⟨A, h⟩ := Filter.skolem.1 h
  obtain ⟨B, h⟩ := Filter.skolem.1 h
  have eq := h.mono fun _ h => h.1.symm
  rw [sideTail_congr eq]
  refine IsMove.sideTail_le (B := B) ⟨h.mono fun _ h => h.2.1, squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..))
    (h.mono fun n h => div_le_of_le_mul₀ (exc_nonneg ..) (e n).le h.2.2.1) t⟩ (x.congr eq) s p (by simpa using t.const_add c) ?_
  filter_upwards [h, (x.congr eq).over] with n h o
  rw [div_le_iff₀ (𝓕.unit_pos n), div_le_iff₀ (Sys.over_sys.1 o).2.2]
  exact h.2.2.2

theorem IsMove.mass (b : 𝓕.IsMove N A i B) (x : 𝓕.Over fun n => sys (N n) (A n)) :
    Tendsto (fun n => (rk (((𝓕.term n).height i).emb (N n)) - rk (B n)) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (Eventually.mono x fun n o => ?_) b.near)
  obtain ⟨c, a, r⟩ := Sys.over_sys.1 o
  have f := (𝓕.term n).le c
  grw [Real.dist_eq, div_sub_one r.ne', abs_div, abs_of_pos r, dist_comm, ← abs_rk_sub_le]
  rw [← PHom.map_inf _ f a]
  simp only [PartialRankEmbedding.rk_eq _ f, PartialRankEmbedding.rk_eq _ ((𝓕.field n).inf f a), excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left, le_rfl]

theorem IsBest.ht (b : 𝓕.IsBest N A i B) : Tendsto (fun n => ht (B n) / exc (N n) (A n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.deg (fun n => sys (N n) (A n)) i)) := by
  refine (sideTail_zero (𝓕 := 𝓕) .. ▸ b.tails false le_rfl).congr' (b.subq.mono fun n s => ?_)
  have := h0_sub_h1 ⊥ (B n) 0
  rw [(slopesLe_bot _).h0_eq (isSubbundlePair_bot s.1) (by simp)] at this
  simp_all [tailHt]

theorem Rational.upper_le_add (x : 𝓕.Rational X) (i) (p : 0 ≤ u) (l : u ≤ v) : 𝓕.upper X i u ≤ 𝓕.upper X i v + (v - u) := by
  obtain ⟨N, A, rfl⟩ := exists_reps X
  obtain ⟨B, b⟩ := x.exists_isBest i
  refine (le_of_tendsto_of_tendsto (b.tails true p) ((b.tails true (p.trans l)).add ((b.mass x.over).const_mul (v - u))) ?_).trans_eq (by simp)
  filter_upwards [b.subq] with n s
  have z := 𝓕.unit_pos n
  have r := exc_nonneg (N n) (A n)
  simp only [tailHt, cond]
  grw [h0_le_add s (neg_le_neg (mul_le_mul_of_nonneg_right l z.le))]
  apply le_of_eq; field_simp; ring

theorem Rational.deg_le_upper (x : 𝓕.Rational X) (i) (p : 0 ≤ u) : 𝓕.deg X i ≤ u + 𝓕.upper X i u := by simpa [add_comm] using x.upper_le_add i le_rfl p

theorem Rational.sub_le_upper_add_lower (x : 𝓕.Rational X) (i) (p : 0 ≤ u) : 𝓕.deg X i - 𝓕.tilt X i u ≤ 𝓕.upper X i u + 𝓕.lower X i u := by
  obtain ⟨N, A, rfl⟩ := exists_reps X
  obtain ⟨B, b⟩ := x.exists_isBest i
  refine (le_of_tendsto_of_tendsto (b.ht.sub (x.over.tendsto_tilt i p)) (((b.tails true p).add (b.tails false p)).add (b.near.const_mul u)) ?_).trans_eq (by simp)
  filter_upwards [b.subq, x.over] with n s o
  obtain ⟨c, a, r⟩ := Sys.over_sys.1 o
  have z := 𝓕.unit_pos n
  have q := 𝓕.mul_unit_nonneg_for_price p n
  obtain ⟨Z, d, le, -, e⟩ := exists_tiltHt q (Height.neutral _ c) s.3
  have h₀ := le_h0 s (Bdl.sup d s.1) le_sup_right (sup_le le s.3) (-(u * 𝓕.unit n))
  have h₁ := le_h1 (isSubbundlePair_bot s.1) (Bdl.inf d s.1) bot_le inf_le_right (u * 𝓕.unit n)
  have t := tiltHt_le_add q (B n) (((𝓕.term n).height i).emb (N n) ⊓ ((𝓕.term n).height i).emb (A n))
  rw [dist_eq_rk] at e
  simp only [tailHt, cond, Height.tilt_sys _ ((𝓕.term n).le c) a]
  rw [← mul_div_cancel_right₀ (u * (_ / _)) z.ne']
  linear_combination (h₀ + h₁ + t + e + ht_sup_add_inf d s.1) / exc (N n) (A n) / 𝓕.unit n

theorem Even.upper_eq (x : 𝓕.Even X a) (i) (p : 0 ≤ u) : 𝓕.upper X i u = max (a i - u) 0 := by
  have r := x.rational
  have z : 𝓕.upper X i (a i) ≤ 0 := r.sideTail_le_of_moves true i (x.nonneg i) fun ε e => by
    filter_upwards [x.even i ε e, x.over] with n ⟨B, b, l, d, _, h⟩ o
    have s : IsSubbundlePair B _ := ⟨b, (Height.neutral _ o.1).1, l⟩
    rw [PartialRankEmbedding.exc_apply_apply _ ((𝓕.term n).le o.1) o.2] at d h
    exact ⟨_, _, B, (X n).sys_source, s, d, by simpa [tailHt] using le_of_add_le_of_nonneg_left h (h1_nonneg s _)⟩
  refine le_antisymm ?_ (max_le (by linarith [x.deg_eq ▸ r.deg_le_upper i p]) (r.upper_nonneg i p))
  obtain l | l := le_total u (a i)
  exacts [le_max_of_le_left (by linarith [r.upper_le_add i p l]), le_max_of_le_right ((r.upper_anti i (x.nonneg i) l).trans z)]

theorem Even.lower_eq (x : 𝓕.Even X a) (i) (p : 0 < u) : 𝓕.lower X i u = 0 := by
  refine le_antisymm (x.rational.sideTail_le_of_moves false i p.le fun ε e => ?_) (x.rational.lower_nonneg i p.le)
  filter_upwards [x.even i _ (lt_min e p), x.over] with n ⟨B, b, l, d, g, _⟩ o
  have z := 𝓕.unit_pos n
  have r := exc_nonneg (X n).source (X n).kernel
  rw [PartialRankEmbedding.exc_apply_apply _ ((𝓕.term n).le o.1) o.2] at d
  exact ⟨_, _, B, (X n).sys_source, ⟨b, (Height.neutral _ o.1).1, l⟩, d.trans (by gcongr; simp),
    (g.h1_eq (isSubbundlePair_bot b) (by nlinarith [min_le_right ε u])).trans_le (by positivity)⟩

theorem IsMove.inf (b : 𝓕.IsMove N' A' i B) (y : 𝓕.Over fun n => sys (N' n) (A' n)) (x : 𝓕.Over fun n => sys (N n) (A n)) (s : 0 < σ) (l : ∀ᶠ n in 𝓕.𝒰, N n ≤ N' n)
    (near : Tendsto (fun n => dist (N n ⊓ A n) (N n ⊓ A' n) / exc (N' n) (A' n)) 𝓕.𝒰 (𝓝 0))
    (share : Tendsto (fun n => exc (N n) (A n) / exc (N' n) (A' n)) 𝓕.𝒰 (𝓝 σ)) : 𝓕.IsMove N A i fun n => B n ⊓ ((𝓕.term n).height i).emb (N n) := by
  refine ⟨?_, squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_ (by simpa using (b.near.add near).div share s.ne')⟩ <;>
    filter_upwards [x, y, b.subq, l] with n o o' q l <;> obtain ⟨c, a, r⟩ := Sys.over_sys.1 o
  · exact ⟨Bdl.inf q.1 (Height.neutral _ c).1, (Height.neutral _ c).1, inf_le_right⟩
  obtain ⟨c', a', r'⟩ := Sys.over_sys.1 o'
  have f := (𝓕.term n).le c
  rw [Pi.div_apply, ← add_div, div_div_div_cancel_right₀ r'.ne', ← ((𝓕.term n).height i).emb.dist_eq ((𝓕.field n).inf f a) ((𝓕.field n).inf f a'),
    ((𝓕.term n).height i).emb.map_inf f a, ((𝓕.term n).height i).emb.map_inf f a']
  grw [← Degree.dist_inf_le (B n) _ (((𝓕.term n).height i).emb (N n)), inf_right_comm, inf_eq_right.2 (PHom.mono _ f ((𝓕.term n).le c') l), ← dist_triangle_right]

theorem Rational.upper_near (y : 𝓕.Rational fun n => sys (N' n) (A' n)) (x : 𝓕.Rational fun n => sys (N n) (A n)) (s : 0 < σ) (l : ∀ᶠ n in 𝓕.𝒰, N n ≤ N' n)
    (near : Tendsto (fun n => dist (N n ⊓ A n) (N n ⊓ A' n) / exc (N' n) (A' n)) 𝓕.𝒰 (𝓝 0))
    (share : Tendsto (fun n => exc (N n) (A n) / exc (N' n) (A' n)) 𝓕.𝒰 (𝓝 σ)) (i) (p : 0 ≤ u) :
    σ * 𝓕.upper (fun n => sys (N n) (A n)) i u ≤ 𝓕.upper (fun n => sys (N' n) (A' n)) i u := by
  obtain ⟨B, b⟩ := y.exists_isBest i
  refine (le_div_iff₀' s).1 ((b.inf y.over x.over s l near share).sideTail_le x true p ((b.tails true p).div share s.ne') ?_)
  filter_upwards [x.over, y.over, b.subq, l] with n o o' q l
  obtain ⟨c, -, r⟩ := Sys.over_sys.1 o
  obtain ⟨c', -, r'⟩ := Sys.over_sys.1 o'
  have z := 𝓕.unit_pos n
  have := h0_inf_le q (Height.neutral _ c).1 (-(u * 𝓕.unit n))
  rw [inf_eq_right.2 (PHom.mono _ ((𝓕.term n).le c) ((𝓕.term n).le c') l)] at this
  simp only [tailHt, cond, Pi.div_apply]
  grw [this]
  apply le_of_eq; field_simp

theorem Rational.upper_sub (x : 𝓕.Rational X) (s : 0 < σ) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n))
    (share : Tendsto (fun n => (K n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)) (i) (p : 0 ≤ u) : σ * 𝓕.upper K i u ≤ 𝓕.upper X i u := by
  have r : 𝓕.Rational K := (x.of_share (half_pos s) (by
    filter_upwards [k, x.over, share.eventually_const_le (half_lt_self s)] with n k o l using ⟨k, (le_div_iff₀ o.pos).1 l⟩)).1
  obtain ⟨C, k⟩ := Filter.skolem.1 k
  obtain ⟨N, k⟩ := Filter.skolem.1 k
  obtain ⟨A, k⟩ := Filter.skolem.1 k
  have e := k.mono fun _ h => h.2.2.1.symm
  have f := k.mono fun _ h => h.2.2.2.symm
  rw [upper_congr e, upper_congr f]
  exact (x.congr f).upper_near (r.congr e) s (k.mono fun _ h => h.2.1) (by simp) (share.congr' (by filter_upwards [e, f] with n e f using by simp [e, f])) i p

section Complete
variable [∀ n, Complete (Ω n)]

theorem Incl.upper_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (i) (p : 0 ≤ u) : 𝓕.upper X i u ≤ 𝓕.upper Y i u := by
  have r := h.rational x y
  obtain ⟨ε, e0, t, k⟩ := exists_slow_pos h
  obtain ⟨Q, k⟩ := Filter.skolem.1 k
  obtain ⟨N, k⟩ := Filter.skolem.1 k
  obtain ⟨A, k⟩ := Filter.skolem.1 k
  obtain ⟨N', k⟩ := Filter.skolem.1 k
  obtain ⟨A', k⟩ := Filter.skolem.1 k
  simp only [eventually_and] at k
  obtain ⟨q, z, e, f, l, d, g⟩ := k
  obtain ⟨x', -, eq⟩ := r.of_skew_eq (X := fun n => sys (N n) (A n))
    (by filter_upwards [x, q, z, e] with n x q z e using e ▸ x.mul (Sys.over_sys.2 ⟨q, Class.bot _, (exc_nonneg ..).lt_of_ne' (by simpa)⟩))
    (by filter_upwards [x, q, z, e] with n x q z e i u v a b using e ▸ skew_mul_const _ (𝓕.term n).rich x q z a b)
  rw [← upper_congr f, ← sideTail_true, ← eq _ i u p, ← one_mul (𝓕.sideTail ..)]
  refine (y.congr (f.mono fun _ => .symm)).upper_near x' one_pos l (squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_ t)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using t.const_mul 2))) i p
  all_goals
    filter_upwards [d, g, f, l, y.over] with n d g f l o
    have r := o.pos
    rw [← f, Sys.rank_sys] at d g r
  · exact (div_le_iff₀ r).2 d
  · rw [Real.dist_eq, div_sub_one r.ne', abs_div, abs_of_pos r, div_le_iff₀ r, abs_le]
    have a := abs_le.1 (abs_rk_sub_le (N n ⊓ A n) (N n ⊓ A' n))
    constructor <;> linarith [excess_triangle₄ (N' n) (N n ⊔ A' n) (A' n), excess_sup_le₂ (N n) (A' n) (A' n), excess_eq_rank_sub_rank_inf₂ (N n) (A n), excess_eq_rank_sub_rank_inf₂ (N n) (A' n), excess_self₃ (A' n),
      excess_mono₃ l (le_refl (A' n)), a.1, a.2]

theorem Incl.lower_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (i) (p : 0 ≤ u) :
    𝓕.lower Y i u ≤ 𝓕.lower X i u + (𝓕.deg Y i - 𝓕.deg X i) := by
  have := le_of_tendsto_of_tendsto' ((h.rational x y).tendsto_sideTail false i p) (y.tendsto_sideTail false i p) fun m =>
    Degree.le_of_small (fun ε => 𝓕.skew Y i m u + 3 * ε * (m + u)) fun ε e =>
      le_of_tendsto_of_tendsto (x.tendsto_skew i m.cast_nonneg p) ((y.over.tendsto_skew i m.cast_nonneg p).add_const _) (by
        filter_upwards [h ε e, x, y.over] with n h x y
        have z := 𝓕.unit_pos n
        simp only [cond]
        grw [skew_incl _ (𝓕.term n).rich h x y (by positivity) (by positivity)]
        apply le_of_eq; field_simp)
  rw [sideTail_false] at this
  linarith

end Complete
end
end Maass.Varieties
