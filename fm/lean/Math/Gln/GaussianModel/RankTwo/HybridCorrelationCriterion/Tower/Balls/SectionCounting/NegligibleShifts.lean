import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.LocalProportions
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.KernelPerturbation

namespace RankTwoForms.Hybrid.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Hulls

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y : SubsystemClass Ω} {W : Sys Ω} {N A : Ω.Sub Unit} {θ : ℝ}

theorem exists_part (h : X.whole = sys N A) : ∃ C, subsystemClassMk C N A = X := by
  obtain ⟨C, M, B, rfl⟩ := X.exists_rep
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (whole_subsystemClassMk C M B ▸ h)
  exact ⟨_, subsystemClassMk_perm ..⟩

theorem exists_kernel (h : Close θ (full W) (full (sys N A))) : ∃ A', sys N A' = W ∧ dist (N ⊓ A') (N ⊓ A) ≤ θ * exc N A' := by
  obtain ⟨C, M, B, B', a, b, d⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (by simpa using congrArg whole b : sys M B' = sys N A)
  exact ⟨perm g B, by simpa using congrArg whole a, by simpa [-Hom.map_inf, ← Hom.map_inf, dist_eq_excess_add_excess] using d⟩

theorem close_add (h : Close θ X Y) (K) : Close θ (X + K) (Y + K) := by
  obtain ⟨C, N, A, A', rfl, rfl, d⟩ := h
  obtain ⟨S, s, c, n, a⟩ := SubsystemClass.exists_sites C N A
  obtain ⟨S', s', a', -⟩ := Sys.exists_sites A' A'
  obtain ⟨D, M, B, T, -, e, x, m, b, rfl⟩ := K.exists_off (s.union s')
  have {Z : Ω.Sub Unit} (z : On T Z) := On.compl z e
  refine ⟨_, _, _, _, (subsystemClassMk_add (On.inl c) (On.inl n) (On.inl a) (this x) (this m) (this b)).symm,
    (subsystemClassMk_add (On.inl c) (On.inl n) (On.inr a') (this x) (this m) (this b)).symm, ?_⟩
  rw [dist_kernel_inf_sup (On.inl n) (On.inl a) (On.inr a') (this m) (this b), excess_inf_sup_of_on_compl₂ (On.inl n) (On.inl a) (this m) (this b), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (exc_nonneg ..)

theorem close_symm (h : Close θ X Y) (p : 0 ≤ θ) (l : θ ≤ 1 / 2) : Close (2 * θ) Y X := by
  obtain ⟨C, N, A, A', rfl, rfl, d⟩ := h
  refine ⟨_, _, _, _, rfl, rfl, (dist_comm ..).trans_le (d.trans ?_)⟩
  have : exc N A ≤ 2 * exc N A' := by
    nlinarith [excess_eq_rank_sub_rank_inf₂ N A, excess_eq_rank_sub_rank_inf₂ N A', rk_le_rk_add_excess (N ⊓ A') (N ⊓ A), excess_le_dist₂ (N ⊓ A') (N ⊓ A), dist_comm (N ⊓ A') (N ⊓ A), exc_nonneg N A]
  nlinarith

theorem close_sub (h : Close θ X Y) (x : X.Over k F) (p : 0 ≤ θ) (l : 1 / 2 ≤ X.share) : Close (2 * θ) (full X.sub) (full Y.sub) := by
  obtain ⟨C, N, A, A', rfl, rfl, d⟩ := h
  obtain ⟨-, c, -, -, r⟩ := over_subsystemClassMk.1 x
  rw [share_subsys, le_div_iff₀ r] at l
  have (A A' : Ω.Sub Unit) : exc (C ⊓ A) (C ⊓ A') ≤ exc (N ⊓ A) (N ⊓ A') := by
    simpa only [inf_right_comm N _ C, inf_of_le_right c] using excess_inf_right_le (N ⊓ A) (N ⊓ A') C
  exact ⟨C, C, A, A', by simp, by simp, (add_le_add (this A A') (this A' A)).trans (d.trans (by nlinarith))⟩

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι)

def Moves (X Y : ∀ n, SubsystemClass (Ω n)) : Prop := ∃ θ : I → ℝ, 0 ≤ θ ∧ Tendsto θ 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, Close (θ n) (X n) (Y n)

abbrev Shifts (W W' : ∀ n, Sys (Ω n)) : Prop := Moves 𝓕 (fun n => full (W n)) fun n => full (W' n)

variable {𝓕} {X Y X' Y' : ∀ n, SubsystemClass (Ω n)} {V W V' W' : ∀ n, Sys (Ω n)}

theorem Moves.refl (X) : Moves 𝓕 X X := ⟨0, le_rfl, tendsto_const_nhds, .of_forall fun n => ⟨_, _, _, _, (X n).subsystemClassMk_part, (X n).subsystemClassMk_part, by simp⟩⟩

theorem Moves.of_forall (h : ∀ θ > 0, ∀ᶠ n in 𝓕.𝒰, Close θ (X n) (Y n)) : Moves 𝓕 X Y := by
  obtain ⟨j, t, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun m : ℕ => h _ (Nat.one_div_pos_of_nat (n := m))))).exists
  exact ⟨_, fun _ => Nat.one_div_pos_of_nat.le, Varieties.Stable.tendsto_inv t, h⟩

theorem Moves.symm : Moves 𝓕 X Y → Moves 𝓕 Y X := fun ⟨θ, p, t, h⟩ => ⟨(2 * θ ·), fun n => mul_nonneg zero_le_two (p n), by simpa using t.const_mul 2, by
  filter_upwards [h, t.eventually_le_const one_half_pos] with n h using close_symm h (p n)⟩

theorem Moves.mul : Moves 𝓕 X Y → Moves 𝓕 X' Y' → Moves 𝓕 (X * X') (Y * Y') := fun ⟨θ, p, t, h⟩ ⟨δ, q, s, k⟩ =>
  ⟨fun n => θ n + (1 + θ n) * δ n, fun n => add_nonneg (p n) (mul_nonneg (add_nonneg zero_le_one (p n)) (q n)), by simpa using t.add ((t.const_add 1).mul s), by
    filter_upwards [h, k] with n h k using h.mul k (q n)⟩

theorem Shifts.times (h : Shifts 𝓕 V W) (k : Shifts 𝓕 V' W') : Shifts 𝓕 (V * V') (W * W') := by
  simpa only [Shifts, Pi.mul_def, full_mul] using Moves.mul h k

theorem Moves.add (K) : Moves 𝓕 X Y → Moves 𝓕 (X + K) (Y + K) := fun ⟨θ, p, t, h⟩ => ⟨θ, p, t, h.mono fun _ h => close_add h _⟩

theorem Moves.whole : Moves 𝓕 X Y → Shifts 𝓕 (fun n => (X n).whole) fun n => (Y n).whole := fun ⟨θ, p, t, h⟩ =>
  ⟨θ, p, t, h.mono fun _ ⟨_, N, A, A', x, y, d⟩ => ⟨N, N, A, A', by simp [← x], by simp [← y], d⟩⟩

theorem Shifts.incl (h : Shifts 𝓕 V W) : 𝓕.Incl W V := fun ε e => by
  obtain ⟨θ, -, t, h⟩ := h
  filter_upwards [h, t.eventually_le_const e] with n h l
  obtain ⟨N, A, w⟩ := (W n).exists_rep
  obtain ⟨A', v, d⟩ := exists_kernel (w ▸ h)
  have := exc_nonneg N A'
  exact w ▸ v ▸ Sys.incl_sys le_rfl (by grw [dist_comm, d, l]) (by rw [sub_self]; positivity)

theorem Moves.tendsto_share {σ : ℝ} (h : Moves 𝓕 X Y) (x : ∀ᶠ n in 𝓕.𝒰, (X n).Over (𝓕.const n) (𝓕.field n)) (y : ∀ᶠ n in 𝓕.𝒰, (Y n).Over (𝓕.const n) (𝓕.field n))
    (s : Tendsto (fun n => (X n).share) 𝓕.𝒰 (𝓝 σ)) : Tendsto (fun n => (Y n).share) 𝓕.𝒰 (𝓝 σ) := by
  obtain ⟨θ, -, t, h⟩ := h
  exact s.congr_dist (squeeze_zero' (by simp) (by filter_upwards [h, x, y] with n h x y using h.share x y (𝓕.term n).le) t)

variable [∀ n, Complete (Ω n)] [Nonempty ι]

theorem Shifts.rational (h : Shifts 𝓕 V W) (v : 𝓕.Rational V) (o : 𝓕.Over W) : 𝓕.Rational W ∧ NS.cls 𝓕 W = NS.cls 𝓕 V :=
  have w := h.incl.rational o v
  ⟨w, congrArg NS.mk ((h.incl.cls_le o v).antisymm ((Shifts.incl h.symm).cls_le v.over w))⟩

theorem Moves.isIdeal (h : Moves 𝓕 X Y) (x : IsIdeal 𝓕 X) (o : ∀ᶠ n in 𝓕.𝒰, (Y n).Over (𝓕.const n) (𝓕.field n)) :
    IsIdeal 𝓕 Y ∧ divisor 𝓕 Y = divisor 𝓕 X ∧ Shifts 𝓕 (fun n => (X n).sub) fun n => (Y n).sub := by
  obtain ⟨w, e⟩ := h.whole.rational x.whole (o.mono fun _ o => o.whole)
  have s := x.share ▸ x.tendsto
  have y : IsIdeal 𝓕 Y := ⟨⟨o, w⟩, limShare_eq (h.tendsto_share x.isOver o s)⟩
  have m : Shifts 𝓕 (fun n => (X n).sub) fun n => (Y n).sub := by
    obtain ⟨θ, p, t, h⟩ := h
    refine ⟨(2 * θ ·), fun n => mul_nonneg zero_le_two (p n), by simpa using t.const_mul 2, ?_⟩
    filter_upwards [h, x.isOver, s.eventually_const_le one_half_lt_one] with n h x using close_sub h x (p n)
  exact ⟨y, by rw [x.divisor_eq, y.divisor_eq, e, (m.rational x.sub y.sub.over).2], m⟩

variable (𝓕) in
structure Spectator (Q : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational Q
  cls : NS.cls 𝓕 Q = 0
  const : ∀ᶠ n in 𝓕.𝒰, ∃ C, 𝓕.const n C ∧ C ≠ ⊥ ∧ Q n = sys C ⊥

theorem Spectator.of_const {Q : ∀ n, Sys (Ω n)} (h : ∀ᶠ n in 𝓕.𝒰, ∃ C, 𝓕.const n C ∧ C ≠ ⊥ ∧ Q n = sys C ⊥) : Spectator 𝓕 Q := by
  obtain ⟨C, c⟩ := skolem.1 h
  obtain ⟨r, d⟩ := (Varieties.rational_iff_moves (𝓕 := 𝓕) (N := C) (A := fun _ => ⊥) (a := 0) (c.mono fun _ c => Sys.over_const c.1 c.2.1)).2 fun i ε e =>
    .of_forall fun n => ⟨⊥, Class.bot _, by simp; positivity [rk_nonneg (C n)], by simp; positivity [rk_nonneg (C n), 𝓕.unit_pos n]⟩
  refine ⟨r.congr (c.mono fun _ c => c.2.2.symm), ?_, h⟩
  rw [NS.cls, Varieties.cls_congr (c.mono fun _ c => c.2.2), Varieties.cls_eq_zero fun i => (d i).antisymm (Varieties.deg_nonneg ..), map_zero]

theorem exists_shift (h : 𝓕.Incl V W) (v : 𝓕.Over V) (r : 𝓕.Rational W) :
    ∃ Y Q, IsIdeal 𝓕 Y ∧ (∀ n, (Y n).whole = W n) ∧ Spectator 𝓕 Q ∧ Shifts 𝓕 (V * Q) fun n => (Y n).sub := by
  suffices ∃ Y Q, IsIdeal 𝓕 Y ∧ (∀ᶠ n in 𝓕.𝒰, (Y n).whole = W n) ∧ Spectator 𝓕 Q ∧ Shifts 𝓕 (V * Q) fun n => (Y n).sub by
    classical
    obtain ⟨Y, Q, y, e, q, θ, p, t, h⟩ := this
    refine ⟨fun n => if (Y n).whole = W n then Y n else full (W n), Q, y.congr (e.mono fun _ e => by simp [e]), fun n => ?_, q, θ, p, t, ?_⟩
    · beta_reduce; split_ifs <;> simp [*]
    · filter_upwards [e, h] with n e h using by simpa only [e, ite_true] using h
  obtain ⟨j, t, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun m : ℕ => h _ (Nat.one_div_pos_of_nat (n := m))))).exists
  simp only [Sys.Incl, Filter.skolem, eventually_and] at h
  obtain ⟨Q, C, A', N, A, q, z, e, f, l, d, g⟩ := h
  replace t := Varieties.Stable.tendsto_inv t
  replace r := r.congr (f.mono fun _ => Eq.symm)
  have c : Spectator 𝓕 fun n => sys (Q n) ⊥ := .of_const (by filter_upwards [q, z] with n q z using ⟨_, q, z, rfl⟩)
  have s : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ?_ t)
    filter_upwards [f, l, g, r.over] with n f l g o
    have p := (Sys.over_sys.1 o).2.2
    rw [← f, Sys.rank_sys, sup_comm, exc_sup_eq_sub_of_le l] at g
    rwa [dist_comm, Real.dist_eq, one_sub_div p.ne', abs_of_nonneg (div_nonneg (sub_nonneg.2 (excess_mono₃ l le_rfl)) p.le), div_le_iff₀ p]
  refine ⟨fun n => subsystemClassMk (C n) (N n) (A n), _, ⟨isPart_subsystemClassMk r ?_, limShare_eq (by simpa)⟩, by simpa, c,
    Moves.symm ⟨fun n => 2 * (1 / (j n + 1)), fun _ => by simp; positivity, by simpa only [mul_zero] using t.const_mul 2, ?_⟩⟩
  · filter_upwards [e, v.mul c.rational.over, l] with n e o l using ⟨(Sys.over_sys.1 (by rw [e]; exact o)).1, l⟩
  filter_upwards [e, f, d, r.over, s.eventually_const_le one_half_lt_one] with n e f d o s
  rw [le_div_iff₀ (Sys.over_sys.1 o).2.2] at s
  rw [← f, Sys.rank_sys, dist_comm] at d
  exact ⟨C n, C n, A n, A' n, by simp, by simp [← e], d.trans (by nlinarith [Nat.one_div_pos_of_nat (α := ℝ) (n := j n)])⟩

theorem Shifts.exists_moves (h : Shifts 𝓕 (fun n => (X n).whole) W) (x : IsIdeal 𝓕 X) (w : 𝓕.Over W) :
    ∃ Y, Moves 𝓕 X Y ∧ (∀ n, (Y n).whole = W n) ∧ ∀ᶠ n in 𝓕.𝒰, (Y n).Over (𝓕.const n) (𝓕.field n) := by
  obtain ⟨θ, p, t, h⟩ := h
  have : ∀ᶠ n in 𝓕.𝒰, ∃ C, letI Y := subsystemClassMk C (W n).source (W n).kernel; Close (θ n) (X n) Y ∧ Y.Over (𝓕.const n) (𝓕.field n) := by
    filter_upwards [h, x.isOver, w] with n h x w
    obtain ⟨A, e, d⟩ := exists_kernel ((W n).sys_source.symm ▸ h)
    obtain ⟨C, f⟩ := exists_part e.symm
    obtain ⟨c, l, -⟩ := over_subsystemClassMk.1 (f ▸ x)
    exact ⟨C, ⟨_, _, _, _, f, rfl, d⟩, over_subsystemClassMk.2 ⟨c, l, w.1, w.2, w.3⟩⟩
  obtain ⟨C, c⟩ := skolem.1 this
  exact ⟨_, ⟨θ, p, t, c.mono fun _ c => c.1⟩, by simp, c.mono fun _ c => c.2⟩

end RankTwoForms.Hybrid.Count
