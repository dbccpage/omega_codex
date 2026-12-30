import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.VanishingTail
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Filter Topology Set
open scoped Matrix

variable {n : ℕ} {ι : Type} {H : ℝ}

theorem exists_flow (l) (x ξ : Point n) : ∃ γ : ℝ → Point n, γ 0 = x ∧ ∀ t, HasDerivAt γ (tameAt l (γ t) ξ) t := by
  obtain ⟨A, e⟩ : ∃ A : Point n →L[ℝ] Point n, ∀ x, A x = tameAt l x (ξ.1, ξ.2.1, 0) := ⟨LinearMap.toContinuousLinearMap ⟨⟨(tameAt l · (ξ.1, ξ.2.1, 0)),
    fun _ _ => by ext <;> simp [tameAt_apply, mul_add, Finset.sum_add_distrib]; ring⟩,
    fun c _ => by ext <;> simp [tameAt_apply, mul_left_comm _ (c : ℂ), ← Finset.mul_sum]; ring⟩, fun _ => rfl⟩
  refine ⟨fun t => NormedSpace.exp (t • A) x + t • ((0, 0, (l : ℂ) • ξ.2.2) : Point n), by simp [show (0 : ℝ) • A = 0 from zero_smul ℝ A], fun t =>
    (((hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)).add ((hasDerivAt_id' t).smul_const _)).congr_deriv ?_⟩
  ext <;> simp [e, tameAt_apply]

theorem hasDerivAt_along {F : Point n → ℂ} (s : Smooth F) {γ : ℝ → Point n} {v t} (d : HasDerivAt γ v t) (m : γ t ∈ dom n) :
    HasDerivAt (fun t => F (γ t)) (wirtingerDeriv false F (γ t) v + wirtingerDeriv true F (γ t) v) t :=
  ((s.diff m).hasFDerivAt.comp_hasDerivAt t d).congr_deriv (fderiv_eq_wirtinger_add ..)

section

variable [Tail.Small ι]

theorem sym_det : Sym fun z : Pt ι n => detAt z.2.1 := fun k => by
  have sm : Smooth (detAt (n := n)) := detCoef.smooth
  induction k with
  | zero => exact ⟨smooth_of_forall_smooth fun _ => sm, fun H => ⟨H, fun z w => (Polar.size_parts w.1.size).2.2.1⟩⟩
  | succ k h =>
  refine ⟨h, fun e d => ((Sym.ite (e = true) (.const 0) ((Sym.const (gm d.1).trace).add
    ((IsVectorSymbol.dot nat_p (.const d.1.2.1)).add (.const (gm d.2.1).trace))) k).mul h).congr fun z m => ?_⟩
  obtain ⟨M, eM⟩ : ∃ M, M = (gm z.2.1)⁻¹ * gm (field d z).1 := ⟨_, rfl⟩
  have line (t : ℂ) : detAt (z.2.1 + t • (field d z).1) = detAt z.2.1 * (1 + t • M).det := Eq.trans (by
    rw [eM, mul_add, mul_smul_comm, ← mul_assoc, gm_inv m, one_mul, mul_one]; rfl) (Matrix.det_mul (gm z.2.1) _)
  rw [der_plain (fun _ => sm) m, wirtinger_of_hasDerivAt_line (c := detAt z.2.1 * M.trace) (sm.diff m)]
  · rw [eM, gm_field d m, mul_add, Matrix.trace_add, Matrix.trace_mul_comm, mul_assoc, gm_inv m, ← mul_assoc, inv_gm m]
    simp [mul_comm, pS]
  simp only [fun t => (line t).trans (congrArg _ (Matrix.det_one_add_smul t M))]
  exact (((((hasDerivAt_id' (0 : ℂ)).const_mul _).const_add 1).add ((Polynomial.hasDerivAt _ 0).mul (hasDerivAt_pow 2 0))).const_mul _).congr_deriv (by simp)

def gauges : Tail.Atom n ⊕ Fin n ⊕ Bool → Pt ι n → ℂ := Sum.elim AtomFamily₂ (Sum.elim (fun j z => bS z j) fun b z => cond b (detAt z.2.1) (yAt z.2.1))

theorem sym_gauges : ∀ a, Sym (gauges (ι := ι) (n := n) a)
  | .inl a => sym_at a
  | .inr (.inl j) => sym_b j
  | .inr (.inr true) => sym_det
  | .inr (.inr false) => (sym_a.dot nat_p).congr fun z _ => by simp [gauges, aS, nat, pS, gm, Polar.yAt_eq_inv]

theorem natural_near {i : ι} {x y : Point n} (h : Natural H (lam i) x) (one : 1 ≤ H) (le : ‖fun a => gauges a (i, y, 0) - gauges a (i, x, 0)‖ ≤ (2 * H)⁻¹) :
    Natural (10 * H) (lam i) y := by
  replace le a := (norm_le_pi_norm _ a).trans le
  have small : (2 * H)⁻¹ ≤ H := (inv_le_one_of_one_le₀ (by linarith)).trans one
  have up {E : Type} [NormedAddCommGroup E] {u v : E} (a : ‖v - u‖ ≤ (2 * H)⁻¹) (b : ‖u‖ ≤ H) : ‖v‖ ≤ 2 * H := by linarith [norm_sub_norm_le v u]
  have down {E : Type} [NormedAddCommGroup E] {u v : E} (a : ‖v - u‖ ≤ (2 * H)⁻¹) (b : ‖u‖⁻¹ ≤ H) (z : u ≠ 0) : v ≠ 0 ∧ ‖v‖⁻¹ ≤ 2 * H := by
    have : (2 * H)⁻¹ ≤ ‖v‖ := by rw [_root_.mul_inv] at a ⊢; linarith [inv_le_of_inv_le₀ (norm_pos_iff.2 z) b, norm_le_insert v u]
    exact ⟨norm_pos_iff.1 (this.trans_lt' (by positivity)), inv_le_of_inv_le₀ (by positivity) this⟩
  have p : ‖y.2.1 - x.2.1‖ ≤ (2 * H)⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => le (.inl (.p j))
  have d : ‖detAt y - detAt x‖ ≤ _ := le (.inr (.inr true))
  have e : ‖yAt y - yAt x‖ ≤ _ := le (.inr (.inr false))
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := Polar.size_parts h.size
  refine ⟨⟨(down p s₂ h.mem.1).1, (down d s₄ h.mem.2).1⟩, by unfold size; linarith [up p s₁, (down p s₂ h.mem.1).2, up d s₃, (down d s₄ h.mem.2).2, up e s₅],
    fun a => (up (le (.inl a)) (h.atom a)).trans (by linarith), ?_⟩
  have := lam_pos i
  have b : ‖beta y - beta x‖ ≤ lam i ^ 2 * (2 * H)⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (inv_mul_le_iff₀ (by positivity)).1 (le_of_eq_of_le (by simp [gauges, bS, ← mul_sub]) (le (.inr (.inl j))))
  have f := h.far
  simp only [← beta_apply] at f ⊢
  rw [le_mul_inv_iff₀ (by positivity)] at b
  nlinarith [norm_le_insert (beta y) (beta x), norm_nonneg (beta y)]

variable (ι) in
theorem exists_stay (one : 1 ≤ H) (ξ : Point n) : ∃ τ > 0, ∀ (i : ι) (γ : ℝ → Point n), (∀ t, HasDerivAt γ (tameAt (lam i) (γ t) ξ) t) → Natural H (lam i) (γ 0) →
    ∀ t ∈ Icc 0 τ, Natural (10 * H) (lam i) (γ t) := by
  have sym a := (sym_gauges (ι := ι) (n := n) a).plain
  obtain ⟨C, pC, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun a => eventually_all.2 fun e => ((sym a).der e (ξ, 0, 0)).bdd.eventually (10 * H))).exists
  refine ⟨(2 * H)⁻¹ / (3 * C), by positivity, fun i γ d nat => ?_⟩
  have near {t} (l : t ≤ (2 * H)⁻¹ / (3 * C)) {y} (h : _ ≤ 3 * C * t) := natural_near (y := y) nat one (h.trans ((le_div_iff₀' (by positivity)).1 l))
  have key {t} (m : t ∈ Icc 0 ((2 * H)⁻¹ / (3 * C))) (h : ∀ s ∈ Icc 0 t, γ s ∈ dom n) : Natural (10 * H) (lam i) (γ t) := by
    have f s m := hasDerivAt_pi (φ := fun t a => gauges a (i, γ t, 0) - gauges a (i, γ 0, 0)).2 fun a => (hasDerivAt_along ((sym a).smooth i) (d s) (h s m)).sub_const _
    refine near m.2 (image_norm_le_of_norm_deriv_right_lt_deriv_boundary (fun s m => (f s m).continuousAt.continuousWithinAt)
      (fun s m => (f s (Ico_subset_Icc_self m)).hasDerivWithinAt) (by simp [funext_iff]) (fun t => (hasDerivAt_id' t).const_mul (3 * C)) (fun s k e => ?_) ⟨m.1, le_rfl⟩)
    have nat := near (k.2.le.trans m.2) e.le
    have each (a e) : ‖wirtingerDeriv e (fun x => gauges a (i, x, 0)) (γ s) (tameAt (lam i) (γ s) ξ)‖ ≤ C := by
      have := le a e (i, γ s, 0) ⟨nat, by rw [norm_zero]; positivity⟩
      rw [der_plain (sym a).smooth nat.mem] at this; simpa [field] using this
    exact (pi_norm_lt_iff (by positivity)).2 fun a => (norm_add_le_of_le (each a _) (each a _)).trans_lt (by linarith)
  refine fun t m => key m fun s k => by_contra fun no => ?_
  have cont : Continuous γ := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  obtain ⟨r, ⟨l, out⟩, least⟩ := (isCompact_Icc.diff (isOpen_dom.preimage cont)).exists_isLeast ⟨s, k, no⟩
  have : Ico 0 r ⊆ {s | 1 ≤ 10 * H * ‖(γ s).2.1‖ ∧ 1 ≤ 10 * H * ‖detAt (γ s)‖} := fun s k =>
    have nat := key ⟨k.1, k.2.le.trans (l.2.trans m.2)⟩ fun u j => by_contra fun no => (j.2.trans_lt k.2).not_ge (least ⟨⟨j.1, j.2.trans (k.2.le.trans l.2)⟩, no⟩)
    have ⟨_, a, _, b, _⟩ := Polar.size_parts nat.size
    ⟨(inv_le_iff_one_le_mul₀ (norm_pos_iff.2 nat.mem.1)).1 a, (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 nat.mem.2)).1 b⟩
  have det := (contDiff_detAt (n := n)).continuous
  obtain ⟨a, b⟩ := closure_minimal this (.and (isClosed_le continuous_const (by fun_prop)) (isClosed_le continuous_const (by fun_prop)))
    ((closure_Ico (a := 0) (b := r) fun e => out (e ▸ nat.mem)).ge ⟨l.1, le_rfl⟩)
  exact out ⟨fun z => by norm_num [z] at a, fun z => by norm_num [z] at b⟩

end

theorem landau {f g h : ℝ → ℂ} {r A B : ℝ} (p : 0 ≤ r) (k : ∀ t ∈ Icc 0 r, (HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t) ∧ ‖f t‖ ≤ A ∧ ‖h t‖ ≤ B) :
    r * ‖g 0‖ ≤ 2 * A + B * r * r := by
  have a := norm_image_sub_le_of_norm_deriv_le_segment' (fun t m => (k t m).1.2.hasDerivWithinAt) fun t m => (k t (Ico_subset_Icc_self m)).2.2
  have := (norm_nonneg _).trans (k r ⟨p, le_rfl⟩).2.2
  have b := norm_image_sub_le_of_norm_deriv_le_segment' (C := B * r) (fun t m => ((k t m).1.1.fun_sub ((hasDerivAt_id' t).smul_const (g 0))).hasDerivWithinAt)
    (fun t m => by grw [one_smul, a t (Ico_subset_Icc_self m), sub_zero, m.2]) r ⟨p, le_rfl⟩
  simpa [sub_right_comm _ _ (f 0), abs_of_nonneg p, two_mul] using norm_sub_le_of_le (norm_sub_le_of_le (k r ⟨p, le_rfl⟩).2.1 (k 0 ⟨le_rfl, p⟩).2.1) b

variable [Tail.Small ι] {ρ r : ι → ℝ} {W V : ι → Forms n} {a j : ℤ} {B : ι → FormOperator n}

def Low (ρ : ι → ℝ) (W : ι → Forms n) : Prop := ∀ L, Tail.Bdd fun z : Pt ι n => (ρ z.1 : ℂ)⁻¹ * word (lam z.1) z.2.1 L (W z.1 z.2.1)

theorem Low.nat (h : Low ρ W) (b : IsNat 1 0 B) : Low ρ fun i => B i (W i) := fun L => by
  simpa using (True.ResonantSeries.hull_nat b (mem_singleton fun i => (ρ i : ℂ)⁻¹ • W i)).bdd (j := 0) (by simpa using! h) L

theorem Low.mono (h : Low ρ W) (l : ∀ i, 0 < ρ i ∧ ρ i ≤ r i) : Low r W := fun L =>
  ((Sym.index (fun i => (ρ i / r i : ℂ)) 1 fun i => by
    rw [norm_div]; exact div_le_one_of_le₀ (by simpa using abs_le_abs_of_nonneg (l i).1.le (l i).2) (norm_nonneg _)).bdd.mul (h L)).congr fun z _ => by
      have := Complex.ofReal_ne_zero.2 (l z.1).1.ne'; field_simp

theorem low_of_cls {t} (w : W ∈ cls a t j) : Low (Small.eps · ^ j) W := fun L => (cls_word (d := j) w [] L (by simp)).congr fun _ _ => by rw [scalePow_neg]; rfl

theorem lie_empty (e l) (ξ : Point n) (W : Forms n) {x} (m : x ∈ dom n) : lie e l ξ W x ∅ = wirtingerDeriv e (W · ∅) x (tameAt l x ξ) := by
  simp [lie, rot, ExteriorFockSpace.wedge_apply, wd_apply m, wirtingerDeriv, fderiv_apply (W.smooth.diff m)]

theorem bdd_lie (pos : ∀ i, 0 < ρ i ∧ ρ i ≤ r i) (w : Low (ρ ^ 2) W) (h : ∀ e e' ξ, Low (r ^ 2) fun i => lie e (lam i) ξ (lie e' (lam i) ξ (W i))) (e ξ) :
    Tail.Bdd fun z : Pt ι n => ((ρ z.1 * r z.1 : ℝ) : ℂ)⁻¹ * lie e (lam z.1) ξ (W z.1) z.2.1 ∅ := by
  suffices k : ∀ ξ, Tail.Bdd fun z : Pt ι n => ((ρ z.1 * r z.1 : ℝ) : ℂ)⁻¹ * (lie false (lam z.1) ξ + lie true (lam z.1) ξ) (W z.1) z.2.1 ∅ from
    ((Sym.const 2⁻¹).bdd.mul ((k ξ).add ((Sym.const (-tw e .I)).bdd.mul (k (Complex.I • ξ))))).congr fun z m => by
      simp only [LinearMap.add_apply, Forms.add_apply, Pi.add_apply, lie_empty _ _ _ _ m, ← fderiv_eq_wirtinger_add, map_smul]; rw [wirtingerDeriv, smul_eq_mul, smul_eq_mul]; ring
  intro ξ H₀
  obtain ⟨H, big, one⟩ := exists_ge_ge H₀ 1
  obtain ⟨⟨τ, pτ, stay⟩, ⟨A, a⟩, B, b⟩ := And.intro (exists_stay ι one ξ) (And.intro (w [] (10 * H))
    ((((h false false ξ []).add (h false true ξ [])).add ((h true false ξ []).add (h true true ξ []))) (10 * H)))
  refine ⟨2 * A / τ + B * τ, fun ⟨i, x, _⟩ nat => ?_⟩
  obtain ⟨γ, rfl, d⟩ := exists_flow (lam i) x ξ
  obtain ⟨p, le⟩ := pos i
  have := p.trans_le le
  have der (V : Forms n) {t} (m : γ t ∈ dom n) : HasDerivAt (fun t => V (γ t) ∅) ((lie false (lam i) ξ + lie true (lam i) ξ) V (γ t) ∅) t :=
    (hasDerivAt_along (fun x m => contDiffAt_pi.1 (V.smooth x m) ∅) (d t) m).congr_deriv (by simp [lie_empty _ _ _ _ m])
  have key := landau (r := τ * (ρ i / r i)) (A := ρ i ^ 2 * A) (B := r i ^ 2 * B) (by positivity) fun t m =>
    have nat := stay i γ d (nat.1.mono big) t ⟨m.1, m.2.trans (mul_le_of_le_one_right pτ.le (div_le_one_of_le₀ le this.le))⟩
    have on : Within (10 * H) (i, γ t, 0) := ⟨nat, by rw [norm_zero]; positivity⟩
    ⟨⟨der (W i) nat.mem, der _ nat.mem⟩, (inv_mul_le_iff₀ (by positivity)).1 (by simpa [word] using a _ on),
      (inv_mul_le_iff₀ (by positivity)).1 (by simpa [word, ← mul_add] using b _ on)⟩
  rw [← le_div_iff₀' (by positivity)] at key
  dsimp only
  grw [norm_mul, key, norm_inv, Complex.norm_of_nonneg (by positivity)]; apply le_of_eq; field_simp

theorem low_of_empty {e ξ} (le : ∀ i, 0 < ρ i ∧ ρ i ≤ r i)
    (k : ∀ {W : ι → Forms n}, W ∈ cls a 0 0 → Low ρ W → Tail.Bdd fun z : Pt ι n => (r z.1 : ℂ)⁻¹ * lie e (lam z.1) ξ (W z.1) z.2.1 ∅) (w : W ∈ cls a 0 0) (h : Low ρ W) :
    Low r fun i => lie e (lam i) ξ (W i) := fun L => by
  induction L generalizing W with
  | nil => exact k w h
  | cons q L ih =>
    have p := ih (cls_mono ((Gen.basic (.cliff false q.1 q.2)).cls w)) (h.nat (.basic (.cliff false q.1 q.2)))
    refine (p.add ((Sym.const (-1)).bdd.mul ((h.nat (lie_cliff e false q.1 ξ q.2)).mono le L))).congr fun z _ => ?_
    simp [word_cons, clL_apply, clOp_apply, mul_sub]

theorem low_lie (m : ℕ) (pos : ∀ i, ρ i ∈ Ioc 0 1) (w : W ∈ cls a 0 0) (h : Low ρ W) (e ξ) : Low (ρ · ^ (m / (m + 2) : ℝ)) fun i => lie e (lam i) ξ (W i) := by
  have pow {ρ : ι → ℝ} (pos : ∀ i, ρ i ∈ Ioc 0 1) {c d : ℝ} (l : c ≤ d) (i) : 0 < ρ i ^ d ∧ ρ i ^ d ≤ ρ i ^ c :=
    ⟨Real.rpow_pos_of_pos (pos i).1 _, Real.rpow_le_rpow_of_exponent_ge (pos i).1 (pos i).2 l⟩
  have le (m : ℕ) : (m / (m + 2) : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  induction m generalizing ρ W e ξ with
  | zero => simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, neg_zero, add_zero, zpow_zero] using low_of_cls ((Gen.tame e ξ).cls w)
  | succ m ih =>
  refine low_of_empty (fun i => by simpa only [Real.rpow_one] using pow pos (le (m + 1)) i) (fun {W} w h => ?_) w h
  have two {ρ : ι → ℝ} (pos : ∀ i, ρ i ∈ Ioc 0 1) (c : ℝ) : (ρ · ^ c) ^ 2 = (ρ · ^ (c * 2)) := funext fun i => (Real.rpow_mul_natCast (pos i).1.le c 2).symm
  refine (bdd_lie (pow pos (c := (m + 1 : ℕ) / ((m + 1 : ℕ) + 2) - 2⁻¹) (d := 2⁻¹) (by linarith [le (m + 1)])) (W := W) (by simpa [two pos]) (fun e e' ξ => ?_) e ξ).congr
    fun z _ => by rw [← Real.rpow_add (pos _).1, add_sub_cancel]
  refine (ih (by simpa using pow pos (c := 0) (d := m / (m + 2)) (by positivity)) (cls_mono ((Gen.tame e' ξ).cls w)) (ih pos w h e' ξ) e ξ).mono fun i => ?_
  rw [two pos, ← Real.rpow_mul (pos i).1.le]
  exact pow pos (by push_cast; field_simp; nlinarith [m.cast_nonneg (α := ℝ)]) i

theorem low_pw_smul_iff (k : ℤ) : Low (Small.eps · ^ (j + k)) (fun i => pw k i • W i) ↔ Low (Small.eps · ^ j) W := forall_congr' fun L => iff_of_eq <| congrArg _ <| funext fun z => by
  change (pw (j + k) z.1)⁻¹ * _ = (pw j z.1)⁻¹ * _
  simp only [scalePow_add, Forms.smul_apply, map_smul, smul_eq_mul]; field_simp [pw_ne_zero₂ k z.1]

theorem interpolate {J : ℕ} (w : W ∈ cls a 0 (-J)) (h : Low 1 W) : W ∈ cls (a + J) 1 0 := by
  refine cls_coind (fun j W => W ∈ cls a 0 (j - J) ∧ Low (Small.eps · ^ j) W) ?_ (fun j W h => (h.2 []).congr fun _ _ => by rw [scalePow_neg]; rfl) ⟨by simpa, by simpa using! h⟩
  rintro j W _ B ⟨w, h⟩ ((⟨c, s⟩ | ⟨o, e, c⟩ | ⟨e, ξ⟩) | ⟨e, ξ⟩)
  · exact ⟨cls_mono ((Gen.basic (.sym c s)).cls w), by simpa using h.nat (.basic (.sym c s))⟩
  · exact ⟨cls_mono ((Gen.basic (.cliff o e c)).cls w), by simpa using h.nat (.basic (.cliff o e c))⟩
  · exact ⟨cls_mono ((Gen.basic (.rough e ξ)).cls w), low_of_cls (cls_mono ((Gen.basic (.rough e ξ)).cls w))⟩
  refine ⟨cls_mono ((Gen.tame e ξ).cls w), (low_pw_smul_iff (J - j)).1 ?_⟩
  have p := Small.pos (ι := ι)
  simp only [← map_smul]
  refine (low_lie (2 * J) (fun i => ⟨zpow_pos (p i) _, zpow_le_one₀ (p i) (Small.le i) (by omega)⟩) (cls_mono (pw_smul_mem_cls w _)) ((low_pw_smul_iff (J - j)).2 h) e ξ).mono fun i => ?_
  rw [← Real.rpow_intCast_mul (p i).le, ← Real.rpow_intCast]
  exact ⟨Real.rpow_pos_of_pos (p i) _, Real.rpow_le_rpow_of_exponent_ge (p i) (Small.le i) (by push_cast; field_simp; nlinarith)⟩

end FormsAsCovers.Summit.Tempered.Series
