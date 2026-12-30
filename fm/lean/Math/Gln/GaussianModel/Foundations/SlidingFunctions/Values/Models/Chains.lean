import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Strips

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Probed
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {κ : ℝ → ℝ} (P : Probed A κ)
  {ξ F τ a a' c : ℝ} {X E E' : L.Sub Unit} {U : Set ℝ} {Q : ℝ → L.Sub Unit}

structure Cut (F : ℝ) (U : Set ℝ) (a : ℝ) (E : L.Sub Unit) : Prop where
  bdl : Bdl E
  ht_le : ht E ≤ exp (-A.t)
  on : On A.C.sites E
  le_rk : A.w - a ≤ A.w * rk E
  zeros : P.Zeros F U (a - 4 * (P.δ ^ 2 * A.w)) E

theorem loss_pos : 0 < P.δ ^ 2 * A.w := mul_pos (pow_pos P.δ_pos 2) A.w_pos

theorem cut_top : P.Cut 0 ∅ 0 ⊤ := ⟨by simp, by simp [exp_nonneg], by simp, by simp, fun _ _ _ _ _ _ g h _ =>
  .zero Bdl.top (h.bundle_kernel_jets (h.mass_lt (mod_cast A.w_pos)) g) (mul_nonpos_of_nonpos_of_nonneg (by linarith [P.loss_pos]) (exp_nonneg _))⟩

theorem exists_zeros (p : 0 ≤ c) : ∃ Q : ℝ → L.Sub Unit, Antitone Q ∧ (∀ a ∈ Icc (0 : ℝ) A.w, P.Cut 0 (Ioi c) a (Q a)) ∧
    ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -(c + A.t)) ∧ ∀ a ∈ Ioo (0 : ℝ) A.w, Q a = A.C.K A.w (a • ϑ) := by
  obtain ⟨Q, anti, b, e, k⟩ := A.C.exists_zeros (w := A.w) (c + A.t) (mod_cast A.w_pos) (lt_min (exp_pos (-A.t)) P.loss_pos)
  exact ⟨Q, anti, fun a m => ⟨(b a).1, (b a).2.1.trans (min_le_left ..), (b a).2.2, (k a m).1, fun ξ _ _ ι _ α g h _ =>
    ((k a m).2 ι α _ _ g h (by linarith)).mono (fun _ l => by simp at l ⊢; linarith)
      (by gcongr ?_ * _; linarith [P.loss_pos, min_le_right (exp (-A.t)) (P.δ ^ 2 * A.w)])⟩, e⟩

theorem exists_second_band_chain : ∃ c ≥ P.M, ∃ Q : ℝ → L.Sub Unit, AntitoneOn Q (Ico (0 : ℝ) A.w) ∧ ∀ a ∈ Ico (0 : ℝ) A.w, P.Cut 0 (Ioc P.M c) a (Q a) := by
  have hw := A.w_pos; have pδ := pow_pos P.δ_pos 2
  let ϑ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-1) 0)
  have o : IsOpenProfile ϑ := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  have m : mass ϑ = 1 := by simp [ϑ, Motives.Values.mass_constIndicatorProfile_preimage]
  obtain ⟨W, hW, pnt⟩ := PrimeWeights.out
  have t1 := (tendsto_exp_neg_atTop_nhds_zero.mul_const (A.w * comass ϑ + A.w ^ 2 * (A.C.energy ϑ).toReal / A.w)).eventually_le_const
    (u := exp (-A.t)) (by simp [exp_pos])
  have t2 := ((tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ (-A.t) tendsto_id).atTop_div_const four_pos)).const_mul
    W).eventually_le_const (u := P.δ ^ 2) (by simpa)
  obtain ⟨s, ⟨t1, t2⟩, t3, t4⟩ := ((t1.and t2).and ((eventually_gt_atTop (P.M + A.t)).and (eventually_gt_atTop (log A.R + A.t)))).exists
  have fits {a} (h : a ∈ Ico (0 : ℝ) A.w) : mass (Z.shift (Z.real (-s)) (a • ϑ)) < A.w := by simpa [m] using h.2
  refine ⟨s - A.t + 1, by linarith, fun a => A.C.K A.w (Z.shift (Z.real (-s)) (a • ϑ)), fun a h b k l =>
    A.C.K_anti ((o.smul h.1).shift _) ((o.smul k.1).shift _) (fits k) fun _ => mul_le_mul_of_nonneg_right l (o.1 _), fun a ha => ?_⟩
  obtain ⟨b, hb, -⟩ := A.C.K_smul (w := A.w) o (A.C.energy_band (-1) 0 one_pos) ⟨ha.1, le_rfl⟩ (by simpa [m] using ha.2)
  have ma : mass (a • ϑ) < A.w := by simpa [m] using ha.2
  obtain ⟨b, eb⟩ := A.C.ht_K_shift (o.smul ha.1) ma ((A.C.bdl_K (o.smul ha.1) ma).1 b) (Z.real (-s))
  refine ⟨b, eb.trans_le (le_trans ?_ t1), A.C.on_K .., ?_, fun ξ _ n ι _ α g h _ => ?_⟩
  · have ⟨⟨_, _⟩, _⟩ := And.intro ha (Rules.comass_nonneg o.profile)
    rw [Z.exp_real]; grw [hb]; gcongr
  · rw [A.C.rk_K ((o.smul ha.1).shift _) (fits ha), Rules.mass_shift, Rules.mass_smul, m]; field_simp; rfl
  have bK := h.bundle_kernel_jets (h.mass_lt (w := A.w) (mod_cast hw)) g
  have := mul_le_mul_of_nonneg_left A.four_le_w pδ.le
  rcases le_or_gt a (P.δ ^ 2) with k | k
  · exact .zero b bK (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _))
  let S := (Integers.primesIn 1 (ξ - A.t + s)).filter fun p : Nat.Primes => ξ - A.t + s + P.δ ^ 2 < log p
  have mem p : p ∈ S ↔ log p ∈ Ioo (ξ - A.t + s + P.δ ^ 2) (ξ - A.t + s + 1) := by
    simp only [S, Finset.mem_filter, Integers.mem_primesIn]; clear * - pδ; grind
  have wt := pnt _ _ S (by linarith [h.small]) (fun p => (mem p).2) fun p m => Ioo_subset_Icc_self ((mem p).1 m)
  replace wt := (abs_le.1 (wt.trans (le_trans (by dsimp; gcongr; linarith) t2))).1
  refine (Vanishes.of_primes b bK S (fun p => (a - P.δ ^ 2) * exp (ξ - A.t) * (log p / p)) fun p hp _ => ?_).mono
    (fun p m => ⟨by linarith [((mem p).1 m).1], by linarith [((mem p).1 m).2]⟩) ?_
  · rw [mem] at hp
    refine (A.C.crossing_above (A.good p ((log_le_log_iff A.R_pos (Integers.prime_pos p)).1 (by linarith [hp.1])))).mono fun v r =>
      r ((o.smul ha.1).shift _) (h.isOpen g) (h.isShort g) (fits ha) (sub_pos.2 k) fun z q => ⟨(h.pos_mem q).1, ?_⟩
    change _ ≤ a * indicator _ _ _
    rw [indicator_of_mem]
    · linarith [h.thin g z]
    · simp only [mem_preimage, Z.pos_mul, Z.pos_inv, A.C.pos_frob, Z.pos_real]; constructor <;> linarith [hp.1, hp.2, (h.pos_mem q).1, (h.pos_mem q).2]
  · rw [← Finset.mul_sum, mul_right_comm]; gcongr
    linarith [mul_le_mul_of_nonneg_left wt (sub_pos.2 k).le, mul_le_mul_of_nonneg_left ha.2.le pδ.le, mul_pos pδ pδ]

theorem cut_multiples {p : Nat.Primes} {T} (small : log p ≤ A.ε⁻¹) (h : A.IsMultiples p T) (m : a ∈ Icc (0 : ℝ) A.w) :
    P.Cut (log p + P.M + 1) (Iio (-P.M)) a (T a) := by
  obtain ⟨-, n, r, k⟩ := h
  have hw := A.w_pos; have pR := A.R_pos; have := P.loss_pos
  refine ⟨(n a).1.1, (n a).1.2.trans_le (exp_nonneg _), (n a).2, by rw [r a m]; field_simp; rfl, fun ξ f _ ι _ α g h thin => ?_⟩
  have fits := h.mass_lt (w := A.w) (mod_cast hw)
  have : A.R⁻¹ * log p ≤ P.δ ^ 2 * A.w := by
    have := A.ε_pos; have := P.δ_pos
    grw [small, ← show P.δ ≤ A.ε by linarith [P.δ_le', P.le_pow 1 20, P.x_le], P.inv_le, ← A.four_le_w, inv_mul_le_iff₀ pR]
    nlinarith [P.le_mul_R, P.big]
  obtain l | l := le_or_gt a (A.R⁻¹ * log p)
  · exact .zero (n a).1.1 (h.bundle_kernel_jets fits g) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _))
  refine (Vanishes.of_primes (n a).1.1 (h.bundle_kernel_jets fits g) {p} (fun _ => (a - A.R⁻¹ * log p) * exp (-P.δ ^ 2 + (ξ - A.t))) fun q e _ => ?_).mono
    (by simp; linarith) ?_
  · obtain rfl := Finset.mem_singleton.1 e
    exact k.mono fun v k => k _ _ _ _ (h.isOpen g) ((h.mass_le g).trans_lt fits) (by positivity) (fun z => le_indicator_apply (fun _ => thin z)
      fun n => not_lt.1 fun q => n ⟨by linarith [(h.pos_mem q).1, h.error_pos], by linarith [(h.pos_mem q).2, P.δ_small, mul_le_mul_of_nonneg_left P.δ_small P.δ_pos.le]⟩) ⟨l, m.2⟩
  · rw [Finset.sum_singleton, exp_add, ← mul_assoc (a - _)]; gcongr
    have := mul_pos (mul_pos (inv_pos.2 pR) (Integers.log_prime_pos p)) h.error_pos
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-P.δ ^ 2)) (sub_pos.2 l).le, mul_le_mul_of_nonneg_left m.2 h.error_pos.le]

structure Avoids (U : Set ℝ) (c : ℝ) : Prop where
  le : P.M ≤ c
  subset : U ⊆ Iic c \ Icc (-P.M) P.M

structure Piece (F τ : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (A.R ^ 4 * exp (-A.t)) X
  on : On (A.C.sites ∪ A.S) X
  le : X ≤ P.B.sections
  deep : P.Deep F τ X
  le_rk {ξ : ℝ} : A.R ^ 7 ≤ exp ξ → F ≤ ξ → Nearly (onBand Z ξ) (P.x ^ 18) fun z => surplus (A.Y z) τ ≤ A.w * rk X + P.x ^ 18

variable {P}

theorem Piece.ht_le (h : P.Piece F τ X) : ht X ≤ A.R ^ 4 * exp (-A.t) := h.trimmed.ht_le (by positivity)

theorem Cut.deep (h : P.Cut F U a E) (v : P.Avoids U c) (k : P.Cut 0 (Ioi c) a' E') (e : a + a' = A.w - P.B.top + τ) : P.Deep F τ (E ⊓ E') :=
  (h.zeros.inf k.zeros (disjoint_left.2 fun _ m => notMem_Ioi.2 (v.subset m).1)).mono le_rfl
    (union_subset (fun _ m => (v.subset m).2) fun _ m n => not_lt.2 (n.2.trans v.le) m) (by linarith [P.loss_pos])

theorem Cut.piece (h : P.Cut F U a E) (v : P.Avoids U c) (m : a ∈ Icc 0 (A.w - 4 * A.b)) (anti : Antitone Q)
    (k : ∀ a ∈ Icc (0 : ℝ) A.w, P.Cut 0 (Ioi c) a (Q a)) (t : τ ∈ Icc (-P.B.top) P.B.top) :
    P.Piece F τ (trim (A.R ^ 4 * exp (-A.t)) (P.B.sections ⊓ (E ⊓ Q (A.w - P.B.top + τ - a)))) := by
  replace k {τ} (t : τ ∈ Icc (-P.B.top) P.B.top) := k (A.w - P.B.top + τ - a) (by constructor <;> linarith [t.1, t.2, m.1, m.2, P.top_le, A.b_pos])
  have b := Bdl.inf P.B.isSections.bdl (Bdl.inf h.bdl (k t).bdl)
  have d (τ) (t : τ ∈ Icc (-P.B.top) P.B.top) := h.deep (τ := τ) v (k t) (by ring)
  have := A.R_pos
  have cost : P.M * exp (-A.t) ≤ (3 * P.δ) ^ 2 * (A.R ^ 4 * exp (-A.t)) := by grw [← A.le_pow 4, ← mul_assoc]; gcongr; nlinarith [P.le_mul_R, P.big]
  have chain : P.B.IsChain (A.R ^ 4 * exp (-A.t)) (3 * P.δ) fun τ => E ⊓ Q (A.w - P.B.top + τ - a) := by
    refine ⟨by positivity, P.cost_le.trans cost, fun _ _ _ _ l => inf_le_inf_left _ (anti (by linarith)), fun τ t => ⟨Bdl.inf h.bdl (k t).bdl, ?_⟩, fun τ t => ?_⟩
    · linarith [ht_inf_le h.bdl (k t).bdl, h.ht_le, (k t).ht_le, mul_le_mul_of_nonneg_right P.big (exp_nonneg (-A.t)), exp_pos (-A.t)]
    · have := A.w_pos
      linear_combination h.le_rk + (k t).le_rk - (A.w : ℝ) * rk_sup_add_inf E (Q (A.w - P.B.top + τ - a)) + (A.w : ℝ) * rk_le_one (E ⊔ Q (A.w - P.B.top + τ - a))
  exact ⟨trimmed_trim b _, on_trim b ((On _).inf (P.B.isSections.on P.on) (On.inl ((On _).inf h.on (k t).on))) _, (trim_le b _).trans inf_le_left,
    (d τ t).of_le (trimmed_trim b _).bdl ((trim_le b _).trans inf_le_right), fun x y => (Probed.le_rk chain d t x y :)⟩

variable (P)

theorem exists_base (t : τ ∈ Ioo (-P.B.top) P.B.top) : ∃ X, P.Piece 0 τ X ∧ A.w * rk X ∈ Icc (κ τ - P.δ / A.R ^ 2) (κ τ) ∧ ∀ φ, IsOpenProfile φ →
    (∀ z, 0 < φ z → ∃ ξ ∈ A.free, Z.pos z + A.t ∈ Ioo ξ (ξ + A.ι)) → ∀ n : ℕ, τ + n * mass φ < P.B.top →
      κ τ - κ (τ + n * mass φ) ≤ n * (A.w * exc X (A.C.K A.w φ) + P.δ / A.R ^ 2) := by
  have pR := A.R_pos; have hw := A.w_pos; have wide := P.B.two_top_lt
  obtain ⟨l, hl⟩ := P.bddBelow
  have low (i) : ∀ᶠ c in atTop, ∀ z, 0 < P.B.ψ i z → -(c + A.t) ≤ Z.pos z :=
    let ⟨l, k⟩ := (P.B.profiles.1 i).compact.bddBelow_image Z.continuous_pos.continuousOn
    (eventually_ge_atTop (-l - A.t)).mono fun c h z p => by linarith [k ⟨z, subset_tsupport _ p.ne', rfl⟩]
  obtain ⟨c, low, hc, lc⟩ := ((eventually_all.2 low).and ((eventually_ge_atTop P.M).and (eventually_ge_atTop (-l)))).exists
  obtain ⟨Q, anti, k, ϑ, o, m, pos, e⟩ := P.exists_zeros (P.M_pos.le.trans hc)
  have mem : A.w - P.B.top + τ ∈ Ioo (0 : ℝ) A.w := by constructor <;> linarith [t.1, t.2]
  have p := P.cut_top.piece ⟨hc, by simp⟩ ⟨le_rfl, sub_nonneg.2 A.wide⟩ anti k (Ioo_subset_Icc_self t)
  replace k := k _ (Ioo_subset_Icc_self mem)
  rw [sub_zero, top_inf_eq] at p
  rw [e _ mem] at p k
  have b := Bdl.inf P.B.isSections.bdl k.bdl
  have lost := (rk_sub_trim_le b (A.R ^ 4 * exp (-A.t))).trans ((ht_inf_le P.B.isSections.bdl k.bdl).trans
    (add_le_add (P.B.isSections.ht_le.trans P.cost_le) k.ht_le))
  have le := trim_le b (A.R ^ 4 * exp (-A.t))
  generalize trim (L := L) _ _ = X at p lost le
  replace lost : A.w * exc (P.B.sections ⊓ A.C.K A.w ((A.w - P.B.top + τ) • ϑ)) X ≤ P.δ / A.R ^ 2 := by
    rw [← excess_of_ge₂ le, ← le_div_iff₀' (by positivity)] at lost
    have := P.M_pos
    grw [lost, A.w_le]; field_simp; nlinarith [P.le_mul_R, P.big, mul_le_mul_of_nonneg_left P.δ_small (mul_pos P.δ_pos pR).le]
  have free {a : ℝ} (p : 0 ≤ a) : P.B.Free (a • ϑ) := fun i z z' x y => ((pos z' (pos_of_mul_pos_right y p)).trans_le (low i z x)).ne'
  have count {σ} (s : σ ∈ Ioo (-P.B.top) P.B.top) : A.w * rk (P.B.sections ⊓ A.C.K A.w ((A.w - P.B.top + σ) • ϑ)) = κ σ :=
    P.counts.eq s (o.smul (by linarith [s.1])) (free (by linarith [s.1])) (by simp [m])
  refine ⟨X, p, ⟨by rw [excess_of_ge₂ le] at lost; linarith [count t], by grw [← count t, le]⟩, fun φ o' f n s => ?_⟩
  have μ := Rules.mass_nonneg o'.profile
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at s ⊢; specialize ih (by linarith)
    have nμ : 0 ≤ n * mass φ := by positivity
    have p : 0 ≤ A.w - P.B.top + (τ + n * mass φ) := by linarith [t.1]
    have x := P.counts.eq (τ := τ + (n + 1) * mass φ) ⟨by linarith [t.1], s⟩ ((o.smul p).add o') (fun i z z' x y e =>
      (lt_or_ge 0 (φ z')).elim (fun q => let ⟨ξ, a, b⟩ := f z' q; P.free x a (e ▸ b)) fun q => free p i z z' x (y.trans_le (add_le_of_nonpos_right q)) e)
      (by rw [Rules.mass_add (o.smul p).profile o'.profile, Rules.mass_smul, m]; ring)
    rw [(A.C.K_add (o.smul p) o' (fun z x y => let ⟨ξ, a, b⟩ := f z y; by linarith [pos z (pos_of_mul_pos_right x p), hl a, b.1])
      (by rw [Rules.mass_smul, m]; linarith)).1, ← inf_assoc] at x
    have y := (excess_mono₃ (inf_le_inf_left P.B.sections (A.C.K_anti (w := A.w) (o.smul mem.1.le) (o.smul p) (by rw [Rules.mass_smul, m]; linarith)
      (smul_le_smul_of_nonneg_right (by linarith) o.1))) le_rfl).trans (excess_triangle₄ _ X (A.C.K A.w φ))
    rw [excess_eq_rank_sub_rank_inf₂] at y
    linarith [mul_le_mul_of_nonneg_left y hw.le, count (σ := τ + n * mass φ) ⟨by linarith [t.1], by linarith⟩]

theorem law_at (far : A.R ^ 7 ≤ exp ξ) (τ) : Nearly (onBand Z ξ) (P.x ^ 17) fun z => |surplus (A.Y z) τ - κ τ| ≤ P.x ^ 17 := by
  have := P.gap 17 18; have := P.pos 18
  by_cases t : τ ∈ Ioo (-P.B.top) P.B.top; swap
  · exact (P.ends far).mono (by linarith) fun z k => by linarith [k τ t]
  obtain ⟨X, p, m, -⟩ := P.exists_base t
  have := (div_le_self P.δ_pos.le (one_le_pow₀ (n := 2) A.one_le_R)).trans (P.δ_le'.trans (P.le_pow 18 20))
  have f : 0 ≤ ξ := one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans far)
  exact ((p.le_rk far f).and (p.deep.rk_le p.le (by linarith [p.ht_le, ht_nonneg p.trimmed.bdl]) far f)).mono (by linarith) fun z k =>
    abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩

theorem exists_far (A : Stage D Z) (F : ℝ) : ∃ ξ, A.R ^ 7 ≤ exp ξ ∧ F ≤ ξ := ((tendsto_exp_atTop.eventually_ge_atTop _).and (eventually_ge_atTop F)).exists

theorem law (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (P.x ^ 7) fun z => ∀ τ, |surplus (A.Y z) τ - κ τ| ≤ P.x ^ 7 := by
  have px := P.x_pos; have p := P.pos 8; have := P.gap 7 8; have := P.le_pow 8 17; have := P.le_pow 8 18
  refine ((P.ends far).and ((Nearly.all (.range ⌈A.w / P.x ^ 8⌉₊) fun i _ => P.law_at far (-P.B.top + i * P.x ^ 8)).le (η := 2 * P.x ^ 8) ?_)).mono
    (by linarith) fun z k τ => ?_
  · grw [Finset.card_range, Nat.ceil_le_two_mul (by rw [le_div_iff₀ p]; linarith [A.four_le_w, P.gap 0 8])]
    exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left (P.mul_w 8) two_pos.le)
  by_cases t : τ ∈ Ioo (-P.B.top) P.B.top; swap
  · linarith [k.1 τ t]
  have a := Nat.floor_le (a := (τ + P.B.top) / P.x ^ 8) (div_nonneg (by linarith [t.1]) p.le)
  have b := Nat.lt_floor_add_one ((τ + P.B.top) / P.x ^ 8)
  generalize ⌊(τ + P.B.top) / P.x ^ 8⌋₊ = i at a b
  have c := k.2 i (Finset.mem_range.2 (Nat.lt_ceil.2 (a.trans_lt (by gcongr; linarith [t.2, P.B.two_top_lt]))))
  rw [le_div_iff₀ p] at a; rw [div_lt_iff₀ p] at b
  obtain ⟨y, d, e⟩ := ((P.law_at far τ).and (P.law_at far (-P.B.top + i * P.x ^ 8))).exists (by rw [probReal_univ]; linarith [P.gap 0 8])
  have l : -P.B.top + i * P.x ^ 8 ≤ τ := by linarith
  rw [abs_le] at *
  open Motives.Values in constructor <;> linarith [surplus_anti (A.Y z) l, surplus_anti (A.Y y) l, surplus_le_add (A.Y z) l, surplus_le_add (A.Y y) l]

end GaussianFoundations.SlidingFunctions.Cells.Probed
