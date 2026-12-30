import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Variables

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function MeasureTheory Real
variable {L : Lin} [World L] {ℓ N n n' a : ℕ} [l : Fact (1 < ℓ)] {I α β : Type} {m ε : ℝ}

section
variable {k : (I → Fin ℓ) → α} {k' : (I → Fin ℓ) → β}

theorem condEntropy_swap (h : Reads k n) (h' : Reads k' n') : condEntropy k' k = condEntropy k k' + (n' - n) := by
  have f := h.1.pair h'.1
  have o : (1 : ℝ) < ℓ := mod_cast l.out
  have i := (f.map fun v => logb (Fintype.card (Fin ℓ)) (unif.real {y | k' y = v.2} / unif.real {y | k y = v.1 ∧ k' y = v.2})).integrable
  refine .trans (integral_congr_ae (.of_forall fun x => ?_)) ((integral_add i (integrable_const (n' - n : ℝ))).trans (by simp [condEntropy]))
  have p := f.unif_pos x
  simp only [Prod.mk.injEq] at p
  simp only [h.fibre, h'.fibre, and_comm (a := k' _ = _), Fintype.card_fin]
  rw [logb_div (by positivity) p.ne', logb_div (by positivity) p.ne']; simp [logb_pow, o]; ring

theorem condEntropy_le_of_list (h : Reads k n) (h' : Finitary k') (F : β → Finset α) (o : 1 ≤ m) (card : ∀ b, (F b).card ≤ m)
    (rare : unif.real {x | k x ∉ F (k' x)} ≤ ε) : condEntropy k k' ≤ logb ℓ m + 1 + ε * n := by
  classical
  have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
  have := h.1.finite_range.fintype
  have e b : F b ↪ Fin ⌊m⌋₊ := (Embedding.nonempty_of_card_le (by simpa using Nat.le_floor (card b))).some
  let g (u : range k) (b : β) : Fin ⌊m⌋₊ ⊕ range k := if q : u.1 ∈ F b then .inl (e b ⟨_, q⟩) else .inr u
  have inj u v b : g u b = g v b ↔ u = v := by by_cases p : u.1 ∈ F b <;> by_cases q : v.1 ∈ F b <;> simp [g, p, q] <;> grind
  have f := h.1.pair h'
  have G := condEntropy_le (a := fun x => g ⟨k x, x, rfl⟩ (k' x)) (f.of_factors fun x y e => by simp_all) h'
    (w := Sum.elim (fun _ => (2 * m)⁻¹) fun _ => (2 * m * ℓ ^ n)⁻¹) (by rintro (_ | _) <;> dsimp <;> positivity)
  have M := (f.map fun v => v.1 ∉ F v.2).measurableSet
  rw [integral_congr_ae (g := fun x => -log (2 * m) - {x | k x ∉ F (k' x)}.indicator (fun _ => n * log ℓ) x) (.of_forall fun x => by
    by_cases q : k x ∈ F (k' x) <;> simp [-mul_inv_rev, g, q]
    rw [log_mul (by positivity) (by positivity), log_pow]; ring), integral_sub (by simp) ((integrable_const _).indicator M),
    integral_indicator_const _ M] at G
  refine le_trans (le_of_eq ?_) (G.trans ?_)
  · simp only [condEntropy]; congr! 7; exact and_congr_left fun e => by rw [e, inj, Subtype.ext_iff]
  have p : 0 < log ℓ := log_pos (by linarith)
  have c : Fintype.card (range k) = ℓ ^ n := by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using h.card_range
  have u : ⌊m⌋₊ * (2 * m)⁻¹ ≤ 2⁻¹ := by grw [Nat.floor_le (by positivity)]; field_simp; rfl
  have v : ℓ ^ n * (2 * m * ℓ ^ n)⁻¹ ≤ 2⁻¹ := by field_simp; exact o
  rw [Fintype.card_fin, div_le_iff₀ p, add_mul, add_mul, logb, div_mul_cancel₀ _ p.ne', log_mul two_ne_zero (by positivity)]
  simp [-mul_inv_rev, -Fintype.card_ofFinset, c]
  linarith [log_le_log two_pos two, mul_le_mul_of_nonneg_right rare (by positivity : 0 ≤ n * log ℓ)]

end

namespace Digits
variable (R : Digits L ℓ) {k : State ℓ → α} {k' : State ℓ → β} {x x' : State ℓ → UnitAddCircle}

theorem d2_flag_le_of_list (h : Reads k n) (h' : Reads k' n') (F : β → Finset α) (o : 1 ≤ m) (card : ∀ b, (F b).card ≤ m)
    (rare : unif.real {x | k x ∉ F (k' x)} ≤ ε) : d2 (R.flag k) (R.flag k') ≤ 2 * √(logb ℓ m + 1 + ε * n + (n' - n : ℕ)) := by
  have b := condEntropy_le_of_list h h'.1 F o card rare
  have : (n' : ℝ) ≤ (n' - n : ℕ) + n := mod_cast le_tsub_add
  grw [R.entropic h h', condEntropy_swap h h', two_mul]
  gcongr √?_ + √?_ <;> linarith [(n' - n).cast_nonneg (α := ℝ)]

theorem d2_flag_le_of_carry {B : Type} {e : State ℓ → B} (h : Reads k n) (h' : Reads k' n) {E : Finset B} (mem : ∀ x, e x ∈ E)
    (f : ∀ x y, k' x = k' y → e x = e y → k x = k y) : d2 (R.flag k) (R.flag k') ≤ 2 * √(logb ℓ E.card + 1) := by
  classical
  have q x : ∃ a ∈ E, k (invFun (fun x => (k' x, e x)) (k' x, a)) = k x :=
    have := Prod.ext_iff.1 (invFun_eq (f := fun x => (k' x, e x)) ⟨x, rfl⟩); ⟨e x, mem x, f _ _ this.1 this.2⟩
  simpa using R.d2_flag_le_of_list (m := E.card) (ε := 0) h h' (fun b => E.image fun a => k (invFun (fun x => (k' x, e x)) (b, a)))
    (mod_cast Finset.card_pos.2 ⟨_, mem 0⟩) (fun _ => mod_cast Finset.card_image_le) (by simp only [Finset.mem_image, q]; simp)

theorem d2_lead_le (h : IsVariable N x) (h' : IsVariable N x') (rare : unif.real {ω | ℓ ^ a / ℓ ^ N < dist (x ω) (x' ω)} ≤ ε) :
    d2 (R.flag fun ω => lead (ℓ ^ N) (x ω)) (R.flag fun ω => lead (ℓ ^ N) (x' ω)) ≤ 2 * √(a + 3 + ε * N) := by
  have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
  have o : (1 : ℝ) < ℓ := by linarith
  refine (R.d2_flag_le_of_list (m := ℓ ^ (a + 2)) (ε := ε) h.reads_lead h'.reads_lead
    (fun b => (Finset.Icc (-(ℓ ^ a : ℕ) : ℤ) (ℓ ^ a : ℕ)).image fun e : ℤ => b + e) (one_le_pow₀ o.le) (fun b => ?_)
    (le_trans (measureReal_mono fun ω => ?_) rare)).trans_eq (by simp [logb_pow, o]; ring_nf)
  · grw [Finset.card_image_le, Int.card_Icc, show (((ℓ ^ a : ℕ) : ℤ) + 1 - -(ℓ ^ a : ℕ)).toNat = 2 * ℓ ^ a + 1 by omega, pow_add]
    push_cast; nlinarith [one_le_pow₀ (n := a) o.le, pow_le_pow_left₀ two_pos.le two 2]
  · simp only [mem_ofPred_eq]; contrapose!; intro d
    obtain ⟨e, b, q⟩ := exists_carry (q := ℓ ^ N) (K := ℓ ^ a) (s := x ω) (t := x' ω) (by push_cast; rwa [← le_div_iff₀' (by positivity)])
    exact Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 (abs_le.1 b), q.symm⟩

end Digits

namespace Lead
variable {R : Digits L ℓ} (c : Lead R) {x x' : State ℓ → UnitAddCircle}

omit l in
theorem d2_le_of_lead {y : L.SubspaceFlag} (h : IsVariable N x) (e : d2 (R.flag fun ω => lead (ℓ ^ N) (x ω)) y ≤ ε) :
    d2 (c.flag N x) ((√N)⁻¹ • y) ≤ (c.C + ε) / √N := by
  grw [d2_triangle _ ((√N)⁻¹ • R.flag fun ω => lead (ℓ ^ N) (x ω)), c.near h, d2_smul _ _ (by positivity), e, inv_mul_eq_div, add_div]

theorem d2_le_of_rare_carry (h : IsVariable N x) (h' : IsVariable N x') (rare : unif.real {ω | ℓ ^ a / ℓ ^ N < dist (x ω) (x' ω)} ≤ ε) :
    d2 (c.flag N x) (c.flag N x') ≤ 2 * √ε + 2 * (c.C + √(a + 3)) / √N := by
  have p : 0 ≤ ε := measureReal_nonneg.trans rare
  have := h.pos
  have s : √(a + 3 + ε * N) ≤ √(a + 3) + √ε * √N := by
    rw [sqrt_le_left (by positivity), add_sq', mul_pow, sq_sqrt (by positivity), sq_sqrt p, sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  grw [d2_triangle _ ((√N)⁻¹ • R.flag fun ω => lead (ℓ ^ N) (x' ω)), c.d2_le_of_lead h (R.d2_lead_le h h' rare), d2_comm, c.near h', s]
  apply le_of_eq; field_simp; ring

theorem d2_le_of_carry (h : IsVariable N x) (h' : IsVariable N x') (e : ∀ ω, dist (x ω) (x' ω) ≤ ℓ ^ a / ℓ ^ N) :
    d2 (c.flag N x) (c.flag N x') ≤ 2 * (c.C + √(a + 3)) / √N := by
  simpa using c.d2_le_of_rare_carry (ε := 0) (a := a) h h' (by simp [(e _).not_gt])

theorem d2_le_of_rare (h : IsVariable N x) (h' : IsVariable N x') {E : Set (State ℓ)} (rare : unif.real E ≤ ε)
    (e : ∀ ω ∉ E, dist (x ω) (x' ω) ≤ ((ℓ : ℝ) ^ N)⁻¹) : d2 (c.flag N x) (c.flag N x') ≤ 2 * √ε + (2 * c.C + 4) / √N := by
  grw [c.d2_le_of_rare_carry (a := 0) h h' (le_trans (measureReal_mono fun ω => by simpa using mt (e ω)) rare),
    show √((0 : ℕ) + 3) ≤ 2 by rw [sqrt_le_left] <;> norm_num]
  apply le_of_eq; ring

theorem d2_add_known (h : VariesOn N x' x) (h' : IsVariable N x') :
    d2 (c.flag N (fun ω => x ω + x' ω) + c.flag N x') (c.flag N x + c.flag N x') ≤ (4 * c.C + 4) / √N := by
  let k ω := lead (ℓ ^ N) (x' ω)
  have u : VariesOn N k x := h.of_factors fun _ _ e => by simp [k, e]
  have v := u.add (f := fun ω => (k ω).toAddCircle) (h'.reads_lead.1.map _) fun _ _ e => by simp [e]
  have w := (h.add h'.2 .rfl).isVariable
  have e : R.flag (fun ω => lead (ℓ ^ N) (x ω + (k ω).toAddCircle)) + R.flag k = R.flag (fun ω => lead (ℓ ^ N) (x ω)) + R.flag k := by
    rw [add_comm, ← (v.flag _ h'.reads_lead).1, add_comm, ← (u.flag _ h'.reads_lead).1]
    exact R.flag_congr (by simp +contextual [lead_add_toAddCircle])
  have near (t : UnitAddCircle) : dist t (lead (ℓ ^ N) t).toAddCircle ≤ ((ℓ : ℝ) ^ N)⁻¹ := by
    induction t using QuotientAddGroup.induction_on with | _ t
    have p : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
    grw [Motives.Digit.lead_coe, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm, Nat.cast_pow,
      sub_div' p.ne', mul_comm, Int.self_sub_floor, norm_div, norm_eq_abs, Int.abs_fract, Int.fract_lt_one]
    simp
  have d := c.d2_le_of_lead w (R.d2_lead_le (a := 0) (ε := 0) w v.isVariable (by simp [k, (near _).not_gt]))
  grw [d2_triangle _ ((√N)⁻¹ • (R.flag (fun ω => lead (ℓ ^ N) (x ω)) + R.flag k)), d2_comm (_ • _)]
  nth_rw 1 [← e]
  grw [Flag.smul_add _ _ (by positivity), Flag.smul_add _ _ (by positivity), d2_add_add_le, d2_add_add_le, d, c.near h', c.near h.isVariable,
    show √((0 : ℕ) + 3 + 0 * N) ≤ 2 by rw [sqrt_le_left] <;> norm_num]
  apply le_of_eq; ring

end GaussianFoundations.SlidingFunctions.Lead
