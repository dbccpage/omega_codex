import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Staircase
import Gln.GaussianModel.Foundations.Motives.Boxes.WideBoxMarking

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory Real
variable {L : Lin} [World L] {ℓ s j n m k N a : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} {α : Type} {x y : State ℓ → UnitAddCircle} {κ t : ℝ}

theorem unif_lead_ne (h : IsVariable (m + k) x) (p : 0 < k) (e : ∀ ω, ℓ ^ (m + k + 1) * dist (y ω) (x ω) < 1) :
    unif.real {ω | lead (ℓ ^ m) (x ω) ≠ lead (ℓ ^ m) (y ω)} ≤ (ℓ ^ k : ℝ)⁻¹ := by
  have l2 : (2 : ℝ) ≤ ℓ := mod_cast hℓ.out.two_le
  have v : IsVariable k fun ω => ℓ ^ m • x ω + ↑(2 * ℓ ^ k : ℝ)⁻¹ := ⟨p, h.2.map (ℓ ^ m • · + _), h.3.imp fun γ a ω => ⟨rfl, by
    rw [(a ω).2, smul_add, add_right_comm, ← AddCircle.coe_nsmul]; congr 2; simp only [nsmul_eq_mul]; push_cast; field_simp; ring⟩⟩
  refine (measureReal_mono fun ω ne => ?_).trans ((v.reads_lead.law (by simp) 0).trans_le (by simp))
  have near := not_lt.1 (mt (Motives.Digit.lead_eq _) ne)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (ℓ ^ m • x ω)
  rw [← hs, UnitAddCircle.norm_eq] at near
  have : |2 * ℓ ^ k * (s - _root_.round s)| < 1 := by
    refine lt_of_le_of_lt ?_ (e ω)
    rw [abs_mul, abs_of_pos (by positivity)]; grw [near]; push_cast
    exact le_trans (by gcongr) (by ring : (ℓ * ℓ ^ k * (ℓ ^ m * dist (y ω) (x ω)) : ℝ) = _).le
  have half : (ℓ : ℝ) ^ k * (2 * ℓ ^ k : ℝ)⁻¹ = 2⁻¹ := by field_simp
  rw [abs_lt] at this
  rw [mem_ofPred, ← hs, ← AddCircle.coe_add, Motives.Digit.lead_coe,
    (Int.floor_eq_iff (z := (ℓ ^ k : ℕ) * _root_.round s)).2 (by push_cast; constructor <;> linarith),
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

variable (M : Coefs ℓ) {σ : GalQ}

def wideRead (n m : ℕ) (σ : GalQ) (x : State ℓ) (i : M.TypeIndex) : ZMod (ℓ ^ m) := lead _ (coefficient 1 n (M.form i σ) x)

theorem dependsOn_wide : DependsOn (wideRead M n m σ) (block 1 M.s 0 n) := fun _ _ e =>
  funext fun _ => congrArg _ (dependsOn_coefficient _ _ _ e)

theorem reads_wide_with (l : m + M.slack ≤ j) (l' : j ≤ n) {k : State ℓ → α} (r : Reads k a) (d : DependsOn k (↑(block 1 M.s 0 j))ᶜ) :
    Reads (fun x => (k x, wideRead M n m σ x)) (a + m * (M.t + 1)) := by
  refine reads_of_gates r ⟨_, dependsOn_wide M⟩ (by simp [pow_mul]) fun w => ?_
  obtain ⟨g, rfl⟩ := exists_add_of_le l
  obtain ⟨v, e⟩ := M.exists_values σ fun i => ℓ ^ g * (w i).val
  refine ⟨(push 1 (m + M.slack + g) fun _ => v)⁻¹, fun x => ⟨d fun _ => push_apply x, funext fun i => ?_⟩⟩
  have := dependsOn_coefficient_sub (r := 1) (b := M.form i σ) l' fun _ h =>
    push_apply (r := 1) (n := m + M.slack + g) (e := fun _ => v) x (Finset.disjoint_left.1 (disjoint_block (by simp)) h)
  dsimp only at this
  rw [coefficient_push (.const _), e, ← mul_assoc, ← pow_add, add_assoc m, fracPow_pow_mul, fracPow_natCast] at this
  rw [Pi.add_apply, wideRead, wideRead, ← lead_add_toAddCircle, ZMod.toAddCircle_apply, ← pull, add_assoc m, eq_add_of_sub_eq this]
  congr 1; push_cast; abel

theorem reads_wide (l : m + M.slack ≤ n) (σ) : Reads (wideRead M n m σ) (m * (M.t + 1)) := by
  simpa using (reads_wide_with M (σ := σ) l le_rfl (reads_const ()) fun _ _ _ => rfl).congr (by simp)

theorem pair_wide_low (l : m + M.slack ≤ j) (l' : j ≤ n) : pair (R.flag (wideRead M n m σ)) (low R 1 M.s j n) = 0 := by
  rw [Flag.pair_comm, low, ← R.flag_digits]
  exact (R.flag_indep (.digits _) (reads_wide M (l.trans l') σ) (reads_wide_with M l l' (.digits _)
    ((dependsOn_digits _).mono (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right))).2

theorem gate_smul_flag_wideRead (l : m + M.slack ≤ n) (g) : R.gate (M.gate 1 n g) • R.flag (wideRead M n m σ) = R.flag (wideRead M n m (σ * g⁻¹)) := by
  rw [R.digits_lemma1 (reads_wide M l σ)]; unfold wideRead; simp only [M.coefficient_gate]

theorem d2_test_wide {e} (p : 0 < k) (l : m + k + M.slack ≤ n) (l' : j ≤ n)
    (h : ∀ i, ∃ a : ℤ, M.form i σ ⬝ᵥ e = a ∧ ℓ ^ (m + k + 1) * |(a : ℝ)| < ℓ ^ j) :
    d2 (R.gate (test j n e) • R.flag (wideRead M n m σ)) (R.flag (wideRead M n m σ)) ≤
      2 * √((m * (M.t + 1) : ℕ) + 6) * ((M.t + 1) * (ℓ ^ k : ℝ)⁻¹) ^ (3⁻¹ : ℝ) := by
  have r := reads_wide M (show m + M.slack ≤ n by omega) σ
  have := hℓ.out.pos
  rw [R.digits_lemma1 r, d2_comm]
  refine R.readings.d2_le_of_rare r (r.gate _) (by simp [pow_mul]) ?_
  simp only [ne_iff, ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => unif_lead_ne
    ((M.ample (by omega) l i σ).variesOn le_rfl fun _ _ _ => rfl) p fun x => ?_).trans (by simp))
  obtain ⟨a, e, h⟩ := h i
  rw [coefficient_eq_read, coefficient_eq_read, read_test, dotProduct_add, map_add, dist_self_add_left, dotProduct_smul, map_nsmul,
    residue_dot, ← fracPow_apply, e, fracPow_intCast]
  grw [norm_nsmul_le, QuotientAddGroup.norm_mk_le_norm, spare, (Nat.mod_lt _ (by positivity)).le]
  rw [← div_lt_one (by positivity)] at h
  convert h using 1
  obtain ⟨g, rfl⟩ := exists_add_of_le l'
  simp [pow_add, field]

variable (c : Lead R)

def markDigitError (k : ℕ) : ℝ := c.C * (2 * (ℓ ^ k : ℝ)⁻¹) ^ (3⁻¹ : ℝ)

omit hℓ in
theorem markDigitError_nonneg (k) : 0 ≤ markDigitError c k := mul_nonneg c.C_pos.le (by positivity)

theorem d2_carry {u : State ℓ → α} {S} (h : IsVariable (N + k) x) (h' : IsVariable N y) (r : Reads u a) (d : DependsOn x S) (d' : DependsOn u Sᶜ)
    (e : ∀ ω ω', u ω = u ω' → dist (y ω - x ω) (y ω' - x ω') ≤ ((ℓ ^ (N + k) : ℕ) : ℝ)⁻¹) (p : 0 ≤ κ) (l : κ / √N ≤ t) :
    d2 (κ • c.flag N y + t • R.flag u) (κ • c.flag N x + t • R.flag u) ≤ κ * markDigitError c k := by
  obtain rfl | q := p.eq_or_lt
  · simp
  choose f near using fun a => Motives.Digit.exists_round (ℓ ^ (N + k)) (y (invFun u a) - x (invFun u a))
  have v : VariesOn (N + k) u x := (h.apart (.const _) (fun _ _ _ => rfl) d d').of_factors fun _ _ => congrArg Prod.fst
  have F := r.finitary.pair h.2
  obtain ⟨T, s⟩ := id F
  obtain ⟨γ, -, g⟩ := exists_gate_of_law_eq s (dependsOn_map s fun a => (a.1, a.2 + (f a.1).toAddCircle)) fun a => by
    obtain ⟨γ, g⟩ := v.exists_gate (f a.1)
    rw [← unif_real_comp_gate (F.map (· = a)) γ]; congr; ext; simp +contextual [g, Prod.ext_iff]
  have w := v.mono h'.pos le_self_add
  have g : ∀ ω, u (γ.1 ω) = u ω ∧ x (γ.1 ω) = x ω + (f (u ω)).toAddCircle := by simpa using g
  have fix := c.carry (t := t / κ) (fun a => (f a).toAddCircle) r w.isVariable d d' g (by rwa [le_div_iff₀' q])
  rw [← mul_div_cancel₀ t q.ne', ← Flag.smul_smul _ p (div_nonneg (le_trans (by positivity) l) p), ← Flag.smul_add _ _ p, ← Flag.smul_add _ _ p,
    d2_smul _ _ p, eq_inv_smul_iff.2 fix, ← map_inv, aut_add, aut_smul, c.digits_lemma1, R.digits_lemma1 r]
  simp only [pull_inv, g]
  grw [d2_add_add_le, d2_self, add_zero]
  refine mul_le_mul_of_nonneg_left (c.d2_le h' (w.add (r.1.map fun a => (f a).toAddCircle) fun _ _ e => by simp [e]).isVariable fun ω => ?_) p
  rw [dist_eq_norm, ← sub_sub, ← dist_eq_norm]
  refine (dist_triangle_right ..).trans ((add_le_add (e _ _ (invFun_eq ⟨ω, rfl⟩).symm) (near _)).trans_eq ?_)
  push_cast; ring

variable {δ : Controls ℓ → UnitAddCircle} (i : M.TypeIndex) (σ)

theorem dependsOn_arg (b : Fin s → ℤ_[ℓ]) : DependsOn (fun x => coefficient 0 n b x + δ (x ∘ .inr)) (block 0 s 0 n ∪ range .inr) :=
  dependsOn_map (dependsOn_union (dependsOn_coefficient 0 n b) (dependsOn_inr δ)) fun a => a.1 + a.2

theorem d2_mark_low (h : 0 < N) (l : N + k + M.slack ≤ j) (l' : j ≤ n) (F : Finitary δ) (p : 0 ≤ κ) :
    d2 (κ • c.mark N n (M.form i σ) δ + κ • low R 0 M.s j n) (κ • c.mark N j (M.form i σ) δ + κ • low R 0 M.s j n) ≤ κ * markDigitError c k := by
  rw [low, ← R.flag_digits]
  refine d2_carry c ((M.ample (by omega) l i σ).isVariable F) ((M.ample h (by omega) i σ).isVariable F) (.digits _) (dependsOn_arg _)
    ((dependsOn_digits _).mono (by rintro (⟨_, _, _⟩ | _) <;> simp +contextual)) (fun x y e => ?_) p (div_le_self p (by simpa))
  have := dependsOn_coefficient_sub (b := M.form i σ) l' (restrict_eq_iff_eqOn.1 e)
  simp only [add_sub_add_right_eq_sub, this, dist_self]; positivity

theorem d2_mix_mark (h : 0 < N) (l : N + k + M.slack ≤ n) (F : Finitary δ) (p : 0 ≤ κ) (q : κ / √N ≤ t) :
    let y := κ • c.mark N n (M.form i σ) δ + t • R.flag (wideRead M n (N + k) σ); d2 (R.gate (mix ℓ M.s n) • y) y ≤ κ * markDigitError c k := by
  have e : (fun x => wideRead M n (N + k) σ (pull (mix ℓ M.s n) x)) = wideRead M n (N + k) σ := by unfold wideRead; simp
  simp only [aut_add, aut_smul, R.digits_lemma1 (reads_wide M l σ), Lead.mark, c.digits_lemma1, e]
  refine d2_carry c ((M.ample (by omega) l i σ).isVariable F) (((M.ample h (by omega) i σ).isVariable F).comp _) (reads_wide M l σ) (dependsOn_arg _)
    ((dependsOn_wide M).mono (by rintro (⟨_, _, _⟩ | _) <;> simp +contextual)) (fun x y e => ?_) p q
  simpa using Boxes.dist_le_of_lead (congrFun e i)

variable (R) in
theorem low_add_mix : low R 0 s j n + R.gate (mix ℓ s n) • low R 0 s 0 n = R.gate (mix ℓ s n) • (low R 0 s 0 n + low R 1 s j n) := by
  have r (r j) := Reads.digits (A := Fin ℓ) (block r s j n)
  have both := (r 0 0).pair (r 1 j) (dependsOn_digits _)
    ((dependsOn_digits _).mono (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right)
  have same (x y) : let F (x : State ℓ) := ((block 0 s j n).restrict x, (block 0 s 0 n).restrict (pull (mix ℓ s n) x))
      let G x := ((block 0 s 0 n).restrict (pull (mix ℓ s n) x), (block 1 s j n).restrict (pull (mix ℓ s n) x)); F x = F y ↔ G x = G y := by
    have a (i : Fin s) : diff 0 n i (pull (mix ℓ s n) x) (pull (mix ℓ s n) y) = diff 0 n i x y + diff 1 n i x y := by
      simp only [diff_eq, read_mix, Pi.add_apply]; ring
    have b (i) : diff 1 n i (pull (mix ℓ s n) x) (pull (mix ℓ s n) y) = diff 1 n i x y := by simp [diff, number, mix_apply]
    simp only [Prod.mk.injEq, restrict_eq_iff_eqOn, eqOn_low, a, b]
    rw [and_comm]; simp +contextual [add_eq_zero_iff_eq_neg]
  simp only [low, ← R.flag_digits]
  rw [← (R.flag_indep (r 0 0) (r 1 j) both).1, R.digits_lemma1 both, R.digits_lemma1 (r 0 0), ← R.flag_congr same]
  exact (R.flag_indep (r 0 j) ((r 0 0).gate _) (by simpa [add_comm] using! (both.gate _).congr same)).1.symm

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
