import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks
import Gln.GaussianModel.Foundations.Motives.Boxes.Staircase
import Gln.GaussianModel.Foundations.Motives.Readings.Fano

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Function
open GaussianFoundations.Motives.Digit (lead lead_coe lead_add lead_eq)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

section
variable {Q : ℕ} [NeZero Q] {y : (Digit → Fin ℓ) → UnitAddCircle} {γ : Gate Digit (Fin ℓ)}

theorem dist_le_of_lead {s t : UnitAddCircle} (h : lead Q s = lead Q t) : dist s t ≤ (Q : ℝ)⁻¹ := by
  induction s using QuotientAddGroup.induction_on with | H s => ?_
  induction t using QuotientAddGroup.induction_on with | H t => ?_
  obtain ⟨k, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊Q * t⌋ ⌊Q * s⌋ Q).1 h.symm
  have e : (⌊Q * s⌋ - ⌊Q * t⌋ : ℝ) = Q * k := mod_cast e
  have p : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  refine (_root_.round_le _ k).trans ?_
  rw [← one_div, le_div_iff₀' p, ← abs_of_pos p, ← abs_mul, abs_le]
  constructor <;> linarith [Int.floor_le (Q * s), Int.floor_le (Q * t), Int.lt_floor_add_one (Q * s), Int.lt_floor_add_one (Q * t)]

theorem unif_lead_and {p : _ → Prop} (f : Finitary y) (e : ∀ x, y (γ.1 x) = y x + ↑(Q : ℝ)⁻¹) (g : Finitary p) (i : ∀ x, p (γ.1 x) ↔ p x) (a) :
    unif.real {x | lead Q (y x) = a ∧ p x} = (Q : ℝ)⁻¹ * unif.real {x | p x} := by
  have next (t : UnitAddCircle) : lead Q (t + ↑(Q : ℝ)⁻¹) = lead Q t + 1 :=
    QuotientAddGroup.induction_on t fun t => by rw [← AddCircle.coe_add, lead_coe, lead_coe]; simp [mul_add, NeZero.ne]
  have same (a) : unif.real {x | lead Q (y x) = a ∧ p x} = unif.real {x | lead Q (y x) = 0 ∧ p x} := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← unif_real_comp_gate ((f.pair g).map fun z => lead Q z.1 = ↑(k + 1) ∧ z.2) γ]; simp [e, next, i]
  rw [show {x | p x} = ⋃ a, {x | lead Q (y x) = a ∧ p x} by ext; simp, measureReal_iUnion_fintype (fun _ _ _ => disjoint_left.2 (by grind))
    fun a => ((f.pair g).map fun z => lead Q z.1 = a ∧ z.2).measurableSet, Finset.sum_congr rfl fun a _ => same a, same]
  simp [NeZero.ne]

theorem unif_lead (f : Finitary y) (e : ∀ x, y (γ.1 x) = y x + ↑(Q : ℝ)⁻¹) (a) : unif.real {x | lead Q (y x) = a} = (Q : ℝ)⁻¹ := by
  simpa using unif_lead_and f e (.const True) (by simp) a

end

variable (R : Readings L ℓ Digit) (S : System ℓ r) (N n : ℕ) (σ g : GalQ)

def wideValue (x : Digit → Fin ℓ) : UnitAddCircle := value σ ((coefs S N true n).read x).1

def wideRead (x : Digit → Fin ℓ) : ZMod (ℓ ^ (n / 4)) := lead _ (wideValue S N n σ x)

theorem finitary_wideValue : Finitary (wideValue S N n σ) := ⟨_, dependsOn_map (coefs S N true n).dependsOn (value σ ·.1)⟩

theorem dependsOn_wideRead : DependsOn (wideRead S N n σ) (block (S.rank N) true 0 n) :=
  dependsOn_map (coefs S N true n).dependsOn fun v => lead _ (value σ v.1)

variable {n} in
theorem exists_add_wideValue {d} (l : d ≤ n) : ∃ γ : Gate Digit (Fin ℓ), (∀ j ≥ d, ∀ x, EqOn (γ.1 x) x (block (S.rank N) true j n)) ∧
    ∀ x, wideValue S N n σ (γ.1 x) = wideValue S N n σ x + ↑((ℓ ^ d : ℕ) : ℝ)⁻¹ :=
  ⟨(coefs S N true n).add (fun _ => ⟨_, S.V_mono l (level S N d 1).2⟩) (.const _),
    fun _ k _ => read_sub_mem.1 (by simpa using S.V_mono k (level S N d 1).2), by simp [wideValue]⟩

theorem reads_wide : Reads (wideRead S N n σ) (n / 4) :=
  let ⟨_, _, e⟩ := exists_add_wideValue S N σ (n.div_le_self 4)
  ⟨⟨_, dependsOn_wideRead S N n σ⟩, fun _ => (unif_lead (finitary_wideValue S N n σ) e _).trans (by simp)⟩

variable {n} in
theorem pair_wide_low {j} (l : n / 4 ≤ j) : pair (R.flag (wideRead S N n σ)) (R.q (ones (block (S.rank N) true j n))) = 0 := by
  obtain ⟨γ, i, e⟩ := exists_add_wideValue S N σ (n.div_le_self 4)
  have r := reads_wide S N n σ
  have s := Reads.digits (A := Fin ℓ) (block (S.rank N) true j n)
  rw [← R.flag_digits]
  refine (R.flag_indep r s ⟨r.finitary.pair s.finitary, fun x => ?_⟩).2
  simp only [Prod.mk.injEq]
  refine (unif_lead_and (finitary_wideValue S N n σ) e (s.finitary.map (· = _)) (fun y => by rw [restrict_eq_iff_eqOn.2 (i j l y)]) _).trans ?_
  rw [s.fibre, pow_add, Fintype.card_fin, Nat.cast_pow, inv_pow _ (n / 4)]

def wide : Marking L where
  field := S.field N n
  act := R.gate.comp ((coefs S N true n).act GalQ)
  act_eq_one _ h := by simp [act_eq_one h]
  flag := R.flag (wideRead S N n 1)
  neutral := R.neutral_flag (reads_wide ..)
  mean_eq := R.mean_flag (reads_wide ..)

theorem wide_act : (wide R S N n).act g = R.gate ((coefs S N true n).act GalQ g) := rfl

theorem act_wide : (wide R S N n).act g • (wide R S N n).flag = R.flag (wideRead S N n g⁻¹) :=
  (R.gate_smul_flag_of_reads (reads_wide S N n 1) _).trans <| congrArg _ <| funext fun x => by
    rw [← map_inv]; simp only [wideRead, wideValue, Register.read_act, System.coe_smul_V, value_smul, one_mul]

theorem act_act_wide : (wide R S N n).act g • ((wide R S N n).act σ)⁻¹ • (wide R S N n).flag = R.flag (wideRead S N n (σ * g⁻¹)) := by
  rw [smul_smul, ← map_inv, ← map_mul, act_wide, mul_inv_rev, inv_inv]

theorem momentLE_wide : (wide R S N n).flag.MomentLE ((n / 4 : ℕ) ^ 2 * gauss4) := by
  simp only [MomentLE, wide, R.law_flag (reads_wide S N n 1), lintegral_gauss4]; rfl

variable {S N n σ}

theorem d2_test_wide {m k : ℕ} {e : S.V N n} (l : n / 4 + k ≤ n) (h : ℓ ^ (m + n / 4 + k + 1) * ‖value σ e.1‖ < 1) :
    d2 (R.gate (test m S N n e) • R.flag (wideRead S N n σ)) (R.flag (wideRead S N n σ)) ≤ 2 * √(n + 6) * ((ℓ ^ k : ℕ) : ℝ)⁻¹ ^ (3⁻¹ : ℝ) := by
  have r := reads_wide S N n σ
  have l2 : (2 : ℝ) ≤ ℓ := mod_cast hℓ.out.two_le
  obtain ⟨γ, -, a⟩ := exists_add_wideValue S N σ l
  rw [R.gate_smul_flag_of_reads r, d2_comm]
  refine R.d2_le_of_rare r (r.gate _) (by simpa using Nat.pow_le_pow_right hℓ.out.pos (n.div_le_self 4)) ?_
  rw [← unif_lead (γ := γ) ((finitary_wideValue S N n σ).map fun y => ℓ ^ (n / 4) • y + ↑(2 * ℓ ^ k : ℝ)⁻¹) (fun x => ?_) 0]
  swap
  · rw [a, smul_add, add_right_comm, ← AddCircle.coe_nsmul]; congr 2; simp only [nsmul_eq_mul]; push_cast; field_simp; ring
  refine measureReal_mono fun x ne => ?_
  have near := not_lt.1 (mt (lead_eq _) ne)
  have : dist (wideValue S N n σ ((test m S N n e)⁻¹.1 x)) (wideValue S N n σ x) ≤ ℓ ^ m * ‖value σ e.1‖ := by
    rw [test, Register.push_inv]
    simpa [wideValue, spare] using norm_nsmul_le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (numeral_lt _ m).le) (norm_nonneg (value σ e.1)))
  grw [this] at near
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (ℓ ^ (n / 4) • wideValue S N n σ x)
  rw [← hs, UnitAddCircle.norm_eq] at near
  have : |2 * ℓ ^ k * (s - _root_.round s)| < 1 := by
    refine lt_of_le_of_lt ?_ h
    rw [abs_mul, abs_of_pos (by positivity)]; grw [near]; push_cast
    exact le_trans (by gcongr) (by ring : (ℓ * ℓ ^ k * (ℓ ^ (n / 4) * (ℓ ^ m * ‖value σ e.1‖)) : ℝ) = _).le
  have half : (ℓ : ℝ) ^ k * (2 * ℓ ^ k : ℝ)⁻¹ = 2⁻¹ := by field_simp
  rw [abs_lt] at this
  rw [mem_ofPred, ← hs, ← AddCircle.coe_add, lead_coe, (Int.floor_eq_iff (z := (ℓ ^ k : ℕ) * _root_.round s)).2 (by push_cast; constructor <;> linarith),
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end GaussianFoundations.Motives.Boxes
