import Gln.GaussianModel.Foundations.Motives.Boxes.Defs
import Gln.GaussianModel.Foundations.Motives.Boxes.LevelErrors
import Gln.GaussianModel.Foundations.Motives.Digit.Mark
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set Filter Real Motives.Boxes
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : System ℓ r}

namespace Boxes

def gauss4 : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem gauss4_nonneg : 0 ≤ gauss4 := integral_nonneg fun _ => by positivity

theorem lintegral_gauss4 (v : NNReal) : ∫⁻ x, .ofReal (x ^ 4) ∂gaussianReal 0 v = .ofReal (v ^ 2 * gauss4) := by
  have i : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    simpa [Even.pow_abs (show Even 4 by decide)] using (memLp_id_gaussianReal' (μ := 0) (v := v) (4 : ℕ) (by simp)).integrable_norm_pow'
  have e : (gaussianReal 0 1).map (√v * ·) = gaussianReal 0 v := by rw [gaussianReal_map_const_mul]; congr 1 <;> simp
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => by positivity), ← e, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, gauss4]
  rw [show √v ^ 4 = (√v ^ 2) ^ 2 by ring, sq_sqrt v.coe_nonneg]

theorem isYoung_four : IsYoung fun x : ℝ => x ^ 4 := ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩

theorem momentLE_mono {y : L.SubspaceFlag} {a b : ℝ} (h : y.MomentLE a) (l : a ≤ b) : y.MomentLE b := le_trans h (ENNReal.ofReal_le_ofReal l)

theorem act_low (N b j n) (g : GalQ) :
    R.gate ((coefs S N b n).act GalQ g) • R.q (ones (block (S.rank N) b j n)) = R.q (ones (block (S.rank N) b j n)) :=
  R.gate_smul_q_ones fun x y => by simp [← read_sub_mem, ← smul_sub]

theorem act_eq_one {N b j g} (h : g ∈ (S.field N j).fixingSubgroup) : (coefs S N b j).act GalQ g = 1 :=
  Register.act_eq_one _ fun v => Subtype.ext ((S.mem_fixingSubgroup_field N j).1 h _ v.2)

variable (L S) in
theorem eventually_bounded : ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → 16 * S.rank N ≤ j ∧ (S.kernel N 1).index ≤ j ∧
    ∀ n ≤ 2 * j, ∀ m : Marking L, m.field = S.field N n → m.flag.MomentLE (j ^ 9 * gauss4) → m.Bounded (j ^ 10) := by
  obtain ⟨C, h⟩ := S.exists_exponent
  obtain ⟨p₀, good⟩ := eventually_atTop.1 S.pure
  filter_upwards [eventually_log_pow_le C (c := 16⁻¹) (by simp), eventually_ge_atTop p₀, eventually_cast_ge 3, eventually_cast_ge gauss4]
    with j k hp hj h4 N hN
  have j1 : (1 : ℝ) ≤ j := by linarith
  have small : 16 * ((N : ℝ) + 2) ^ C ≤ j := by grw [hN, k]; linarith [sqrt_le_left (x := j) j.cast_nonneg |>.2 (by nlinarith)]
  have : 16 * (N + 2) ^ C ≤ j := mod_cast small
  obtain ⟨a, b, c⟩ := h N
  rw [S.finrank_field] at b
  refine ⟨by omega, by omega, fun n hn m e mo => ?_⟩
  cases m; subst e
  refine ⟨(c n).trans ?_, momentLE_mono mo (by rw [pow_succ _ 9]; gcongr), fun p l => System.Good.inertia_le (good p ?_ p.2) N n⟩
  · have : (n : ℝ) ≤ 2 * j := mod_cast hn
    calc _ ≤ (j : ℝ) ^ 2 * j := by gcongr ?_ * ?_ <;> nlinarith
      _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ j1 (by norm_num)
  · exact hp.trans (Nat.cast_le.1 ((le_self_pow₀ j1 (by norm_num)).trans l.le))

end Boxes

namespace Box
variable (B : Box M S) (j n : ℕ) (σ g : GalQ) (δ δ' : UnitAddCircle)

def digits : Finset Boxes.Digit := (control ℓ B.κ).digits ∪ block (S.rank B.N) false 0 j

@[simp] theorem control_U : (control ℓ B.κ).U = B.U := by simp [Control.U, U]
theorem one_le_U : 1 ≤ B.U := B.control_U ▸ Control.one_le_U _

theorem disjoint_low : Disjoint (B.digits j : Set Boxes.Digit) (block (S.rank B.N) false j n) :=
  disjoint_left.2 fun i => by cases i <;> simp [digits]; omega

theorem dependsOn_u : DependsOn (control ℓ B.κ).u (B.digits j) := (Control.dependsOn_u _).mono (by simp [digits])

theorem dependsOn_arg : DependsOn (B.arg j σ δ) (B.digits j) := fun x y h => by
  rw [arg, B.dependsOn_u j h, (coefs S B.N false j).dependsOn fun i m => h i (Finset.mem_union_right _ m), arg]

theorem arg_add (e h x) : B.arg j σ δ (((coefs S B.N false j).add e h).1 x) = B.arg j σ δ x + value σ (e x).1 := by
  simp [arg, off_control.add, add_right_comm]

theorem shift_arg (c : ℝ) : (control ℓ B.κ).shift (B.arg j σ δ) c = B.arg j σ (δ + c) := funext fun x => by
  simp only [Control.shift, arg, smul_add, add_assoc, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm]

variable {j n} in
theorem variesOn_low (h : j ≠ 0) (l : j ≤ n) :
    VariesOn (fun x => ((control ℓ B.κ).u x, (block (S.rank B.N) false j n).restrict x)) (B.arg n σ δ) := by
  have m {k} (h : k ≠ 0) : (level S B.N 1 1).1 ∈ S.V B.N k := S.V_mono (show 1 ≤ k by omega) (level ..).2
  refine ⟨⟨_, B.dependsOn_arg n σ δ⟩, (coefs S B.N false n).add (fun _ => ⟨_, m (by omega)⟩) (.const _), fun x => ⟨Prod.ext ?_ ?_, ?_⟩⟩
  · exact off_control.add ..
  · dsimp only; rw [restrict_eq_iff_eqOn, ← read_sub_mem]; simpa using m h
  · simp [arg_add]

variable {j} in
theorem variesOn (h : j ≠ 0) : VariesOn (control ℓ B.κ).u (B.arg j σ δ) :=
  (B.variesOn_low σ δ h le_rfl).of_factors fun _ _ => congrArg Prod.fst

variable {j} in
theorem mark_eq (h : j ≠ 0) : B.mark j σ δ = M.mark (control ℓ B.κ) (B.arg j σ δ) := by simp [mark, h]

theorem mark_cases (P : L.SubspaceFlag → Prop) (z : P 0) (h : VariesOn (control ℓ B.κ).u (B.arg j σ δ) → P (M.mark (control ℓ B.κ) (B.arg j σ δ))) :
    P (B.mark j σ δ) := by unfold mark; split_ifs with e; exacts [z, h (B.variesOn σ δ e)]

theorem neutral_mark : (B.mark j σ δ).In (Neutral ·) := B.mark_cases j σ δ (·.In _) (isLat_class _).zero M.neutral_mark
@[simp] theorem mean_mark : (B.mark j σ δ).mean = 0 := B.mark_cases j σ δ (·.mean = 0) (by simp) M.mean_mark
theorem norm_mark_le : ‖B.mark j σ δ‖ ≤ 1 := B.mark_cases j σ δ (‖·‖ ≤ 1) (by simp) M.norm_mark_le

theorem from_mark : R.From (B.digits j) (B.mark j σ δ) :=
  B.mark_cases j σ δ (R.From _) (R.isLat_isMadeWithAuxDigits _).zero fun h => M.from_mark h (B.dependsOn_arg j σ δ) (by simp [digits])

theorem moment_mark {φ} (Y : IsYoung φ) : ∫⁻ t, .ofReal (φ t) ∂(B.mark j σ δ).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1 :=
  B.mark_cases j σ δ (fun y => ∫⁻ t, .ofReal (φ t) ∂y.law ≤ _)
    (by simp [← cost_differenceMean_zero _ (continuousOn_univ.1 (Y.convex.continuousOn isOpen_univ)).measurable, Y.cost_diffMean_self]) fun h => M.moment_mark h Y

theorem momentLE_mark : (B.mark j σ δ).MomentLE gauss4 := (B.moment_mark j σ δ isYoung_four).trans (by simp [lintegral_gauss4])

theorem d2_mark_le : d2 (B.mark j σ δ) (B.mark j σ δ') ≤ 2 * B.U ^ 2 * dist δ δ' := by
  obtain rfl | h := eq_or_ne j 0
  · simp only [mark, ↓reduceIte, d2_self]; positivity
  obtain ⟨c, e⟩ := QuotientAddGroup.mk_surjective (δ - δ')
  have := M.d2_mark_shift (B.variesOn σ δ' h) (c - _root_.round c)
  rwa [shift_arg, AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff 1 (x := (_root_.round c : ℝ))).2 ⟨_root_.round c, by simp⟩, ← UnitAddCircle.norm_eq, e, sub_zero,
    add_sub_cancel, ← B.mark_eq _ _ h, ← B.mark_eq _ _ h, control_U, ← dist_eq_norm] at this

theorem d2_mark_le_abs (a b : ℝ) : d2 (B.mark j σ a) (B.mark j σ b) ≤ 2 * B.U ^ 2 * |a - b| :=
  (B.d2_mark_le ..).trans (by gcongr; rw [dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm)

theorem gal_mark : B.gal j g • B.mark j σ δ = B.mark j (σ * g⁻¹) δ := by
  unfold mark; split_ifs with h
  · simp
  refine (M.digit_lemma1 (B.variesOn σ δ h) (off_control.act g)).trans (congrArg _ (funext fun x => ?_))
  rw [← map_inv]; simp only [Function.comp, arg, off_control.act, Register.read_act, System.coe_smul_V, value_smul]

theorem push_mark (e : S.V B.N j) : B.push j e • B.mark j σ δ = B.mark j σ (δ + value σ e.1) := by
  unfold mark; split_ifs with h
  · simp
  refine (M.digit_lemma1 (γ := (coefs S B.N false j).push off_control e) (B.variesOn σ δ h) (off_control.push _ e)).trans (congrArg _ (funext fun x => ?_))
  rw [Register.push_inv, Function.comp, arg_add]; simp [arg, add_assoc]

theorem gal_mul_push (e : S.V B.N j) : B.gal j g * B.push j e = B.push j (g • e) * B.gal j g :=
  (R.gate.map_mul ..).symm.trans ((congrArg _ (Register.act_mul_push _ off_control g e)).trans (R.gate.map_mul ..))

variable {j g} in
theorem gal_eq_one (h : g ∈ (S.field B.N j).fixingSubgroup) : B.gal j g = 1 := by simp [gal, act_eq_one h]

@[simps] def marking : Marking L := ⟨S.field B.N j, B.gal j, fun _ => B.gal_eq_one, B.mark j 1 0, B.neutral_mark j 1 0, by simp⟩

variable (M S) in
theorem eventually_bounded : ∀ᶠ j : ℕ in atTop, ∀ B : Box M S, B.Fits j → ∀ n ≤ 2 * j, (B.marking n).Bounded (j ^ 10) := by
  filter_upwards [Boxes.eventually_bounded L S, eventually_cast_ge 1] with j h l B f n hn
  exact (h _ f).2.2 n hn _ rfl (momentLE_mono (B.momentLE_mark ..) (le_mul_of_one_le_left gauss4_nonneg (one_le_pow₀ l)))

variable {B j n} in
theorem Fits.mono (h : B.Fits j) (l : j ≤ n) : B.Fits n := le_trans h (log_sq_mono l)

theorem eventually_fits : ∀ᶠ j in atTop, B.Fits j := by
  filter_upwards [eventually_log_ge 1, eventually_log_ge B.N] with j a b; unfold Fits; nlinarith

theorem neutral_low : (B.low j n).In (Neutral ·) := R.neutral_q _
theorem neutral_negLow : (B.negLow j n).In (Neutral ·) := R.neutral_q _
@[simp] theorem mean_low : (B.low j n).mean = 0 := R.mean_q _
theorem from_low : R.From (block (S.rank B.N) false j n) (B.low j n) := R.from_ones _
@[simp] theorem gal_low : B.gal n g • B.low j n = B.low j n := act_low ..

@[simp] theorem gal_low' : B.gal j g • B.low j n = B.low j n := R.gate_smul_q_ones fun x y => by
  simp only [eqOn_block]; refine forall₃_congr fun a k l => ?_
  rw [Register.act_apply, Register.act_apply] <;> simp [l]

variable {j n} in
theorem pair_mark_low (h : j ≠ 0) (l : j ≤ n) : 0 ≤ pair (B.mark n σ δ) (B.low j n) := by
  rw [B.mark_eq σ δ (by omega), low, ← R.flag_digits]
  exact M.pair_mark_nonneg (.digits _) (B.variesOn_low σ δ h l)

end Box
end GaussianFoundations.Motives
