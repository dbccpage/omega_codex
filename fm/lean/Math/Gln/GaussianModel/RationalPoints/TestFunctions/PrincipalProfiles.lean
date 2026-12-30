import Gln.GaussianModel.RationalPoints.TestFunctions.BumpFunctions
import Gln.GaussianModel.RationalPoints.TestFunctions.ClassesAndDivisors
import Gln.GaussianModel.Foundations.Zeros.Margin.Existence

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests
variable {Z : Flow} {S : Spectrum Z} {f W : Z → ℝ} {a a' : ℝ}

theorem line_one (φ : ℝ → ℝ) (z : Z) : Margins.line φ 1 z = (√(Z.exp z))⁻¹ * φ (Z.pos z) := by
  simp [Margins.line, sqrt_exp, ← Real.exp_neg, inv_mul_eq_div]

theorem cls_line {φ : ℝ → ℝ} (h : Margins.Principal Margins.zetaZeros φ) : S.cls (Margins.line φ 1) = 0 := funext fun π => by
  rw [cls, Margins.hat_line (one_mem _)]
  by_cases e : π.char = 1
  · simp [h.zero (Margins.ordinates_one S ⟨π.char, by simpa, π.m_pos.ne'⟩)]
  · simp [π.irreducible.mean_one (by simpa)]

def onLine (W : Z → ℝ) (x : ℝ) : ℝ := Real.exp (x / 2) * W (Z.real x)

theorem onLine_pos (h : Weight W) (z) : onLine W (Z.pos z) = √(Z.exp z) * W z := by
  rw [onLine, sqrt_exp, le_antisymm (a := W z) (b := W (Z.real (Z.pos z))) (by simpa using h.near (r := 0) (y := z) (x := Z.real (Z.pos z)))
    (by simpa using h.near (r := 0) (x := z) (y := Z.real (Z.pos z)))]

theorem weight_onLine (h : Weight W) : Margins.Weight (onLine W) := by
  refine ⟨?_, fun x => mul_nonneg (Real.exp_nonneg _) (h.nonneg _), fun x y => ?_⟩
  · have := integrable_split.2 (h.rough.integrable_sqrt (g := fun z => √(Z.exp z)) (c := 1) (by fun_prop) (by simp [abs_of_nonneg]))
    simp only [smul_eq_mul, mul_comm (W _), ← onLine_pos h] at this
    simpa using this.integral_prod_left
  · have := h.le (Z.real (y - x)) (Z.real x)
    rw [← Z.real_add, sub_add_cancel] at this
    grw [onLine, onLine, ← this]
    simp only [decay, ← mul_assoc, ← Real.exp_add, Z.pos_real, abs_sub_comm y]; exact le_of_eq (by ring_nf)

theorem exists_smoothed (S : Spectrum Z) : ∃ C : ℕ → ℝ, ∀ {W : Z → ℝ} {φ : ℝ → ℝ} {A : ℝ}, Weight W → 0 ≤ A →
    Margins.Principal Margins.zetaZeros φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ A * onLine W x) → ∃ R, Smooth R ∧ S.Principal R ∧ (∀ n, Below n R ((C n * A) • W)) ∧
      ∀ z, ((∀ x, |x - Z.pos z| ≤ 2 → φ x = 0) → R z = 0) ∧ ((∀ x, |x - Z.pos z| ≤ 2 → onLine W x ≤ φ x) → W z ≤ R z) := by
  have s := smooth_cutoff (Z := Z) 0; have k := flowTestFunctions.compact (cutoff_mem (Z := Z) 0)
  have := s.continuous
  have m : 0 < ∫ z : Z, cutoff 0 z := this.integral_pos_of_hasCompactSupport_nonneg_nonzero k s.nonneg (x := 1) (by simp [cutoff_eq_one])
  have supp {y z : Z} (n : cutoff 0 (z * y⁻¹) ≠ 0) : |Z.pos y - Z.pos z| ≤ 2 := by
    contrapose! n; exact Real.smoothTransition.zero_of_nonpos (by simp; nlinarith [sq_abs (Z.pos y - Z.pos z)])
  choose C _ b using s.test.exists_below_conv k
  let c := Real.exp (2 * 2) / ∫ z : Z, cutoff 0 z
  refine ⟨fun n => |c| * C n, fun {W φ A} w a p l => ?_⟩
  have pos (z : Z) : 0 ≤ Margins.line φ 1 z := line_one φ z ▸ mul_nonneg (by positivity) (l _).1
  have le (z : Z) : |Margins.line φ 1 z| ≤ (A • W) z := by
    grw [abs_of_nonneg (pos z), line_one, (l _).2, onLine_pos w, mul_left_comm, inv_mul_cancel_left₀ (sqrt_exp_pos z).ne']; rfl
  have r : Rough (Margins.line (Z := Z) φ 1) := ⟨(AEStronglyMeasurable.mul (by fun_prop) (integrable_comp_pos p.1).1).mul_const _,
    (w.smul a).rough.le.imp fun _ h => ⟨h.1, fun z => (le z).trans (le_of_abs_le (h.2 z))⟩⟩
  have t := s.test.conv_rough k r
  refine ⟨c • conv (cutoff 0) (Margins.line φ 1), .smul ⟨t, conv_nonneg s.nonneg pos⟩ (by positivity),
    .smul ⟨t, by simp [cls_conv s.test.rough r t.rough, cls_line p]⟩ c, fun n => ((b n (w.1.smul a) r.1 le).smul c).mono (by simp [mul_assoc]),
    fun z => ⟨fun h => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun y => mul_eq_zero_of_ne_zero_imp_eq_zero fun n => ?_)), fun h => ?_⟩⟩
  · simp [line_one, h _ (supp n)]
  simp only [Pi.smul_apply, smul_eq_mul, c, conv]
  rw [div_mul_eq_mul_div, le_div_iff₀' m, ← integral_div_left_eq_self _ _ z, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono ((s.test.integrable.comp_div_left z).mul_const _) ((r.integrable.bdd_mul (by fun_prop) (c := 1)
    (.of_forall fun _ => (abs_of_nonneg (cutoff_nonneg ..)).trans_le (cutoff_le_one ..))).const_mul _) fun y => ?_
  simp only [div_eq_mul_inv, mul_left_comm (Real.exp _)]
  by_cases n : cutoff 0 (z * y⁻¹) = 0
  · simp [n]
  refine mul_le_mul_of_nonneg_left ?_ (cutoff_nonneg ..)
  grw [line_one, ← h _ (supp n), onLine_pos w, inv_mul_cancel_left₀ (sqrt_exp_pos y).ne']
  exact w.near ((abs_sub_comm ..).trans_le (supp n))

theorem exists_majorants (S : Spectrum Z) : ∃ C : ℕ → ℝ, ∀ W : Z → ℝ, Weight W → ∃ R, Smooth R ∧ S.Principal R ∧ W ≤ R ∧ ∀ n, Below n R (C n • W) := by
  obtain ⟨C, h⟩ := S.exists_smoothed; obtain ⟨A, p, k⟩ := Margins.exists_majorant
  refine ⟨fun n => C n * (A + A), fun W w => ?_⟩
  choose φ pr b using k _ (weight_onLine w)
  have w0 := (weight_onLine w).nonneg
  have l (y x) : 0 ≤ φ y x ∧ φ y x ≤ A * onLine W x :=
    have := w0 x; ⟨le_trans (by positivity) (b y x).1, by grw [(b y x).2, min_le_left, one_mul]⟩
  obtain ⟨R, s, q, d, e⟩ := h w (add_pos p p).le ((pr (-1)).add (pr 1)) fun x => ⟨add_nonneg (l ..).1 (l ..).1, by linarith [(l 1 x).2, (l (-1) x).2]⟩
  have big (y x) (h : 1 ≤ |x - y|) : onLine W x ≤ φ y x := by simpa [h] using (b y x).1
  exact ⟨R, s, q, fun z => (e z).2 fun x _ => (le_total 0 x).elim (fun _ => le_add_of_le_of_nonneg (big _ _ (le_abs.2 (.inl (by linarith)))) (l ..).1)
    fun _ => le_add_of_nonneg_of_le (l ..).1 (big _ _ (le_abs.2 (.inr (by linarith)))), d⟩

theorem exists_principal_right (S : Spectrum Z) (ξ : ℝ) :
    ∃ R, Smooth R ∧ S.Principal R ∧ ∀ z, (Z.pos z ≤ ξ → R z = 0) ∧ (ξ + 5 ≤ Z.pos z → decay z ≤ R z) := by
  obtain ⟨C, h⟩ := S.exists_smoothed; obtain ⟨A, p, k⟩ := Margins.exists_right_majorant
  have w := weight_onLine (Weight.decay (Z := Z))
  obtain ⟨φ, pr, b⟩ := k _ (w.shift (ξ + 2))
  replace b (x) := b (x - (ξ + 2)); simp only [sub_add_cancel] at b
  obtain ⟨R, s, q, -, e⟩ := h .decay p.le (pr.shift (ξ + 2)) fun x =>
    have := w.nonneg x; ⟨le_trans (by positivity) (b x).1, by grw [(b x).2, min_le_left, one_mul]⟩
  refine ⟨R, s, q, fun z => ⟨fun _ => (e z).1 fun x l => ?_, fun _ => (e z).2 fun x l => ?_⟩⟩ <;> rw [abs_le] at l <;> have := b x
  · rw [max_eq_right (by linarith)] at this; exact le_antisymm (by simpa using this.2) (by simpa using this.1)
  · rw [min_eq_left (le_max_of_le_left (by linarith))] at this; simpa using this.1

theorem exists_principal_ge (S : Spectrum Z) (h : Test f) : ∃ R, Smooth R ∧ S.Principal R ∧ ∀ z, |f z| ≤ R z :=
  let ⟨_, p, b⟩ := h.rough.le; let ⟨R, s, q, l, _⟩ := S.exists_majorants.choose_spec _ (Weight.decay.smul p)
  ⟨R, s, q, fun z => (b z).trans (l z)⟩

theorem exists_principal_tendsto {F : ℕ → Z → ℝ} (h : Converges atTop F 0) :
    ∃ R : ℕ → Z → ℝ, Converges atTop R 0 ∧ ∀ n, Smooth (R n) ∧ S.Principal (R n) ∧ ∀ z, |F n z| ≤ R n z := by
  obtain ⟨W, A, w, b, t, -⟩ := h.exists_weights; obtain ⟨C, k⟩ := S.exists_majorants
  choose R s p l d using fun i => k _ (w i).1
  exact ⟨R, ⟨fun i => (s i).1, .zero, fun n => ⟨|C n| * A, b.mono fun i b => (d i n).mono fun z =>
    (mul_le_mul (le_abs_self _) (b z) ((w i).1.nonneg z) (abs_nonneg _)).trans (mul_assoc ..).ge⟩,
    fun z => squeeze_zero_norm (fun i => d i 0 z) (by simpa using (t z).const_mul (C 0))⟩, fun i => ⟨s i, p i, fun z => ((w i).2 z).trans (l i z)⟩⟩

theorem exists_principal (S : Spectrum Z) (p : 0 < a) (p' : 0 < a') : ∃ R, Smooth R ∧ S.Principal R ∧ Rules.mass R = a ∧ Rules.comass R = a' := by
  obtain ⟨R, s, q, l, _⟩ := S.exists_majorants.choose_spec _ .decay
  have n := ((decay_pos 1).trans_le (l 1)).ne'
  have pos {R : Z → ℝ} (s : Smooth R) (n : R 1 ≠ 0) : 0 < Rules.mass R := integral_pos_of_integrable_nonneg_nonzero s.continuous s.test.integrable s.nonneg n
  have m := pos s n; have m' := Rules.mass_adj ▸ pos s.adj (by simpa [Flow.adj])
  refine ⟨_, (s.smul (div_pos p m).le).shift (Z.real (Real.log (a' / (a / Rules.mass R * Rules.comass R)))), (q.smul _).shift _, by simp [m.ne'], ?_⟩
  rw [Rules.comass_shift, Rules.comass_smul, Z.exp_real, Real.exp_log (by positivity), div_mul_cancel₀ _ (by positivity)]

end GaussianFoundations.Zeros.Spectrum
