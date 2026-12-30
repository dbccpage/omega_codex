import Gln.GaussianModel.RationalPoints.Construction.Reading.ReadingHeight
import Gln.GaussianModel.RationalPoints.Construction.Reading.DiagonalCutting
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [FiniteDimensional ℝ E] {ψ : Z → ℝ} {ε : ℝ}

def errorVector (ψ : Z → ℝ) (n : ℕ+) (u : E) : E := (16 / n ^ 2 : ℝ) • u + (2 * (n ^ 4 - 4) / n ^ 2 : ℝ) • (u - Probe.mul u (S.classOf ψ))

theorem FlatSheafReading.near [Uncountable k] {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {i j} (d : i ≠ j) (b : Balanced S ψ) (H a u n) :
    W.Near (Pi.single i u) (Pi.single j u) ((y.point H j a pencil).right _) ((y.point H i a pencil).left _ ⊔ (y.point H j a pencil).right _)
      ((y.eta H a ⊤).bil (errorVector ψ n u) u) ψ := by
  obtain ⟨κ, _, X, e, f⟩ := y.exists_embeds d H a n
  refine ⟨κ, ‹_›, X, e, le_of_eq ?_⟩
  rw [((W.form X).integral _ _ b.1.1).2, Form.inner_kappa, Form.bil_eq, b.mass, b.comass, f, f, f]
  simp [d, d.symm, errorVector, Form.apply_add]; ring

variable [S.Growth]

variable (S) in
theorem exists_balanced {F : Z → ℝ} (c : Continuous F) (z : F 1 < ε) {C} (l : ∀ z, |F z| ≤ C * (1 + Z.exp z)) :
    ∃ ψ, Balanced S ψ ∧ Integrable (fun z => ψ z * F z) ∧ ∫ z, ψ z * F z ≤ ε := by
  obtain ⟨η, a, b⟩ := exists_between z
  have o : IsOpen {z | F z < η} := isOpen_lt c continuous_const
  have n : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (l 1)) (by simp)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (sub_pos.2 b) (C + |η|)
  obtain ⟨ψ, d, -, m, m', near⟩ := S.exists_divisor_near (o.mem_nhds a) p
  have i : Integrable fun z => ψ z * (1 + Z.exp z) := (d.profile.2.add d.profile.3).congr (.of_forall fun z => by dsimp; ring)
  have pos z : 0 ≤ ψ z := d.2 z
  have j : Integrable fun z => ψ z * F z := (i.const_mul C).mono' (d.profile.2.1.mul c.aestronglyMeasurable) <| .of_forall fun z => by
    rw [norm_mul, Real.norm_of_nonneg (pos z), mul_left_comm]; exact mul_le_mul_of_nonneg_left (l z) (pos z)
  have u := d.profile.2.const_mul η
  have v := (i.indicator o.measurableSet.compl).const_mul (C + |η|)
  refine ⟨ψ, ⟨d, m, m'⟩, j, (integral_mono j (u.add v) fun z => ?_).trans ?_⟩
  · by_cases h : F z < η
    · simp [h.not_ge]; nlinarith [pos z]
    · rw [Pi.add_apply, Set.indicator_of_mem h]
      have : F z ≤ η + (C + |η|) * (1 + Z.exp z) := by nlinarith [l z, le_abs_self (F z), neg_abs_le η, abs_nonneg η, Z.exp_pos z]
      dsimp; nlinarith [pos z]
  · grw [integral_add' u v, integral_const_mul, integral_const_mul, integral_indicator o.measurableSet.compl, near, ← Rules.mass, m]; linarith

theorem exists_error_le (q : Form E) (p : ∀ u, 0 ≤ q u) (u : E) (T : ℝ) (pos : 0 < ε) : ∃ ψ n, Balanced S ψ ∧ T * drift ψ + q.bil (errorVector ψ n u) u ≤ ε := by
  obtain ⟨n, big⟩ : ∃ n : ℕ+, 16 / (n : ℝ) ^ 2 * q u < ε := by
    have : Tendsto (fun n : ℕ => 16 / (n : ℝ) ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    obtain ⟨n, a, b⟩ := ((eventually_gt_atTop 0).and ((this.mul_const (q u)).eventually_lt_const (u := ε) (by simpa))).exists
    exact ⟨⟨n, a⟩, b⟩
  obtain ⟨C, e⟩ : ∃ C : ℝ, 2 * (n ^ 4 - 4) / n ^ 2 = C := ⟨_, rfl⟩
  have c : Continuous fun z : Z => q.bil (Probe.shift z u) u := (q.kappa u u).continuous_eval.congr fun z => q.eval_kappa u u z
  obtain ⟨ψ, b, i, l⟩ := exists_balanced S (F := fun z => T * |Z.exp z - 1| + C * (q u - q.bil (Probe.shift z u) u)) (ε := ε - 16 / (n : ℝ) ^ 2 * q u)
    (C := |T| + |C| * (2 * q u)) (by fun_prop) (by simpa) fun z => by
      have x := p (Probe.shift z u + u); have y := p (Probe.shift z u - u)
      simp only [Form.apply_add, Form.apply_sub, Form.apply_shift] at x y
      have o := Z.exp_pos z
      have v : |q u - q.bil (Probe.shift z u) u| ≤ 2 * q u * (1 + Z.exp z) := abs_le.2 (by constructor <;> nlinarith [p u])
      grw [abs_add_le, abs_mul, abs_mul, abs_abs, v, show |Z.exp z - 1| ≤ 1 + Z.exp z by grind]; linarith
  obtain ⟨j, v⟩ := Probe.integral_shift b.1.1 (q.bil.flip u) u
  simp only [LinearMap.flip_apply] at j v
  have o := b.1.profile.2.const_mul (q u)
  have := integral_sub i ((o.sub j).const_mul C)
  rw [integral_const_mul, integral_sub' o j, integral_const_mul, v, show ∫ z, ψ z = 1 from b.mass] at this
  have d : T * drift ψ = _ := (integral_const_mul ..).symm.trans ((integral_congr_ae (.of_forall fun z => by dsimp; ring)).trans this)
  exact ⟨ψ, n, b, by simp [errorVector, e]; linarith⟩

end GaussianFoundations.Points.Construction
