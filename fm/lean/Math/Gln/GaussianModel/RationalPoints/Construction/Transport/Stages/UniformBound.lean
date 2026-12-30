import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.EulerCharacteristic

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Topology Finset
variable {Z : Flow} {S : Zeros.Spectrum Z} {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {q : Form U}

theorem posDef_smul (p : q.PosDef) {ε : ℝ} (pos : 0 < ε) : (ε • q).PosDef := fun x n => mul_pos pos (p x n)

variable [FiniteDimensional ℝ U]

theorem exists_denominatorInv (p : q.PosDef) : ∃ t : Finset U, ∃ C ≥ 0, ∀ g : Form U, ∃ y ∈ t, ∀ x, |g x| ≤ C * q x * |g y| := by
  classical
  obtain ⟨t, ker⟩ := exists_inf_eq_iInf fun x : U => LinearMap.ker (Form.eval x)
  obtain ⟨ψ, inv⟩ := (LinearMap.pi fun y : t => Form.eval y.1).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun g z =>
    Form.ext ((Submodule.mem_iInf _).1 (ker.le (Submodule.mem_finsetInf.2 fun y m => congrFun z ⟨y, m⟩)))
  choose C pos le using fun y : t => Flat.Round.exists_abs_le p (ψ fun j => if y = j then 1 else 0)
  refine ⟨insert 0 t, ∑ y, C y, sum_nonneg fun y _ => (pos y).le, fun g => (exists_max_image _ (|g ·|) (insert_nonempty 0 t)).imp fun y h => ⟨h.1, fun x => ?_⟩⟩
  have e := congrArg (Form.eval x) ((ψ.pi_apply_eq_sum_univ fun y => g y).symm.trans (LinearMap.congr_fun inv g))
  simp only [map_sum, map_smul] at e
  refine (congrArg abs e).ge.trans ((abs_sum_le_sum_abs ..).trans ?_)
  simp only [sum_mul, smul_eq_mul, abs_mul]
  exact sum_le_sum fun z _ => (mul_le_mul (h.2 z (mem_insert_of_mem z.2)) (le z x) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm ..)

theorem exists_sum_pow_le (p : q.PosDef) : ∃ t : Finset U, ∃ C ≥ 0, ∀ {J : Type} [Fintype J] {w : J → ℝ}, 0 ≤ w → ∀ (g : J → Form U) {r : ℕ}, Even r →
    ∀ x, ∑ j, w j * g j x ^ r ≤ (C * q x) ^ r * ∑ y ∈ t, ∑ j, w j * g j y ^ r := by
  obtain ⟨t, C, pos, h⟩ := exists_denominatorInv p
  refine ⟨t, C, pos, fun {J _ w} n g r even x => ?_⟩
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨y, m, l⟩ := h (g j)
  rw [← mul_sum, mul_left_comm, ← even.pow_abs (g j x)]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) (l x) r).trans ?_) (n j)
  rw [mul_pow _ |_|, even.pow_abs]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun y _ => even.pow_nonneg (g j y)) m) (even.pow_nonneg _)

variable {J : ℕ → Type} [∀ n, Fintype (J n)] {w : ∀ n, J n → ℝ} {l : Filter ℕ}

theorem eventually_sum_sq (g : ∀ n, J n → Form U) (pos : ∀ n j, 0 ≤ w n j) (h : ∀ x, Tendsto (fun n => ∑ j, w n j * g n j x ^ 2) l (𝓝 0)) (p : q.PosDef) :
    ∀ᶠ n in l, ∀ x, ∑ j, w n j * g n j x ^ 2 ≤ q x ^ 2 := by
  obtain ⟨t, C, -, le⟩ := exists_sum_pow_le p
  filter_upwards [((tendsto_finsetSum t fun y _ => h y).const_mul (C ^ 2)).eventually_le_const (u := 1) (by simp)] with n b x
  linarith [le (pos n) (g n) even_two x, mul_le_mul_of_nonneg_left b (sq_nonneg (q x))]

theorem exists_sum_four (g : ∀ n, J n → Form U) (pos : ∀ n j, 0 ≤ w n j) (h : ∀ x, ∃ K, ∀ n, ∑ j, w n j * g n j x ^ 4 ≤ K) :
    ∃ q : Form U, ∀ n x, ∑ j, w n j * g n j x ^ 4 ≤ q x ^ 4 := by
  obtain ⟨q, p⟩ := Form.exists_posDef U
  obtain ⟨t, C, -, le⟩ := exists_sum_pow_le p
  choose K h using h
  obtain ⟨B, b⟩ := ((tendsto_pow_atTop (α := ℝ) four_ne_zero).eventually_ge_atTop (∑ y ∈ t, K y)).exists
  refine ⟨(C * B) • q, fun n x => (le (pos n) (g n) (by decide) x).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left ((sum_le_sum fun y _ => h y n).trans b) (by positivity)).trans_eq (show _ = (C * B * q x) ^ 4 by ring)

theorem eventually_abs_le {f : ℕ → U → U → ℝ} (left : ∀ n v, (f n · v) ∈ Construction.forms U) (right : ∀ n x, f n x ∈ Construction.forms U)
    (h : ∀ x v, Tendsto (f · x v) l (𝓝 0)) (p : q.PosDef) : ∀ᶠ n in l, ∀ x v, |f n x v| ≤ q x * q v := by
  obtain ⟨t, C, pos, le⟩ := exists_denominatorInv p
  filter_upwards [t.eventually_all.2 fun x _ => t.eventually_all.2 fun v _ => ((h x v).abs.const_mul (C ^ 2)).eventually_le_const (u := 1) (by simp)] with n b x v
  obtain ⟨y, m, a⟩ := le ⟨_, left n v⟩
  obtain ⟨z, m', a'⟩ := le ⟨_, right n y⟩
  have a : |f n x v| ≤ C * q x * |f n y v| := a x
  have a' : |f n y v| ≤ C * q v * |f n y z| := a' v
  linarith [mul_le_mul_of_nonneg_left a' (mul_nonneg pos (p.nonneg x)), mul_le_mul_of_nonneg_left (b y m z m') (mul_nonneg (p.nonneg x) (p.nonneg v))]

theorem exists_eq_smul (p : q.PosDef) (x : U) : ∃ (r : ℝ) (y : U), q y ≤ 1 ∧ q x = r ^ 2 ∧ x = r • y := by
  rcases eq_or_ne x 0 with rfl | n
  · exact ⟨0, 0, by simp⟩
  have := p x n
  exact ⟨√(q x), (√(q x))⁻¹ • x, by simp [this.le, this.ne'], by simp [this.le], (smul_inv_smul₀ (by positivity) x).symm⟩

end GaussianFoundations.Points.Construction.Transport
