import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Defs

noncomputable section
namespace SteinbergForms.Abelian
open Matrix
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ} {x y z : ι → ℂ}

def cis (x : ℝ) : ℂ := Complex.exp (π * x * .I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem cis_ne_zero₂ (x) : cis x ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem norm_cis (x) : ‖cis x‖ = 1 := by simp [cis, Complex.norm_exp]
@[fun_prop] theorem continuous_cis : Continuous cis := by unfold cis; fun_prop
theorem cis_add (x y) : cis (x + y) = cis x * cis y := by simp [cis, mul_add, add_mul, Complex.exp_add]
theorem cis_neg_eq_inv (x) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]
theorem cis_pow (x) (k : ℕ) : cis x ^ k = cis (k * x) := by rw [cis, cis, ← Complex.exp_nat_mul]; push_cast; ring_nf
@[simp] theorem cis_one_eq_neg_one : cis 1 = -1 := by simp [cis]

theorem cis_eq_one {x} : cis x = 1 ↔ ∃ k : ℤ, x = 2 * k := by
  rw [cis, Complex.exp_eq_one_iff]; refine exists_congr fun k => ?_
  rw [show (k : ℂ) * (2 * π * .I) = π * (2 * k : ℝ) * .I by push_cast; ring, mul_left_inj' Complex.I_ne_zero, mul_right_inj' (by simp), Complex.ofReal_inj]

theorem cis_two_mul_eq_one_iff {x} : cis (2 * x) = 1 ↔ ∃ k : ℤ, x = k := by simp [cis_eq_one]

theorem exists_rat_eq_cis_of_pow_eq_one {c : ℂ} {k : ℕ} (p : 0 < k) (h : c ^ k = 1) : ∃ q : ℚ, c = cis q := by
  have : NeZero k := ⟨p.ne'⟩
  obtain ⟨j, -, rfl⟩ := (Complex.isPrimitiveRoot_exp k p.ne').eq_pow_of_pow_eq_one h
  exact ⟨2 * j / k, by rw [cis, ← Complex.exp_nat_mul]; push_cast; ring_nf⟩

theorem cis_rat_pow_two_mul_den (q : ℚ) : cis q ^ (2 * q.den) = 1 := by
  rw [cis_pow, cis_eq_one]; exact ⟨q.num, by rw [Rat.cast_def]; push_cast; field_simp⟩

@[simp] theorem herm_add_left : herm H (x + y) z = herm H x z + herm H y z := by simp [herm, mulVec_add]
@[simp] theorem herm_add_right : herm H z (x + y) = herm H z x + herm H z y := by simp [herm]
@[simp] theorem add_herm : herm (H + H') x y = herm H x y + herm H' x y := by simp [herm, add_mulVec]
@[simp] theorem herm_neg_left : herm H (-x) y = -herm H x y := by simp [herm, mulVec_neg]
@[simp] theorem herm_neg_right : herm H x (-y) = -herm H x y := by simp [herm]
@[simp] theorem neg_herm : herm (-H) x y = -herm H x y := by simp [herm, neg_mulVec]
@[simp] theorem herm_sub_left : herm H (x - y) z = herm H x z - herm H y z := by simp [sub_eq_add_neg]
@[simp] theorem herm_sub_right : herm H z (x - y) = herm H z x - herm H z y := by simp [sub_eq_add_neg]
@[simp] theorem sub_herm : herm (H - H') x y = herm H x y - herm H' x y := by simp [sub_eq_add_neg]
@[simp] theorem herm_zero_left : herm H 0 y = 0 := by simp [herm]
@[simp] theorem herm_zero_right : herm H x 0 = 0 := by simp [herm]
@[simp] theorem zero_herm : herm 0 x y = 0 := by simp [herm]
@[simp] theorem herm_smul_left (c : ℂ) : herm H (c • x) y = c * herm H x y := by simp [herm, mulVec_smul]
@[simp] theorem herm_smul_right (c : ℂ) : herm H x (c • y) = conj c * herm H x y := by simp [herm]
@[simp] theorem smul_herm (c : ℂ) : herm (c • H) x y = c * herm H x y := by simp [herm, smul_mulVec]
@[simp] theorem herm_real_left (c : ℝ) : herm H (c • x) y = c * herm H x y := herm_smul_left c
@[simp] theorem herm_real_right (c : ℝ) : herm H x (c • y) = c * herm H x y := (herm_smul_right c).trans (by simp)
@[simp] theorem real_herm (c : ℝ) : herm (c • H) x y = c * herm H x y := smul_herm c
@[simp] theorem nsmul_herm (k : ℕ) : herm (k • H) x y = k * herm H x y := by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_herm]

theorem herm_conj_mul (P : Matrix ι κ ℂ) (x y) : herm (Pᴴ * H * P) x y = herm H (P *ᵥ x) (P *ᵥ y) := by
  simp [herm, star_mulVec, dotProduct_mulVec, Matrix.mul_assoc]

theorem conj_herm (h : H.IsHermitian) (x y) : conj (herm H x y) = herm H y x := by
  rw [herm, herm, star_dotProduct x, star_mulVec, h.eq, dotProduct_mulVec]; rfl

theorem re_herm_comm (h : H.IsHermitian) (x y) : (herm H x y).re = (herm H y x).re := by simp [← conj_herm h x y]
theorem im_herm_comm (h : H.IsHermitian) (x y) : (herm H x y).im = -(herm H y x).im := by simp [← conj_herm h x y]
theorem im_herm_self (h : H.IsHermitian) (x) : (herm H x x).im = 0 := by linarith [im_herm_comm h x x]

theorem herm_ext (h : ∀ x y, (herm H x y).im = (herm H' x y).im) : H = H' := by
  classical
  have e (x y) : herm H x y = herm H' x y := Complex.ext (by simpa using h (Complex.I • x) y) (h x y)
  ext i j; simpa [herm] using e (Pi.single j 1) (Pi.single i 1)

theorem herm_ext_self (a : H.IsHermitian) (b : H'.IsHermitian) (h : ∀ x, (herm H x x).re = (herm H' x x).re) : H = H' := herm_ext fun x y => by
  have := h (x + Complex.I • y)
  simp [h, im_herm_comm a y x, im_herm_comm b y x] at this; linarith

@[fun_prop] theorem continuous_herm {X : Type*} [TopologicalSpace X] {u v : X → ι → ℂ} (a : Continuous u) (b : Continuous v) :
    Continuous fun t => herm H (u t) (v t) := by unfold herm; fun_prop

@[fun_prop] theorem differentiable_herm (y) : Differentiable ℂ (herm H · y) := by simp only [herm, dotProduct, mulVec]; fun_prop

def imForm (H : Matrix ι ι ℂ) : LinearMap.BilinForm ℝ (ι → ℂ) := .mk₂ ℝ (fun x y => (herm H x y).im) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem imForm_apply : imForm H x y = (herm H x y).im := rfl

theorem exists_norm_herm_le (H : Matrix ι ι ℂ) : ∃ c ≥ 0, ∀ x y, ‖herm H x y‖ ≤ c * (‖x‖ * ‖y‖) := ⟨∑ i, ∑ j, ‖H i j‖, by positivity, fun x y => by
  simp only [herm, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
  rw [mul_comm, mul_assoc]; simp only [norm_mul, Pi.star_apply, norm_star]; gcongr <;> exact norm_le_pi_norm ..⟩

theorem re_herm_pos (p : H.PosDef) (n : x ≠ 0) : 0 < (herm H x x).re := p.re_dotProduct_pos n

theorem re_herm_nonneg (p : H.PosDef) (x) : 0 ≤ (herm H x x).re := p.posSemidef.re_dotProduct_nonneg x

theorem posDef_of_herm (h : H.IsHermitian) (p : ∀ x ≠ 0, 0 < (herm H x x).re) : H.PosDef :=
  .of_dotProduct_mulVec_pos h fun x n => Complex.pos_iff.2 ⟨p x n, (im_herm_self h x).symm⟩

theorem exists_le_re_herm (p : H.PosDef) : ∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ (herm H x x).re := by
  obtain ⟨c, a, b⟩ := (isCompact_sphere (0 : ι → ℂ) 1).exists_forall_le' (f := fun x => (herm H x x).re) (by fun_prop) (a := 0)
    fun x m => re_herm_pos p (by rintro rfl; simp at m)
  refine ⟨c, a, fun x => ?_⟩
  obtain rfl | n := eq_or_ne x 0
  · simp
  have := b (‖x‖⁻¹ • x) (by simp [norm_smul, n])
  simp only [herm_real_left, herm_real_right, Complex.re_ofReal_mul] at this
  rw [← le_div_iff₀ (by positivity)]; exact this.trans_eq (by ring)

def weight (H : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ := Real.exp (-π / 2 * (herm H z z).re)

theorem weight_pos (H : Matrix ι ι ℂ) (z) : 0 < weight H z := Real.exp_pos _
@[simp] theorem weight_ne : weight H z ≠ 0 := (weight_pos H z).ne'
@[simp] theorem abs_weight : |weight H z| = weight H z := abs_of_pos (weight_pos H z)
@[simp] theorem weight_zero : weight H 0 = 1 := by simp [weight]
@[fun_prop] theorem continuous_weight : Continuous (weight H) := by unfold weight; fun_prop

@[simp] theorem shift_zero (f) : shift H 0 f = f := by ext; simp

@[fun_prop] theorem differentiable_shift (d : Differentiable ℂ f) (a) : Differentiable ℂ (shift H a f) := by
  have := differentiable_herm (H := H) a
  exact (((this.add_const _).const_mul _).cexp).mul (d.comp (differentiable_id.add_const a))

theorem shift_shift (h : H.IsHermitian) (a b f) : shift H a (shift H b f) = Complex.exp (-π * (herm H a b).im * .I) • shift H (a + b) f := by
  ext z
  simp only [shift_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, add_assoc z, herm_add_left, herm_add_right, ← conj_herm h a b]
  congr 2
  have := Complex.sub_conj (herm H a b); push_cast at this
  linear_combination -(π : ℂ) / 2 * this

theorem shift_add (h : H.IsHermitian) (a b f) : shift H a (shift H b f) = cis (herm H b a).im • shift H (a + b) f := by
  simp [shift_shift h, cis, im_herm_comm h b a]

theorem shift_comm (h : H.IsHermitian) (a b f) : shift H a (shift H b f) = cis (2 * (herm H b a).im) • shift H b (shift H a f) := by
  rw [shift_add h, shift_add h, smul_smul, ← cis_add, im_herm_comm h a b, add_comm a]; ring_nf

theorem shift_neg_shift (h : H.IsHermitian) (a f) : shift H (-a) (shift H a f) = f := by simp [shift_add h, im_herm_self h]
theorem shift_shift_neg (h : H.IsHermitian) (a f) : shift H a (shift H (-a) f) = f := by simp [shift_add h, im_herm_self h]

theorem shift_nsmul (h : H.IsHermitian) (a) (k : ℕ) : shift H (k • a) = shift H a ^ k := by
  induction k with
  | zero => ext1; simp
  | succ k ih => ext1; rw [pow_succ, ← ih, Module.End.mul_apply, shift_add h, succ_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; simp [im_herm_self h]

theorem shift_mul (a f g) : shift (H + H') a (f * g) = shift H a f * shift H' a g := by
  ext z; simp only [shift_apply, Pi.mul_apply, add_herm]; rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf

theorem shift_pow (a f) (k : ℕ) : shift (k • H) a (f ^ k) = shift H a f ^ k := by
  induction k with
  | zero => ext; simp
  | succ k ih => rw [succ_nsmul, pow_succ, shift_mul, ih, pow_succ]

theorem shift_linear (P : Matrix ι κ ℂ) (a) (f : (ι → ℂ) → ℂ) : shift (Pᴴ * H * P) a (fun z => f (P *ᵥ z)) = fun z => shift H (P *ᵥ a) f (P *ᵥ z) := by
  ext; simp [herm_conj_mul, mulVec_add]

theorem shift_real (c : ℝ) (a) (f : (ι → ℂ) → ℂ) : shift (c ^ 2 • H) a (fun z => f (c • z)) = fun z => shift H (c • a) f (c • z) := by
  ext; simp only [shift_apply, real_herm, herm_real_left, herm_real_right, smul_add]; push_cast; ring_nf

@[simp] theorem shift_eq_zero {a} : shift H a f = 0 ↔ f = 0 := ⟨fun e => funext fun z => by simpa using congrFun e (z - a), by simp +contextual⟩

theorem shift_apply_zero (h : H.IsHermitian) (a) : shift H a f 0 = f a * weight H a := by
  rw [weight, Complex.ofReal_exp, Complex.ofReal_mul, Complex.conj_eq_iff_re.1 (conj_herm h a a)]; simp; ring_nf

theorem norm_shift (h : H.IsHermitian) (a z) : ‖shift H a f z‖ * weight H z = ‖f (z + a)‖ * weight H (z + a) := by
  simpa [-shift_apply, shift_apply_zero h] using congr(‖$(shift_add h z a f) 0‖)

def common (h : H.IsHermitian) (f g : (ι → ℂ) → ℂ) : AddSubgroup (ι → ℂ) where
  carrier := {a | ∃ c ≠ (0 : ℂ), shift H a f = c • f ∧ shift H a g = c • g}
  zero_mem' := ⟨1, by simp⟩
  neg_mem' {a} := fun ⟨c, n, u, v⟩ =>
    have k {f} (u : shift H a f = c • f) : shift H (-a) f = c⁻¹ • f := by rw [eq_inv_smul_iff₀ n, ← map_smul, ← u, shift_neg_shift h]
    ⟨c⁻¹, inv_ne_zero n, k u, k v⟩
  add_mem' {a b} := fun ⟨c, n, u, v⟩ ⟨d, m, s, t⟩ =>
    have k {f} (u : shift H a f = c • f) (s : shift H b f = d • f) : shift H (a + b) f = ((cis (herm H b a).im)⁻¹ * (d * c)) • f := by
      rw [mul_smul, eq_inv_smul_iff₀ (cis_ne_zero₂ _), ← shift_add h, s, map_smul, u, mul_smul]
    ⟨_, by simp [n, m], k u s, k v t⟩

end SteinbergForms.Abelian
