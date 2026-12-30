import Gln.GaussianModel.FormsAsCovers.ShearedStability.ShearedCentralCharge

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing
open scoped ComplexConjugate

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Constants where
  (rows : Finset ℤ) (coeff : ℤ → ℂ) (upper : ℝ) (lower : ℤ → ℝ)

def Constants.prod {D M : Type*} (k : Constants) (row : ℤ → M → D) (ζ : D → ℂ) (E : M) : ℂ := ∑ n ∈ k.rows, k.coeff n * ζ (row n E)

theorem Constants.prod_eq {D M : Type*} (k : Constants) (row : ℤ → M → D) {ζ f g : D → ℂ} {u : ℂ} (h : ∀ A, ζ A = f A + u * g A) (E : M) :
    k.prod row ζ E = k.prod row f E + u * k.prod row g E := by
  simp only [prod, h, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, mul_left_comm u]

structure Iterates (k : Constants) (C : ℝ) (row : ℤ → M → D) (rel : Stability D → Stability M → Prop) : Prop where
  le : 4 ≤ C
  exact (n) {A B E} : IsExt A B E → IsExt (row n A) (row n B) (row n E)
  complete {σ τ} : rel σ τ → IsComplete σ
  Z {σ τ} : rel σ τ → ∀ E, τ.Z E = k.prod row σ.Z E
  le_mass {σ τ} : rel σ τ → ∀ n E, σ.mass (row n E) ≤ k.lower n * τ.mass E
  lift {σ τ σ' d} : rel σ τ → 0 ≤ d → C * d ≤ 1 → σ.Turns σ'.toSlicing id (2 * d) → Comparable σ σ' 2 →
    (∀ A, ‖σ'.Z A - σ.Z A‖ ≤ d * σ.mass A) → ∃ τ', rel σ' τ' ∧ τ.Turns τ'.toSlicing id (C * d)

def IsIterated (k : Constants) (C : ℝ) (row : ℤ → M → D) (σ : Stability D) (τ : Stability M) : Prop := ∃ rel, Iterates k C row rel ∧ rel σ τ

theorem exists_opposite (z w : ℂ) {h : ℝ} (p : 0 ≤ h) :
    ∃ u : ℂ, ‖u‖ = h ∧ ‖z + u * w‖ = |‖z‖ - h * ‖w‖| ∧ ‖w + conj u * z‖ = |‖w‖ - h * ‖z‖| := by
  have key (z w : ℂ) : ‖z + -h * Complex.exp (↑(z.arg - w.arg) * .I) * w‖ = |‖z‖ - h * ‖w‖| := by
    have e : Complex.exp (↑(z.arg - w.arg) * .I) * Complex.exp (w.arg * .I) = Complex.exp (z.arg * .I) := by simp [← Complex.exp_add, ← add_mul]
    rw [← norm_eq_abs, ← Complex.norm_real, ← mul_one ‖((‖z‖ - h * ‖w‖ : ℝ) : ℂ)‖, ← Complex.norm_exp_ofReal_mul_I z.arg, ← norm_mul]
    congr 1
    rw [Complex.ofReal_sub ‖z‖, Complex.ofReal_mul]
    linear_combination -z.norm_mul_exp_arg_mul_I + h * Complex.exp (↑(z.arg - w.arg) * .I) * w.norm_mul_exp_arg_mul_I - h * ‖w‖ * e
  refine ⟨_, ?_, key z w, .trans ?_ (key w z)⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simpa
  · simp [← Complex.exp_conj, ← neg_mul]

theorem norm_shear_le {f g : ℂ} {m q : ℝ} (a : ‖f + g‖ ≤ m) (b : ‖f - g‖ ≤ m) (l : 1 ≤ q) : ‖f + q * g‖ + (q ^ 2 - 1) * ‖f‖ ≤ q ^ 2 * m := by
  have e : ‖f + q * g‖ ^ 2 + (q ^ 2 - 1) * ‖f‖ ^ 2 = q * (q + 1) / 2 * ‖f + g‖ ^ 2 + q * (q - 1) / 2 * ‖f - g‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have := sub_nonneg.2 l
  have := (norm_nonneg _).trans a
  have u : ‖f + q * g‖ ^ 2 + (q ^ 2 - 1) * ‖f‖ ^ 2 ≤ q ^ 2 * m ^ 2 := by grw [e, a, b]; linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left u (sq_nonneg q), show 0 ≤ (q - 1) * (q + 1) * (‖f + q * g‖ - ‖f‖) ^ 2 by positivity]

variable [IsTriangulated D] [IsTriangulated M] {k : Constants} {C d y : ℝ} {row : ℤ → M → D} {σ σ' : Stability D} {τ τ' : Stability M} {E : M}

theorem mass_le_of_thin {θ w : ℝ} (t : τ.Turns τ'.toSlicing id w) (b : τ.Between θ (θ + w) E) (l : w ∈ Icc 0 1) :
    (1 - 2 * w ^ 2) * τ'.mass E ≤ ‖τ'.Z E‖ := by
  have := l.1
  linarith [τ'.mass_mul_cos_le (E := E) (θ := θ) (w := 2 * w) (t.between b).mono (by linarith [l.2, two_le_pi]), τ'.proj_le θ E,
    mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := 2 * w)) (τ'.mass_nonneg E)]

theorem mass_le_of_narrow {w : ℝ} (b : τ.Between (-w) w E) (l : w ∈ Icc 0 1) :
    τ.mass E ≤ rank τ E + w * ((τ.Z E).im - 2 * (τ.Z (τ.lo 0 E)).im) := by
  obtain ⟨_, _⟩ := l
  have := two_le_pi
  have c : 1 / 2 ≤ cos (w / 2) := by nlinarith [one_sub_sq_div_two_le_cos (x := w / 2)]
  have s : sin (w / 2) ≤ w * cos (w / 2) := by nlinarith [sin_le (x := w / 2) (by linarith)]
  have u := τ.mass_mul_cos_le (θ := -(w / 2)) (w := w / 2) (b.above.between_lo 0).mono (by angles)
  have v := τ.mass_mul_cos_le (θ := w / 2) (w := w / 2) (b.below.between_hi 0).mono (by angles)
  have p := proj_bot τ _ ▸ τ.proj_nonneg (θ := -(π / 2)) (b.above.between_lo 0).mono
  have q := proj_top τ _ ▸ τ.proj_nonneg (θ := π / 2) (b.below.between_hi 0).mono
  simp only [Stability.proj, cos_neg, sin_neg] at u v
  rw [← τ.mass_lo_add_hi 0 E, rank, τ.additive (τ.isExt 0 E), Complex.add_re, Complex.add_im]
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right s (add_nonneg p q)]) (one_half_pos.trans_le c)

namespace IsIterated

omit [IsTriangulated D] [IsTriangulated M] in
theorem Z : IsIterated k C row σ τ → ∀ E, τ.Z E = k.prod row σ.Z E := fun ⟨_, i, h⟩ => i.Z h

omit [IsTriangulated D] [IsTriangulated M] in
theorem le : IsIterated k C row σ τ → 4 ≤ C := fun ⟨_, i, _⟩ => i.le

omit [IsTriangulated D] [IsTriangulated M] in
theorem additive {ζ : D → ℂ} : IsIterated k C row σ τ → TriAdditive ζ → TriAdditive (k.prod row ζ) := fun ⟨_, i, _⟩ a =>
  .sum (fun n => .const_mul (fun _ _ _ t => a (i.exact n t)) _) _

omit [IsTriangulated M] in
theorem deform (h : IsIterated k C row σ τ) {ζ : D → ℂ} (add : TriAdditive ζ) (p : 0 ≤ d) (l : C * d ≤ 1) (b : ∀ A, ‖ζ A‖ ≤ d * σ.mass A) :
    ∃ σ' τ', IsIterated k C row σ' τ' ∧ (∀ A, σ'.Z A = σ.Z A + ζ A) ∧ σ.Turns σ'.toSlicing id 1 ∧ τ.Turns τ'.toSlicing id (C * d) := by
  obtain ⟨rel, i, h⟩ := h
  have q : d ≤ 1 / 4 := by nlinarith [i.le]
  obtain ⟨σ', z, -, t, c⟩ := exists_deform (i.complete h) (σ.additive.add add) ⟨p, q⟩ (by simpa)
  obtain ⟨τ', h, u⟩ := i.lift h p l t c (by simpa [z])
  exact ⟨σ', τ', ⟨rel, i, h⟩, congrFun z, t.mono, u⟩

omit [IsTriangulated M] in
theorem shear (h : IsIterated k C row σ τ) {t : D → ℝ} (b : IsTest σ t d) (p : 0 ≤ d) (l : C * d ≤ 1) :
    ∃ σ' τ', IsIterated k C row σ' τ' ∧ IsShear σ σ' (fun A => (σ.Z A).im + t A) ∧ τ.Turns τ'.toSlicing id (C * d) := by
  obtain ⟨σ', τ', h, z, t, u⟩ := h.deform ((b.1.map Complex.ofRealHom.toAddMonoidHom).const_mul .I) p l (by simpa using b.2)
  have re A : rank σ' A = rank σ A := by simp [rank, z]
  exact ⟨σ', τ', h, ⟨re, by simp [z], fun _ => ⟨below_of_rank_eq t.symm fun A => (re A).symm, below_of_rank_eq t re⟩⟩, u⟩

theorem bogomolov (h : IsIterated k C row σ τ) (E : M) : ‖k.prod row (fun A => conj (σ.Z A)) E‖ ≤ τ.mass E := by
  have C₄ := h.le
  let S := {N : ℝ | 1 ≤ N ∧ ∀ σ τ, IsIterated k C row σ τ → ∀ E, ‖k.prod row (fun A => conj (σ.Z A)) E‖ ≤ N * τ.mass E}
  have mem {N} (h : ∀ σ τ, IsIterated k C row σ τ → ∀ E, ‖k.prod row (fun A => conj (σ.Z A)) E‖ ≤ N * τ.mass E) : max 1 N ∈ S :=
    ⟨le_max_left .., fun σ τ i E => (h σ τ i E).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by simp))⟩
  obtain ⟨N, ⟨one, B⟩, least⟩ : ∃ N, IsLeast S N := by
    refine ⟨_, IsClosed.isLeast_csInf ?_ ⟨_, mem (N := ∑ n ∈ k.rows, ‖k.coeff n‖ * k.lower n) fun σ τ ⟨_, i, h⟩ E => ?_⟩ ⟨1, fun _ h => h.1⟩⟩
    · simp only [S, ofPred_and, ofPred_forall]
      exact isClosed_Ici.inter (by repeat first | exact isClosed_le continuous_const (by fun_prop) | refine isClosed_iInter fun _ => ?_)
    · rw [Finset.sum_mul]
      exact norm_sum_le_of_le _ fun n _ => by grw [norm_mul, Complex.norm_conj, σ.norm_Z_le, i.le_mass h, mul_assoc]
  obtain rfl | one := one.eq_or_lt
  · simpa using B σ τ h E
  have ev {f g : ℝ → ℝ} (l : f 0 < g 0) (a : Continuous f) (b : Continuous g) := (a.tendsto 0).eventually_lt (b.tendsto 0) l
  obtain ⟨d, p, l₁, l₂, l₃⟩ : ∃ d > 0, C * d < 1 ∧ d * N < 1 - 2 * (C * d) ^ 2 ∧ 2 * N * C ^ 2 * d + (1 - 2 * (C * d) ^ 2) < N ^ 2 := by
    refine ((ev ?_ ?_ ?_).and ((ev ?_ ?_ ?_).and (ev ?_ ?_ ?_))).exists_gt <;> first | fun_prop | nlinarith
  set c := 1 - 2 * (C * d) ^ 2 with hc
  have c₀ : 0 < c := lt_trans (by positivity) l₂
  refine absurd (least (mem (N := (N + c * d) / (c + N * d)) fun σ τ h => ?_)) (not_le.2 (max_lt one ?_))
  swap
  · rw [div_lt_iff₀ (by positivity)]; linear_combination d * l₃ - N * hc
  have ex (u : ℂ) (e : ‖u‖ = d) := h.deform (ζ := fun A => u * conj (σ.Z A)) ((σ.additive.map (starRingEnd ℂ).toAddMonoidHom).const_mul u) p.le l₁.le
    fun A => by grw [norm_mul, e, Complex.norm_conj, σ.norm_Z_le]
  have w : C * d ∈ Icc 0 1 := ⟨by positivity, l₁.le⟩
  refine τ.le_mass_of_thin (w := C * d) (by positivity) (fun _ A E B t => ?_) fun θ E b => ?_
  · exact (congrArg _ (h.additive (σ.additive.map (starRingEnd ℂ).toAddMonoidHom) t.1)).trans_le (norm_add_le ..)
  obtain ⟨u, e, e₁, e₂⟩ := exists_opposite (τ.Z E) (k.prod row (fun A => conj (σ.Z A)) E) p.le
  obtain ⟨σ', τ', h', z, -, t⟩ := ex u e
  have m := mass_le_of_thin ((Turns.refl _).mono w.1) b w
  have m' := mass_le_of_thin t b w
  have b' := B σ' τ' h' E
  rw [h'.Z, k.prod_eq row z, ← h.Z, e₁, abs_of_nonneg (by grw [B σ τ h, ← m, ← mul_assoc, l₂, sub_self]; simp)] at m'
  rw [k.prod_eq row (f := fun A => conj (σ.Z A)) (u := conj u) (g := σ.Z) (by simp [z]), ← h.Z, e₂] at b'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  grw [← τ.norm_Z_le]
  rw [← hc] at m'
  linear_combination N * m' + c * le_of_abs_le b'

theorem exists_sheared (h : IsIterated k C row σ τ) (p : 0 < d) (l : C * d ≤ 1 / 2) (n : ℕ) :
    ∃ σ' τ', IsIterated k C row σ' τ' ∧ IsShear σ σ' (fun A => (1 + n * d) * (σ.Z A).im) ∧ ∀ E,
      (1 - 2 * (C * d) ^ 2) ^ n * (τ'.mass E + ((1 + n * d) ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖) ≤ (1 + n * d) ^ 2 * τ.mass E := by
  have w : 0 < C * d := mul_pos (by linarith [h.le]) p
  have c₀ : 0 ≤ 1 - 2 * (C * d) ^ 2 := by nlinarith
  induction n with
  | zero => exact ⟨σ, τ, h, ⟨fun _ => rfl, by simp, fun _ => .rfl⟩, by simp⟩
  | succ n ih =>
    obtain ⟨σ', τ', h', s, m⟩ := ih
    have one : 1 ≤ 1 + n * d := le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_succ, add_one_mul, ← add_assoc]
    generalize 1 + n * d = y at *
    obtain ⟨q, q₁, e⟩ : ∃ q, 1 ≤ q ∧ y + d = q * y := ⟨(y + d) / y, (one_le_div (by linarith)).2 (by linarith), by field_simp⟩
    obtain ⟨σ'', τ'', h'', s', t⟩ := h'.shear (d := d) ((s.isTest.const_mul (q - 1)).mono (by rw [abs_of_nonneg (by linarith)]; nlinarith)) p.le (by linarith)
    replace s' : IsShear σ σ'' fun A => q * y * (σ.Z A).im := by convert s.trans s' using 2; rw [s.im]; ring
    rw [e]
    refine ⟨σ'', τ'', h'', s', fun E => ?_⟩
    have q₂ : 0 ≤ q ^ 2 - 1 := by nlinarith
    have y₂ : 0 ≤ y ^ 2 - 1 := by nlinarith
    suffices step : (1 - 2 * (C * d) ^ 2) * (τ''.mass E + (q ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖) ≤ q ^ 2 * τ'.mass E by
      have : 0 ≤ (1 - 2 * (C * d) ^ 2) ^ n * (C * d) ^ 2 * q ^ 2 * (y ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖ := by positivity
      rw [pow_succ _ n]
      linear_combination (1 - 2 * (C * d) ^ 2) ^ n * step + q ^ 2 * m E + 2 * this
    refine τ'.le_mass_of_thin (φ := fun E => (1 - 2 * (C * d) ^ 2) * (τ''.mass E + (q ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖)) w
      (fun _ A E B t => ?_) (fun θ E b => ?_) E
    · have a : TriAdditive (k.prod row (rank σ ·)) := h.additive ((rank_additive σ).map Complex.ofRealHom.toAddMonoidHom)
      grw [τ''.isNorm.le_add t.1, a t.1, norm_add_le]; linarith
    have z {ρ : Stability D} {u : ℝ} (s : IsShear σ ρ fun A => u * (σ.Z A).im) :=
      k.prod_eq row (ζ := ρ.Z) (f := (rank σ ·)) (u := u * .I) (g := fun A => (σ.Z A).im) (fun A => Complex.ext (by simpa [rank] using s.re A) (by simp [s.im])) E
    have a := τ'.norm_Z_le E
    have b' := h'.bogomolov E
    have u := mass_le_of_thin t b ⟨w.le, by linarith⟩
    rw [h'.Z, z s] at a
    rw [k.prod_eq row (f := (rank σ ·)) (u := -(y * .I)) (g := fun A => (σ.Z A).im)
      fun A => Complex.ext (by simpa [rank] using s.re A) (by simp [s.im]), neg_mul, ← sub_eq_add_neg] at b'
    rw [h''.Z, z s', Complex.ofReal_mul, mul_assoc (q : ℂ), mul_assoc (q : ℂ)] at u
    linarith [norm_shear_le a b' q₁, show 0 ≤ (C * d) ^ 2 * (q ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖ by positivity]

theorem mass_row_le (h : IsIterated k C row σ τ) (l : 1 < y) (s : IsShear σ σ' fun A => y * (σ.Z A).im) (a : ℤ) (E : M) :
    σ'.mass (row a E) ≤ |k.lower a| * (y ^ 2 * τ.mass E - (y ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖) := by
  have y₂ : 0 ≤ y ^ 2 - 1 := by nlinarith
  suffices (1 - 0) * (σ'.mass (row a E) + |k.lower a| * ((y ^ 2 - 1) * ‖k.prod row (rank σ ·) E‖)) ≤ |k.lower a| * (y ^ 2 * τ.mass E) by linarith
  refine le_of_tendsto (((tendsto_const_div_atTop_nhds_zero_nat (2 * (C * (y - 1)) ^ 2)).const_sub 1).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (C * (y - 1))).eventually_le_const one_half_pos] with n p u
  have n₀ : (0 : ℝ) < n := Nat.cast_pos.2 p
  have d₀ := div_pos (sub_pos.2 l) n₀
  rw [mul_div_assoc] at u
  obtain ⟨ρ, τ', ⟨_, i, h'⟩, s', m⟩ := h.exists_sheared d₀ u n
  rw [mul_div_cancel₀ _ n₀.ne', add_sub_cancel] at s' m
  obtain rfl := s.unique s'
  have w : 0 < C * ((y - 1) / n) := mul_pos (by linarith [h.le]) d₀
  have c₀ : 0 ≤ 1 - 2 * (C * ((y - 1) / n)) ^ 2 := by nlinarith
  have b : 1 - 2 * (C * (y - 1)) ^ 2 / n ≤ (1 - 2 * (C * ((y - 1) / n)) ^ 2) ^ n := by
    refine le_trans (le_of_eq ?_) (one_add_mul_sub_le_pow (by linarith) n)
    field_simp; ring
  have := σ'.mass_nonneg (row a E)
  grw [b, ← m E, i.le_mass h', mul_le_mul_of_nonneg_right (le_abs_self (k.lower a)) (τ'.mass_nonneg E)]
  linarith

theorem mass_row_le_of_semistable (h : IsIterated k C row σ τ) {t : D → ℝ} {ε b : ℝ} (test : IsTest σ t ε) (p : 0 ≤ ε) (small : (C + 1) * ε ≤ 1 / 2)
    (narrow : τ.Between (-ε) ε E) (top : (τ.Z E).im + (k.prod row (t ·) E).re ≤ b)
    (sub : ∀ A B, IsExt A E B → InHeart τ A → InHeart τ B → -b ≤ (τ.Z A).im + (k.prod row (t ·) A).re)
    (l : 1 < y) (s : IsShear σ σ' fun A => y * ((σ.Z A).im + t A)) (a : ℤ) :
    σ'.mass (row a E) ≤ |k.lower a| * (‖k.prod row (rank σ ·) E‖ + y ^ 2 * (3 * (C + 1) * ε * b + ‖k.prod row (fun A => ↑((σ.Z A).im + t A)) E‖)) := by
  have := two_le_pi
  have c : 0 ≤ C * ε := mul_nonneg (by linarith [h.le]) p
  obtain ⟨ρ, τ', h', r, u⟩ := h.shear test p (by linarith)
  have im A : (τ'.Z A).im = (τ.Z A).im + (k.prod row (t ·) A).re := by
    rw [h'.Z, k.prod_eq row (f := σ.Z) (u := .I) (g := (t ·)) fun A => Complex.ext (by simpa [rank] using r.re A) (by simp [r.im]), ← h.Z]; simp
  have re : rank τ' E ≤ ‖k.prod row (rank σ ·) E‖ + ‖k.prod row (fun A => ↑((σ.Z A).im + t A)) E‖ := by
    rw [rank, h'.Z, k.prod_eq row (f := (rank σ ·)) (u := .I) (g := fun A => ↑((σ.Z A).im + t A))
      fun A => Complex.ext (by simpa [rank] using r.re A) (by simp [r.im])]
    exact (Complex.re_le_norm _).trans ((norm_add_le ..).trans (by rw [norm_mul, Complex.norm_I, one_mul]))
  have w := u.between narrow
  have m := mass_le_of_narrow (w := (C + 1) * ε) (E := E) w.mono ⟨by linarith, by linarith⟩
  have low := sub _ _ (τ'.isExt 0 E) (u.symm.between (w.lo 0)).mono (u.symm.between (w.hi 0)).mono
  rw [← im] at top low
  refine (h'.mass_row_le l (by simpa only [r.im] using r.symm.trans s) a E).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have : 0 ≤ (C + 1) * ε := by linarith
  simp only [r.re]
  linear_combination y ^ 2 * (m + re + (C + 1) * ε * (top + 2 * low))

end IsIterated
end FormsAsCovers.Shear
