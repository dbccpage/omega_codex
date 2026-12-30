import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.PhaseWeights

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset MeasureTheory
open scoped ContDiff

variable {n : ℕ} {x : Point n} {c d k : ℤ} {A B : FormOperator n} {Ω : Type} [MeasurableSpace Ω]

structure Mono (j : ℕ) (q : Flat n → ℂ) : Prop extends IsMono j q where
  spin : ∃ w, Spin w q

inductive TranslationPolynomial (d : ℤ) : (Flat n → FormOperator n) → Prop
  | mono {j : ℕ} {q : Flat n → ℂ} {B : FormOperator n} : Mono j q → Deg (d - j) B → TranslationPolynomial d fun v => q v • B
  | zero : TranslationPolynomial d 0
  | add {S T : Flat n → FormOperator n} : TranslationPolynomial d S → TranslationPolynomial d T → TranslationPolynomial d (S + T)

lemma TranslationPolynomial.integrate {T : Flat n → FormOperator n} (p : TranslationPolynomial (d - 1) T) (e a) : ∃ U, TranslationPolynomial d U ∧ U 0 = 0 ∧
    ∀ v W x (t : ℝ), HasDerivAt (fun t : ℝ => U (t • v) W x) (-tw e (v a) • T (t • v) W x) t := by
  induction p with
  | @mono j q B m b =>
    refine ⟨_, .mono (j := j + 1) (q := fun v => -tw e (v a) * q v / (j + 1)) ⟨⟨by have := m.smooth; fun_prop, fun R v => by simp [m.smul]; ring⟩,
      let ⟨w, s⟩ := m.spin; ⟨_, ((Spin.coord e a).neg.mul s).div _⟩⟩
      b.mono, by simp, fun v W x t => ?_⟩
    convert ((hasDerivAt_pow (j + 1) (t : ℂ)).comp_ofReal.mul_const (-tw e (v a) * q v / (j + 1))).smul_const (B W x) using 1
    · ext1 t; simp only [LinearMap.smul_apply, Forms.smul_apply]; congr 1; simp [m.smul]; ring
    · simp only [LinearMap.smul_apply, Forms.smul_apply, smul_smul]; congr 1
      have := Nat.cast_add_one_ne_zero (R := ℂ) j
      simp [m.smul]; field_simp
  | zero => exact ⟨0, .zero, rfl, fun _ _ _ _ => by simpa using hasDerivAt_const ..⟩
  | add _ _ f g =>
    obtain ⟨_, p, z, f⟩ := f; obtain ⟨_, q, y, g⟩ := g
    exact ⟨_, p.add q, by simp [z, y], fun v W x t => ((f v W x t).add (g v W x t)).congr_deriv (smul_add ..).symm⟩

theorem _root_.FormsAsCovers.Infinity.Tail.Deg.exists_translationPolynomial_conj (b : Deg d B) : ∃ T, TranslationPolynomial d T ∧ ∀ v, move (-v) * B * move v = T v := by
  induction b.nil generalizing d with
  | zero => exact ⟨0, .zero, by simp⟩
  | @step B _ h =>
  have y (e v) : Deg (-1) (flatDeriv (n := n) e v) := (differentialOrder_flat v).wd e
  choose T p k using fun q : Bool × Period n => h q.1 (Pi.single q.2 1) (d := d - 1) (((y _ _).mul b).sub (b.mul (y _ _)))
  choose U u z f using fun q => (p q).integrate q.1 q.2
  refine ⟨_, (TranslationPolynomial.mono ⟨isMono_one, 0, by simp [Spin]⟩ b.mono).add (sum_induction U (TranslationPolynomial d) (s := univ) (fun _ _ => .add) .zero fun q _ => u q),
    fun v => FormOperator.ext fun W x m => ?_⟩
  have s : along v = ∑ q : Bool × Period n, tw q.1 (v q.2) • flatDeriv q.1 (Pi.single q.2 1) := FormOperator.ext fun W x m => by
    simp [along, flatDeriv, wd_apply m, flatVectorField_eq_sum v, wirtinger_sum_right, wirtinger_smul_right, Fintype.sum_prod_type, -Fintype.sum_sum_type, add_comm]
  have D (t : ℝ) := ((hasDerivAt_conj b.mem W m v t).fun_sub (HasDerivAt.fun_sum (u := univ) fun q _ => f q v W x t)).congr_deriv (g' := 0) (by
    simp [← k, s, ad, smul_sub, sum_sub_distrib, sum_add_distrib]; abel)
  have := is_const_of_deriv_eq_zero (fun t => (D t).differentiableAt) (fun t => (D t).deriv) 1 0
  simpa [z, sub_eq_iff_eq_add] using this

inductive IsHomogeneousSmoothing (d : ℤ) : (ℝ → FormOperator n) → Prop
  | mono (j : ℕ) (φ : BumpWithPhaseWeight n) {B : FormOperator n} : Deg (d - j) B → IsHomogeneousSmoothing d fun R => (R : ℂ) ^ j • (mollify φ R * B)
  | zero : IsHomogeneousSmoothing d 0
  | add {S T : ℝ → FormOperator n} : IsHomogeneousSmoothing d S → IsHomogeneousSmoothing d T → IsHomogeneousSmoothing d (S + T)

variable {S T U : ℝ → FormOperator n}

lemma _root_.FormsAsCovers.Infinity.Tail.Deg.mul_conv_induction (b : Deg d B) (κ : Kernel n Ω) (P : (ℝ → FormOperator n) → Prop) (zero : P 0) (add : ∀ S T, P S → P T → P (S + T))
    (mono : ∀ (j : ℕ) q (m : Mono j q) A, Deg (d - j) A → P fun R => (R : ℂ) ^ j • (conv (κ.weight m.smooth.continuous) R * A)) :
    P fun R => B * conv κ R := by
  obtain ⟨T, p, e⟩ := b.exists_translationPolynomial_conj
  obtain ⟨S, s, k⟩ : ∃ S, P S ∧ ∀ (R : ℝ) W, ∀ x ∈ dom n, Integrable (fun a => κ.φ a • T (R • κ.pos a) W (shift (R • κ.pos a) x)) κ.μ ∧
      S R W x = ∫ a, κ.φ a • T (R • κ.pos a) W (shift (R • κ.pos a) x) ∂κ.μ := by
    clear e
    induction p with
    | @mono j q A m a =>
      refine ⟨_, mono j q m A a, fun R W x h => ?_⟩
      have this (a : Ω) (y : Point n) : κ.φ a • (q (R • κ.pos a) • A) W y = (R : ℂ) ^ j • (κ.weight m.smooth.continuous).φ a • A W y := by
        simp only [LinearMap.smul_apply, Forms.smul_apply, m.smul, Kernel.weight]; module
      simp only [this, integral_smul]
      exact ⟨(conv_integrable (κ.weight m.smooth.continuous) R (A W) h).smul ((R : ℂ) ^ j), congrArg ((R : ℂ) ^ j • ·) (conv_apply _ R (A W) h)⟩
    | zero => exact ⟨0, zero, by simp⟩
    | add _ _ f g =>
      obtain ⟨_, p, f⟩ := f; obtain ⟨_, q, g⟩ := g
      refine ⟨_, add _ _ p q, fun R W x h => ?_⟩
      obtain ⟨i, f⟩ := f R W x h; obtain ⟨j, g⟩ := g R W x h
      simp only [Pi.add_apply, LinearMap.add_apply, Forms.add_apply, smul_add, f, g]
      exact ⟨i.add j, (integral_add i j).symm⟩
  convert s with R
  refine FormOperator.ext fun W x h => ?_
  rw [(k R W x h).2]; simpa [← e, shift_shift] using op_conv κ R (ops_le b.mem) W h

def ShiftsSmoothingDegree (d : ℤ) (T : ℝ → FormOperator n) : Prop := ∀ c k S, IsHomogeneousSmoothing c S → c + d ≤ k → IsHomogeneousSmoothing k (T * S) ∧ IsHomogeneousSmoothing k (S * T)

lemma IsHomogeneousSmoothing.le (s : IsHomogeneousSmoothing d S) (h : d ≤ k := by omega) : IsHomogeneousSmoothing k S := by
  induction s with
  | mono j φ b => exact .mono j φ b.mono
  | zero => exact .zero
  | add _ _ a b => exact a.add b

namespace ShiftsSmoothingDegree

lemma of (h : ∀ c (j : ℕ) (φ : BumpWithPhaseWeight n) B, Deg (c - j) B → (IsHomogeneousSmoothing (c + d) fun R => (R : ℂ) ^ j • (T R * mollify φ R * B)) ∧
    IsHomogeneousSmoothing (c + d) fun R => (R : ℂ) ^ j • (mollify φ R * (B * T R))) : ShiftsSmoothingDegree d T := fun c k S s l => by
  induction s with
  | mono j φ b => simpa only [Pi.mul_def, mul_smul_comm, smul_mul_assoc, mul_assoc] using (h c j φ _ b).imp (·.le l) (·.le l)
  | zero => simpa using IsHomogeneousSmoothing.zero
  | add _ _ a b => rw [mul_add, add_mul]; exact ⟨a.1.add b.1, a.2.add b.2⟩

lemma add (a : ShiftsSmoothingDegree d T) (b : ShiftsSmoothingDegree d U) : ShiftsSmoothingDegree d (T + U) := fun c k S s l => by
  rw [mul_add, add_mul]; exact ⟨(a c k S s l).1.add (b c k S s l).1, (a c k S s l).2.add (b c k S s l).2⟩

lemma left (a : ShiftsSmoothingDegree d T) (s : IsHomogeneousSmoothing c S) (h : c + d ≤ k := by omega) : IsHomogeneousSmoothing k (T * S) := (a c k S s h).1
lemma right (a : ShiftsSmoothingDegree d T) (s : IsHomogeneousSmoothing c S) (h : c + d ≤ k := by omega) : IsHomogeneousSmoothing k (S * T) := (a c k S s h).2

lemma mul (a : ShiftsSmoothingDegree d T) (b : ShiftsSmoothingDegree c U) (h : d + c ≤ k := by omega) : ShiftsSmoothingDegree k (T * U) := fun i _ _ s _ => by
  rw [mul_assoc, ← mul_assoc _ T]; exact ⟨a.left (b.left (k := i + c) s), b.right (a.right (k := i + d) s)⟩

end ShiftsSmoothingDegree

lemma _root_.FormsAsCovers.Infinity.Tail.Deg.shiftsSmoothingDegree_const (a : Deg d A) : ShiftsSmoothingDegree d fun _ => A := .of fun c j φ B b =>
  ⟨a.mul_conv_induction φ.kernel (fun T => IsHomogeneousSmoothing (c + d) fun R => (R : ℂ) ^ j • (T R * B)) (by simp; exact .zero)
    (fun _ _ s t => by simp only [Pi.add_apply, add_mul, smul_add]; exact s.add t) fun i q m A a => by
      convert IsHomogeneousSmoothing.mono (d := c + d) (j + i) ⟨φ.weight m.smooth, _, φ.spin.mul m.spin.choose_spec⟩ (a.mul b) using 2
      simp only [smul_mul_assoc, pow_add, mul_smul, mul_assoc]; rfl, .mono j φ (b.mul a)⟩

lemma shiftsSmoothingDegree_conv {κ : Kernel n Ω} (round : κ.IsRound) : ShiftsSmoothingDegree 0 (conv κ) := .of fun c j φ B b => by
  refine ⟨?_, b.mul_conv_induction κ (fun T => IsHomogeneousSmoothing (c + 0) fun R => (R : ℂ) ^ j • (mollify φ R * T R)) (by simp; exact .zero)
    (fun _ _ s t => by simp only [Pi.add_apply, mul_add, smul_add]; exact s.add t) fun i q m A a => ?_⟩
  · obtain ⟨ψ, e⟩ := φ.conv round; simp only [e]; exact .mono j ψ b.mono
  · obtain ⟨ψ, e⟩ := φ.conv_weight round m.smooth.continuous m.spin.choose_spec
    simp only [mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc, e]; exact .mono _ ψ a.mono

lemma shiftsSmoothingDegree_pow_smul_one (i : ℕ) : ShiftsSmoothingDegree i fun R : ℝ => ((R : ℂ) ^ i • 1 : FormOperator n) := .of fun c j φ B b => by
  simpa [smul_smul, pow_add] using IsHomogeneousSmoothing.mono (d := c + i) (j + i) φ b.mono

lemma ShiftsSmoothingDegree.sub (a : ShiftsSmoothingDegree d T) (b : ShiftsSmoothingDegree d U) : ShiftsSmoothingDegree d (T - U) := by
  convert a.add (Deg.one.neg.shiftsSmoothingDegree_const.mul b) using 1; ext1; simp [sub_eq_add_neg]

lemma IsHomogeneousSmoothing.sub (a : IsHomogeneousSmoothing d T) (b : IsHomogeneousSmoothing d U) : IsHomogeneousSmoothing d (T - U) := by
  convert a.add (Deg.one.neg.shiftsSmoothingDegree_const.left b) using 1; ext1; simp [sub_eq_add_neg]

lemma IsHomogeneousSmoothing.dilate (s : IsHomogeneousSmoothing d S) {r : ℝ} (h : r ≠ 0) : IsHomogeneousSmoothing d fun R => S (r * R) := by
  induction s with
  | mono j φ b =>
    obtain ⟨ψ, e⟩ := φ.dilate h
    convert IsHomogeneousSmoothing.mono j ψ (b.smul ((r : ℂ) ^ j)) using 2
    simp only [e, mul_smul_comm]; push_cast; module
  | zero => exact .zero
  | add _ _ a b => exact a.add b

lemma ShiftsSmoothingDegree.double (t : ShiftsSmoothingDegree d T) : ShiftsSmoothingDegree d fun R => T (2 * R) := fun c k S s l => by
  simpa [Pi.mul_def] using (t c k _ (s.dilate (r := 2⁻¹) (by simp)) l).imp (·.dilate two_ne_zero) (·.dilate two_ne_zero)

lemma shiftsSmoothingDegree_two_K0 : ShiftsSmoothingDegree 2 (K₀ (n := n)) := by
  convert (shiftsSmoothingDegree_pow_smul_one 2).mul (k := 2) (((deg_gauge (n := n)).1.shiftsSmoothingDegree_const.mul (k := 0) (deg_lefschetz.shiftsSmoothingDegree_const.mul (k := 0) (shiftsSmoothingDegree_conv (κ := green n) (exists_green n).choose_spec.choose_spec.1))).mul (k := 0) deg_gauge.2.shiftsSmoothingDegree_const) using 1
  ext1; simp only [K₀, Pi.mul_apply, smul_mul_assoc, one_mul]

lemma shiftsSmoothingDegree_one_sub_hat_pow (i : ℕ) : ShiftsSmoothingDegree 0 fun R => (1 - hat (K₀ R) : FormOperator n) ^ i := by
  have p := (deg_d₁ (n := n)).shiftsSmoothingDegree_const; have q := (deg_d₂ (n := n)).shiftsSmoothingDegree_const; have r := shiftsSmoothingDegree_two_K0 (n := n)
  have : ShiftsSmoothingDegree 0 fun R => (1 - hat (K₀ R) : FormOperator n) := Deg.one.shiftsSmoothingDegree_const.sub (((((p.mul (k := -2) q).mul r).sub ((p.mul (k := 1) r).mul q)).add
    ((q.mul (k := 1) r).mul p)).sub ((r.mul (k := 1) q).mul p))
  induction i with
  | zero => exact Deg.one.shiftsSmoothingDegree_const
  | succ i h => exact h.mul this

theorem spun_zero_P : IsHomogeneousSmoothing 0 (P (n := n)) := by
  obtain ⟨φ, round, -, e⟩ := Newton.exists_step (n := n)
  have m : IsHomogeneousSmoothing 0 (mollify φ) := by simpa using IsHomogeneousSmoothing.mono (d := 0) 0 ⟨φ, 0, spin_of_round round⟩ Deg.one
  have this (i : ℕ) : IsHomogeneousSmoothing 0 fun R => (1 - hat (K₀ R)) ^ i - (1 - hat (K₀ R) - mollify φ R) ^ i := by
    induction i with
    | zero => simp only [pow_zero, sub_self]; exact .zero
    | succ i h =>
      convert ((shiftsSmoothingDegree_one_sub_hat_pow i).left (k := 0) m).add (((shiftsSmoothingDegree_one_sub_hat_pow 1).sub (U := mollify φ) (shiftsSmoothingDegree_conv round)).right h) using 1
      ext1 R; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, pow_succ _ i, pow_one]
      generalize (1 - hat (K₀ R) : FormOperator n) = A; generalize (A - mollify φ R) ^ i = B; noncomm_ring
  convert this (2 * n + 1) with R; rw [pow_of_raises (e R), sub_zero]; rfl

theorem spun_two_homotopy : IsHomogeneousSmoothing 2 (Newton.S (n := n)) := by
  have s (j : ℕ) : ShiftsSmoothingDegree 0 fun R => ∑ i ∈ range (j + 1), (1 - hat (K₀ R) : FormOperator n) ^ i := by
    induction j with
    | zero => simpa using shiftsSmoothingDegree_one_sub_hat_pow 0
    | succ j h => simp only [sum_range_succ _ (j + 1)]; exact h.add (shiftsSmoothingDegree_one_sub_hat_pow (j + 1))
  have k : ShiftsSmoothingDegree 2 (K (n := n)) := by
    convert shiftsSmoothingDegree_two_K0.mul (k := 2) (s (2 * n)) using 1; ext1; simp only [Pi.mul_apply, K]
  convert (k.double.right (k := 2) spun_zero_P).sub (k.left (spun_zero_P.dilate two_ne_zero)) using 1
  ext1; simp only [Pi.sub_apply, Pi.mul_apply, Newton.S]

end FormsAsCovers.Summit.Tempered.Leaf
