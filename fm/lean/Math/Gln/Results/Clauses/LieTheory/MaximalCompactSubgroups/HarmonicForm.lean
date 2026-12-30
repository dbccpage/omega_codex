import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology NormedSpace
open scoped ComplexOrder

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Harmonic

variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]

def q (x : Matrix n n ℂ) : ℝ := (xᴴ * x).trace.re

omit [DecidableEq n] in
theorem q_eq (x : Matrix n n ℂ) : q x = ∑ j, ∑ i, ‖x i j‖ ^ 2 := by
  simp only [q, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp

omit [DecidableEq n] in
theorem q_nonneg (x : Matrix n n ℂ) : 0 ≤ q x := by
  rw [q_eq]; positivity

omit [DecidableEq n] in
theorem le_q (x : Matrix n n ℂ) (i j : n) : ‖x i j‖ ^ 2 ≤ q x := by
  rw [q_eq]
  calc ‖x i j‖ ^ 2 ≤ ∑ i, ‖x i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖x i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ i, ‖x i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)

omit [DecidableEq n] in
theorem eq_zero_of_q {x : Matrix n n ℂ} (h : q x = 0) : x = 0 := by
  ext i j
  have h1 := le_q x i j
  rw [h] at h1
  have h2 : ‖x i j‖ ^ 2 = 0 := le_antisymm h1 (by positivity)
  simpa using h2

omit [DecidableEq n] in
theorem q_smul (c : ℝ) (x : Matrix n n ℂ) : q (c • x) = c ^ 2 * q x := by
  simp [q_eq, Finset.mul_sum, mul_pow]

omit [DecidableEq n] in
theorem q_cont : Continuous (q : Matrix n n ℂ → ℝ) :=
  Complex.continuous_re.comp (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace

omit [DecidableEq n] in
theorem q_compact (r : ℝ) : IsCompact {x : Matrix n n ℂ | q x ≤ r} := by
  refine (IsCompact.matrix (isCompact_closedBall (0 : ℂ) (√r))).of_isClosed_subset (isClosed_le q_cont continuous_const) ?_
  intro x hx
  refine Set.mem_matrix.2 fun i j => ?_
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le ((le_q x i j).trans hx)

set_option backward.isDefEq.respectTransparency false in
theorem exp_cont : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) :=
  open scoped Matrix.Norms.Operator in exp_continuous

def Adm (h : ι → Matrix n n ℂ) (g : Matrix n n ℂ) (k X : ι → Matrix n n ℂ) : Prop :=
  ∀ i, g * h i = k i * g ∧ (X i)ᴴ = X i ∧ (k i)ᴴ * k i = exp (X i)

omit [Fintype ι] in
theorem normalise {h : ι → Matrix n n ℂ} {g : Matrix n n ℂ} {k X : ι → Matrix n n ℂ} (hg : g ≠ 0) (H : Adm h g k X) :
    ∃ g', q g' = 1 ∧ Adm h g' k X := by
  have h0 : q g ≠ 0 := fun e => hg (eq_zero_of_q e)
  refine ⟨(√(q g))⁻¹ • g, ?_, fun i => ⟨?_, (H i).2⟩⟩
  · rw [q_smul, inv_pow, Real.sq_sqrt (q_nonneg g), inv_mul_cancel₀ h0]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (H i).1]

theorem exists_min {h : ι → Matrix n n ℂ} {g₀ : Matrix n n ℂ} {k₀ X₀ : ι → Matrix n n ℂ} (hg : g₀ ≠ 0) (H : Adm h g₀ k₀ X₀) :
    ∃ g k X, g ≠ 0 ∧ Adm h g k X ∧ ∀ g' k' X', g' ≠ 0 → Adm h g' k' X' → ∑ i, q (X i) ≤ ∑ i, q (X' i) := by
  obtain ⟨g₁, hq, H₁⟩ := normalise hg H
  set E := ∑ i, q (X₀ i) with hE
  obtain ⟨R, hR⟩ := (q_compact (n := n) E).bddAbove_image (f := fun x => (exp x).trace.re)
    (Complex.continuous_re.comp exp_cont.matrix_trace).continuousOn
  have c1 : Continuous fun p : Matrix n n ℂ × (ι → Matrix n n ℂ) × (ι → Matrix n n ℂ) => p.1 := continuous_fst
  have c2 (i : ι) : Continuous fun p : Matrix n n ℂ × (ι → Matrix n n ℂ) × (ι → Matrix n n ℂ) => p.2.1 i :=
    (continuous_apply i).comp continuous_snd.fst
  have c3 (i : ι) : Continuous fun p : Matrix n n ℂ × (ι → Matrix n n ℂ) × (ι → Matrix n n ℂ) => p.2.2 i :=
    (continuous_apply i).comp continuous_snd.snd
  have cE : Continuous fun p : Matrix n n ℂ × (ι → Matrix n n ℂ) × (ι → Matrix n n ℂ) => ∑ i, q (p.2.2 i) :=
    continuous_finsetSum _ fun i _ => q_cont.comp (c3 i)
  have cA : IsClosed {p : Matrix n n ℂ × (ι → Matrix n n ℂ) × (ι → Matrix n n ℂ) | Adm h p.1 p.2.1 p.2.2} := by
    simp only [Adm, Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    exact (isClosed_eq (c1.matrix_mul continuous_const) ((c2 i).matrix_mul c1)).inter
      ((isClosed_eq (c3 i).matrix_conjTranspose (c3 i)).inter
        (isClosed_eq ((c2 i).matrix_conjTranspose.matrix_mul (c2 i)) (exp_cont.comp (c3 i))))
  have cp : IsCompact {p : Matrix n n ℂ × (ι → Matrix n n ℂ) × (ι → Matrix n n ℂ) |
      q p.1 = 1 ∧ Adm h p.1 p.2.1 p.2.2 ∧ ∑ i, q (p.2.2 i) ≤ E} := by
    refine ((q_compact 1).prod ((isCompact_univ_pi fun _ : ι => q_compact R).prod
      (isCompact_univ_pi fun _ : ι => q_compact E))).of_isClosed_subset
      ((isClosed_eq (q_cont.comp c1) continuous_const).inter (cA.inter (isClosed_le cE continuous_const))) ?_
    rintro ⟨g, k, X⟩ ⟨h1, h2, h3⟩
    have hX (i : ι) : q (X i) ≤ E :=
      (Finset.single_le_sum (f := fun i => q (X i)) (fun _ _ => q_nonneg _) (Finset.mem_univ i)).trans h3
    refine ⟨le_of_eq h1, fun i _ => ?_, fun i _ => hX i⟩
    have h4 : (k i)ᴴ * k i = exp (X i) := (h2 i).2.2
    have h5 : (exp (X i)).trace.re ≤ R := hR ⟨X i, hX i, rfl⟩
    rw [← h4] at h5
    exact h5
  obtain ⟨⟨g, k, X⟩, ⟨h1, h2, h3⟩, hm⟩ := cp.exists_isMinOn ⟨(g₁, k₀, X₀), hq, H₁, le_rfl⟩ cE.continuousOn
  refine ⟨g, k, X, ?_, h2, fun g' k' X' hg' H' => ?_⟩
  · rintro rfl
    simp [q] at h1
  · obtain ⟨g₂, hq₂, H₂⟩ := normalise hg' H'
    rcases le_total (∑ i, q (X' i)) E with h4 | h4
    · exact isMinOn_iff.1 hm (g₂, k', X') ⟨hq₂, H₂, h4⟩
    · exact le_trans h3 h4

omit [Fintype ι] in
theorem isUnit_of_span {h k : ι → Matrix n n ℂ} {g : Matrix n n ℂ} (hs : Submodule.span ℂ (Set.range h) = ⊤) (hg : g ≠ 0)
    (H : ∀ i, g * h i = k i * g) : IsUnit g := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, hgv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have all (x : Matrix n n ℂ) : (g * x) *ᵥ v = 0 := by
    have hx : x ∈ Submodule.span ℂ (Set.range h) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [H, ← mulVec_mulVec, hgv, mulVec_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, add_mulVec, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mul_smul, smul_mulVec, hx, smul_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  apply hg
  ext i a
  have h1 := congrFun (all (Matrix.single a j 1)) i
  have h2 : ((g * Matrix.single a j (1 : ℂ)) *ᵥ v) i = g i a * v j := by
    simp [mulVec, dotProduct, Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [h2] at h1
  exact (mul_eq_zero.1 h1).resolve_right hj

theorem deriv_gen {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (τ : A →L[ℝ] ℝ) (Z W a b : A) :
    HasDerivAt (fun t : ℝ => τ (exp (t • W) * a * exp (t • Z) * (exp (t • Z) * b * exp (t • W))))
      (τ (W * a * b + a * Z * b + a * Z * b + a * b * W)) 0 := by
  have hZ := hasDerivAt_exp_smul_const Z (0 : ℝ)
  have hW := hasDerivAt_exp_smul_const W (0 : ℝ)
  have h := ((hW.mul_const a).fun_mul hZ).fun_mul ((hZ.mul_const b).fun_mul hW)
  have h' : HasDerivAt (fun t : ℝ => exp (t • W) * a * exp (t • Z) * (exp (t • Z) * b * exp (t • W)))
      (W * a * b + a * Z * b + a * Z * b + a * b * W) 0 := by
    convert h using 1
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    noncomm_ring
  exact τ.hasFDerivAt.comp_hasDerivAt 0 h'

def tau (M : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ where
  toFun x := (M * x).trace.re
  map_add' x y := by simp [Matrix.mul_add]
  map_smul' c x := by simp
  cont := Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace

set_option backward.isDefEq.respectTransparency false in
theorem deriv_mat (M Z W a b : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => (M * (exp (t • W) * a * exp (t • Z) * (exp (t • Z) * b * exp (t • W)))).trace.re)
      (M * (W * a * b + a * Z * b + a * Z * b + a * b * W)).trace.re 0 :=
  open scoped Matrix.Norms.Operator in deriv_gen (tau M) Z W a b

theorem tr_id (V a a' b b' Z W : Matrix n n ℂ) (ha : a' * a = 1) (hb : b' * b = 1) (hV : V * (a * b) = a * b * V) :
    (V * (b' * a') * (W * a * b + a * Z * b + a * Z * b + a * b * W)).trace.re =
      2 * (W * V).trace.re + 2 * (Z * (b * V * b')).trace.re := by
  have hab : b' * a' * (a * b) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a', ha, Matrix.one_mul, hb]
  have hab' : a * b * (b' * a') = 1 := mul_eq_one_comm.1 hab
  have t1 : (V * (b' * a') * (W * a * b)).trace = (W * V).trace := by
    have e1 : V * (b' * a') * (W * a * b) = V * (b' * a') * W * (a * b) := by simp only [Matrix.mul_assoc]
    have e2 : a * b * (V * (b' * a') * W) = a * b * V * (b' * a') * W := by simp only [Matrix.mul_assoc]
    rw [e1, trace_mul_comm, e2, ← hV, Matrix.mul_assoc V, hab', Matrix.mul_one, trace_mul_comm]
  have t2 : (V * (b' * a') * (a * Z * b)).trace = (Z * (b * V * b')).trace := by
    have e1 : V * (b' * a') * (a * Z * b) = V * b' * (a' * a) * (Z * b) := by simp only [Matrix.mul_assoc]
    rw [e1, ha, Matrix.mul_one, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t3 : (V * (b' * a') * (a * b * W)).trace = (W * V).trace := by
    have e1 : V * (b' * a') * (a * b * W) = V * (b' * a' * (a * b)) * W := by simp only [Matrix.mul_assoc]
    rw [e1, hab, Matrix.mul_one, trace_mul_comm]
  simp only [Matrix.mul_add, trace_add, t1, t2, t3, Complex.add_re]
  ring

theorem exp_neg_eq {k k' X : Matrix n n ℂ} (hk : k * k' = 1) (h : kᴴ * k = exp X) : exp (-X) = k' * k'ᴴ := by
  rw [Matrix.exp_neg, ← h]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc k, hk, Matrix.one_mul, ← conjTranspose_mul, mul_eq_one_comm.1 hk, conjTranspose_one]

theorem exp_mul_neg (Z : Matrix n n ℂ) (t : ℝ) : exp (t • -Z) * exp (t • Z) = 1 := by
  rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Z)).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem exp_herm {Z : Matrix n n ℂ} (hZ : Zᴴ = Z) (t : ℝ) : (exp (t • Z))ᴴ = exp (t • Z) := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hZ, star_trivial]

theorem log_of (K : St_Klein) {k k' : Matrix n n ℂ} (hk : k * k' = 1) : ∃ X : Matrix n n ℂ, Xᴴ = X ∧ kᴴ * k = exp X :=
  K.log _ (PosDef.conjTranspose_mul_self k (mulVec_injective_iff_isUnit.2 ⟨⟨k, k', hk, mul_eq_one_comm.1 hk⟩, rfl⟩))

theorem variation (K : St_Klein) {k k' X Z : Matrix n n ℂ} (hk : k * k' = 1) (hX : Xᴴ = X) (h : kᴴ * k = exp X) (hZ : Zᴴ = Z) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ HasDerivAt φ (-4 * (Z * (X + -(k * X * k'))).trace.re) 0 ∧ ∀ t : ℝ, ∃ Y : Matrix n n ℂ, Yᴴ = Y ∧
      (exp (t • Z) * k * exp (t • -Z))ᴴ * (exp (t • Z) * k * exp (t • -Z)) = exp Y ∧ q Y ≤ q X + φ t := by
  obtain ⟨C, hC⟩ := K.le X hX
  have hk' : k' * k = 1 := mul_eq_one_comm.1 hk
  have hs : k'ᴴ * kᴴ = 1 := by rw [← conjTranspose_mul, hk, conjTranspose_one]
  have hs' : kᴴ * k'ᴴ = 1 := mul_eq_one_comm.1 hs
  have hZ' : (-Z)ᴴ = -Z := by rw [conjTranspose_neg, hZ]
  have hc : X * (kᴴ * k) = kᴴ * k * X := by rw [h]; exact (Commute.refl X).exp_right
  have d1 := deriv_mat (X * (k' * k'ᴴ)) Z (-Z) kᴴ k
  have d2 := deriv_mat (1 * (k' * k'ᴴ)) Z (-Z) kᴴ k
  have d3 := deriv_mat (1 * (kᴴ * k)) (-Z) Z k' k'ᴴ
  rw [tr_id _ _ _ _ _ _ _ hs hk' hc] at d1
  rw [tr_id _ _ _ _ _ _ _ hs hk' (by simp)] at d2
  rw [tr_id _ _ _ _ _ _ _ hk hs' (by simp)] at d3
  have d := ((d1.sub_const (X * (k' * k'ᴴ) * (kᴴ * k)).trace.re).const_mul 2).fun_add
    (((d2.fun_add d3).sub_const (2 * (Fintype.card n : ℝ))).const_mul C)
  have i1 : k' * k'ᴴ * (kᴴ * k) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc k'ᴴ, hs, Matrix.one_mul, hk']
  have i2 : kᴴ * k * (k' * k'ᴴ) = 1 := mul_eq_one_comm.1 i1
  refine ⟨_, ?_, d.congr_deriv ?_, fun t => ?_⟩
  · simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, i1, i2, trace_one, Complex.natCast_re]
    ring
  · simp only [Matrix.mul_one, hk, hs, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, trace_add, trace_neg, Complex.add_re,
      Complex.neg_re]
    ring
  · have e := exp_mul_neg Z t
    have e' : exp (t • Z) * exp (t • -Z) = 1 := mul_eq_one_comm.1 e
    have ht : exp (t • Z) * k * exp (t • -Z) * (exp (t • Z) * k' * exp (t • -Z)) = 1 := by
      have : exp (t • Z) * k * exp (t • -Z) * (exp (t • Z) * k' * exp (t • -Z)) =
          exp (t • Z) * (k * (exp (t • -Z) * exp (t • Z)) * k') * exp (t • -Z) := by simp only [Matrix.mul_assoc]
      rw [this, e, Matrix.mul_one, hk, Matrix.mul_one, e']
    obtain ⟨Y, hY, hY'⟩ := log_of K ht
    refine ⟨Y, hY, hY', ?_⟩
    have h1 := hC Y hY
    rw [exp_neg_eq ht hY', exp_neg_eq hk h, ← hY', ← h] at h1
    simp only [conjTranspose_mul, exp_herm hZ, exp_herm hZ', Matrix.mul_sub, trace_sub, Complex.sub_re] at h1
    simp only [q, hX, hY, Matrix.one_mul]
    simp only [Matrix.mul_assoc] at h1 ⊢
    linarith

theorem partner {k k' X : Matrix n n ℂ} (hk : k * k' = 1) (hX : Xᴴ = X) (h : kᴴ * k = exp X) :
    (-(k * X * k'))ᴴ = -(k * X * k') ∧ k'ᴴ * k' = exp (-(k * X * k')) := by
  have hk' : k' * k = 1 := mul_eq_one_comm.1 hk
  have hs : k'ᴴ * kᴴ = 1 := by rw [← conjTranspose_mul, hk, conjTranspose_one]
  have hc : X * (kᴴ * k) = kᴴ * k * X := by rw [h]; exact (Commute.refl X).exp_right
  constructor
  · rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, hX]
    congr 1
    calc k'ᴴ * (X * kᴴ) = k'ᴴ * (X * kᴴ) * (k * k') := by rw [hk, Matrix.mul_one]
      _ = k'ᴴ * (X * (kᴴ * k)) * k' := by simp only [Matrix.mul_assoc]
      _ = k'ᴴ * kᴴ * (k * X * k') := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = k * X * k' := by rw [hs, Matrix.one_mul]
  · have e : exp (k * -X * k') = k * exp (-X) * k' := Matrix.exp_units_conj ⟨k, k', hk, hk'⟩ (-X)
    rw [← Matrix.neg_mul, ← Matrix.mul_neg, e, exp_neg_eq hk h, ← Matrix.mul_assoc, hk, Matrix.one_mul]

end Harmonic

open Harmonic in
theorem st_harmonic : St_Klein → St_Harmonic := by
  intro K ι _ d h hs
  choose X₀ hX₀ using fun i => log_of K (h i).mul_inv
  obtain ⟨g, k, X, hg, H, hm⟩ := exists_min (h := fun i => (h i).val) (g₀ := 1) (k₀ := fun i => (h i).val) (X₀ := X₀) one_ne_zero
    fun i => ⟨by simp, hX₀ i⟩
  obtain ⟨g, rfl⟩ := isUnit_of_span hs hg fun i => (H i).1
  obtain rfl : k = fun i => (g * h i * g⁻¹).val := by
    funext i
    rw [Units.val_mul, Units.val_mul, (H i).1, Units.mul_inv_cancel_right]
  generalize hu : (fun i => g * h i * g⁻¹) = u
  have hu' (i : ι) : g * h i * g⁻¹ = u i := congrFun hu i
  refine ⟨g, ?_⟩
  simp only [hu'] at H ⊢
  have P (i : ι) := partner (u i).mul_inv (H i).2.1 (H i).2.2
  refine ⟨fun i => (u i).mul_inv, X, fun i => -((u i).val * X i * (u i)⁻¹.val),
    fun i => ⟨(H i).2.1, (P i).1, (H i).2.2, (P i).2⟩, ?_⟩
  generalize hZ : ∑ i, (X i + -((u i).val * X i * (u i)⁻¹.val)) = Z
  have hZh : Zᴴ = Z := by
    rw [← hZ, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_add, (H i).2.1, (P i).1]
  choose φ h0 hd Y hY using fun i => variation K (u i).mul_inv (H i).2.1 (H i).2.2 hZh
  have hmin : IsLocalMin (fun t => ∑ i, φ i t) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have e := exp_mul_neg Z t
    have h1 := hm (exp (t • Z) * g.val) (fun i => exp (t • Z) * (u i).val * exp (t • -Z)) (fun i => Y i t)
      ((Matrix.isUnit_exp _).mul g.isUnit).ne_zero fun i => ⟨?_, (hY i t).1, (hY i t).2.1⟩
    · have h2 : ∑ i, q (Y i t) ≤ ∑ i, (q (X i) + φ i t) := Finset.sum_le_sum fun i _ => (hY i t).2.2
      rw [Finset.sum_add_distrib] at h2
      simp only [h0, Finset.sum_const_zero]
      linarith
    · have h3 : g.val * (h i).val = (u i).val * g.val := (H i).1
      calc exp (t • Z) * g.val * (h i).val = exp (t • Z) * ((u i).val * (exp (t • -Z) * exp (t • Z)) * g.val) := by
            rw [e, Matrix.mul_one, Matrix.mul_assoc, h3]
        _ = _ := by simp only [Matrix.mul_assoc]
  have hz := hmin.hasDerivAt_eq_zero (HasDerivAt.fun_sum fun i _ => hd i)
  rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, hZ] at hz
  apply eq_zero_of_q
  rw [q, hZh]
  linarith

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
