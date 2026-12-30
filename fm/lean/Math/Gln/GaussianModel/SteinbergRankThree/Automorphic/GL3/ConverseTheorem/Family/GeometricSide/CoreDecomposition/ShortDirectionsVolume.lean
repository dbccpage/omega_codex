import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.IwasawaCoordinates

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

def Moderate (f : ℝ → ℝ) : Prop := ∃ C : ℕ, ∀ X ≥ 2, |f X| ≤ X ^ C

theorem Moderate.const (a : ℝ) : Moderate fun _ => a :=
  (pow_unbounded_of_one_lt |a| one_lt_two).imp fun C h X hX => h.le.trans (by gcongr)

theorem Moderate.id : Moderate fun X => X := ⟨1, fun X hX => by rw [abs_of_nonneg (by linarith), pow_one]⟩

theorem Moderate.mul {f g} : Moderate f → Moderate g → Moderate fun X => f X * g X
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun X hX => by
    rw [abs_mul, pow_add]; exact mul_le_mul (ha X hX) (hb X hX) (abs_nonneg _) (by positivity)⟩

theorem Moderate.pow {f} (l : ℕ) : Moderate f → Moderate fun X => f X ^ l
  | ⟨a, ha⟩ => ⟨a * l, fun X hX => by rw [abs_pow, pow_mul]; gcongr; exact ha X hX⟩

theorem Moderate.add {f g} : Moderate f → Moderate g → Moderate fun X => f X + g X
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun X hX => by
    have h1 := (ha X hX).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right a b))
    have h2 := (hb X hX).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left b a))
    rw [pow_succ]; nlinarith [abs_add_le (f X) (g X), abs_nonneg (f X)]⟩

theorem Moderate.sum {f : ℕ → ℝ → ℝ} {s : Finset ℕ} (h : ∀ i ∈ s, Moderate (f i)) : Moderate fun X => ∑ i ∈ s, f i X := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ Moderate (fun _ _ => .add) (.const 0) h

variable [IsImaginaryQuadratic k]

variable (k r m) in
def good (Y : ℝ) : Set (G k r × RealAdelicMatrix k (m + 1) r) :=
  {p | (absDet p.1 ≤ Y ∧ (absDet p.1)⁻¹ ≤ Y) ∧ ∀ j, Small Y ((toMat p.2 * p.1.1) (Fin.last m) j)}

omit [IsImaginaryQuadratic k] in
theorem measurableSet_good (Y : ℝ) : MeasurableSet (good k r m Y) := by
  have c : Measurable fun p : G k r × RealAdelicMatrix k (m + 1) r => absDet p.1 := Continuous.measurable (by fun_prop)
  refine ((measurableSet_le c measurable_const).inter (measurableSet_le c.inv measurable_const)).inter
    (show MeasurableSet {p : G k r × RealAdelicMatrix k (m + 1) r | ∀ j, Small Y ((toMat p.2 * p.1.1) (Fin.last m) j)} from ?_)
  rw [Set.ofPred_forall]
  exact .iInter fun j => ((isCompact_box Y).isClosed.preimage
    ((Continuous.matrix_mul (by fun_prop) (by fun_prop)).matrix_elem _ j)).measurableSet

theorem sqrt_le {a Y : ℝ} (hY : 2 ≤ Y) (h : a ≤ Y) : √a ≤ Y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

variable (k r m) in
theorem exists_outer_good : ∃ C : ℕ, ∀ Y ≥ 2, outer k r m (good k r m Y) ≤ .ofReal (Y ^ C) := by
  have hq := isQuot_dquot (k := k) (n := r) (Γ := global k r ⊓ real k r) inf_le_left closedReal fun _ h => h.2
  rw [Subgroup.coe_inf] at hq
  obtain ⟨A, A0, hA⟩ := hq.exists_measure_le (.inr rfl)
  obtain ⟨v, v0, hv⟩ : ∃ v ≥ 0, volume (ball k 1) = .ofReal v :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (isCompact_ball 1).measure_ne_top).symm⟩
  obtain ⟨C, hC⟩ : Moderate fun Y => (v ^ r) ^ m * (Y * (4 * Y * v) ^ r) * (A * Y) :=
    .mul (.mul (.const _) (.mul .id (.pow _ (.mul (.mul (.const _) .id) (.const _))))) (.mul (.const _) .id)
  refine ⟨C, fun Y hY => le_trans ?_ (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC Y hY)))⟩
  have Y0 : 0 < Y := by linarith
  rw [ENNReal.ofReal_mul (by positivity), outer, Measure.prod_apply (measurableSet_good Y)]
  grw [← hA Y (by linarith), ← lintegral_indicator_const_le]
  refine lintegral_mono_ae ((ae_dquot_real _).mono fun h hh => ?_)
  by_cases H : absDet h ≤ Y ∧ (absDet h)⁻¹ ≤ Y
  swap
  · simp only [good, Set.preimage_ofPred_eq, H, false_and, Set.ofPred_false, measure_empty, zero_le]
  have ex : Y ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
  rw [Set.indicator_of_mem (by exact ⟨by rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (absDet_pos h) (H.2.trans ex), H.1.trans ex⟩),
    Measure.restrict_apply' measurableSet_strip]
  refine (measure_mono (by exact fun x hx => ⟨hx.1.2, hx.2⟩)).trans ((volume_strip_le hh Y).trans ?_)
  grw [volume_ball_le hY, hv, ← Real.sqrt_inv, sqrt_le hY H.2]
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat, le_refl]

variable (e : r + (m + 1) = n)

theorem mem_good {A X : ℝ} (hA : 0 ≤ A) (hX : 2 ≤ X) {h : G k r} {x g} (hb : point e ((h, x), g) ∈ box k n X)
    (hh : shortSpan A h = ⊤) : (h, x) ∈ good k r m (X + ((r.factorial * A ^ r) ^ 2 + X * ((m + 1).factorial * X ^ (m + 1)) ^ 2)) := by
  have X0 : 0 < X := by linarith
  have h1 := absDet_le hA le_rfl hh (Nat.zero_le _)
  have h2 := absDet_le X0.le le_rfl (shortSpan_quotient_eq_top e hb.2.1) (Nat.zero_le _)
  simp only [pow_zero, one_mul, Nat.sub_zero] at h1 h2
  have h3 : (absDet h)⁻¹ ≤ X * absDet g := by
    have := hb.2.2
    rw [point, absDet_block, inv_le_iff_one_le_mul₀ X0] at this
    rw [inv_le_iff_one_le_mul₀ (absDet_pos h)]; linarith
  grw [h2] at h3
  have p1 := absDet_pos h
  have p2 := inv_pos.2 p1
  refine ⟨⟨by linarith, by linarith⟩, fun j => ?_⟩
  have := hb.1 (split e (.inl j))
  have l1 (i : Fin r) : lastVec k n (split e (.inl i)) = 0 := ite_eq_right (by rw [val_split_inl]; omega)
  have l2 (i : Fin m) : lastVec k n (split e (.inr i.castSucc)) = 0 := ite_eq_right (by rw [val_split_inr, Fin.val_castSucc]; omega)
  have l3 : lastVec k n (split e (.inr (Fin.last m))) = 1 := ite_eq_left (by rw [val_split_inr, Fin.val_last]; omega)
  rw [point, vec_block_inl] at this
  simp only [vec, vecMul, dotProduct, Fin.sum_univ_castSucc, l1, l2, l3, map_zero, map_one, zero_mul, one_mul,
    Finset.sum_const_zero, zero_add] at this
  exact ⟨this.1, by linarith [this.2]⟩

variable (k) in
theorem exists_stab_le {A : ℝ} (hA : 0 ≤ A) : ∃ f, Moderate f ∧ ∀ X ≥ 2, ∀ ε ≥ 0, ∀ Φ : G k n → ℂ, Measurable Φ →
    LeftInv (Stab k e) Φ → IsCompactInvariant₂ Φ → (∀ g ∈ real k n, Φ g ≠ 0 → g ∈ box k n X) →
    (∀ h x g, Φ (block e h x g) ≠ 0 → shortSpan A h = ⊤) →
    (∀ h ∈ real k r, ∀ x : Matrix _ _ (Adele k), (∀ i j, x i j ∈ realAdeles k) →
      ‖∫ g, Φ (block e h x g) * (absDet g ^ (-(r / 2) : ℝ) : ℝ) ∂mirabolicQuotMeasure k (m + 1)‖ ≤ ε) →
    ‖∫ g, Φ g ∂dquot (Stab k e) (real k n)‖ ≤ f X * ε := by
  obtain ⟨c, hc⟩ := exists_integral_stab k e
  obtain ⟨C, hC⟩ := exists_outer_good k r m
  let Y (X : ℝ) := X + ((r.factorial * A ^ r) ^ 2 + X * ((m + 1).factorial * X ^ (m + 1)) ^ 2)
  have mY : Moderate Y := .add .id (.add (.const _) (.mul .id (.pow _ (.mul (.const _) (.pow _ .id)))))
  refine ⟨fun X => c * (Y X ^ (m + 1) * Y X ^ C), .mul (.const _) (.mul (.pow _ mY) (.pow _ mY)),
    fun X hX ε hε Φ hΦ left right hbox short le => ?_⟩
  have hY : 2 ≤ Y X := le_add_of_le_of_nonneg hX (by positivity)
  rw [hc Φ hΦ left right, NNReal.smul_def, norm_smul, NNReal.norm_eq, mul_assoc, mul_right_comm]
  refine mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) c.2
  by_cases int : Integrable (fun p => weight p • Φ (point e p)) ((outer k r m).prod (mirabolicQuotMeasure k (m + 1)))
  swap
  · rw [integral_undef int]; simp
  rw [integral_prod _ int, ofReal_norm, ENNReal.ofReal_mul (by positivity)]
  grw [enorm_integral_le_lintegral_enorm, ← hC _ hY, ← lintegral_indicator_const_le]
  refine lintegral_mono_ae ((Measure.quasiMeasurePreserving_fst.ae (ae_dquot_real _)).mono ?_)
  rintro ⟨h, x⟩ (hh : h ∈ real k r)
  have hx (i j) : (toMat x * h.1) i j ∈ realAdeles k := sum_mem fun l _ => mul_mem (x i l).2 (mem_real_iff.1 hh l j)
  by_cases H : (h, x) ∈ good k r m (Y X)
  · rw [Set.indicator_of_mem H, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [weight, mul_smul, integral_smul, norm_smul, norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    · exact sqrt_le hY H.1.1
    · simpa only [point, Complex.real_smul, mul_comm (Φ _)] using le h hh _ hx
  · rw [integral_eq_zero_of_ae (ae_real.mono fun g hg => ?_)]
    · simp
    refine smul_eq_zero_of_right _ (by_contra fun ne => H ?_)
    exact mem_good e hA hX (hbox _ ((block_mem_real ..).2 ⟨hh, hx, hg⟩) ne) (short _ _ _ ne)

end AutomorphicGLn.Family.GeometricSide₂.Cut
