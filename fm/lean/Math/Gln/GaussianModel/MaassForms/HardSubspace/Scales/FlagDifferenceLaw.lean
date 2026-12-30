import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Lin.Sub
variable {L : Lin} [Ranked L] {ι κ ρ : Type} [Finite ι] [Finite κ] [Finite ρ] {a b l m : ℝ}

abbrev SubspaceFlag₂ (L : Lin) [Ranked L] (ι : Type) [Finite ι] := GaussianFoundations.Flag (L.Sub ι)

variable {x y z y' z' : SubspaceFlag₂ L ι}

def Bounded (y : SubspaceFlag₂ L ι) : Prop := ∃ B, y (-B) = ⊤ ∧ y B = ⊥

theorem Bounded.map (h : Bounded y) (f : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub κ)) : Bounded (y.map f) := h.imp fun B h => by simp [h]

theorem Bounded.smul (h : Bounded y) (p : 0 < a) : Bounded (a • y) :=
  let ⟨B, h⟩ := h; ⟨B * a, by simpa [GaussianFoundations.Flag.smul_apply _ p, neg_div, p.ne']⟩

def Close (y z : SubspaceFlag₂ L ι) (l : ℝ) : Prop := ∀ t, y t ≤ z (t - l) ∧ z t ≤ y (t - l)

theorem Close.symm (h : Close y z l) : Close z y l := fun t => (h t).symm

theorem Close.mono (h : Close y z l) (k : l ≤ m) : Close y z m := fun t => ⟨(h t).1.trans (by gcongr), (h t).2.trans (by gcongr)⟩

theorem Close.map (h : Close y z l) (f : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub κ)) : Close (y.map f) (z.map f) l := fun t => (h t).imp f.mono f.mono

def gap (y z : SubspaceFlag₂ L ι) : Measure ℝ := (Nat.card ι : NNReal)⁻¹ • (y.joint z).map fun p => p.1 - p.2

def measureRootMeanSquare (μ : Measure ℝ) : ℝ := √(∫ x, x ^ 2 ∂μ)

def tail (μ : Measure ℝ) (b : ℝ) : ℝ := ∫ x, max (x - b) 0 ∂μ

theorem measureRootMeanSquare_nonneg (μ) : 0 ≤ measureRootMeanSquare μ := Real.sqrt_nonneg _

theorem measureRootMeanSquare_sq (μ) : measureRootMeanSquare μ ^ 2 = ∫ x, x ^ 2 ∂μ := Real.sq_sqrt (by positivity)

theorem tail_nonneg (μ b) : 0 ≤ tail μ b := integral_nonneg fun _ => le_max_right ..

theorem integral_gap (y z : SubspaceFlag₂ L ι) (f : ℝ → ℝ) (h : Measurable f := by fun_prop) : ∫ x, f x ∂gap y z = (∫ p, f (p.1 - p.2) ∂y.joint z) / Nat.card ι := by
  rw [gap, integral_smul_nnreal_measure, integral_map (by fun_prop) h.aestronglyMeasurable]; simp [NNReal.smul_def, inv_mul_eq_div]

theorem ae_gap (h : ∀ᵐ p ∂y.joint z, |p.1 - p.2| ≤ l) : ∀ᵐ x ∂gap y z, |x| ≤ l :=
  Measure.ae_smul_measure ((ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))).2 h) _

theorem Close.ae (h : Close y z l) : ∀ᵐ x ∂gap y z, |x| ≤ l := by
  have k {y z : SubspaceFlag₂ L ι} (h : Close y z l) : ∀ᵐ p ∂y.joint z, p.1 ≤ p.2 + l := by
    have : y.comp _ .id ≤ z.shift l := fun t => by simpa using (h t).1
    rw [le_iff_ae, shift, joint_comp] at this; exact ae_of_ae_map (by fun_prop) this
  have := k h.symm; rw [joint_swap] at this
  refine ae_gap ?_
  filter_upwards [k h, ae_of_ae_map (by fun_prop) this] with p a b
  simp only [Prod.fst_swap, Prod.snd_swap] at b; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Bounded.close (h : Bounded y) (k : Bounded z) : ∃ l, Close y z l := by
  have {y z : SubspaceFlag₂ L ι} {A B} (h : y A = ⊥) (k : z (-B) = ⊤) (t) : y t ≤ z (t - (A + B)) := by
    rcases le_total A t with o | o
    · exact (y.antitone o).trans (h ▸ bot_le)
    · exact le_trans (k ▸ le_top) (z.antitone (by linarith : _ ≤ -B))
  obtain ⟨A, h⟩ := h; obtain ⟨B, k⟩ := k
  exact ⟨A + B, fun t => ⟨this h.2 k.1 t, add_comm A B ▸ this k.2 h.1 t⟩⟩

instance : IsFiniteMeasure (gap y z) := by unfold gap; infer_instance

theorem memLp_gap (y z : SubspaceFlag₂ L ι) : MemLp (fun x => x) 2 (gap y z) :=
  ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (memLp_sub y z)).smul_measure ENNReal.coe_ne_top

@[fun_prop] theorem integrable_gap_sq (y z : SubspaceFlag₂ L ι) : Integrable (fun x => x ^ 2) (gap y z) := (memLp_gap y z).integrable_sq

theorem integrable_tail (y z : SubspaceFlag₂ L ι) (b : ℝ) : Integrable (fun x => max (x - b) 0) (gap y z) :=
  (((memLp_gap y z).integrable one_le_two).sub (integrable_const b)).pos_part

theorem integral_gap_swap (y z : SubspaceFlag₂ L ι) (f : ℝ → ℝ) (h : Measurable f := by fun_prop) : ∫ x, f (-x) ∂gap y z = ∫ x, f x ∂gap z y := by
  rw [integral_gap _ _ f, integral_gap _ _ fun x => f (-x), integral_swap y z]; simp

theorem rootMeanSquare_gap (y z : SubspaceFlag₂ L ι) : measureRootMeanSquare (gap y z) = y.d2 z / √(Nat.card ι) := by
  rw [measureRootMeanSquare, integral_gap _ _ (· ^ 2), Real.sqrt_div' _ (by positivity)]; rfl

theorem rootMeanSquare_comm (y z : SubspaceFlag₂ L ι) : measureRootMeanSquare (gap y z) = measureRootMeanSquare (gap z y) := by simp only [rootMeanSquare_gap, d2_comm]

theorem rootMeanSquare_triangle (x y z : SubspaceFlag₂ L ι) : measureRootMeanSquare (gap x z) ≤ measureRootMeanSquare (gap x y) + measureRootMeanSquare (gap y z) := by
  simp only [rootMeanSquare_gap, ← add_div]; gcongr; exact d2_triangle ..

theorem rootMeanSquare_quadrilateral (a b c d : SubspaceFlag₂ L ι) :
    measureRootMeanSquare (gap a c) ^ 2 + measureRootMeanSquare (gap b d) ^ 2 ≤ measureRootMeanSquare (gap a b) ^ 2 + measureRootMeanSquare (gap b c) ^ 2 + measureRootMeanSquare (gap c d) ^ 2 + measureRootMeanSquare (gap d a) ^ 2 := by
  simp only [rootMeanSquare_gap, div_pow, ← add_div]; gcongr ?_ / _; exact quadrilateral ..

variable [Nonempty ι]

variable (ι) in
theorem card_pos : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos

instance : IsProbabilityMeasure (gap y z) :=
  isProbabilityMeasure_iff_real.2 (by simpa [(card_pos ι).ne'] using integral_gap y z fun _ => 1)

theorem integrates_tail (y z : SubspaceFlag₂ L ι) (b : ℝ) : Integrates (fun t => exc (y (t + b)) (z t)) (Nat.card ι * tail (gap y z) b) := by
  rw [tail, integral_gap _ _ fun x => max (x - b) 0, mul_div_cancel₀ _ (card_pos ι).ne']; exact integrates_excess_shift ..

theorem integrates_shift {f : ℝ → ℝ} (h : Integrates f a) (b : ℝ) : Integrates (fun t => f (t + b)) a :=
  ⟨h.1.comp_add_right b, (integral_add_right_eq_self f b).trans h.2⟩

theorem integrates_tail' (y z : SubspaceFlag₂ L ι) (b : ℝ) : Integrates (fun t => exc (y t) (z (t - b))) (Nat.card ι * tail (gap y z) b) := by
  simpa [sub_eq_add_neg] using integrates_shift (integrates_tail y z b) (-b)

theorem Close.tail_le (h : Close y y' l) (k : Close z z' l) (o : b + 2 * l ≤ a) : tail (gap y z) a ≤ tail (gap y' z') b :=
  le_of_mul_le_mul_left ((integrates_tail y z a).le (integrates_shift (integrates_tail y' z' b) l) fun t =>
    excess_mono₃ ((h _).1.trans (y'.antitone (by linarith))) (by simpa using (k (t + l)).2)) (card_pos ι)

omit [Nonempty ι] in
theorem tail_le_rootMeanSquare (y z : SubspaceFlag₂ L ι) (p : 0 ≤ b) : b * tail (gap y z) b ≤ measureRootMeanSquare (gap y z) ^ 2 := by
  rw [measureRootMeanSquare_sq, tail, ← integral_const_mul]
  refine integral_mono ((integrable_tail ..).const_mul _) (by fun_prop) fun x => ?_
  rcases max_cases (x - b) 0 with h | h <;> simp only [h.1] <;> nlinarith [h.2]

theorem Close.rms_gap_le (h : Close y z l) : measureRootMeanSquare (gap y z) ≤ l := by
  obtain ⟨x, o⟩ := h.ae.exists
  refine Real.sqrt_le_iff.2 ⟨(abs_nonneg x).trans o, ?_⟩
  simpa using integral_mono_ae (integrable_gap_sq y z) (integrable_const (l ^ 2)) (h.ae.mono fun x o => sq_le_sq' (abs_le.1 o).1 (abs_le.1 o).2)

theorem Close.measureRootMeanSquare_le_add (h : Close y y' l) (k : Close z z' l) : measureRootMeanSquare (gap y z) ≤ measureRootMeanSquare (gap y' z') + 2 * l := by
  linarith [rootMeanSquare_triangle y y' z, rootMeanSquare_triangle y' z' z, h.rms_gap_le, k.symm.rms_gap_le]

omit [Nonempty ι] in
theorem integral_abs_gap (y z : SubspaceFlag₂ L ι) (p : 0 ≤ b) : ∫ x, max (|x| - b) 0 ∂gap y z = tail (gap y z) b + tail (gap z y) b := by
  rw [tail, tail, ← integral_gap_swap y z fun x => max (x - b) 0, ← integral_add (integrable_tail ..)]
  · congr 1; ext x; grind
  · exact (((memLp_gap y z).integrable one_le_two).neg.sub (integrable_const b)).pos_part

omit [Nonempty ι] in
theorem Close.rootMeanSquare_sq_le (h : Close y z l) : measureRootMeanSquare (gap y z) ^ 2 ≤ l * (tail (gap y z) 0 + tail (gap z y) 0) := by
  simp only [← integral_abs_gap y z le_rfl, measureRootMeanSquare_sq, ← integral_const_mul, sub_zero, abs_nonneg, max_eq_left]
  refine integral_mono_ae (by fun_prop) (((memLp_gap y z).integrable one_le_two).abs.const_mul _) (h.ae.mono fun x o => ?_)
  dsimp only; rw [← sq_abs, sq]; gcongr

def spread (e : ι × ρ ≃ κ) : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub κ) :=
  .ofScale (fun X => (X.left ρ).reindex e) (fun _ _ h _ m => by simp only [mem_reindex, mem_left] at m ⊢; exact fun r => h (m r))
    (by ext; simp) (Nat.card ρ) (by simp)

omit [Nonempty ι] in
@[simp] theorem mem_spread {e : ι × ρ ≃ κ} {X : L.Sub ι} {v} : v ∈ spread e X ↔ ∀ r, (fun i => v (e (i, r))) ∈ X := mem_reindex.trans mem_left

omit [Nonempty ι] in
theorem spread_inf (e : ι × ρ ≃ κ) (X Y : L.Sub ι) : spread e (X ⊓ Y) = spread e X ⊓ spread e Y := by ext; simp [forall_and]

variable [Nonempty ρ]

omit [Nonempty ι] in
theorem scales_spread (e : ι × ρ ≃ κ) : (spread (L := L) e).Scales (Nat.card ρ) := ⟨card_pos ρ, fun X => (rk_reindex ..).trans (rk_left X)⟩

omit [Nonempty ι] in
theorem spread_sup (e : ι × ρ ≃ κ) (X Y : L.Sub ι) : spread e (X ⊔ Y) = spread e X ⊔ spread e Y := (scales_spread e).sup (spread_inf ..)

omit [Nonempty ι] in
@[simp] theorem gap_spread (e : ι × ρ ≃ κ) (y z : SubspaceFlag₂ L ι) : gap (y.map (spread e)) (z.map (spread e)) = gap y z := by
  rw [gap, gap, (scales_spread e).joint_eq fun _ _ => spread_inf .., Measure.map_smul _ (by fun_prop), smul_smul, ← Nat.card_congr e]
  have : (Nat.card ρ : NNReal) ≠ 0 := mod_cast Nat.card_pos.ne'
  congr 1; simp only [Nat.card_prod, Nat.cast_mul, Real.toNNReal_natCast]; field_simp

def rename (e : ι ≃ κ) : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub κ) := spread ((Equiv.prodUnique ι Unit).trans e)

omit [Nonempty ι] in
@[simp] theorem mem_rename {e : ι ≃ κ} {X : L.Sub ι} {v} : v ∈ rename e X ↔ (fun i => v (e i)) ∈ X := by simp [rename]

omit [Nonempty ι] in
@[simp] theorem gap_rename (e : ι ≃ κ) (y z : SubspaceFlag₂ L ι) : gap (y.map (rename e)) (z.map (rename e)) = gap y z := gap_spread ..

end Maass.HardSubspace₂.Scales
