import Gln.GaussianModel.Ramanujan.BaseChange.HermitianMatrices
import Mathlib

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open Matrix MeasureTheory Topology
open scoped ENNReal
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

def entries (g : Matrix (Fin n) (Fin n) R) (p : Above n) : R := g p.1.1 p.1.2

irreducible_def umul (y z : Above n → R) : Above n → R := entries (upper y * upper z).1

irreducible_def uinv (y : Above n → R) : Above n → R := entries (upper y)⁻¹.1

variable (x y z : Above n → R)

@[simp] theorem entries_upper : entries (upper y).1 = y := funext fun p => by simp [entries, upper_apply, p.2]

theorem upper_injective : Function.Injective (upper (n := n) (R := R)) := fun y z e => by rw [← entries_upper y, e, entries_upper]

theorem upper_of_lt {i j} (l : j < i) : upper y i j = 0 := by simp [upper_apply, l.not_gt, l.ne']

@[simp] theorem upper_self (i) : upper y i i = 1 := by simp [upper_apply]

theorem upper_entries {g : GL (Fin n) R} (t : ∀ i j, j < i → g i j = 0) (d : ∀ i, g i i = 1) : upper (entries g.1) = g := by
  ext i j
  obtain l | rfl | l := lt_trichotomy i j
  · simp [upper_apply, l, entries]
  · simp [d]
  · rw [t i j l, upper_of_lt _ l]

@[simp] theorem upper_zero : upper (0 : Above n → R) = 1 := by
  ext i j
  rw [upper_apply, Units.val_one, one_apply]
  split_ifs <;> first | rfl | omega

theorem upper_mul_self {g : Matrix (Fin n) (Fin n) R} (t : ∀ i j, j < i → g i j = 0) (i) : ((upper y).1 * g) i i = g i i := by
  rw [mul_apply, Fintype.sum_eq_single i fun k e => ?_, upper_self, one_mul]
  obtain l | l := e.lt_or_gt
  exacts [by rw [upper_of_lt _ l, zero_mul], by rw [t _ _ l, mul_zero]]

theorem triangular_upper : (upper y).1.BlockTriangular id := fun _ _ => upper_of_lt y

theorem upper_unipotentMul : upper (umul y z) = upper y * upper z :=
  umul_def y z ▸ upper_entries (fun _ _ l => (triangular_upper y).mul (triangular_upper z) l) fun i =>
    (upper_mul_self y (fun _ _ => upper_of_lt z) i).trans (upper_self ..)

theorem upper_unipotentInv : upper (uinv y) = (upper y)⁻¹ := by
  have := (upper y).invertible
  have t (i j) (l : j < i) : (upper y)⁻¹ i j = 0 := by rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular (triangular_upper y) l
  rw [uinv_def]
  exact upper_entries t fun i => by rw [← upper_mul_self y t, Units.mul_inv, one_apply_eq]

@[simp] theorem det_coe_upper : (upper y).1.det = 1 := by simp [det_of_isUpperTriangular (triangular_upper y)]

@[simp] theorem det_upper : GeneralLinearGroup.det (upper y) = 1 := Units.ext (det_coe_upper y)

theorem lower_unipotentMul : lower (umul y z) = lower z * lower y := Units.ext (by simp [coe_lower, upper_unipotentMul])

@[simp] theorem lower_zero : lower (0 : Above n → R) = 1 := Units.ext (by simp [coe_lower])

theorem lower_unipotentInv : lower (uinv y) = (lower y)⁻¹ := Units.ext (by rw [coe_lower, upper_unipotentInv]; rfl)

theorem unipotentMul_assoc : umul (umul x y) z = umul x (umul y z) := upper_injective (by simp only [upper_unipotentMul, mul_assoc])
@[simp] theorem zero_unipotentMul : umul 0 y = y := upper_injective (by simp [upper_unipotentMul])
@[simp] theorem unipotentMul_zero : umul y 0 = y := upper_injective (by simp [upper_unipotentMul])
@[simp] theorem unipotentInv_unipotentMul : umul (uinv y) y = 0 := upper_injective (by simp [upper_unipotentMul, upper_unipotentInv])
@[simp] theorem unipotentMul_unipotentInv : umul y (uinv y) = 0 := upper_injective (by simp [upper_unipotentMul, upper_unipotentInv])
@[simp] theorem unipotentInv_unipotentInv₂ : uinv (uinv y) = y := upper_injective (by simp [upper_unipotentInv])

theorem map_unipotentMul (f : R →+* S) : (fun p => f (umul y z p)) = umul (fun p => f (y p)) fun p => f (z p) :=
  upper_injective (by simp only [← map_upper, upper_unipotentMul, map_mul])

theorem map_unipotentInv (f : R →+* S) : (fun p => f (uinv y p)) = uinv fun p => f (y p) :=
  upper_injective (by simp only [← map_upper, upper_unipotentInv, map_inv])

theorem unipotentMul_apply (p : Above n) :
    umul y z p = y p + z p + ∑ k, if l : p.1.1 < k ∧ k < p.1.2 then y ⟨(_, k), l.1⟩ * z ⟨(k, _), l.2⟩ else 0 := by
  obtain ⟨⟨i, j⟩, l⟩ := p
  rw [← Fintype.sum_ite_eq' j fun _ => y ⟨(i, j), l⟩, ← Fintype.sum_ite_eq' i fun _ => z ⟨(i, j), l⟩, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, umul_def]
  refine mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [upper_apply] at l ⊢
  split_ifs <;> first | omega | (subst_vars; simp)

theorem simple_unipotentMul : simple (umul y z) = simple y + simple z := by
  rw [simple, simple, simple, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p m => ?_
  rw [unipotentMul_apply, Finset.sum_eq_zero fun k _ => dite_eq_right (by have := (Finset.mem_filter.1 m).2; omega), add_zero]

@[simp] theorem simple_zero : simple (0 : Above n → R) = 0 := by simp [simple]

theorem simple_unipotentInv : simple (uinv y) = -simple y := eq_neg_of_add_eq_zero_left (by simp [← simple_unipotentMul])

def Triangular {ι A : Type} [AddCommGroup A] (ρ : ι → ℕ) (T : (ι → A) → ι → A) : Prop :=
  ∀ y z i, (∀ j, ρ j < ρ i → y j = z j) → T y i - y i = T z i - z i

def Above.height (p : Above n) : ℕ := p.1.2.1 - p.1.1.1

theorem unipotentMul_sub_congr_of_height_lt {y y' z z' : Above n → R} {p : Above n} (e : ∀ q : Above n, q.height < p.height → y q = y' q ∧ z q = z' q) :
    umul y z p - y p - z p = umul y' z' p - y' p - z' p := by
  simp only [unipotentMul_apply, sub_sub, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => dite_congr rfl (fun l => ?_) fun _ => rfl
  rw [(e _ _).1, (e _ _).2] <;> grind [Above.height]

theorem triangular_left : Triangular Above.height (umul x) := fun y z p e => by
  linear_combination unipotentMul_sub_congr_of_height_lt (y := x) fun q l => ⟨rfl, e q l⟩

theorem triangular_right : Triangular Above.height (umul · x) := fun y z p e => by
  linear_combination unipotentMul_sub_congr_of_height_lt (z := x) fun q l => ⟨e q l, rfl⟩

theorem triangular_neg_unipotentInv : Triangular Above.height fun y : Above n → R => -uinv y := fun y z p => by
  induction p using (measure Above.height).wf.induction with | _ p ih => ?_
  intro e
  simp only [Pi.neg_apply] at ih ⊢
  have := unipotentMul_sub_congr_of_height_lt (y := y) (y' := z) (z := uinv y) (z' := uinv z) (p := p) fun q l =>
    ⟨e q l, by linear_combination -ih q l (fun j m => e j (m.trans l)) - e q l⟩
  simp only [unipotentMul_unipotentInv] at this
  linear_combination this

theorem Triangular.preserving {ι A : Type} [Fintype ι] [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A] {ρ : ι → ℕ}
    {T : (ι → A) → ι → A} (t : Triangular ρ T) (m : Measurable T) (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant] :
    MeasurePreserving T (.pi fun _ => μ) (.pi fun _ => μ) := by
  classical
  suffices ∀ s : Finset ι, MeasurePreserving (fun y => s.piecewise (T y) y) (.pi fun _ => μ) (.pi fun _ => μ) by simpa using this .univ
  intro s
  induction s using Finset.induction_on_min_value ρ with
  | empty => simpa using! MeasurePreserving.id _
  | insert i s o l ih =>
  have u : Measurable fun y => Function.update y i (T y i) := measurable_update'.comp (measurable_id.prodMk m.eval)
  have : MeasurePreserving (fun y => Function.update y i (T y i)) (.pi fun _ => μ) (.pi fun _ => μ) := by
    refine ⟨u, Measure.ext_of_lintegral _ fun f k => ?_⟩
    rw [lintegral_map k u]
    refine lintegral_eq_of_lmarginal_eq {i} (k.comp u) k (funext fun y => ?_)
    simp only [lmarginal_singleton, Function.update_idem]
    rw [← lintegral_add_left_eq_self (fun x => f (Function.update y i x)) (T y i - y i)]
    congr! 4 with x
    rw [← t (Function.update y i x) y i fun j l => Function.update_of_ne (by grind) .., Function.update_self, sub_add_cancel]
  convert this.comp ih with y
  have := t (s.piecewise (T y) y) y i fun j k => s.piecewise_eq_of_notMem _ _ fun h => (l j h).not_gt k
  rw [s.piecewise_eq_of_notMem _ _ o, sub_left_inj] at this
  rw [Finset.piecewise_insert, Function.comp_apply, this]

variable [TopologicalSpace R] {X : Type} [TopologicalSpace X] {f g : X → Above n → R}

omit [CommRing R] in
@[fun_prop] theorem continuous_entries : Continuous (entries (n := n) (R := R)) := continuous_pi fun _ => continuous_id.matrix_elem ..

theorem continuous_coe_upper : Continuous fun y : Above n → R => (upper y).1 :=
  continuous_matrix fun i j => by simp only [upper_apply]; split_ifs <;> fun_prop

variable [IsTopologicalRing R]

@[fun_prop] theorem continuous_upper : Continuous (upper (n := n) (R := R)) :=
  Units.continuous_iff.2 ⟨continuous_coe_upper, by simpa [inv_def] using continuous_coe_upper.matrix_adjugate⟩

@[fun_prop] theorem continuous_lower : Continuous (lower (n := n) (R := R)) :=
  Units.continuous_iff.2 ⟨continuous_coe_upper.matrix_transpose, (Units.continuous_coe_inv.comp continuous_upper).matrix_transpose⟩

@[fun_prop] theorem continuous_simple : Continuous (simple (n := n) (R := R)) := by unfold simple; fun_prop

@[fun_prop] theorem continuous_unipotentMul (c : Continuous f) (d : Continuous g) : Continuous fun x => umul (f x) (g x) := by
  simp only [umul_def]; exact continuous_entries.comp ((continuous_coe_upper.comp c).mul (continuous_coe_upper.comp d))

@[fun_prop] theorem continuous_unipotentInv : Continuous (uinv (n := n) (R := R)) := by
  rw [funext uinv_def]; exact continuous_entries.comp (Units.continuous_coe_inv.comp continuous_upper)

theorem isClosedEmbedding_upper [T2Space R] : IsClosedEmbedding (upper (n := n) (R := R)) :=
  Function.LeftInverse.isClosedEmbedding (f := fun g : GL (Fin n) R => entries g.1) entries_upper (continuous_entries.comp Units.continuous_val) continuous_upper

def unipotentMulLeft : (Above n → R) ≃ₜ (Above n → R) :=
  ⟨⟨umul x, umul (uinv x), fun _ => by simp [← unipotentMul_assoc], fun _ => by simp [← unipotentMul_assoc]⟩,
    continuous_unipotentMul continuous_const continuous_id, continuous_unipotentMul continuous_const continuous_id⟩

def unipotentMulRight : (Above n → R) ≃ₜ (Above n → R) :=
  ⟨⟨(umul · x), (umul · (uinv x)), fun _ => by simp [unipotentMul_assoc], fun _ => by simp [unipotentMul_assoc]⟩,
    continuous_unipotentMul continuous_id continuous_const, continuous_unipotentMul continuous_id continuous_const⟩

variable [MeasureSpace R] [BorelSpace R] [SecondCountableTopology R] [SigmaFinite (volume : Measure R)] [(volume : Measure R).IsAddLeftInvariant]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem measurePreserving_unipotentMul_left : MeasurePreserving (umul x) := (triangular_left x).preserving (unipotentMulLeft x).continuous.measurable _

theorem measurePreserving_unipotentMul_right : MeasurePreserving (umul · x) := (triangular_right x).preserving (unipotentMulRight x).continuous.measurable _

theorem measurePreserving_unipotentInv [(volume : Measure R).IsNegInvariant] : MeasurePreserving (uinv (n := n) (R := R)) := by
  simpa [Function.comp_def] using! (volume_preserving_pi fun _ : Above n => Measure.measurePreserving_neg (volume : Measure R)).comp
    (triangular_neg_unipotentInv.preserving continuous_unipotentInv.neg.measurable volume)

theorem integral_unipotentMul_left (F : (Above n → R) → V) : ∫ y, F (umul x y) = ∫ y, F y :=
  (measurePreserving_unipotentMul_left x).integral_comp (unipotentMulLeft x).measurableEmbedding F

theorem integral_unipotentMul_right (F : (Above n → R) → V) : ∫ y, F (umul y x) = ∫ y, F y :=
  (measurePreserving_unipotentMul_right x).integral_comp (unipotentMulRight x).measurableEmbedding F

theorem lintegral_unipotentMul_left (F : (Above n → R) → ℝ≥0∞) : ∫⁻ y, F (umul x y) = ∫⁻ y, F y :=
  (measurePreserving_unipotentMul_left x).lintegral_comp_emb (unipotentMulLeft x).measurableEmbedding F

theorem lintegral_unipotentMul_right (F : (Above n → R) → ℝ≥0∞) : ∫⁻ y, F (umul y x) = ∫⁻ y, F y :=
  (measurePreserving_unipotentMul_right x).lintegral_comp_emb (unipotentMulRight x).measurableEmbedding F

variable [(volume : Measure R).IsNegInvariant]

theorem integral_unipotentInv (F : (Above n → R) → V) : ∫ y, F (uinv y) = ∫ y, F y :=
  measurePreserving_unipotentInv.integral_comp (MeasurableEquiv.ofInvolutive _ unipotentInv_unipotentInv₂ continuous_unipotentInv.measurable).measurableEmbedding F

theorem lintegral_unipotentInv (F : (Above n → R) → ℝ≥0∞) : ∫⁻ y, F (uinv y) = ∫⁻ y, F y :=
  measurePreserving_unipotentInv.lintegral_comp_emb (MeasurableEquiv.ofInvolutive _ unipotentInv_unipotentInv₂ continuous_unipotentInv.measurable).measurableEmbedding F

end RamanujanBound.Change
