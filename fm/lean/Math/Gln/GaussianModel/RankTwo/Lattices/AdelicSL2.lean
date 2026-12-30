import Gln.GaussianModel.MaassForms.Adelic.Matrix
import Gln.GaussianModel.RankTwo.Lattices.RayClasses

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Filter Topology NumberField
open scoped MatrixGroups
export Maass.Adelic (upper lower coe_upper coe_lower upper_add lower_add upper_zero lower_zero)

abbrev G := SL(2, Adele)
instance : MeasurableSpace G := borel _
instance : BorelSpace G := ⟨rfl⟩

section
variable {R : Type} [CommRing R] (g h : SL(2, R))
theorem det_eq : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := (det_fin_two g.1).symm.trans g.2
theorem mul_entry (i j) : (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by simp [Matrix.mul_apply]
theorem inv_entries : g⁻¹.1 = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := adjugate_fin_two _
variable {g h} in
theorem ext_entries (a : g 0 0 = h 0 0) (b : g 0 1 = h 0 1) (c : g 1 0 = h 1 0) (d : g 1 1 = h 1 1) : g = h := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption
theorem upper_inv (x : R) : (upper x)⁻¹ = upper (-x) := inv_eq_of_mul_eq_one_right (by simp [← upper_add])
theorem lower_inv (x : R) : (lower x)⁻¹ = lower (-x) := inv_eq_of_mul_eq_one_right (by simp [← lower_add])
def quarter : SL(2, R) := ⟨!![0, -1; 1, 0], by simp⟩
@[simp] theorem coe_quarter : (quarter : SL(2, R)).1 = !![0, -1; 1, 0] := rfl
end

macro "entries" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| apply ext_entries <;> simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct, $l,*])

variable {g h : G}

def dil (r : Leg) : G := ⟨!![r.root, 0; 0, r⁻¹.root], by simp⟩
theorem coe_dil (r) : (dil r).1 = !![r.root, 0; 0, r⁻¹.root] := rfl
@[simp] theorem dil_one : dil 1 = 1 := by entries [coe_dil]
theorem dil_mul (r s) : dil (r * s) = dil r * dil s := by entries [coe_dil, Leg.root_mul, mul_comm]
theorem dil_inv (r) : dil r⁻¹ = (dil r)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← dil_mul])
@[fun_prop] theorem continuous_dil : Continuous dil := by unfold dil; fun_prop
theorem dil_mul_upper (r x) : dil r * upper x = upper (r.val * x) * dil r := by
  rw [← r.root_sq]; entries [coe_dil]; linear_combination -(r.root * x) * r.root_mul_inv
theorem lower_mul_dil (r x) : lower x * dil r = dil r * lower (r.val * x) := by
  rw [← r.root_sq]; entries [coe_dil]; linear_combination -(r.root * x) * r.root_mul_inv
theorem dil_mul_quarter (r) : dil r * quarter = quarter * (dil r)⁻¹ := by entries [coe_dil]

def ofSL : SL(2, FldInt) →* G := SpecialLinearGroup.map toAdele
@[simp] theorem ofSL_apply (γ i j) : ofSL γ i j = γ i j := rfl
theorem ofSL_injective : Function.Injective ofSL := fun γ δ e => Matrix.SpecialLinearGroup.ext γ δ fun i j =>
  RingOfIntegers.ext (toArch.injective (congrArg (fun g : G => (g i j).1) e))
@[simp] theorem ofSL_upper (n : FldInt) : ofSL (upper n) = upper (n : Adele) := by entries []
@[simp] theorem ofSL_lower (n : FldInt) : ofSL (lower n) = lower (n : Adele) := by entries []
@[simp] theorem ofSL_quarter : ofSL quarter = quarter := by entries []
@[simp] theorem ofSL_neg (γ) : ofSL (-γ) = -ofSL γ := by entries []

def ofAux : SL(2, AuxInt) →* G := SpecialLinearGroup.map auxAdele
@[simp] theorem ofAux_apply (γ i j) : ofAux γ i j = auxAdele (γ i j) := rfl

def fricke : G := ⟨!![0, -Leg.mu⁻¹.root; Leg.mu.root, 0], by simp⟩
def slide (x : Adele) : G := lower (auxMu * x)
@[simp] theorem coe_fricke : fricke.1 = !![0, -Leg.mu⁻¹.root; Leg.mu.root, 0] := rfl
@[simp] theorem coe_slide (x) : (slide x).1 = !![1, 0; toAdele auxMu * x, 1] := rfl
theorem fricke_eq : fricke = quarter * dil .mu := by entries [coe_dil]
theorem mu_root_sq : Leg.mu.root ^ 2 = auxMu := by rw [Leg.root_sq, Leg.val_mu]
@[simp] theorem fricke_mul_self : fricke * fricke = -1 := by entries []
theorem fricke_inv : fricke⁻¹ = -fricke := by entries []
@[simp] theorem slide_zero : slide 0 = 1 := by simp [slide]
theorem slide_add (x y) : slide (x + y) = slide x * slide y := by simp only [slide, mul_add, lower_add]
theorem slide_inv (x) : (slide x)⁻¹ = slide (-x) := by simp [slide, lower_inv]
theorem lower_eq_slide (x) : lower x = slide (Leg.mu⁻¹.val * x) := by rw [slide, ← Leg.val_mu, ← mul_assoc, Leg.val_mul_inv, one_mul]
@[fun_prop] theorem continuous_slide : Continuous slide := by unfold slide; fun_prop
theorem slide_mul_dil (r x) : slide x * dil r = dil r * slide (r.val * x) := by rw [slide, slide, lower_mul_dil, mul_left_comm]
theorem dil_mul_fricke (r) : dil r * fricke = fricke * (dil r)⁻¹ := by entries [coe_dil, mul_comm]
theorem fricke_mul_upper (x) : fricke * upper x = slide (-x) * fricke := by
  have := Leg.mu.root_mul_inv; entries [← mu_root_sq]; grind
theorem fricke_mul_slide (x) : fricke * slide x = upper (-x) * fricke := by
  have := Leg.mu.root_mul_inv; entries [← mu_root_sq]; grind

@[fun_prop] theorem continuous_mul_matrix (g : G) : Continuous fun k : G => k * g := continuous_mul_const _
@[fun_prop] theorem continuous_entry (i j) : Continuous fun g : G => g i j := continuous_subtype_val.matrix_elem i j
@[fun_prop] theorem measurable_entry (i j) : Measurable fun g : G => g i j := (continuous_entry i j).measurable
theorem measurable_of_entries {X : Type*} [MeasurableSpace X] {f : X → G} (m : ∀ i j, Measurable fun x => f x i j) : Measurable f :=
  have e : IsClosedEmbedding fun (g : G) (i j : Fin 2) => g i j := SpecialLinearGroup.isClosedEmbedding_val
  e.measurableEmbedding.measurable_comp_iff.1 (measurable_pi_iff.2 fun i => measurable_pi_iff.2 (m i))

def nrm (A : Matrix (Fin 2) (Fin 2) Adele) : ℝ := ∑ i, ∑ j, ‖A i j‖
theorem nrm_nonneg (A) : 0 ≤ nrm A := by unfold nrm; positivity
theorem abs_le_nrm (A i j) : ‖A i j‖ ≤ nrm A :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))
theorem nrm_add_le (A B) : nrm (A + B) ≤ nrm A + nrm B := by
  simp only [nrm, ← Finset.sum_add_distrib]; gcongr; apply norm_add_le
theorem nrm_mul_le (A B) : nrm (A * B) ≤ nrm A * nrm B := by
  simp only [nrm, Matrix.mul_apply, Fin.sum_univ_two]
  grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
  repeat grw [norm_mul_le]
  rw [← sub_nonneg]; ring_nf; positivity

def size (g : G) : ℝ := nrm g.1
def move (g : G) : ℝ := nrm (g.1 - 1)

theorem size_eq (g : G) : size g = ‖g 0 0‖ + ‖g 0 1‖ + (‖g 1 0‖ + ‖g 1 1‖) := by simp [size, nrm]
theorem move_eq (g : G) : move g = ‖g 0 0 - 1‖ + ‖g 0 1‖ + (‖g 1 0‖ + ‖g 1 1 - 1‖) := by simp [move, nrm]
theorem abs_le_size (g : G) (i j) : ‖g i j‖ ≤ size g := abs_le_nrm ..
theorem two_le_size (g : G) : 2 ≤ size g := by
  have := norm_sub_le (g 0 0 * g 1 1) (g 0 1 * g 1 0)
  grw [det_eq, norm_one, norm_mul_le, norm_mul_le] at this
  rw [size_eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (‖g 0 0‖ - ‖g 1 1‖), sq_nonneg (‖g 0 1‖ - ‖g 1 0‖), show 0 ≤ (‖g 0 0‖ + ‖g 1 1‖) * (‖g 0 1‖ + ‖g 1 0‖) by positivity]
theorem size_pos (g : G) : 0 < size g := two_pos.trans_le (two_le_size g)
theorem size_mul_le (g h : G) : size (g * h) ≤ size g * size h := nrm_mul_le ..
@[simp] theorem size_inv (g : G) : size g⁻¹ = size g := by simp [size_eq, adjugate_fin_two]; ring
@[simp] theorem size_one : size 1 = 2 := by simp [size_eq]; norm_num
@[simp] theorem size_upper (x : Adele) : size (upper x) = 2 + ‖x‖ := by simp [size_eq]; ring
@[simp] theorem size_lower (x : Adele) : size (lower x) = 2 + ‖x‖ := by simp [size_eq]; ring
@[simp] theorem size_mul_quarter (g : G) : size (g * quarter) = size g := by simp [size_eq, Matrix.mul_apply]; ring
theorem move_nonneg (g : G) : 0 ≤ move g := nrm_nonneg _
@[simp] theorem move_one : move 1 = 0 := by simp [move_eq]
@[simp] theorem move_inv (g : G) : move g⁻¹ = move g := by simp [move_eq, adjugate_fin_two]; ring
@[simp] theorem move_upper (x : Adele) : move (upper x) = ‖x‖ := by simp [move_eq]
@[simp] theorem move_lower (x : Adele) : move (lower x) = ‖x‖ := by simp [move_eq]
theorem move_mul_le (g h : G) : move (g * h) ≤ move g + move h + move g * move h := by
  rw [move, show (g * h).1 - 1 = g.1 - 1 + (h.1 - 1) + (g.1 - 1) * (h.1 - 1) by change g.1 * h.1 - 1 = _; noncomm_ring]
  grw [nrm_add_le, nrm_add_le, nrm_mul_le]; rfl
theorem move_conj_le (g h : G) : move (g * h * g⁻¹) ≤ size g ^ 2 * move h := by
  have e : g.1 * g⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [move, show (g * h * g⁻¹).1 - 1 = g.1 * (h.1 - 1) * g⁻¹.1 by rw [mul_sub, sub_mul, mul_one, e]; rfl]
  grw [nrm_mul_le, nrm_mul_le]
  exacts [by change size g * move h * size g⁻¹ ≤ _; rw [size_inv]; linarith, nrm_nonneg _]
@[fun_prop] theorem continuous_size : Continuous size := by simp only [funext size_eq]; fun_prop
@[fun_prop] theorem continuous_move : Continuous move := by simp only [funext move_eq]; fun_prop

theorem isCompact_size_le (R : ℝ) : IsCompact {g : G | size g ≤ R} :=
  have e : IsClosedEmbedding fun (g : G) (i j : Fin 2) => g i j := SpecialLinearGroup.isClosedEmbedding_val
  (e.isCompact_preimage (isCompact_closedBall 0 R)).of_isClosed_subset (isClosed_le continuous_size continuous_const) fun g h =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2 fun j => (abs_le_size g i j).trans h)

theorem nhds_one_basis : (𝓝 (1 : G)).HasBasis (0 < ·) fun ε : ℝ => {g | move g ≤ ε} := ⟨fun s => by
  refine ⟨fun h => ?_, fun ⟨ε, p, h⟩ => mem_of_superset ((continuous_move.tendsto' 1 0 move_one).eventually (eventually_le_nhds p)) h⟩
  have e : IsClosedEmbedding fun (g : G) (i j : Fin 2) => g i j := SpecialLinearGroup.isClosedEmbedding_val
  obtain ⟨ε, p, h⟩ := (e.isInducing.basis_nhds Metric.nhds_basis_closedBall).mem_iff.1 h
  exact ⟨ε, p, fun g m => h ((dist_pi_le_iff p.le).2 fun i => (dist_pi_le_iff p.le).2 fun j =>
    (dist_eq_norm ..).trans_le ((abs_le_nrm (g.1 - 1) i j).trans m))⟩⟩

end RankTwoForms.Lattices
