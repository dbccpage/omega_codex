import Gln.GaussianModel.MaassForms.Adelic.Matrix

noncomputable section
namespace Automorphic.Plain
open Matrix Filter Topology
open scoped MatrixGroups
export Maass.Adelic (upper lower coe_upper coe_lower upper_add lower_add upper_zero lower_zero)

abbrev G := SL(2, ℝ)
scoped instance : MeasurableSpace G := borel _
scoped instance : BorelSpace G := ⟨rfl⟩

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

scoped macro "entries" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| apply ext_entries <;> simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct, $l,*])

variable {r s : ℝ} {g h : G}

def dil (r : ℝ) : G := ⟨!![Real.exp (Real.log r / 2), 0; 0, (Real.exp (Real.log r / 2))⁻¹], by simp⟩
theorem coe_dil (p : 0 < r) : (dil r).1 = !![√r, 0; 0, (√r)⁻¹] := by
  simp only [dil, Real.exp_half, Real.exp_log p]
theorem exists_dil (p : 0 < r) : ∃ t > 0, r = t ^ 2 ∧ (dil r).1 = !![t, 0; 0, t⁻¹] := ⟨√r, by positivity, (Real.sq_sqrt p.le).symm, coe_dil p⟩
@[simp] theorem dil_one : dil 1 = 1 := by entries [coe_dil]
theorem dil_mul (a : 0 < r) (b : 0 < s) : dil (r * s) = dil r * dil s := by
  entries [coe_dil, a, b, a.le]; ring
theorem dil_inv (a : 0 < r) : dil r⁻¹ = (dil r)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← dil_mul, a, a.ne'])
theorem continuousOn_dil : ContinuousOn dil (Set.Ioi 0) := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j r (p : 0 < r) => ContinuousAt.continuousWithinAt ?_)
  fin_cases i <;> fin_cases j <;> simp [dil] <;> fun_prop (disch := positivity)
theorem dil_mul_upper (a : 0 < r) (x) : dil r * upper x = upper (r * x) * dil r := by
  obtain ⟨t, p, rfl, e⟩ := exists_dil a
  entries [e]; field_simp
theorem lower_mul_dil (a : 0 < r) (x) : lower x * dil r = dil r * lower (r * x) := by
  obtain ⟨t, p, rfl, e⟩ := exists_dil a
  entries [e]; field_simp
theorem dil_mul_quarter (a : 0 < r) : dil r * quarter = quarter * (dil r)⁻¹ := by entries [coe_dil a]

def rot (θ : ℝ) : G := ⟨!![θ.cos, -θ.sin; θ.sin, θ.cos], by simp [← sq]⟩
@[simp] theorem coe_rot (θ : ℝ) : (rot θ).1 = !![θ.cos, -θ.sin; θ.sin, θ.cos] := rfl

def ofInt : SL(2, ℤ) →* G := SpecialLinearGroup.map (Int.castRingHom ℝ)
@[simp] theorem ofInt_apply (γ i j) : ofInt γ i j = γ i j := rfl
theorem ofInt_injective : Function.Injective ofInt := SpecialLinearGroup.map_intCast_injective
@[simp] theorem ofInt_upper (n : ℤ) : ofInt (upper n) = upper (n : ℝ) := by entries []
@[simp] theorem ofInt_lower (n : ℤ) : ofInt (lower n) = lower (n : ℝ) := by entries []
@[simp] theorem ofInt_quarter : ofInt quarter = quarter := by entries []
@[simp] theorem ofInt_neg (γ) : ofInt (-γ) = -ofInt γ := by entries []

@[fun_prop] theorem continuous_entry (i j) : Continuous fun g : G => g i j := continuous_subtype_val.matrix_elem i j
@[fun_prop] theorem measurable_entry (i j) : Measurable fun g : G => g i j := (continuous_entry i j).measurable
theorem measurable_of_entries {X : Type*} [MeasurableSpace X] {f : X → G} (m : ∀ i j, Measurable fun x => f x i j) : Measurable f :=
  have e : IsClosedEmbedding fun (g : G) (i j : Fin 2) => g i j := SpecialLinearGroup.isClosedEmbedding_val
  e.measurableEmbedding.measurable_comp_iff.1 (measurable_pi_iff.2 fun i => measurable_pi_iff.2 (m i))

def nrm (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i, ∑ j, |A i j|
theorem nrm_nonneg (A) : 0 ≤ nrm A := by unfold nrm; positivity
theorem abs_le_nrm (A i j) : |A i j| ≤ nrm A :=
  (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
theorem nrm_add_le (A B) : nrm (A + B) ≤ nrm A + nrm B := by
  simp only [nrm, ← Finset.sum_add_distrib]; gcongr; apply abs_add_le
theorem nrm_mul_le (A B) : nrm (A * B) ≤ nrm A * nrm B := by
  simp only [nrm, Matrix.mul_apply, Fin.sum_univ_two]
  grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le]
  simp only [abs_mul]; rw [← sub_nonneg]; ring_nf; positivity

def size (g : G) : ℝ := nrm g.1
def move (g : G) : ℝ := nrm (g.1 - 1)

theorem size_eq (g : G) : size g = |g 0 0| + |g 0 1| + (|g 1 0| + |g 1 1|) := by simp [size, nrm]
theorem move_eq (g : G) : move g = |g 0 0 - 1| + |g 0 1| + (|g 1 0| + |g 1 1 - 1|) := by simp [move, nrm]
theorem abs_le_size (g : G) (i j) : |g i j| ≤ size g := abs_le_nrm ..
theorem two_le_size (g : G) : 2 ≤ size g := by
  have := abs_sub (g 0 0 * g 1 1) (g 0 1 * g 1 0)
  rw [det_eq, abs_one, abs_mul, abs_mul] at this
  rw [size_eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (|g 0 0| - |g 1 1|), sq_nonneg (|g 0 1| - |g 1 0|), show 0 ≤ (|g 0 0| + |g 1 1|) * (|g 0 1| + |g 1 0|) by positivity]
theorem size_pos (g : G) : 0 < size g := two_pos.trans_le (two_le_size g)
theorem size_mul_le (g h : G) : size (g * h) ≤ size g * size h := nrm_mul_le ..
@[simp] theorem size_inv (g : G) : size g⁻¹ = size g := by simp [size_eq, adjugate_fin_two]; ring
@[simp] theorem size_one : size 1 = 2 := by simp [size_eq]; norm_num
@[simp] theorem size_upper (x : ℝ) : size (upper x) = 2 + |x| := by simp [size_eq]; ring
@[simp] theorem size_lower (x : ℝ) : size (lower x) = 2 + |x| := by simp [size_eq]; ring
@[simp] theorem size_mul_quarter (g : G) : size (g * quarter) = size g := by simp [size_eq, Matrix.mul_apply]; ring
theorem size_dil (p : 0 < r) : size (dil r) = √r + (√r)⁻¹ := by simp [size_eq, coe_dil p, abs_of_nonneg]
theorem move_nonneg (g : G) : 0 ≤ move g := nrm_nonneg _
@[simp] theorem move_one : move 1 = 0 := by simp [move_eq]
@[simp] theorem move_inv (g : G) : move g⁻¹ = move g := by simp [move_eq, adjugate_fin_two]; ring
@[simp] theorem move_upper (x : ℝ) : move (upper x) = |x| := by simp [move_eq]
@[simp] theorem move_lower (x : ℝ) : move (lower x) = |x| := by simp [move_eq]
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
  exact ⟨ε, p, fun g m => h ((dist_pi_le_iff p.le).2 fun i => (dist_pi_le_iff p.le).2 fun j => (abs_le_nrm (g.1 - 1) i j).trans m)⟩⟩

abbrev Plane := Fin 2 → ℝ

def mark (g : G) : Plane := fun i => g i 1
def horo (y : Plane) (θ : ℝ) : G :=
  (if h : y 0 ^ 2 + y 1 ^ 2 = 0 then (1 : G) else ⟨!![y 1 / (y 0 ^ 2 + y 1 ^ 2), y 0; -y 0 / (y 0 ^ 2 + y 1 ^ 2), y 1], by simp; field_simp; ring⟩) * lower θ
def angle (g : G) : ℝ := (g 0 0 * g 0 1 + g 1 0 * g 1 1) / (g 0 1 ^ 2 + g 1 1 ^ 2)

variable {y : Plane}
theorem sq_pos_of_ne (h : y ≠ 0) : 0 < y 0 ^ 2 + y 1 ^ 2 := by
  obtain ⟨i, h⟩ := Function.ne_iff.1 h
  fin_cases i <;> simp at h <;> positivity
theorem mark_ne_zero (g : G) : mark g ≠ 0 := fun h => by
  have a : g 0 1 = 0 := congrFun h 0
  have b : g 1 1 = 0 := congrFun h 1
  simpa [a, b] using det_eq g
theorem mark_mul (g h : G) : mark (g * h) = g.1 *ᵥ mark h := rfl
@[simp] theorem mark_mul_lower (g : G) (θ) : mark (g * lower θ) = mark g := by ext; simp [mark, Matrix.mul_apply]
theorem horo_add (y θ t) : horo y (θ + t) = horo y θ * lower t := by simp only [horo, lower_add, mul_assoc]
theorem coe_horo (h : y ≠ 0) (θ) : (horo y θ).1 = !![y 1 / (y 0 ^ 2 + y 1 ^ 2) + y 0 * θ, y 0; -y 0 / (y 0 ^ 2 + y 1 ^ 2) + y 1 * θ, y 1] := by
  rw [horo, Matrix.SpecialLinearGroup.coe_mul]; simp [(sq_pos_of_ne h).ne']
theorem mark_horo (h : y ≠ 0) (θ) : mark (horo y θ) = y := by ext i; fin_cases i <;> simp [mark, coe_horo h]
theorem angle_horo (h : y ≠ 0) (θ) : angle (horo y θ) = θ := by
  have := sq_pos_of_ne h
  simp [angle, coe_horo h]; field_simp; ring
@[simp] theorem horo_mark (g : G) : horo (mark g) (angle g) = g := by
  have : 0 < g 0 1 ^ 2 + g 1 1 ^ 2 := sq_pos_of_ne (mark_ne_zero g)
  have d := det_eq g
  entries [coe_horo (mark_ne_zero g), mark, angle] <;> field_simp <;> grind
theorem angle_mul_lower (g : G) (θ) : angle (g * lower θ) = angle g + θ := by
  simpa [horo_add] using angle_horo (mark_ne_zero g) (angle g + θ)
@[fun_prop] theorem continuous_mark : Continuous mark := by unfold mark; fun_prop
@[fun_prop] theorem continuous_angle : Continuous angle := .div (by fun_prop) (by fun_prop) fun g => (sq_pos_of_ne (mark_ne_zero g)).ne'
theorem measurable_horo : Measurable fun z : Plane × ℝ => horo z.1 z.2 := by
  classical
  have e (y θ i j) : horo y θ i j = if y = 0 then lower θ i j else
      !![y 1 / (y 0 ^ 2 + y 1 ^ 2) + y 0 * θ, y 0; -y 0 / (y 0 ^ 2 + y 1 ^ 2) + y 1 * θ, y 1] i j := by
    split_ifs with h
    exacts [by rw [show horo y θ = lower θ by simp [horo, h]], by rw [coe_horo h]]
  refine measurable_of_entries fun i j => ?_
  simp only [e]
  refine .ite (measurable_fst (.singleton 0)) ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp <;> fun_prop
attribute [irreducible] horo
@[fun_prop] theorem measurable_horo' {X : Type*} [MeasurableSpace X] {y : X → Plane} {θ : X → ℝ} (a : Measurable y) (b : Measurable θ) :
    Measurable fun x => horo (y x) (θ x) := measurable_horo.comp (a.prodMk b)

end Automorphic.Plain
