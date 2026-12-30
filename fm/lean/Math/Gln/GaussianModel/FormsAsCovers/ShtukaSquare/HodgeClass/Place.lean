import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Span
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.LatticeNeighbours

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 Filter
open Matrix hiding vec
variable {n q : ℕ} [HasField n] [prime : Fact q.Prime] (ι : Fld n →+* ℚ_[q]) {x : Fin n → 𝔸} {y : Fin (frank n) → ℚ_[q]}

variable (n) in
def differ : Fld n := ∑ a, fieldBasisSign n a * (fieldBasis n a * fieldBasis n a)

theorem differ_ne_zero : differ n ≠ 0 := fun e => by
  have := congrArg (fieldLinearForm n) e
  simp only [differ, ← zsmul_eq_mul, map_sum, map_zsmul, fieldLinearForm_basis] at this
  simp [NeZero.ne] at this

def part : (Fin n → 𝔸) →+ Fin (frank n) → ℚ_[q] := coord ι ((ev q).comp (.snd ℝ 𝔸f))

theorem part_apply (x) : part ι x = proj ι *ᵥ fun j => ev q (x j).2 := rfl

theorem part_multIn (a x) : part ι (multIn n 𝔸 a *ᵥ x) = ι a • part ι x := coord_multIn ..

def incl : Matrix (Fin n) (Fin (frank n)) ℚ_[q] := (ι (differ n))⁻¹ • ((twistIn n ℚ_[q]).1 * (proj ι)ᵀ)

theorem incl_apply (j i) : incl ι j i = (ι (differ n))⁻¹ * (restrictionCoordinateSign n j * proj ι i j) := by simp [incl, val_twistIn]

theorem proj_incl : proj ι * incl ι = 1 := by
  rw [incl, Matrix.mul_smul, inv_smul_eq_iff₀ ((map_ne_zero ι).2 differ_ne_zero)]
  ext i j; rw [mul_apply, sum_restrictionIndexEquiv, Finset.sum_comm]
  by_cases e : i = j <;> simp [val_twistIn, proj_restrictionIndexEquiv, e, differ, mul_left_comm]

theorem multIn_incl (a) : multIn n ℚ_[q] a * incl ι = ι a • incl ι := by
  have := congrArg (fun M => (twistIn n ℚ_[q]).1 * Mᵀ) (proj_multIn ι a)
  simp only [transpose_mul, transpose_multIn, ← Matrix.mul_assoc, val_twistIn_mul_self, Matrix.one_mul, transpose_smul, Matrix.mul_smul] at this
  rw [incl, Matrix.mul_smul, ← Matrix.mul_assoc, this, smul_comm]

def lift : (Fin (frank n) → ℚ_[q]) →+ Fin n → 𝔸 := .mk' (fun y j => (0, 𝔸.single q ((incl ι *ᵥ y) j))) fun _ _ => by ext <;> simp [mulVec_add]

theorem lift_apply (y j) : lift ι y j = (0, 𝔸.single q ((incl ι *ᵥ y) j)) := rfl

@[simp] theorem real_lift (y) : real (lift ι y) = 0 := rfl

@[simp] theorem part_lift (y) : part ι (lift ι y) = y := by simp only [part_apply, lift_apply, ev_single, mulVec_mulVec, proj_incl, one_mulVec]

theorem dot_lift (x y) : x ⬝ᵥ lift ι y = (0, 𝔸.single q ((fun j => ev q (x j).2) ⬝ᵥ incl ι *ᵥ y)) := by
  ext <;> simp only [dotProduct, lift_apply, Prod.fst_sum, Prod.snd_sum, Prod.snd_mul, mul_single, map_sum]; simp

theorem multIn_lift (a y) : multIn n 𝔸 a *ᵥ lift ι y = lift ι (ι a • y) := by
  funext j
  rw [lift_apply, mulVec_smul, ← smul_mulVec, ← multIn_incl, ← mulVec_mulVec, ← map_multIn n ((ev q).comp (.snd ℝ 𝔸f))]; exact dot_lift ..

theorem twist_dot_lift (x y) : ((twist n).1 *ᵥ x) ⬝ᵥ lift ι y = (0, 𝔸.single q ((ι (differ n))⁻¹ * (part ι x ⬝ᵥ y))) := by
  rw [dot_lift, twist_mulVec]; congr 2
  simp only [part_apply, dotProduct, mulVec, incl_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  obtain e | e := restrictionCoordinateSign_eq n j <;> simp [e] <;> ring

theorem exists_embed : ∃ E : Matrix (Fin (frank n)) (Fin (frank n)) ℚ_[q] →* Matrix (Fin n) (Fin n) 𝔸, ∀ A x, E A *ᵥ x = x + lift ι (A *ᵥ part ι x - part ι x) := by
  have k (A : Matrix _ _ ℚ_[q]) : ∃ M : Matrix _ _ 𝔸, ∀ x, M *ᵥ x = x + lift ι (A *ᵥ part ι x - part ι x) := by
    refine ⟨1 + (incl ι * (A - 1) * proj ι).map fun a => (0, 𝔸.single q a), fun x => ?_⟩
    rw [add_mulVec, one_mulVec]; congr 1; funext j
    rw [lift_apply, show A *ᵥ part ι x - part ι x = (A - 1) *ᵥ part ι x by simp [sub_mulVec], part_apply, mulVec_mulVec, mulVec_mulVec]
    ext <;> simp only [mulVec, dotProduct, map_apply, Prod.fst_sum, Prod.snd_sum, Prod.snd_mul, mul_comm (𝔸.single q _), mul_single, map_sum, mul_comm (ev q _)]; simp
  choose E e using k
  exact ⟨⟨⟨E, ext_iff_mulVec.2 (by simp [e])⟩, fun A B => ext_iff_mulVec.2 fun x => by simp [← mulVec_mulVec, e]; abel⟩, e⟩

def embed : GL (Fin (frank n)) ℚ_[q] →* GL (Fin n) 𝔸 := Units.map (exists_embed ι).choose

variable (A : GL (Fin (frank n)) ℚ_[q])

theorem embed_mulVec (x) : (embed ι A).1 *ᵥ x = x + lift ι (A.1 *ᵥ part ι x - part ι x) := (exists_embed ι).choose_spec A.1 x

theorem embed_mem : embed ι A ∈ linearGL n := mem_linearIn.2 fun a => ext_iff_mulVec.2 fun x => by
  simp only [← mulVec_mulVec, embed_mulVec, mulVec_add, multIn_lift, part_multIn, mulVec_smul, smul_sub]

@[simp] theorem real_embed (x) : real ((embed ι A).1 *ᵥ x) = real x := by simp [embed_mulVec]

@[simp] theorem part_embed (x) : part ι ((embed ι A).1 *ᵥ x) = A.1 *ᵥ part ι x := by simp [embed_mulVec]

theorem embed_apply (i j) : ∃ a, (embed ι A).1 i j = (1 : Matrix (Fin n) (Fin n) 𝔸) i j + (0, 𝔸.single q a) := by
  have := congrFun (embed_mulVec ι A (Pi.single j 1)) i
  rw [mulVec_single_one, Pi.add_apply, Pi.single_apply] at this
  exact ⟨_, this⟩

@[simp] theorem realGL_embed : realGL (embed ι A) = 1 := by
  ext i j; obtain ⟨a, e⟩ := embed_apply ι A i j
  change ((embed ι A).1 i j).1 = _
  rw [e]; by_cases k : i = j <;> simp [Matrix.one_apply, k]

theorem ev_embed {p : ℕ} [Fact p.Prime] (z : p ≠ q) : GeneralLinearGroup.map (ev p) (finiteGL (embed ι A)) = 1 := by
  ext i j; obtain ⟨a, e⟩ := embed_apply ι A i j
  change ev p ((embed ι A).1 i j).2 = _
  rw [e]; by_cases k : i = j <;> simp [Matrix.one_apply, k, ev_single_ne z]

variable {A} in
theorem inverseTransposeOverField_embed {B : GL (Fin (frank n)) ℚ_[q]} (e : B.1 = A.1ᵀ) : inverseTransposeOverField (embed ι A)⁻¹ = embed ι B := by
  have t (u v : Fin n → 𝔸) : ((twist n).1 *ᵥ u) ⬝ᵥ v = ((twist n).1 *ᵥ v) ⬝ᵥ u := by simp only [twist_mulVec, dotProduct, mul_right_comm]
  rw [inverseTransposeOverField_eq, mul_assoc, ← eq_inv_mul_iff_mul_eq, twist_inv]
  refine Units.ext (ext_iff_mulVec.2 fun x => _root_.dotProduct_eq _ _ fun u => ?_)
  simp only [Units.val_mul, val_dualGL, inv_inv, ← mulVec_mulVec]
  rw [mulVec_transpose, ← dotProduct_mulVec, t _ u]
  simp only [embed_mulVec, dotProduct_add, twist_dot_lift, t x u, dotProduct_sub, e]
  rw [dotProduct_mulVec (part ι u), vecMul_transpose, dotProduct_comm (part ι x), dotProduct_comm (part ι x)]

theorem det_embed : (embed ι A).1.det = 1 + (0, 𝔸.single q (A.1.det - 1)) := by
  refine Prod.ext ?_ (ext_ev fun p _ => ?_)
  · exact ((RingHom.fst ℝ 𝔸f).map_det _).trans ((congrArg (·.1.det) (realGL_embed ι A)).trans (by simp))
  refine (((ev p).comp (.snd ℝ 𝔸f)).map_det _).trans ?_
  obtain rfl | z := eq_or_ne p q
  swap; · rw [show ((ev p).comp (.snd ℝ 𝔸f)).mapMatrix (embed ι A).1 = 1 from congrArg Units.val (ev_embed ι A z)]; simp [ev_single_ne z]
  rw [show ((ev p).comp (.snd ℝ 𝔸f)).mapMatrix (embed ι A).1 = 1 + incl ι * ((A.1 - 1) * proj ι) from ?_, det_one_add_mul_comm, Matrix.mul_assoc, proj_incl]; · simp
  refine ext_iff_mulVec.2 fun v => funext fun j => ?_
  have := congrArg (fun x => (ev p).comp (.snd ℝ 𝔸f) (x j)) (embed_mulVec ι A fun j => (0, 𝔸.single p (v j)))
  simp only [RingHom.map_mulVec, Pi.add_apply, lift_apply, part_apply] at this
  simpa [Function.comp_def, add_mulVec, sub_mulVec, ← mulVec_mulVec] using this

variable {A} in
theorem absDet_embed (e : A.1.det = 1) : absDet (embed ι A) = 1 := inorm_of_rat 1 ((det_embed ι A).trans (by simp [e, Prod.ext_iff]))

structure IsClean : Prop where
  basis (a) : ‖ι (fieldBasis n a)‖ ≤ 1
  differ : ‖ι (differ n)⁻¹‖ ≤ 1

theorem eventually_norm_le (a : Fld n) : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]), ‖ι a‖ ≤ 1 := by
  obtain ⟨d, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ (Fld n)).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  filter_upwards [eventually_gt_atTop d.natAbs] with q l _ ι
  obtain ⟨b, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.map ι.toIntAlgHom).tower_top (A := ℤ_[q]))
  have u : 1 ≤ ‖(d : ℚ_[q])‖ := not_lt.1 fun k => z (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Padic.norm_intCast_lt_one_iff.1 k) l)
  have : ‖ι (d • a)‖ ≤ 1 := (congrArg norm e).ge.trans b.2
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) u).trans this

variable (n) in
theorem eventually_isClean : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]), IsClean ι := by
  filter_upwards [eventually_all.2 fun a => eventually_norm_le (fieldBasis n a), eventually_norm_le (differ n)⁻¹] with q a b _ ι
  exact ⟨fun i => a i ι, b ι⟩

omit [HasField n] in
theorem norm_mulVec_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {M : Matrix α β ℚ_[q]} (h : ∀ i j, ‖M i j‖ ≤ 1) (v) : ‖M *ᵥ v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i =>
    (norm_dot_le _ _).trans (mul_le_of_le_one_left (norm_nonneg v) ((pi_norm_le_iff_of_nonneg zero_le_one).2 (h i)))

omit [HasField n] in
theorem norm_ev_le (m : finite x ∈ lattice (Fin n) 1) : ‖fun j => ev q (x j).2‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => mem_Zhat_iff.1 (mem_lattice_one.1 m j) q

namespace IsClean
variable {ι} (h : IsClean ι)
include h

theorem norm_proj (i j) : ‖proj ι i j‖ ≤ 1 := by
  rw [← (restrictionIndexEquiv n).apply_symm_apply j, proj_restrictionIndexEquiv]; split_ifs <;> simp [h.basis]

theorem norm_part (m : finite x ∈ lattice (Fin n) 1) : ‖part ι x‖ ≤ 1 := (norm_mulVec_le h.norm_proj _).trans (norm_ev_le m)

theorem lift_mem (l : ‖y‖ ≤ 1) : finite (lift ι y) ∈ lattice (Fin n) 1 := mem_lattice_one.2 fun j =>
  single_mem_Zhat.2 <| (norm_le_pi_norm _ j).trans <| (norm_mulVec_le (fun j i => by
    rw [incl_apply, ← map_inv₀, norm_mul]
    exact mul_le_one₀ h.differ (norm_nonneg _) (by obtain e | e := restrictionCoordinateSign_eq n j <;> simp [e, h.norm_proj])) y).trans l

end IsClean

def rest (x : Fin n → 𝔸) : Fin n → 𝔸 := x - lift ι (part ι x)

@[simp] theorem rest_add_lift (x y) : rest ι (x + lift ι y) = rest ι x := by simp [rest]

@[simp] theorem rest_embed (x) : rest ι ((embed ι A).1 *ᵥ x) = rest ι x := by rw [embed_mulVec, rest_add_lift]

variable {ι} in
theorem IsClean.widen_eq (h : IsClean ι) {R : ℝ} (z : R ≠ 0) (x) : widen R (bell n) x = if ‖part ι x‖ ≤ 1 then widen R (bell n) (rest ι x) else 0 := by
  split_ifs with l
  · have e : finite (rest ι x) ∈ lattice (Fin n) 1 ↔ finite x ∈ lattice (Fin n) 1 := by
      rw [rest, map_sub, sub_eq_add_neg]; exact add_mem_cancel_right (neg_mem (h.lift_mem l))
    rw [widen_bell z, widen_bell z]; classical exact if_congr e.symm (by simp [rest]) rfl
  · simp [widen_bell z, mt h.norm_part l]

end FormsAsCovers.Blur.Hodge
