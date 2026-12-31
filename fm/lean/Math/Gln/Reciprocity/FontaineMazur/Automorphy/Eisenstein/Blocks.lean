import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent

noncomputable section

open Matrix

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {R S : Type} [CommRing R] [CommRing S] {n k l : ℕ}

section

variable (g h : GL (Fin (k + l)) R)

def b₁₁ : Matrix (Fin k) (Fin k) R := g.val.submatrix (Fin.castAdd l) (Fin.castAdd l)
def b₁₂ : Matrix (Fin k) (Fin l) R := g.val.submatrix (Fin.castAdd l) (Fin.natAdd k)
def b₂₁ : Matrix (Fin l) (Fin k) R := g.val.submatrix (Fin.natAdd k) (Fin.castAdd l)
def b₂₂ : Matrix (Fin l) (Fin l) R := g.val.submatrix (Fin.natAdd k) (Fin.natAdd k)

@[simp] theorem b₁₁_mul : b₁₁ (g * h) = b₁₁ g * b₁₁ h + b₁₂ g * b₂₁ h := Matrix.ext fun _ _ => Fin.sum_univ_add _
@[simp] theorem b₁₂_mul : b₁₂ (g * h) = b₁₁ g * b₁₂ h + b₁₂ g * b₂₂ h := Matrix.ext fun _ _ => Fin.sum_univ_add _
@[simp] theorem b₂₁_mul : b₂₁ (g * h) = b₂₁ g * b₁₁ h + b₂₂ g * b₂₁ h := Matrix.ext fun _ _ => Fin.sum_univ_add _
@[simp] theorem b₂₂_mul : b₂₂ (g * h) = b₂₁ g * b₁₂ h + b₂₂ g * b₂₂ h := Matrix.ext fun _ _ => Fin.sum_univ_add _

theorem entry₁₁ (i j) : g.val (Fin.castAdd l i) (Fin.castAdd l j) = b₁₁ g i j := rfl
theorem entry₁₂ (i j) : g.val (Fin.castAdd l i) (Fin.natAdd k j) = b₁₂ g i j := rfl
theorem entry₂₁ (i j) : g.val (Fin.natAdd k i) (Fin.castAdd l j) = b₂₁ g i j := rfl
theorem entry₂₂ (i j) : g.val (Fin.natAdd k i) (Fin.natAdd k j) = b₂₂ g i j := rfl

theorem det_eq_blocks : g.val.det = (fromBlocks (b₁₁ g) (b₁₂ g) (b₂₁ g) (b₂₂ g)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv]
  congr 1; ext (i | i) (j | j) <;> rfl

end

theorem castAdd_lt_natAdd (i : Fin k) (j : Fin l) : Fin.castAdd l i < Fin.natAdd k j :=
  i.2.trans_le (Nat.le_add_right ..)

variable {g h p p' : GL (Fin (k + l)) R} {m m' : GL (Fin k) R × GL (Fin l) R} {u u' : Fin k → Fin l → R}

theorem ext_blocks (h₁ : b₁₁ g = b₁₁ h) (h₂ : b₁₂ g = b₁₂ h) (h₃ : b₂₁ g = b₂₁ h) (h₄ : b₂₂ g = b₂₂ h) : g = h := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [entry₁₁, entry₁₂, entry₂₁, entry₂₂, *]

@[simp] theorem b₁₁_levi : b₁₁ (levi m) = m.1.val := by ext; simp [b₁₁, levi]
@[simp] theorem b₁₂_levi : b₁₂ (levi m) = 0 := by ext; simp [b₁₂, levi]
@[simp] theorem b₂₁_levi : b₂₁ (levi m) = 0 := by ext; simp [b₂₁, levi]
@[simp] theorem b₂₂_levi : b₂₂ (levi m) = m.2.val := by ext; simp [b₂₂, levi]
@[simp] theorem b₁₁_one : b₁₁ (1 : GL (Fin (k + l)) R) = 1 := by rw [← levi.map_one, b₁₁_levi]; rfl
@[simp] theorem b₁₂_one : b₁₂ (1 : GL (Fin (k + l)) R) = 0 := by rw [← levi.map_one, b₁₂_levi]
@[simp] theorem b₂₁_one : b₂₁ (1 : GL (Fin (k + l)) R) = 0 := by rw [← levi.map_one, b₂₁_levi]
@[simp] theorem b₂₂_one : b₂₂ (1 : GL (Fin (k + l)) R) = 1 := by rw [← levi.map_one, b₂₂_levi]; rfl

def shear (u : Fin k → Fin l → R) : GL (Fin (k + l)) R :=
  GeneralLinearGroup.mk'' ((fromBlocks 1 (of u) 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (by simp)

theorem val_shear : (shear u).val = (fromBlocks 1 (of u) 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

@[simp] theorem b₁₁_shear : b₁₁ (shear u) = 1 := by ext; simp [b₁₁, val_shear]
@[simp] theorem b₁₂_shear : b₁₂ (shear u) = of u := by ext; simp [b₁₂, val_shear]
@[simp] theorem b₂₁_shear : b₂₁ (shear u) = 0 := by ext; simp [b₂₁, val_shear]
@[simp] theorem b₂₂_shear : b₂₂ (shear u) = 1 := by ext; simp [b₂₂, val_shear]
@[simp] theorem det_shear : (shear u).val.det = 1 := by simp [val_shear]
@[simp] theorem shear_zero : shear (0 : Fin k → Fin l → R) = 1 := by apply ext_blocks <;> simp

theorem shear_add (u u' : Fin k → Fin l → R) : shear (u + u') = shear u * shear u' := by
  apply ext_blocks <;> simp [add_comm u]

theorem shear_neg (u : Fin k → Fin l → R) : shear (-u) = (shear u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shear_add]; simp)

theorem map_shear (φ : R →+* S) (u : Fin k → Fin l → R) :
    GeneralLinearGroup.map φ (shear u) = shear fun i j => φ (u i j) := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [val_shear, one_apply, apply_ite φ]

def conjBy (m : GL (Fin k) R × GL (Fin l) R) : (Fin k → Fin l → R) ≃+ (Fin k → Fin l → R) where
  toFun u := of.symm (m.1.val * of u * (m.2⁻¹).val)
  invFun u := of.symm ((m.1⁻¹).val * of u * m.2.val)
  left_inv u := by simp [Matrix.mul_assoc, Units.isUnit, ← isUnit_iff_isUnit_det]
  right_inv u := by simp [Matrix.mul_assoc, Units.isUnit, ← isUnit_iff_isUnit_det]
  map_add' u u' := by rw [← of_add_of, Matrix.mul_add, Matrix.add_mul]; rfl

theorem of_conjBy : of (conjBy m u) = m.1.val * of u * (m.2⁻¹).val := rfl

theorem conjBy_mul : conjBy (m * m') u = conjBy m (conjBy m' u) := of.injective <| by
  simp only [of_conjBy, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem conjBy_inv : conjBy m⁻¹ u = (conjBy m).symm u := rfl

theorem levi_mul_shear : levi m * shear u = shear (conjBy m u) * levi m := by
  apply ext_blocks <;> simp [of_conjBy, Matrix.mul_assoc, -coe_units_inv]

section

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] theorem continuous_shear : Continuous (shear : (Fin k → Fin l → R) → _) := by
  have h : Continuous fun u : Fin k → Fin l → R => (shear u).val :=
    (continuous_const.matrix_fromBlocks continuous_id continuous_const continuous_const).matrix_submatrix _ _
  exact Units.continuous_iff.2 ⟨h, (h.comp continuous_neg).congr fun u => congrArg Units.val (shear_neg u)⟩

@[fun_prop] theorem continuous_conjBy : Continuous (conjBy m) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

end

structure HasLevi (p : GL (Fin (k + l)) R) (m : GL (Fin k) R × GL (Fin l) R) : Prop where
  fst : b₁₁ p = m.1.val
  zero : b₁₂ p = 0
  snd : b₂₂ p = m.2.val

theorem hasLevi_levi (m : GL (Fin k) R × GL (Fin l) R) : HasLevi (levi m) m := ⟨b₁₁_levi, b₁₂_levi, b₂₂_levi⟩

theorem hasLevi_one : HasLevi (1 : GL (Fin (k + l)) R) 1 := ⟨b₁₁_one, b₁₂_one, b₂₂_one⟩

theorem exists_hasLevi (h : b₁₂ p = 0) : ∃ m, HasLevi p m := by
  have unit := (isUnit_iff_isUnit_det _).1 p.isUnit
  rw [det_eq_blocks, h, det_fromBlocks_zero₁₂, IsUnit.mul_iff] at unit
  exact ⟨(.mk'' _ unit.1, .mk'' _ unit.2), rfl, h, rfl⟩

namespace HasLevi

theorem unique (h : HasLevi p m) (h' : HasLevi p m') : m = m' :=
  Prod.ext (Units.ext (h.1.symm.trans h'.1)) (Units.ext (h.3.symm.trans h'.3))

theorem mul (h : HasLevi p m) (h' : HasLevi p' m') : HasLevi (p * p') (m * m') := by
  constructor <;> simp [h.1, h.2, h.3, h'.1, h'.2, h'.3]

theorem b₁₂_mul_eq_zero (h : HasLevi p m) : b₁₂ (p * g) = 0 ↔ b₁₂ g = 0 := by
  refine ⟨fun e => ?_, fun e => by simp [e, h.2]⟩
  simpa [h.1, h.2, ← Matrix.mul_assoc, -coe_units_inv] using congrArg ((m.1⁻¹).val * ·) e

theorem inv (h : HasLevi p m) : HasLevi p⁻¹ m⁻¹ := by
  obtain ⟨m', h'⟩ := exists_hasLevi (p := p⁻¹) (h.b₁₂_mul_eq_zero.1 (by rw [mul_inv_cancel, b₁₂_one]))
  rwa [inv_eq_of_mul_eq_one_right ((h.mul h').unique (mul_inv_cancel p ▸ hasLevi_one))]

theorem det (h : HasLevi p m) : p.val.det = m.1.val.det * m.2.val.det := by
  rw [det_eq_blocks, h.1, h.2, h.3, det_fromBlocks_zero₁₂]

theorem map (h : HasLevi p m) (φ : R →+* S) :
    HasLevi (GeneralLinearGroup.map φ p) (GeneralLinearGroup.map φ m.1, GeneralLinearGroup.map φ m.2) :=
  ⟨congrArg (·.map φ) h.1, (congrArg (·.map φ) h.2).trans (Matrix.map_zero _ φ.map_zero), congrArg (·.map φ) h.3⟩

end HasLevi

theorem exists_hasLevi_mul_shear (h : IsUnit (b₁₁ g)) : ∃ u m, HasLevi (g * shear u) m := by
  obtain ⟨a, ha⟩ := h
  exact ⟨of.symm (-((a⁻¹).val * b₁₂ g)), exists_hasLevi (by simp [← ha, ← Matrix.mul_assoc, -coe_units_inv])⟩

theorem unipotent_iff_entries {g : GL (Fin n) R} : g ∈ unipotent n R ↔ ∀ i j, j ≤ i → g.val i j = if i = j then 1 else 0 := by
  rw [mem_unipotent_iff_exists]
  refine ⟨fun ⟨x, e⟩ i j h => by rw [← e, upper_apply, if_neg h.not_gt], fun h => ⟨fun i j => g.val i j, ?_⟩⟩
  ext i j
  rw [upper_apply]
  exact ite_eq_left_iff.2 fun k => (h i j (not_lt.1 k)).symm

theorem mem_unipotent_of_blocks (h₁ : b₁₁ g = m.1.val) (h₂ : b₂₁ g = 0) (h₃ : b₂₂ g = m.2.val)
    (u₁ : m.1 ∈ unipotent k R) (u₂ : m.2 ∈ unipotent l R) : g ∈ unipotent (k + l) R := by
  rw [unipotent_iff_entries] at *
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> intro h
  · simpa [entry₁₁, h₁] using u₁ _ _ h
  · exact absurd h (castAdd_lt_natAdd ..).not_ge
  · simp [entry₂₁, h₂, (castAdd_lt_natAdd ..).ne']
  · simpa [entry₂₂, h₃] using u₂ _ _ ((Fin.natAdd_le_natAdd_iff k).1 h)

theorem shear_mem (u : Fin k → Fin l → R) : shear u ∈ unipotent (k + l) R :=
  mem_unipotent_of_blocks (m := 1) b₁₁_shear b₂₁_shear b₂₂_shear (one_mem _) (one_mem _)

theorem levi_mem (u₁ : m.1 ∈ unipotent k R) (u₂ : m.2 ∈ unipotent l R) : levi m ∈ unipotent (k + l) R :=
  mem_unipotent_of_blocks b₁₁_levi b₂₁_levi b₂₂_levi u₁ u₂

def corner (u : Fin k → Fin l → R) : R := superSum (shear u).val

theorem corner_add (u u' : Fin k → Fin l → R) : corner (u + u') = corner u + corner u' := by
  rw [corner, shear_add, superSum_mul (shear_mem u) (shear_mem u')]; rfl

theorem map_corner (φ : R →+* S) (u : Fin k → Fin l → R) : φ (corner u) = corner fun i j => φ (u i j) := by
  rw [corner, corner, ← map_shear]; exact map_superSum φ _

theorem corner_conjBy (u₁ : m.1 ∈ unipotent k R) (u₂ : m.2 ∈ unipotent l R) : corner (conjBy m u) = corner u := by
  have h := superSum_mul (levi_mem u₁ u₂) (shear_mem u)
  rw [levi_mul_shear, superSum_mul (shear_mem _) (levi_mem u₁ u₂)] at h
  unfold corner
  linear_combination h

@[fun_prop] theorem continuous_corner [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (corner : (Fin k → Fin l → R) → R) :=
  have : Continuous fun u : Fin k → Fin l → R => (shear u).val := Units.continuous_val.comp continuous_shear
  continuous_superSum.comp this

theorem superSum_levi : superSum (levi m).val = superSum m.1.val + superSum m.2.val := by
  unfold superSum
  simp [Fin.sum_univ_add, entry₁₁, entry₁₂, entry₂₁, entry₂₂, add_assoc]

def upperBlocks (x : Fin (k + l) → Fin (k + l) → R) : GL (Fin k) R × GL (Fin l) R :=
  (upper fun i j => x (Fin.castAdd l i) (Fin.castAdd l j), upper fun i j => x (Fin.natAdd k i) (Fin.natAdd k j))

theorem upper_eq_shear_mul (x : Fin (k + l) → Fin (k + l) → R) :
    upper x = levi (1, (upperBlocks x).2) * shear (fun i j => x (Fin.castAdd l i) (Fin.natAdd k j)) *
      levi ((upperBlocks x).1, 1) := by
  apply ext_blocks <;> simp <;> ext i j
  · simp [b₁₁, upperBlocks, upper_apply, (Fin.strictMono_castAdd l).lt_iff_lt]
  · simp [b₁₂, upper_apply, castAdd_lt_natAdd]
  · simp [b₂₁, upper_apply, (castAdd_lt_natAdd ..).not_gt, (castAdd_lt_natAdd ..).ne']
  · simp [b₂₂, upperBlocks, upper_apply]

theorem exists_shear_mul_levi (hg : g ∈ unipotent (k + l) R) :
    ∃ u m, m.1 ∈ unipotent k R ∧ m.2 ∈ unipotent l R ∧ g = shear u * levi m := by
  obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 hg
  rw [upper_eq_shear_mul, levi_mul_shear, mul_assoc, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  exact ⟨_, _, upper_mem _, upper_mem _, rfl⟩

end FontaineMazurTheory.Automorphy.Eisenstein
