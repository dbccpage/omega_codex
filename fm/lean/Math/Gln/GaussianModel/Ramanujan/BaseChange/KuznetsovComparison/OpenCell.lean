import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open Matrix
variable {n k : ℕ} {R S : Type} [CommRing R] [CommRing S] {c : R} {c' : S} {X : Matrix (Fin n) (Fin n) R}

def quadMap (f : R →+* S) (e : f c = c') : Quad c →+* Quad c' where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' _ _ := by ext <;> simp [e]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

section
variable (f : R →+* S) (e : f c = c') (z : Quad c)

@[simp] theorem re_quadMap : (quadMap f e z).re = f z.re := rfl
@[simp] theorem im_quadMap : (quadMap f e z).im = f z.im := rfl
@[simp] theorem first_quadMap : first (quadMap f e z) = f (first z) := by simp [first]
@[simp] theorem quadMap_pair (a b) : quadMap f e (pair c a b) = pair c' (f a) (f b) := by ext <;> simp [pair]
theorem quadMap_star : quadMap f e (star z) = star (quadMap f e z) := by ext <;> simp

theorem map_herm : (herm c X).map (quadMap f e) = herm c' (X.map f) := by ext : 1; simp [herm]

theorem map_move (g : Matrix (Fin n) (Fin n) (Quad c)) : (move g X).map f = move (g.map (quadMap f e)) (X.map f) := by
  rw [move, move, ← map_herm f e, ← conjTranspose_map _ (quadMap_star f e), ← Matrix.map_mul, ← Matrix.map_mul]
  ext; simp only [map_apply, first_quadMap]

theorem map_disc : f (disc c X) = disc (f c) (X.map f) := by
  rw [disc, disc, ← map_herm f rfl, ← re_quadMap f rfl, RingHom.map_det]; rfl

end

theorem eq_re {z : Quad c} (e : star z = z) : z = algebraMap R _ z.re := by
  ext
  · rfl
  · simpa using congr(($e).re)

theorem det_herm : (herm c X).det = algebraMap R _ (disc c X) := eq_re (by rw [← det_conjTranspose, isHermitian_herm])

theorem disc_move (g : Matrix (Fin n) (Fin n) (Quad c)) : disc c (move g X) = g.det.norm * disc c X := by
  rw [disc, herm_move, det_mul, det_mul, det_conjTranspose, det_herm, ← mul_rotate, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_mul]; rfl

theorem herm_diagonal (t : Fin n → R) : herm c (diagonal t) = diagonal fun i => algebraMap R _ (t i) := by
  ext i j <;> by_cases h : i = j <;> simp [herm, pair, h, eq_comm (a := j)]

theorem disc_diagonal (t : Fin n → R) : disc c (diagonal t) = ∏ i, t i := by rw [disc, herm_diagonal, det_diagonal, ← map_prod]; rfl

def root (f : R →+* S) (r : S) (e : r * r = f c + r) : Quad c →+* S where
  toFun z := f z.re + f z.im * r
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by simp; linear_combination -(f x.im * f y.im) * e
  map_zero' := by simp
  map_add' _ _ := by simp; ring

theorem root_apply (f : R →+* S) (r : S) (e) (z : Quad c) : root f r e z = f z.re + f z.im * r := rfl

theorem disc_zero : disc 0 X = X.det := by
  have := (root (c := (0 : R)) (.id R) 0 (by simp)).map_det (herm 0 X)
  rw [root_apply, mul_zero, add_zero] at this
  rw [← det_transpose X]
  refine this.trans (congrArg det ?_)
  ext; simp [root_apply, herm]

@[simp] theorem move_inv_move (g : GL (Fin n) (Quad c)) : move g⁻¹.1 (move g.1 X) = X := by rw [← move_mul, g.mul_inv, move_one]

abbrev Twice (n : ℕ) := Above n ⊕ Above n

variable (c) in
def pairs : (Twice n → R) ≃ (Above n → Quad c) where
  toFun y p := pair c (y (.inl p)) (y (.inr p))
  invFun z := Sum.elim (fun p => first (z p)) fun p => (z p).re
  left_inv y := by ext (p | p) <;> simp
  right_inv z := by simp

theorem pairs_apply (y : Twice n → R) : pairs c y = fun p => pair c (y (.inl p)) (y (.inr p)) := rfl

variable (c) in
def form (y : Twice n → R) (t : Fin n → R) : Matrix (Fin n) (Fin n) R := move (upper (pairs c y)).1 (diagonal t)

theorem map_move_upper (f : R →+* S) (e : f c = c') (z : Above n → Quad c) :
    (move (upper z).1 X).map f = move (upper fun p => quadMap f e (z p)).1 (X.map f) := by rw [map_move f e, ← map_upper]; rfl

theorem map_form (f : R →+* S) (y : Twice n → R) (t) : (form c y t).map f = form (f c) (fun i => f (y i)) fun i => f (t i) := by
  simp [form, map_move_upper f rfl, pairs_apply]

theorem form_zero (y : Twice n → R) (t) : form 0 y t = (lower fun p => y (.inr p)).1 * diagonal t * (upper fun p => y (.inl p)).1 := by
  rw [form, move_zero, coe_lower]
  refine congr($(?_)ᵀ * _ * $(?_)) <;> ext <;> simp only [map_apply, upper_apply] <;> split_ifs <;>
    simp [pairs_apply, first, pair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

variable (c) in
def Cell (X : Matrix (Fin n) (Fin n) R) : Prop := ∀ k (l : k ≤ n), IsUnit (disc c (X.submatrix (Fin.castLE l) (Fin.castLE l)))

theorem triangular (y : Above n → R) : (upper y).1.BlockTriangular id := fun i j (l : j < i) => by simp [upper_apply, l.not_gt, l.ne']

theorem lead_mul (l : k ≤ n) {m : Type} (f : m → Fin n) (X : Matrix (Fin n) (Fin n) R) (y : Above n → R) :
    (X * (upper y).1).submatrix f (Fin.castLE l) = X.submatrix f (Fin.castLE l) * (upper y).1.submatrix (Fin.castLE l) (Fin.castLE l) := by
  ext i j
  refine (Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _ (fun a m => ?_) fun _ => rfl).symm
  exact mul_eq_zero_of_right _ (triangular y (j.2.trans_le (by simpa using m)))

theorem minor_move (l : k ≤ n) (z : Above n → Quad c) :
    disc c ((move (upper z).1 X).submatrix (Fin.castLE l) (Fin.castLE l)) = disc c (X.submatrix (Fin.castLE l) (Fin.castLE l)) := by
  have one (x : Matrix (Fin n) (Fin n) (Quad c)) :
      ((x * (upper z).1).submatrix (Fin.castLE l) (Fin.castLE l)).det = (x.submatrix (Fin.castLE l) (Fin.castLE l)).det := by
    rw [lead_mul, det_mul, det_of_isUpperTriangular (M := (upper z).1.submatrix (Fin.castLE l) (Fin.castLE l)) fun i j h => triangular z h]
    simp [upper_apply]
  change ((herm c (move _ X)).submatrix (Fin.castLE l) (Fin.castLE l)).det.re = ((herm c X).submatrix (Fin.castLE l) (Fin.castLE l)).det.re
  rw [herm_move, one, ← isHermitian_herm X, ← conjTranspose_mul]
  simp only [← conjTranspose_submatrix, det_conjTranspose, one]

theorem cell_move (z : Above n → Quad c) : Cell c (move (upper z).1 X) ↔ Cell c X := by simp only [Cell, minor_move]

theorem Cell.disc (h : Cell c X) : IsUnit (disc c X) := h n le_rfl

theorem cell_diagonal {t : Fin n → R} : Cell c (diagonal t) ↔ ∀ i, IsUnit (t i) :=
  ⟨fun h => by simpa [disc_diagonal] using h.disc, fun h k l => by simp [submatrix_diagonal _ _ (Fin.castLE_injective l), disc_diagonal, h]⟩

theorem cell_form {y : Twice n → R} {t : Fin n → R} : Cell c (form c y t) ↔ ∀ i, IsUnit (t i) := by rw [form, cell_move, cell_diagonal]

theorem cell_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {c : K} {X : Matrix (Fin n) (Fin n) K} : Cell (f c) (X.map f) ↔ Cell c X := by
  simp [Cell, submatrix_map, ← map_disc]

theorem cell_zero {K : Type} [Field K] {X : Matrix (Fin n) (Fin n) K} : Cell 0 X ↔ Regular X := by simp [Cell, Regular, disc_zero]

theorem exists_lower (h : ∀ k (l : k ≤ n), IsUnit (X.submatrix (Fin.castLE l) (Fin.castLE l)).det) :
    ∃ y, (X * (upper y).1)ᵀ.BlockTriangular id := by
  choose z e using fun j : Fin n => mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (h j j.2.le)) fun i => -X (Fin.castLE j.2.le i) j
  refine ⟨fun p => z p.1.2 ⟨p.1.1, p.2⟩, fun j i (l : i < j) => ?_⟩
  rw [transpose_apply, ← sub_add_cancel (upper _).1 1, mul_add, mul_one, Matrix.add_apply, add_eq_zero_iff_eq_neg, mul_apply]
  refine .trans (Fintype.sum_of_injective _ (Fin.castLE_injective j.2.le) _ _ (fun a m => ?_) fun a => ?_).symm congr($(e j) ⟨i, l⟩)
  · have : ¬a < j := by simpa using m
    simp [upper_apply, this, one_apply]
  · have : Fin.castLE j.2.le a < j := a.2
    simp [upper_apply, this, this.ne]

theorem Cell.exists_form (h : Cell c X) : ∃ (y : Twice n → R) (t : Fin n → Rˣ), form c y (fun i => t i) = X := by
  obtain ⟨z, t⟩ := exists_lower (X := herm c X) fun k l => by
    have := (h k l).map (algebraMap R (Quad c))
    rwa [← det_herm] at this
  have low (i j) (l : i < j) : herm c (move (upper z).1 X) i j = 0 := by
    rw [herm_move, mul_assoc, ← transpose_apply (_ * _), transpose_mul]
    exact t.mul (fun i j l => by simp [triangular z l]) l
  obtain ⟨t, e⟩ : ∃ t, diagonal t = move (upper z).1 X := by
    refine ⟨(move (upper z).1 X).diag, Matrix.ext fun i j => ?_⟩
    obtain l | rfl | l := lt_trichotomy i j
    · simpa [herm, l.ne, first, pair] using congr(first $(low i j l)).symm
    · simp
    · simpa [herm, l.ne'] using congr($(low j i l).re).symm
  have u := cell_diagonal.1 (e ▸ (cell_move z).2 h)
  refine ⟨(pairs c).symm (uinv z), fun i => (u i).unit, ?_⟩
  rw [form, Equiv.apply_symm_apply, upper_unipotentInv]
  exact (congrArg _ e).trans (move_inv_move _)

theorem form_injective {y y' : Twice n → R} {t t' : Fin n → R} (u : ∀ i, IsUnit (t i)) (e : form c y t = form c y' t') : y = y' ∧ t = t' := by
  obtain ⟨z, h⟩ : ∃ z, upper z * upper (pairs c y') = upper (pairs c y) := ⟨umul (pairs c y) (uinv (pairs c y')), by simp [upper_unipotentMul, upper_unipotentInv]⟩
  have e : move (upper z).1 (diagonal t) = diagonal t' := by
    have := congrArg (move (upper (pairs c y'))⁻¹.1) e
    rwa [form, form, ← h, Units.val_mul, move_mul, move_inv_move, move_inv_move] at this
  have one : upper z = 1 := by
    have := (upper z).invertible
    have e := congr((upper z)⁻¹.1ᴴ * herm c $e)
    rw [herm_move, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mul, herm_diagonal, herm_diagonal] at e
    ext i j : 2
    by_cases l : i < j
    · have e := congr($e i j)
      rw [diagonal_mul, mul_diagonal, conjTranspose_apply, coe_units_inv, blockTriangular_inv_of_blockTriangular (triangular z) l, star_zero, zero_mul,
        ((u i).map _).mul_right_eq_zero] at e
      simp [e, l.ne]
    · simp [upper_apply, l, one_apply]
  rw [one] at h e
  exact ⟨(pairs c).injective (funext fun p => by simpa [upper_apply, p.2] using congr($h p.1.1 p.1.2).symm), diagonal_injective (by rwa [Units.val_one, move_one] at e)⟩

variable (c)

def chart (p : (Twice n → R) × (Fin n → Rˣ)) : Matrix (Fin n) (Fin n) R := form c p.1 fun i => p.2 i

theorem chart_injective : (chart (n := n) c).Injective := fun _ _ e =>
  have := form_injective (fun _ => Units.isUnit _) e
  Prod.ext this.1 (funext fun i => Units.ext (congrFun this.2 i))

theorem mem_range_chart : X ∈ Set.range (chart c) ↔ Cell c X :=
  ⟨fun ⟨p, e⟩ => e ▸ cell_form.2 fun i => (p.2 i).isUnit, fun h => let ⟨y, t, e⟩ := h.exists_form; ⟨(y, t), e⟩⟩

end RamanujanBound.Change.Compare
