import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.BlockMatrices
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open Matrix
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S] (m : GL (Fin a) R × GL (Fin b) R) (x x' : Fin a × Fin b → R) (f : R →+* S)
  (g : GL (Fin (a + b)) R)

def flat (X : Matrix (Fin a) (Fin b) R) (p : Fin a × Fin b) : R := X p.1 p.2

omit [CommRing R] in
@[simp] theorem of_flat (X : Matrix (Fin a) (Fin b) R) : of (flat X).curry = X := rfl

omit [CommRing R] in
@[simp] theorem flat_of : flat (of x.curry) = x := rfl

theorem radical_add : radical (x + x') = radical x * radical x' := Units.ext (by simp [-of_add_of, add_comm (of x'.curry)]; rfl)

@[simp] theorem radical_zero : radical (0 : Fin a × Fin b → R) = 1 := Units.ext blocks_one

theorem radical_neg : radical (-x) = (radical x)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← radical_add])

scoped instance instDistribMulActionProdGeneralLinearGroupFinForall : DistribMulAction (GL (Fin a) R × GL (Fin b) R) (Fin a × Fin b → R) where
  smul m x := flat (m.1.1 * of x.curry * m.2⁻¹.1)
  one_smul x := show flat _ = _ by simp
  mul_smul m m' x := show flat _ = flat (_ * of (flat _).curry * _) by simp [Matrix.mul_assoc, -coe_units_inv]
  smul_zero m := show flat (m.1.1 * (0 : Matrix (Fin a) (Fin b) R) * m.2⁻¹.1) = flat 0 by simp
  smul_add m x x' := show flat (m.1.1 * (of x.curry + of x'.curry) * m.2⁻¹.1) = _ by rw [Matrix.mul_add, Matrix.add_mul]; rfl

theorem smul_eq_flat : m • x = flat (m.1.1 * of x.curry * m.2⁻¹.1) := rfl

theorem levi_radical : levi m * radical x = radical (m • x) * levi m := Units.ext (by simp [smul_eq_flat, Matrix.mul_assoc, -coe_units_inv])

theorem map_levi : GeneralLinearGroup.map f (levi m) = levi (m.map (GeneralLinearGroup.map f) (GeneralLinearGroup.map f)) :=
  Units.ext ((map_blocks ..).trans (by simp))

theorem map_radical : GeneralLinearGroup.map f (radical x) = radical fun p => f (x p) := Units.ext ((map_blocks ..).trans (by simp; rfl))

@[simp] theorem map_weyl : GeneralLinearGroup.map f (weyl a b R) = weyl a b S := by ext; simp [weyl, one_apply, apply_ite f]

theorem det_blocks (A : Matrix (Fin a) _ R) (C) (D : Matrix (Fin b) _ R) : (blocks A 0 C D).det = A.det * D.det := by simp [blocks]

@[simp] theorem det_levi : (levi m).det = m.1.det * m.2.det := Units.ext (det_blocks ..)

@[simp] theorem det_radical : (radical x).det = 1 := Units.ext (by simp [blocks])

variable {m x x'} in
theorem parabolic_inj {m'} (e : levi m * radical x = levi m' * radical x') : m = m' ∧ x = x' := by
  obtain rfl : m = m' := by
    have := congr($(e).1)
    simp at this
    exact Prod.ext (Units.ext this.1) (Units.ext this.2.2)
  simpa [Function.curry_injective.eq_iff] using congr($(mul_left_cancel e).1)

variable {g} in
theorem exists_parabolic {A B D} (e : g.1 = blocks A B 0 D) : ∃ m x, g = levi m * radical x := by
  obtain ⟨⟨A, rfl⟩, D, rfl⟩ : IsUnit A ∧ IsUnit D := by
    have := g.isUnit
    simpa [e, blocks] using this
  exact ⟨(A, D), flat (A⁻¹.1 * B), Units.ext (by simp [e, ← Matrix.mul_assoc, -coe_units_inv])⟩

theorem conj_weyl : ((weyl a b R)⁻¹ * g * weyl a b R).1 = g.1.submatrix (turn a b) (turn a b) := by
  rw [mul_assoc, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, Units.val_mul, mul_weyl, weyl_mul]; simp

theorem upper_weyl (y : Above (a + b) → R) : ∃ y₁ y₂ z, ((weyl a b R)⁻¹ * upper y * weyl a b R).1 = blocks (upper y₁).1 0 z (upper y₂).1 := by
  refine ⟨fun p => upper y (turn a b (.castAdd b p.1.1)) (turn a b (.castAdd b p.1.2)),
    fun p => upper y (turn a b (.natAdd a p.1.1)) (turn a b (.natAdd a p.1.2)), of fun i j => upper y (turn a b (.natAdd a i)) (turn a b (.castAdd b j)), ?_⟩
  rw [conj_weyl]
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [blocks_apply, submatrix_apply, upper_apply, Fin.lt_def, Fin.ext_iff, turn_castAdd, turn_natAdd, of_apply, Matrix.zero_apply] <;> grind

theorem simple_eq_sum {n} (y : Above n → R) : simple y = ∑ i : Fin n, ∑ j : Fin n, if i.1 + 1 = j then upper y i j else 0 := by
  rw [simple, Finset.sum_filter, ← Fintype.sum_prod_type']
  exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun p h => ite_eq_right fun e => h ⟨⟨p, by omega⟩, rfl⟩) fun p => by simp [upper_apply, p.2]

theorem weyl_upper (y₁ y₂ z) : ∃ y, ((weyl a b R)⁻¹ * upper y * weyl a b R).1 = blocks (upper y₁).1 0 z (upper y₂).1 := by
  refine ⟨entries ((blocks (upper y₁).1 0 z (upper y₂).1).submatrix (turn a b).symm (turn a b).symm), ?_⟩
  rw [conj_weyl]
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [blocks_apply, submatrix_apply, upper_apply, Fin.lt_def, Fin.ext_iff, turn_castAdd, turn_natAdd, entries, Equiv.symm_apply_apply,
      Matrix.zero_apply] <;> grind

theorem weyl_levi (y₁ y₂) : ∃ y, weyl a b R * levi (upper y₁, upper y₂) = upper y * weyl a b R ∧ simple y = simple y₁ + simple y₂ := by
  obtain ⟨y, e⟩ := weyl_upper (R := R) y₁ y₂ 0
  refine ⟨y, by rw [show levi (upper y₁, upper y₂) = _ from Units.ext e.symm]; group, ?_⟩
  have (i j : Fin (a + b)) : upper y (turn a b i) (turn a b j) = _ := congrFun₂ ((conj_weyl _).symm.trans e) i j
  simp only [simple_eq_sum]
  rw [← Equiv.sum_comp (turn a b)]
  conv_lhs => enter [2, i]; rw [← Equiv.sum_comp (turn a b)]
  simp [this, Fin.sum_univ_add, add_assoc]

def minor : R := (((weyl a b R)⁻¹ * g).1.submatrix (.castAdd b) (.castAdd b)).det

variable {g} in
theorem minor_eq {A B C D} (e : ((weyl a b R)⁻¹ * g).1 = blocks A B C D) : minor g = A.det := by
  rw [minor, e]; congr 1; ext; simp

theorem minor_def : minor g = (g.1.submatrix (turn a b ∘ .castAdd b) (.castAdd b)).det := by
  obtain ⟨g, rfl⟩ := mul_left_surjective (weyl a b R) g
  rw [minor, inv_mul_cancel_left, Units.val_mul, weyl_mul]; simp [Function.comp_def]

theorem map_minor : f (minor g) = minor (GeneralLinearGroup.map f g) := by rw [minor_def, minor_def, f.map_det]; rfl

@[simp] theorem minor_upper (y) : minor (upper y * g) = minor g := by
  obtain ⟨A, B, C, D, e⟩ := exists_blocks ((weyl a b R)⁻¹ * g).1
  obtain ⟨y₁, y₂, z, h⟩ := upper_weyl y
  rw [minor_eq e, minor_eq (.trans ?_ ((congr($h * $e)).trans (blocks_mul ..)))]
  · simp
  · rw [← Units.val_mul]; group

theorem minor_mul {k : GL (Fin (a + b)) R} {A B D} (h : k.1 = blocks A B 0 D) : minor (g * k) = minor g * A.det := by
  obtain ⟨A', B', C', D', e⟩ := exists_blocks ((weyl a b R)⁻¹ * g).1
  rw [minor_eq e, minor_eq (.trans ?_ ((congr($e * $h)).trans (blocks_mul ..)))]
  · simp
  · rw [← Units.val_mul]; group

@[simp] theorem minor_levi : minor (g * levi m) = minor g * m.1.1.det := minor_mul g rfl

@[simp] theorem minor_radical : minor (g * radical x) = minor g := by simpa using minor_mul g (coe_radical x)

@[simp] theorem minor_weyl : minor (weyl a b R) = 1 := by simpa using minor_eq (g := weyl a b R) (.trans (by simp) blocks_one.symm)

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [CommRing R] [IsTopologicalRing R] in
@[fun_prop] theorem continuous_blocks {X : Type} [TopologicalSpace X] {A : X → Matrix (Fin a) (Fin a) R} {B C} {D : X → Matrix (Fin b) (Fin b) R}
    (p : Continuous A) (q : Continuous B) (r : Continuous C) (s : Continuous D) : Continuous fun x : X => blocks (A x) (B x) (C x) (D x) :=
  (p.matrix_fromBlocks q r s).matrix_submatrix ..

theorem continuous_curry : Continuous fun x : Fin a × Fin b → R => of x.curry := continuous_matrix fun _ _ => continuous_apply _

@[fun_prop] theorem continuous_flat : Continuous (flat (a := a) (b := b) (R := R)) := continuous_pi fun _ => continuous_id.matrix_elem ..

@[fun_prop] theorem continuous_radical : Continuous (radical (a := a) (b := b) (R := R)) := Units.continuous_iff.2
  ⟨continuous_blocks continuous_const continuous_curry continuous_const continuous_const,
    continuous_blocks continuous_const continuous_curry.neg continuous_const continuous_const⟩

@[fun_prop] theorem continuous_levi : Continuous (levi (a := a) (b := b) (R := R)) := by
  have : Continuous fun m : GL (Fin a) R × GL (Fin b) R => (levi m).1 := by simp only [coe_levi]; fun_prop
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_inv⟩

@[fun_prop] theorem continuous_minor : Continuous (minor (a := a) (b := b) (R := R)) := by unfold minor; fun_prop

scoped instance instContinuousSMulProdGeneralLinearGroupFinForall : ContinuousSMul (GL (Fin a) R × GL (Fin b) R) (Fin a × Fin b → R) :=
  ⟨continuous_flat.comp (((Units.continuous_val.comp continuous_fst.fst).matrix_mul continuous_curry.snd').matrix_mul
    (Units.continuous_coe_inv.comp continuous_fst.snd))⟩

end RamanujanBound.Change.Constant
