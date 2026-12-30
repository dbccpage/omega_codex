import Gln.Results.AllFields.Covers.Steps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.RestrictionInduction
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SpecialRepresentation
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex
open scoped Classical Kronecker ComplexOrder

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums.Polar
open _root_.MainClauses.ArithmeticGeometry.Param

section
variable {G ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  {F : G → Matrix ι ι ℂ} {F' : G → Matrix κ κ ℂ} {E : G → Matrix ι' ι' ℂ} {E' : G → Matrix κ' κ' ℂ}

theorem iso_of_eq {F₁ : G → Matrix ι ι ℂ} (h : ∀ g, F g = F₁ g) : Iso F F₁ :=
  ⟨1, 1, one_mul _, one_mul _, fun g => by rw [h, Matrix.mul_one, Matrix.one_mul]⟩
theorem iso_symm (h : Iso F F') : Iso F' F :=
  let ⟨X, Y, a, b, c⟩ := h
  ⟨Y, X, b, a, fun g => Deligne.swap a b (c g)⟩
theorem iso_submatrix (F : G → Matrix ι ι ℂ) (e : κ ≃ ι) : Iso (fun g => (F g).submatrix e e) F :=
  ⟨(1 : Matrix ι ι ℂ).submatrix e (Equiv.refl ι), (1 : Matrix ι ι ℂ).submatrix (Equiv.refl ι) e,
    by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv], by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv], fun g =>
      (submatrix_mul_equiv _ _ _ e _).trans (.trans (by rw [Matrix.mul_one, Matrix.one_mul]) (submatrix_mul_equiv 1 (F g) e (Equiv.refl ι) (Equiv.refl ι)).symm)⟩
theorem iso_sum (h : Iso F E) (h' : Iso F' E') : Iso (fun g => fromBlocks (F g) 0 0 (F' g)) fun g => fromBlocks (E g) 0 0 (E' g) :=
  let ⟨X, Y, a, b, c⟩ := h
  let ⟨X', Y', a', b', c'⟩ := h'
  ⟨fromBlocks X 0 0 X', fromBlocks Y 0 0 Y', by simp [fromBlocks_multiply, a, a'], by simp [fromBlocks_multiply, b, b'], fun g => by simp [fromBlocks_multiply, c, c']⟩
theorem iso_tensor (h : Iso F E) (h' : Iso F' E') : Iso (fun g => F g ⊗ₖ F' g) fun g => E g ⊗ₖ E' g :=
  let ⟨X, Y, a, b, c⟩ := h
  let ⟨X', Y', a', b', c'⟩ := h'
  ⟨X ⊗ₖ X', Y ⊗ₖ Y', by rw [← mul_kronecker_mul, a, a', one_kronecker_one], by rw [← mul_kronecker_mul, b, b', one_kronecker_one],
    fun g => by rw [← mul_kronecker_mul, ← mul_kronecker_mul, c, c']⟩
theorem iso_transpose (h : Iso F E) : Iso (fun g => (F g)ᵀ) fun g => (E g)ᵀ :=
  let ⟨X, Y, a, b, c⟩ := h
  ⟨Yᵀ, Xᵀ, by rw [← transpose_mul, a, transpose_one], by rw [← transpose_mul, b, transpose_one],
    fun g => by rw [← transpose_mul, ← transpose_mul, Deligne.swap a b (c g)]⟩
theorem iso_array {G' : Type} (h : Iso F E) (f : G' → κ → κ → G) :
    Iso (fun g => of fun a b : κ × ι => F (f g a.1 b.1) a.2 b.2) fun g => of fun a b : κ × ι' => E (f g a.1 b.1) a.2 b.2 :=
  let ⟨X, Y, a, b, c⟩ := h
  ⟨(1 : Matrix κ κ ℂ) ⊗ₖ X, (1 : Matrix κ κ ℂ) ⊗ₖ Y, by rw [← mul_kronecker_mul, a, mul_one, one_kronecker_one],
    by rw [← mul_kronecker_mul, b, mul_one, one_kronecker_one], fun g => by
      ext ⟨s, i⟩ ⟨t, j⟩
      simpa [mul_apply, Fintype.sum_prod_type_right, one_apply] using congrFun (congrFun (c (f g s t)) i) j⟩

def IsSemisimpleFamily (F : G → Matrix ι ι ℂ) : Prop := ∀ W : Submodule ℂ (ι → ℂ), (∀ g, ∀ v ∈ W, F g *ᵥ v ∈ W) → ∃ W' : Submodule ℂ (ι → ℂ), (∀ g, ∀ v ∈ W', F g *ᵥ v ∈ W') ∧ IsCompl W W'

theorem semi_iso (h : Iso F F') (s : IsSemisimpleFamily F') : IsSemisimpleFamily F := fun W st => by
  obtain ⟨X, Y, a, b, c⟩ := h
  let e : (κ → ℂ) ≃ₗ[ℂ] (ι → ℂ) := .ofLinearMap X.mulVecLin Y.mulVecLin (by rw [← mulVecLin_mul, a, mulVecLin_one]) (by rw [← mulVecLin_mul, b, mulVecLin_one])
  have k (g v) : e (F' g *ᵥ v) = F g *ᵥ e v := by
    show X *ᵥ (F' g *ᵥ v) = F g *ᵥ (X *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, c]
  obtain ⟨K, rfl⟩ := (Submodule.orderIsoMapComap e).surjective W
  obtain ⟨K', p, q⟩ := s K fun g v m => by
    obtain ⟨y, hy, ey⟩ := st g (e v) ⟨v, m, rfl⟩
    exact e.injective (ey.trans (k g v).symm) ▸ hy
  refine ⟨_, ?_, (Submodule.orderIsoMapComap e).isCompl q⟩
  rintro g _ ⟨v, m, rfl⟩
  exact ⟨_, p g v m, k g v⟩

theorem adjoint_mem {A : Matrix ι ι ℂ} (h : A * Aᴴ = Aᴴ * A) {W : Submodule ℂ (ι → ℂ)} (st : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, Aᴴ *ᵥ v ∈ W := by
  have e := Submodule.eq_iSup_inf_genEigenspace (f := (A.mulVecLin : Module.End ℂ (ι → ℂ))) (p := W) 1 st (Deligne.semisimple_normal h).iSup_eigenspace_eq_top
  refine fun v m => (e.le.trans (iSup_le fun μ w m => ?_) : W ≤ W.comap Aᴴ.mulVecLin) m
  have z : (A - μ • (1 : Matrix ι ι ℂ)) *ᵥ w = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    exact sub_eq_zero.2 (Module.End.mem_eigenspace_iff.1 m.2)
  have n : (A - μ • (1 : Matrix ι ι ℂ))ᴴ * (A - μ • 1) = (A - μ • 1) * (A - μ • (1 : Matrix ι ι ℂ))ᴴ := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, h, smul_comm μ (star μ)]
    abel
  rw [← conjTranspose_mul_self_mulVec_eq_zero, n, self_mul_conjTranspose_mulVec_eq_zero, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mulVec,
    smul_mulVec, one_mulVec, sub_eq_zero] at z
  show Aᴴ *ᵥ w ∈ W
  rw [z]
  exact W.smul_mem _ m.1

theorem semi_normal (h : ∀ g, F g * (F g)ᴴ = (F g)ᴴ * F g) : IsSemisimpleFamily F := fun W st => by
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ _
  obtain ⟨K, rfl⟩ := (Submodule.orderIsoMapComap e).surjective W
  refine ⟨_, ?_, (Submodule.orderIsoMapComap e).isCompl K.isCompl_orthogonal⟩
  rintro g _ ⟨v, m, rfl⟩
  refine ⟨e.symm (F g *ᵥ e v), fun u hu => ?_, e.apply_symm_apply _⟩
  obtain ⟨y, hy, ey⟩ := adjoint_mem (h g) (st g) (e u) ⟨u, hu, rfl⟩
  have := m y hy
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this ⊢
  rw [show y.ofLp = _ from ey, star_mulVec, conjTranspose_conjTranspose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm] at this
  exact this

variable [Group G] {S : Subgroup G} {pos : G → ℝ} {x : ι → ℝ} {U : G → Matrix ι ι ℂ}

theorem pos_one (a : Additive pos) : pos 1 = 0 := by
  have := a 1 1
  rw [mul_one] at this
  linarith
theorem pos_inv (a : Additive pos) (g) : pos g⁻¹ = -pos g := by
  have := a g g⁻¹
  rw [mul_inv_cancel, pos_one a] at this
  linarith

def scale (x : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ := diagonal fun a => exp (x a * t : ℝ)

omit [Group G] in
theorem model_eq (g) : (of fun a b => exp (x a * pos g : ℝ) * U g a b) = scale x (pos g) * U g := Matrix.ext fun _ _ => by rw [scale, diagonal_mul, of_apply]
theorem scale_comm {M : Matrix ι ι ℂ} (h : ∀ a b, x a ≠ x b → M a b = 0) (t) : M * scale x t = scale x t * M := by
  ext a b
  rw [scale, diagonal_mul, mul_diagonal]
  by_cases e : x a = x b
  · rw [e, mul_comm]
  · rw [h a b e, mul_zero, zero_mul]
theorem scale_add (s t) : scale x (s + t) = scale x s * scale x t := by
  simp only [scale, diagonal_mul_diagonal, mul_add, ofReal_add, exp_add]
omit [Fintype ι] in
theorem scale_star (t) : (scale x t)ᴴ = scale x t := by
  rw [scale, diagonal_conjTranspose]
  exact congrArg _ (funext fun a => by rw [Pi.star_apply, ← ofReal_exp]; exact conj_ofReal _)

theorem normal (o : IsUnitaryRepOnSubgroup S U) (z : ∀ g a b, x a ≠ x b → U g a b = 0) (t g) : scale x t * U g * (scale x t * U g)ᴴ = (scale x t * U g)ᴴ * (scale x t * U g) := by
  by_cases m : g ∈ S
  · have u := o.unitary g m
    conv_rhs => rw [← scale_comm (z g)]
    rw [conjTranspose_mul, conjTranspose_mul, scale_star, mul_assoc, mul_assoc, ← mul_assoc (U g), ← mul_assoc (U g)ᴴ, u, mul_eq_one_comm.1 u]
  · rw [o.off g m, mul_zero, zero_mul, mul_zero]

theorem off (h : Polar S pos F) {g} (m : g ∉ S) : F g = 0 := by
  obtain ⟨x, U, o, -, i⟩ := h
  obtain ⟨X, Y, -, c⟩ := i.eq
  rw [c, model_eq, o.off g m, mul_zero, mul_zero, zero_mul]

theorem semi (h : Polar S pos F) : IsSemisimpleFamily fun g : S => F g := by
  obtain ⟨x, U, o, z, i⟩ := h
  exact semi_iso (i.comp Subtype.val) (semi_normal fun g => by rw [model_eq]; exact normal o z _ _)

theorem exists_rep (a : Additive pos) (h : Polar S pos F) {n : ℕ} (e : Fin n ≃ ι) : ∃ ρ : S →* GL (Fin n) ℂ, Iso (fun g => (ρ g).val) fun g : S => F g := by
  obtain ⟨x, U, o, z, i⟩ := h
  let r : S →* Matrix (Fin n) (Fin n) ℂ := ⟨⟨fun g => (scale x (pos g) * U g).submatrix e e, by simp [o.one, pos_one a, scale]⟩, fun g g' => by
    show (scale x (pos (g.1 * g'.1)) * U (g.1 * g'.1)).submatrix e e = _
    rw [submatrix_mul_equiv, a, scale_add, o.mul _ g.2 _ g'.2, mul_assoc, mul_assoc, ← mul_assoc (U g), scale_comm (z g), mul_assoc]⟩
  exact ⟨r.toHomUnits, (iso_submatrix (fun g : S => scale x (pos g) * U g) e).trans (iso_symm ((i.trans (iso_of_eq model_eq)).comp Subtype.val))⟩

theorem iso (a : Additive pos) (h : Polar S pos F) (h' : Polar S pos F') (t : ∀ g ∈ S, (F g).trace = (F' g).trace) : Iso F F' := by
  obtain ⟨ρ, i⟩ := exists_rep a h (Fintype.equivFin ι).symm
  obtain ⟨ρ₁, i₁⟩ := exists_rep a h' (Fintype.equivFin κ).symm
  have c : Fintype.card κ = Fintype.card ι := by
    have := (i.character 1).trans ((t 1 S.one_mem).trans (i₁.character 1).symm)
    simp only [map_one, Units.val_one, trace_one, Fintype.card_fin] at this
    exact_mod_cast this.symm
  obtain ⟨ρ', i'⟩ := exists_rep a h' (Fintype.equivFinOfCardEq c).symm
  obtain ⟨T, e⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose S ℂ _ ρ' ρ (semi_iso i' (semi h')) (semi_iso i (semi h))
    fun g => (i'.character g).trans ((t g g.2).symm.trans (i.character g).symm)
  have j : Iso (fun g => (ρ g).val) fun g => (ρ' g).val := ⟨T.val, T⁻¹.val, T.mul_inv, T.inv_mul, fun g => congrArg Units.val (eq_mul_inv_iff_mul_eq.1 (e g))⟩
  obtain ⟨X, Y, p, q, s⟩ := (iso_symm i).trans (j.trans i')
  refine ⟨X, Y, p, q, fun g => ?_⟩
  by_cases m : g ∈ S
  · exact s ⟨g, m⟩
  · rw [off h m, off h' m, Matrix.zero_mul, Matrix.mul_zero]

theorem congr (h : Polar S pos F) (i : Iso F' F) : Polar S pos F' := by
  obtain ⟨x, U, o, z, j⟩ := h
  obtain ⟨e⟩ : Nonempty (κ ≃ ι) :=
    let ⟨_, _, p, q, _⟩ := i
    Fintype.card_eq.1 (Deligne.card_eq q p)
  have s := iso_submatrix (fun g => of fun a b => exp (x a * pos g : ℝ) * U g a b) e
  refine ⟨fun a => x (e a), fun g => (U g).submatrix e e, ⟨fun g m g' m' => ?_, fun g m => ?_, fun g m => ?_⟩, fun g a b ne => z g (e a) (e b) ne,
    ((i.trans j).trans (iso_symm s)).trans (iso_of_eq fun g => Matrix.ext fun a b => ?_)⟩
  · rw [submatrix_mul_equiv, o.mul g m g' m']
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, o.unitary g m, submatrix_one_equiv]
  · simp [o.off g m]
  · simp only [submatrix_apply, of_apply]

theorem tensor (h : Polar S pos F) (h' : Polar S pos F') : Polar S pos fun g => F g ⊗ₖ F' g := by
  obtain ⟨x, U, o, z, i⟩ := h
  obtain ⟨x', U', o', z', i'⟩ := h'
  refine ⟨fun a => x a.1 + x' a.2, _, o.tensor o', fun g a b ne => ?_, (iso_tensor i i').trans (iso_of_eq fun g => ?_)⟩
  · show U g a.1 b.1 * U' g a.2 b.2 = 0
    by_cases e : x a.1 = x b.1
    · rw [z' g _ _ fun e' => ne (congrArg₂ (· + ·) e e'), mul_zero]
    · rw [z g _ _ e, zero_mul]
  · ext a b
    simp only [kroneckerMap_apply, of_apply, add_mul, ofReal_add, exp_add]
    ring

theorem laws (a : Additive pos) (h : Polar S pos F) : PolarLaws G ι κ S pos F := by
  refine ⟨fun F' h' => ⟨fun i g _ => i.character g, iso a h h'⟩, fun _ => congr h, fun n ρ i => semi_iso i (semi h), fun g => ?_, fun F' h' => ?_, fun _ => tensor h,
    fun F' h' => congr (tensor h' h) ((iso_of_eq fun g => ?_).trans (iso_submatrix _ (Equiv.uniqueProd ι (Fin 1)).symm)), ?_, fun S' le => ?_, fun S' y e => ?_, fun S' y le m u => ?_⟩
  rotate_left 2
  · rw [det_fin_one]
    rfl
  all_goals obtain ⟨x, U, o, z, i⟩ := h
  · refine ⟨fun a => -x a, _, o.dual, fun g a b ne => z _ _ _ fun e => ne (congrArg Neg.neg e.symm), (iso_transpose (i.comp Inv.inv)).trans (iso_of_eq fun g => ?_)⟩
    ext b c
    simp only [transpose_apply, of_apply, pos_inv a]
    by_cases e : x c = x b
    · rw [e, mul_neg, neg_mul]
    · rw [z _ _ _ e, mul_zero, mul_zero]
  · exact ⟨x, _, o.top (f := fun g : S' => g.1) (fun g => le g.2) fun _ _ => rfl, fun g => z g, i.comp _⟩
  · refine ⟨x, fun g => U (y⁻¹ * g * y), ⟨fun g m g' m' => (congrArg U (by group)).trans (o.mul _ ((e g).1 m) _ ((e g').1 m')), fun g m => o.unitary _ ((e g).1 m),
      fun g m => o.off _ (mt (e g).2 m)⟩, fun g => z _, (i.comp fun g => y⁻¹ * g * y).trans (iso_of_eq fun g => ?_)⟩
    rw [a, a, pos_inv a, neg_add_cancel_comm]
  · refine ⟨fun b => x b.2, _, o.induced le m u, fun g b c ne => z _ _ _ ne, (iso_array i fun g s t => (y s)⁻¹ * g * y t).trans
      ⟨diagonal fun b => exp (-(x b.2 * pos (y b.1) : ℝ)), diagonal fun b => exp (x b.2 * pos (y b.1) : ℝ), ?_, ?_, fun g => ?_⟩⟩
    · simp only [diagonal_mul_diagonal, ← exp_add, neg_add_cancel, exp_zero, diagonal_one]
    · simp only [diagonal_mul_diagonal, ← exp_add, add_neg_cancel, exp_zero, diagonal_one]
    · ext b c
      rw [mul_diagonal, diagonal_mul]
      simp only [of_apply]
      by_cases e : x b.2 = x c.2
      · rw [mul_right_comm, ← mul_assoc, ← exp_add, ← exp_add, a, a, pos_inv a, e]
        congr 2
        push_cast
        ring
      · rw [z _ _ _ e, mul_zero, mul_zero, mul_zero, zero_mul]
  · obtain ⟨X, Y, p, q, s⟩ := iso_symm (i.trans (iso_of_eq model_eq))
    exact Deligne.semisimple_of (Deligne.semisimple_normal (normal o z _ g)) q (s g)
  · obtain ⟨x', U', o', z', i'⟩ := h'
    refine ⟨Sum.elim x x', _, o.sum o', ?_, (iso_sum i i').trans (iso_of_eq fun g => ?_)⟩
    · rintro g (b | b) (c | c) ne
      exacts [z g b c ne, rfl, rfl, z' g b c ne]
    · ext (b | b) (c | c)
      exacts [rfl, (mul_zero _).symm, (mul_zero _).symm, rfl]
end

end MainClauses.ArithmeticGeometry.AllSums.Polar

open MainClauses.ArithmeticGeometry.AllSums in
theorem MainClauses.ArithmeticGeometry.AllSums.s_polar : St_polar := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => Polar.laws, fun D k _ s d pos x r => ⟨fun a => x a.1, _, .blocks fun i => Param.on_mat (r i), fun g a b ne => ?_, Polar.iso_of_eq fun g => ?_⟩⟩
  · exact blockDiagonal'_apply_ne _ _ _ fun e => ne (congrArg x e)
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [blocks, of_apply]
    by_cases e : i = j
    · subst e
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
      rfl
    · rw [blockDiagonal'_apply_ne _ _ _ e, blockDiagonal'_apply_ne _ _ _ e, mul_zero]
