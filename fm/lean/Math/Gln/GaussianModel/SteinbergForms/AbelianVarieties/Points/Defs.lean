import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.CMTypes
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Module Matrix ComplexConjugate
open scoped ComplexOrder

variable [Datum] (s : Set Col)

abbrev Ix := Col × Fin n

def coordsOf (Ω : Col → ℂˣ) : Mats ≃ₗ[ℝ] Ix → ℂ where
  toFun a k := Ω k.1 * flip s k.1 (a k.1.1 k.2 k.1.2)
  invFun z w := .of fun i j => flip s (w, j) (z ((w, j), i) / Ω (w, j))
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp [mul_div_cancel₀]

def pointOf (Ω : Col → ℂˣ) : Torus D Ix where
  emb := ((coordsOf s Ω).toAddMonoidHom.comp (mats (B := D)).toAddMonoidHom).toRatLinearMap
  finite := .trans ℚ F D
  finrank_eq := by
    rw [Fintype.card_prod, ← mul_assoc, ← finrank_rat_M, ← finrank_mul_finrank ℚ F D, ← finrank_mul_finrank ℚ F M, Cyclic.finrank_eq, finrank_M,
      Fintype.card_fin]; ring
  span_eq := Submodule.eq_top_iff'.2 fun z => closure_minimal Submodule.subset_span (Submodule.closed_of_finiteDimensional _)
    ((coordsOf s Ω).surjective.denseRange.comp (dense_mats D) (coordsOf s Ω).toContinuousLinearEquiv.continuous z)

theorem cyclicAlgebraMatrix_diag (d : D) (j : Fin n) : matM d j j = (frob ^ j.1) (matM d 0 0) := by
  have t (x : M) : ∑ i, matM d i i * (frob ^ i.1) x = algebraMap F M (baseReducedTrace (d * ofM x)) := by
    rw [← trace_eq_map_reducedTrace (matM : D →ₐ[F] _).toRingHom (algebraMap F M) (fun _ => by simp [← IsScalarTower.algebraMap_apply])]
    simp [Matrix.trace, matM_ofM]
  have i : Injective fun i : Fin n => ((frob ^ i.1 : M ≃ₐ[F] M) : M →* M) := fun a b h =>
    Fin.ext (pow_injOn_Iio_orderOf (x := frob) (by rw [orderOf_frob]; exact a.2) (by rw [orderOf_frob]; exact b.2) (AlgEquiv.ext fun x => congr($h x)))
  have := Fintype.linearIndependent_iffₛ.1 ((linearIndependent_monoidHom M M).comp _ i) (fun i => matM d i i) (fun i => (frob ^ j.1) (matM d (i - j) (i - j)))
  refine (this (funext fun x => ?_) j).trans (by simp)
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, MonoidHom.coe_coe, smul_eq_mul]
  rw [t, ← (frob ^ j.1).commutes, ← t, map_sum]
  refine Fintype.sum_equiv (.addLeft j) _ _ fun i => ?_
  have : frob ^ (j + i).1 = frob ^ j.1 * frob ^ i.1 := by
    rw [Fin.val_add, ← pow_eq_pow_mod _ (orderOf_dvd_iff_pow_eq_one.1 orderOf_frob.dvd), pow_add]
  simp only [Equiv.coe_addLeft, this, add_sub_cancel_left, map_mul, AlgEquiv.mul_apply]

theorem exists_rat_type (ξ y : M) : ∃ q : ℚ, ∑ c, (toC (type s c ξ)).im * (toC (type s c y)).im = q := by
  refine ⟨Algebra.trace ℚ M ((IsCMField.complexConj M ξ - ξ) * y) / 4, ?_⟩
  rw [Rat.cast_div, trace_eq_sum_type s, Finset.mul_sum, Finset.sum_div]
  exact Fintype.sum_congr _ _ fun c => by simp [toComplex_complexConj]; ring

open Classical in
def mulMatOf (Ω : Col → ℂˣ) (d g : Mats) : Matrix Ix Ix ℂ :=
  .of fun k l => if l.1.1 = k.1.1 then Ω k.1 / Ω l.1 * flip s k.1 (d k.1.1 k.2 l.2 * g k.1.1 l.1.2 k.1.2) else 0

def Holo (g : Mats) : Prop := ∀ w i j, g w i j ≠ 0 → ((w, i) ∈ s ↔ (w, j) ∈ s)

theorem holo_far (g : Mats) : Holo ∅ g := by simp [Holo]
theorem holo_of_isDiag {g : Mats} (h : ∀ w, (g w).IsDiag) : Holo s g := fun w i j z => by rw [of_not_not fun e => z (h w e)]
theorem holo_ofM (x : M) : Holo s (mats (ofM x : D)) := holo_of_isDiag s (by simp [mats_ofM])
theorem holo_one : Holo s 1 := holo_of_isDiag s (by simp)

variable {s} in
theorem mulMatOf_mulVec (Ω) {g} (h : Holo s g) (d a) : mulMatOf s Ω d g *ᵥ coordsOf s Ω a = coordsOf s Ω (d * a * g) := by
  classical
  ext ⟨⟨w, j⟩, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, mulMatOf, of_apply, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, coordsOf, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Matrix.mul_apply,
    Finset.sum_mul, map_sum, Finset.mul_sum, map_mul]
  refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun l => ?_
  by_cases z : g w k j = 0
  · simp [z]
  · rw [show flip s (w, k) = flip s (w, j) by simp only [flip, h w k j z]]; field_simp

open Classical in
def diagonalClassOfWeights (Ω : Col → ℂˣ) (r : Ix → ℝ) : Matrix Ix Ix ℂ := diagonal fun k => (r k / ‖(Ω k.1).1‖ ^ 2 : ℝ)

theorem herm_diagonalClassOfWeights (Ω r a b) : herm (diagonalClassOfWeights Ω r) (coordsOf s Ω a) (coordsOf s Ω b) =
    ∑ c, ∑ i, r (c, i) * flip s c (a c.1 i c.2 * conj (b c.1 i c.2)) := by
  rw [herm, dotProduct, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun c => Fintype.sum_congr _ _ fun i => ?_
  have : conj (Ω c).1 ≠ 0 := by simp
  simp [diagonalClassOfWeights, mulVec_diagonal, coordsOf, ← Complex.mul_conj', flip_conj]; field_simp

theorem posDef_diagonalClassOfWeights (Ω) {r : Ix → ℝ} (h : ∀ k, 0 < r k) : (diagonalClassOfWeights Ω r).PosDef := by
  classical exact .diagonal fun k => Complex.zero_lt_real.2 (div_pos (h k) (by simp [sq_pos_iff]))

def sliceOf (Ω : Col → ℂˣ) (h : Col → ℝ) (d g : Mats) : Matrix Ix Ix ℂ :=
  (mulMatOf s Ω d g)ᴴ * diagonalClassOfWeights Ω (fun k => if k.2 = k.1.2 then h k.1 else 0) * mulMatOf s Ω d g

theorem ext_coordsOf (Ω) {H H'} (h : ∀ a b, herm H (coordsOf s Ω a) (coordsOf s Ω b) = herm H' (coordsOf s Ω a) (coordsOf s Ω b)) : H = H' := by
  classical
  ext k l; simpa [herm] using h ((coordsOf s Ω).symm (Pi.single l 1)) ((coordsOf s Ω).symm (Pi.single k 1))

variable {s} in
theorem herm_sliceOf (Ω h) {g} (o : Holo s g) (d a b) : herm (sliceOf s Ω h d g) (coordsOf s Ω a) (coordsOf s Ω b) =
    ∑ c, h c * flip s c ((d * a * g) c.1 c.2 c.2 * conj ((d * b * g) c.1 c.2 c.2)) := by
  rw [sliceOf, herm_conj_mul, mulMatOf_mulVec Ω o, mulMatOf_mulVec Ω o, herm_diagonalClassOfWeights]
  exact Fintype.sum_congr _ _ fun c => (Fintype.sum_eq_single c.2 fun i z => by simp [z]).trans (by simp)

variable {s} in
theorem herm_sum_sliceOf (Ω h) {g} (o : Holo s g) {d : Fin n → Mats} (z : ∀ k w i j, j ≠ i + k → d k w i j = 0) (a b) :
    herm (∑ k, sliceOf s Ω h (d k) g) (coordsOf s Ω a) (coordsOf s Ω b) =
      herm (diagonalClassOfWeights Ω fun k => h k.1 * ‖d (k.2 - k.1.2) k.1.1 k.1.2 k.2‖ ^ 2) (coordsOf s Ω (a * g)) (coordsOf s Ω (b * g)) := by
  rw [herm, sum_mulVec, dotProduct_sum, herm_diagonalClassOfWeights]
  refine (Fintype.sum_congr _ _ fun k => herm_sliceOf Ω h o _ a b).trans (Finset.sum_comm.trans (Fintype.sum_congr _ _ fun c =>
    Fintype.sum_equiv (.addLeft c.2) _ _ fun k => ?_))
  have (x : Mats) : (d k * x) c.1 c.2 c.2 = d k c.1 c.2 (c.2 + k) * x c.1 (c.2 + k) c.2 :=
    Fintype.sum_eq_single (f := fun j => d k c.1 c.2 j * x c.1 j c.2) _ fun j e => by simp [z _ _ _ _ e]
  rw [mul_assoc (d k), mul_assoc (d k), this, this, map_mul conj, mul_mul_mul_comm, Complex.mul_conj']
  simp [mul_assoc]

variable {s} in
theorem rational_sliceOf (Ω) (ξ : M) (d : D) {g : D} (o : Holo s (mats g)) :
    (pointOf s Ω).Rational (sliceOf s Ω (fun c => (toC (type s c ξ)).im) (mats d) (mats g)) := by
  classical
  refine ⟨isHermitian_conjTranspose_mul_mul _ (isHermitian_diagonal_iff.2 fun _ => Complex.conj_ofReal _), fun a b => ?_⟩
  refine (exists_rat_type s ξ (matM (d * a * g) 0 0 * IsCMField.complexConj M (matM (d * b * g) 0 0))).imp fun q => Eq.trans ?_
  refine (congrArg _ (herm_sliceOf Ω _ o _ (mats a) (mats b))).trans ?_
  simp only [← map_mul mats, mats_apply, Complex.im_sum, Complex.im_ofReal_mul]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [map_mul (type s c), map_mul toC, toComplex_complexConj, toComplex_type s c (matM _ _ _), toComplex_type s c (matM _ _ _), ← cyclicAlgebraMatrix_diag, ← cyclicAlgebraMatrix_diag, map_mul, flip_conj]

private theorem rational_sum (Ω) {H : Fin n → Matrix Ix Ix ℂ} (h : ∀ k, (pointOf s Ω).Rational (H k)) : (pointOf s Ω).Rational (∑ k, H k) := by
  refine ⟨isSelfAdjoint_sum _ fun k _ => (h k).1, fun a b => ?_⟩
  choose q e using fun k => (h k).2 a b
  exact ⟨∑ k, q k, by simp only [Rat.cast_sum, ← e, Torus.form, herm, sum_mulVec, dotProduct_sum, Complex.im_sum]⟩

theorem cyclicAlgebraMatrix_gen_pow_eq_zero_iff {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] (k i j : Fin n) : matM ((Cyclic.gen : B) ^ k.1) i j = 0 ↔ j ≠ i + k := by
  induction k using Fin.induction generalizing i with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [Fin.val_succ, pow_succ', map_mul, Matrix.mul_apply, Fintype.sum_eq_single (i + 1) fun l z => by simp [Cyclic.matM_gen, z], mul_eq_zero_iff_left]
    · exact (ih _).trans (by rw [add_assoc, add_comm 1, Fin.coeSucc_eq_succ])
    · rw [Cyclic.matM_gen, ite_eq_left rfl]; split <;> simp [Cyclic.param_ne_zero]

instance (Ω) : (pointOf s Ω).HasCM where
  exists_end := by
    obtain ⟨θ, i⟩ := exists_separating
    let α : Ix → ℂ := fun k => toC (type s k.1 θ)
    let β : Ix → ℂ := fun k => flip s k.1 (toC (type ∅ (k.1.1, k.2) θ))
    have a : Injective fun k => (Sum.elim α (star α) k, Sum.elim β (star β) k) := fun k l h => by
      have e : k.map Prod.fst Prod.fst = l.map Prod.fst Prod.fst := (type_bijective s).1 <| i <| toC.injective <| by
        cases k <;> cases l <;> simpa [α, toComplex_complexConj] using congr($h.1)
      have b {k l : Ix} (e : k.1 = l.1) (f : β k = β l) : k = l := Prod.ext e <| by
        simp only [β, e] at f
        exact congr($(type_injective ∅ (i (toC.injective ((flip s l.1).injective f)))).2)
      cases k <;> cases l <;> simp at e h ⊢
      exacts [b e h.2, b e (star_injective h.2)]
    have : ∀ᶠ t : ℚ in Filter.cofinite, ∀ k l, Sum.elim α (star α) k + t * Sum.elim β (star β) k =
        Sum.elim α (star α) l + t * Sum.elim β (star β) l → k = l := by
      simp only [Filter.eventually_all (ι := Ix ⊕ Ix)]
      refine fun k l => Set.Subsingleton.finite fun t x u y => by_contra fun z => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp] at x y
      have : Sum.elim β (star β) k = Sum.elim β (star β) l :=
        mul_left_cancel₀ (a := (t - u : ℂ)) (by simpa [sub_eq_zero]) (by linear_combination x.1 - y.1)
      exact x.2 (a (Prod.ext (by simpa [this] using x.1) this))
    obtain ⟨t, h⟩ := this.exists
    refine ⟨.mulRight ℚ (ofM θ) + t • .mulLeft ℚ (ofM θ), fun k => α k + t * β k, fun a k => ?_, fun k l e => h k l ?_⟩
    · rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul]
      simp [pointOf, coordsOf, mats_ofM, α, β, toComplex_type, Rat.smul_def]; ring
    · cases k <;> cases l <;> simpa using e
  exists_class := by
    obtain ⟨ξ, h⟩ := (dense_type s).exists_mem_open (isOpen_iInter_of_finite fun c => isOpen_lt (f := fun _ => 0) (g := fun z : Col → ℂ => (z c).im)
      (by fun_prop) (by fun_prop)) ⟨fun _ => .I, by simp⟩
    have o : Holo s (mats (1 : D)) := by simpa using holo_one s
    have r := rational_sum s Ω fun k => rational_sliceOf Ω ξ (Cyclic.gen ^ k.1) o
    rw [ext_coordsOf s Ω fun a b => (herm_sum_sliceOf Ω _ o (d := fun k => mats ((Cyclic.gen : D) ^ k.1))
      (fun k w i j z => by rw [mats_apply, (cyclicAlgebraMatrix_gen_pow_eq_zero_iff ..).2 z, map_zero]) a b).trans (by rw [map_one, mul_one, mul_one])] at r
    refine ⟨_, by classical exact isDiag_diagonal _, posDef_diagonalClassOfWeights Ω fun k => mul_pos (Set.mem_iInter.1 h k.1) (pow_pos (norm_pos_iff.2 ?_) _), r⟩
    rw [mats_apply, map_ne_zero, Ne, cyclicAlgebraMatrix_gen_pow_eq_zero_iff]; simp

@[simps type] def actionOf (Ω) : (pointOf s Ω).Action M where
  act := { toFun x := .mulRight ℚ (ofM x), map_one' := by ext; simp, map_zero' := by simp, map_add' _ _ := by ext; simp [mul_add]
           map_mul' x y := by ext; simp [mul_comm x, mul_assoc] }
  type k := type s k.1
  emb_act x a k := by simp [pointOf, coordsOf, mats_ofM, toComplex_type]; ring

theorem type_ne_conj (c c') : toC.comp (type s c) ≠ ComplexEmbedding.conjugate (toC.comp (type s c')) := fun h =>
  Sum.inl_ne_inr (a := c) (b := c') ((type_bijective s).1 (RingHom.ext fun x => toC.injective (congr($h x).trans (toComplex_complexConj ..).symm)))

def Quad : IntermediateField ℚ M := .adjoin ℚ {algebraMap F M imag}

theorem type_quad (c c' : Col) : (type ∅ c).comp (algebraMap Quad M) = (type ∅ c').comp (algebraMap Quad M) := by
  refine (RingHom.equivRatAlgHom Quad Qbar).injective (IntermediateField.adjoin_algHom_ext ℚ ?_)
  rintro _ rfl
  refine toC.injective (show toC (type ∅ c (algebraMap F M imag)) = toC (type ∅ c' (algebraMap F M imag)) from ?_)
  simp only [type_empty, AlgEquiv.commutes, toComplex_embeddingQbar]
  obtain ⟨d, -, e⟩ := imag_sq
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by simp only [← map_pow, e]; simp)).resolve_right fun h => ?_
  have := im_complexEmbeddingOver_imag_pos c.1
  rw [h, Complex.neg_im] at this
  linarith [im_complexEmbeddingOver_imag_pos c'.1]

@[simps] def Torus.Action.restrict {V ι K L : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Field K] [Field L] {A : Torus V ι} (α : A.Action L)
    (j : K →+* L) : A.Action K := ⟨α.act.comp j, fun i => (α.type i).comp j, fun _ => α.emb_act _⟩

theorem quad_ne_conj (c c') : toC.comp ((type ∅ c).comp (algebraMap Quad M)) ≠
    ComplexEmbedding.conjugate (toC.comp ((type ∅ c').comp (algebraMap Quad M))) := fun h => by
  have : toC (type ∅ c (algebraMap F M imag)) = conj (toC (type ∅ c' (algebraMap F M imag))) := congr($h ⟨_, IntermediateField.subset_adjoin _ _ rfl⟩)
  have := congrArg Complex.im this
  simp only [type_empty, AlgEquiv.commutes, toComplex_embeddingQbar, Complex.conj_im] at this
  linarith [im_complexEmbeddingOver_imag_pos c.1, im_complexEmbeddingOver_imag_pos c'.1]

theorem exists_period : ∃ Ω, (pointOf s Ω).Algebraic ∧ (s = ∅ → ∀ c c', Ω c = Ω c') := by
  have e (Ω : Col → ℂˣ) : pointOf s Ω = (pointOf s 1).scale fun k => Ω k.1 := by
    have : (pointOf s Ω).emb = ((pointOf s 1).scale fun k => Ω k.1).emb := by ext; rw [Torus.scale_emb]; simp [pointOf, coordsOf]
    revert this; cases pointOf s Ω; cases (pointOf s 1).scale _; simp
  have r (a k) : (pointOf s 1).emb a k ∈ Set.range toC := by
    refine ⟨embeddingQbar k.1.1 ((open Classical in if k.1 ∈ s then IsCMField.complexConj M else 1) (matM a k.2 k.1.2)), ?_⟩
    by_cases m : k.1 ∈ s <;> simp [pointOf, coordsOf, m, mats_apply, flip_of_mem]
  obtain rfl | z := eq_or_ne s ∅
  · obtain ⟨Ω, h⟩ := ((actionOf ∅ 1).restrict (algebraMap Quad M)).exists_period (fun _ _ => quad_ne_conj _ _) r
    exact ⟨fun c => Ω ((type ∅ c).comp (algebraMap Quad M)), by rw [e]; exact h, fun _ c c' => congrArg Ω (type_quad c c')⟩
  · obtain ⟨Ω, h⟩ := (actionOf s 1).exists_period (fun _ _ => type_ne_conj s _ _) r
    exact ⟨fun c => Ω (type s c), by rw [e]; exact h, z.elim⟩

@[irreducible] def period : Col → ℂˣ := (exists_period s).choose

theorem period_far (c c' : Col) : period ∅ c = period ∅ c' := by unfold period; exact (exists_period ∅).choose_spec.2 rfl c c'

def point : Torus D Ix := pointOf s (period s)

instance : (point s).Algebraic := by unfold point period; exact (exists_period s).choose_spec.1

def coords : Mats ≃ₗ[ℝ] Ix → ℂ := coordsOf s (period s)

theorem coords_apply (a k) : coords s a k = period s k.1 * flip s k.1 (a k.1.1 k.2 k.1.2) := rfl
theorem emb_point (a) : (point s).emb a = coords s (mats a) := rfl

def mulMat : Mats → Mats → Matrix Ix Ix ℂ := mulMatOf s (period s)

variable {s} in
theorem mulMat_mulVec {g} (h : Holo s g) (d a) : mulMat s d g *ᵥ coords s a = coords s (d * a * g) := mulMatOf_mulVec _ h d a

def action : (point s).Action M := actionOf s _

@[simp] theorem action_type (k) : (action s).type k = type s k.1 := rfl
theorem action_pure : (action s).Pure := fun _ _ => type_ne_conj s _ _
@[simp] theorem action_act (x a) : (action s).act x a = a * ofM x := rfl

open Classical in
def mulHom (d g : D) (h : s = ∅ ∨ g ∈ Set.range (ofM : M → D)) : (point s).Hom (point s) where
  map := .mulRight ℚ g ∘ₗ .mulLeft ℚ d
  mat := .of fun k l => if l.1.1 = k.1.1 then embeddingQbar k.1.1 ((if k.1 ∈ s then IsCMField.complexConj M else 1) (matM d k.2 l.2 * matM g l.1.2 k.1.2)) else 0
  emb_map a := by
    have o : Holo s (mats g) := by obtain rfl | ⟨x, rfl⟩ := h; exacts [holo_far _, holo_ofM s x]
    simp only [emb_point, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_mul mats, ← mulMat_mulVec o]
    congr 1; ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩
    simp only [mulMat, mulMatOf, of_apply, map_apply]
    obtain rfl | z := eq_or_ne w' w
    swap; · simp [z]
    have : matM g j' j = 0 ∨ period s (w', j) = period s (w', j') := by
      obtain rfl | ⟨x, rfl⟩ := h
      · exact .inr (period_far ..)
      · by_cases e : j' = j <;> simp [e, matM_ofM]
    by_cases m : (w', j) ∈ s <;> obtain e | e := this <;> simp [e, m, mats_apply, flip_of_mem]

@[simp] theorem mulHom_map (d g h a) : (mulHom s d g h).map a = d * a * g := rfl

def polar (g : Mats) : Matrix Ix Ix ℂ := (mulMat s 1 g)ᴴ * diagonalClassOfWeights (period s) 1 * mulMat s 1 g

@[fun_prop] theorem continuous_mulMatOf (Ω) {X : Type} [TopologicalSpace X] {d g : X → Mats} (a : Continuous d) (b : Continuous g) :
    Continuous fun x => mulMatOf s Ω (d x) (g x) := continuous_matrix fun k l => by
  simp only [mulMatOf, of_apply]
  split
  · exact continuous_const.mul (continuous_flip.comp (.mul (Continuous.matrix_elem (by fun_prop) ..) (Continuous.matrix_elem (by fun_prop) ..)))
  · fun_prop

@[fun_prop] theorem continuous_polar : Continuous (polar s) := 
  have := continuous_mulMatOf s (period s) (continuous_const (y := 1)) continuous_id
  (this.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul this

variable {s} {g : Mats}

theorem herm_polar (h : Holo s g) (a b) :
    herm (polar s g) (coords s a) (coords s b) = ∑ c, ∑ i, flip s c ((a * g) c.1 i c.2 * conj ((b * g) c.1 i c.2)) := by
  rw [polar, herm_conj_mul, mulMat_mulVec h, mulMat_mulVec h, coords, herm_diagonalClassOfWeights]; simp

theorem herm_polar_self (h : Holo s g) (a) : herm (polar s g) (coords s a) (coords s a) = ∑ c : Col, ∑ i, ‖(a * g) c.1 i c.2‖ ^ 2 := by
  simp [herm_polar h, Complex.mul_conj']

theorem posDef_polar (h : Holo s g) (u : IsUnit g) : (polar s g).PosDef := by
  refine (posDef_diagonalClassOfWeights _ fun _ => one_pos).conjTranspose_mul_mul_same ((coords s).surjective.forall₂.2 fun a b e => ?_)
  simpa [mulMat_mulVec h, u.mul_left_inj] using e

theorem sliceOf_mem_closure (Ω) (z : Col → ℂ) (d : Mats) (c : g ∈ closure (mats '' {x : D | Holo s (mats x)})) :
    sliceOf s Ω (fun c => (z c).im) d g ∈ closure {H | (pointOf s Ω).Rational H} := by
  classical
  have t : Continuous fun x : ((Col → ℂ) × Mats) × Mats => sliceOf s Ω (fun c => (x.1.1 c).im) x.1.2 x.2 := by
    have := continuous_mulMatOf s Ω (d := fun x : ((Col → ℂ) × Mats) × Mats => x.1.2) (by fun_prop) continuous_snd
    unfold sliceOf diagonalClassOfWeights
    refine (this.matrix_conjTranspose.matrix_mul (.matrix_diagonal (continuous_pi fun l => ?_))).matrix_mul this
    dsimp only; split <;> fun_prop
  have m := Set.mk_mem_prod (Set.mk_mem_prod (dense_type s z) (dense_mats D d)) c
  rw [← closure_prod_eq, ← closure_prod_eq] at m
  have := map_mem_closure t m (t := {H | (pointOf s Ω).Rational H}) <| by
    rintro ⟨⟨z, d⟩, g⟩ h
    simp only [Set.mem_prod] at h
    obtain ⟨⟨⟨x, rfl⟩, d, rfl⟩, g, o, rfl⟩ := h
    exact rational_sliceOf Ω x d o
  exact this

theorem polar_mem_closure (h : s = ∅ ∨ ∀ w, (g w).IsDiag) : polar s g ∈ closure {H | (point s).Rational H} := by
  have o : Holo s g := h.elim (· ▸ holo_far g) (holo_of_isDiag s)
  have c : g ∈ closure (mats '' {x : D | Holo s (mats x)}) := by
    obtain rfl | h := h
    · simpa [holo_far] using dense_mats D g
    · convert map_mem_closure (f := fun (z : Col → ℂ) w => Matrix.diagonal fun j => z (w, j)) (by fun_prop) (dense_type ∅ fun c => g c.1 c.2 c.2) ?_ with w
      · exact (h w).diagonal_diag.symm
      · rintro _ ⟨x, rfl⟩; exact ⟨ofM x, holo_ofM s x, funext fun w => by simp [mats_ofM, toComplex_type]⟩
  let d (k : Fin n) : Mats := fun _ => .of fun i j => if j = i + k then 1 else 0
  have e : ∑ k, sliceOf s (period s) (fun _ => 1) (d k) g = polar s g := ext_coordsOf s (period s) fun a b => by
    rw [herm_sum_sliceOf _ _ o (by simp +contextual [d]), herm_diagonalClassOfWeights]; exact .trans (by simp [d]) (herm_polar o a b).symm
  rw [← e]
  refine map_mem_closure (f := fun H : Fin n → Matrix Ix Ix ℂ => ∑ k, H k) (by fun_prop) (s := Set.univ.pi fun _ => {H | (point s).Rational H}) ?_
    fun H h => rational_sum s _ fun k => h k trivial
  rw [closure_pi_set]
  exact fun k _ => sliceOf_mem_closure (period s) (fun _ => .I) (d k) c

end SteinbergForms.Abelian
