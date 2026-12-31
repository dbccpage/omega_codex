import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.AdjointCubicRelation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InducedCosetCombinatorics
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
section

open scoped Matrix Classical
open Polynomial DeRhamReciprocity.F.SymPowerTensorScalars

noncomputable section
namespace DeRhamReciprocity.F
namespace LinearFormSpecialLinear

variable {F : Type} [Field F] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

theorem ell_expand (ℓ : Matrix (Fin D) (Fin D) F →ₗ[F] F) (X : Matrix (Fin D) (Fin D) F) :
    ℓ X = ∑ u, ∑ w, ℓ (Matrix.single u w 1) * X u w := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [show Matrix.single u w (X u w) = X u w • Matrix.single u w (1 : F) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

theorem inv_case [IsAlgClosed F] (hmul : ∀ y z : Fin s → Matrix (Fin 2) (Fin 2) F, symPowerProductMatrix k e (y * z) = symPowerProductMatrix k e y * symPowerProductMatrix k e z)
    (ℓ : Matrix (Fin D) (Fin D) F →ₗ[F] F) (h : ∀ y, (∀ t, (y t).det = 1) → ℓ (symPowerProductMatrix k e y) = 0)
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) (hy : ∀ t, (y t).det ≠ 0) : ℓ (symPowerProductMatrix k e y) = 0 := by
  choose c hc using fun t => IsAlgClosed.exists_eq_mul_self ((y t).det)
  have hc0 : ∀ t, c t ≠ 0 := fun t h0 => hy t (by rw [hc t, h0, zero_mul])
  have hs : ∀ t, ((c t)⁻¹ • y t).det = 1 := by
    intro t
    rw [Matrix.det_smul, Fintype.card_fin, hc t]
    field_simp
    exact div_self (hc0 t)
  have hy' : y = (fun t => c t • (1 : Matrix (Fin 2) (Fin 2) F)) * fun t => (c t)⁻¹ • y t := by
    funext t
    simp only [Pi.mul_apply, Matrix.smul_mul, one_mul, smul_smul, mul_inv_cancel₀ (hc0 t), one_smul]
  rw [hy', hmul, symPowerProductMatrix_scalar, Matrix.smul_mul, one_mul, map_smul, h _ hs, smul_zero]

theorem dens_case [Infinite F] (hmap : ∀ (f : F[X] →+* F) (m : ℕ) (x : Matrix (Fin 2) (Fin 2) F[X]),
      (symMat m x).map f = symMat m (x.map f))
    (ℓ : Matrix (Fin D) (Fin D) F →ₗ[F] F) (h : ∀ y, (∀ t, (y t).det ≠ 0) → ℓ (symPowerProductMatrix k e y) = 0)
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) : ℓ (symPowerProductMatrix k e y) = 0 := by
  set xP : Fin s → Matrix (Fin 2) (Fin 2) F[X] := fun t => (y t).map C + (X : F[X]) • 1 with hxP
  have hev : ∀ (a : F) t, (xP t).map (evalRingHom a) = y t + a • 1 := by
    intro a t
    ext i j
    simp only [hxP, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, coe_evalRingHom,
      eval_add, eval_C, smul_eq_mul]
    split_ifs <;> simp
  have hs1 : ∀ (a : F) t i j, (symMat (k t) (xP t) i j).eval a = symMat (k t) (y t + a • 1) i j := by
    intro a t i j
    have := congrFun (congrFun (hmap (evalRingHom a) (k t) (xP t)) i) j
    rw [Matrix.map_apply, coe_evalRingHom] at this
    rw [this, show (xP t).map (eval a) = y t + a • 1 from hev a t]
  set P : F[X] := ∑ u, ∑ w, C (ℓ (Matrix.single u w 1)) * ∏ t, symMat (k t) (xP t) (e u t) (e w t) with hP
  have hPe : ∀ a, P.eval a = ℓ (symPowerProductMatrix k e fun t => y t + a • 1) := by
    intro a
    rw [ell_expand ℓ, hP]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, hs1, symPowerProductMatrix]
  set Q : F[X] := ∏ t, (xP t).det with hQ
  have hQe : ∀ a, Q.eval a = ∏ t, (y t + a • 1).det := by
    intro a
    rw [hQ, eval_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hev]
  have hQ0 : Q ≠ 0 := by
    rw [hQ, Finset.prod_ne_zero_iff]
    intro t _
    have : xP t = Matrix.charmatrix (-(y t)) := by
      ext i j
      simp only [hxP, Matrix.charmatrix_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.neg_apply, map_neg, smul_eq_mul]
      split_ifs <;> simp [add_comm]
    rw [this]
    exact (Matrix.charpoly_monic _).ne_zero
  have hPQ : P * Q = 0 := by
    apply Polynomial.funext
    intro a
    rw [eval_mul, eval_zero]
    by_cases ha : Q.eval a = 0
    · rw [ha, mul_zero]
    · rw [hQe] at ha
      simp only [Finset.prod_eq_zero_iff, not_exists, not_and] at ha
      rw [hPe, h _ fun t => ha t (Finset.mem_univ t), zero_mul]
  have hP0 : P = 0 := (mul_eq_zero.mp hPQ).resolve_right hQ0
  have := hPe 0
  rw [hP0, eval_zero] at this
  simpa using this.symm

end LinearFormSpecialLinear
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open Polynomial DeRhamReciprocity.F.SymPowerTensorScalars DeRhamReciprocity.F.LinearFormSpecialLinear

noncomputable section
namespace DeRhamReciprocity.F
namespace LinearFormVanishing

theorem ell_zero (hA : SymmetricPowerBlockAlgebra) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {s D : ℕ} (k : Fin s → ℕ)
    (e : Fin D ≃ ∀ t, Fin (k t + 1)) (ℓ : Matrix (Fin D) (Fin D) F →ₗ[F] F)
    (h : ∀ y, (∀ t, (y t).det = 1) → ℓ (symPowerProductMatrix k e y) = 0) : ℓ = 0 := by
  obtain ⟨hmul, -, -, hspan, -, hmap⟩ := hA F s D k e
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have hall : ∀ y, ℓ (symPowerProductMatrix k e y) = 0 :=
    dens_case k e (fun f m x => hmap F[X] f m x) ℓ (inv_case k e (fun y z => hmul y z) ℓ h)
  have hle : Submodule.span F (Set.range (symPowerProductMatrix k e)) ≤ LinearMap.ker ℓ :=
    Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact hall y)
  have hspan' : Submodule.span F (Set.range (symPowerProductMatrix k e)) = ⊤ := hspan
  ext X
  have hX : X ∈ Submodule.span F (Set.range (symPowerProductMatrix k e)) := by rw [hspan']; exact Submodule.mem_top
  simpa using hle hX

def mvL {F : Type} [Field F] {D : ℕ} (v : Fin D → F) : Matrix (Fin D) (Fin D) F →ₗ[F] (Fin D → F) where
  toFun X := X *ᵥ v
  map_add' X Y := Matrix.add_mulVec X Y v
  map_smul' c X := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem stab (hA : SymmetricPowerBlockAlgebra) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {s D : ℕ} (k : Fin s → ℕ)
    (e : Fin D ≃ ∀ t, Fin (k t + 1)) (V : Submodule F (Fin D → F))
    (hV : ∀ y, (∀ t, (y t).det = 1) → ∀ v ∈ V, symPowerProductMatrix k e y *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have hX : ∀ X : Matrix (Fin D) (Fin D) F, ∀ v ∈ V, X *ᵥ v ∈ V := by
    intro X v hv
    rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
    intro ψ
    have h0 := ell_zero hA k e (ψ ∘ₗ V.mkQ ∘ₗ mvL v) (fun y hy => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
      rw [show mvL v (symPowerProductMatrix k e y) = symPowerProductMatrix k e y *ᵥ v from rfl, (Submodule.Quotient.mk_eq_zero _).mpr (hV y hy v hv),
        map_zero])
    exact LinearMap.congr_fun h0 X
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  rw [eq_top_iff]
  intro w _
  have := hX (Matrix.of fun a b => if b = j then w a / v j else 0) v hv
  convert this using 1
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact (div_mul_cancel₀ (w a) hj).symm

end LinearFormVanishing
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace StableSubspaceSpecialLinear
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem gen_one {p : ℕ} [Fact p.Prime] (M : Fld) (A : Rep 2 (Ol p)) (hA : IsRep (Gal M) A) :
    (gen A 1).val = 1 := by
  have h := hA.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  have h1 : A 1 = 1 := mul_left_cancel (a := A 1) (by rw [mul_one]; exact h.symm)
  simp [gen, h1]

theorem one_mem_HInf {p : ℕ} [Fact p.Prime] (K : Fld) : (1 : G) ∈ CyclotomicTowerGalois p K :=
  ⟨one_mem _, by rw [eps, show AlgEquiv.toRingEquiv (1 : G) = 1 from rfl, map_one]; simp⟩

theorem main_gen {p : ℕ} [Fact p.Prime] {s D : ℕ} (M : Fld) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p))
    (hY : ∀ t, IsRep (Gal M) (Y t)) (hJ : IsJointlyZariskiDense M Y (fun _ : Unit => θ))
    (Φ' : (R : Type) → [CommRing R] → (Fin s → Matrix (Fin 2) (Fin 2) R) → Matrix (Fin D) (Fin D) R)
    (hnat : ∀ (R : Type) [CommRing R] (f : R →+* Ql p) (y : Fin s → Matrix (Fin 2) (Fin 2) R),
      (Φ' R y).map f = Φ' (Ql p) fun t => (y t).map f)
    (V : Submodule (Ql p) (Fin D → Ql p))
    (hV : ∀ g ∈ Gal M, ∀ v ∈ V, Φ' (Ql p) (fun t => (gen (Y t) g).val) *ᵥ v ∈ V) :
    ∀ σ : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), (∀ t, (σ t).det = 1) → ∀ v ∈ V, Φ' (Ql p) σ *ᵥ v ∈ V := by
  intro σ hσ v hv
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (Ql p)]
  intro ψ
  set ℓ := ψ ∘ₗ V.mkQ ∘ₗ LinearFormVanishing.mvL v with hℓ
  have hℓv : ∀ X, ℓ X = ψ (Submodule.Quotient.mk (X *ᵥ v)) := fun X => rfl
  set xM : Fin s → Matrix (Fin 2) (Fin 2) (MvPolynomial ((Fin s × Fin 2 × Fin 2) ⊕ Unit) (Ql p)) :=
    fun t i j => MvPolynomial.X (Sum.inl (t, i, j)) with hxM
  set f : MvPolynomial ((Fin s × Fin 2 × Fin 2) ⊕ Unit) (Ql p) :=
    ∑ u, ∑ w, MvPolynomial.C (ℓ (Matrix.single u w 1)) * Φ' _ xM u w with hfd
  have hf : ∀ g σ', MvPolynomial.eval (cz Y (fun _ : Unit => θ) g σ') f =
      ℓ (Φ' (Ql p) fun t => (gen (Y t) g).val * σ' t) := by
    intro g σ'
    have hm := hnat _ (MvPolynomial.eval (cz Y (fun _ : Unit => θ) g σ')) xM
    have hx : (fun t => (xM t).map (MvPolynomial.eval (cz Y (fun _ : Unit => θ) g σ'))) =
        fun t => (gen (Y t) g).val * σ' t := by
      funext t
      ext i j
      show MvPolynomial.eval _ (MvPolynomial.X (Sum.inl (t, i, j))) = _
      rw [MvPolynomial.eval_X]
      rfl
    rw [hx] at hm
    rw [LinearFormSpecialLinear.ell_expand ℓ (Φ' (Ql p) _), hfd, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, MvPolynomial.eval_C, ← hm, Matrix.map_apply]
  have hfin : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  have key := hJ ⊥ hfin f (fun g hg => by
    have hgM : g ∈ Gal M := by
      have := hg.1
      rwa [sup_bot_eq] at this
    rw [hf]
    simp only [Pi.one_apply, mul_one]
    rw [hℓv, (Submodule.Quotient.mk_eq_zero _).mpr (hV g hgM v hv), map_zero]) 1 (one_mem_HInf _) σ hσ
  rw [hf] at key
  have h1 : (fun t => (gen (Y t) 1).val * σ t) = σ := by
    funext t
    rw [gen_one M (Y t) (hY t), one_mul]
  rw [h1] at key
  exact key

end StableSubspaceSpecialLinear
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductAutomorphyPolarization
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem symProductIrreducibility_holds : SymProductIrreducibility := by
  intro hA p s D _ M θ Y k eZ Z hY _ hJ
  obtain ⟨-, -, -, -, -, hmap⟩ := hA (Ql p) s D k eZ
  have hgY : ∀ (n : ℕ) (A : Rep n (Ol p)) g, (gen A g).val = (A g).val.map (algebraMap (Ol p) (Ql p)) :=
    fun _ _ _ => rfl
  constructor
  · intro hP _ V hV
    have hV' : ∀ g ∈ Gal M, ∀ v ∈ V, SymPowerTensorScalars.symPowerProductMatrix k eZ (fun t => (gen (Y t) g).val) *ᵥ v ∈ V := by
      intro g hg v hv
      have hZg : (gen Z g).val =
          algebraMap (Ol p) (Ql p) (θ g : Ol p) • SymPowerTensorScalars.symPowerProductMatrix k eZ (fun t => (gen (Y t) g).val) := by
        ext u w
        simp only [Matrix.smul_apply, smul_eq_mul, SymPowerTensorScalars.symPowerProductMatrix, hgY]
        rw [Matrix.map_apply, hP g hg u w, map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [← hmap (Ol p) (algebraMap (Ol p) (Ql p)), Matrix.map_apply]
      have hc : algebraMap (Ol p) (Ql p) (θ g : Ol p) ≠ 0 := by
        intro h0
        exact (θ g).ne_zero (Subtype.ext h0)
      have h2 : SymPowerTensorScalars.symPowerProductMatrix k eZ (fun t => (gen (Y t) g).val) *ᵥ v =
          (algebraMap (Ol p) (Ql p) (θ g : Ol p))⁻¹ • ((gen Z g).val *ᵥ v) := by
        rw [hZg, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h2]
      exact V.smul_mem _ (hV g hg v hv)
    refine LinearFormVanishing.stab hA k eZ V fun σ hσ v hv => ?_
    refine StableSubspaceSpecialLinear.main_gen M θ Y hY hJ (fun R _ y => SymPowerTensorScalars.symPowerProductMatrix k eZ y) ?_ V hV' σ hσ v hv
    intro R _ f y
    ext u w
    simp only [Matrix.map_apply, SymPowerTensorScalars.symPowerProductMatrix, map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← hmap R f, Matrix.map_apply]
  · intro t m S hS _ V hV
    have hV' : ∀ g ∈ Gal M, ∀ v ∈ V, symMat m (gen (Y t) g).val *ᵥ v ∈ V := by
      intro g hg v hv
      have : symMat m (gen (Y t) g).val = (gen S g).val := by
        rw [hgY, hgY, ← hmap (Ol p) (algebraMap (Ol p) (Ql p)), hS g hg]
      rw [this]
      exact hV g hg v hv
    refine LinearFormVanishing.stab hA (s := 1) (fun _ => m) (Equiv.funUnique (Fin 1) (Fin (m + 1))).symm V
      fun y hy v hv => ?_
    have h1 : SymPowerTensorScalars.symPowerProductMatrix (fun _ => m) (Equiv.funUnique (Fin 1) (Fin (m + 1))).symm y = symMat m (y 0) := by
      ext u w
      simp [SymPowerTensorScalars.symPowerProductMatrix]
    rw [h1]
    have := StableSubspaceSpecialLinear.main_gen M θ Y hY hJ (fun R _ z => symMat m (z t)) (by intro R _ f z; exact hmap R f m (z t))
      V hV' (fun t' => if t' = t then y 0 else 1) (by
        intro t'
        split_ifs
        · exact hy 0
        · exact Matrix.det_one) v hv
    simpa using this

end ProductAutomorphyPolarization
end DeRhamReciprocity.F

end
end
section

noncomputable section
namespace DeRhamReciprocity.F

theorem blockProductAutomorphy_holds (hT : TensorProductProperties) (hS : SymX) (hA : SymmetricPowerBlockAlgebra) : BlockProductAutomorphy :=
  ProductAutomorphy.blockProductAutomorphy_of hT hS hA ProductAutomorphyPolarization.emptyProductEqCharacter_holds ProductAutomorphyPolarization.productSuccSplit_holds ProductAutomorphyPolarization.symProductIrreducibility_holds

theorem polarisedProduct_of_symPowerProperties (hA : SymmetricPowerBlockAlgebra) (hPS : ProductAutomorphyPolarization.PolSym) (hPI : ProductAutomorphyPolarization.PolInd) : SymmetricPairingBlocksInduction :=
  ProductAutomorphy.polarisedProduct_of_sym_of_induced hA ProductAutomorphyPolarization.emptyProductEqCharacter_holds ProductAutomorphyPolarization.productSuccSplit_holds hPS hPI

end DeRhamReciprocity.F

end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F
namespace SymPowerTranspose

def dB (F : Type) [CommRing F] (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.diagonal fun i => (k.choose i.val : F)

def SymmetricPowerTransposeRule {F : Type} [CommRing F] (k : ℕ) (x : Matrix (Fin 2) (Fin 2) F) : Prop :=
  symMat k xᵀ * dB F k = dB F k * (symMat k x)ᵀ

theorem symmetricPowerTransposeRule_transpose {F : Type} [CommRing F] (k : ℕ) {x : Matrix (Fin 2) (Fin 2) F} (h : SymmetricPowerTransposeRule k x) :
    SymmetricPowerTransposeRule k xᵀ := by
  unfold SymmetricPowerTransposeRule at *
  have := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, dB, Matrix.diagonal_transpose] at this ⊢
  exact this.symm

theorem symmetricPowerTransposeRule_mul {F : Type} [CommRing F] (k : ℕ)
    (hm : ∀ x y : Matrix (Fin 2) (Fin 2) F, symMat k (x * y) = symMat k x * symMat k y)
    {x y : Matrix (Fin 2) (Fin 2) F} (hx : SymmetricPowerTransposeRule k x) (hy : SymmetricPowerTransposeRule k y) : SymmetricPowerTransposeRule k (x * y) := by
  unfold SymmetricPowerTransposeRule at *
  rw [Matrix.transpose_mul, hm, hm, Matrix.transpose_mul]
  calc symMat k yᵀ * symMat k xᵀ * dB F k = symMat k yᵀ * (symMat k xᵀ * dB F k) := Matrix.mul_assoc _ _ _
    _ = symMat k yᵀ * dB F k * (symMat k x)ᵀ := by rw [hx, Matrix.mul_assoc]
    _ = _ := by rw [hy, Matrix.mul_assoc]

theorem sym_diag {F : Type} [CommRing F] (k : ℕ) (d : Fin 2 → F) :
    symMat k (Matrix.diagonal d) = Matrix.diagonal fun j : Fin (k + 1) => d 0 ^ (k - j.val) * d 1 ^ j.val := by
  ext i j
  simp only [symMat, Matrix.diagonal_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, map_zero, zero_mul, add_zero, zero_add,
    mul_pow, ← C_pow]
  rw [← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
  by_cases h : i = j
  · subst h; simp
  · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
    simp [h, this]

theorem symmetricPowerTransposeRule_diagonal {F : Type} [CommRing F] (k : ℕ) (d : Fin 2 → F) : SymmetricPowerTransposeRule k (Matrix.diagonal d) := by
  unfold SymmetricPowerTransposeRule
  rw [Matrix.diagonal_transpose, sym_diag, Matrix.diagonal_transpose, dB, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  ring

theorem coeff_lin_pow {F : Type} [CommRing F] (c : F) (n m : ℕ) :
    ((1 + C c * X) ^ n).coeff m = c ^ m * (n.choose m : F) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← C_pow, ← Polynomial.C_eq_natCast, coeff_mul_C, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hm
    simp only [Finset.mem_range, not_lt] at hm
    simp [Nat.choose_eq_zero_of_lt (by omega : n < m)]

theorem symMat_transvection_apply {F : Type} [CommRing F] (k : ℕ) (c : F) (i j : Fin (k + 1)) :
    symMat k (Matrix.transvection 0 1 c) i j = c ^ (j.val - i.val) * (j.val.choose i.val : F) := by
  simp [symMat, Matrix.transvection, ]
  rw [add_comm, coeff_X_add_C_pow]

theorem symMat_transvection_transpose_apply {F : Type} [CommRing F] (k : ℕ) (c : F) (i j : Fin (k + 1)) :
    symMat k (Matrix.transvection 0 1 c)ᵀ i j =
      if j ≤ i then c ^ (i.val - j.val) * ((k - j.val).choose (i.val - j.val) : F) else 0 := by
  simp [symMat, Matrix.transpose_apply, Matrix.transvection, ]
  rw [coeff_mul_X_pow', coeff_lin_pow]
  simp only [Fin.le_def]

theorem symmetricPowerTransposeRule_transvection {F : Type} [CommRing F] (k : ℕ) (c : F) : SymmetricPowerTransposeRule k (Matrix.transvection 0 1 c) := by
  unfold SymmetricPowerTransposeRule
  ext i j
  rw [dB, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, symMat_transvection_transpose_apply, symMat_transvection_apply]
  split_ifs with h
  · have h1 := Nat.choose_mul (n := k) (k := i.val) (s := j.val) h
    have h2 : (k.choose i.val : F) * (i.val.choose j.val : F) =
        (k.choose j.val : F) * ((k - j.val).choose (i.val - j.val) : F) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, h1]
    linear_combination (-c ^ (i.val - j.val)) * h2
  · have hij : i.val < j.val := Fin.not_le.mp h
    simp [Nat.choose_eq_zero_of_lt hij]

theorem transvection_swap_eq_transpose {F : Type} [CommRing F] (c : F) :
    (Matrix.transvection 1 0 c : Matrix (Fin 2) (Fin 2) F) = (Matrix.transvection 0 1 c)ᵀ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.transvection]

theorem symmetricPowerTransposeRule_of_det_ne_zero {F : Type} [Field F] (k : ℕ)
    (hm : ∀ x y : Matrix (Fin 2) (Fin 2) F, symMat k (x * y) = symMat k x * symMat k y)
    (x : Matrix (Fin 2) (Fin 2) F) (hx : x.det ≠ 0) : SymmetricPowerTransposeRule k x := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (SymmetricPowerTransposeRule k) x hx (fun d _ => symmetricPowerTransposeRule_diagonal k d)
    (fun t => ?_) (fun A B _ _ hA hB => symmetricPowerTransposeRule_mul k hm hA hB)
  obtain ⟨i, j, hij, c⟩ := t
  simp only [Matrix.TransvectionStruct.toMatrix]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact symmetricPowerTransposeRule_transvection k c
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
    rw [transvection_swap_eq_transpose]
    exact symmetricPowerTransposeRule_transpose k (symmetricPowerTransposeRule_transvection k c)
  · exact absurd rfl hij

end SymPowerTranspose
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.F
namespace SymPowerBilinearForm
open SymPowerTranspose

def dI (F : Type) [Field F] (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.diagonal fun i => ((k.choose i.val : F))⁻¹

theorem choose_ne {F : Type} [Field F] [CharZero F] (k : ℕ) (i : Fin (k + 1)) : (k.choose i.val : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne'

theorem diagonalInv_mul_diagonal {F : Type} [Field F] [CharZero F] (k : ℕ) : dI F k * dB F k = 1 := by
  rw [dI, dB, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact inv_mul_cancel₀ (choose_ne k i)

theorem diagonal_mul_diagonalInv {F : Type} [Field F] [CharZero F] (k : ℕ) : dB F k * dI F k = 1 := by
  rw [dI, dB, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (choose_ne k i)

theorem transpose_dI {F : Type} [Field F] (k : ℕ) : (dI F k)ᵀ = dI F k := Matrix.diagonal_transpose _

theorem det_ne {F : Type} [Field F] {m : ℕ} {A B : Matrix (Fin m) (Fin m) F} (h : A * B = 1) : A.det ≠ 0 := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this

theorem symOne {F : Type} [CommRing F] (k : ℕ) : symMat k (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i j
  simp [symMat, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

variable {p : ℕ} [Fact p.Prime]

theorem symMulQ (hA : SymmetricPowerBlockAlgebra) (k : ℕ) (x y : Matrix (Fin 2) (Fin 2) (Ql p)) :
    symMat k (x * y) = symMat k x * symMat k y := by
  have h := (hA (Ql p) 1 (k + 1) (fun _ => k) (Equiv.funUnique (Fin 1) (Fin (k + 1))).symm).1
    (fun _ => x) (fun _ => y)
  ext u v
  have := congrFun (congrFun h u) v
  simp at this
  exact this

theorem symScal (hA : SymmetricPowerBlockAlgebra) (k : ℕ) (a : Ql p) (x : Matrix (Fin 2) (Fin 2) (Ql p)) :
    symMat k (a • x) = a ^ k • symMat k x := by
  have : a • x = (a • (1 : Matrix (Fin 2) (Fin 2) (Ql p))) * x := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [this, symMulQ hA, SymPowerTensorScalars.symMat_scal, Matrix.smul_mul, Matrix.one_mul]

theorem symGen (hA : SymmetricPowerBlockAlgebra) {k : ℕ} {H : Subgroup G} {Y : Rep 2 (Ol p)} {S : Rep (k + 1) (Ol p)}
    (hS : IsSym k H Y S) {g : G} (hg : g ∈ H) : (gen S g).val = symMat k (gen Y g).val := by
  show (S g).val.map _ = symMat k ((Y g).val.map _)
  rw [hS g hg]
  exact (hA (Ql p) 0 1 Fin.elim0 (Equiv.ofUnique _ _)).2.2.2.2.2 (Ol p) _ k _

end SymPowerBilinearForm
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.F
namespace SymPowerPolarization
open SymPowerTranspose SymPowerBilinearForm ProductAutomorphyPolarization

theorem trQ (hA : SymmetricPowerBlockAlgebra) {p : ℕ} [Fact p.Prime] (k : ℕ) (x : Matrix (Fin 2) (Fin 2) (Ql p)) (hx : x.det ≠ 0) :
    (symMat k x)ᵀ = dI (Ql p) k * symMat k xᵀ * dB (Ql p) k := by
  have h := symmetricPowerTransposeRule_of_det_ne_zero k (symMulQ hA k) x hx
  unfold SymmetricPowerTransposeRule at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, diagonalInv_mul_diagonal, Matrix.one_mul]

theorem polSym : PolSym := by
  intro hA p k _ M w Y S hN hY hS c hc
  obtain ⟨J, hJs, hJd, hJ⟩ := hY c hc
  have hm := symMulQ hA k (p := p)
  refine ⟨dI (Ql p) k * symMat k J, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, trQ hA k J hJd, hJs.eq, transpose_dI, Matrix.mul_assoc, diagonal_mul_diagonalInv, Matrix.mul_one]
  · have h1 : symMat k J * symMat k J⁻¹ = 1 := by
      rw [← hm, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.2 hJd), symOne]
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_ne (diagonalInv_mul_diagonal k)) (det_ne h1)
  · intro g hg
    have hcg : c * g * c ∈ Gal M := hN c hc g hg
    have h1 : eps p g ^ w • ((gen Y g).valᵀ * J * (gen Y (c * g * c)).val) = J := by
      convert hJ g hg using 2
      push_cast; ring_nf
    have hy : (gen Y g).val.det ≠ 0 := det_ne (gen Y g).mul_inv
    have key : eps p g ^ ((k : ℤ) * w) • symMat k ((gen Y g).valᵀ * J * (gen Y (c * g * c)).val) = symMat k J := by
      conv_rhs => rw [← h1]
      rw [symScal hA]
      congr 1
      rw [mul_comm, zpow_mul, zpow_natCast]
    convert_to eps p g ^ ((k : ℤ) * w) • ((symMat k (gen Y g).val)ᵀ * (dI (Ql p) k * symMat k J) *
        symMat k (gen Y (c * g * c)).val) = _
    · rw [symGen hA hS hg, symGen hA hS hcg]
      congr 2
      push_cast; ring_nf
    have e : dI (Ql p) k * symMat k (gen Y g).valᵀ * dB (Ql p) k * (dI (Ql p) k * symMat k J) *
        symMat k (gen Y (c * g * c)).val =
        dI (Ql p) k * symMat k ((gen Y g).valᵀ * J * (gen Y (c * g * c)).val) := by
      rw [hm, hm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (dB (Ql p) k) (dI (Ql p) k), diagonal_mul_diagonalInv, Matrix.one_mul]
    rw [trQ hA k _ hy, e, ← Matrix.mul_smul, key]

end SymPowerPolarization
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedBlockHom
open BlockPermutationMatrix InducedCosetCombinatorics

variable {p : ℕ} [Fact p.Prime] {D N : ℕ} {I : Type} [Fintype I] {L M : Fld} {σ : I → _root_.CharactersWithLocalConditions.G} {c : _root_.CharactersWithLocalConditions.G}
  {eB : Fin N ≃ I × Fin D} {Z : _root_.AutomorphyLiftingStatement.Rep D (Ol p)} {B : _root_.AutomorphyLiftingStatement.Rep N (Ol p)}

theorem blkB (hC : _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.Ctx (Gal L) (Gal M) σ c) (hI : IsInducedInBasis L M σ eB Z B) {g : _root_.CharactersWithLocalConditions.G} (hg : g ∈ Gal L) :
    (_root_.AutomorphyLiftingStatement.gen B g).val.submatrix eB.symm eB.symm =
      _root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ g⁻¹) (fun j => (_root_.AutomorphyLiftingStatement.gen Z ((σ j)⁻¹ * g * σ (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ g⁻¹ j))).val) := by
  ext ⟨j, a⟩ ⟨i, b⟩
  simp only [Matrix.submatrix_apply, _root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk]
  show algebraMap (Ol p) (Ql p) ((B g).val (eB.symm (j, a)) (eB.symm (i, b))) = _
  rw [hI g hg]
  simp only [Equiv.apply_symm_apply]
  by_cases hm : (σ j)⁻¹ * g * σ i ∈ Gal M
  · have hi : _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ g⁻¹ j = i := by
      apply act_eq hC ((Gal L).inv_mem hg)
      have := (Gal M).inv_mem hm
      simpa [mul_assoc] using this
    rw [if_pos hm, if_pos hi.symm, hi]
    rfl
  · have hi : i ≠ _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ g⁻¹ j := by
      intro e
      apply hm
      have := (Gal M).inv_mem (act_spec hC ((Gal L).inv_mem hg) j)
      rw [← e] at this
      simpa [mul_assoc] using this
    rw [if_neg hm, if_neg hi, map_zero]

theorem act_fix (hC : _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.Ctx (Gal L) (Gal M) σ c) {y : _root_.CharactersWithLocalConditions.G} (hy : y ∈ Gal M) {i0 : I} (h0 : σ i0 ∈ Gal M) :
    _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ y i0 = i0 :=
  act_eq hC (hC.le hy) ((Gal M).mul_mem ((Gal M).mul_mem ((Gal M).inv_mem h0) hy) h0)

theorem zHom (hC : _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.Ctx (Gal L) (Gal M) σ c) (hI : IsInducedInBasis L M σ eB Z B) (hB : IsHom (Gal L) B) {h h' : _root_.CharactersWithLocalConditions.G}
    (hh : h ∈ Gal M) (hh' : h' ∈ Gal M) : (_root_.AutomorphyLiftingStatement.gen Z (h * h')).val = (_root_.AutomorphyLiftingStatement.gen Z h).val * (_root_.AutomorphyLiftingStatement.gen Z h').val := by
  obtain ⟨i0, hi0, -⟩ := hC.uniq 1 (Gal L).one_mem
  have h0 : σ i0 ∈ Gal M := by simpa using (Gal M).inv_mem hi0
  have hg : σ i0 * h * (σ i0)⁻¹ ∈ Gal M := (Gal M).mul_mem ((Gal M).mul_mem h0 hh) ((Gal M).inv_mem h0)
  have hg' : σ i0 * h' * (σ i0)⁻¹ ∈ Gal M := (Gal M).mul_mem ((Gal M).mul_mem h0 hh') ((Gal M).inv_mem h0)
  have hgg := (Gal M).mul_mem hg hg'
  have hmul : (_root_.AutomorphyLiftingStatement.gen B (σ i0 * h * (σ i0)⁻¹ * (σ i0 * h' * (σ i0)⁻¹))).val =
      (_root_.AutomorphyLiftingStatement.gen B (σ i0 * h * (σ i0)⁻¹)).val * (_root_.AutomorphyLiftingStatement.gen B (σ i0 * h' * (σ i0)⁻¹)).val := by
    show _root_.Matrix.map _ _ = _root_.Matrix.map _ _ * _root_.Matrix.map _ _
    rw [hB _ (hC.le hg) _ (hC.le hg'), Units.val_mul, Matrix.map_mul]
  have a1 := act_fix hC ((Gal M).inv_mem hgg) h0
  have a2 := act_fix hC ((Gal M).inv_mem hg) h0
  have a3 := act_fix hC ((Gal M).inv_mem hg') h0
  ext a b
  have e := congrFun (congrFun (congrArg (fun A : Matrix (Fin N) (Fin N) (Ql p) => A.submatrix eB.symm eB.symm)
    hmul) (i0, a)) (i0, b)
  rw [← Matrix.submatrix_mul_equiv _ _ _ eB.symm, _root_.DeRhamReciprocity.F.InducedBlockHom.blkB hC hI (hC.le hgg), _root_.DeRhamReciprocity.F.InducedBlockHom.blkB hC hI (hC.le hg),
    _root_.DeRhamReciprocity.F.InducedBlockHom.blkB hC hI (hC.le hg'), _root_.DeRhamReciprocity.F.BlockPermutationMatrix.blk_mul] at e
  simp only [_root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk, Function.comp_apply, a1, a2, a3, if_true] at e
  have q1 : (σ i0)⁻¹ * (σ i0 * h * (σ i0)⁻¹ * (σ i0 * h' * (σ i0)⁻¹)) * σ i0 = h * h' := by group
  have q2 : (σ i0)⁻¹ * (σ i0 * h * (σ i0)⁻¹) * σ i0 = h := by group
  have q3 : (σ i0)⁻¹ * (σ i0 * h' * (σ i0)⁻¹) * σ i0 = h' := by group
  rw [q1, q2, q3] at e
  exact e

theorem zOne (hC : _root_.DeRhamReciprocity.F.InducedCosetCombinatorics.Ctx (Gal L) (Gal M) σ c) (hI : IsInducedInBasis L M σ eB Z B) (hB : IsHom (Gal L) B) :
    (_root_.AutomorphyLiftingStatement.gen Z 1).val = 1 := by
  have u : _root_.AutomorphyLiftingStatement.gen Z 1 = _root_.AutomorphyLiftingStatement.gen Z 1 * _root_.AutomorphyLiftingStatement.gen Z 1 := by
    apply _root_.Units.ext
    rw [Units.val_mul, ← zHom hC hI hB (Gal M).one_mem (Gal M).one_mem, one_mul]
  have := mul_left_cancel (a := _root_.AutomorphyLiftingStatement.gen Z 1) (u.symm.trans (mul_one _).symm)
  rw [this]
  rfl

end InducedBlockHom
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedCosetScalars
open BlockPermutationMatrix InducedCosetCombinatorics InducedBlockHom PolarisedDeformation

variable {p : ℕ} [Fact p.Prime] {D N : ℕ} {I : Type} [Fintype I] {L M : Fld} {σ : I → G} {c : G}
  {eB : Fin N ≃ I × Fin D} {Z : Rep D (Ol p)} {B : Rep N (Ol p)}

theorem cc_of (hc : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  apply AlgEquiv.ext
  intro x
  apply φ.injective
  rw [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, hφ, Complex.conj_conj]

theorem cosetData_of_galOver (hL : Fd L) (hLM : GalOver L M) (hKM : GalOver (kp L) M) (hR : IsCosetRepresentativeSystem L M σ) (hc : AutomorphicRepresentationsGL.IsCx c) :
    Ctx (Gal L) (Gal M) σ c := by
  have hcc := cc_of hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have hK : c ∈ Gal (kp L) := InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.conj_mem_gal_realSubfield hc L
  refine { le := Gal_anti hLM.1, mem := hR.1, uniq := hR.2, cc := hcc, cL := fun g hg => ?_, cM := fun h hh => ?_ }
  · have := InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.normCM hL.1 hK hg
    rwa [hci] at this
  · have := hKM.2 c hK h hh
    rwa [hci] at this

theorem eps_one' : eps p 1 = 1 := by
  have h : (1 : G).toRingEquiv = 1 := rfl
  simp only [eps, h, map_one, Units.val_one, PadicInt.coe_one]

theorem eps_inv' (g : G) : eps p g⁻¹ = (eps p g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.epsMul, mul_inv_cancel, eps_one']

theorem eps_ne (g : G) : eps p g ≠ 0 := by
  intro h
  have := InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.epsMul p g g⁻¹
  rw [mul_inv_cancel, eps_one', h, zero_mul] at this
  exact one_ne_zero this

theorem cyclotomicChar_inv_mul_conj (hC : Ctx (Gal L) (Gal M) σ c) (a b : G) : eps p (a⁻¹ * (c * b * c)) = (eps p a)⁻¹ * eps p b := by
  have hc2 : eps p c * eps p c = 1 := by rw [← InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.epsMul, hC.cc, eps_one']
  simp only [InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.epsMul, eps_inv']
  linear_combination ((eps p a)⁻¹ * eps p b) * hc2

theorem generalLinear_val_det_ne_zero {m : ℕ} (u : GL (Fin m) (Ql p)) : u.val.det ≠ 0 := by
  have := congrArg Matrix.det u.mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this

theorem zpow_neg_mul_inv_zpow_inv (x y : Ql p) (hx : x ≠ 0) (hy : y ≠ 0) (e : ℤ) :
    y ^ (-e) * (((x⁻¹ * y)⁻¹) ^ e)⁻¹ = x ^ (-e) := by
  rw [inv_zpow, inv_inv, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
  have := zpow_ne_zero e hy
  field_simp

theorem zpow_mul_zpow_neg_eq_mul_zpow (x y z : Ql p) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (e : ℤ) :
    y ^ e * x ^ (-e) = z ^ (-e) * (x⁻¹ * y * z) ^ e := by
  rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
  have := zpow_ne_zero e hx
  have := zpow_ne_zero e hz
  field_simp

end InducedCosetScalars
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedPairingBlocks
open BlockPermutationMatrix InducedCosetCombinatorics InducedBlockHom InducedCosetScalars PolarisedDeformation

variable {p : ℕ} [Fact p.Prime] {D N : ℕ} {I : Type} [Fintype I] {L M : Fld} {σ : I → G} {c : G}
  {eB : Fin N ≃ I × Fin D} {Z : Rep D (Ol p)} {B : Rep N (Ol p)} {e : ℤ} {J : Matrix (Fin D) (Fin D) (Ql p)}

def mm (M : Fld) (σ : I → G) (c : G) (i : I) : G := (σ (InducedCosetCombinatorics.tau (Gal M) σ c i))⁻¹ * (c * σ i * c)

def Kb (p : ℕ) [Fact p.Prime] (M : Fld) (σ : I → G) (c : G) (e : ℤ) (J : Matrix (Fin D) (Fin D) (Ql p))
    (Z : Rep D (Ol p)) (i : I) : Matrix (Fin D) (Fin D) (Ql p) :=
  eps p (σ i) ^ (-e) • (J * (gen Z (mm M σ c i)⁻¹).val)

theorem matAlg (Zh Jm Zmji Zmj Zc Zmi : Matrix (Fin D) (Fin D) (Ql p)) (a : Ql p) (h : Zmji * Zmj = 1) :
    Zhᵀ * (a • (Jm * Zmji)) * (Zmj * Zc * Zmi) = a • (Zhᵀ * Jm * Zc * Zmi) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Zmji Zmj, h, Matrix.one_mul]

theorem transpose_formBlock (hC : Ctx (Gal L) (Gal M) σ c) (hI : IsInducedInBasis L M σ eB Z B) (hB : IsHom (Gal L) B) (hJs : J.IsSymm)
    (hpair : ∀ h ∈ Gal M, eps p h ^ e • ((gen Z h).valᵀ * J * (gen Z (c * h * c)).val) = J) (i : I) :
    (Kb p M σ c e J Z i)ᵀ = Kb p M σ c e J Z (InducedCosetCombinatorics.tau (Gal M) σ c i) := by
  have hm : mm M σ c i ∈ Gal M := tau_spec hC i
  have hmi := (Gal M).inv_mem hm
  have hmt : (mm M σ c (InducedCosetCombinatorics.tau (Gal M) σ c i))⁻¹ ∈ Gal M := (Gal M).inv_mem (tau_spec hC _)
  have g1 : c * (mm M σ c i)⁻¹ * c * (mm M σ c (InducedCosetCombinatorics.tau (Gal M) σ c i))⁻¹ = 1 := by
    unfold mm
    rw [tau_tau hC]
    simp only [mul_inv_rev, inv_inv, mul_assoc, c_inv hC, c_cancel hC, mul_inv_cancel_left, inv_mul_cancel_left,
      mul_inv_cancel, inv_mul_cancel]
  have z1 : (gen Z (c * (mm M σ c i)⁻¹ * c)).val * (gen Z (mm M σ c (InducedCosetCombinatorics.tau (Gal M) σ c i))⁻¹).val = 1 := by
    rw [← zHom hC hI hB (hC.cM _ hmi) hmt, g1, zOne hC hI hB]
  have hQ : (gen Z (mm M σ c i)⁻¹).valᵀ * J * (gen Z (c * (mm M σ c i)⁻¹ * c)).val =
      (eps p (mm M σ c i)⁻¹ ^ e)⁻¹ • J := by
    conv_rhs => rw [← hpair _ hmi]
    rw [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (InducedCosetScalars.eps_ne _)), one_smul]
  have h2 : (gen Z (mm M σ c i)⁻¹).valᵀ * J =
      ((eps p (mm M σ c i)⁻¹ ^ e)⁻¹ • J) * (gen Z (mm M σ c (InducedCosetCombinatorics.tau (Gal M) σ c i))⁻¹).val := by
    rw [← hQ, Matrix.mul_assoc ((gen Z (mm M σ c i)⁻¹).valᵀ * J), z1, Matrix.mul_one]
  unfold Kb
  rw [Matrix.transpose_smul, Matrix.transpose_mul, hJs.eq, h2, Matrix.smul_mul, smul_smul]
  congr 1
  rw [eps_inv', mm, cyclotomicChar_inv_mul_conj hC]
  exact zpow_neg_mul_inv_zpow_inv _ _ (InducedCosetScalars.eps_ne _) (InducedCosetScalars.eps_ne _) e

theorem blockId (hC : Ctx (Gal L) (Gal M) σ c) (hI : IsInducedInBasis L M σ eB Z B) (hB : IsHom (Gal L) B)
    (hpair : ∀ h ∈ Gal M, eps p h ^ e • ((gen Z h).valᵀ * J * (gen Z (c * h * c)).val) = J)
    {g : G} (hg : g ∈ Gal L) (i : I) :
    eps p g ^ e • ((gen Z ((σ (act (Gal M) σ g i))⁻¹ * g * σ i)).valᵀ * Kb p M σ c e J Z (act (Gal M) σ g i) *
      (gen Z ((σ (InducedCosetCombinatorics.tau (Gal M) σ c (act (Gal M) σ g i)))⁻¹ * (c * g * c) * σ (InducedCosetCombinatorics.tau (Gal M) σ c i))).val) =
      Kb p M σ c e J Z i := by
  have hh := act_spec hC hg i
  have hmj := tau_spec hC (act (Gal M) σ g i)
  have hmi := tau_spec hC i
  have hP := hpair _ hh
  have hs : eps p g ^ e * eps p (σ (act (Gal M) σ g i)) ^ (-e) =
      eps p (σ i) ^ (-e) * eps p ((σ (act (Gal M) σ g i))⁻¹ * g * σ i) ^ e := by
    rw [InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.epsMul, InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.epsMul, eps_inv']
    exact zpow_mul_zpow_neg_eq_mul_zpow _ _ _ (InducedCosetScalars.eps_ne _) (InducedCosetScalars.eps_ne _) (InducedCosetScalars.eps_ne _) e
  rw [word hC _ _ (σ (act (Gal M) σ g i)) (σ i) g,
    zHom hC hI hB ((Gal M).mul_mem hmj (hC.cM _ hh)) ((Gal M).inv_mem hmi), zHom hC hI hB hmj (hC.cM _ hh)]
  have hinv := zHom hC hI hB ((Gal M).inv_mem hmj) hmj
  rw [inv_mul_cancel, zOne hC hI hB] at hinv
  unfold Kb
  simp only [mm] at hinv ⊢
  rw [matAlg _ _ _ _ _ _ _ hinv.symm, smul_smul, hs, ← smul_smul, ← Matrix.smul_mul, hP]

end InducedPairingBlocks
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedPolarization
open BlockPermutationMatrix InducedCosetCombinatorics InducedBlockHom InducedCosetScalars InducedPairingBlocks PolarisedDeformation ProductAutomorphyPolarization

theorem polInd : PolInd := by
  intro p D N _ L M I _ σ eB Z B e hL hM hLM hKM hR hI hB hZ c hc
  obtain ⟨J, hJs, hJd, hJ⟩ := hZ c hc
  have hC := cosetData_of_galOver hL hLM hKM hR hc
  have hBh : IsHom (Gal L) B := hB.1
  have hpair : ∀ h ∈ Gal M, _root_.AutomorphyLiftingStatement.eps p h ^ e • ((_root_.AutomorphyLiftingStatement.gen Z h).valᵀ * J * (_root_.AutomorphyLiftingStatement.gen Z (c * h * c)).val) = J := fun h hh => by
    convert hJ h hh using 2
    ring_nf
  have hK : ∀ i, (_root_.DeRhamReciprocity.F.InducedPairingBlocks.Kb p M σ c e J Z i).det ≠ 0 := fun i => by
    unfold _root_.DeRhamReciprocity.F.InducedPairingBlocks.Kb
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ (_root_.DeRhamReciprocity.F.InducedCosetScalars.eps_ne _))) (mul_ne_zero hJd (generalLinear_val_det_ne_zero _))
  have rB : ∀ y ∈ Gal L, (_root_.AutomorphyLiftingStatement.gen B y).val = (_root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ y⁻¹)
      (fun j => (_root_.AutomorphyLiftingStatement.gen Z ((σ j)⁻¹ * y * σ (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.act (Gal M) σ y⁻¹ j))).val)).submatrix eB eB := fun y hy => by
    rw [← _root_.DeRhamReciprocity.F.InducedBlockHom.blkB hC hI hy]
    ext s t
    simp
  have sm : ∀ (r : Ql p) (A : Matrix (I × Fin D) (I × Fin D) (Ql p)),
      r • A.submatrix eB eB = (r • A).submatrix eB eB := fun r A => rfl
  refine ⟨(_root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.tau (Gal M) σ c) (_root_.DeRhamReciprocity.F.InducedPairingBlocks.Kb p M σ c e J Z)).submatrix eB eB, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_submatrix, blk_tr _ _ (tau_tau hC) (tau_tau hC)]
    congr 1
    apply blk_congr (fun _ => rfl)
    intro j
    rw [transpose_formBlock hC hI hBh hJs hpair, tau_tau hC]
  · rw [Matrix.det_submatrix_equiv_self]
    have h1 : _root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.tau (Gal M) σ c) (_root_.DeRhamReciprocity.F.InducedPairingBlocks.Kb p M σ c e J Z) *
        _root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.tau (Gal M) σ c) (fun j => (_root_.DeRhamReciprocity.F.InducedPairingBlocks.Kb p M σ c e J Z (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.tau (Gal M) σ c j))⁻¹) = 1 := by
      rw [_root_.DeRhamReciprocity.F.BlockPermutationMatrix.blk_mul, ← _root_.DeRhamReciprocity.F.BlockPermutationMatrix.blk_one]
      apply blk_congr (fun i => tau_tau hC i)
      intro i
      beta_reduce
      rw [tau_tau hC]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hK i))
    have := congrArg _root_.Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  · intro g hg
    have hx : c * g * c ∈ Gal L := hC.cL g hg
    convert_to _root_.AutomorphyLiftingStatement.eps p g ^ e • ((_root_.AutomorphyLiftingStatement.gen B g).valᵀ *
      (_root_.DeRhamReciprocity.F.BlockPermutationMatrix.Blk (_root_.DeRhamReciprocity.F.InducedCosetCombinatorics.tau (Gal M) σ c) (_root_.DeRhamReciprocity.F.InducedPairingBlocks.Kb p M σ c e J Z)).submatrix eB eB * (_root_.AutomorphyLiftingStatement.gen B (c * g * c)).val) = _ using 2
    · ring_nf
    rw [rB g hg, rB _ hx, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, sm]
    congr 1
    rw [blk_tr _ _ (act_inv hC hg) (act_inv' hC hg), _root_.DeRhamReciprocity.F.BlockPermutationMatrix.blk_mul, _root_.DeRhamReciprocity.F.BlockPermutationMatrix.blk_mul, _root_.DeRhamReciprocity.F.BlockPermutationMatrix.blk_smul]
    apply blk_congr
    · intro i
      exact tau_act hC hg i
    · intro i
      beta_reduce
      try simp only [Function.comp_apply]
      rw [act_inv' hC hg, tau_act hC hg]
      exact blockId hC hI hBh hpair hg i

end InducedPolarization
end DeRhamReciprocity.F
end
end
section

namespace DeRhamReciprocity.F.ProductAutomorphyPolarization

theorem polSym_holds : PolSym := SymPowerPolarization.polSym

theorem polInd_holds : PolInd := InducedPolarization.polInd

end DeRhamReciprocity.F.ProductAutomorphyPolarization

end
