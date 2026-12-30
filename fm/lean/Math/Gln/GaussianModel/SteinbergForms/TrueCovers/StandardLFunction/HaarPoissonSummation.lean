import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.SummationFormula

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Function
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid)
open RamanujanBound.Change (detPos)

class Rank where
  m : ℕ
  F : Type
  [field : Field F]
  [numberField : NumberField F]

export Rank (m F)
export RamanujanBound.Cusp (global)

variable [Rank]

instance instFieldF : Field F := Rank.field
instance : NumberField F := Rank.numberField

abbrev n : ℕ := m + 1
abbrev AdelicMatrices := Matrix (Fin n) (Fin n) (Adele F)
abbrev AdelicMatrixIndex := Fin n × Fin n

def coords : AdelicMatrices ≃L[Adele F] AdelicMatrixIndex → Adele F where
  toFun x p := x p.1 p.2
  invFun y := .of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_id.matrix_elem ..
  continuous_invFun := continuous_matrix fun _ _ => continuous_apply _

theorem coords_apply (x p) : coords x p = x p.1 p.2 := rfl
@[simp] theorem coords_symm (y i j) : coords.symm y i j = y (i, j) := rfl

scoped instance (priority := high) : MeasurableSpace AdelicMatrices := borel _
scoped instance (priority := high) : BorelSpace AdelicMatrices := ⟨rfl⟩
scoped instance : MeasureSpace AdelicMatrices := ⟨volume.map coords.symm⟩
scoped instance : (volume : Measure AdelicMatrices).IsAddHaarMeasure :=
  have : (volume : Measure (AdelicMatrixIndex → Adele F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele F))
  coords.symm.isAddHaarMeasure_map volume
scoped instance unitsVolume : MeasureSpace AdelicMatricesˣ := ⟨Measure.haar⟩
scoped instance : (volume : Measure AdelicMatricesˣ).IsHaarMeasure := inferInstanceAs (Measure.haar (G := AdelicMatricesˣ)).IsHaarMeasure
scoped instance : (volume : Measure AdelicMatricesˣ).IsMulRightInvariant := inferInstanceAs (Measure.haar (G := AdelicMatricesˣ)).IsMulRightInvariant
scoped instance : (volume : Measure AdelicMatricesˣ).IsInvInvariant := SteinbergRankThree.Haar.isInvInvariant _

theorem integral_coords (f : AdelicMatrices → ℂ) : ∫ x, f x = ∫ y, f (coords.symm y) := coords.symm.toHomeomorph.measurableEmbedding.integral_map f

abbrev det : AdelicMatricesˣ →* Idele F := Matrix.GeneralLinearGroup.det

theorem val_det (g) : (det g).1 = g.1.det := rfl
theorem continuous_det : Continuous det := Matrix.GeneralLinearGroup.continuous_det
theorem det_global (δ) : det (global δ) = diag δ.det := Units.ext (RingHom.map_det ..).symm

def size : AdelicMatricesˣ →* ℝ := inorm.comp det

theorem size_pos (g) : 0 < size g := inorm_pos _
theorem size_eq (g) : size g = Real.exp (-detPos g) := inorm_eq_exp _
@[fun_prop] theorem continuous_size : Continuous size := continuous_inorm.comp continuous_det
@[simp] theorem size_global (δ) : size (global δ) = 1 := by simp [size_eq]

open scoped RamanujanBound.Change.Constant in
theorem integral_mul (x y : AdelicMatricesˣ) (f : AdelicMatrices → ℂ) : ∫ a, f (x * a * y) = ((size (x * y) : ℂ) ^ n)⁻¹ * ∫ a, f a := by
  rw [integral_coords, integral_coords]
  refine (RamanujanBound.Change.Constant.integral_levi (x, y⁻¹) (f <| coords.symm ·)).trans ?_
  have : detPos y⁻¹ = -detPos y := by simp [detPos]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.real_smul, size_eq, ← Real.exp_nat_mul, ← Real.exp_neg, RamanujanBound.Change.Constant.rho, this, RamanujanBound.Change.detPos_mul]
  congr 3; ring

theorem integral_eq_zero {u : AdelicMatricesˣ → ℂ} (i : Integrable u) (h : ∀ g, HasSum (fun δ => u (global δ * g)) 0) : ∫ g, u g = 0 :=
  (RamanujanBound.Change.integral_vol_tsum i).symm.trans (integral_eq_zero_of_ae (.of_forall fun g => (h g).tsum_eq))

variable {Φ : AdelicMatrices → ℂ}

def transform (Φ : AdelicMatrices → ℂ) (ξ : AdelicMatrices) : ℂ := ∫ x, Φ x * psi (x * ξ).trace

def IsRapid (Φ : AdelicMatrices → ℂ) : Prop := Rapid fun y => Φ (coords.symm y)

def IsBruhat (Φ : AdelicMatrices → ℂ) : Prop := Automorphic.Tate.Bruhat fun y => Φ (coords.symm y)

theorem IsBruhat.rapid (h : IsBruhat Φ) : IsRapid Φ := h.toRapid

def pairing : AdelicMatrices ≃ₗ[Adele F] AdelicMatrixIndex → Adele F := Matrix.transposeLinearEquiv _ _ _ _ ≪≫ₗ coords.toLinearEquiv ≪≫ₗ .neg _

theorem pairing_apply (ξ p) : pairing ξ p = -ξ p.2 p.1 := rfl

theorem rapid_comp {Ψ : (AdelicMatrixIndex → Adele F) → ℂ} (r : Rapid Ψ) (e : (AdelicMatrixIndex → Adele F) ≃ₗ[Adele F] AdelicMatrixIndex → Adele F) : Rapid fun y => Ψ (e y) :=
  r.comp e.toLinearMap.continuous_on_pi e.symm.toLinearMap.toMatrix'.transpose fun y => by simp [Matrix.vecMul_transpose]

theorem transform_eq (Φ : AdelicMatrices → ℂ) (ξ) : Automorphic.Tate.transform (fun y => Φ (coords.symm y)) (pairing ξ) = transform Φ ξ := by
  rw [transform, integral_coords]
  refine integral_congr_ae (.of_forall fun y => congrArg (fun a => _ * (psi a : ℂ)) ?_)
  simp [dotProduct, pairing_apply, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]

theorem transform_mul (Φ : AdelicMatrices → ℂ) (x y : AdelicMatricesˣ) (ξ) :
    transform (fun a : AdelicMatrices => Φ (x * a * y)) ξ = ((size (x * y) : ℂ) ^ n)⁻¹ * transform Φ (y⁻¹.1 * ξ * x⁻¹.1) := by
  rw [transform, transform, ← integral_mul]
  refine integral_congr_ae (.of_forall fun a => congrArg (fun a => _ * (psi a : ℂ)) ((Matrix.trace_units_conj x _).symm.trans ?_))
  simp only [mul_assoc, Units.mul_inv_cancel_left]

theorem IsRapid.continuous (r : IsRapid Φ) : Continuous Φ := (Rapid.continuous r).comp coords.continuous

theorem IsRapid.mul (r : IsRapid Φ) (x y : AdelicMatricesˣ) : IsRapid fun a => Φ (x * a * y) := rapid_comp r <|
  coords.toLinearEquiv.symm ≪≫ₗ x.mulLeftLinearEquiv _ _ ≪≫ₗ y.mulRightLinearEquiv _ ≪≫ₗ coords.toLinearEquiv

theorem isBruhat_iff : IsBruhat Φ ↔ IsRapid Φ ∧ IsRapid (transform Φ) := by
  let P := coords.toLinearEquiv.symm ≪≫ₗ pairing
  refine ⟨fun b => ⟨b.rapid, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · simpa [IsRapid, P, transform_eq] using rapid_comp (Automorphic.Tate.Bruhat.dual b) P
  · simpa [P, ← transform_eq] using rapid_comp h.2 P.symm

theorem IsBruhat.mul (b : IsBruhat Φ) (x y : AdelicMatricesˣ) : IsBruhat fun a => Φ (x * a * y) :=
  isBruhat_iff.2 ⟨b.rapid.mul x y, by rw [funext (transform_mul Φ x y)]; exact Rapid.const_mul ((isBruhat_iff.1 b).2.mul y⁻¹ x⁻¹) _⟩

structure IsBalanced (Φ : AdelicMatrices → ℂ) : Prop where
  bruhat : IsBruhat Φ
  zero (x : AdelicMatrices) : x.det = 0 → Φ x = 0
  dual (x : AdelicMatrices) : x.det = 0 → transform Φ x = 0

theorem IsRapid.hasSum (r : IsRapid Φ) (z : ∀ x : AdelicMatrices, x.det = 0 → Φ x = 0) (x y : AdelicMatricesˣ) :
    HasSum (fun δ => Φ (x * global δ * y).1) (∑' d : AdelicMatrixIndex → F, Φ (x * coords.symm (algebraMap F _ ∘ d) * y)) := by
  refine (Injective.hasSum_iff (g := fun (δ : GL (Fin n) F) (p : AdelicMatrixIndex) => δ p.1 p.2) (fun a b e => Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
    fun d ne => z _ ?_).2 (Rapid.summable (r.mul x y)).hasSum
  have : (coords.symm (Automorphic.Tate.rat d)).det = 0 := ((algebraMap F (Adele F)).map_det (.of fun i j => d (i, j))).symm.trans <| by
    rw [not_not.1 fun k => ne ⟨.mkOfDetNeZero (.of fun i j => d (i, j)) k, rfl⟩, map_zero]
  simp only [Matrix.det_mul, this, mul_zero, zero_mul]

theorem IsBalanced.poisson (b : IsBalanced Φ) (x y : AdelicMatricesˣ) :
    HasSum (fun δ => Φ (x * global δ * y).1 - ((size (x * y) : ℂ) ^ n)⁻¹ * transform Φ (x * global δ * y)⁻¹.1) 0 := by
  convert (b.1.rapid.hasSum b.2 x y).sub (((Equiv.inv _).hasSum_iff.2 ((isBruhat_iff.1 b.1).2.hasSum b.3 y⁻¹ x⁻¹)).mul_left ((size (x * y) : ℂ) ^ n)⁻¹) using 1
  · simp only [comp_def, Equiv.inv_apply, map_inv, mul_inv_rev, mul_assoc]
  rw [eq_comm, sub_eq_zero, Automorphic.Tate.Bruhat.poisson (b.1.mul x y), ← tsum_mul_left,
    ← (Involutive.toPerm (fun (d : AdelicMatrixIndex → F) p => -d p.swap) fun d => by simp).tsum_eq]
  refine tsum_congr fun d => .trans ?_ ((transform_eq _ _).trans (transform_mul ..))
  exact congrArg _ (funext fun p => map_neg (algebraMap F _) _)

end SteinbergForms.Actual.Linear
