import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal

section Ring
variable {R R' : Type} [CommRing R] [CommRing R'] (a d : Rˣ) (x y : R)

def lowerGL : GL (Fin 2) R := ⟨!![1, 0; x, 1], !![1, 0; -x, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def weylGL : GL (Fin 2) R := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

@[simp] theorem coe_lowerGL : (lowerGL x).1 = !![1, 0; x, 1] := rfl
@[simp] theorem coe_weylGL : (weylGL (R := R)).1 = !![0, -1; 1, 0] := rfl
theorem lowerGL_add : lowerGL (x + y) = lowerGL x * lowerGL y := by ext : 1; simp
@[simp] theorem lowerGL_zero : lowerGL (0 : R) = 1 := Units.ext Matrix.one_fin_two.symm
@[simp] theorem map_lowerGL (f : R →+* R') : map f (lowerGL x) = lowerGL (f x) := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem map_weylGL (f : R →+* R') : map f weylGL = weylGL := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem det_lowerGL : (lowerGL x).det = 1 := by ext; simp
@[simp] theorem det_weylGL : (weylGL (R := R)).det = 1 := by ext; simp
@[simp] theorem det_diagonalGL : (diagonalGL a d).det = a * d := by ext; simp
theorem det_upper : (upperRightHom x).det = 1 := by ext; simp

@[fun_prop] theorem continuous_lowerGL [TopologicalSpace R] [IsTopologicalRing R] : Continuous (lowerGL (R := R)) :=
  have : Continuous fun x : R => !![1, 0; x, 1] := by fun_prop
  Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩

instance secondCountable_units {M : Type} [Monoid M] [TopologicalSpace M] [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  have := (MulOpposite.opHomeomorph (M := M)).symm.secondCountableTopology
  Units.isInducing_embedProduct.secondCountableTopology

instance secondCountable_matrix [TopologicalSpace R] [SecondCountableTopology R] : SecondCountableTopology (Matrix (Fin 2) (Fin 2) R) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → R))

instance locallyCompact_matrix [TopologicalSpace R] [LocallyCompactSpace R] : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → R))

end Ring

variable {F : Type} [Field F] [NumberField F] {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance (priority := high) instMeasurableSpaceGA : MeasurableSpace (GA F) := borel _
instance : BorelSpace (GA F) := ⟨rfl⟩
instance (priority := high) instMeasurableSpaceIdele : MeasurableSpace (Idele F) := borel _
instance instBorelSpaceIdele_gaussianModel : BorelSpace (Idele F) := ⟨rfl⟩
instance : LocallyCompactSpace (GA F) := inferInstance
instance : SecondCountableTopology (GA F) := inferInstance
instance instLocallyCompactSpaceIdele : LocallyCompactSpace (Idele F) := inferInstance
instance instSecondCountableTopologyIdele_gaussianModel : SecondCountableTopology (Idele F) := inferInstance
instance isAddHaar_plane : (volume : Measure (Fin 2 → Adele F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele F))

abbrev rationalToAdelicGL2 : GL (Fin 2) F →* GA F := map (algebraMap F (Adele F))

def vec (v : Fin 2 → F) (g : GA F) : Fin 2 → Adele F := (algebraMap F _ ∘ v) ᵥ* g.1

theorem vec_apply (v : Fin 2 → F) (g i) : vec v g i = algebraMap F _ (v 0) * g.1 0 i + algebraMap F _ (v 1) * g.1 1 i := by
  simp [vec, Matrix.vecMul, dotProduct]

@[simp] theorem vec_zero (g : GA F) : vec 0 g = 0 := by ext1; simp [vec_apply]
theorem vec_mul (v : Fin 2 → F) (g h) : vec v (g * h) = vec v g ᵥ* h.1 := (Matrix.vecMul_vecMul ..).symm
theorem vec_rationalToAdelicGL2_mul (v : Fin 2 → F) (γ g) : vec v (rationalToAdelicGL2 γ * g) = vec (v ᵥ* γ.1) g := by
  rw [vec_mul]; exact congrArg (· ᵥ* g.1) (funext fun i => (RingHom.map_vecMul ..).symm)

@[fun_prop] theorem continuous_vec (v : Fin 2 → F) : Continuous (vec v) := continuous_const.matrix_vecMul Units.continuous_val

def IsModular (H : GA F → α) : Prop := ∀ γ : GL (Fin 2) F, γ.det = 1 → ∀ g, H (rationalToAdelicGL2 γ * g) = H g

structure IsProjective (H : GA F → α) : Prop where
  left (γ : GL (Fin 2) F) (g) : H (rationalToAdelicGL2 γ * g) = H g
  central (z : Idele F) (g) : H (diagonalGL z z * g) = H g

def constTerm (H : GA F → E) (g : GA F) : E := ∫ x in domain F, H (upperRightHom x * g)

def lintegralConstantTerm (H : GA F → ℝ≥0∞) (g : GA F) : ℝ≥0∞ := ∫⁻ x in domain F, H (upperRightHom x * g)

end Automorphic
