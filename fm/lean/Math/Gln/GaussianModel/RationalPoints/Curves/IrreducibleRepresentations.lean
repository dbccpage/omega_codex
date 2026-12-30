import Gln.GaussianModel.RationalPoints.Statement.Theorems
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.CompleteReducibility

noncomputable section
namespace GaussianFoundations
open Zeros Points ComplexConjugate
open Complex (I)
variable {Z : Flow}

namespace Points.Irrep
variable (π : Irrep Z) {π' : Irrep Z}

abbrev unitaryFactor₂ : URep Z := .ofKer π.ρ π.unitary

theorem phase_eq : π.phase = π.unitaryFactor₂.hom := rfl
theorem char_eq (z) : π.unitaryFactor₂.char z = (π.phase z).trace := rfl
theorem matrix_eq (z) : π.matrix z = Complex.exp (π.t * Z.pos z * I) • π.unitaryFactor₂.hom z := rfl
theorem trace_matrix (z) : (π.matrix z).trace = Complex.exp (π.t * Z.pos z * I) * π.unitaryFactor₂.char z := Matrix.trace_smul ..

theorem irreducible_unitaryRep : π.unitaryFactor₂.Irreducible := ⟨⟨0, π.pos⟩, fun A h => π.irreducible A fun g => by simpa using h g⟩
theorem char_mem : π.unitaryFactor₂.char ∈ Irr Z := ⟨_, π.irreducible_unitaryRep, rfl⟩

@[simp] theorem dim_unitaryRep : π.unitaryFactor₂.dim = π.n := Fintype.card_fin _

theorem _root_.GaussianFoundations.Points.eq_of_exp_mul_I {s t : ℝ} (h : ∀ x : ℝ, Complex.exp (s * x * I) = Complex.exp (t * x * I)) : s = t := by
  have d (s : ℝ) := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (s : ℂ)).mul_const I).cexp
  have e := d s
  simp only [id, h] at e d
  simpa using e.unique (d t)

variable {π} in
theorem isConjugate_iff : π.IsConjugate π' ↔ π'.t = -π.t ∧ π'.unitaryFactor₂.char = star π.unitaryFactor₂.char := by
  simp only [IsConjugate, trace_matrix, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  refine ⟨fun h => ?_, fun h z => by simp [h]⟩
  have e : π'.t = -π.t := eq_of_exp_mul_I fun x => by simpa [π.pos.ne', show π'.n = π.n by simpa using h 1] using h (Z.real x)
  exact ⟨e, funext fun z => by simpa [e] using h z⟩

end Points.Irrep

namespace Zeros.URep
variable (σ : URep Z) (h : σ.Irreducible) (t : ℝ)

def reindex {n} (e : σ.ι ≃ Fin n) : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ where
  toFun g := Matrix.reindex e e (σ.hom g)
  map_one' := by simp
  map_mul' := by simp
  continuous_toFun := (σ.continuous.comp continuous_subtype_val).matrix_reindex _ _

theorem reindex_apply {n} (e : σ.ι ≃ Fin n) (g) : σ.reindex e g = Matrix.reindex e e (σ.hom g) := rfl

theorem unitary_reindex {n} (e : σ.ι ≃ Fin n) (g) : star (σ.reindex e g) * σ.reindex e g = 1 := by
  rw [reindex_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    σ.conjTranspose_hom, ← σ.hom.map_mul, inv_mul_cancel, map_one, Matrix.submatrix_one_equiv]

@[simps n t] def irrep : Irrep Z where
  n := Fintype.card σ.ι
  t := t
  ρ := σ.reindex (Fintype.equivFin _)
  pos := Fintype.card_pos_iff.2 h.1
  unitary g := σ.unitary_reindex _ g
  irreducible A c := by
    generalize Fintype.equivFin σ.ι = e at c
    obtain ⟨A, rfl⟩ := (Matrix.reindexAlgEquiv ℂ ℂ e).surjective A
    refine (h.2 A fun z => ?_).imp fun _ e => by rw [e, map_smul, map_one]
    simpa [coe_toKer, Z.phase_apply, σ.real] using Commute.of_map (y := σ.hom (toKer Z z)) (Matrix.reindexAlgEquiv ℂ ℂ e).injective (c (toKer Z z))

theorem phase_irrep (z) : (σ.irrep h t).phase z = (σ.hom z).reindex (Fintype.equivFin _) (Fintype.equivFin _) :=
  congrArg (Matrix.reindex _ _) (show σ.hom (Z.phase z) = _ by simp [Z.phase_apply, σ.real])

@[simp] theorem char_irrep : (σ.irrep h t).unitaryFactor₂.char = σ.char := funext fun z => by
  rw [Irrep.char_eq, phase_irrep]; exact (Fintype.equivFin σ.ι).symm.sum_comp fun i => σ.hom z i i

end Zeros.URep

namespace Points.Irrep

theorem exists_of_mem {χ} (h : χ ∈ Irr Z) (t : ℝ) : ∃ π : Irrep Z, π.unitaryFactor₂.char = χ ∧ π.t = t :=
  let ⟨σ, h, e⟩ := h; ⟨σ.irrep h t, (σ.char_irrep h t).trans e, rfl⟩

variable (Z) in
@[simps n t] abbrev exponentialCharacter₅ (t : ℝ) : Irrep Z :=
  ⟨1, t, 1, one_pos, by simp, fun A _ => ⟨A 0 0, by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩

@[simp] theorem phase_oneParameterIrrep_eq_one (t z) : (exponentialCharacter₅ Z t).phase z = 1 := rfl
@[simp] theorem char_oneParameterIrrep_eq_one (t) : (exponentialCharacter₅ Z t).unitaryFactor₂.char = 1 := funext fun z => by rw [char_eq]; simp

theorem exists_isConjugate (π : Irrep Z) : ∃ π', π.IsConjugate π' :=
  (exists_of_mem (Irr.star π.char_mem) (-π.t)).imp fun _ h => isConjugate_iff.2 h.symm

end Points.Irrep
end GaussianFoundations
