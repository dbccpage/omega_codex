import Gln.GaussianModel.SteinbergForms.Legs.Points.AdeleLattice
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.Defs
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Points.Adeles

noncomputable section
namespace SteinbergForms.CM
open NumberField GaussianFoundations Maass Abelian Theta Matrix
open GaussianFoundations.Ideles (Idele)
open scoped Classical

variable [Datum]

@[irreducible] def place : InfinitePlace F := Classical.arbitrary _
abbrev column : Col := (place, 0)

def algebraicMatrixRep : D →+* Mat Qbar := (embeddingQbar place).mapMatrix.comp (matM : D →ₐ[F] _).toRingHom

def glQ : Dˣ →* GL (Fin n) Qbar := Units.map algebraicMatrixRep.toMonoidHom

def baseFieldEmbedding₂ : F →+* Qbar := (embeddingQbar place).comp (algebraMap F M)

def fits (s : Set Col) : Subgroup (Full D)ˣ where
  carrier := {g | s = ∅ ∨ ∀ w, (realMat g.1 w).IsDiag}
  one_mem' := by simp
  mul_mem' a b := or_iff_not_imp_left.2 fun z w => by
    rw [Units.val_mul, map_mul, Pi.mul_apply, ← (a.resolve_left z w).diagonal_diag, ← (b.resolve_left z w).diagonal_diag, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  inv_mem' {g} a := a.imp_right fun a w => by
    rw [← Matrix.inv_eq_right_inv (A := realMat g.1 w) (B := realMat g⁻¹.1 w) (by rw [← Pi.mul_apply, ← map_mul]; simp), ← (a w).diagonal_diag, inv_diagonal]
    exact isDiag_diagonal _

@[simp] theorem fits_empty : fits ∅ = ⊤ := top_unique fun _ _ => .inl rfl

def axes (B : Mat Qbar) : Matrix Ix Ix Qbar := .of fun k l => if k.1.1 = l.1.1 ∧ k.2 = l.2 then (if k.1.1 = place then B else 1) l.1.2 k.1.2 else 0

@[simp] theorem axes_one : axes 1 = 1 := by ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩; simp only [axes, ite_self, of_apply, one_apply]; grind

theorem axes_mul (B B' : Mat Qbar) : axes (B * B') = axes B' * axes B := by
  ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single w fun _ h => by simp [axes, h.symm]]
  by_cases a : w = w'; swap; simp [axes, a]
  subst a
  by_cases b : i = i' <;> by_cases c : w = place <;> simp [axes, b, c, mul_apply, mul_comm, one_apply]

@[simps] def polarised (s : Set Col) (g : (Full D)ˣ) (B : GL (Fin n) Qbar) : Polarised (point s) where
  Λ := lattice g
  pol := polar s (realMat (if g ∈ fits s then g else 1).1)
  posDef := by
    have : (if g ∈ fits s then g else 1) ∈ fits s := by split <;> simp [*]
    exact posDef_polar (this.elim (· ▸ holo_far _) (holo_of_isDiag s)) ((Units.isUnit _).map _)
  real := closure_minimal Submodule.subset_span (Submodule.closed_of_finiteDimensional _) <| polar_mem_closure <|
    show (if g ∈ fits s then g else 1) ∈ fits s by split <;> simp [*]
  frame := axes B
  injective := Function.LeftInverse.injective (g := (axes B⁻¹.1).mulVec) fun x => by rw [mulVec_mulVec, ← axes_mul, B.mul_inv, axes_one, one_mulVec]
  weight k := if k.1 = column then (modulus g)⁻¹ else 1
  weight_pos k := by have := modulus_pos g; positivity

abbrev Label := (Full D)ˣ × ℝ

section
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def family (s : Set Col) (g : (Full D)ˣ) (B : GL (Fin n) Qbar) (γ : Motives.GalQ) (t : ℝ) : Family L D :=
  (((polarised s g B).scale t).family W γ).comap (torsion g)

def far (g : (Full D)ˣ) (B : GL (Fin n) Qbar) (l : Label) : Family L D := family W ∅ (g * l.1) B 1 l.2

def mixed (g : (Full D)ˣ) (l : Label) : Family L D := family W {column} (g * l.1) 1 1 l.2
end

def dilate (t : ℝ) : (Full D)ˣ := central (Units.map (Away.proj ∅).toMonoidHom (Ideles.realIdele F (-t / n)))

structure Special where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  [algebra : Algebra F K]
  finrank_eq : Module.finrank F K = n
  incl : K →ₐ[F] D
  emb : K →+* Qbar
  frame : GL (Fin n) Qbar
  eigen (x) : frame.1 0 ᵥ* algebraicMatrixRep (incl x) = emb x • frame.1 0
  isDiag (x) : (frame.1 * algebraicMatrixRep (incl x) * frame⁻¹.1).IsDiag

attribute [instance] Special.field Special.numberField Special.algebra

abbrev Special.std : Special where
  K := M
  finrank_eq := finrank_M
  incl := ofM
  emb := embeddingQbar place
  frame := 1
  eigen x := by ext j; by_cases h : 0 = j <;> simp [algebraicMatrixRep, matM_ofM, vecMul_diagonal, one_apply, h]; simp [← h]
  isDiag x := by simp [algebraicMatrixRep, matM_ofM]

theorem exists_adele {K : Type} [Field K] [NumberField K] (f : K →+* D) : ∃ φ : Ideles.Adele K →+* Full D, Continuous φ ∧ ∀ x, φ (algebraMap K _ x) = Alg.of FullAdeleRing (f x) :=
  ⟨adele f, continuous_adele f, adele_algebraMap f⟩

def Special.idele (x : Special) : Idele x.K →* (Full D)ˣ := Units.map (adele x.incl.toRingHom).toMonoidHom

theorem Special.val_idele (x : Special) (u) : (x.idele u).1 = adele x.incl.toRingHom u.1 := rfl

end SteinbergForms.CM
