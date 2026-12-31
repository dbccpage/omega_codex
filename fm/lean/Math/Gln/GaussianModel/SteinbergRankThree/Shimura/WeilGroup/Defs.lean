import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import Gln.GaussianModel.Foundations.Statement.GaloisSystems
import Mathlib.NumberTheory.Padics.Complex

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Maass.Legs Filter Topology

variable {Z Z' : Flow} {F : Type} [Field F] [NumberField F]

variable (Z F) in
structure Artin where
  rel : Subgroup (Z × Ideles.Class F)
  closed : IsClosed (rel : Set (Z × Ideles.Class F))
  isOpen : IsOpen {z | ∃ c, (z, c) ∈ rel}
  pos_eq {z c} : (z, c) ∈ rel → Z.pos z = Ideles.pos c
  surjective (c) : ∃ z, (z, c) ∈ rel
  eq_one {c} : (1, c) ∈ rel → c = 1

namespace Artin
variable (A : Artin Z F) {z : Z}

def group : Subgroup Z := A.rel.map (.fst _ _)

theorem mem_group : z ∈ A.group ↔ ∃ c, (z, c) ∈ A.rel := by simp [group]

theorem isOpen_group : IsOpen (A.group : Set Z) := by convert A.isOpen; ext; exact A.mem_group

theorem unique {c d} (h : (z, c) ∈ A.rel) (k : (z, d) ∈ A.rel) : c = d :=
  div_eq_one.1 (A.eq_one (by simpa using div_mem h k))

end Artin

variable (Z) in
structure Weil where
  gal : Z →ₜ* GalQ
  surjective : Function.Surjective gal
  artin {F : Type} [Field F] [NumberField F] : (F →+* Qbar) → Artin Z F
  mem_group {F : Type} [Field F] [NumberField F] {i : F →+* Qbar} {z} : z ∈ (artin i).group ↔ ∀ a, gal z (i a) = i a
  conj {F : Type} [Field F] [NumberField F] {i : F →+* Qbar} {z c} (g) :
    (z, c) ∈ (artin i).rel → (g * z * g⁻¹, c) ∈ (artin ((gal g : Qbar →+* Qbar).comp i)).rel
  norm {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {i : F →+* Qbar} {z c} (f : K →+* F) :
    (z, c) ∈ (artin i).rel → (z, classNorm f c) ∈ (artin (i.comp f)).rel

namespace Weil
variable (W : Weil Z)

structure Local (p : ℕ) [Fact p.Prime] (H : Subgroup Z) where
  emb : Qbar →+* PadicAlgCl p
  val : H →ₜ* ℚ_[p]ˣ
  surjective : Function.Surjective val
  norm_val (z) : ‖(val z).1‖ = (Z.exp z)⁻¹
  artin {F : Type} [Field F] [NumberField F] {i : F →+* Qbar} {j : F →+* ℚ_[p]} : (∀ a, emb (i a) = algebraMap ℚ_[p] _ (j a)) →
    ∀ z : H, (z.1, (padicIdele j (val z) : Ideles.Class F)) ∈ (W.artin i).rel

variable {L : Lin} [World L] {Θ : Integers.Theta L}

def IsLocal (N : Cover Θ Z) : Prop :=
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] (x : CoverPoint N Ω) (p : ℕ) [Fact p.Prime], Z.HasLength x.periods (Real.log p) → Nonempty (W.Local p x.periods)

end Weil
end SteinbergRankThree
