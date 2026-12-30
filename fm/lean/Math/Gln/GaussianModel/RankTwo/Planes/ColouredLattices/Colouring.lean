import Gln.GaussianModel.RankTwo.Lattices.Adele
import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent

noncomputable section
namespace RankTwoForms.Planes.Letters
open Lattices Matrix
open scoped MatrixGroups
variable {n : Ideal FldInt}

def Residue (n : Ideal FldInt) : Type := FldInt ⧸ n
instance : CommRing (Residue n) := inferInstanceAs (CommRing (FldInt ⧸ n))
instance : DecidableEq (Residue n) := Classical.decEq _
instance [NeZero n] : Fintype (Residue n) := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot n (NeZero.ne n))

def residue : FldInt →+* Residue n := Ideal.Quotient.mk n
theorem residue_surjective : Function.Surjective (residue (n := n)) := Ideal.Quotient.mk_surjective
theorem residue_eq_zero {a} : (residue a : Residue n) = 0 ↔ a ∈ n := Ideal.Quotient.eq_zero_iff_mem

class Clear (n : Ideal FldInt) : Prop extends NeZero n where
  isUnit : IsUnit (residue auxMu : Residue n)

abbrev Colour (n : Ideal FldInt) := Fin 2 → Residue n
abbrev Level (n : Ideal FldInt) := GL (Fin 2) (Residue n)
def reduce : SL(2, FldInt) →* Level n := SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map residue)
@[simp] theorem reduce_apply (γ i j) : (reduce γ : Level n).1 i j = residue (γ i j) := rfl

def arch : G →* Matrix (Fin 2) (Fin 2) Arch := (RingHom.fst Arch ModN).mapMatrix.toMonoidHom.comp SpecialLinearGroup.coeMonoidHom
@[simp] theorem arch_apply (g i j) : arch g i j = (g i j).1 := rfl
@[simp] theorem det_arch (g) : (arch g).det = 1 := by rw [det_fin_two]; exact congrArg Prod.fst (det_eq g)
@[fun_prop] theorem continuous_arch : Continuous arch := continuous_matrix fun i j => (continuous_entry i j).fst

abbrev Place (n : Ideal FldInt) := (Fin 2 → Arch) × Colour n
def place (Z : Matrix (Fin 2) (Fin 2) Arch) (k : Level n) (a : Fin 2 → FldInt) : Place n := (Z *ᵥ (fun j => toArch (a j : Fld)), k.1 *ᵥ (residue <| a ·))

def Foreign (D : ℕ) (η : ℝ) (Z Z' : Matrix (Fin 2) (Fin 2) Arch) (k k' : Level n) : Prop := ∃ j i, ∀ m ∈ Finset.Icc (1 : ℤ) D, ∀ a,
  (place Z k a).2 = (place Z' k' (Pi.single j (m • intBasis i))).2 → η ≤ dist (place Z k a).1 (place Z' k' (Pi.single j (m • intBasis i))).1

end RankTwoForms.Planes.Letters
