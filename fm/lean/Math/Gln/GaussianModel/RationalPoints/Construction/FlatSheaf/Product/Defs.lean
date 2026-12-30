import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Stage
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂]

def Vars.keep (V : Vars c) : ShiftEquivariantMap (Axis c → c.spectrum.N) (Axis c → c.spectrum.N) := .pi fun F => if F ∈ V.axes then .proj F else 0

theorem Vars.keep_apply (V : Vars c) (x F) : V.keep x F = if F ∈ V.axes then x F else 0 := by rw [keep, ShiftEquivariantMap.pi_apply]; split <;> rfl

namespace Flat
namespace Piece

structure Lies (P : Piece c U) (S : Set Site) : Prop where
  subset : P.vars.sites ⊆ S
  lo : On S P.lo
  hi : On S P.hi

structure IsProd (P : Piece c U) (P₁ : Piece c U₁) (P₂ : Piece c U₂) (f₁ : ShiftEquivariantMap U U₁) (f₂ : ShiftEquivariantMap U U₂) : Prop where
  left : P₁.vars ≤ P.vars
  right : P₂.vars ≤ P.vars
  axes : P.vars.axes = P₁.vars.axes ∪ P₂.vars.axes
  disjoint : Disjoint P₁.vars.axes P₂.vars.axes
  probe (x) : P.probe x = P₁.vars.keep (P₁.probe (f₁ x)) + P₂.vars.keep (P₂.probe (f₂ x))
  form (x) : P.form x = P₁.form (f₁ x) + P₂.form (f₂ x)
  le_lo : P₁.lo ⊓ P₂.hi ⊔ P₁.hi ⊓ P₂.lo ≤ P.lo
  lo_le : P.lo ≤ P₁.lo ⊔ P₂.lo
  hi : P.hi = P₁.hi ⊓ P₂.hi ⊔ P.lo

structure IsCopy (P Q : Piece c U) (g : Equiv.Perm Site) : Prop where
  vars : ∃ e, P.vars.Copy Q.vars g e ∧ ∀ x, ∀ F ∈ P.vars.axes, Q.probe x (e F) = P.probe x F
  lo : Q.lo = perm g P.lo
  hi : Q.hi = perm g P.hi
  form : Q.form = P.form

end Piece

namespace Stages

theorem lies (W : Stages c U I) (n j) : (W n j).Lies W.sites := ⟨W.subset n j, W.on_lo n j, W.on_hi n j⟩

protected structure Prod (W : Stages c U I) (W₁ : Stages c U₁ I) (W₂ : Stages c U₂ I) (f₁ : ShiftEquivariantMap U U₁) (f₂ : ShiftEquivariantMap U U₂) where
  fst (n) : (W n).J → (W₁ n).J
  snd (n) : (W n).J → (W₂ n).J
  bijective (n) : Function.Bijective fun j => (fst n j, snd n j)
  disjoint : Disjoint W₁.sites W₂.sites
  left : W₁.sites ⊆ W.sites
  right : W₂.sites ⊆ W.sites
  piece (n j) : (W n j).IsProd (W₁ n (fst n j)) (W₂ n (snd n j)) f₁ f₂
  weight (n j) : (W n).weight j = (W₁ n).weight (fst n j) * (W₂ n).weight (snd n j)

def Prod.Plain {W : Stages c U I} {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {f₁ f₂} (p : W.Prod W₁ W₂ f₁ f₂) : Prop :=
  ∀ n j, (W n j).hi = (W₁ n (p.fst n j)).hi ⊓ (W₂ n (p.snd n j)).hi

variable {W : Stages c U I} {W₁ : Stages c U₁ I} {𝒰 : Ultrafilter I} {k : Type} [Field k] [Module k L.M] [Scalars k L] {K K₁ : Lin} [Ranked K]
  [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁]

def Limit.Factors (Λ₁ : W₁.Limit 𝒰 k K₁) (Λ : W.Limit 𝒰 k K) (g : Equiv.Perm Site) (π : ∀ n, (W n).J → (W₁ n).J) (φ : Emb K₁ K) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : W₁.Family ι⦄ ⦃Y⦄, Λ₁.To X Y → Λ.To (fun n j => perm g (X n (π n j)) ⊓ (W n j).top ⊔ (W n j).bot) (φ Y)

end Stages
end Flat
end GaussianFoundations.Points.Construction
