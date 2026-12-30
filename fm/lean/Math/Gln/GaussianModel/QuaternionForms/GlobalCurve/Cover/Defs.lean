import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Defs
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Defs
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.HeightPreservingCopies

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter
open Set (range)
open GaussianFoundations.Sheaf (sheaf)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι]

section
variable {E : Type} [OpField E] (φ : OpsIn E Λ)

def vecs (X : Λ.Sub ι) : Submodule Eᵐᵒᵖ (ι → E) where
  carrier := {v | ∀ m, (fun i => φ (v i) m) ∈ X}
  zero_mem' _ := by simpa [Pi.zero_def] using zero_mem X
  add_mem' h k m := by simpa [Pi.add_def] using add_mem (h m) (k m)
  smul_mem' a _ h m := by simpa using h (φ a.unop m)

def col (v : ι → E) : Λ.Sub ι :=
  (inter fun i => (φ (v i)).graph.comap (.pull (Sum.map id fun _ => i))).map (.snd (ι := Unit))

end

abbrev _root_.QuaternionForms.OpsIn.consts {L : Type} [CField L] (φ : OpsIn L Λ) : OpsIn (Const L) Λ := φ.comp (Const.incl L)

def evecs {L : Type} [CField L] (φ : OpsIn L Λ) (X : Λ.Sub ι) : Submodule (Entire L)ᵐᵒᵖ (ι → Entire L) where
  carrier := {v | (fun i => (v i : L)) ∈ vecs φ X}
  zero_mem' := (vecs φ X).zero_mem
  add_mem' := (vecs φ X).add_mem
  smul_mem' a _ := (vecs φ X).smul_mem (.op (a.unop : L))

structure Model (N : Integers.Cover Θ Z) where
  Λ' : Lin
  [world : World Λ']
  R : Realisation N Λ'
  span : Motives.GaloisCurveConstruction.Span Λ' Λ
  frame : Laurent.Frame
  sites : R.curve.σ.sites ⊆ range frame
  swap : 𝔖
  swap_swap : swap * swap = 1
  apart : frame ⫫ swap • frame
  K (k : ℕ) (P : Profile Z) : Λ.Sub (Fin k)
  rel_K (k) (P : Profile Z) : span.Rel (R.curve.K k P) (K k P)
  field_K (k P) : N.field (K k P)
  act_K (k P u) : N.act u (K k P) = K k (P.shift u)
  exists_D (k w) (P : Profile Z) : ∃ D, span.Rel (R.curve.σ.Γ k (sheaf (perm swap (R.curve.K w P)))) D
  code (z : Z) : ∃ A, N.field A ∧ R.ext A = R.curve.A z ∧ span.Rel (R.curve.A z) A ∧ ∀ k, ∃ S, span.Rel (R.curve.σ.Γ k (sheaf (R.curve.A z))) S

attribute [instance] Model.world

namespace Model
variable {N : Integers.Cover Θ Z} (M : Model N)

abbrev curve : Curve M.Λ' Z := M.R.curve

abbrev Mild (P : Profile Z) : Prop := M.curve.square.Fin P

abbrev Off : Class Λ := On (range M.frame)ᶜ

def Values {k : ℕ} (S : Λ.Sub (Fin k × ι)) (X : Λ.Sub ι) : Prop :=
  ∀ ε > 0, ∀ᶠ β : Profile Z in Profile.thin 1, exc S ((M.K k β).left ι ⊔ X.right (Fin k)) ≤ ε * β.mass

structure IsSections {k : ℕ} (S : Λ.Sub (Fin k × ι)) (X : Λ.Sub ι) : Prop where
  neutral : Neutral S
  values : M.Values S X
  rank : h0 ⊥ X k ≤ rk S

structure Good (X : Λ.Sub ι) : Prop where
  bdl : Bdl X
  field : N.field X
  out : ∃ g, M.Off (perm g X) ∧ ∀ k, ∃ S : Λ.Sub (Fin k × ι), M.IsSections S (perm g X)

def Γ (k : ℕ) (X : Λ.Sub ι) : Λ.Sub (Fin k × ι) := Classical.epsilon (M.IsSections · X)

def D (k w : ℕ) (P : Profile Z) : Λ.Sub (Fin k × Fin w) := M.Γ k (perm M.swap (M.K w P))

def Presented (F : Λ.Sheaf ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X : Λ.Sub κ) (f : Mat κ ι), M.Good X ∧ (sheaf X).map f = F

def Tame (X : Λ.Sub ι) : Prop := ∃ F, M.Presented F ∧ Sheaf.sat F = X

end Model
end QuaternionForms.Global.Export
