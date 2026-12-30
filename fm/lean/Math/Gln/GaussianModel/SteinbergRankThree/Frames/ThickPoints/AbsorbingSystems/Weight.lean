import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

namespace SteinbergRankThree.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] (k F : SubField Ω)

def fullSystems : Submonoid (Sys Ω) where
  carrier := {X | ∃ A, F A ∧ 0 < exc ⊤ A ∧ sys ⊤ A = X}
  one_mem' := ⟨⊥, Class.bot _, by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨A, a, p, rfl⟩ ⟨B, b, q, rfl⟩
    obtain ⟨U, u, -, o⟩ := Sys.exists_sites A A
    obtain ⟨N, C, V, -, d, -, o', e⟩ := (sys ⊤ B).exists_off u
    obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 e.symm
    have o' := On.mono o' d.subset_compl_left
    refine ⟨A ⊔ perm g B, Class.sup _ a (F.perm_mem g b), ?_, ?_⟩
    · rw [← top_inf_eq ⊤, excess_inf_sup_of_on_compl₂ (Class.top _) o (Class.top _) o']; exact mul_pos p (by simpa [exc] using q)
    · rw [← top_inf_eq ⊤, ← sys_mul (Class.top _) o (Class.top _) o', ← sys_perm g _ B]; simp

structure Weight where
  field : SubField Ω
  const_le : k ≤ field
  le : field ≤ F
  toFun : Ω.Sub Unit → Ω.Sub Unit → ℝ
  le_add {Y Z A B} : F Y → F Z → F A → F B → toFun Y A ≤ exc Y Z + toFun Z B + exc B A
  sup_add_inf {Y Z A B} : F Y → F Z → F A → F B → toFun (Y ⊔ Z) (A ⊔ B) + toFun (Y ⊓ Z) (A ⊓ B) ≤ toFun Y A + toFun Z B
  const {Y A} : k Y → F A → toFun Y A = exc Y A
  copy {Y A} (g) : F Y → F A → toFun (perm g Y) (perm g A) = toFun Y A
  mul {Y A N C U} : F Y → F A → k N → F C → On U Y → On U A → On Uᶜ N → On Uᶜ C → toFun (Y ⊓ N) (A ⊔ C) = toFun Y A * exc N C

def Mimics (U : Set Site) (δ q : ℝ) (A B : Ω.Sub Unit) : Prop := ∃ e : Ω.Sub Unit → ℝ, e ⊤ - e ⊥ ≤ δ * (exc ⊤ A * q) ∧
  ∀ Y Y', k Y → k Y' → On Uᶜ Y → On Uᶜ Y' → Y' ≤ Y → |exc Y B - exc Y' B - (exc Y A - exc Y' A) * q| ≤ e Y - e Y'

def ent (X : Sys Ω) : ℝ := ∫ τ in 0..1, X.hull k τ⁻¹

namespace Weight
variable {k F} [Complete Ω] (W : Weight k F)

instance : CoeFun (Weight k F) fun _ => Ω.Sub Unit → Ω.Sub Unit → ℝ := ⟨toFun⟩

def flag (τ : ℝ) (A : Ω.Sub Unit) : Ω.Sub Unit := greatestMax (fun Y => W.field Y) fun Y => τ * rk Y - W Y A

def hull (τ : ℝ) (A : Ω.Sub Unit) : ℝ := exc ⊤ (W.flag τ A) + W (W.flag τ A) A / τ

protected def ent (X : Sys Ω) : ℝ := (∫ τ in 0..1, W.hull τ X.kernel) / X.rank

end Weight
end SteinbergRankThree.Pads
