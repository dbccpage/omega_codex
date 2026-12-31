import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Projections
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FamilyMaps

noncomputable section
namespace RankTwoForms.Hybrid.Multi
open GaussianFoundations GaussianFoundations.Galois Maass Surf
variable (A : Multi) {B : Multi} {n : ℕ} (u : ℕ → ℕ)

@[irreducible] def var (n : ℕ) : Variety (MultiSurfaceFunctions n A.k) (Fin n × Fin 2) := (A.exists_product n).choose

abbrev scaled (n : ℕ) := (A.var n).family.scale u

def Fixed (X : Sys (MultiSurfaceFunctions n A.k)) : Prop := (A.var n).family.Rational fun _ => X

abbrev line (X : Sys (MultiSurfaceFunctions n A.k)) : (A.scaled u n).Cl := (A.scaled u n).cls fun i => X ^ u i

structure IsFibre (X : ℕ → Sys (MultiSurfaceFunctions n A.k)) (j : Fin n) (q : (A.S j).SystemClass₂) : Prop where
  degree (i) : (A.scaled u n).degree (j, i) ((A.scaled u n).cls X) = q.1 i
  inter {B : Multi} (f : A.Hom B) {Y} : (B.S j).Fixed Y → letI 𝓕 := B.scaled u n
    𝓕.inter (B.line u ((Fun.value B.k j).sysMap Y) * 𝓕.cls (fun i => f.sys (X i)) * ∏ i with i.1 ≠ j, (𝓕.ruling i : 𝓕.Chow)) = dot ((B.S j).cls Y) (f.cl j q)

open Classical in
@[irreducible] def fibre (X : ℕ → Sys (MultiSurfaceFunctions n A.k)) (j : Fin n) : (A.S j).SystemClass₂ := if (A.scaled u n).Rational X then epsilon (A.IsFibre u X j) else 0

structure Test (n : ℕ) where
  B : Multi
  f : A.Hom B
  X : ℕ → Sys (MultiSurfaceFunctions n B.k)

def curves (n : ℕ) : Submodule {c : ℝ // 0 ≤ c} (A.Test n → ℝ) := Submodule.topologicalClosure <| .span _ <|
  (fun (Z : Sys (MultiSurfaceFunctions n A.k)) t => letI 𝓕 := t.B.scaled u n; 𝓕.inter ((t.B.line u (t.f.sys Z) : 𝓕.Chow) ^ (2 * n - 1) * 𝓕.cls t.X)) '' {Z | A.Fixed Z}

variable {A}

def Hom.curve (g : A.Hom B) (Γ : A.Test n → ℝ) (t : B.Test n) : ℝ := Γ ⟨t.B, t.f.comp g, t.X⟩

def slot (j : Fin n) (α : (A.S j).SystemClass₂) (t : A.Test n) : ℝ := dot (t.f.cl j α) (t.B.fibre u t.X j)

end RankTwoForms.Hybrid.Multi
