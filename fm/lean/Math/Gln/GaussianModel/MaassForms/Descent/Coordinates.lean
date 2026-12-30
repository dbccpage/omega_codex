import Gln.GaussianModel.MaassForms.Curve.Values
import Gln.GaussianModel.MaassForms.Descent.Basic
import Gln.GaussianModel.MaassForms.Descent.AlgebraicFamilies

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {Ω k₀ F : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] [Tensor F] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve Ω G P} {ι : Type} [Finite ι]

variable (G) in
def farAt (x : P) : Filter G := comap (· • x) (far G P)

structure Reads (v : C.Var) (j : SitedFieldEmbedding k₀ Ω) (x : P) (A : Ω.Sub ι) (b : G → k₀.Sub ι) : Prop where
  field : v.field A
  tendsto : Tendsto (fun g => dist (v.val (g • x) A) (j (b g))) (farAt G x) (𝓝 0)

def Equicontinuous (v : C.Var) (A : ℕ → Ω.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ α : Profile G in thin G, ∀ n, ∃ w, ∀ T ∈ v.frames, w ≤ T.width →
  On T.sitesᶜ (A n) → T.jets (α.about v.pt) (v.Γ T (A n)) (A n) ≤ ε * α.mass

structure IsCoordinate (v : C.Var) (j : SitedFieldEmbedding k₀ Ω) (φ : Frobenius k₀) (x : P) (A : ℤ → Ω.Sub ι) (b : G → k₀.Sub ι) : Prop where
  reads (n) : Reads v j x (A n) fun g => φ.pow n (b g)
  bdl (n) : v.Subbundle₃ (A n)
  ht_le : ∃ h, ∀ n, v.ht (A n) ≤ h * φ.q ^ n
  equicontinuous : Equicontinuous v fun n => A n

def IsAt (v : C.Var) (p : PPoint v.field F) (y : P) : Prop := ∀ (ι : Type) [Finite ι] (A : Ω.Sub ι), v.field A → p A = p (v.val y A)

def Stabilises (v : C.Var) (g : G) (p : PPoint v.field F) : Prop := ∀ (ι : Type) [Finite ι] (A : Ω.Sub ι), v.field A → p (v.tr g A) = p A

structure Special (v : C.Var) (x : P) (Q : Set P) : Prop where
  exists_fixed : ∃ f : G, f • x = x ∧ ¬IsOfFinOrder f
  actual {F : Lin} [Tensor F] (p : PPoint v.field F) {σ : PartialFieldEmb v.const F} {f : G} : p.Extends σ → ¬IsOfFinOrder f → Stabilises v f p →
    (∀ g, Stabilises v g p → g • x = x) → ∃ y ∈ Q, v.Rational y ∧ IsAt v p y

def Distinguishes (v : C.Var) (x : P) (Q : Set P) (ℬ : Set (Ω.Sub Unit)) : Prop :=
  ∀ y ≠ x, (y ∈ MulAction.orbit G x ∨ y ∈ Q ∧ ∃ f : G, ¬IsOfFinOrder f ∧ f • x = x ∧ f • y = y) →
    ∃ B ∈ ℬ, ¬Tendsto (fun g => dist (v.val (g • y) B) (v.val (g • x) B)) (farAt G x) (𝓝 0)

def Separates (v : C.Var) (x : P) (ℬ : Set (Ω.Sub Unit)) : Prop :=
  ∀ (F : Lin) [Tensor F] (p : PPoint v.field F) (σ : PartialFieldEmb v.const F), p.Extends σ →
    (∀ B ∈ ℬ, Tendsto (fun g => dist (p (v.tr g B)) (p (v.val (g • x) B))) (farAt G x) (𝓝 0)) → IsAt v p x

structure AreCoordinates (v : C.Var) (j : SitedFieldEmbedding k₀ Ω) (φ : Frobenius k₀) (x : P) {I : Type} (A : I → ℤ → Ω.Sub Unit)
    (b : I → G → k₀.Sub Unit) : Prop where
  rational : v.Rational x
  const {ι : Type} [Finite ι] (X : k₀.Sub ι) : v.const (j X)
  coordinate (i) : IsCoordinate v j φ x (A i) (b i)
  separates : Separates v x (.range (A · 0))

end Maass.Descent
