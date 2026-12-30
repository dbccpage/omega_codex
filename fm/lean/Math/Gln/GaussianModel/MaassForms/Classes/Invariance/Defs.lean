import Gln.GaussianModel.MaassForms.Classes.Variety
import Gln.GaussianModel.MaassForms.Classes.Product.Hom

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ : Type}

namespace Varieties
variable [Fintype ι] (𝓕 : Varieties Ω ι)

open Classical in
def otherRulings (R : Set ι) : 𝓕.Chow := ∏ j with j ∉ R, (𝓕.ruling j : 𝓕.Chow)

theorem otherRulings_eq {R : Set ι} (t : Finset ι) (h : ∀ j, j ∈ t ↔ j ∉ R) : 𝓕.otherRulings R = ∏ j ∈ t, (𝓕.ruling j : 𝓕.Chow) :=
  Finset.prod_congr (by ext; simp [h]) fun _ _ => rfl

@[simp] theorem otherRulings_univ : 𝓕.otherRulings .univ = 1 := 𝓕.otherRulings_eq ∅ (by simp)

theorem moving_otherRulings (R) : Moving (𝓕.otherRulings R) := .prod fun _ _ => .of (by simp)

end Varieties

namespace Products

structure Hom (𝓥 : Products Ω ι) (𝓦 : Products Ω' ι') (e : ι ↪ ι') (s : ι → ℝ) where
  {scale : I → ι → ℝ}
  term (n) : (𝓥.term n).Hom (𝓦.term n) e (scale n)
  filter_eq : 𝓦.𝒰 = 𝓥.𝒰
  scale_eq (n i) : scale n i * 𝓥.unit n = s i * 𝓦.unit n

variable (𝓥 : Products Ω ι) {e : ι ↪ ι'} {s : ι → ℝ}

def homOn {W : ∀ n, Product (Ω' n) ι'} (f : ∀ n, (𝓥.term n).Hom (W n) e s) : 𝓥.Hom (𝓥.on W) e s := ⟨f, rfl, fun _ _ => rfl⟩

def inclusion {U : ∀ n, Product (Ω n) κ} {t : κ ↪ ι} (h : ∀ n, (U n).IsSubproduct (𝓥.term n) t) (l : ∀ n, (U n).const ≤ (𝓥.term n).const) :
    (𝓥.on U).Hom 𝓥 t 1 := ⟨fun n => (h n).hom (l n), rfl, fun _ _ => rfl⟩

def _root_.Maass.Product.Hom.family {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {V : Product Ω ι} {V' : Product Ω' ι'}
    (f : V.Hom V' e s) : V.products.Hom V'.products e s := ⟨fun _ => f, rfl, fun _ _ => rfl⟩

variable {𝓥} {𝓦 : Products Ω' ι'} (f : 𝓥.Hom 𝓦 e s)

def Hom.sys (X : ∀ n, Sys (Ω n)) (n : I) : Sys (Ω' n) := (f.term n).sys (X n)

@[simp] theorem homOn_sys {W : ∀ n, Product (Ω' n) ι'} (f : ∀ n, (𝓥.term n).Hom (W n) e s) (X) : (𝓥.homOn f).sys X = fun n => (f n).sys (X n) := rfl

@[simp] theorem inclusion_sys {U : ∀ n, Product (Ω n) κ} {t : κ ↪ ι} (h : ∀ n, (U n).IsSubproduct (𝓥.term n) t) (l X) : (𝓥.inclusion h l).sys X = X :=
  funext fun n => (h n).hom_sys (l n)

@[simp] theorem _root_.Maass.Product.Hom.family_sys {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {V : Product Ω ι}
    {V' : Product Ω' ι'} (f : V.Hom V' e s) (X) : f.family.sys X = fun n => f.sys (X n) := rfl

variable [Fintype ι] [Fintype ι']

open Classical in
def Hom.pull : 𝓥.out.Cl →ₗ[ℝ] 𝓦.out.Cl := Finsupp.linearCombination ℝ (fun X => if 𝓥.out.Rational X then 𝓦.out.cls (f.sys X) else 0) ∘ₗ
  (𝓥.out.clsOf.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 𝓥.out.clsOf_surjective)).choose

def Hom.pullChow : 𝓥.out.Chow →ₐ[ℝ] 𝓦.out.Chow := SymmetricAlgebra.lift (SymmetricAlgebra.ι ℝ _ ∘ₗ f.pull)

@[simp] theorem Hom.pullChow_coe (ξ : 𝓥.out.Cl) : f.pullChow ξ = f.pull ξ := SymmetricAlgebra.lift_ι_apply ..

end Products
end Maass
