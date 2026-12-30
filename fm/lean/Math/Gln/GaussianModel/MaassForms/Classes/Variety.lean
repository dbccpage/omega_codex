import Gln.GaussianModel.MaassForms.Classes.Hull.Absorption
import Gln.GaussianModel.MaassForms.Variety.Classes

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

namespace Product
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] (V : Product Ω ι) {a : ι → ℝ} {ε Λ : ℝ} {X : Sys Ω}

theorem isVariety : ∃ a b c, ∃ W : Variety Ω ι, W = ⟨V.const, V.field, V.const_le, V.rich.packings, V.swaps, V.height, V.hull, a, b, c⟩ :=
  ⟨fun p => hull_one fun i => (p i).le, fun s p e => let ⟨E, κ, c, k, h⟩ := V.exists_box s ∅ p e; ⟨E, κ, isBox_of_isCell c e.le, k, fun p m x l => (h p m x l).1⟩,
    hull_absorbs, _, rfl⟩

@[simps const field height hull] def variety : Variety Ω ι :=
  ⟨V.const, V.field, V.const_le, V.rich.packings, V.swaps, V.height, V.hull, V.isVariety.1, V.isVariety.2.1, V.isVariety.2.2.1⟩

end Product

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type}

variable (Ω ι) in
structure Products where
  𝒰 : Ultrafilter I
  [unbounded : Unbounded (𝒰 : Filter I)]
  term (n) : Product (Ω n) ι
  unit : I → ℝ
  unit_pos (n) : 0 < unit n

namespace Products
attribute [instance] unbounded

variable (𝓥 : Products Ω ι)

@[simps] def scale (k : I → ℕ) : Products Ω ι :=
  { 𝓥 with unit n := 𝓥.unit n * max (k n : ℝ) 1, unit_pos n := mul_pos (𝓥.unit_pos n) (by positivity) }

@[simps] def on {Ω' : I → Lin} [∀ n, Tensor (Ω' n)] {ι' : Type} (V : ∀ n, Product (Ω' n) ι') : Products Ω' ι' := { 𝓥 with term := V }

variable [∀ n, Complete (Ω n)] [Fintype ι]

@[simps] def out : Varieties Ω ι := { 𝓥 with term n := (𝓥.term n).variety }

theorem out_scale (k) : (𝓥.scale k).out = 𝓥.out.scale k := rfl

structure Tight (X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓥.out.Rational X
  fixed : ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Fixed (X n)
  tendsto (i) : Tendsto (fun n => ((𝓥.term n).var i).degree (X n) / 𝓥.unit n) 𝓥.𝒰 (𝓝 (𝓥.out.deg X i))

structure Linear (X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓥.out.Rational X
  bounded : ∃ t : ℝ, ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Linear (X n) fun _ => t * 𝓥.unit n

def From (R : Set ι) (X : ∀ n, Sys (Ω n)) : Prop := ∀ᶠ n in 𝓥.𝒰, (X n).Over (𝓥.term n).const ((𝓥.term n).fieldOn R)

end Products
end

namespace Product
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] (V : Product Ω ι)

@[simps] def products : Products (fun _ : ℕ => Ω) ι := { 𝒰 := hyperfilter ℕ, term _ := V, unit _ := 1, unit_pos _ := one_pos }

abbrev family : Varieties (fun _ : ℕ => Ω) ι := V.products.out

theorem variety_family : V.variety.family = V.family := rfl

abbrev cls (X : Sys Ω) : V.family.Cl := V.family.cls fun _ => X

def vol (X : Sys Ω) (a : ι → ℝ) : ℝ := V.family.vol (V.cls X + ∑ i, a i • V.family.ruling i)

end Product
end Maass
