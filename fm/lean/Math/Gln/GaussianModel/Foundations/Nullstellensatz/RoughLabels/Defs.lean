import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

namespace GaussianFoundations.Nullstellensatz
open Galois Set

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Sited (K i)] {L Ω : Lin} [Sited Ω] {T : Type*} [MeasurableSpace T]

def Unions (e : Set T → L.Sub Unit) : Prop := ∀ ⦃V V'⦄, MeasurableSet V → MeasurableSet V' → e (V ∪ V') = e V ⊔ e V'

structure SitedUltraproduct.Tends [TopologicalSpace T] (Λ : SitedUltraproduct 𝒰 K Ω) (v : ∀ i, Set T → (K i).Sub Unit) (u : Label Ω T) : Prop where
  supported (V) : Families.supported K (v · V)
  unions (i) : Unions (v i)
  top : Λ.lim (v · univ) = ⊤
  le {V} : IsClosed V → Λ.lim (v · V) ≤ u V

end GaussianFoundations.Nullstellensatz
