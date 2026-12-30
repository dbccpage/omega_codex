import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

namespace GaussianFoundations.Nullstellensatz
open Galois Equiv

def Correctable {K : Lin} [Tensor K] {G : Type} [Group G] [MetricSpace G] [MeasurableSpace G] [MeasurableMul₂ G]
    (ε : ℝ) (r : Rough K G) (S : Set Site) (g : Perm Site) : Prop :=
  ∃ (J : Type) (𝒱 : Ultrafilter J) (_ : Unbounded (𝒱 : Filter J)) (K' : Lin) (_ : Tensor K') (_ : Complete K')
    (Λ : SitedUltraproduct 𝒱 (fun _ => K) K') (_ : Λ.Termwise) (c : Label K' G) (S' : Set Site) (g' : Perm Site),
    (∀ s ∈ S, s ∈ S' ∧ g s = g' s) ∧ c.IsCocycle S' g' ∧ Within ε (r.image Λ.diagonal.toEmb) c

def Prop86 : Prop := ∀ {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  NoSmallSubgroups G → ∀ {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)],
  (∀ i, Rich (K i)) → ∀ {L : Lin} [Tensor L] [Complete L] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise] {r : ∀ i, Rough (K i) G} {c : Label L G} {S g},
    c.IsCocycle S g → Λ.Tends (fun i => r i) c → ∀ ε > 0, ∀ᶠ i in 𝒰, Correctable ε (r i) S g

end GaussianFoundations.Nullstellensatz
