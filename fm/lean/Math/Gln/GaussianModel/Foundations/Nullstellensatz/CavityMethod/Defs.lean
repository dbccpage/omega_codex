import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

namespace GaussianFoundations.Nullstellensatz
open Galois

def Prop84 : Prop := ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G], NoSmallSubgroups G →
  ∀ {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)], (∀ i, Rich (K i)) →
  ∀ {L : Lin} [Tensor L] [Complete L] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise] {c : Label L G} {S g}, c.IsCocycle S g →
    ∃ (E : ∀ i, Extension (K i)) (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (Λ' : SitedUltraproduct 𝒰 (fun i => (E i).Ω) Ω) (_ : Λ'.Termwise)
      (u : Label Ω G), (∀ i, FlatExt (E i).j) ∧ u.Solves (c.image (Λ.fEmb Λ' fun i => (E i).j).toEmb) S g

end GaussianFoundations.Nullstellensatz
