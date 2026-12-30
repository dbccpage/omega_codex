import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Maass Filter Topology
open GaussianFoundations.Motives (RegularPlace)
open Maass.Remote (rkAt)
open Maass.Reduction.ValuationRanks.Valuations (Aut OnOrbit)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow}

def HasScale (F : SubField L) (v : L.Place) : Prop := ∀ ⦃a b ε : ℝ⦄, 0 ≤ a → a < b → 0 < ε →
  ∃ τ : Aut L, F.HasMap τ.1 ∧ rkAt v a .snd τ.1.graph ≤ ε ∧ 1 - ε ≤ rkAt v b .snd τ.1.graph

structure IsFrob [HasCopies L] (N : Cover Θ Z) (p : ℕ) (v : L.Place) (θ : Z) : Prop where
  regular : RegularPlace v
  orbit : OnOrbit Θ p v
  period : θ ∈ N.act.periods v
  pos : Z.pos θ = Real.log p
  scale : HasScale N.field v
  finite {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : N.field X → Tendsto (rkAt v · f X) atTop (𝓝 (rk (X.map f)))
  multiplies {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X a z} : z ∈ N.act.periods v → Z.pos z = Real.log p → N.field X → 0 ≤ a →
    rkAt v (p * a) f (N.act z X) = rkAt v a f X
  agree {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → rkAt v 0 (.fst + .snd) ((N.act θ X).prod X) = rk X

end SteinbergRankThree.Gauss.Primes
