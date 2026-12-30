import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Defs
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Basic

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Maass Finset Equiv
open Maass.Anchored (IsChart)
open Maass.Anchored.Displacement (Graph displacement)
open scoped BigOperators

variable {L : Lin} [Tensor L]

structure Slots (S₀ : Set Site) {R : ℕ} (S P : Fin R → Set Site) : Prop where
  S_off (j) : Disjoint S₀ (S j)
  P_off (i) : Disjoint S₀ (P i)
  S_S : Pairwise fun j j' => Disjoint (S j) (S j')
  P_P : Pairwise fun i i' => Disjoint (P i) (P i')
  S_P (j i) : Disjoint (S j) (P i)

structure HardSubspace (k : SubField L) (C : ℝ) (n : ℕ) (ε : ℝ) where
  R : ℕ
  R_pos : 0 < R
  word : Fin R → Fin n → Bool
  Q : Partition L (Perm (Fin R))
  U : L.Sub Unit
  Q_mem : Q.In k.toClass
  U_mem : k U
  sites : Set Site
  countable : sites.Countable
  Q_on : Q.In (On sites)
  U_on : On sites U
  spread (i) : ∃ B B' : Fin R → L.Sub Unit, (∀ j, k (B j) ∧ k (B' j)) ∧ (∀ j, On sites (B j) ∧ On sites (B' j) ∧ B j ≤ B' j ∧ B' j ≤ Q.map (· i) j) ∧
    univ.sup B ≤ U ∧ U ≤ univ.sup B' ∧ ∑ j, (rk (B' j) - rk (B j)) ≤ C / √R
  wide : 1 / C ≤ meanWidth Q word U
  diagonal {α : Type} [Fintype α] {b : ℕ} {S : Fin R → Set Site} {φ : Fin R → α → Graph L} : Fintype.card α = 2 ^ b →
    (∀ j, Disjoint sites (S j)) → (Pairwise fun j j' => Disjoint (S j) (S j')) → (∀ j a, IsChart (φ j a) ∧ On (S j) (φ j a)) →
      𝔼 c : Fin R → α, displacement Q U (fun i j => φ j (c i)) ≤ 2 * ε * b
  near {S P : Fin R → Set Site} {θ θ' : Fin R → Fin R → Graph L} {δ : ℝ} : Slots sites S P →
    (∀ i j, IsChart (θ i j) ∧ On (S j ∪ P i) (θ i j)) → (∀ i j, IsChart (θ' i j) ∧ On (S j ∪ P i) (θ' i j)) →
      (∀ i j, dist (θ i j) (θ' i j) ≤ δ) → displacement Q U θ ≤ displacement Q U θ' + C * √δ

end LanglandsGroupTheory.Hard
