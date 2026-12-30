import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Defs

namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois HardSubspace₂ Equiv

def SmallDisplacement : Prop :=
  ∀ {K Ω : Lin} [Tensor K] [Tensor Ω] [Complete Ω] {J A β : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] {kind : A → Bool}
    (𝔊 : Geometry Ω fun v : J × A => kind v.2) {N : ℕ} (𝓗 : HardSubspace K N) (e : SitedFieldEmbedding K Ω) {j₀ : J} {G : β → Ω.Sub (Unit ⊕ Unit)} {n : ℕ} {δ : ℝ}
    {S : Set Site} (g : Fin 𝓗.R → Perm Site) (pos : Fin 𝓗.R → J) (label : Fin 𝓗.R → β) (θ : Fin 𝓗.R → Fin 𝓗.R → Laurent.Op Ω) (Ψ : Laurent.Op Ω),
    (∀ X : K.Sub Unit, 𝔊.Dep ∅ (e X)) → (∀ b, IsChart (G b) ∧ 𝔊.Dep {v | v.1 = j₀} (G b) ∧ On S (G b)) →
    𝔊.FewPoints j₀ G (2 ^ n) δ → δ ≤ 1 / 𝓗.L → (2 ^ n) ^ Fintype.card A ≤ 𝓗.m → (𝓗.R + 2) * (2 ^ n + 1) ≤ Fintype.card J →
    S.Countable → (∀ j, Disjoint 𝓗.S₀ (g j '' S)) → (Pairwise fun j j' => Disjoint (g j '' S) (g j' '' S)) → pos.Injective → (∀ i, pos i ≠ j₀) →
    (∀ i j, (θ i j).graph = perm (g j) (𝔊.rename (toRows kind j₀ fun _ => pos i) (G (label j)))) →
    IsMixture (𝓗.Q.image e.toEmb) (fun π => (List.ofFn fun i => θ i (π i)).prod) Ψ →
    N * Real.log 𝓗.L * dist (turn Ψ.graph (e 𝓗.U)) (e 𝓗.U) ≤ 𝓗.η

end Maass.Anchored
