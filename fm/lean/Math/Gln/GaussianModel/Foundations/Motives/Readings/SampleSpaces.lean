import Gln.GaussianModel.Foundations.Motives.Readings.Defs

namespace GaussianFoundations.Motives
open Set ProbabilityTheory

structure GaussianModel (L : Lin) [World L] (ℓ : ℕ) (I : Type) where
  site : I ↪ Site
  gate : Finset I → Gate I (Fin ℓ) → Aut L
  gate_mul {T : Finset I} {γ δ} : GateOn T γ.1 → GateOn T δ.1 → gate T (γ * δ) = gate T γ * gate T δ
  q : Finset I → (I →₀ ℝ) → L.SubspaceFlag
  on_q {T : Finset I} {γ c} : GateOn T γ.1 → c.support ⊆ T → (gate T γ • q T c).In (On (site '' T) ·)
  neutral_q {T c} : c.support ⊆ T → (q T c).In (Neutral ·)
  law_q {T c} : c.support ⊆ T → (q T c).law = gaussianReal 0 (c.sum fun _ a => a ^ 2).toNNReal
  pair_q {T c c'} : c.support ⊆ T → c'.support ⊆ T → (q T c).pair (q T c') = c.sum fun i a => a * c' i
  gate_q {T : Finset I} {γ : Gate I (Fin ℓ)} {c c' : I →₀ ℝ} : GateOn T γ.1 → c.support ⊆ T → c'.support ⊆ T →
    (∀ τ x y, EqOn x y {i | τ ≤ c i} ↔ EqOn (γ.1 x) (γ.1 y) {i | τ ≤ c' i}) → gate T γ • q T c = q T c'
  d2_le {T A B : Finset I} {γ δ : Gate I (Fin ℓ)} : GateOn T γ.1 → GateOn T δ.1 → A ⊆ T → B ⊆ T →
    let k x := A.restrict (γ.1 x); let k' x := B.restrict (δ.1 x)
    (gate T γ⁻¹ • q T (ones A)).d2 (gate T δ⁻¹ • q T (ones B)) ≤ √(condEntropy k k') + √(condEntropy k' k)
  product {S T : Finset I} (d : Disjoint S T) : ∃ τ : Aut L, On (site '' (S ∪ T)) (Aut.graph τ) ∧
    ∀ {γ δ c c'}, GateOn S γ.1 → GateOn T δ.1 → c.support ⊆ S → c'.support ⊆ T →
      τ • (gate S γ • q S c + gate T δ • q T c') = gate (S.disjUnion T d) (γ * δ) • q (S.disjUnion T d) (c + c')

end GaussianFoundations.Motives
