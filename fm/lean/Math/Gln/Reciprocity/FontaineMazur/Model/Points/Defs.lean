import Gln.Reciprocity.FontaineMazur.Model.CentredPointBundle
import Gln.Reciprocity.FontaineMazur.Model.Defs

noncomputable section

open NumberField Filter Topology MetricLattice

namespace FontaineMazurTheory.Model

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]

structure ReceivesFamilies (E : Bundle Λ) (V : FieldDepths P F) (X : AdelicModel F) where
  Lim : (ℕ → X.M.Sub Unit) → E.Sub → Prop
  bot : Lim (fun _ => ⊥) ⊥
  top : Lim (fun _ => ⊤) ⊤
  sup : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun k => S k ⊔ T k) (S' ⊔ T')
  inf : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun k => S k ⊓ T k) (S' ⊓ T')
  tendsto_val : ∀ {S S'}, Lim S S' → Tendsto (fun k => val (S k)) (hyperfilter ℕ) (𝓝 (val S'))
  exists_lim : ∀ {S : ℕ → X.M.Sub Unit} {a : ℝ},
    (∀ᶠ k in hyperfilter ℕ, S k ∈ X.definableSubspaces Unit ∧ a * 2 ^ k ≤ X.deg (S k)) →
    ∃ S', Lim S S' ∧ S'.DegGE a
  tendsto_vol : ∀ 𝔭 {n : ℕ} {a : Fin (n + 1) → ℝ} {T : Fin (n + 1) → ℕ → X.M.Sub Unit}
    {T' : Fin (n + 1) → E.Sub} {S S'}, Antitone a → Monotone T' → T' 0 = ⊥ → (∀ i, Lim (T i) (T' i)) →
    Lim S S' → letI L := (X.lattices 𝔭).toIntegralStructure
    Tendsto (fun k => 𝔭.normalizedLogNorm * (volume L (2 ^ k * a ·) (shifted (T · k) (S k)) -
      volume L (2 ^ k * a ·) (shifted (T · k) ⊥)) / 2 ^ k) (hyperfilter ℕ)
      (𝓝 ((Finset.univ.inf' Finset.univ_nonempty fun i =>
        (T' i).cut (a 0 • V 𝔭 +ᵥ E.o) (a i • V 𝔭 +ᵥ E.o)).vol S'))

end FontaineMazurTheory.Model
