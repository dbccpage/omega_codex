import Gln.GaussianModel.MaassForms.Reduction.Defs
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Defs
import Gln.GaussianModel.Foundations.Integers.Basic

namespace Maass.Reduction
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Filter Topology MeasureTheory
noncomputable section

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} [Finite ι] (N : Cover Θ Z)

def aut (z : Z) : SitedFieldEmbedding N.field.lin N.field.lin := (N.field.toLin.comp (N.act z) fun _ _ _ => N.act.mem z).toSitedFieldEmbedding

@[simp] theorem incl_aut (z) (X : N.field.lin.Sub ι) : N.field.incl (aut N z X) = N.act z (N.field.incl X) := by simp [aut, N.act.mem]

class LargePrimes : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {ι : Type} [Finite ι] {X Y : L.Sub ι} {ε : ℝ} :
    N.field X → N.field Y → 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (Ω : Lin) [Tensor Ω] (ξ : Galois.Point L Ω) (z : Z),
      (∀ (κ : Type) [Finite κ] (A B : L.Sub κ), Neutral A → Neutral B → ξ (A ⊓ B) = ξ A ⊓ ξ B) → (∃ s t, ξ (Θ.A s) ≠ ξ (Θ.A t)) → Z.pos z = Real.log p →
      (∀ (κ : Type) [Finite κ] (A : L.Sub κ), N.field A → ξ (N.act z A) = ξ A) → ∀ u, exc X Y ≤ exc (ξ (N.act u X)) (ξ (N.act u Y)) + ε

variable [Sheaves L] [Places L]

structure Coarse (v : L.Place) (𝒰 : Ultrafilter ℕ) where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  ρ : Galois.Point (FieldUltrapower 𝒰 N.field.lin) k
  onto : Onto ρ
  tendsto_rk {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → N.field.lin.Sub ι) :
    Tendsto (fun a => limUnder 𝒰 fun n => Remote.rkAt v a f (N.field.incl (X n))) (𝓝[>] 0) (𝓝 (rk ((ρ (ulim 𝒰 X)).map f)))

attribute [instance] Coarse.tensor Coarse.complete Coarse.rich

variable {N} in
structure Coarse.Typical {v : L.Place} {𝒰 : Ultrafilter ℕ} (c : Coarse N v 𝒰) (z : Z) (S : Set (N.field.lin.Sub Unit)) : Prop where
  excessEq₂ {X Y} (u u') : X ∈ S → Y ∈ S → exc (c.ρ (udiag 𝒰 _ (aut N u X))) (c.ρ (udiag 𝒰 _ (aut N u' Y))) =
    exc (val v (N.act u (N.field.incl X))) (val v (N.act u' (N.field.incl Y)))
  period {X} (u) : X ∈ S → c.ρ (udiag 𝒰 _ (aut N z (aut N u X))) = c.ρ (udiag 𝒰 _ (aut N u X))
  typicalExcessLe {ι : Type} [Finite ι] (X Y : N.field.lin.Sub ι) :
    exc (val v (N.field.incl X)) (val v (N.field.incl Y)) ≤ exc (c.ρ (udiag 𝒰 _ X)) (c.ρ (udiag 𝒰 _ Y))
  induces : ∃ σ', Induces c.ρ ((aut N z).upow 𝒰) σ'
  langton : Langton c.ρ ((udiag 𝒰 N.field.lin ·) '' S)

class Valuations : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {S} {𝒰 : Ultrafilter ℕ} :
    TopologicalSpace.IsSeparable S → ↑𝒰 ≤ (atTop : Filter ℕ) → ∀ p : Nat.Primes, ∀ᵐ v ∂placesOver Θ.primes p,
      ∀ z ∈ N.act.periods v, Z.pos z = Real.log p → ∃ c : Coarse N v 𝒰, c.Typical z S

end
end Maass.Reduction
