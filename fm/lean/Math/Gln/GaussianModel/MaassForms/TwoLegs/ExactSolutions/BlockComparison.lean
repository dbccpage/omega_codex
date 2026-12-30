import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.Defs

namespace Maass.Legs
open GaussianFoundations Finset
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L]

@[simps] def Marked.line (X : Marked F L) (𝓑 : Blocks F L) (off : ∀ b, On 𝓑.sitesᶜ (X b)) (S : Finset F) (h : X.support ⊆ S) : 𝓑.Line :=
  ⟨S, X, off, X.neutral, not_imp_comm.1 fun n => h (X.mem_support.2 n)⟩

structure Blocks.HasSize (𝓑 : Blocks F L) (𝓦 : Wide τ F L) (β : ℝ) : Prop where
  finite : 𝓑.sites.Finite
  div_eq (v) : 𝓑.div v = β • 𝓦.div v
  scale_eq : 𝓑.scale = β * 𝓦.unit
  rk_sections {X : Marked F L} {Y : 𝓑.Line} {m : ℕ} (D : ℕ) : Y.mark = X → 0 < m → β * rk (Y.sections m D) = count 𝓦.toMatrices X (m * β) (D * β)
  le_step {X : Marked F L} {Y : 𝓑.Line} {m D : ℕ} {a t} : Y.mark = X → 0 < m → X a = ⊤ → (D + 1 + #X.support) * β < t →
    Y.step m a D ≤ step 𝓦.toMatrices X (m * β) a t
  step_le {X : Marked F L} {Y : 𝓑.Line} {m D : ℕ} {a t} : Y.mark = X → 0 < m → X a = ⊤ → t < (D - #X.support) * β →
    step 𝓦.toMatrices X (m * β) a t ≤ Y.step m a D

class HasBlocks : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) {β : ℝ} {S : Set Site} : 0 < β → S.Countable →
    ∃ 𝓑 : Blocks F L, Disjoint S 𝓑.sites ∧ 𝓑.HasSize 𝓦 β

end Maass.Legs
