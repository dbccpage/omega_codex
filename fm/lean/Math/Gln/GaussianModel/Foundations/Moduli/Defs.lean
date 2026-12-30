import Gln.GaussianModel.Foundations.Statement.Germs

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Places

namespace SmoothCurve
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Ω : Lin} [Tensor Ω] (c : SmoothCurve L)
  {ι : Type} [Finite ι]

def self : c.Valued L := c.embed ((SitedFieldEmbedding.id L).toPartialFieldEmb _)

@[simp] theorem self_apply (X : L.Sub ι) : c.self X = X := rfl
@[simp] theorem embed_apply (σ : PartialFieldEmb c.field Ω) (X : L.Sub ι) : c.embed σ X = σ X := rfl
@[simp] theorem shift_apply (ξ) (x : c.Valued Ω) (X : L.Sub ι) : c.shift ξ x X = x (c.flow ξ X) := rfl
@[simp] theorem extend_apply {Ω' : Lin} [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (x : c.Valued Ω) (X : L.Sub ι) : c.extend j x X = j (x X) := rfl
@[simp] theorem consts_apply {X : L.Sub ι} : c.consts X ↔ c.C X := .rfl
@[simp] theorem field_apply {X : L.Sub ι} : c.field X ↔ c.Alg X := .rfl
theorem consts_le : c.consts ≤ c.field := fun _ _ _ => c.alg_of_const

def SameTangent [Complete Ω] (c' : SmoothCurve L') (q : ℝ) (x : c.Valued Ω) (x' : c'.Valued Ω) : Prop :=
  ∀ ε > 0, ∀ᶠ s in c.stages ×ˢ c'.stages, (c.tripod s.1 x).Close ε ((c'.tripod s.2 x').rescale q)

structure Flowing (F : SubField L) : Prop where
  consts_le : c.consts ≤ F
  le : F ≤ c.field
  flow {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} : F X → F (c.flow ξ X)
  moves : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι) (ξ : ℝ), F X ∧ c.flow ξ X ≠ X

def Rigid : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.Alg X → ∀ ε > 0, ∃ ℓ : ℝ, ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (x x' : c.Valued Ω),
  (∀ ⦃κ : Type⦄ [Finite κ] (C : L.Sub κ), c.C C → x C = x' C) → c.IsRegular x → c.IsRegular x' → c.Free ℓ x → c.Free ℓ x' →
    c.SameTangent c 1 x x' → ∃ ξ, dist (x (c.flow ξ X)) (x' (c.flow ξ X)) ≤ ε

end SmoothCurve

class Transitive : Prop where
  out : ∀ ε > 0, ∃ δ > 0, ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (ι κ μ : Type) [Finite ι] [Finite κ] [Finite μ]
    (U : Rough Ω ι) (V : Rough Ω κ) (W : Rough Ω μ), (⊤ : SubField Ω).HasPackings →
      U.Close δ U → V.Close δ V → W.Close δ W → U.Close δ V → V.Close δ W → U.Close ε W

class Converges : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {ℓ ε : ℝ} (ξ : ℝ) : 0 < ℓ → 0 < ε → ∀ᶠ s in c.stages ×ˢ c.stages,
    ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (x : c.Valued Ω), c.IsRegular x → c.Free ℓ x →
      (c.tripod s.1 x).Close ε ((c.tripod s.2 (c.shift ξ x)).rescale (Real.exp ξ))

class PrimePowers : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {ℓ : ℝ} : c.IsRegular x →
    Flow.line.HasLength (c.periods x) ℓ → ∃ p n : ℕ, p.Prime ∧ ℓ = Real.log (p ^ n)

class InfinitelyMany : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) : {p | c.HasChar p}.Infinite

class Finiteness : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {F : SubField L} : c.Flowing F → Integers.FiniteOver F c.field

class HasSubbundlesInSubfields : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {F : SubField L} : c.Flowing F →
    ∃ (B : L.Sub Unit) (ξ : ℝ), F B ∧ Bdl B ∧ c.flow ξ B ≠ B

class HasSubcurves : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {F : SubField L} {B : L.Sub Unit} {ξ : ℝ} : c.Flowing F → F B → Bdl B →
    c.flow ξ B ≠ B → ∃ c' : SmoothCurve L, c'.field ≤ F ∧ c.Covers c' ∧ (∃ q > 0, c'.SameTangent c q c'.self c.self) ∧ ∀ p, c'.HasChar p → c.HasChar p

class Counted : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) : c.Rigid → c.AlmostAllPrimes

end GaussianFoundations.Moduli
