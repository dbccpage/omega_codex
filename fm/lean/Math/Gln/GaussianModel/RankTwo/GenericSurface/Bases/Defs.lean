import Gln.GaussianModel.RankTwo.GenericSurface.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

def IsPieceOf (k : SubField Ω) (O X : Sys Ω) : Prop := ∃ C' C N A, k C' ∧ k C ∧ C' ≤ C ∧ C ≤ N ∧ sys N A = X ∧ sys C (A ⊔ C') = O

def layerOf [Complete Ω] (k : SubField Ω) (X : Sys Ω) (ν ν' : ℝ) : Sys Ω :=
  sys (minimiser k ν X.source X.kernel) (X.kernel ⊔ minimiser k ν' X.source X.kernel)

def Member.total (s : Multiset Member) : ℝ := (s.map Member.size).sum

def Member.weight (s : Multiset Member) : ℝ := (s.map fun m => m.size * Lattices.size m.g).sum

structure _root_.Maass.Variety.IsBaseAt (V : Variety Ω (Fin 2)) (t : Finset (Sys Ω)) (y z ε : ℝ) (O : Sys Ω) (κ : ℝ) : Prop where
  «over» : O.Over V.const V.field
  pos : 0 < κ
  one_le : 1 ≤ κ * z ^ 2
  tilt (i) : ∀ Λ ≥ 0, (V.height i).tilt O Λ ≤ z
  lower {X : Sys Ω} {a : Fin 2 → ℝ} {Λ} : X.Over V.const V.field → (∀ i, 0 < a i ∧ a i ≤ y) → 0 ≤ Λ → V.hull X a Λ ≤ (O * X).hull V.const (Λ * κ) / κ + ε * Λ
  upper {X : Sys Ω} {a : Fin 2 → ℝ} {Λ} : X ∈ t → X.Over V.const V.field → (∀ i, z ≤ a i) → 0 ≤ Λ → (O * X).hull V.const (Λ * κ) / κ ≤ V.hull X a Λ + ε * Λ

def _root_.Maass.Variety.HasBases [Complete Ω] (V : Variety Ω (Fin 2)) (prod : Multiset Member → Sys Ω) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ z > 0, ∀ t, ∃ s s' ν ν' κ, Member.weight (s + s') ≤ z ∧ 0 < ν ∧ ν < ν' ∧ ν' ≤ (1 + ε) * ν ∧
    c * (prod s).rank ≤ (layerOf V.const (prod s) ν ν').rank ∧ V.IsBaseAt t (c * z) z ε (layerOf V.const (prod s) ν ν' * prod s') κ

namespace GenericSurface
variable [Complete Ω] (S : GenericSurface Ω)

def HasBases : Prop := S.variety.HasBases S.prod

end GenericSurface
end RankTwoForms
