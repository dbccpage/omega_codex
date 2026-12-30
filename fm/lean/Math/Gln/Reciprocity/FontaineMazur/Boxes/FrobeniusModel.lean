import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Barycentre

noncomputable section

open Real FontaineMazurTheory.Traces
open scoped BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {Ω : Type} [Finite Ω] [Nonempty Ω]

variable (Γ) in
structure FrobeniusSetting where
  bad : Finset ℕ
  IsFrob : ℕ → Γ → Prop
  prime_of_isFrob : ∀ {p φ}, IsFrob p φ → p.Prime
  good_of_isFrob : ∀ {p φ}, IsFrob p φ → p ∉ bad
  chebotarev : Subgroup Γ → ℕ
  exponent : ℕ

structure IsMarking (P : Points) (level : Subgroup Γ) (c Λ : ℝ) (z : ℝ → Γ → P.Point Ω) : Prop where
  two_le : 2 ≤ c
  le : c ≤ Λ
  log_le : log Λ ≤ c
  invariant : ∃ H : Subgroup Γ, H.Normal ∧ level ≤ H ∧ log H.index ≤ c ∧
    ∀ k ∈ H, ∀ u g, z u (k * g) = z u g
  symmetric : ∃ H : Subgroup Γ, level ≤ H ∧ H.index ≤ Λ ∧
    ∀ k ∈ H, ∃ σ : Equiv.Perm Ω, ∀ u g, z u (k * g) = P.relabel σ (z u g)
  tame : ∀ u g, P.IsTame Λ (z u g)
  continuous : ∃ J : Finset ℝ, (J.card : ℝ) ≤ Λ ∧ ∀ u u', 0 ≤ u → u ≤ u' → u' < 1 →
    (∀ t ∈ J, t ∉ Set.Icc u u') → ∀ g, dist (z u g) (z u' g) ^ 4 ≤ Λ * (u' - u)

variable (Γ) in
structure FrobModel extends Model where
  frob : ∀ {p}, Place p → Γ

def FrobModel.centre (S : FrobModel Γ) (z : ℝ → Γ → S.Point Ω) (b X : ℝ) (γ : Γ) : S.Point Ω :=
  S.barycentre (fun p v => z (log p - log X) (γ⁻¹ * S.frob v)) 1 b X

theorem FrobModel.isBarycentre_centre (S : FrobModel Γ) (z : ℝ → Γ → S.Point Ω) {b X : ℝ} (hb : 0 < b)
    (hX : 0 < X) (γ : Γ) : S.IsBarycentre (window 1 X) (b * X)
      (fun p v => z (log p - log X) (γ⁻¹ * S.frob v)) (S.centre z b X γ) := S.isBarycentre _ _ hb hX

open Classical in
structure FrobeniusSetting.Stage (W : FrobeniusSetting Γ) extends FrobModel Γ where
  [hasReadings : toModel.HasReadings]
  level : Subgroup Γ
  [normal : level.Normal]
  [finiteIndex : level.FiniteIndex]
  isFrob : ∀ {p : ℕ}, p.Prime → p ∉ W.bad → ∀ v : Place p, W.IsFrob p (frob v)
  equidistributed : ∀ (H : Subgroup Γ) [H.Normal], level ≤ H → ∀ (g : Γ) {Λ w X : ℝ}, 2 ≤ Λ →
    Λ ^ W.chebotarev H ≤ X → 0 ≤ w →
    |toModel.integral (window w X) (fun _ v => if g⁻¹ * frob v ∈ H then 1 else 0) - w / H.index| ≤ Λ⁻¹
  le_share : ∀ (H : Subgroup Γ) [H.Normal], level ≤ H → ∀ {p : ℕ} {φ : Γ}, W.IsFrob p φ →
    (H.index : ℝ)⁻¹ ≤ 𝔼 v : Place p, if φ⁻¹ * frob v ∈ H then 1 else 0
  congruent : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {z : ℝ → Γ → Point Ω} {c Λ : ℝ},
    IsMarking toPoints level c Λ z → ∀ {b X δ : ℝ}, 0 < b → Λ ^ W.exponent ≤ X → 0 < δ →
    δ * c ^ W.exponent ≤ b * X → ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : Place q → Γ),
    𝔼 v, (toModel.atDepth v δ).dis (toFrobModel.centre z b X (γ v))
      (toFrobModel.centre z b (q ^ j * X) (frob v ^ j * γ v)) ≤ Λ⁻¹

attribute [instance] FrobeniusSetting.Stage.hasReadings FrobeniusSetting.Stage.normal FrobeniusSetting.Stage.finiteIndex

end FontaineMazurTheory.Boxes
