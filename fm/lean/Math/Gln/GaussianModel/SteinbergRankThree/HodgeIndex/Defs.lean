import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {Pt : Type}

structure IsNew (k : SubField Ω) (Y : Pt → Ω.Sub Unit) : Prop where
  mem (y) : k (Y y)
  sites : ∃ S : Set Site, S.Countable ∧ ∀ y, On S (Y y)

structure Points (k F : SubField Ω) where
  Pt : Type
  generic : Ultrafilter Pt
  defect : ℝ → Ω.Sub Unit → (Pt → Ω.Sub Unit) → ℝ
  nonneg {s A Y} : 0 < s → F A → IsNew k Y → 0 ≤ defect s A Y
  mono {s s' A A' Y Y'} : 0 < s → s ≤ s' → F A → F A' → IsNew k Y → IsNew k Y' → (∀ᶠ y in generic, Y y ≤ Y' y) →
    defect s A Y ≤ defect s' A' Y' + exc A' A
  old {s B} : 0 < s → k B → defect s B (fun _ => B) = 0
  sup {s A Y Y'} : 0 < s → F A → IsNew k Y → IsNew k Y' → defect s A (Y ⊔ Y') ≤ defect s A Y + defect s A Y'
  inf {s A A' Y} : 0 < s → F A → F A' → IsNew k Y → defect s (A ⊓ A') Y ≤ defect s A Y + defect s A' Y
  copy {s A Y} (g) : 0 < s → F A → IsNew k Y → defect s (perm g A) (fun y => perm g (Y y)) ≤ defect s A Y
  multiple {s S A A' Y} : 0 < s → F A → F A' → IsNew k Y → On S A → (∀ y, On S (Y y)) → On Sᶜ A' →
    defect s (A ⊔ A') Y ≤ defect s A Y * exc ⊤ A'
  mul {s s' S A A' Y Y'} : 0 < s → 0 < s' → F A → F A' → IsNew k Y → IsNew k Y' → On S A → (∀ y, On S (Y y)) → On Sᶜ A' →
    (∀ y, On Sᶜ (Y' y)) → defect (s + s') (A ⊔ A') (Y ⊓ Y') ≤ defect s A Y * exc ⊤ A' + defect s' A' Y' * exc ⊤ A

def Points.HasVanishingSubspace {k F : SubField Ω} (P : Points k F) (X : Sys Ω) (s c ε : ℝ) : Prop :=
  ∃ Q N A Y, k Q ∧ Q ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ IsNew k Y ∧ (∀ y, Y y ≤ N) ∧ P.defect s A Y ≤ ε * exc N A ∧
    ∀ᶠ y in P.generic, exc N (Y y) ≤ c * exc N A

variable (Ω) in
structure Polarised where
  const : SubField Ω
  field : SubField Ω
  le : const ≤ field
  packings : const.HasPackings
  swaps : const.Swaps field
  Width : Sys Ω → ℝ → Prop
  width_over {X w} : Width X w → X.Over const field
  width_nonneg {X w} : Width X w → 0 ≤ w
  width_one : Width 1 0
  width_mono {X w w'} : Width X w → w ≤ w' → Width X w'
  width_mul {X Y w w'} : Width X w → Width Y w' → Width (X * Y) (w + w')
  pads : ℝ → Filter (Sys Ω × ℝ)
  pads_neBot {η} : 0 < η → (pads η).NeBot
  pad_width : ∃ C, ∀ η > 0, ∀ᶠ p in pads η, Width p.1 (C * η) ∧ 0 < p.2
  full {η δ} : 0 < η → 0 < δ → ∀ᶠ p in pads η, p.2 * (η ^ 2 - δ) ≤ p.1.hull const (p.2 * η ^ 2)
  bound {X w η η' σ Λ} (n : ℕ) : Width X w → 0 < η → 0 < η' → 0 < σ → σ ≤ 1 → 0 < Λ → ∀ᶠ q in pads η', ∀ᶠ p in pads η,
    (p.1 * q.1 ^ n * X).hull const (p.2 * Λ) ≤ p.2 * ((η + n * η' + w / σ) ^ 2 + σ * Λ)

variable (Ω) in
structure Variety extends Polarised Ω where
  points : Points const field
  cheap : ∃ C, ∃ᶠ ρ : ℝ in atTop, ∀ᶠ s in atTop, ∀ ε > 0, ∃ᶠ p in pads (ρ * s), points.HasVanishingSubspace p.1 s (C * p.2 * s ^ 2) ε
  dear : ∃ c > 0, ∃ ρ > 0, ∃ᶠ s in atTop, ∃ᶠ p in pads (ρ * s), ¬points.HasVanishingSubspace p.1 s (c * p.2 * s ^ 2) c

def Variety.IsSharp (V : Variety Ω) : Prop := ∃ β > 0,
  (∀ C > β, ∃ᶠ ρ : ℝ in atTop, ∀ ε > 0, ∀ s > 0, ∃ᶠ p in V.pads (ρ * s), V.points.HasVanishingSubspace p.1 s (C * p.2 * s ^ 2) ε) ∧
    ∀ c < β, ∃ ε > 0, ∃ ρ > 0, ∃ᶠ s in atTop, ∃ᶠ p in V.pads (ρ * s), ¬V.points.HasVanishingSubspace p.1 s (c * p.2 * s ^ 2) ε

structure Polarised.Finite (V : Polarised Ω) (X : Sys Ω) : Prop where
  «over» : X.Over V.const V.field
  covered : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G, V.Width G (C * n) ∧ Sys.Covers V.const ε G (X ^ n)

def Polarised.HasVolume (V : Polarised Ω) (X : Sys Ω) (v : ℝ) : Prop :=
  ∀ Λ, 0 ≤ Λ → ∀ ε > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m),
    |(p.1 * X ^ m).hull V.const (p.2 * m ^ 2 * Λ) / (p.2 * m ^ 2) - min v Λ| ≤ ε

end SteinbergRankThree.Hodge
