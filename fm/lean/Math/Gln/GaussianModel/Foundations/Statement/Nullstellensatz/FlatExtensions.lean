import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.GaloisSymmetry

namespace GaussianFoundations.Nullstellensatz
open Galois Set

def FlatFamilyProperties : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ E : Extension K,
  (∀ V (B : Family V E.Ω) (S : Set Site), S.Countable → (∀ n a, On S (B n a)) →
    typeOver E.j B ∈ closure {τ | ∃ (F : Extension K) (C : Family V F.Ω), (∀ n a, On S (C n a)) ∧ Flat F.j C ∧ typeOver F.j C = τ} → Flat E.j B) ∧
  (∀ V (B : Family V E.Ω), Flat E.j B ∧ E.j.range.Swaps (⨆ n, ⨆ a, .single (B n a)) ↔
    ∃ (F : Extension K) (σ : SitedFieldEmbedding F.Ω E.Ω), σ.comp F.j = E.j ∧ F.IsFlat ∧ ∀ n a, σ.range (B n a)) ∧
  ∀ F : Extension E.Ω, (FlatExt E.j → FlatExt F.j → FlatExt (F.j.comp E.j)) ∧ (E.IsFlat → F.IsFlat → Extension.IsFlat ⟨F.Ω, F.j.comp E.j⟩) ∧
    ((F.j.comp E.j).range.IsGalois → E.IsFlat)

def FlatExtensionAmalgamation : Prop := ∀ (K : Lin) [Tensor K] [Complete K] (E F : Extension K), FlatExt E.j →
  ∃ (C : Extension F.Ω) (τ : SitedFieldEmbedding E.Ω C.Ω), τ.comp E.j = C.j.comp F.j ∧ (Rich F.Ω → FlatExt C.j ∧ (E.IsFlat → C.IsFlat))

def LieGaloisExtensionHypotheses : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G], NoSmallSubgroups G → ∀ (K : Lin) [Tensor K] [Complete K] (E : Extension K) (γ : Galois.Action G E.Ω),
    Rich K → γ.Faithful → γ.fixed = E.j.range → ∃ (P : Spins) (u : _), P.IsSpin E.j γ u

def FlatConstants : Prop := ∀ (K : Lin) [Tensor K] [Complete K] (E : Extension K) (g : Equiv.Perm Site) (Θ), FlatExt E.j → {s | g s ≠ s}.Countable →
  (∀ X : K.Sub Unit, turn Θ X = perm g X) → ∀ X : E.Ω.Sub Unit, turn (E.j Θ) X = perm g X

def FlatSecondClauseIsNeeded : Prop := ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (E : Extension K), Rich K ∧ FlatExt E.j ∧ ¬HasNoNewConstants E.j

def TimesExists : Prop := ∀ (K : Lin) [Tensor K] [Complete K] (y z : RankOneConstantFlag K) (c : ℝ), y.LawSupportedIn (Icc 0 c) → z.LawSupportedIn (Icc 0 c) →
  IsLeast {w : RankOneConstantFlag K | ∀ a ≥ 0, ∀ b ≥ 0, y a ⊓ z b ≤ w (a * b)} (times y z)

end GaussianFoundations.Nullstellensatz
