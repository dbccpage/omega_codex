import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.HeckeAction
namespace SteinbergForms.Definite.Wang
open GaussianFoundations.Ideles Forms
variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {N : ℕ} {k : (Full D)ˣ}

theorem exists_hecke (t : IsTest U e) (support : ∀ g, e (Full.toGc g) ≠ 0 → g ∈ Tests.silent ⊔ NormOneGroup.level D ∅ 1) (pos : N ≠ 0) (sub : Adelic.level D ∅ N ≤ U.group)
    (s : Full.Scalar k) (S : Finset (Place F)) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → (Full D)ˣ),
      (∀ i, g i ∈ ⨆ v ∉ S, (Addr.unitAt v (Finset.notMem_empty v)).range) ∧ ∀ φ ∈ ofLevel N, ∀ x, ∑ i, c i * act e φ.1 (x * g i) = act e φ.1 (x * k) :=
  Actual.Sign.exists_hecke t support pos sub s S

end SteinbergForms.Definite.Wang
