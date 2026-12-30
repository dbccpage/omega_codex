import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.BezoutTransfer

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable [Datum] {K K' : Lin} [Tensor K] [Tensor K'] {𝒞 : Coords K} {j : SitedFieldEmbedding K K'}

theorem Measures.mono {l l'} (h : 𝒞.Measures l) (k : l' ≤ l) : 𝒞.Measures l' := h.imp fun _ h => ⟨h.1, h.2.mono fun _ h u v m => k (h u v m)⟩

@[simp] theorem measures_map {l} : (𝒞.map j).Measures l ↔ 𝒞.Measures l := by simp [Measures]

theorem HasLaw.map {Z Z' : GaussianFoundations.Flow} {W : Weil Z} {W' : Weil Z'} {σ : Action Z K} {σ' : Action Z' K'} (h : 𝒞.HasLaw W σ)
    (k : ∀ z' g y y', W'.Moves (z', g) y y' → ∃ z, W.Moves (z, g) y y' ∧ Z.pos z = Z'.pos z' ∧ ∀ X : K.Sub Unit, σ' z' (j X) = j (σ z X)) :
    (𝒞.map j).HasLaw W' σ' := fun a ε e => (h a ε e).mono fun _ h _ y y' m u => by
  obtain ⟨z, m, p, c⟩ := k _ _ _ _ m
  simpa [c, p] using h z y y' m u

variable [Complete K] [Complete K']

theorem IsAlgebraic.of_map [IsRich K] (h : (𝒞.map j).IsAlgebraic) (b : ∀ (ι : Type) [Fintype ι] [Nonempty ι], ∃ C > 0, ∃ k V,
    (∀ a, ∀ η > 0, 0 < k a η ∧ IsOpen (V a η) ∧ 0 ∈ V a η) ∧ ∀ Q, (𝒞.map j).Bezout ι C k V Q) : 𝒞.IsAlgebraic where
  even_sup a _ e := by simpa only [← Hom.map_sup, Emb.rk_eq] using h.even_sup a e
  bezout ι _ _ := by
    obtain ⟨C, p, k, V, v, b⟩ := b ι
    choose Q r _ using fun n => (rich_top (Ω := K)).packings.exists_uniform (Fin (n + 1)) Set.countable_empty
    exact ⟨C, p, k, V, Q, v, by simp [r], .of_map j (b _)⟩
  existsCountableSites a _ e := by simpa only [← SitedFieldEmbedding.map_perm, ← Hom.map_finsetInf, ← Hom.map_finsetSup, Emb.rk_eq] using h.existsCountableSites a e

variable (j) in
theorem IsAlgebraic.map (h : 𝒞.IsAlgebraic) : (𝒞.map j).IsAlgebraic where
  even_sup a _ e := by simpa only [← Hom.map_sup, Emb.rk_eq] using h.even_sup a e
  bezout ι _ _ := have ⟨C, p, k, V, _, v, r, b⟩ := h.bezout ι; ⟨C, p, k, V, _, v, by simp [r], b.map j⟩
  existsCountableSites a _ e := by simpa only [← SitedFieldEmbedding.map_perm, ← Hom.map_finsetInf, ← Hom.map_finsetSup, Emb.rk_eq] using h.existsCountableSites a e

end SteinbergRankThree.Separation.Coords
