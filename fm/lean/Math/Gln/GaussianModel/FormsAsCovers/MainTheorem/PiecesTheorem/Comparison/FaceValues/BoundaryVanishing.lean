import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.CellTests

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices
open Grand.Limit Filter Strong
open Fibres (polars)

variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs) (k : Option (Fin 2)) (y : ℝ)

theorem grows_scaledDominatedCellTests {K} (pos : 0 ≤ K) (c H) : Strong.Grows (C.scaledDominatedCellTests a k y K c H) := fun _ _ cv =>
  Set.image_mono fun _ m χ b b0 all => m χ b b0 fun τ o => all τ ((C.grows_all a k y H).corners pos cv o)

theorem eventually_cellEdge (K) {z : Fin 2 → C.T.P → ℝ} (cv : ∀ i, IsConvex (z i)) (pos : ∀ i, 0 ≤ z i) :
    ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = C.poles → ∀ c > 0, Strong.HasNorm C.top (C.scaledDominatedCellTests a k y K c H) 0 {C.onSides z k} b 0 := by
  have each (i) (e : k.getD i = i) := And.intro (C.fades_allDensities a k y e (cv i)) (And.intro ((C.lifting_place i).pulls (cv i)) (show 0 ≤ z i ∘ C.place i from (pos i <| C.place i ·)))
  obtain ⟨fades, convex, nonneg⟩ : HasSmallNormOnCover C.top C.poles (C.onSides z k) (C.allDensities a k y) ∧ IsConvex (C.onSides z k) ∧ 0 ≤ C.onSides z k := by
    cases k
    exacts [⟨(each 0 rfl).1.add (each 1 rfl).1, (each 0 rfl).2.1.add (each 1 rfl).2.1, add_nonneg (each 0 rfl).2.2 (each 1 rfl).2.2⟩, each _ rfl]
  filter_upwards [fades.hasNorm C.hasTheta_top C.poles_nonneg ((C.lifting_place 0).pulls C.convex_poles) (Tests.Space.mem_div convex) nonneg, C.eventually_full_all a k y]
    with H norm full big b e c c0
  replace norm := (norm big (C.grows_all a k y H) full e).corners le_rfl K
  rw [zero_mul] at norm
  refine mul_zero c ▸ Strong.HasNorm.scaled (𝒯 := dominatedTests _) (fun r r0 ω p ε ε0 => (norm r r0 p ε ε0).mono fun _ l => l.mono ?_) c0
  intro N le Y R _ _ _ E h m o has s on τ mem
  exact mem _ _ (by simpa using mul_nonneg ε0.le s.nonneg) (le o has s on)

end FormsAsCovers.Summit.Main.Choices
