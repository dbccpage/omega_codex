import Gln.GaussianModel.SteinbergForms.FilledFibre.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Matrix
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

def Wall.mat (k : Fin 2) : SL(n, ℚ_[ℓ]) →* Matrix (Fin n) (Fin n) ℚ_[ℓ] where
  toFun b := if k = 0 then b.1 else (b⁻¹).1ᵀ
  map_one' := by simp
  map_mul' b c := by split <;> simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, transpose_mul]

instance : MulAction SL(n, ℚ_[ℓ]) (Wall n) where
  smul b l := ⟨l.side, Wall.mat l.side b *ᵥ l.form, fun e => l.ne_zero <| by
    simpa only [mulVec_mulVec, ← map_mul, inv_mul_cancel, _root_.map_one, one_mulVec, mulVec_zero] using congr(Wall.mat l.side b⁻¹ *ᵥ $e)⟩
  one_smul l := Wall.ext rfl (show Wall.mat _ 1 *ᵥ _ = _ by simp)
  mul_smul b c l := Wall.ext rfl (show Wall.mat _ (b * c) *ᵥ _ = Wall.mat l.side b *ᵥ Wall.mat l.side c *ᵥ _ by simp)

@[simp] theorem Wall.side_smul (b : SL(n, ℚ_[ℓ])) (l : Wall n) : (b • l).side = l.side := rfl
theorem Wall.form_smul (b : SL(n, ℚ_[ℓ])) (l : Wall n) : (b • l).form = Wall.mat l.side b *ᵥ l.form := rfl

structure Fibre.Toric (Y : Fibre n K) (G : Type) [Group G] where
  size : Fin 2 → ℝ
  size_pos (k) : 0 < size k
  ord_smul {l l' : Wall n} {c : ℚ_[ℓ]} : l'.side = l.side → l'.form = c • l.form → ∀ᶠ y in Y.large, Y.ord y l' = c.valuation * size l.side + Y.ord y l
  ord_add {l l' l'' : Wall n} : l'.side = l.side → l''.side = l.side → l''.form = l.form + l'.form →
    ∀ᶠ y in Y.large, min (Y.ord y l) (Y.ord y l') ≤ Y.ord y l''
  vertex (b : SL(n, ℚ_[ℓ])) (r : Fin 2 → Fin n → ℝ) : Y.Vertex
  metric_eq (b r k y) : (vertex b r).metric k y = ⨆ i, r k i - Y.ord y (b • .coord k i)
  height_eq (b r k i) : (vertex b r).height (.single (b • .coord k i) 1) = r k i
  vertex_zero : vertex 1 0 = Y.gauss
  graded (b r) : (vertex b r).Graded fun k i => b • .coord k i
  sections (b r) : (vertex b r).Sections
  limit (b r) : (vertex b r).Saturated
  lattice_le {b r b' r' D} {c : ℝ} : (∀ᶠ y in (vertex b' r').mean.full, (vertex b r).weight y D ≤ (vertex b' r').height D + c) →
    (vertex b r).lattice D ≤ twist (-c) ((vertex b' r').lattice D)
  concave (b r r' D) (c c' : ℝ) {t : ℝ} : t ∈ Set.Icc 0 1 → twist c ((vertex b r).lattice D) ⊓ twist c' ((vertex b r').lattice D) ≤
    twist (t * c + (1 - t) * c') ((vertex b (t • r + (1 - t) • r')).lattice D)
  move : G × SL(n, ℚ_[ℓ]) → Y.Pt → Y.Pt
  move_one : move 1 = id
  move_mul (g h y) : move (g * h) y = move h (move g y)
  tendsto_move (g) : Tendsto (move g) Y.large Y.large
  ord_move (g l) : ∀ᶠ y in Y.large, Y.ord (move g y) l = Y.ord y (g.2 • l) + (vertex g.2 0).metric l.side y
  move_mem {D a} (g) : a ∈ Y.forms D → a ∘ move g ∈ Y.forms (D.mapDomain (g.2 • ·))
  length_move {D a} (g b r s t) : a ∈ Y.forms D → (vertex (g.2 * b) r).length s t (a ∘ move g) = (vertex b r).length s t a

def Fibre.Toric.Ergodic {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (k : ℕ) (g : Fin (k + 1) → G), ∀ b r D, ∀ a ∈ Y.forms D, ∀ s t,
    (T.vertex b r).mean (fun y => |(∑ j, lenIn s t (a (T.move (g j, 1) y))) / (k + 1) - (T.vertex b r).length s t a|) ≤ ε * |t - s|

end SteinbergForms.Filling
