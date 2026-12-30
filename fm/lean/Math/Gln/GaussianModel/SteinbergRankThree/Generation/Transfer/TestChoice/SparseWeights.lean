import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Function Set
open scoped NNReal

theorem exists_eq_finprod {α : Type*} {S : Set α} {f : α → ℝ≥0} (h : (S ∩ mulSupport f).Subsingleton) (n : ∏ᶠ a ∈ S, f a ≠ 1) :
    ∃ a ∈ S, f a = ∏ᶠ a ∈ S, f a := by
  obtain ⟨a, m, e⟩ := exists_ne_one_of_finprod_mem_ne_one n
  exact ⟨a, m, by rw [← finprod_mem_inter_mulSupport, h.eq_singleton_of_mem ⟨m, e⟩, finprod_mem_singleton]⟩

variable [Datum] {S S' : Set Gt} {x : Point} {g g' : G} {y z : Hs} {𝕜 : Coef}

def nefTwistDegreeCost : ℕ := nef_points.choose + graphCostWidth

def gapSpread : ℝ≥0 := nef_points.choose_spec.choose ⊔ graphSpread

def edgeGap (S : Set Gt) (g g' : G) (y z : Hs) : ℝ≥0 := ∏ᶠ δ ∈ shift g g' ⁻¹' S, gap (unitMat δ • y) z

theorem finprod_gap_le_one {α : Type*} (S : Set α) (y : α → Hs) (z) : ∏ᶠ a ∈ S, gap (y a) z ≤ 1 :=
  finprod_mem_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ _ => gap_le_one ..

theorem edgeGap_smul (γ : Γ) : edgeGap S (γ • g) g' y z = edgeGap S g g' (γ⁻¹ • y) z := by
  simpa [edgeGap] using finprod_shift_smul (fun u r => ∏ᶠ _ : u ∈ S, r) γ 1 g g' (γ⁻¹ • y) z

theorem exists_eq_edgeGap (h : Sparse gapSpread S) (n : edgeGap S g g' y z ≠ 1) : ∃ δ, shift g g' δ ∈ S ∧ gap (unitMat δ • y) z = edgeGap S g g' y z :=
  exists_eq_finprod ((h.mono le_sup_right le_rfl).subsingleton g g' y z) n

theorem nef_edgeGap (h : Sparse gapSpread S) : Nef 𝕜 fun y => canon₂ y ^ nefTwistDegreeCost * edgeGap S g g' y.1 y.2 := by
  have k := nef_graphs.choose_spec.choose_spec 𝕜 (unitMat '' (shift g g' ⁻¹' S))
    (Set.Pairwise.image ((h.shift _ _).imp fun _ _ h z => (le_sup_left.trans le_sup_right).trans (h z)))
  simp only [finprod_mem_image (show Injective unitMat from Units.map_injective matL.injective).injOn] at k
  have c : Nef 𝕜 canon₂ := ((nef_canon 𝕜).comp (φ := Prod.fst) (by is_fn)).mul ((nef_canon 𝕜).comp (φ := Prod.snd) (by is_fn))
  simp only [nefTwistDegreeCost, pow_add, mul_assoc]; exact (c.pow _).mul k

theorem subsingleton_cellPoints (h : Sparse gapSpread S) : (cellPoints x S g ∩ mulSupport (gap · z)).Subsingleton := by
  obtain ⟨g₀, y, rfl⟩ := exists_place x
  refine (((h.mono le_sup_right le_rfl).subsingleton g₀ g y z).image (unitMat · • y)).anti fun y' ⟨⟨u, m, e⟩, n⟩ => ?_
  obtain ⟨δ, rfl, rfl⟩ := smul_place_eq_iff.1 e
  exact ⟨δ, ⟨m, n⟩, rfl⟩

theorem exists_eq_cellGap (h : Sparse gapSpread S) (n : cellGap x S g z ≠ 1) : ∃ y ∈ cellPoints x S g, gap y z = cellGap x S g z :=
  exists_eq_finprod (subsingleton_cellPoints h) n

theorem cellGap_le_cellGap (c : IsCompact S') (l : S ⊆ S') : cellGap x S' g z ≤ cellGap x S g z := by
  obtain ⟨R, m⟩ := exists_region z
  obtain ⟨R', -, h⟩ := exists_region_of_gap R
  rw [cellGap, ← finprod_mem_mul_sdiff' (cellPoints_mono l)
    ((finite_cellPoints x c (isCompact_singleton (x := g)) R').subset fun y k => ⟨h y z m k.2, g, rfl, k.1⟩)]
  exact mul_le_of_le_one_right' (finprod_gap_le_one _ id z)

theorem nef_of_subset_cellPoints (h : Sparse gapSpread S) (k : 𝕜.Has z) {Y} (l : Y ⊆ cellPoints (point z) S g) :
    Nef 𝕜 fun y => canon y ^ nefTwistDegreeCost * ∏ᶠ x ∈ Y, gap x y := by
  simp only [nefTwistDegreeCost, add_comm _ graphCostWidth, pow_add, mul_assoc]
  refine ((nef_canon 𝕜).pow _).mul (nef_points.choose_spec.choose_spec 𝕜 Y (((h.mono le_sup_left le_rfl).pairwise _ _).mono l) fun y m => ?_)
  obtain ⟨u, -, e⟩ := l m
  obtain ⟨δ, -, rfl⟩ := smul_point_eq_iff.1 e
  exact IsFn.has (f := (unitMat δ • ·)) (by is_fn) k

theorem nef_cellGap (h : Sparse gapSpread S) (k : 𝕜.Has z) : Nef 𝕜 fun y => canon y ^ nefTwistDegreeCost * cellGap (point z) S g y :=
  nef_of_subset_cellPoints h k le_rfl

theorem exists_mul_gap (h : Sparse gapSpread S) (k : 𝕜.Has z) {γ : Γ} (m : (G.toGt (γ • g))⁻¹ ∈ S) :
    ∃ a, Nef 𝕜 a ∧ a ≤ canon ^ nefTwistDegreeCost ∧ ∀ y, canon y ^ nefTwistDegreeCost * cellGap (point z) S g y = a y * gap z (γ • y) := by
  have m : γ⁻¹ • z ∈ cellPoints (point z) S g := ⟨_, m, by rw [← place_smul γ, smul_inv_smul, place]⟩
  refine ⟨_, nef_of_subset_cellPoints (g := g) h k (sdiff_subset (t := {γ⁻¹ • z})), fun y => mul_le_of_le_one_right' (finprod_gap_le_one _ id y), fun y => ?_⟩
  rw [cellGap, ← finprod_mem_mul_sdiff' (singleton_subset_iff.2 m) (subsingleton_cellPoints h).finite, finprod_mem_singleton,
    ← gap_sl_smul (Γ.toSL γ), ← Γ.smul_Hs, ← Γ.smul_Hs, smul_inv_smul]
  ring

end SteinbergRankThree.CoordinateGeneration
