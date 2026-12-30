import Gln.Reciprocity.FontaineMazur.Registers.Point
import Gln.Reciprocity.FontaineMazur.Traces.Model

noncomputable section

open Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

open Registers Registers.Point

variable {Λ : DepthSpace} (G : Ground Λ) [Registers G]

@[reducible] def Ground.points : Traces.Points where
  Point Ω _ _ := Point G Ω
  relabel := Point.relabel
  relabel_relabel e e' x := ext_read fun P => by simp only [relabel_read]; rfl
  inner_relabel e x y := inner_read x y _
  sum := Point.sum
  relabel_prodCongr e e' x y := ext_read fun P => by
    simp only [relabel_read, sum_read, Equiv.prodCongr_symm, Placement.fst_map_prodCongr,
      Placement.snd_map_prodCongr]
  relabel_prodAssoc {A B C} _ _ _ _ _ _ x y z := ext_read fun P => by
    have zero (x : Point G A) (y : Point G B) :
        ⟪z.read P.snd.snd, x.read P.fst ∔ y.read P.snd.fst⟫ = 0 := by
      have := inner_read_fst_snd (sum x y) z (P.map (Equiv.prodAssoc A B C).symm)
      rw [sum_read, inner_comm] at this
      exact this
    simp only [relabel_read, sum_read]
    refine coneAdd_assoc_of_additive (x := x.read P.fst) (y := y.read P.snd.fst) (z := z.read P.snd.snd) ?_
    have hx := zero x 0
    have hy := zero 0 y
    simp only [zero_read, coneAdd_zero, zero_coneAdd] at hx hy
    rw [zero, hx, hy, add_zero]
  relabel_prodComm x y := ext_read fun P => by
    simp only [relabel_read, sum_read]
    exact coneAdd_comm (x.read P.snd) (y.read P.fst)
  inner_sum x y x' y' := by
    rw [← inner_filt, filt_sum, filt_sum, Tensor.inner_sum_sum]; simp
  whole Ω _ _ := block G Ω 1
  neg Ω _ _ := block G Ω (-1)
  isOpposite Ω _ _ := Point.ext (isOpposite_placement _)
  splits := Point.splits
  norm_whole_sq Ω _ _ := by
    have := Fintype.ofFinite Ω
    rw [← info_id, Nat.card_eq_fintype_card]
    exact (Placement.std Ω 0).uniform.norm_info_sq (X := RealFiltration G.Sub)
  relabel_whole e := ext_read fun P => by simp only [relabel_read, block_read, Placement.block_map]
  sum_whole A B _ _ _ _ := ext_read fun P => by simp only [sum_read, block_read, point_block_prod P]
  carries e c h := by
    rw [← (Point.isConeEmbedding_read ((Placement.std _ 0).map e)).isometry.dist_eq]
    have := dist_info_le (G := G) (Z := Prod.fst) (Z' := fun x => (e x).1) c h
    simp only [← info_id, sum_info_zero, relabel_read, Placement.map_map, Equiv.self_trans_symm, info_read]
    exact this

end FontaineMazurTheory
