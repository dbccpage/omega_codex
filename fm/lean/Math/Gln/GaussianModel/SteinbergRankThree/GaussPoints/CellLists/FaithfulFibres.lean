import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {F F' : Lin} [Tensor F] [Tensor F'] {k : SubField F} {k' : SubField F'} {X Y : F.Sub Unit}

variable (k) in
def faithful : Filter (Fibre k) :=
  ⨅ (X : F.Sub Unit) (Y) (_ : k X) (_ : k Y), comap (fun B : Fibre k => exc (B.c X) (B.c Y)) (𝓝 (exc X Y))

theorem tendsto_faithful {α : Type*} {l : Filter α} {B : α → Fibre k} :
    Tendsto B l (faithful k) ↔ ∀ X Y : F.Sub Unit, k X → k Y → Tendsto (fun i => exc ((B i).c X) ((B i).c Y)) l (𝓝 (exc X Y)) := by
  simp only [faithful, tendsto_iInf, tendsto_comap_iff]; rfl

theorem tendsto_excess_faithful (x : k X) (y : k Y) : Tendsto (fun B : Fibre k => exc (B.c X) (B.c Y)) (faithful k) (𝓝 (exc X Y)) :=
  tendsto_faithful.1 tendsto_id X Y x y

theorem faithful_rk_inf (x : k X) (y : k Y) : Tendsto (fun B : Fibre k => rk (B.c X ⊓ B.c Y)) (faithful k) (𝓝 (rk (X ⊓ Y))) := by
  simpa [excess_eq_rank_sub_rank_inf₂, x] using (tendsto_excess_faithful x y).const_sub (rk X)

theorem faithful_finsetInf {I : Type*} (s : Finset I) {X : I → F.Sub Unit} (x : ∀ i, k (X i)) (y : k Y) :
    Tendsto (fun B : Fibre k => rk (B.c Y ⊓ s.inf fun i => B.c (X i))) (faithful k) (𝓝 (rk (Y ⊓ s.inf X))) := by
  induction s using Finset.cons_induction generalizing Y with
  | empty => simpa [y] using tendsto_const_nhds
  | cons i s _ h =>
    simp only [Finset.inf_cons, ← inf_assoc]
    have m : k (Y ⊓ X i) := Class.inf _ y (x i)
    refine (h m).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun B => ?_) (tendsto_sub_nhds_zero_iff.2 (faithful_rk_inf y (x i))))
    grw [Real.dist_eq, abs_rk_sub_le, dist_inf_inf, dist_self, dist_of_le (le_inf (B.c.mono m y inf_le_left) (B.c.mono m (x i) inf_le_right))]
    simp [m]

variable (e : SitedFieldEmbedding F F') (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, k X → k' (e X))

abbrev restrict (B : Fibre k') [KeepsPackings (B.c.comp (e.toPoint.toPPoint k) h)] : Fibre k := { κ := B.κ, c := B.c.comp (e.toPoint.toPPoint k) h }

variable {B : Fibre k'} [KeepsPackings (B.c.comp (e.toPoint.toPPoint k) h)]

abbrev Rat.restrict (y : B.Rat) : (B.restrict e h).Rat := ⟨y.x.comp e.toPoint, fun m => y.const (h m)⟩

abbrev Pt.restrict (z : B.Pt) : (B.restrict e h).Pt := { κ := z.κ, j := z.j, x := z.x.comp e.toPoint, const m := z.const (h m) }

abbrev Arc.restrict (w : B.Arc) : (B.restrict e h).Arc := @Arc.mk _ _ _ _ (w.toPt.restrict e h) w.valued w.trivial

end SteinbergRankThree.Gauss.Fibre
