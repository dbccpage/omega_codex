import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Basic

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub Sheaf Filter Topology MeasureTheory Remote
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] (v : L.Place) (a : ℝ) (X Y : L.Sub ι)

def excessAtDepth₂ : ℝ := rk X - meetAt v a X Y

theorem excAt_eq_rkAt : excessAtDepth₂ v a X Y = rkAt v a (.fst + .snd) (X.prod Y) - rk Y := by unfold excessAtDepth₂ meetAt; ring
@[simp] theorem excAt_nonneg : 0 ≤ excessAtDepth₂ v a X Y := sub_nonneg.2 (meetAt_le_left ..)
theorem excessAtDepth_le_excess : excessAtDepth₂ v a X Y ≤ exc X Y := by rw [excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_le_meetAt ..) _
theorem exc_val_le_excessAtDepth : exc (val v X) (val v Y) ≤ excessAtDepth₂ v a X Y := by rw [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]; exact sub_le_sub_left (meetAt_le_rk_val ..) _
theorem monotone_excAt : Monotone (excessAtDepth₂ v · X Y) := fun _ _ l => sub_le_sub_left (antitone_meetAt v X Y l) _

@[fun_prop] theorem continuous_excAt {α : Type*} [TopologicalSpace α] {X Y : α → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => excessAtDepth₂ v a (X t) (Y t) := by unfold excessAtDepth₂; fun_prop

theorem excess_val_eq : exc (val v X) (val v Y) = rk ((val v (X.prod Y)).map (.fst + .snd)) - rk Y := by simp [exc, Lin.Sub.sup_eq_map]

theorem ae_excAt_zero : ∀ᵐ v : L.Place, excessAtDepth₂ v 0 X Y = exc (val v X) (val v Y) :=
  (ae_rkAt_zero (.fst + .snd) (X.prod Y)).mono fun v h => by rw [excAt_eq_rkAt, h, excess_val_eq]

theorem tendsto_excAt : Tendsto (excessAtDepth₂ v · X Y) (𝓝[>] 0) (𝓝 (excessAtDepth₂ v 0 X Y)) := by
  simp only [excAt_eq_rkAt, rkAt]
  exact ((((continuousWithinAt_tailOf _ (X.prod Y) v 0).mono Set.Ioi_subset_Ici_self).tendsto).const_sub _).sub_const _

variable {v a X Y} {b : ℝ}

theorem excessAtDepth₂_of_ge (l : Y ≤ X) : excessAtDepth₂ v a X Y = rk X - rk Y :=
  ((excessAtDepth_le_excess ..).trans (excess_of_ge₂ l).le).antisymm (by simpa [excess_of_ge₂ ((val v).mono l)] using exc_val_le_excessAtDepth v a X Y)

theorem excAt_eq (x : Bdl X) (y : Bdl Y) : excessAtDepth₂ v a X Y = Nat.card ι - rk Y - tail (sheaf X ⊔ sheaf Y) v a := by
  rw [excAt_eq_rkAt, rkAt_eq _ _ _ (Bdl.prod x y), sheaf_prod x y, ← Lin.Sub.sup_eq_map]; ring

theorem le_of_finiteHeight {f g : L.Sub ι → L.Sub ι → ℝ} (h : ∀ X Y, Bdl X → Bdl Y → f X Y ≤ g X Y)
    (c : Continuous fun p : L.Sub ι × L.Sub ι => f p.1 p.2 := by fun_prop) (d : Continuous fun p : L.Sub ι × L.Sub ι => g p.1 p.2 := by fun_prop) :
    ∀ X Y, f X Y ≤ g X Y := fun X Y =>
  (Degrees.dense.prod Degrees.dense).induction (P := fun p => f p.1 p.2 ≤ g p.1 p.2) (fun _ m => h _ _ m.1 m.2) (isClosed_le c d) (X, Y)

variable [Locals L] (r : RegularPlace v) (p : 0 < a)
include r p

theorem mul_excess_redAt (x : Bdl X) (y : Bdl Y) : a * exc (redAt v a X) (redAt v a Y) = lenTo (sheaf X ⊔ sheaf Y) v a - a * rk Y := by
  simp [← r.rk_imAt p, x, y, exc, mul_sub]

theorem exc_redAt_le_excessAtDepth : ∀ X Y : L.Sub ι, exc (redAt v a X) (redAt v a Y) ≤ excessAtDepth₂ v a X Y := le_of_finiteHeight fun X Y x y => by
  rw [← mul_le_mul_iff_right₀ p, mul_excess_redAt r p x y, excAt_eq x y]; linarith [lenTo_le (sheaf X ⊔ sheaf Y) v p.le]

theorem mul_excAt_le_excess_redAt (q : 0 ≤ b) (l : b ≤ 1) : ∀ X Y : L.Sub ι, (1 - b) * excessAtDepth₂ v (b * a) X Y ≤ exc (redAt v a X) (redAt v a Y) :=
  le_of_finiteHeight fun X Y x y => by
    have n := mul_nonneg q p.le
    rw [← mul_le_mul_iff_right₀ p, mul_excess_redAt r p x y, excAt_eq x y]
    linarith [le_lenTo_sub (sheaf X ⊔ sheaf Y) v n (mul_le_of_le_one_left p.le l), lenTo_sheaf y v n,
      lenTo_mono (le_sup_right (a := sheaf X) (b := sheaf Y)) v (le_refl (b * a))]

theorem rk_val_le_redAt {κ : Type} [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rk ((val v X).map f) ≤ rk ((redAt v a X).map f) := by
  refine Degrees.dense.induction (P := fun X => rk ((val v X).map f) ≤ rk ((redAt v a X).map f)) (fun X (x : Bdl X) => ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) X
  rw [← mul_le_mul_iff_right₀ p, ← imAt_sheaf v a x, ← imAt_map, r.rk_imAt p]
  refine le_trans ?_ (le_lenTo _ v p.le)
  gcongr; linarith [tail_le_share ((sheaf X).map f) v 0, share_map v f x]

end
end Maass.Reduction.Valuation
