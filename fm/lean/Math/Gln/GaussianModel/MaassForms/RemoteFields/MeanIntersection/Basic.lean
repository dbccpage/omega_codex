import Gln.GaussianModel.MaassForms.RemoteFields.Degeneration
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Basic

noncomputable section
namespace Maass.Remote.Average
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Places MeasureTheory Finset

section
variable {L K : Lin} [Tensor L] [Tensor K] {P : Spins} {Y : L.Sub Unit}

theorem antitone_prodOn (P : Spins) (Y : L.Sub Unit) : Antitone (prodOn P Y) := fun _ _ => inf_mono

theorem map_prodOn (j : SitedFieldEmbedding L K) (A) : j (prodOn P Y A) = prodOn P (j Y) A := by simp [prodOn, j.map_perm]

variable (o : On (P.sites {0}) Y) (A : Finset ℕ)
include o

theorem on_prodOn : On (P.sites A) (prodOn P Y A) := (On _).finsetInf fun n _ => P.on_mono (P.on_copy o n)

theorem move_prodOn (π : Equiv.Perm ℕ) : perm (P.move π) (prodOn P Y A) = prodOn P Y (A.image π) := by
  simp only [prodOn, Hom.map_finsetInf, P.move_copy o, inf_image, Function.comp_def]

theorem rk_prodOn : rk (prodOn P Y A) = rk Y ^ #A := by
  induction A using cons_induction with
  | empty => simp [prodOn]
  | cons n A k ih => rw [prodOn, inf_cons, ← prodOn, (P.indep (P.on_copy o n) (on_prodOn o A)).rk_inf, ih, Emb.rk_eq, card_cons, pow_succ']

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {J K : L.Place → ℝ} (X Z : L.Sub Unit)

def meet (J : L.Place → ℝ) (X Z : L.Sub Unit) : ℝ := ∫ v, J v * rk (val v X ⊓ val v Z)

theorem integrable_meet (i : Integrable J) : Integrable fun v => J v * rk (val v X ⊓ val v Z) :=
  i.mul_bdd (((continuous_const (y := rk X)).sub (continuous_exc_val_val X Z)).congr (by simp [excess_eq_rank_sub_rank_inf₂])).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _))

theorem meet_le_add (i : Integrable J) (p : 0 ≤ J) (Z') : meet J X Z ≤ meet J X Z' + (∫ v, J v) * dist Z Z' := by
  rw [meet, meet, ← integral_mul_const, ← integral_add (integrable_meet X Z' i) (i.mul_const _)]
  refine integral_mono (integrable_meet X Z i) ((integrable_meet X Z' i).add (i.mul_const _)) fun v => ?_
  simp only [← mul_add, inf_comm (val v X)]
  refine mul_le_mul_of_nonneg_left ((rk_le_rk_add_excess ..).trans (add_le_add le_rfl ?_)) (p v)
  exact (excess_inf_right_le ..).trans (((val v).excess_spec_le ..).trans (excess_le_dist₂ ..))

theorem meet_le_meet (i : Integrable J) (k : Integrable K) : meet J X Z ≤ meet K X Z + (∫ v, max (J v - K v) 0) * rk X := by
  have d : Integrable fun v => max (J v - K v) 0 * rk X := (i.sub k).pos_part.mul_const _
  rw [meet, meet, ← integral_mul_const, ← integral_add (integrable_meet X Z k) d]
  refine integral_mono (integrable_meet X Z i) ((integrable_meet X Z k).add d) fun v => ?_
  linarith [mul_le_mul (le_max_left (J v - K v) 0) ((rk_mono (inf_le_left (b := val v Z))).trans ((val v).rk_eq X).le) (rk_nonneg _) (le_max_right ..)]

end Maass.Remote.Average
