import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace
import Gln.GaussianModel.Foundations.Motives.Reductions.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Graphs.Excess

namespace RankTwoForms.Arithmetic.Values
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Graphs Lin.Sub MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {a : ℝ}

theorem excTo_div (r : RegularPlace v) (p : 0 < a) (X Y : L.Sub ι) : excessUpToDepth X Y v a / a = exc (redAt v a X) (redAt v a Y) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [excTo_eq x y _ p.le, ← r.rk_imAt p, imAt_sup, imAt_sheaf _ _ x, imAt_sheaf _ _ y, exc, Spec.rk_eq]
  field_simp

theorem integral_rkAt {V : L.Div} (h : 0 ≤ V) (o : 0 < Maass.Reduction.ValuationRanks.Valuations.ord V v) (p : 0 < a) (f : Mat ι κ) (X : L.Sub ι) :
    ∫ s in 0..1, Maass.Remote.rkAt v (s * a) f X = exc (redAt v a X) (redAt v a (ker f)) := by
  have k : redAt v a (ker f) = ker f := by simp [redAt_comap]
  have := testAt_eq_redAt h o (div_pos p o) f X
  rw [testAt, mul_div_cancel₀ _ o.ne'] at this
  rw [k, excess_eq_rank_sub_rank_inf₂]
  linarith [rk_exact f (redAt v a X)]

theorem abs_excess_sub_le_dist {Ω : Lin} [Ranked Ω] (X X' Y : Ω.Sub ι) : |exc X Y - exc X' Y| ≤ dist X X' := by
  rw [abs_le, dist_eq_excess_add_excess]
  constructor <;> linarith [excess_triangle₄ X X' Y, excess_triangle₄ X' X Y, exc_nonneg X X', exc_nonneg X' X]

theorem abs_event_le {S : Set Site} {X Y R : L.Sub ι} {Q Q' Q'' : L.Sub Unit} {η δ : ℝ} (x : On S X) (y : On S Y) (q : On Sᶜ Q) (q' : On Sᶜ Q')
    (q'' : On Sᶜ Q'') (one : rk Q + rk Q' = 1) (lower : exc (X ⊓ Q.pow ι) R ≤ η) (upper : exc R (X ⊔ Q'.pow ι) ≤ η)
    (apart : rk (redAt v a Q ⊓ redAt v a Q') ≤ δ) (near : dist (redAt v a Q'') (redAt v a Q') ≤ δ) :
    |rk Q * exc (redAt v a X) (redAt v a Y) - exc (redAt v a R) (redAt v a (Y ⊔ Q''.pow ι))| ≤ η + 2 * Nat.card ι * δ := by
  have sup {X : L.Sub ι} {Q} (x : On S X) (q : On Sᶜ Q) : redAt v a (X ⊔ Q.pow ι) = redAt v a X ⊔ (redAt v a Q).pow ι := by
    simpa using redAt_sup_iff.2 ((redAt_inf_pow (v := v) (a := a) (On.indep_compl x q)).trans (by simp))
  replace lower := ((redAt v a).excess_spec_le ..).trans lower
  replace upper := ((redAt v a).excess_spec_le ..).trans upper
  rw [redAt_inf_pow (On.indep_compl x q)] at lower
  rw [sup x q'] at upper
  rw [sup y q'']
  have rank {Z : (Loc v a).Sub ι} (z : On S Z) : rk (Z ⊔ (redAt v a Q').pow ι) = rk Q * rk Z + rk ((redAt v a Q').pow ι) := by
    linear_combination rk_sup_add_inf Z ((redAt v a Q').pow ι) - rk_inf_pow_redAt z q' - rk Z * one
  replace x := on_redAt (v := v) (a := a) x
  replace y := on_redAt (v := v) (a := a) y
  have cut := rk_inf_pow_redAt x q
  replace apart : rk ((redAt v a Q).pow ι ⊓ (redAt v a Q').pow ι) ≤ Nat.card ι * δ := by rw [← pow_inf, rk_pow]; gcongr
  replace near : dist ((redAt v a Q'').pow ι) ((redAt v a Q').pow ι) ≤ Nat.card ι * δ := by rw [dist_pow]; gcongr
  generalize redAt v a X = X, redAt v a Y = Y, redAt v a R = R, (redAt v a Q).pow ι = P, (redAt v a Q').pow ι = P',
    (redAt v a Q'').pow ι = P'' at *
  have exact : exc (X ⊔ P') (Y ⊔ P') = rk Q * exc X Y := by
    rw [exc, ← sup_sup_distrib_right, rank ((On S).sup x y), rank y, exc]; ring
  have most : exc (X ⊔ P') (X ⊓ P ⊔ P') ≤ Nat.card ι * δ := by
    rw [excess_of_ge₂ (sup_le_sup_right inf_le_left _), rank x]
    linarith [rk_sup_add_inf (X ⊓ P) P', rk_mono (inf_le_inf_right P' (inf_le_right : X ⊓ P ≤ P))]
  have move (A B) : exc (Y ⊔ A) (Y ⊔ B) ≤ exc A B := by simpa using excess_sup_sup Y A Y B
  have drop : exc (X ⊓ P ⊔ P') (Y ⊔ P') ≤ exc (X ⊓ P) (Y ⊔ P') := by simpa [excess_eq_zero₂.2 le_sup_right] using excess_sup_le₂ (X ⊓ P) P' (Y ⊔ P')
  rw [dist_eq_excess_add_excess] at near
  rw [abs_le]
  constructor
  · linarith [excess_triangle₄ R (X ⊔ P') (Y ⊔ P'), excess_triangle₄ R (Y ⊔ P') (Y ⊔ P''), move P' P'', exc_nonneg P'' P', rk_nonneg (P ⊓ P')]
  · linarith [excess_triangle₄ (X ⊔ P') (X ⊓ P ⊔ P') (Y ⊔ P'), excess_triangle₄ (X ⊓ P) R (Y ⊔ P'), excess_triangle₄ R (Y ⊔ P'') (Y ⊔ P'), move P'' P',
      exc_nonneg P' P'']

end RankTwoForms.Arithmetic.Values
