import Gln.GaussianModel.RankTwo.Points.Grid.RowRuleTransfer
import Gln.GaussianModel.RankTwo.Points.Rows.Main
import Gln.GaussianModel.RankTwo.Points.Levels.Main

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Grid

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {V V' : Samp F.K F.Pt} {X : Sys Ω} {a : ℝ}

variable (F) in
theorem Far.carries : F.Carries F.gaussRows := fun _ _ _ h => h.bezout.grids

theorem Levels.ColumnsFromRows.rowBound (c : Levels.ColumnsFromRows (levels W) R F X) (e : F.Embeds R f) (g : (F.sample R f).IsGeneric F.w)
    (v : (F.sample R f).Evaluates F.w (sysOver S f X) V) (v' : (F.sample R f).Evaluates F.w (sysOver S f (S.mirror.sysMap X)) V')
    (h : F.grids.RowBound V' a) : F.grids.swap.RowBound V a := by
  refine (c e g v fun U u => ?_).rowBound
  obtain ⟨N, A, B, _, b, x, rfl⟩ := v'
  obtain ⟨B', _, b', rfl⟩ := Sample.evaluates_iff.1 (x ▸ u)
  obtain ⟨⟨p, s, k⟩, p', s', k'⟩ := And.intro (Samp.exists_perm N B) (Samp.exists_perm N B')
  refine rowRule (g := p * p'⁻¹) h (by simp only [Samp.mean_rank_sampled]; exact (g.share_eq b' N).trans (g.share_eq b N).symm) (by simp [s, s', ← perm_mul]) ?_
  refine le_antisymm (.trans (F.w.mono fun z => ?_) ((g.mean_dist b b').trans (dist_self _)).le) (F.w.nonneg fun _ => dist_nonneg)
  rw [k, k', ← perm_mul, inv_mul_cancel_right, Emb.dist_eq]; exact (dist_inf_inf ..).trans (by simp)

variable (R) in
theorem typical_columns_plain [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Levels.Reciprocal Θ Y.toRules] [Levels.SmallExcess Y.toRules]
    (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w →
      ∀ s, F.grids.swap.RowBound ((F.sample R f).plain s) (Member.degree s 1) :=
  (Levels.typical_columns_prod (levels W) R same).mono fun F c f e g s =>
    have rank : ((F.sample R f).plain (s.map Member.mirror)).rank = fun _ => (1 / 2) ^ s.card := funext fun _ => (Sample.rank_plain ..).trans (by simp)
    (c s).rowBound e g (Sample.evaluates_plain _ _ s) (by rw [S.mirror_prod]; exact Sample.evaluates_plain ..) <|
      Component.Grids.Gauss.Bezout.rowBound (F.carries _ _ (by
        simpa [rank] using F.algebraic_plain F.typicalPt R f (s.map Member.mirror)))
        (by simp [rank])

end RankTwoForms.Points
