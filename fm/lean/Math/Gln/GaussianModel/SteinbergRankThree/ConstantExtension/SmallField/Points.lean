import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.LimitAtInfinity
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.GenericPoint

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow}

theorem eventually_isFlat (N : Cover Θ Z) : ∀ᶠ 𝔽 : SmallField N in atTop, IsFlat 𝔽 := by
  refine (eventually_hasLimitTypesAtInfinity N).mono fun 𝔽 h => ⟨fun {k} _ _ _ ξ => ?_, fun 𝓔 => ?_, fun 𝓔 j ξ base ι _ A a X => ?_⟩
  · let 𝒰 := Ultrafilter.of (cocompact Z)
    have far : Tendsto id 𝒰 (cocompact Z) := Ultrafilter.of_le _
    let σ := translated ξ
    have lim {ι : Type} [Finite ι] {A : L.Sub ι} (a : 𝔽.field A) (X) :
        Tendsto (fun z => rk (ξ (N.act z A) ⊓ X)) 𝒰 (nhds (rk (PartialFieldEmb.ulim 𝒰 σ A ⊓ udiag 𝒰 k X))) := by
      have := PartialFieldEmb.hasLim σ a
      rw [PartialFieldEmb.ultralimit_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
      exact tendsto_rk_ultralimit 𝒰 fun z => σ z A ⊓ X
    have stationary : Stationary (udiag 𝒰 k) (.ulim 𝒰 σ) := fun ι _ A a u X => by
      refine dist_eq_zero.1 (tendsto_nhds_unique ((lim (𝔽.act_mem u a) X).dist (lim a X)) ?_)
      simp only [N.act.apply_apply _ _ (𝔽.le a)]
      exact h (.id k) (.id k) (fun _ _ X _ _ => ⟨ξ X, rfl, rfl⟩) a X ((Homeomorph.mulLeft u).isClosedEmbedding.tendsto_cocompact.comp far) far
    obtain ⟨𝓔, base⟩ := stationary.exists_enlargement (e := ξ.restrict inf_le_left) fun _ _ _ _ n => by simp [σ, N.act.const _ n]
    exact ⟨_, _, inferInstance, 𝓔, fun _ _ _ _ _ => by rw [base]; rfl⟩
  · refine 𝓔.const.rich_range.swaps_iff_le_exchangeable.2 (𝓔.generate ▸ sup_le le_baseConstantPart (𝓔.old.range_le.2 fun _ _ A a => exchangeable_of_dist_turn_perm_lt fun g ε e => ?_))
    obtain ⟨Φ, c, -, -, d⟩ := 𝔽.swaps g ∅ Set.countable_empty (by simp) a ε e
    refine ⟨𝓔.old Φ, 𝓔.eq_const_base c.1 c.2 ▸ 𝓔.const.range_self _, ?_⟩
    rwa [← 𝓔.old.map_perm g a, ← 𝓔.old.map_turn c.1 a, 𝓔.old.dist_eq (𝔽.field.turn c.1 a) (𝔽.field.perm_mem g a)]
  · refine (tendsto_const_nhds.congr fun z => ?_).congr_dist (h 𝓔.const j (fun _ _ _ x n => ⟨_, 𝓔.eq_const_base x n, base x n⟩) a X tendsto_id tendsto_id)
    rw [← (𝓔.act z).rk_eq (𝓔.old A ⊓ _), Hom.map_inf, 𝓔.act_original z a, 𝓔.act_const]; rfl

end SteinbergRankThree.Constants.Small
