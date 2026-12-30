import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.UnramifiedTaylorWilesBlock
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedRingPoints
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main

open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing IsLocalRing

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace ChangeOfWeight

theorem patchedRingHasInternalPoints_holds : ChangeOfWeight.T.PatchedRingHasInternalPoints := by
  intro l _ E m q k D U ex Q W hOk ψ
  change W.R.R →ₐ[OE E] Ql l at ψ
  refine ⟨Classicality.CurvePointIntegral.ptInt l E W.R ψ hOk.fd, fun K => ?_⟩
  obtain ⟨c, hc1, hc0, hc⟩ := LocalLiftingRing.pt_pow W.R ψ
  have hl : 0 < ‖(l : Ql l)‖ ^ K :=
    pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) K
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hl hc1
  let s : ∀ n, (W.Rn n).R → W.P.R := fun n => Function.surjInv (W.lim.surjn n)
  have hs : ∀ n x, W.π n (s n x) = x := fun n => Function.surjInv_eq (W.lim.surjn n)
  have hg := UltrafilterConstancy.good hOk.fd W.hπ W.lim N
  have key : ∀ n, (∀ p, W.π n p ∈ maximalIdeal (W.Rn n).R ^ N → W.π₀ p ∈ maximalIdeal W.R.R ^ N) →
      ∀ x x', x - x' ∈ maximalIdeal (W.Rn n).R ^ N →
      ‖ψ (W.π₀ (s n x)) - ψ (W.π₀ (s n x'))‖ ≤ ‖(l : Ql l)‖ ^ K := by
    intro n hn x x' hx
    rw [← map_sub, ← map_sub]
    refine (hc N _ (hn _ ?_)).trans hN.le
    rw [map_sub, hs, hs]
    exact hx
  refine ⟨fun n g => Matrix.of fun i j =>
    ⟨ψ (W.π₀ (s n (W.r n g i j))), AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (LocalLiftingRing.pt_le _ ψ _)⟩, ?_, ?_⟩
  · filter_upwards [hg] with n hn
    have hL := (W.glb n).1.lift
    refine ⟨?_, ?_⟩
    · obtain ⟨M, hM, hMc⟩ := hL.cont N
      refine ⟨M, hM, fun g hg' h hh i j => ?_⟩
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
      refine key n hn _ _ ?_
      have e : W.r n (g * h) = W.r n g * (W.r n h - 1) + W.r n g := by
        rw [hL.gh.hom g hg' h h1, mul_sub, mul_one, sub_add_cancel]
      rw [e, Matrix.add_apply, add_sub_cancel_right, Matrix.mul_apply]
      exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (hMc h h1 h2 x j)
    · intro P hP hout hQ g hg' h hh i j
      have e : W.r n (g * h) = W.r n g := by
        rw [hL.gh.hom g hg' h (Subgroup.mem_inf.1 hh).2, (W.glb n).1.unr P hP hout hQ h hh, mul_one]
      refine key n hn _ _ ?_
      rw [e, sub_self]
      exact Ideal.zero_mem _
  · intro a ha
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    obtain ⟨p, hp⟩ := W.lim.surj (W.L fun n => W.r n (a n) i j)
    have h0 : W.L ((fun n => W.r n (a n) i j) - fun n => W.π n p) ∈ maximalIdeal W.R.R ^ N := by
      rw [map_sub, hp, sub_self]
      exact Ideal.zero_mem _
    filter_upwards [hg, (W.lim.iff N _).1 h0] with n hn hd
    show ‖ψ (W.π₀ (s n (W.r n (a n) i j))) - ψ (W.L fun n => W.r n (a n) i j)‖ ≤ _
    rw [← hp, ← W.hπ, ← map_sub, ← map_sub]
    refine (hc N _ (hn _ ?_)).trans hN.le
    rw [map_sub, hs]
    exact hd

end ChangeOfWeight
