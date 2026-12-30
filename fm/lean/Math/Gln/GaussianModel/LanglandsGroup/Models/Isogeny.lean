import Gln.GaussianModel.LanglandsGroup.Models.Conditioning
import Gln.GaussianModel.LanglandsGroup.Models.MatrixModel
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.ThetaCode

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass SteinbergRankThree SteinbergRankThree.Isogeny SteinbergRankThree.Isogeny.World

variable {L L' : Lin} [World L] [World L'] [Integers.Large L]

theorem Equipped.carry (h : Equipped L) (C : First.Carry L L') : Equipped L' :=
  have := h.readings
  ⟨h.matrices.imp fun _ => .map (carryFields C), hasReadings_of_carry C, separating_carry C h.separating⟩

theorem Equipped.exists_isogeny (h : Equipped L) {τ} {t : ℚ} (e : parameter τ = t) :
    ∃ O : Origin, Inherits L O.L ∧ (∀ s, RankTwoForms.finitary (O.codes.Θ.A s)) ∧ Nonempty (Isogeny.Over (Neutral : Class O.L) t) := by
  obtain ⟨_, ⟨W⟩⟩ := h.matrices
  have := (World.constants_rich (L := L)).isRich_lin
  have free := torsionFree W.rat
  obtain ⟨M, _, swaps, ⟨C⟩, ⟨V⟩⟩ := exists_over free (givesCopies (K := (constants L).lin) free (separating_lin h.separating) e)
  obtain ⟨O, copy⟩ := (h.carry C).exists_origin swaps
  obtain ⟨Θ, e, o⟩ := Constants.Small.exists_theta O.codes.Θ (Classical.arbitrary _)
  refine ⟨{ O with codes := { O.codes with Θ, primes_eq := e.trans O.codes.primes_eq } }, (inherits_carry C).trans copy.inherits,
    fun s => ⟨_, Set.finite_singleton _, o s⟩, ?_⟩
  obtain ⟨j, n⟩ := copy
  exact (V.nonempty_lin (k := constants M)).map (·.map j.toSitedFieldEmbedding fun X _ => n ((constants M).incl_mem X))

end LanglandsGroupTheory
