import Gln.Reciprocity.RegularWeight.Families.LocalDatum.PlaceStatements
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.ResidueFieldSize
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.IdealIndices
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealIndex
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L]

def ovr {w : AdelicSymplecticBasics.Pl L} {j : Qb →+* Ql l} {P : Ideal Zb} (hv : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖j ((x : L) : Qb)‖ < 1)
    (hj : PadicHodge.Ind j P) : UnitarySimilitudeShimura.Over L w where
  P := P
  max := hj.max
  ov := by
    ext x
    rw [hv x, Ideal.mem_comap, hj]
    rfl

theorem rdx_locH_of_qw_eq_pow {w : AdelicSymplecticBasics.Pl L} {j : Qb →+* Ql l} {P : Ideal Zb} {f : ℕ}
    (hv : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖j ((x : L) : Qb)‖ < 1) (hj : PadicHodge.Ind j P) (hq : UnitarySimilitudeShimura.qw w = l ^ f) :
    PeriodModule.RDx (PadicHodge.localGaloisComap j L P) f := by
  have hl : (l : Zb) ∈ P := by
    rw [hj]
    have e1 : j ((l : Zb) : Qb) = (l : Ql l) := by
      rw [show ((l : Zb) : Qb) = (l : Qb) from map_natCast (algebraMap Zb Qb) l, map_natCast]
    rw [e1]
    exact PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃
  obtain ⟨-, hR⟩ := EichlerShimuraIwahori.rDw l L w (ovr hv hj) hl
  obtain ⟨h1, -⟩ := hR j hj f hq
  obtain ⟨f'', hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree (LarsenPink.isOpen_localGaloisSubgroup hj L)
  have le1 : f ≤ f'' := SemistableCompatibility.FrobeniusElementResidueDegree.sub_root hf.1 h1.1 fun ζ hζ g hg =>
    NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_root (ovr hv hj) hj h1.1 hq hg hζ
  have e : f = f'' := le_antisymm le1 (Nat.le_of_dvd h1.1 (hf.2 f h1))
  exact e ▸ hf

end PowerIdealIndex
end ChangeOfWeight
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealIndex
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E) (e : LA.Emb)

theorem tau_le {x : LA.K (LA.pl e)} (hx : x ∈ LA.Ov (LA.pl e)) : ‖((LA.τ e x : E) : Ql l)‖ ≤ 1 := by
  obtain ⟨y, hy⟩ := LA.τint e x hx
  rw [← hy]
  exact nle y

theorem tau_unit (u : (LA.Ov (LA.pl e))ˣ) : ‖((LA.τ e ((u : LA.Ov (LA.pl e)) : LA.K (LA.pl e)) : E) : Ql l)‖ = 1 := by
  have h1 := tau_le LA e (u : LA.Ov (LA.pl e)).2
  have h2 := tau_le LA e ((u⁻¹ : (LA.Ov (LA.pl e))ˣ) : LA.Ov (LA.pl e)).2
  have h3 : ‖((LA.τ e ((u : LA.Ov (LA.pl e)) : LA.K (LA.pl e)) : E) : Ql l)‖ *
      ‖((LA.τ e (((u⁻¹ : (LA.Ov (LA.pl e))ˣ) : LA.Ov (LA.pl e)) : LA.K (LA.pl e)) : E) : Ql l)‖ = 1 := by
    rw [← norm_mul, ← IntermediateField.coe_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv]
    simp
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = _ := h3.symm
    _ ≤ ‖((LA.τ e ((u : LA.Ov (LA.pl e)) : LA.K (LA.pl e)) : E) : Ql l)‖ * 1 :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := mul_one _

theorem tau_norm {f : ℕ}
    (hc : Nat.card (LA.Ov (LA.pl e) ⧸ Ideal.span {(⟨LA.ϖ (LA.pl e), (LA.mem (LA.pl e)).1⟩ : LA.Ov (LA.pl e))}) = l ^ f) :
    ‖((LA.τ e (LA.ϖ (LA.pl e) : LA.K (LA.pl e)) : E) : Ql l)‖ ^ LA.d (LA.pl e) = ‖(l : Ql l)‖ ^ f := by
  obtain ⟨m, u, hu⟩ := fac_l LA (LA.pl e)
  rw [d_eq LA _ hc hu, pow_mul]
  congr 1
  have h1 : (l : LA.K (LA.pl e)) = (LA.ϖ (LA.pl e) : LA.K (LA.pl e)) ^ m * ((u : LA.Ov (LA.pl e)) : LA.K (LA.pl e)) := by
    have := congrArg Subtype.val hu
    simpa using this
  have h2 := congrArg (fun x => ((LA.τ e x : E) : Ql l)) h1
  simp only [map_mul, map_pow, map_natCast, IntermediateField.coe_mul, IntermediateField.coe_pow] at h2
  have e3 : ((l : E) : Ql l) = (l : Ql l) := by simp
  rw [← e3, h2, norm_mul, norm_pow, tau_unit, mul_one]

end
end PowerIdealIndex
end ChangeOfWeight
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace CompletionEmbedding

theorem residueDegree_of_residueFieldCard (hQ : ChangeOfWeight.RefinedLimitAtPlace.ResidueFieldCard) : RdF := by
  intro l _ E L _ _ LA pa κa hA v j P f hv hj hc
  refine ⟨ChangeOfWeight.PowerIdealIndex.rdx_locH_of_qw_eq_pow hv hj ?_, ?_⟩
  · rw [← hQ l L (OE E) E LA pa κa hA v]
    exact hc
  · intro e he
    subst he
    exact ChangeOfWeight.PowerIdealIndex.tau_norm LA e hc

end CompletionEmbedding
end ChangeOfWeight
end
end
