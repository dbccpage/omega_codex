import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.BlockInvariantLaurent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GenericElementNonzero
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.IntegralLimitHomomorphism
import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.ApproximatePoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
section

noncomputable section
namespace NearbyCycles
namespace IdealPowerPointwise

variable {S : Type*} [CommRing S] {ι : Type*}

theorem powLe (h : ι → S) : ∀ K : ℕ,
    Ideal.span (Set.range h) ^ K ≤ Ideal.span (Set.range fun σ : Fin K → ι => ∏ k, h (σ k))
  | 0 => by
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨Fin.elim0, by simp⟩
  | K + 1 => by
      rw [pow_succ]
      refine (Ideal.mul_mono_left (powLe h K)).trans ?_
      rw [Ideal.span_mul_span']
      refine Ideal.span_mono ?_
      rintro _ ⟨_, ⟨σ, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨Fin.snoc σ i, by simp [Fin.prod_univ_castSucc]⟩

theorem prodMem (h : ι → S) (K : ℕ) (σ : Fin K → ι) :
    ∏ k, h (σ k) ∈ Ideal.span (Set.range h) ^ K := by
  have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin K => Ideal.span (Set.range h))
    (x := fun k => h (σ k)) (fun k _ => Ideal.subset_span ⟨σ k, rfl⟩)
  simpa [Finset.prod_const] using this

end IdealPowerPointwise

theorem unif_holds : Classicality.UniformPowersUnitLimitDefs.Unif := by
  classical
  intro R _ ι _ g K v hv
  have hc : ∀ n, ∃ c : (Fin K → ι) → R n, ∑ σ, c σ * ∏ k, g (σ k) n = v n := fun n =>
    Ideal.mem_span_range_iff_exists_fun.1 (IdealPowerPointwise.powLe (fun k => g k n) K (hv n))
  choose c hc using hc
  have hv' : v = ∑ σ : Fin K → ι, (fun n => c n σ) * ∏ k, g (σ k) := by
    funext n
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Finset.prod_apply]
    exact (hc n).symm
  rw [hv']
  exact Ideal.sum_mem _ fun σ _ => Ideal.mul_mem_left _ _ (IdealPowerPointwise.prodMem g K σ)

end NearbyCycles
end
end
section

open Filter Topology LocalLiftingRing

noncomputable section
namespace NearbyCycles
namespace IntegerUnitNormOne

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem normUnit (u : (OE E)ˣ) : ‖((u : OE E) : AutomorphyLiftingStatement.Ql l)‖ = 1 :=
  le_antisymm (LocalLiftingRing.nle _) (not_lt.1 (LocalLiftingRing.unit_iff.1 u.isUnit))

end IntegerUnitNormOne

theorem zLim_holds : Classicality.UniformPowersUnitLimitDefs.UnitUltralimitExists := by
  intro l _ E U ϖ f fd hϖ
  have hc : CompactSpace (OE E) := isCompact_iff_compactSpace.1 (LocalLiftingRing.isCompact_coefficientRing fd)
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun n => (f n : OE E)) (by simp)
  rw [Ultrafilter.coe_map] at hz
  have ht : Tendsto (fun n => (f n : OE E)) (U : Filter ℕ) (𝓝 z) := hz
  have hzn : ‖(z : AutomorphyLiftingStatement.Ql l)‖ = 1 := by
    have h1 : Tendsto (fun n => ‖((f n : OE E) : AutomorphyLiftingStatement.Ql l)‖) (U : Filter ℕ) (𝓝 ‖(z : AutomorphyLiftingStatement.Ql l)‖) :=
      ((continuous_norm.comp continuous_subtype_val).tendsto z).comp ht
    simp only [IntegerUnitNormOne.normUnit] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hzu : IsUnit z := LocalLiftingRing.unit_iff.2 (by rw [hzn]; exact lt_irrefl 1)
  refine ⟨hzu.unit, fun K => ?_⟩
  have h0 : ((ϖ ^ K : OE E) : AutomorphyLiftingStatement.Ql l) ≠ 0 := by
    have : ϖ ^ K ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    exact fun h => this (Subtype.ext (by simpa using h))
  have hε : 0 < ‖((ϖ ^ K : OE E) : AutomorphyLiftingStatement.Ql l)‖ := norm_pos_iff.2 h0
  filter_upwards [(Metric.tendsto_nhds.1 ht) _ hε] with n hn
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, IsUnit.unit_spec]
  refine LocalLiftingRing.dvd_of_norm h0 (le_of_lt ?_)
  simpa [Subtype.dist_eq, dist_eq_norm] using hn

end NearbyCycles
end
end
section

open LocalLiftingRing (OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)

noncomputable section
namespace NearbyCycles

theorem constantsLiftToInvariants_holds : Classicality.UniformPowersUnitLimitDefs.ConstantsLiftToInvariants := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ a n
  refine ⟨algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) a, rfl, ?_⟩
  let φ : Classicality.TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) →+* Classicality.TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) :=
    (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom
  show MvPolynomial.map φ (MvPolynomial.C (Φ.𝒳t.s n (MvPowerSeries.C a))) = _
  rw [MvPolynomial.map_C, hΦ.ext.1.s₁ n]
  congr 1
  have hc : (MvPowerSeries.C a : PS E 2) = algebraMap (OE E) (PS E 2) a := rfl
  show (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2)))
    ((Algebra.TensorProduct.includeRight : PS E 2 →ₐ[OE E] _) (MvPowerSeries.C a)) =
      Algebra.TensorProduct.includeLeftRingHom (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) a)
  rw [hc, AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.includeLeftRingHom_apply,
    Algebra.TensorProduct.algebraMap_apply]

end NearbyCycles
end
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem pointFactorsThroughUltrafilter₂ : BoundaryPointStatements.PointFactorsThroughUltrafilter := CentralScalarLimit.pointFactorsThroughUltrafilter_of twLaw_holds (monoEx_holds monoA_holds)
theorem genVal : GenericElementValue.GenVal := GenericElementValue.genVal_holds pointFactorsThroughUltrafilter₂ (CentralScalarLimit.zetaLim pointFactorsThroughUltrafilter₂)
theorem genV (h : T.UnitaryCohomologyVanishing) : T.GenericElementExists := genVOf_holds genVal h
end UnitTorsionInputs
end Classicality
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem tpCen (h : T.CentralElementsAction) : UnitTorsionStatements.RealUnitCentralScalar :=
  realUnitCentralScalarOfInputs_holds (existsDeepRealUnitOfUnitEx_holds realLevelUnitIsDeep_holds NearbyCycles.localNormInfiniteOrder_holds) (invariantProdCongrScalar_holds NearbyCycles.unif_holds NearbyCycles.zLim_holds NearbyCycles.constantsLiftToInvariants_holds) h unitEx_holds
end UnitTorsionInputs
end Classicality
end
