import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorDefs
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.Functoriality
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorAtTestObject
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.UnitSection

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X P : Scheme.{0}} {π : P ⟶ Spec (.of ℤ_[p])} {f : X ⟶ Spec (.of ℤ_[p])} {e : X ⟶ P} {k n : ℕ}

theorem isClosedImmersion_baseChange_embedding [IsClosedImmersion e] (he : e ≫ π = f) : IsClosedImmersion (eb he) :=
  ClosedImmersionTensor.closed_map he _ ((Category.comp_id _).trans he.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem ClosedImmersionTensor.wz_app_one (he : e ≫ π = f) (c : TestObjectOverScheme (io p) f) :
    ((wz he k n).app c).hom (ClosedImmersionTensor.directImageUnitSection (AlgClosureEmbCompletion p) (eb he) n ((ClosedSubschemeFunctor he).obj c)) = ULift.up (1 : AA c.1 k n) :=
  (ClosedImmersionTensor.tau_directImageUnitSection (ClosedPullbackDatum he) n (uA (pt (io p) f) k n) c).trans (ClosedImmersionTensor.constantToPeriodSheaf_one c)

theorem ClosedImmersionTensor.eq_zero_of_off [IsClosedImmersion e] (he : e ≫ π = f) {c : TestObjectOverScheme (io p) π} (h : Off e c)
    (m : ((ΦZ π).obj (DirectImageZModPow p (eb he) n)).obj c) : m = 0 :=
  phi_eq_zero (AlgClosureEmbCompletion p) ℤ_[p] (DirectImageZModPow p (eb he) n) (Set.range e) e.isClosedEmbedding.isClosed_range
    (fun U hU => subsingleton_Bz_obj_of_not_mem_range (eb he) n U fun x => ClosedImmersionTensor.not_mem_range (eb_comp_pullback_fst he) _ x (hU x)) c h m

theorem ClosedImmersionTensor.nu_one {he : e ≫ π = f} {𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)} {E : Fab (TestObjectOverScheme (io p) π)}
    {w : ClosedSubschemeFunctor he ⋙ E ⟶ (ab (Ainf p)).obj (FA' f k n)} {ν : ClosedSubschemeFunctor he ⋙ 𝒯.T.obj E ⟶ (ab (Ainf p)).obj (FA' f k n)} (h : IsNu he 𝒯 w ν)
    (c : TestObjectOverScheme (io p) f) {m : E.obj ((ClosedSubschemeFunctor he).obj c)} (hm : (w.app c).hom m = ULift.up (1 : AA c.1 k n)) (a : (WittModKerThetaPow p k).obj c.1) :
    (ν.app c).hom (𝒯.tm E ((ClosedSubschemeFunctor he).obj c) a m) = ULift.up (toPeriodQuotient c.1 k n a) :=
  (h c a m).trans (congrArg ULift.up
    ((congrArg (fun t : ULift.{1} (AA c.1 k n) => toPeriodQuotient c.1 k n a * t.down) hm).trans (mul_one _)))

theorem IsNu.injective [IsClosedImmersion e] (hk : 0 < k) {he : e ≫ π = f} {𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)}
    {ν : ClosedSubschemeFunctor he ⋙ 𝒯.T.obj ((ΦZ π).obj (DirectImageZModPow p (eb he) n)) ⟶ (ab (Ainf p)).obj (FA' f k n)} (h : IsNu he 𝒯 (wz he k n) ν) (q : ℕ) :
    Function.Injective (pull (ClosedSubschemeFunctor he) ν q) := by
  obtain ⟨L, adj, H⟩ := exists_adj he
  have := isClosedImmersion_baseChange_embedding he
  refine ClosedImmersionTensor.pull_injective adj.unit ν (fun c => ?_) q
  refine ClosedImmersionTensor.bijective_tensor_periodRing_map (c := c) (c' := (ClosedSubschemeFunctor he).obj (L.obj c)) (n := n) hk 𝒯 (adj.unit.app c) (ClosedImmersionTensor.directImageUnitSection (AlgClosureEmbCompletion p) (eb he) n c)
    (ν.app (L.obj c)) (fun x : AA (L.obj c).1 k n => ULift.up x) (fun _ hx => congrArg ULift.down hx) (fun y => ⟨y.down, rfl⟩)
    (ClosedImmersionTensor.nu_one h (L.obj c) ((congrArg ((wz he k n).app (L.obj c)).hom (ClosedImmersionTensor.map_directImageUnitSection n _)).trans (ClosedImmersionTensor.wz_app_one he _)))
    (ClosedImmersionTensor.locally_eq_nsmul_directImageUnitSection n c) (ClosedImmersionTensor.pow_smul_directImageUnitSection n c) (H c).1 fun w hw => ?_
  obtain ⟨ε, i, off, hε⟩ := (H c).2 k n w hw
  exact ⟨ε, i, fun d v hv => ClosedImmersionTensor.eq_zero_of_off he (off d v hv) _, hε⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
