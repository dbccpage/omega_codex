import Gln.GaussianModel.FormsAsCovers.ShearedStability.GradedRows.GradedModules
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GradedRows.Defs

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Paths

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {R : Type} [Ring R]

namespace Paths

instance : (split 𝒜 R).IsLeftAdjoint := (splitAdj 𝒜 R).isLeftAdjoint

instance : (whole 𝒜 R).IsRightAdjoint := (splitAdj 𝒜 R).isRightAdjoint

instance : (split 𝒜 R).PreservesHomology :=
  have : (split 𝒜 R).PreservesMonomorphisms :=
    ⟨fun f h => (GrMod.mono_iff _).2 fun _ => (ModuleCat.mono_iff_injective _).2 (pmap_injective ((ModuleCat.mono_iff_injective f).1 h))⟩
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

instance : PreservesFiniteColimits (whole 𝒜 R) :=
  have : (whole 𝒜 R).PreservesEpimorphisms :=
    ⟨fun f _ => (ModuleCat.epi_iff_surjective _).2 (.piMap fun a => (ModuleCat.epi_iff_surjective (f.app a)).1 inferInstance)⟩
  have := (whole 𝒜 R).preservesHomology_of_preservesEpis_and_kernels
  Functor.preservesFiniteColimits_of_preservesHomology _

variable (𝒜 R)

abbrev toPoint := whole 𝒜 R ⋙ onPoint _

abbrev ofPoint := GrMod.eval (linesDeg 0) _ 0 ⋙ split 𝒜 R

instance : PreservesFiniteLimits (ofPoint 𝒜 R) :=
  have := (split 𝒜 R).preservesFiniteLimits_of_preservesHomology; comp_preservesFiniteLimits ..

instance : PreservesFiniteColimits (ofPoint 𝒜 R) := comp_preservesFiniteColimits ..

variable {𝒜 R} [BigLength R]

theorem negligible_of_isZero {N} (z : IsZero ((ofPoint 𝒜 R).obj N)) : (lines 0).negligible _ N := negligible_of_null fun b =>
  Subsingleton.elim 0 b ▸ ENNReal.tsum_eq_zero.2 fun a => elength_zero (GrMod.isZero_iff.1 z a)

theorem isoModSerre {N L} (f : N ⟶ L) (_ : IsIso ((ofPoint 𝒜 R).map f)) : ((lines 0).negligible _).isoModSerre f :=
  ⟨negligible_of_isZero ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso _ f)),
    negligible_of_isZero ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso _ f))⟩

theorem sums (ι : Type) : PreservesColimitsOfShape (Discrete ι) ((toPoint 𝒜 R).mapHomologicalComplex _ ⋙ (lines 0).Q _) := by
  have key {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{1} E] [HasCoproductsOfShape ι C] [HasCoproductsOfShape ι D]
      [HasCoproductsOfShape ι E] (T : C ⥤ D) (S : D ⥤ C) (Q : D ⥤ E) (_ : PreservesColimitsOfShape (Discrete ι) S)
      [PreservesColimitsOfShape (Discrete ι) Q] (e : T ⋙ S ≅ 𝟭 _) (h : ∀ {X Y} (f : X ⟶ Y), IsIso (S.map f) → IsIso (Q.map f)) :
      PreservesColimitsOfShape (Discrete ι) (T ⋙ Q) := by
    have := preservesColimitsOfShape_of_natIso (J := Discrete ι) e.symm
    have (K : ι → C) : PreservesColimit (Discrete.functor K) (T ⋙ Q) := by
      have := h (sigmaComparison T K) <| @IsIso.of_isIso_fac_left _ _ _ _ _ (sigmaComparison S _) _ (sigmaComparison (T ⋙ S) K) _
        (inferInstanceAs (IsIso (sigmaComparison (T ⋙ S) K))) (sigmaComparison_map_desc ..)
      have : IsIso (sigmaComparison (T ⋙ Q) K) := by
        rw [show sigmaComparison (T ⋙ Q) K = sigmaComparison Q _ ≫ Q.map (sigmaComparison T K) from (sigmaComparison_map_desc Q ..).symm]
        exact IsIso.comp_isIso' (inferInstanceAs (IsIso (sigmaComparison Q _))) this
      exact PreservesCoproduct.of_iso_comparison _ K
    exact preservesColimitsOfShape_of_discrete _
  exact key _ ((ofPoint 𝒜 R).mapHomologicalComplex _) _
    (HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => comp_preservesColimitsOfShape (HomologicalComplex.eval _ _ n) (ofPoint 𝒜 R))
    (NatIso.mapHomologicalComplex (splitWhole 𝒜 R) _) fun f _ =>
      isIso_Q f fun n => isoModSerre _ ((HomologicalComplex.eval _ _ n).map_isIso (((ofPoint 𝒜 R).mapHomologicalComplex _).map f))

end Paths

variable [AddSubgroupClass σ B] [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R]

@[irreducible] def embedRight : Right 𝔸 (lines 0) (toPoint 𝒜 R) :=
  have := comp_preservesFiniteLimits (whole 𝒜 R) (onPoint _)
  have := comp_preservesFiniteColimits (whole 𝒜 R) (onPoint _)
  (nonempty_right _ _ _ fun M h _ => ENNReal.tsum_eq_zero.2 fun a => (moduleLength_congr (pieceEquiv M a)).trans (h a)).some

def embed : 𝔸.Large R ⥤ Val (Paths 𝒜 R) := (embedRight 𝔸 R).F

instance : (embed 𝔸 R).CommShift ℤ := (embedRight 𝔸 R).shift

instance : (embed 𝔸 R).IsTriangulated := (embedRight 𝔸 R).tri

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (embed 𝔸 R) := (embedRight 𝔸 R).sums (sums ι)

instance : PreservesLimitsOfShape (Discrete ℕ) (embed 𝔸 R) := (embedRight 𝔸 R).products saturated_point

instance : Derives (lines 0) 𝔸 (ofPoint 𝒜 R) := derives_of_exact _ _ _ fun N h => negligible_of_null <| ENNReal.tsum_eq_zero.1 <|
  (cohomologyLength_of_good₂ (saturated_point _ 0) 0).symm.trans (Large.isZero_iff.1 (isZero_of_iff.2 h) 0 0)

abbrev embedLeftAdjoint : Val (Paths 𝒜 R) ⥤ 𝔸.Large R := derive _ _ (ofPoint 𝒜 R)

theorem exists_embedAdj : ∃ j : embedLeftAdjoint 𝔸 R ⊣ embed 𝔸 R, IsIso j.counit := by
  obtain ⟨j, h, -⟩ := (embedRight 𝔸 R).exists_adj ((pointAdj _).comp (splitAdj 𝒜 R))
  have := ((pointAdj _).comp (splitAdj 𝒜 R)).isIso_counit_of_iso (splitWhole 𝒜 R)
  exact ⟨j, h fun _ => inferInstance⟩

def embedAdj : embedLeftAdjoint 𝔸 R ⊣ embed 𝔸 R := (exists_embedAdj 𝔸 R).choose

instance : IsIso (embedAdj 𝔸 R).counit := (exists_embedAdj 𝔸 R).choose_spec

instance : (embed 𝔸 R).Full := (embedAdj 𝔸 R).fullyFaithfulROfIsIsoCounit.full

instance : (embed 𝔸 R).Faithful := (embedAdj 𝔸 R).fullyFaithfulROfIsIsoCounit.faithful

end FormsAsCovers.Shear
