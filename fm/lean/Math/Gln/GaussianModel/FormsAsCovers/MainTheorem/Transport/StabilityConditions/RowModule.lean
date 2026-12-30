import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.ConeProduct
import Gln.GaussianModel.FormsAsCovers.PresentedModules.SmallCategory

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate.Fast (toSpaces Models)

variable {R : Type} [Ring R] [BigLength R] {M N : ModuleCat.{0} R}

theorem elen_kernel_add_erank (f : M ⟶ N) : elen (kernel f) + erank f = elen M := by
  rw [← imageLength_of_mono (kernel.ι f)]; exact (objectLength_of_exact (ShortComplex.exact_kernel f)).symm

theorem length_cokernel_add_erank (f : M ⟶ N) : elen (cokernel f) + erank f = elen N := by
  rw [← imageLength_of_epi (cokernel.π f), add_comm]; exact (objectLength_of_exact (ShortComplex.exact_cokernel f)).symm

theorem length_kernel_le_of_exact {T : ShortComplex (ModuleCat.{0} R)} (h : T.Exact) : elen (kernel T.g) ≤ elen T.X₁ :=
  have := h.epi_kernelLift; (imageLength_of_epi (kernel.lift _ _ T.zero)).ge.trans (imageLength_le_src _)

theorem length_cokernel_le_of_exact {T : ShortComplex (ModuleCat.{0} R)} (h : T.Exact) : elen (cokernel T.f) ≤ elen T.X₃ :=
  have := h.mono_cokernelDesc; (imageLength_of_mono (cokernel.desc _ _ T.zero)).ge.trans (imageLength_le_tgt _)

theorem mlen_map_eq_gauge_ker {U V : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] (X : Submodule R U) (f : U →ₗ[R] V) :
    moduleLength R (X.map f) = Grand.ParametrisedFamilies.gauge R X f.ker := by
  exact (Grand.ParametrisedFamilies.moduleLength_map ..).trans ((congrArg (fun K : Submodule R U => moduleLength R (X ⧸ K.comap X.subtype)) (Submodule.ker_mkQ f.ker)).symm.trans (Grand.ParametrisedFamilies.moduleLength_map ..).symm)

theorem erank_eq (f : M ⟶ N) : erank f = Grand.ParametrisedFamilies.gauge R f.hom.range ⊥ := by rw [erank, ← Submodule.map_top, mlen_map_eq_gauge_ker, QuaternionForms.Gauge.map_bot]

abbrev point (m : M) : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (.toSpanSingleton R M m)

omit [BigLength R] in
theorem point_comp (m : M) (f : M ⟶ N) : point m ≫ f = point (f m) := by ext; simp

def Points (X : Serre.Quot (BigLength.null R)) := (toQuot R).obj (.of R R) ⟶ X

instance (X : Serre.Quot (BigLength.null R)) : AddCommGroup (Points X) := inferInstanceAs (AddCommGroup (_ ⟶ X))

def toPoint : M →+ Points ((toQuot R).obj M) := .mk' (fun m => (toQuot R).map (point m)) fun _ _ => .trans (congrArg _ (by ext; simp)) (toQuot R).map_add

instance (X : Serre.Quot (BigLength.null R)) : SMul R (Points X) := ⟨fun r φ => (toQuot R).map (point (M := .of R R) r) ≫ φ⟩

instance (X : Serre.Quot (BigLength.null R)) : Module R (Points X) := .ofMinimalAxioms (fun _ _ _ => Preadditive.comp_add ..)
  (fun r s φ => ((toPoint (M := .of R R)).map_add r s =≫ φ).trans (Preadditive.add_comp ..))
  (fun r s φ => .trans (congrArg ((toQuot R).map · ≫ φ) (point_comp (M := .of R R) r (point (M := .of R R) s)).symm) ((toQuot R).map_comp_assoc ..))
  fun φ => show (toQuot R).map _ ≫ φ = φ by rw [show point (M := .of R R) 1 = 𝟙 _ by ext; simp, CategoryTheory.Functor.map_id, Category.id_comp]

instance (X : Serre.Quot (BigLength.null R)) : Small.{0} (Points X) := by
  obtain ⟨M, rfl⟩ := toQuot_surjective X; exact inferInstanceAs (Small ((toQuot R).obj _ ⟶ (toQuot R).obj M))

def postcomp {X Y : Serre.Quot (BigLength.null R)} (f : X ⟶ Y) : Points X →ₗ[R] Points Y :=
  ⟨⟨fun φ => φ ≫ f, fun _ _ => Preadditive.add_comp ..⟩, fun _ _ => Category.assoc ..⟩

def small (X : Serre.Quot (BigLength.null R)) : Points X ≃ₗ[R] Shrink.{0} (Points X) := (Shrink.linearEquiv R (Points X)).symm

variable (R) in
def points : Serre.Quot (BigLength.null R) ⥤ ModuleCat.{0} R where
  obj X := .of R (Shrink (Points X))
  map {X Y} f := ModuleCat.ofHom ((small Y).toLinearMap ∘ₗ postcomp f ∘ₗ (small X).symm.toLinearMap)
  map_id _ := by ext : 2; simp [postcomp]
  map_comp _ _ := by ext : 2; simp [postcomp]

instance : (points R).Additive := ⟨fun {_ Y _ _} => by ext : 2; exact (congrArg (small Y) (Preadditive.comp_add ..)).trans ((small Y).map_add ..)⟩

variable (R) in
def toPoints : 𝟭 _ ⟶ toQuot R ⋙ points R where
  app M := ModuleCat.ofHom ((small ((toQuot R).obj M)).toLinearMap ∘ₗ
    ⟨(toPoint (M := M)).toAddHom, fun r m => (congrArg (toQuot R).map (point_comp (M := .of R R) r (point m)).symm).trans ((toQuot R).map_comp ..)⟩)
  naturality _ _ f := by ext : 2; simp [points, postcomp, toPoint, ← point_comp _ f]

instance (M) : IsIso ((toQuot R).map ((toPoints R).app M)) := by
  have key (m : M) : (toPoints R).app M m = small _ (toPoint m) := rfl
  have null {M N} (f : M ⟶ N) (h : ∀ m, (toQuot R).map (point m ≫ f) = 0) : (toQuot R).map f = 0 := by
    have zero {M N : ModuleCat.{0} R} (f : M ⟶ N) : (toQuot R).map f = 0 ↔ Grand.ParametrisedFamilies.gauge R f.hom.range ⊥ = 0 := by
      rw [ObjectProperty.SerreClassLocalization.map_eq_zero_iff (toQuot R) (BigLength.null R), ← erank_eq]
      exact iff_of_eq (congrArg (· = 0) ((imageLength_of_epi (Abelian.factorThruImage f)).symm.trans ((imageLength_comp_mono _ (Abelian.image.ι f)).symm.trans (by simp))))
    simp only [zero, point_comp, ModuleCat.hom_ofHom, LinearMap.range_toSpanSingleton] at h ⊢
    exact f.hom.range.span_eq ▸ (Grand.ParametrisedFamilies.gauge R).span_eq_zero.2 (Set.forall_mem_range.2 h)
  have : Mono ((toQuot R).map ((toPoints R).app M)) := ((ShortComplex.exact_kernel _).map (toQuot R)).mono_g <| null _ fun m => by
    rw [point_comp]; exact (small _).map_eq_zero_iff.1 ((key _).symm.trans congr($(kernel.condition ((toPoints R).app M)) m))
  have : Epi ((toQuot R).map ((toPoints R).app M)) := ((ShortComplex.exact_cokernel _).map (toQuot R)).epi_f <| null _ fun φ => by
    obtain ⟨φ, rfl⟩ := (small ((toQuot R).obj M)).surjective φ
    obtain ⟨Z, f, s, _, e⟩ := exists_fraction φ
    have : IsIso ((toQuot R).map (pullback.fst f s)) := ((IsPullback.of_hasPullback f s).map (toQuot R)).isIso_fst_of_isIso
    suffices k : pullback.fst f s ≫ point (M := (points R).obj _) (small _ φ) = pullback.snd f s ≫ (toPoints R).app M by
      rw [← cancel_epi ((toQuot R).map (pullback.fst f s)), ← Functor.map_comp, ← Category.assoc]; erw [k]; simp
    ext x : 2
    refine (map_smul (small _) ..).symm.trans (congrArg (small _) ((cancel_mono ((toQuot R).map s)).1 ?_))
    change ((toQuot R).map (point (pullback.fst f s x)) ≫ φ) ≫ _ = (toQuot R).map (point (pullback.snd f s x)) ≫ _
    rw [Category.assoc, e, ← Functor.map_comp, ← Functor.map_comp, point_comp, point_comp]
    exact congr((toQuot R).map (point ($(pullback.condition (f := f) (g := s)) x)))
  exact isIso_of_mono_of_epi _

variable (R) in
def pointsIso : 𝟭 _ ≅ points R ⋙ toQuot R := Localization.liftNatIso (toQuot R) (BigLength.null R).isoModSerre (toQuot R) (toQuot R ⋙ points R ⋙ toQuot R) _ _ <|
  NatIso.ofComponents (fun M => asIso ((toQuot R).map ((toPoints R).app M))) fun f => (Functor.whiskerRight (toPoints R) (toQuot R)).naturality f

theorem length_points_obj (X : Spaces R) : elen ((points R).obj X.obj) = .ofReal (len X) :=
  serreQuotientLength_obj.symm.trans ((serreQuotientLength_congr ((pointsIso R).app X.obj)).symm.trans (ENNReal.ofReal_toReal X.2).symm)

theorem erank_points {X Y : Spaces R} (f : X ⟶ Y) : erank ((points R).map f.hom) = .ofReal (rank f) := by
  rw [Language.Thick.rank_eq_erank f ((points R).map f.hom) (Arrow.isoOfNatIso (pointsIso R) (.mk f.hom)), ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (by simp [length_points_obj]) (imageLength_le_src _)

variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S}

variable (𝒜 R) in
abbrev rowModuleFunctor : GrMod 𝒜 (Spaces R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) := GrMod.mapCoefficientsFunctor 𝒜 ((isFinite R).ι ⋙ points R)

theorem length_gradedPoints_obj (N : GrMod 𝒜 (Spaces R)) (a) : elen (((rowModuleFunctor R 𝒜).obj N).obj a) = .ofReal (len (N.obj a)) := length_points_obj _

theorem erank_gradedPoints_act (N : GrMod 𝒜 (Spaces R)) (a b s) : erank (((rowModuleFunctor R 𝒜).obj N).act a b s) = .ofReal (rank (N.act a b s)) := erank_points _

def liftToModuleHom {M : GrMod 𝒜 (ModuleCat.{0} R)} {N : GrMod 𝒜 (Spaces R)} (u : M.map (toQuot R) ⟶ N.map (isFinite R).ι) : M ⟶ (rowModuleFunctor R 𝒜).obj N :=
  (⟨fun _ => (toPoints R).app _, fun _ _ _ => (toPoints R).naturality _⟩ : M ⟶ (M.map (toQuot R)).map (points R)) ≫ (GrMod.mapCoefficientsFunctor 𝒜 (points R)).map u

theorem null_liftToModuleHom {M : GrMod 𝒜 (ModuleCat.{0} R)} {N : GrMod 𝒜 (Spaces R)} (u : M.map (toQuot R) ⟶ N.map (isFinite R).ι) (a) [Epi (u.app a)] :
    elen (cokernel ((liftToModuleHom u).app a)) = 0 := by
  have : (points R ⋙ toQuot R).PreservesEpimorphisms := .of_iso (pointsIso R)
  have : Epi ((toQuot R).map ((liftToModuleHom u).app a)) := ((toQuot R).map_comp ((toPoints R).app _) ((points R).map (u.app a))).symm ▸
    epi_comp' inferInstance ((points R ⋙ toQuot R).map_epi (u.app a))
  exact (Serre.isZero_q (BigLength.null R)).1 ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (toQuot R) ((liftToModuleHom u).app a)))

variable [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

theorem chi_eq_sum (X : 𝔸.Mod R) (a) : ∀ᶠ N : ℕ in .atTop, X.obj.chi a = ∑ j ∈ .Icc (-N : ℤ) N, (-1) ^ j * len ((coh j X).obj a) := by
  obtain ⟨M, z⟩ := Large.exists_degrees X.2 a
  simp only [Language.Thick.len_coh]
  exact (Filter.eventually_ge_atTop M).mono fun N l => finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun j m => by simp [z j (by simp at m; grind)])

abbrev rowsOf (X : 𝔸.Mod R) : GrMod 𝒜 (ModuleCat.{0} R) := (rowModuleFunctor R 𝒜).obj (coh 0 X)

end FormsAsCovers.Summit.Transport.Frame
