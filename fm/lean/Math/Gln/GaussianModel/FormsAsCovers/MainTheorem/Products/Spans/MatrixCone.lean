import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BundleTensorProduct
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.ScalarMatrixAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Descent FormsAsCovers.GenericFibreTheory.Rational
open Summit.Model (block block_apply)
variable {G B S R α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {r n t D E W : ℕ} {C : AddSubmonoid G} [Fintype α] [Fintype β]

attribute [local instance] Abelian.hasFiniteBiproducts

set_option quotPrecheck false in
local notation "𝓜" => GrMod 𝒜 (ModuleCat.{0} R)

variable (𝒜 R) in
@[reducible] def piF (g : α → G) : 𝓜 ⥤ 𝓜 where
  obj M :=
    { obj a := .of R (∀ i, M.obj (a + g i))
      act a b := .mk' (fun x => ModuleCat.ofHom (.piMap fun i => (M.act (a + g i) (b + g i) x).hom)) fun _ _ => by ext; simp
      act_of_ne m h := by ext v i; exact congr($((M.twist (g i)).act_of_ne m h) (v i))
      act_one _ := by ext; simp
      act_mul c y m h := by ext v i; exact congr($((M.twist (g i)).act_mul c y m h) (v i)) }
  map f := ⟨fun a => ModuleCat.ofHom (.piMap fun i => (f.app (a + g i)).hom), fun _ _ x => by ext v j; exact hom_act f x (v j)⟩

omit [Fintype α] in
instance (g : α → G) : (piF R 𝒜 g).Additive := ⟨rfl⟩

variable (𝒜 R) in
def piNat (g : α → G) (h : β → G) (x : β → α → Subring.center B) : piF R 𝒜 g ⟶ piF R 𝒜 h where
  app M := ⟨fun a => ModuleCat.ofHom (block M (a + g ·) (a + h ·) (x · ·)), fun a b y => by
    ext v j; simpa using Fintype.sum_congr _ _ fun i => congr($(((twistMultiplication 𝒜 _ (x j i) (g i) (h j)).app M).comm a b y) (v i))⟩
  naturality _ _ f := GrMod.hom_ext fun _ => by ext; simp [hom_act]

variable (𝒜 R) in
open Classical in
def piBicone (g : α → G) : Bicone fun i => GrMod.twistF 𝒜 (ModuleCat.{0} R) (g i) where
  pt := piF R 𝒜 g
  π i := ⟨fun M => ⟨fun a => ModuleCat.ofHom (.proj (φ := fun i => M.obj (a + g i)) i), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  ι i := ⟨fun M => ⟨fun a => ModuleCat.ofHom (.single R (fun i => M.obj (a + g i)) i), fun a b x => by
      ext v j; exact (Pi.apply_single (fun i => M.act (a + g i) (b + g i) x) (by simp) i v j).symm⟩,
    fun _ _ f => GrMod.hom_ext fun a => by ext v j; exact (Pi.apply_single (fun i => f.app (a + g i)) (by simp) i v j).symm⟩
  ι_π i j := NatTrans.ext <| funext fun M => GrMod.hom_ext fun a => by
    split
    · subst j; ext v; exact Pi.single_eq_same (M := fun i => M.obj (a + g i)) i v
    · ext v; exact Pi.single_eq_of_ne' (M := fun i => M.obj (a + g i)) ‹_› v

variable (R) in
def piIso (A : Mat_ (GenericFibreTheory.Rational.Deg 𝒜)) : piF R 𝒜 (A.X · |>.g) ≅ (onModules 𝒜 R).obj A :=
  biproduct.uniqueUpToIso _ <| isBilimitOfTotal (piBicone R 𝒜 (A.X · |>.g)) <| NatTrans.ext <| funext fun M => GrMod.hom_ext fun a => by
    classical
    refine (((evaluation _ _).obj M ⋙ GrMod.eval 𝒜 _ a).map_sum ..).trans (ModuleCat.hom_ext ((ModuleCat.hom_sum ..).trans (LinearMap.ext fun v => ?_)))
    exact (LinearMap.sum_apply ..).trans (Finset.univ_sum_single v)

theorem piIso_comm {A A' : Mat_ (GenericFibreTheory.Rational.Deg 𝒜)} (y : A ⟶ A') : (onModules 𝒜 R).map y ≫ (piIso R A').inv = (piIso R A).inv ≫ piNat R 𝒜 _ _ fun j i => (y i j).1 := by
  classical
  rw [← cancel_mono (piIso R A').hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
  simp only [piIso, onModules, biproduct.uniqueUpToIso_hom, biproduct.uniqueUpToIso_inv, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.matrix_π, biproduct.ι_desc]
  refine NatTrans.ext (funext fun M => GrMod.hom_ext fun a => ?_)
  ext v
  refine .symm ((block_apply M (fun i => a + (A.X i).g) (fun i => a + (A'.X i).g) (fun j i => (y i j).1.1) (Pi.single i v) j).trans ?_)
  rw [Fintype.sum_eq_single i fun k ne => by simp [ne], Pi.single_eq_same]; rfl

variable [BigLength R] {𝔸 : Axes 𝒜 r} {z : Coords 𝒜 C n}

variable (𝔸 z) in
abbrev Coords.NoZero : Prop := 𝔸.NoZero (.range fun i => (z.x i).1)

theorem Coords.NoZero.negligible (no : z.NoZero 𝔸) {M : 𝓜} (h : ∀ i a v, M.act a (a + D • z.h) ((z.x i).1 ^ D) v = 0) : 𝔸.negligible R M :=
  negligible_of_torsion fun j a v => by
    obtain ⟨k, m⟩ := Summit.Model.pow_mem_trans (fun i y => (Subring.mem_center_iff.1 (z.x i).2 y).symm) (𝔸.central j) (no j)
      (s := .range fun i => (z.x i).1 ^ D) fun i => ⟨D, Ideal.subset_span ⟨i, rfl⟩⟩
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    refine ⟨k, fun b => ?_⟩
    simp only [← e, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (act_act (z.pow_mem i D) rfl _ v).symm.trans (by rw [h, map_zero])

theorem Coords.NoZero.short (no : z.NoZero 𝔸) (T : ShortComplex 𝓜) (ex : ∀ a, Function.Exact (T.f.app a) (T.g.app a))
    (left : ∀ i a v, T.f.app a v = 0 → T.X₁.act a (a + D • z.h) ((z.x i).1 ^ D) v = 0)
    (right : ∀ i a v, ∃ w, T.g.app _ w = T.X₃.act a (a + D • z.h) ((z.x i).1 ^ D) v) : 𝔸.Short T := by
  refine ⟨no.negligible (D := D) fun i a v => ?_, (𝔸.negligible R).prop_of_isZero ((ShortComplex.exact_iff_isZero_homology _).1
    ((GrMod.exact_iff _).2 fun a => (ShortComplex.moduleCat_exact_iff _).2 fun v => (ex a v).1)), no.negligible (D := D) fun i a v => ?_⟩
  · refine (injective_iff_map_eq_zero _).1 ((ModuleCat.mono_iff_injective ((kernel.ι T.f).app _)).1 inferInstance) _ ?_
    exact (hom_act (kernel.ι T.f) _ v).trans (left i a _ congr(($(kernel.condition T.f)).app a v))
  · obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π T.g).app a)).1 inferInstance v
    obtain ⟨w, e⟩ := right i a v
    rw [← hom_act, ← e]; exact congr(($(cokernel.condition T.g)).app _ w)

theorem Coords.NoZero.isTri (no : z.NoZero 𝔸) {F F' F'' : 𝓜 ⥤ 𝓜} [F.Additive] [F'.Additive] [F''.Additive] (f : F ⟶ F') (g : F' ⟶ F'')
    (ex : ∀ M a, Function.Exact ((f.app M).app a) ((g.app M).app a))
    (left : ∀ M i a v, (f.app M).app a v = 0 → (F.obj M).act a (a + D • z.h) ((z.x i).1 ^ D) v = 0)
    (right : ∀ M i a v, ∃ w, (g.app M).app _ w = (F''.obj M).act a (a + D • z.h) ((z.x i).1 ^ D) v) (L : GradedComplex 𝒜 R) :
    IsTri ((𝔸.Q R).map ((f.mapHomologicalComplex _).app L)) ((𝔸.Q R).map ((g.mapHomologicalComplex _).app L)) := by
  refine 𝔸.isTri_Q_of_short (S := .mk ((f.mapHomologicalComplex _).app L) ((g.mapHomologicalComplex _).app L)
    (HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun a => by ext v; exact (ex _ a).apply_apply_eq_zero v)) fun k =>
      no.short _ (ex (L.X k)) (left (L.X k)) (right (L.X k))

variable (𝔸) in
structure Realises (F : 𝓜 ⥤ 𝓜) [F.Additive] (j : ℤ) (Φ : 𝔸.Mod R → 𝔸.Mod R) : Prop where
  iso {X : 𝔸.Mod R} {L : GradedComplex 𝒜 R} : (X.obj ≅ (𝔸.Q R).obj L) → Nonempty ((Φ X).obj ≅ ((𝔸.Q R).obj ((F.mapHomologicalComplex _).obj L))⟦j⟧)

variable {x : Matrix β α (Pol n)} {g g' : G} (y : (⟨α, fun _ => ⟨g⟩⟩ : Mat_ (GenericFibreTheory.Rational.Deg 𝒜)) ⟶ ⟨β, fun _ => ⟨g'⟩⟩)
  (u : g = 0) (v : g' = t • z.h) (w : ∀ a b, (y a b).1 = MvPolynomial.aeval z.x (x b a))
include u v w

theorem exists_coneIso {X : 𝔸.Mod R} {L} (e : X.obj ≅ (𝔸.Q R).obj L) :
    Nonempty ((cone (((onMod 𝔸 R).map y).app X)).obj ≅ cone ((𝔸.Q R).map (((z.nat R x (t • z.h)).mapHomologicalComplex _).app L))) := by
  subst u v
  let a : (onModules 𝒜 R).obj ⟨α, fun _ => ⟨0⟩⟩ ≅ powerF R 𝒜 α := (piIso R _).symm ≪≫ Functor.isoWhiskerRight (twistZeroF ..) (powerF R 𝒜 α)
  let b : (onModules 𝒜 R).obj ⟨β, fun _ => ⟨t • z.h⟩⟩ ≅ powerF R 𝒜 β ⋙ GrMod.twistF 𝒜 _ (t • z.h) := (piIso R _).symm
  have : (onModules 𝒜 R).map y ≫ b.hom = a.hom ≫ z.nat R x (t • z.h) := (piIso_comm y).trans <| .trans (_ ≫= NatTrans.ext (funext fun M => GrMod.hom_ext fun c => by
    ext v j
    refine (block_apply M (fun _ => c + 0) (fun _ => c + t • z.h) _ v j).trans (.trans (Fintype.sum_congr _ _ fun i => ?_) (z.mat_apply (s := 0) x _ j).symm)
    have k {c'} (e : c' = c) (b x v) : M.act c' b x v = M.act c b x ((castIso M e).hom v) := by subst e; simp [castIso]
    exact (k (add_zero c) ..).trans congr(M.act _ _ ($(w i j)).1 _))) (Category.assoc ..).symm
  replace : (((onModules 𝒜 R).map y).mapHomologicalComplex (.up ℤ)).app L ≫ ((NatIso.mapHomologicalComplex b _).app L).hom =
    ((NatIso.mapHomologicalComplex a _).app L).hom ≫ ((z.nat R x (t • z.h)).mapHomologicalComplex _).app L := HomologicalComplex.hom_ext _ _ fun k => NatTrans.congr_app this (L.X k)
  exact ⟨(coneObj _).symm ≪≫ (coneCongr _ _ ((model 𝔸 𝔸 _).strict (model 𝔸 𝔸 _) (((onModules 𝒜 R).map y).mapHomologicalComplex _) e)).symm ≪≫
    (coneCongr ((𝔸.Q R).mapIso ((NatIso.mapHomologicalComplex a _).app L)) ((𝔸.Q R).mapIso ((NatIso.mapHomologicalComplex b _).app L)) ((CommSq.mk this).map (𝔸.Q R)).w).symm⟩

variable [DecidableEq α] [DecidableEq β] {μ : Type} [Fintype μ] (no : z.NoZero 𝔸)
include no

theorem Splitting.realises_ker (P : Splitting μ x t D E) : Realises 𝔸 (z.matrixKernelFunctor R x (t • z.h)) 1 fun X => cone (((onMod 𝔸 R).map y).app X) :=
  ⟨fun {_ L} e => ⟨(exists_coneIso y u v w e).some ≪≫ (no.isTri (D := D + E) (F := z.matrixKernelFunctor R x (t • z.h)) ⟨fun _ => GradedSubmodules.incl _, fun _ _ _ => rfl⟩ (z.nat R x _)
    (fun _ _ => LinearMap.exact_subtype_ker_map _) (fun _ _ _ v h => by rw [show v = 0 from Subtype.ext h, map_zero])
    (fun M i a v => ⟨(z.mat M (P.γ i) 0).app _ _ v, (z.mat_mat' (t := 0) P.hx rfl _ v).trans (P.right i ▸ z.mat_scalar i v)⟩) L).coneIso'⟩⟩

theorem Splitting.realises_coker (P : Splitting μ x.transpose t D E) :
    Realises 𝔸 (z.cokerF R x (t • z.h) ⋙ GrMod.twistF 𝒜 _ (t • z.h)) 0 fun X => cone (((onMod 𝔸 R).map y).app X) :=
  ⟨fun {_ L} e => ⟨(exists_coneIso y u v w e).some ≪≫ (no.isTri (D := D + E) (F'' := z.cokerF R x (t • z.h) ⋙ GrMod.twistF 𝒜 _ (t • z.h)) (z.nat R x _)
    (Functor.whiskerRight (G := powerF R 𝒜 β) ⟨fun M => GradedSubmodules.proj (z.mat M x (t • z.h)).range, fun _ _ _ => rfl⟩ _)
    (fun M a => by exact LinearMap.exact_iff.2 ((Submodule.ker_mkQ _).trans ((z.mat M x (t • z.h)).range_apply (a := a) rfl)))
    (fun _ i _ _ h => P.kills R z 0 h i) (fun _ _ _ _ => Submodule.mkQ_surjective _ _) L).coneIso ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩⟩

end FormsAsCovers.Summit.Products.Spans
