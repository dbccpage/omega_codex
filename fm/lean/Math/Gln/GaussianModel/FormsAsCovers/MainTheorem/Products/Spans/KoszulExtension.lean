import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixCone

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Pairing FormsAsCovers.GenericFibreTheory.Rational Finset
open Summit.Model (block block_apply)
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {r n : ℕ} {C : AddSubmonoid G} {z : Coords 𝒜 C n} {g : Finset (Fin (n + 1)) → G} {t : G} (hg : ∀ T, g T = t + #T • z.h)

set_option quotPrecheck false in
local notation "𝓜" => GrMod 𝒜 (ModuleCat.{0} R)

variable (R z g) in
abbrev diff := piNat R 𝒜 g g (Koszul.coef z.x)

variable (R z g) in
@[reducible] def cycles : 𝓜 ⥤ 𝓜 where
  obj M := GradedSubmodules.mod (M := (piF R 𝒜 g).obj M) ⟨fun a => (((diff R z g).app M).app a).hom.ker, fun _ _ x v (h : _ = _) => (hom_act ((diff R z g).app M) x v).trans (by rw [h, map_zero])⟩
  map f := ⟨fun a => ModuleCat.ofHom ((((piF R 𝒜 g).map f).app a).hom.restrict fun v (h : _ = _) =>
    congr(($((diff R z g).naturality f)).app a v).trans ((congrArg (((piF R 𝒜 g).map f).app a) h).trans (map_zero _))), fun _ _ y => by ext v j; exact hom_act f y (v.1 j)⟩

instance : (cycles R z g).Additive := ⟨rfl⟩

section
include hg

theorem coef_mem (U T) : (Koszul.coef z.x U T).1 ∈ 𝒜 (g U - g T) := by
  rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun i m => ?_
  split; swap; exact zero_mem _
  subst T; rw [hg, hg, ← card_erase_add_one m, AddSubgroupClass.coe_zsmul]; exact zsmul_mem (by simpa [add_smul] using z.mem i) _

theorem of_diff (M : 𝓜) (a v U) : Tot.of M (a + g U) (((diff R z g).app M).app a v U) = Koszul.d z.x (fun T => Tot.of M _ (v T)) U := by
  rw [Koszul.d_eq_sum]
  exact (congrArg _ (block_apply M (a + g ·) (a + g ·) _ v U)).trans ((map_sum ..).trans (sum_congr rfl fun T _ => (Tot.smul_of M (coef_mem hg U T) (by abel) (v T)).symm))

variable (R) in
def homotopy (i : Fin (n + 1)) : piF R 𝒜 g ⟶ piF R 𝒜 g ⋙ GrMod.twistF 𝒜 _ z.h where
  app M := ⟨fun a => ModuleCat.ofHom (.pi fun U => (if i ∈ U then 0 else Koszul.sign i U) • (M.act _ (a + z.h + g U) 1).hom ∘ₗ .proj (φ := fun T => M.obj (a + g T)) (insert i U)),
    fun a b x => by
      refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun U => ?_)
      by_cases m : i ∈ U; simp [m]
      have e (a) : a + g (insert i U) + 0 = a + z.h + g U := by rw [hg, hg, card_insert_of_notMem m]; module
      simpa [m] using congr(Koszul.sign i U • $((Shifted.central M 0 1).comm (e a) (e b) x (v _)))⟩
  naturality _ _ f := GrMod.hom_ext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun _ => by
    exact (congrArg _ (hom_act f 1 (v _)).symm).trans (map_zsmul (f.app _).hom _ _).symm

theorem diff_homotopy (i) (M : 𝓜) {a v} (h : ((diff R z g).app M).app a v = 0) :
    ((diff R z g).app M).app _ (((homotopy R hg i).app M).app a v) = ((piF R 𝒜 g).obj M).act a (a + z.h) (z.x i) v := funext fun U => Tot.of_injective _ _ <| by
  have e : (fun T => Tot.of M _ (((homotopy R hg i).app M).app a v T)) = Koszul.contract i fun T => Tot.of M _ (v T) := funext fun U => by
    by_cases m : i ∈ U; simp [m, homotopy, Koszul.contract]
    simpa [m, homotopy, Koszul.contract] using congr(Koszul.sign i U • $((Tot.smul_of M (b := a + z.h + g U) (SetLike.one_mem_graded 𝒜)
      (by rw [hg, hg, card_insert_of_notMem m]; module) (v (insert i U))).symm))
  have k := Koszul.d_contract z.x i (fun T => Tot.of M _ (v T)) U
  rw [show Koszul.d z.x (fun T => Tot.of M _ (v T)) = 0 from funext fun U => by rw [← of_diff hg, h]; exact map_zero _] at k
  rw [of_diff hg, e]
  exact .trans (by simpa [Koszul.contract] using! k) (Tot.smul_of M (z.mem i) (by abel) (v U))
end

variable [BigLength R] {𝔸 : Axes 𝒜 r}

theorem Coords.NoZero.isFin (no : z.NoZero 𝔸) {E F : 𝔸.Large R} (fin : isFin _ F) (h : ∀ i, ∃ (u : E ⟶ (𝔸.twist R z.h).obj F) (v : _), u ≫ v = E.times (z.x i) z.h) : isFin _ E := by
  choose N m using no
  obtain ⟨C, s, bound⟩ := 𝔸.exists_cohomologyLength_le_hrank (univ.sup N)
  obtain ⟨_, l⟩ := (Controlled.sum (range (r + 1)) fun k => (Controlled.sum s fun p => .sum univ fun _ : Fin (n + 1) => (𝔸.controlled (k • 𝔸.h + p.2.2 • 𝔸.h + z.h)).shift p.2.1).mul C).esum_le_mul_esize
  refine ((esize_eq_esum_first _).trans_le ((finiteSupportSum_mono fun j => sum_le_sum fun k _ => (bound ..).trans (mul_le_mul_right (sum_le_sum fun p _ => ?_) _)).trans (l R F))).trans_lt
    (ENNReal.mul_lt_top (by simp) fin)
  obtain ⟨M, -, rank⟩ := E.exists_module (j + p.2.1)
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.pow_mem_of_pow_mem _ (m p.1) (le_sup (mem_univ _)))
  rw [rank, show (𝔸.cen p.1 ^ univ.sup N).1 = _ from e.symm, map_sum]
  refine (imageLength_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  obtain ⟨u, v, e⟩ := h i
  rw [← M.act_comp (b := k • 𝔸.h + p.2.2 • 𝔸.h + z.h) (by simpa using z.mem i)]
  exact (imageLength_comp_le_left ..).trans ((rank ..).ge.trans (e ▸ (RankFn.le_mid ..).trans (cohomologyLength_twist₂ ..).le))

variable (𝔸 R) in
def mulMod (x : Subring.center B) (a b : G) : FinPart.map (𝔸.twist R a) ⟶ FinPart.map (𝔸.twist R b) :=
  ⟨fun X => ObjectProperty.homMk ((𝔸.mul R x a b).app X.obj), fun _ _ f => ObjectProperty.hom_ext _ ((𝔸.mul R x a b).naturality f.hom)⟩

include hg in
theorem Coords.NoZero.exists_cycles (no : z.NoZero 𝔸) (X : 𝔸.Mod R) :
    ∃ (Z : _) (i : Z ⟶ _) (p : _ ⟶ Z), IsTri i p ∧ p ≫ i = biproduct.matrix fun T U => (mulMod R 𝔸 (Koszul.coef z.x U T) (g T) (g U)).app X := by
  let i : cycles R z g ⟶ piF R 𝒜 g := ⟨fun _ => GradedSubmodules.incl _, fun _ _ _ => rfl⟩
  let p : piF R 𝒜 g ⟶ cycles R z g := ⟨fun M => ⟨fun a => ModuleCat.ofHom ((((diff R z g).app M).app a).hom.codRestrict _ fun v => funext fun U =>
    Tot.of_injective M _ ((of_diff hg ..).trans (by simp only [of_diff hg, Koszul.d_d]; exact (map_zero _).symm))),
      fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (hom_act ((diff R z g).app M) x v))⟩,
    fun _ _ f => GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr(($((diff R z g).naturality f)).app a v))⟩
  have tri := no.isTri (D := 1) i p (fun _ _ v => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map _ v)) (fun _ _ _ v h => by rw [show v = 0 from Subtype.ext h, map_zero])
    (fun M k a v => by rw [one_smul, pow_one]; exact ⟨_, Subtype.ext (diff_homotopy hg k M v.2)⟩) X.obj.cx
  let A : Mat_ (GenericFibreTheory.Rational.Deg 𝒜) := ⟨_, (⟨g ·⟩)⟩
  let y : A ⟶ A := fun T U => ⟨_, coef_mem hg U T⟩
  let a := (matUnique (onMod 𝔸 R ⋙ (evaluation _ _).obj X)).app A ≪≫ biproduct.mapIso fun T => (onModIso 𝔸 R (A.X T)).app X
  have ha : ((onMod 𝔸 R).map y).app X ≫ a.hom = a.hom ≫ biproduct.matrix fun T U => (mulMod R 𝔸 (Koszul.coef z.x U T) (g T) (g U)).app X :=
    ((matUnique (onMod 𝔸 R ⋙ (evaluation _ _).obj X)).hom.naturality_assoc y _).trans <| .trans (_ ≫= (biproduct.matrix_map ..).trans (.trans
      (congrArg _ (funext₂ fun T U => ObjectProperty.hom_ext _ (onModIso_comm (y T U) X))) (biproduct.map_matrix ..).symm)) (Category.assoc ..).symm
  let b := (NatIso.mapHomologicalComplex (piIso R A).symm (.up ℤ)).app X.obj.cx
  have hb : (((onModules 𝒜 R).map y).mapHomologicalComplex _).app X.obj.cx ≫ b.hom = b.hom ≫ (p.mapHomologicalComplex _).app X.obj.cx ≫ (i.mapHomologicalComplex _).app X.obj.cx :=
    HomologicalComplex.hom_ext _ _ fun k => NatTrans.congr_app (piIso_comm y) (X.obj.cx.X k)
  obtain ⟨c, hc⟩ : ∃ c : (((onMod 𝔸 R).obj A).obj X).obj ≅ _, (((onMod 𝔸 R).map y).app X).hom ≫ c.hom =
      c.hom ≫ (𝔸.Q R).map ((p.mapHomologicalComplex _).app X.obj.cx ≫ (i.mapHomologicalComplex _).app X.obj.cx) :=
    ⟨(model 𝔸 𝔸 _).on X.obj.complexIso ≪≫ (𝔸.Q R).mapIso b,
      ((CommSq.mk ((model 𝔸 𝔸 _).strict (model 𝔸 𝔸 _) (((onModules 𝒜 R).map y).mapHomologicalComplex _) X.obj.complexIso)).vert_comp ((CommSq.mk hb).map (𝔸.Q R))).w⟩
  have fin := no.isFin (E := (𝔸.Q R).obj (((cycles R z g).mapHomologicalComplex _).obj X.obj.cx)) ((RamanujanBound.isFin _).prop_of_iso c (((onMod 𝔸 R).obj A).obj X).2) fun k =>
    ⟨_, _, ((Strict.of (.refl _) ((Axes.Model.twist z.h).on (.refl ((𝔸.Q R).obj (((piF R 𝒜 g).mapHomologicalComplex _).obj X.obj.cx))))
      (((i ≫ homotopy R hg k).mapHomologicalComplex _).app X.obj.cx)).comp
      (.of _ ((Axes.Model.twist z.h).on (.refl _)) ((twistComplex 𝒜 R z.h).map ((p.mapHomologicalComplex _).app X.obj.cx)))).ext (.toTwist _) fun _ _ =>
        by exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (diff_homotopy hg k _ v.2))⟩
  rw [Functor.map_comp] at hc
  generalize (𝔸.Q R).map ((p.mapHomologicalComplex _).app X.obj.cx) = p, (𝔸.Q R).map ((i.mapHomologicalComplex _).app X.obj.cx) = i at tri hc
  let i' : ⟨_, fin⟩ ⟶ ((onMod 𝔸 R).obj A).obj X := ObjectProperty.homMk (i ≫ c.inv)
  let p' : ((onMod 𝔸 R).obj A).obj X ⟶ ⟨_, fin⟩ := ObjectProperty.homMk (c.hom ≫ p)
  have e : p' ≫ i' = ((onMod 𝔸 R).map y).app X := ObjectProperty.hom_ext _ (show (c.hom ≫ p) ≫ i ≫ c.inv = _ by rw [Category.assoc, ← reassoc_of% hc, c.hom_inv_id]; exact Category.comp_id _)
  replace tri : IsTri i' p' := FinPart.isTri_iff.2 (tri.of_iso (.refl _) c.symm (.refl _) (Category.id_comp _).symm ((Category.comp_id _).trans (c.inv_hom_id_assoc _).symm))
  exact ⟨_, i' ≫ a.hom, a.inv ≫ p', tri.of_iso (.refl _) a (.refl _) (Category.id_comp _).symm ((Category.comp_id _).trans (a.hom_inv_id_assoc _).symm),
    by rw [Category.assoc, reassoc_of% e, ha, a.inv_hom_id_assoc]⟩

end FormsAsCovers.Summit.Products.Spans
