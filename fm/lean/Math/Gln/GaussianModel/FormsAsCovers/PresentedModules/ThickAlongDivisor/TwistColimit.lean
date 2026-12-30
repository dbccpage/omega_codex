import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.AllRanks.Complexes.CurveCohomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language.True
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology FormsAsCovers.Tests
open scoped ENNReal

def lag (n : ℕ) : ℝ := -(n + 1 : ℝ)⁻¹

theorem strictMono_lag : StrictMono lag := fun _ _ l => by unfold lag; gcongr

theorem lag_lt_zero (n) : lag n < 0 := neg_neg_of_pos (by positivity)

variable {G B S P R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Module ℝ G] (K : Cox 𝔸 P) {γ : G} (pos : 0 ≤ K.ord γ) [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R))

include pos in
theorem act_eqn {a b c} {s t u : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) (e : b - a = s • γ := by module) (w : t + s = u := by ring) :
    M.act a b (K.form (s • γ)).x ≫ M.act b c (K.form (t • γ)).x = M.act a c (K.form (u • γ)).x := by
  rw [M.act_comp (e ▸ (K.form (s • γ)).mem), ← w, add_smul, K.form_add (by simpa using smul_nonneg q pos) (by simpa using smul_nonneg p pos)]; rfl

abbrev twists : ℕ ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj n := M.twist (lag n • γ)
  map {n m} _ := (twistMultiplication _ _ (K.form ((lag m - lag n) • γ)).cen _ _).app M
  map_id n := GrMod.hom_ext fun a => by rw [sub_self, zero_smul, K.form_zero]; exact M.act_one _
  map_comp {l m n} f g := GrMod.hom_ext fun a => (act_eqn K pos M (a := a + lag l • γ) (b := a + lag m • γ) (u := lag n - lag l)
    (sub_nonneg.2 (strictMono_lag.monotone f.le)) (sub_nonneg.2 (strictMono_lag.monotone g.le))).symm

variable (R) in
abbrev twistSequenceFunctor : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ℕ ⥤ ModuleCat.{0} R) where
  obj M := GrMod.flip (twists K pos M)
  map f := ⟨fun _ => ⟨fun _ => f.app _, fun _ _ _ => f.comm ..⟩, fun _ _ _ => NatTrans.ext (funext fun _ => f.comm ..)⟩

instance : (twistSequenceFunctor R K pos).Additive := ⟨rfl⟩

instance : PreservesFiniteLimits (twistSequenceFunctor R K pos) := GrMod.preservesFiniteLimits _ fun a => preservesFiniteLimits_of_evaluation _ fun n =>
  inferInstanceAs (PreservesFiniteLimits (GrMod.eval 𝒜 (ModuleCat.{0} R) (a + lag n • γ)))

instance : PreservesFiniteColimits (twistSequenceFunctor R K pos) := GrMod.preservesFiniteColimits _ fun a => preservesFiniteColimits_of_evaluation _ fun n =>
  inferInstanceAs (PreservesFiniteColimits (GrMod.eval 𝒜 (ModuleCat.{0} R) (a + lag n • γ)))

local instance instAdditiveFunctorNatModuleCatColim : (colim (J := ℕ) (C := ModuleCat.{0} R)).Additive := ⟨colimit.hom_ext fun j => by simp [colim]⟩

variable (R) in
abbrev almost := twistSequenceFunctor R K pos ⋙ GrMod.mapCoefficientsFunctor 𝒜 colim

instance : PreservesFiniteLimits (almost R K pos) := comp_preservesFiniteLimits ..
instance : PreservesFiniteColimits (almost R K pos) := comp_preservesFiniteColimits ..
instance : (almost R K pos).Additive := inferInstance

abbrev into (a n) : M.obj (a + lag n • γ) ⟶ ((almost R K pos).obj M).obj a := colimit.ι (((twistSequenceFunctor R K pos).obj M).obj a) n

theorem into_act (a b n x) : into K pos M a n ≫ ((almost R K pos).obj M).act a b x = M.act _ _ x ≫ into K pos M b n :=
  ι_colimMap (((twistSequenceFunctor R K pos).obj M).act a b x) n

theorem into_eq (a) {n m} (l : n ≤ m) : M.act _ _ (K.form ((lag m - lag n) • γ)).x ≫ into K pos M a m = into K pos M a n :=
  colimit.w (((twistSequenceFunctor R K pos).obj M).obj a) (homOfLE l)

theorem tame_almost : 𝔸.Tame (almost R K pos) 𝔸 where
  torsion M h i a m := by
    obtain ⟨n, m, rfl⟩ := Concrete.colimit_exists_rep (((twistSequenceFunctor R K pos).obj M).obj a) m
    exact (h i _ m).imp fun _ e b => congr($(into_act K pos M a b n _) m).trans ((congrArg (into K pos M b n).hom (e _)).trans (map_zero _))
  inverts i M h a b e :=
    have : IsIso (((twistSequenceFunctor R K pos).obj M).act a b (𝔸.x i)) := (NatTrans.isIso_iff_isIso_app _).2 fun _ => h _ _ (by rw [← e, add_assoc])
    colim.map_isIso _

attribute [local instance] HasDerivedCategory.standard in
theorem saturated_almost (L a) : 𝔸.Saturated (((almost R K pos).mapHomologicalComplex _).obj ((𝔸.cech R).obj L)) a :=
  have i L := (𝔸.loc R).prop_iff_of_iso ((almost R K pos).mapDerivedCategoryFactors.app L)
  𝔸.saturated_of_loc ((i _).1 (𝔸.cech_induction ((𝔸.loc R).inverseImage (almost R K pos).mapDerivedCategory)
    (fun k _ c => (i _).2 (𝔸.loc_of_inverts (𝔸.form k) (fun _ t => t k) fun n => (tame_almost K pos).inverts k _ (c n))) L)) a

variable (R) in
def intoNat (n : ℕ) : GrMod.twistF 𝒜 _ (lag n • γ) ⟶ almost R K pos where
  app M := ⟨(into K pos M · n), fun a b x => (into_act K pos M a b n x).symm⟩
  naturality _ _ f := GrMod.hom_ext fun a => (ι_colimMap (((twistSequenceFunctor R K pos).map f).app a) n).symm

def onto (a b) : ((almost R K pos).obj M).obj a ⟶ M.obj b :=
  colimit.desc (((twistSequenceFunctor R K pos).obj M).obj a) ⟨M.obj b, fun m => M.act _ _ (K.form (-lag m • γ)).x, fun l m f =>
    act_eqn K pos M (a := a + lag l • γ) (b := a + lag m • γ) (u := -lag l) (sub_nonneg.2 (strictMono_lag.monotone f.le)) (neg_nonneg.2 (lag_lt_zero m).le)⟩

@[reassoc] theorem into_onto (a b n) : into K pos M a n ≫ onto K pos M a b = M.act _ _ (K.form (-lag n • γ)).x := colimit.ι_desc ..

theorem into_ext {a X} {f g : ((almost R K pos).obj M).obj a ⟶ X} (h : ∀ n, into K pos M a n ≫ f = into K pos M a n ≫ g) : f = g := colimit.hom_ext h

variable (R) in
def ontoNat : almost R K pos ⟶ GrMod.twistF 𝒜 _ 0 where
  app M := ⟨fun a => onto K pos M a (a + 0), fun a b x => into_ext K pos M fun n => by
    rw [← Category.assoc, into_act, Category.assoc, into_onto, into_onto_assoc]
    exact ((twistMultiplication 𝒜 _ (K.form (-lag n • γ)).cen (lag n • γ) 0).app M).comm a b x⟩
  naturality M N f := GrMod.hom_ext fun a => into_ext K pos M fun n =>
    (ι_colimMap_assoc (((twistSequenceFunctor R K pos).map f).app a) n _).trans <| (_ ≫= into_onto K pos N a _ n).trans <| (f.comm ..).symm.trans (into_onto_assoc K pos M a _ n _).symm

variable [BigLength R]

theorem elen_almost_eq_iSup_erank (a) : elen (((almost R K pos).obj M).obj a) = ⨆ n, erank (into K pos M a n) := objectLength_of_isColimit_filtered (colimit.isColimit _)

theorem hl_almost_cech_eq_iSup_erank (L a j) : ((𝔸.Q R).obj (((almost R K pos).mapHomologicalComplex _).obj ((𝔸.cech R).obj L))).hl a j =
    ⨆ n, erank (into K pos (((𝔸.cech R).obj L).homology j) a n) := (Grand.GradedComplexes.homologyLength_eq_of_saturated (saturated_almost K pos L) a j).trans
  ((objectLength_congr ((GrMod.eval 𝒜 _ a).mapIso ((Serre.homologyIso (almost R K pos) j).app _))).trans (elen_almost_eq_iSup_erank ..))

instance : Derives 𝔸 𝔸 (almost R K pos) := ⟨fun {E} h a j =>
  have := 𝔸.isIso_HC ((𝔸.isoMod_toCech E.as).map _ (tame_almost K pos).torsion) a j
  (objectLength_congr (@asIso _ _ _ _ _ this)).trans <| (cohomologyLength_Qh_obj ..).symm.trans <| (hl_almost_cech_eq_iSup_erank K pos E.as a j).trans <| ENNReal.iSup_eq_zero.2 fun _ =>
    nonpos_iff_eq_zero.1 ((imageLength_le_src _).trans_eq ((objectLength_congr (𝔸.cechIso E.as _ j)).symm.trans (h _ j)))⟩

theorem exists_ranks (E : 𝔸.Large R) : letI F := (derive 𝔸 𝔸 (almost R K pos)).obj E
    ∃ u : ℕ → G → ℤ → ℝ≥0∞, Monotone u ∧ (∀ a j, F.hl a j = ⨆ n, u n a j) ∧
      (∀ n a j, hrank (E.times (K.form (-lag n • γ)).cen (-lag n • γ)) (a + lag n • γ) j ≤ u n a j ∧ u n a j ≤ E.hl (a + lag n • γ) j) ∧
      ∀ n, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a j, u n (a + δ • γ) j ≤ hrank (F.times (K.form (δ • γ)).cen (δ • γ)) a j := by
  have i := E.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app E.cx))
  generalize E.cx = L at i
  have i' := (model 𝔸 𝔸 (almost R K pos)).on i
  refine ⟨fun n a j => erank (into K pos (((𝔸.cech R).obj L).homology j) a n), fun n m l a j => ?_, fun a j => (cohomologyLength_congr₂ i' a j).trans (hl_almost_cech_eq_iSup_erank ..),
    fun n a j => ⟨?_, (imageLength_le_src _).trans ((cohomologyLength_congr₂ i _ j).trans (Grand.GradedComplexes.homologyLength_eq_of_saturated (𝔸.saturated_cech L) _ j)).ge⟩, fun n => ?_⟩
  · dsimp only; rw [← into_eq K pos _ a l]; exact imageLength_comp_le_right ..
  · rw [hrank_times (𝔸.saturated_cech L) i]
    dsimp only
    generalize ((𝔸.cech R).obj L).homology j = M, a + lag n • γ + -lag n • γ = b
    exact (congrArg erank (colimit.ι_desc (F := ((twistSequenceFunctor R K pos).obj M).obj a) ⟨M.obj b, fun m => M.act _ _ (K.form (-lag m • γ)).x, fun l m f =>
      act_eqn K pos M (a := a + lag l • γ) (b := a + lag m • γ) (u := -lag l) (sub_nonneg.2 (strictMono_lag.monotone f.le)) (neg_nonneg.2 (lag_lt_zero m).le)⟩ n)).ge.trans
      (imageLength_comp_le_left ..)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (strictMono_lag n.lt_add_one))] with δ m a j
  have e := (Serre.homologyIso (almost R K pos) j).app ((𝔸.cech R).obj L)
  rw [hrank_times (saturated_almost K pos L) i']
  refine le_trans ?_ ((imageLength_comp_le_left _ (e.hom.app (a + δ • γ))).trans' (imageLength_comp_le_right (e.inv.app a) _))
  erw [e.hom.comm, GrMod.inv_hom_app_assoc]
  refine le_trans ?_ (imageLength_comp_le_right (into K pos (((𝔸.cech R).obj L).homology j) a (n + 1)) _)
  erw [into_act]
  rw [← into_eq K pos _ _ (n.le_add_right 1), ← act_eqn K pos _ (a := a + δ • γ + lag n • γ) (b := a + lag (n + 1) • γ) (u := lag (n + 1) - lag n)
    (sub_nonneg.2 m.2.le) m.1.le, Category.assoc]
  exact imageLength_comp_le_right ..

theorem exists_onto (E : 𝔸.Large R) : ∃ f : (derive 𝔸 𝔸 (almost R K pos)).obj E ⟶ E,
    ∀ n a j, hrank (E.times (K.form (-lag n • γ)).cen (-lag n • γ)) (a + lag n • γ) j ≤ hrank f a j := by
  refine ⟨((model ..).lift (.twist 0) ((ontoNat R K pos).mapHomologicalComplex _)).app E ≫ (𝔸.twistZero R).hom.app E, fun n a j => ?_⟩
  have e := (((Model.twist _).strict (model 𝔸 𝔸 (almost R K pos)) ((intoNat R K pos n).mapHomologicalComplex _) E.complexIso).comp
    ((model ..).strict (.twist 0) ((ontoNat R K pos).mapHomologicalComplex _) E.complexIso)).ext (Strict.mul (x := (K.form (-lag n • γ)).cen) (i := E.complexIso))
    fun _ _ => into_onto ..
  rw [hrank_comp_iso, ← hrank_twist, ← hrank_comp_iso _ ((𝔸.twistAdd R (-lag n • γ) (lag n • γ) 0 (by simp)).hom.app E), twist_map_toTwist, ← e]
  exact hrank_comp_le_right ..

end FormsAsCovers.Language.True
