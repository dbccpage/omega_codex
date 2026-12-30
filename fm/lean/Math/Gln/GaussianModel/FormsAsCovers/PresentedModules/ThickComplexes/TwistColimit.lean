import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex
import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.Derived
import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Product
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Grand.GradedComplexes FormsAsCovers.Near.Inverse

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {R : Type} [Ring R] {ξ : ℝ → Form 𝒜} {γ : G}

structure IsPowers (ξ : ℝ → Form 𝒜) (γ : G) : Prop where
  deg (δ) : (ξ δ).g = δ • γ
  one : (ξ 0).x = 1
  mul {δ ε : ℝ} : 0 ≤ δ → 0 ≤ ε → (ξ (δ + ε)).x = (ξ ε).x * (ξ δ).x

theorem isPowers_form {𝔸 : Axes 𝒜 r} {P} (K : Tests.Cox 𝔸 P) (p : 0 ≤ K.ord γ) : IsPowers (fun δ => K.form (δ • γ)) γ :=
  have k {δ : ℝ} (l : 0 ≤ δ) : 0 ≤ K.ord (δ • γ) := K.ord.map_smul δ γ ▸ smul_nonneg l p
  ⟨fun _ => rfl, by rw [zero_smul, K.form_zero]; rfl, fun a b => by rw [add_comm, add_smul, K.form_add (k b) (k a)]; rfl⟩

def step (n : ℕ) : ℝ := 1 / (n + 1)

theorem step_pos (n) : 0 < step n := Nat.one_div_pos_of_nat

theorem step_sub {m n} (l : m ≤ n) : 0 ≤ step m - step n := sub_nonneg.2 (Nat.one_div_le_one_div l)

theorem tendsto_step : Tendsto step atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall step_pos⟩

instance instHasExactColimitsOfShapeNatGrModModuleCat : HasExactColimitsOfShape ℕ (GrMod 𝒜 (ModuleCat.{0} R)) :=
  ⟨GrMod.preservesFiniteLimits _ fun _ => ⟨fun _ _ _ => preservesLimitsOfShape_of_natIso (preservesColimitNatIso _).symm⟩⟩

def scalar (M : GrMod 𝒜 (ModuleCat.{0} R)) (y : Form 𝒜) (a b : G) : M.twist a ⟶ M.twist b := GrMod.homMk (fun _ => M.act _ _ y.x) fun _ _ x m =>
  (M.act_comp (by simpa) _ _).trans (.trans (by rw [(y.central x).eq]) (M.act_comp' (by simpa) _ _).symm)

namespace IsPowers
variable (h : IsPowers ξ γ) (M : GrMod 𝒜 (ModuleCat.{0} R))

include h in
theorem act {u v w : ℝ} {a b c : G} (p : 0 ≤ u) (q : 0 ≤ v) (e : u + v = w := by ring) (d : b - a = u • γ := by module) :
    M.act a b (ξ u).x ≫ M.act b c (ξ v).x = M.act a c (ξ w).x := by rw [M.act_comp (d ▸ h.deg u ▸ (ξ u).mem), ← h.mul p q, e]

variable (R) in
def stages : GrMod 𝒜 (ModuleCat.{0} R) ⥤ ℕ ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj M :=
    { obj n := M.twist (-step n • γ)
      map {m n} _ := scalar M (ξ (step m - step n)) _ _
      map_id _ := GrMod.hom_ext fun _ => (congrArg _ (by rw [sub_self, h.one])).trans (M.act_one _)
      map_comp f g := GrMod.hom_ext fun _ => (h.act M (step_sub f.le) (step_sub g.le)).symm }
  map f := ⟨fun _ => (GrMod.twistF 𝒜 _ _).map f, fun _ _ _ => GrMod.hom_ext fun _ => f.comm ..⟩

instance : (h.stages R).Additive := ⟨rfl⟩

instance : PreservesFiniteLimits (h.stages R) :=
  preservesFiniteLimits_of_evaluation _ fun n => (inferInstance : PreservesFiniteLimits (GrMod.twistF 𝒜 (ModuleCat.{0} R) (-step n • γ)))

instance : PreservesFiniteColimits (h.stages R) :=
  preservesFiniteColimits_of_evaluation _ fun n => (inferInstance : PreservesFiniteColimits (GrMod.twistF 𝒜 (ModuleCat.{0} R) (-step n • γ)))

variable (R) in
def almost := h.stages R ⋙ colim

instance : PreservesFiniteLimits (h.almost R) := comp_preservesFiniteLimits ..

instance : PreservesFiniteColimits (h.almost R) := comp_preservesFiniteColimits ..

instance : (h.almost R).Additive := Functor.additive_of_preserves_binary_products _

def ι (n : ℕ) : M.twist (-step n • γ) ⟶ (h.almost R).obj M := colimit.ι ((h.stages R).obj M) n

def out (n : ℕ) (ξ : ℝ → Form 𝒜) (γ : G) : M.twist (-step n • γ) ⟶ M := GrMod.homMk (fun _ => M.act _ _ (ξ (step n)).x) fun _ _ x m =>
  (M.act_comp (by simpa) _ _).trans (.trans (by rw [((ξ _).central x).eq]) (M.act_comp' m _ _).symm)

def desc : (h.almost R).obj M ⟶ M := colimit.desc _ ⟨M, (out M · ξ γ), fun _ n f => GrMod.hom_ext fun _ => h.act M (step_sub f.le) (step_pos n).le⟩

theorem ι_desc (n) : h.ι M n ≫ h.desc M = out M n ξ γ := colimit.ι_desc ..

variable (R) in
def toSelf : h.almost R ⟶ 𝟭 _ := ⟨h.desc, fun M N f => colimit.hom_ext fun n => (ι_colimMap_assoc ..).trans <| (_ ≫= h.ι_desc N n).trans <|
  .trans (GrMod.hom_ext fun _ => (f.comm ..).symm) (h.ι_desc M n =≫ f).symm⟩

theorem exists_factor [BigLength R] {δ : ℝ} {n} (l : δ ∈ Set.Ioo 0 (step n)) (a) : erank ((h.ι M n).app a) ≤ elen (M.obj (a - δ • γ)) ∧
    erank ((h.ι M n).app a) ≤ erank (((h.almost R).obj M).act (a - δ • γ) a (ξ δ).x) := by
  have t := tendsto_step.mono_right nhdsWithin_le_nhds
  obtain ⟨m, i, u, v⟩ := ((eventually_ge_atTop n).and ((t.eventually_le_const l.1).and (t.eventually_le_const (sub_pos.2 l.2)))).exists
  have e : M.act _ _ (ξ (step n - step m)).x ≫ (h.ι M m).app a = (h.ι M n).app a := GrMod.congr_app (colimit.w ((h.stages R).obj M) (homOfLE i)) a
  rw [← e]
  constructor
  · rw [← h.act M (b := a - δ • γ) (w := step n - step m) (a := a + -step n • γ) (sub_nonneg.2 l.2.le) (sub_nonneg.2 u), Category.assoc]
    exact (imageLength_comp_le_left ..).trans (imageLength_le_tgt _)
  rw [← h.act M (b := a - δ • γ + -step m • γ) (w := step n - step m) (a := a + -step n • γ) (sub_nonneg.2 v) l.1.le, Category.assoc]
  exact (imageLength_comp_le_right ..).trans ((congrArg erank ((h.ι M m).comm (a - δ • γ) a _)).trans_le (imageLength_comp_le_right ..))

theorem inverts {g y} (k : Inverts g y M) : Inverts g y ((h.almost R).obj M) := fun a b e => by
  let τ := Functor.whiskerLeft ((h.stages R).obj M) (actNat 𝒜 R a b y)
  have iso (n : ℕ) : IsIso (τ.app n) := k _ _ (by rw [← add_assoc, e])
  have := NatIso.isIso_of_isIso_app τ
  have u (a) := isColimitOfPreserves (GrMod.eval 𝒜 _ a) (colimit.isColimit ((h.stages R).obj M))
  rw [show ((h.almost R).obj M).act a b y = (IsColimit.coconePointsIsoOfNatIso (u a) (u b) (asIso τ)).hom from
    (u a).hom_ext fun n => ((h.ι M n).comm a b y).symm.trans (IsColimit.comp_coconePointsIsoOfNatIso_hom (u a) (u b) (asIso τ) n).symm]
  exact Iso.isIso_hom _

def swapIso (g : G) : (h.stages R).obj (M.twist g) ≅ (h.stages R).obj M ⋙ GrMod.twistF 𝒜 _ g :=
  have k {a b c d : G} (p : a = c) (q : b = d) (x) : M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act c d x := by subst p q; rfl
  NatIso.ofComponents (fun _ => GrMod.isoMk (fun _ => eqToIso (congrArg M.obj (add_right_comm ..))) fun _ _ => k (add_right_comm ..) (add_right_comm ..))
    fun _ => GrMod.hom_ext fun _ => k (add_right_comm ..) (add_right_comm ..) _

def twistApp (g : G) : (h.almost R).obj (M.twist g) ≅ ((h.almost R).obj M).twist g := IsColimit.coconePointsIsoOfNatIso (colimit.isColimit _)
  (GrMod.isColimit (c := (GrMod.twistF 𝒜 _ g).mapCocone (colimit.cocone ((h.stages R).obj M))) fun a =>
    isColimitOfPreserves (GrMod.eval 𝒜 _ (a + g)) (colimit.isColimit ((h.stages R).obj M))) (h.swapIso M g)

theorem ι_twistApp (g n) : h.ι (M.twist g) n ≫ (h.twistApp M g).hom = (h.swapIso M g).hom.app n ≫ (GrMod.twistF 𝒜 _ g).map (h.ι M n) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom ..

theorem ι_map {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (n) : h.ι M n ≫ (h.almost R).map f = (GrMod.twistF 𝒜 _ _).map f ≫ h.ι N n := ι_colimMap ..

theorem hom_ext {M N : GrMod 𝒜 (ModuleCat.{0} R)} {f g : (h.almost R).obj M ⟶ N} (e : ∀ n, h.ι M n ≫ f = h.ι M n ≫ g) : f = g := colimit.hom_ext e

variable (R) in
def twistIso (g : G) : GrMod.twistF 𝒜 _ g ⋙ h.almost R ≅ h.almost R ⋙ GrMod.twistF 𝒜 _ g :=
  NatIso.ofComponents (h.twistApp · g) fun {M N} f => h.hom_ext fun n => by
    have k {a b : G} (p : a = b) : f.app a ≫ eqToHom (congrArg N.obj p) = eqToHom (congrArg M.obj p) ≫ f.app b := by subst p; rfl
    rw [Functor.comp_map, reassoc_of% h.ι_map, h.ι_twistApp, reassoc_of% h.ι_twistApp]
    refine .trans ?_ ((h.swapIso M g).hom.app n ≫= (GrMod.twistF 𝒜 _ g).congr_map (h.ι_map f n)).symm
    exact GrMod.hom_ext fun a => k (add_right_comm ..) =≫ (h.ι N n).app (a + g)

theorem map_toTwist (y : Form 𝒜) (M) : (h.almost R).map ((toTwistF 𝒜 _ y.cen y.g).app M) ≫ (h.twistApp M y.g).hom =
    (toTwistF 𝒜 _ y.cen y.g).app ((h.almost R).obj M) := h.hom_ext fun n => by
  have k {a b c : G} (p : b = c) : M.act a b y.x ≫ eqToHom (congrArg M.obj p) = M.act a c y.x := by subst p; rfl
  rw [reassoc_of% h.ι_map, h.ι_twistApp]
  exact GrMod.hom_ext fun a => (k (add_right_comm ..) =≫ (h.ι M n).app (a + y.g)).trans ((h.ι M n).comm a (a + y.g) y.x)

include h in
variable (R) in
theorem exists_large [BigLength R] (𝔸 : Axes 𝒜 r) : ∃ F : 𝔸.Large R → 𝔸.Large R, (∀ {X Y Z}, IsExt X Y Z → IsExt (F X) (F Y) (F Z)) ∧ ∀ E,
    (∀ y, Kills y (𝟙 E) → Kills y (𝟙 (F E))) ∧ ∃ u : F E ⟶ E, ∀ a j, (∀ n, hrank (E.times (ξ (step n)).cen (ξ (step n)).g) (a - step n • γ) j ≤ hrank u a j) ∧
      ∀ c < (F E).hl a j, ∀ᶠ δ : ℝ in 𝓝[>] 0, c < E.hl (a - δ • γ) j ∧ c < hrank ((F E).times (ξ δ).cen (ξ δ).g) (a - δ • γ) j := by
  have len (M : GrMod 𝒜 (ModuleCat.{0} R)) (a) : elen (((h.almost R).obj M).obj a) = ⨆ n, erank ((h.ι M n).app a) :=
    objectLength_of_isColimit_filtered (isColimitOfPreserves (GrMod.eval 𝒜 _ a) (colimit.isColimit ((h.stages R).obj M)))
  obtain ⟨D⟩ := nonempty_derived 𝔸 𝔸 (h.almost R) fun M z a => (len M a).trans (ENNReal.iSup_eq_zero.2 fun _ => le_zero_iff.1 ((imageLength_le_src _).trans (z _).le))
  let := D.shift; have := D.tri
  refine ⟨D.F.obj, fun t => t.map _, fun E => ?_⟩
  have i : E ≅ (𝔸.Q R).obj ((𝔸.cech R).obj E.cx) := E.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))
  have s := 𝔸.saturated_cech E.cx
  have s' := FormsAsCovers.Shear.Segre.saturated_cech_map 𝔸 𝔸 (h.almost R) id (fun _ M => h.inverts M) E.cx
  generalize (𝔸.cech R).obj E.cx = K at i s s'
  refine ⟨fun y z => ?_, (D.on s i).hom ≫ (𝔸.Q R).map (((h.toSelf R).mapHomologicalComplex _).app K) ≫ i.inv, fun a j => ?_⟩
  · obtain ⟨e, k⟩ := D.exists_twist (h.twistIso R y.g) E
    rw [kills_id] at z ⊢
    rw [← k y.cen y.cen (h.map_toTwist y), z, Functor.map_zero, zero_comp]
  have e : (((h.almost R).mapHomologicalComplex _).obj K).homology j ≅ (h.almost R).obj (K.homology j) := (K.sc j).mapHomologyIso (h.almost R)
  have hl {E K} (i : E ≅ (𝔸.Q R).obj K) (s : ∀ a, 𝔸.Saturated K a) (a) : E.hl a j = elen ((K.homology j).obj a) :=
    (cohomologyLength_congr₂ i a j).trans ((cohomologyLength_of_saturated₂ (s a) j).trans (objectLength_congr ((K.sc j).mapHomologyIso (GrMod.eval 𝒜 _ a))))
  refine ⟨fun n => ?_, fun c l => ?_⟩
  · rw [hrank_times s i, h.deg, sub_add_cancel, hrank_iso_comp, hrank_comp_iso, hrank_Q (L := K) _ (s' a) (s a), sub_eq_add_neg, ← neg_smul]
    refine (congrArg erank (GrMod.congr_app (h.ι_desc (K.homology j) n) a)).ge.trans ((imageLength_comp_le_right ..).trans_eq ?_)
    refine (congrArg erank (NatTrans.app_homology (Functor.whiskerRight (h.toSelf R) (GrMod.eval 𝒜 _ a)) (K.sc j))).trans ?_
    rw [imageLength_epi_comp, imageLength_comp_mono]; rfl
  obtain ⟨n, l⟩ := lt_iSup_iff.1 (l.trans_eq ((hl (D.on s i) s' a).trans ((objectLength_congr ((GrMod.eval 𝒜 _ a).mapIso e)).trans (len _ a))))
  filter_upwards [Ioo_mem_nhdsGT (step_pos n)] with δ m
  rw [hl i s, hrank_times s' (D.on s i), h.deg, sub_add_cancel, erank_act e]
  exact (h.exists_factor _ m a).imp l.trans_le l.trans_le

end IsPowers
end FormsAsCovers.Language.Thick
