import Gln.Results.AllFields.DeRham.PeriodSheafDefs

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

section

variable {C U : Type 1} [Category.{0} C] [Category.{0} U] {R : Type} [CommRing R]

theorem same_of_adj {F : C ⥤ ModuleCat.{0} R} {L : C ⥤ U} {G : U ⥤ C} (adj : L ⊣ G) (bij : ∀ c, Bijective (F.map (adj.unit.app c))) : Same G F := fun q => by
  have h := bijective_of_adj adj (𝟙 (G ⋙ F)) bij q
  rwa [show (fun x : FunctorExtGroup (ZZ C) F q => FunctorExtGroup.map (P := ZZ U) (𝟙 (G ⋙ F)) (FunctorExtGroup.res G (P := ZZ C) x)) = FunctorExtGroup.res G (P := ZZ C) from
    funext fun x => FunctorExtGroup.mapA_id _] at h

theorem same_of_piece (G : U ⥤ C) [G.Full] [G.Faithful] (F : C ⥤ ModuleCat.{0} R) (P : U → Prop)
    (h : ∀ c, ∃ (u : U) (a : c ⟶ G.obj u), P u ∧ Bijective (F.map a) ∧ ∀ u', P u' → ∀ b : c ⟶ G.obj u', ∃! b' : u ⟶ u', a ≫ G.map b' = b) :
    Same G F := fun q => by
  let ι := ObjectProperty.ι (C := U) P
  obtain ⟨L, adj, bij⟩ := Inclusion.exists_adj (ι ⋙ G) (fun _ _ a => Bijective (F.map a)) fun c => by
    obtain ⟨u, a, hu, ha, uni⟩ := h c
    refine ⟨⟨u, hu⟩, a, ha, fun d b => ?_⟩
    obtain ⟨b', e, un⟩ := uni d.obj d.property b
    exact ⟨⟨b'⟩, e, fun v hv => ObjectProperty.hom_ext _ (un v.hom hv)⟩
  obtain ⟨L', adj', bij'⟩ := Inclusion.exists_adj ι (fun _ _ a => Bijective ((G ⋙ F).map a)) fun c => by
    obtain ⟨u, a, hu, ha, uni⟩ := h (G.obj c)
    obtain ⟨a, rfl⟩ := G.map_surjective a
    refine ⟨⟨u, hu⟩, a, ha, fun d b => ?_⟩
    obtain ⟨b', e, un⟩ := uni d.obj d.property (G.map b)
    exact ⟨⟨b'⟩, G.map_injective ((G.map_comp _ _).trans e), fun v hv => ObjectProperty.hom_ext _ (un v.hom ((G.map_comp _ _).symm.trans (congrArg G.map hv)))⟩
  have b₁ : Bijective fun x : Abelian.Ext.{2} (ZZ C) ((ab R).obj F) q => CoefA.rz (ι ⋙ G) x := same_of_adj adj bij q
  have b₂ : Bijective fun x : Abelian.Ext.{2} (ZZ U) (G ⋙ (ab R).obj F) q => CoefA.rz ι x := same_of_adj adj' bij' q
  rw [← funext (CoefA.extRestrict_extRestrict G ι)] at b₁
  exact (Bijective.of_comp_iff' b₂ fun x : Abelian.Ext.{2} (ZZ C) ((ab R).obj F) q => CoefA.rz G x).1 b₁

theorem same_of_zero (G : U ⥤ C) (F : C ⥤ ModuleCat.{0} R) (h : ∀ c (x : F.obj c), x = 0) : Same G F := fun q => by
  have z {D : Type 1} [Category.{0} D] (P : Fab D) (E : D ⥤ ModuleCat.{0} R) (h : ∀ c (x : E.obj c), x = 0) (x : FunctorExtGroup P E q) : x = 0 := by
    have e : (1 : R) • 𝟙 E = (0 : R) • 𝟙 E := NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun _ => (h _ _).trans (h _ _).symm))
    rw [← one_smul R x, FunctorExtGroup.smul_def, e, ← FunctorExtGroup.smul_def, zero_smul]
  exact ⟨fun x y _ => (z _ F h x).trans (z _ F h y).symm, fun y => ⟨0, (z _ (G ⋙ F) (fun _ => h _) _).trans (z _ (G ⋙ F) (fun _ => h _) y).symm⟩⟩

variable (F : C ⥤ ModuleCat.{0} R) (P : C → Prop)

def dead (c : C) : Submodule R (F.obj c) := ⨅ (c' : C) (u : c ⟶ c') (_ : P c'), LinearMap.ker (F.map u).hom

theorem mem_annihilated {c : C} {x : F.obj c} : x ∈ dead F P c ↔ ∀ c' (u : c ⟶ c'), P c' → F.map u x = 0 := by
  simp only [dead, Submodule.mem_iInf, LinearMap.mem_ker]

def quotientByVanishingSections : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (F.obj c ⧸ dead F P c)
  map u := ModuleCat.ofHom (Submodule.mapQ _ _ (F.map u).hom fun x hx => (mem_annihilated F P).2 fun c' v h =>
    (F.map_comp_apply u v x).symm.trans ((mem_annihilated F P).1 hx c' _ h))
  map_id c := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => congrArg Submodule.Quotient.mk (F.map_id_apply c x)))
  map_comp u v := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => congrArg Submodule.Quotient.mk (F.map_comp_apply u v x)))

variable {P} {P' : C → Prop}

theorem vanishingSections_le_of_imp (h : ∀ c, P' c → P c) (c : C) : dead F P c ≤ dead F P' c := fun _ hx =>
  (mem_annihilated F P').2 fun c' u k => (mem_annihilated F P).1 hx c' u (h c' k)

def supportedPartMap (h : ∀ c, P' c → P c) : quotientByVanishingSections F P ⟶ quotientByVanishingSections F P' where
  app c := ModuleCat.ofHom (Submodule.factor (vanishingSections_le_of_imp F h c))
  naturality _ _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

theorem mk_surj (c : C) (x : (quotientByVanishingSections F P).obj c) : ∃ y : F.obj c, (dead F P c).mkQ y = x := Submodule.Quotient.mk_surjective _ x

theorem supportedPartMap_mk (h : ∀ c, P' c → P c) (c : C) (y : F.obj c) : (supportedPartMap F h).app c ((dead F P c).mkQ y) = (dead F P' c).mkQ y := rfl

theorem mk_eq (c : C) (x y : F.obj c) : @Eq ((quotientByVanishingSections F P).obj c) ((dead F P c).mkQ x) ((dead F P c).mkQ y) ↔ x - y ∈ dead F P c :=
  Submodule.Quotient.eq _

theorem mk_zero (c : C) (x : F.obj c) : @Eq ((quotientByVanishingSections F P).obj c) ((dead F P c).mkQ x) 0 ↔ x ∈ dead F P c := Submodule.Quotient.mk_eq_zero _

theorem supportedPartMap_comp {P'' : C → Prop} (h : ∀ c, P' c → P c) (h' : ∀ c, P'' c → P' c) : supportedPartMap F h ≫ supportedPartMap F h' = supportedPartMap F fun c k => h c (h' c k) :=
  NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := mk_surj F c x
    exact (congrArg ((supportedPartMap F h').app c) (supportedPartMap_mk F h c x)).trans ((supportedPartMap_mk F h' c x).trans (supportedPartMap_mk F (fun c k => h c (h' c k)) c x).symm)))

theorem same_union (glue : St_Glue) (G : U ⥤ C) {P₀ P₁ P₂ P₃ : C → Prop} (a₁ : ∀ c, P₁ c → P₀ c) (a₂ : ∀ c, P₂ c → P₀ c) (b₁ : ∀ c, P₃ c → P₁ c)
    (b₂ : ∀ c, P₃ c → P₂ c) (inf : ∀ c, dead F P₁ c ⊓ dead F P₂ c ≤ dead F P₀ c) (sup : ∀ c, dead F P₃ c ≤ dead F P₁ c ⊔ dead F P₂ c) :
    Same G (quotientByVanishingSections F P₁) → Same G (quotientByVanishingSections F P₂) → Same G (quotientByVanishingSections F P₃) → Same G (quotientByVanishingSections F P₀) := by
  refine glue G (supportedPartMap F a₁) (supportedPartMap F a₂) (supportedPartMap F b₁) (supportedPartMap F b₂) ((supportedPartMap_comp F a₁ b₁).trans (supportedPartMap_comp F a₂ b₂).symm)
    (fun c x h₁ h₂ => ?_) (fun c x₁ x₂ h => ?_) fun c y => ?_
  · obtain ⟨x, rfl⟩ := mk_surj F c x
    exact (mk_zero F c x).2 (inf c ⟨(mk_zero F c x).1 ((supportedPartMap_mk F a₁ c x).symm.trans h₁), (mk_zero F c x).1 ((supportedPartMap_mk F a₂ c x).symm.trans h₂)⟩)
  · obtain ⟨x₁, rfl⟩ := mk_surj F c x₁
    obtain ⟨x₂, rfl⟩ := mk_surj F c x₂
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (sup c ((mk_eq F c x₁ x₂).1 ((supportedPartMap_mk F b₁ c x₁).symm.trans (h.trans (supportedPartMap_mk F b₂ c x₂)))))
    refine ⟨(dead F P₀ c).mkQ (x₁ - a), (supportedPartMap_mk F a₁ c _).trans ((mk_eq F c _ _).2 ?_), (supportedPartMap_mk F a₂ c _).trans ((mk_eq F c _ _).2 ?_)⟩
    · rw [sub_sub_cancel_left]
      exact neg_mem ha
    · rwa [sub_right_comm, ← e, add_sub_cancel_left]
  · obtain ⟨y, rfl⟩ := mk_surj F c y
    exact ⟨(dead F P₁ c).mkQ y, supportedPartMap_mk F b₁ c y⟩

theorem map_bijective_of_surjective_of_factors {c c' : C} (a : c ⟶ c') (surj : Surjective (F.map a)) (uni : ∀ d (b : c ⟶ d), P d → ∃ b', a ≫ b' = b) :
    Bijective ((quotientByVanishingSections F P).map a) := by
  refine ⟨(injective_iff_map_eq_zero ((quotientByVanishingSections F P).map a).hom).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_annihilated F P).2 fun d b h => ?_)
    obtain ⟨b', rfl⟩ := uni d b h
    exact (F.map_comp_apply a b' x).trans ((mem_annihilated F P).1 ((Submodule.Quotient.mk_eq_zero _).1 hx) d b' h)
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := surj y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem same_of_forall_property (glue : St_Glue) (G : U ⥤ C) (all : ∀ c, P c) (h : Same G (quotientByVanishingSections F P)) : Same G F := by
  let m : F ⟶ quotientByVanishingSections F P := { app c := ModuleCat.ofHom (dead F P c).mkQ, naturality _ _ _ := rfl }
  refine glue G m m (𝟙 _) (𝟙 _) rfl (fun c x h _ => ?_) (fun c x₁ x₂ e => ?_) (fun _ => surjective_id) h h h
  · exact (F.map_id_apply c x).symm.trans ((mem_annihilated F P).1 ((Submodule.Quotient.mk_eq_zero _).1 h) c (𝟙 c) (all c))
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
    exact ⟨x, rfl, e⟩

end

variable {p : ℕ} [Fact p.Prime]

section

variable {P : Pts p} {R : Type} [CommRing R] (K : PerfectTestObject p ⥤ ModuleCat.{0} R) {S S' : Part P} (T : Part P) (le : ∀ c x, S'.S c x → S.S c x)

theorem hom_pt {c c' : S.pts.h.Elements} (u : c ⟶ c') : P.h.map u.1 c.2.1 = c'.2.1 := congrArg Subtype.val u.2

theorem mem_vanishing_part_iff (c : S.pts.h.Elements) (y : K.obj c.1) : y ∈ dead (Functor.Elements.π S.pts.h ⋙ K) (fun c => T.S c.1 c.2.1) c ↔
    ∀ c' (u : c.1 ⟶ c'), T.S c' (P.h.map u c.2.1) → K.map u y = 0 :=
  (mem_annihilated (Functor.Elements.π S.pts.h ⋙ K) _).trans ⟨fun h c' u hu => h (S.pts.h.elementsMk c' (S.pts.h.map u c.2)) ⟨u, rfl⟩ hu,
    fun h c' u hu => h c'.1 u.1 ((hom_pt u).symm ▸ hu)⟩

abbrev InclusionOfPointCategories : S'.pts.h.Elements ⥤ S.pts.h.Elements := NatTrans.mapElements (Part.incl le).f

instance instFaithfulElementsTobHPtsGS : (InclusionOfPointCategories le).Faithful := ⟨fun e => Functor.Elements.hom_ext (congrArg Functor.Elements.Hom.hom e :)⟩

instance instFullElementsTobHPtsGS : (InclusionOfPointCategories le).Full := ⟨fun a => ⟨⟨a.1, Subtype.ext (hom_pt a :)⟩, rfl⟩⟩

theorem same_part (sub : ∀ c x, T.S c x → S'.S c x) (arrow : ∀ c x, ∃ (c' : PerfectTestObject p) (a : c ⟶ c'), T.S c' (P.h.map a x) ∧ Surjective (K.map a) ∧
    ∀ (d : PerfectTestObject p) (b : c ⟶ d), T.S d (P.h.map b x) → ∃! b' : c' ⟶ d, a ≫ b' = b) :
    Same (InclusionOfPointCategories le) (quotientByVanishingSections (Functor.Elements.π S.pts.h ⋙ K) fun c => T.S c.1 c.2.1) := by
  refine same_of_piece _ _ (fun c => T.S c.1 c.2.1) fun c => ?_
  obtain ⟨c', a, ha, surj, uni⟩ := arrow c.1 c.2.1
  have key {d : S.pts.h.Elements} (b : c ⟶ d) {b' : c' ⟶ d.1} (e : a ≫ b' = b.1) : P.h.map b' (P.h.map a c.2.1) = d.2.1 :=
    (P.h.map_comp_apply a b' _).symm.trans ((congrArg (fun t => P.h.map t c.2.1) e).trans (hom_pt b))
  refine ⟨S'.pts.h.elementsMk c' ⟨P.h.map a c.2.1, sub _ _ ha⟩, ⟨a, rfl⟩, ha, map_bijective_of_surjective_of_factors _ _ surj fun d b h => ?_, fun u hu b => ?_⟩
  · obtain ⟨b', e, -⟩ := uni d.1 b.1 ((hom_pt b).symm ▸ h)
    exact ⟨⟨b', Subtype.ext (key b e)⟩, Functor.Elements.hom_ext e⟩
  · obtain ⟨b', e, un⟩ := uni _ b.1 ((hom_pt b).symm ▸ hu)
    exact ⟨⟨b', Subtype.ext (key b e :)⟩, Functor.Elements.hom_ext e,
      fun v hv => Functor.Elements.hom_ext (un v.1 (congrArg Functor.Elements.Hom.hom hv :))⟩

end

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (S : Part (padicSchemePoints f)) (k n : ℕ)

abbrev PeriodSheafOnPoints : S.pts.h.Elements ⥤ ModuleCat.{0} (Ainf p) := Functor.Elements.π S.pts.h ⋙ (cA p k n).F

def Lies (T : Set X) (c : S.pts.h.Elements) : Prop := (inside f T).S c.1 c.2.1

theorem mem_vanishingSections_iff_vanishesOver (T : Set X) (c : S.pts.h.Elements) (y : AA c.1 k n) : y ∈ dead (PeriodSheafOnPoints S k n) (Lies S T) c ↔ VanishesOver T c.2.1.1 y :=
  mem_vanishing_part_iff (cA p k n).F (inside f T) c y

variable {S} {S' : Part (padicSchemePoints f)} (le : ∀ c x, S'.S c x → S.S c x)

theorem same_closed (K : St_Kernel p) {T : Set X} (hT : IsClosed T) (sub : ∀ c (x : (padicSchemePoints f).h.obj c), GenericFibreMapsInto p T x.1 → S'.S c x) :
    Same (InclusionOfPointCategories le) (quotientByVanishingSections (PeriodSheafOnPoints S k n) (Lies S T)) :=
  same_part (cA p k n).F (inside f T) le sub fun c x => (K.arrow hT c x.1).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1 k n, h.2.2⟩

theorem same_sUnion (glue : St_Glue) (K : St_Kernel p) (m : ℕ) : ∀ T : Fin m → Set X, (∀ a, IsClosed (T a)) →
    (∀ a c (x : (padicSchemePoints f).h.obj c), GenericFibreMapsInto p (T a) x.1 → S'.S c x) → Same (InclusionOfPointCategories le) (quotientByVanishingSections (PeriodSheafOnPoints S k n) (Lies S (⋃ a, T a))) := by
  induction m with
  | zero =>
    refine fun T _ _ => same_of_zero _ _ fun c x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Set.iUnion_of_empty]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_vanishingSections_iff_vanishesOver S k n _ c x).2 fun c' u hu => K.empty c' _ k n _ hu)
  | succ m ih =>
    intro T hT sub
    have cl : IsClosed (⋃ a : Fin m, T a.succ) := isClosed_iUnion_of_finite fun a => hT a.succ
    have h₃ := ih (fun a => T 0 ∩ T a.succ) (fun a => (hT 0).inter (hT _)) fun a c x h => sub 0 c x fun q hq => (h q hq).1
    rw [← Set.inter_iUnion] at h₃
    rw [show ⋃ a, T a = T 0 ∪ ⋃ a : Fin m, T a.succ from Set.ext fun x => by simp [Fin.exists_fin_succ]]
    refine same_union _ glue _ (fun c h q hq => .inl (h q hq)) (fun c h q hq => .inr (h q hq)) (fun c h q hq => (h q hq).1)
      (fun c h q hq => (h q hq).2) (fun c y h => ?_) (fun c y h => ?_) (same_closed k n le K (hT 0) (sub 0))
      (ih _ (fun a => hT _) fun a => sub _) h₃
    · exact (mem_vanishingSections_iff_vanishesOver S k n _ c y).2 (K.union (hT 0) cl _ _ k n y ((mem_vanishingSections_iff_vanishesOver S k n _ c y).1 h.1) ((mem_vanishingSections_iff_vanishesOver S k n _ c y).1 h.2))
    · obtain ⟨a, b, ha, hb, e⟩ := K.inter (hT 0) cl _ _ k n y ((mem_vanishingSections_iff_vanishesOver S k n _ c y).1 h)
      exact Submodule.mem_sup.2 ⟨a, (mem_vanishingSections_iff_vanishesOver S k n _ c a).2 ha, b, (mem_vanishingSections_iff_vanishesOver S k n _ c b).2 hb, e.symm⟩

theorem descent (p : ℕ) [Fact p.Prime] (glue : St_Glue) (K : St_Kernel p) : St_Descent p := by
  intro X f 𝒯 fin cl k n q
  obtain ⟨m, T, -, rfl⟩ := fin.fin_param
  have le : ∀ c x, (inSome f (Set.range T)).S c x → (inside f (⋃₀ Set.range T)).S c x := fun _ _ h q hq => h.imp fun _ h => ⟨h.1, h.2 q hq⟩
  have h := same_sUnion k n le glue K m T (fun a => cl _ ⟨a, rfl⟩) fun a c x h => ⟨_, ⟨a, rfl⟩, h⟩
  have b : Bijective (FunctorExtGroup.map (P := ZZ _) (q := q) (𝟙 (PeriodSheafOnPoints (inSome f (Set.range T)) k n))) :=
    bijective_iff_has_inverse.2 ⟨id, fun x => FunctorExtGroup.mapA_id x, fun x => FunctorExtGroup.mapA_id x⟩
  exact b.comp (same_of_forall_property _ glue _ (fun c q hq => Set.sUnion_range T ▸ c.2.2 q hq) h q)

end MainClauses.ArithmeticGeometry.Mixed.Dr
