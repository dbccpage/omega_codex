import Gln.Results.AllFields.AbelianVarieties.CohomologySteps

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry
namespace CechClass
variable {Λ : Type} [CommRing Λ] {X X' Y : Scheme.{0}}

def sectionMap₂ {F G : Sh Λ X} (f : F ⟶ G) (V : X.Etale) : F.obj.obj (op V) →ₗ[Λ] G.obj.obj (op V) := (f.hom.app (op V)).hom

def rs (F : Sh Λ X) {T V : X.Etale} (a : T ⟶ V) : F.obj.obj (op V) →ₗ[Λ] F.obj.obj (op T) := (F.obj.map a.op).hom

theorem ap_comp {F G H : Sh Λ X} (f : F ⟶ G) (g : G ⟶ H) (V : X.Etale) (s) : sectionMap₂ (f ≫ g) V s = sectionMap₂ g V (sectionMap₂ f V s) := rfl

theorem ap_id (F : Sh Λ X) (V : X.Etale) (s) : sectionMap₂ (𝟙 F) V s = s := rfl

theorem ap_add {F G : Sh Λ X} (f g : F ⟶ G) (V : X.Etale) (s) : sectionMap₂ (f + g) V s = sectionMap₂ f V s + sectionMap₂ g V s := rfl

theorem sectionMap_restrict {F G : Sh Λ X} (f : F ⟶ G) {T V : X.Etale} (a : T ⟶ V) (s) : sectionMap₂ f T (rs F a s) = rs G a (sectionMap₂ f V s) :=
  congrArg (fun φ => φ.hom s) (f.hom.naturality a.op)

theorem restrict_section_comp (F : Sh Λ X) {S T V : X.Etale} (a : S ⟶ T) (b : T ⟶ V) (s) : rs F (a ≫ b) s = rs F a (rs F b s) :=
  congrArg (fun φ => φ.hom s) (F.obj.map_comp b.op a.op)

theorem ap_sec (M : ModuleCat.{0} Λ) (V : X.Etale) (m : LocallyConstant V.left M) : sectionMap₂ (lcκ X M) V (constantSheafSection M V m) = m :=
  congrArg (fun φ => sectionMap₂ φ V m) (lcIso X M).inv_hom_id

theorem eq_sec (M : ModuleCat.{0} Λ) (V : X.Etale) (m : LocallyConstant V.left M) (x) (h : sectionMap₂ (lcκ X M) V x = m) : x = constantSheafSection M V m :=
  (congrArg (fun φ => sectionMap₂ φ V x) (lcIso X M).hom_inv_id).symm.trans (congrArg (sectionMap₂ (lcIso X M).inv V) h)

theorem sec_add (M : ModuleCat.{0} Λ) (V : X.Etale) (m m' : LocallyConstant V.left M) : constantSheafSection M V (m + m') = constantSheafSection M V m + constantSheafSection M V m' :=
  map_add (sectionMap₂ (lcIso X M).inv V) m m'

theorem restrict_constantSheafSection (M : ModuleCat.{0} Λ) {T V : X.Etale} (a : T ⟶ V) (m : LocallyConstant V.left M) :
    rs _ a (constantSheafSection M V m) = constantSheafSection M T (m.comap a.left.base.hom) := (sectionMap_restrict (lcIso X M).inv a m).symm

theorem sec_map {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (V : X.Etale) (m : LocallyConstant V.left M) :
    sectionMap₂ ((cst Λ X).map a) V (constantSheafSection M V m) = constantSheafSection N V (m.map a) :=
  eq_sec N V _ _ ((congrArg (fun φ => sectionMap₂ φ V (constantSheafSection M V m)) (lcκ_nat (X := X) a)).trans (congrArg (sectionMap₂ (lcMap X a) V) (ap_sec M V m)))

def un (g : X' ⟶ X) (F : Sh Λ X) (U : X.Etale) : F.obj.obj (op U) →ₗ[Λ] ((pb Λ g).obj F).obj.obj (op ((bcE g).obj U)) :=
  sectionMap₂ ((etalePullbackPushAdj Λ g).unit.app F) U

theorem pullbackUnit_sectionMap (g : X' ⟶ X) {F G : Sh Λ X} (f : F ⟶ G) (U : X.Etale) (s) : un g G U (sectionMap₂ f U s) = sectionMap₂ ((pb Λ g).map f) _ (un g F U s) :=
  congrArg (fun φ => sectionMap₂ φ U s) ((etalePullbackPushAdj Λ g).unit.naturality f)

theorem un_rs_naturality (g : X' ⟶ X) (F : Sh Λ X) {T U : X.Etale} (a : T ⟶ U) (s) :
    un g F T (rs F a s) = rs ((pb Λ g).obj F) ((bcE g).map a) (un g F U s) := sectionMap_restrict ((etalePullbackPushAdj Λ g).unit.app F) a s

def pullbackConstantIso (g : X' ⟶ X) (M : ModuleCat.{0} Λ) : (pb Λ g).obj ((cst Λ X).obj M) ≅ (cst Λ X').obj M := (constantSheafPullbackIso Λ g).app M

theorem un_sec_eq_sec_comap (g : X' ⟶ X) (M : ModuleCat.{0} Λ) (U : X.Etale) (m : LocallyConstant U.left M) :
    sectionMap₂ (pullbackConstantIso g M).hom _ (un g _ U (constantSheafSection M U m)) = constantSheafSection M ((bcE g).obj U) (m.comap (etaleBaseChangeFst g U).base.hom) := by
  have e := (congrArg (· ≫ (push Λ g).map (lcκ X' M)) ((etalePullbackPushAdj Λ g).homEquiv_unit _ _ ((constantSheafPullbackIso Λ g).hom.app M))).symm.trans (constToLocallyConstant_pullback g M)
  exact eq_sec M _ _ _ ((congrArg (fun φ => sectionMap₂ φ U (constantSheafSection M U m)) e).trans (congrArg (sectionMap₂ (lcψ Λ g M) U) (ap_sec M U m)))

theorem rs_un_sec_eq_sec_comap (g : X' ⟶ X) (M : ModuleCat.{0} Λ) (U : X.Etale) (m : LocallyConstant U.left M) {T : X'.Etale} (k : T ⟶ (bcE g).obj U) :
    sectionMap₂ (pullbackConstantIso g M).hom T (rs _ k (un g _ U (constantSheafSection M U m))) = constantSheafSection M T (m.comap (k.left ≫ etaleBaseChangeFst g U).base.hom) :=
  (sectionMap_restrict _ k _).trans ((congrArg (rs _ k) (un_sec_eq_sec_comap g M U m)).trans (restrict_constantSheafSection M k _))

section
variable {A E Q : Sh Λ X} {ι : A ⟶ E} {p : E ⟶ Q} {w : ι ≫ p = 0}

def Dat (h : (ShortComplex.mk ι p w).ShortExact) (V : X.Etale) (ζ : ∀ T : X.Etale, (T ⟶ V) → (T ⟶ V) → A.obj.obj (op T)) (c : Ext (one Λ X) A 1) : Prop :=
  ∃ (q : one Λ X ⟶ Q) (s : E.obj.obj (op V)), c = (Ext.mk₀ q).comp (shortExactExtClass h) (zero_add 1) ∧
    sectionMap₂ p V s = sectionMap₂ q V (constantSheafSection (ModuleCat.of Λ Λ) V (LocallyConstant.const _ (1 : Λ))) ∧
    ∀ (T : X.Etale) (a b : T ⟶ V), rs E a s - rs E b s = sectionMap₂ ι T (ζ T a b)

theorem injSES (B : Sh Λ X) : (ShortComplex.mk (Injective.ι B) (cokernel.π _) (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

theorem Dat.add {h : (ShortComplex.mk ι p w).ShortExact} {V : X.Etale} {ζ ζ' c c'} (H : Dat h V ζ c) (H' : Dat h V ζ' c') {ξ}
    (e : ∀ T a b, ξ T a b = ζ T a b + ζ' T a b) : Dat h V ξ (c + c') := by
  obtain ⟨q, s, hc, hs, hd⟩ := H
  obtain ⟨q', s', hc', hs', hd'⟩ := H'
  refine ⟨q + q', s + s', ?_, ?_, fun T a b => ?_⟩
  · rw [hc, hc', Ext.mk₀_add, Ext.add_comp]
  · rw [map_add, hs, hs', ap_add]
  · rw [e, map_add, map_add, map_add, ← hd, ← hd']; abel

theorem Dat.toInj {h : (ShortComplex.mk ι p w).ShortExact} {V : X.Etale} {ζ c} (H : Dat h V ζ c) {B : Sh Λ X} (α : A ⟶ B) {ξ}
    (e : ∀ T a b, sectionMap₂ α T (ζ T a b) = ξ T a b) : Dat (injSES B) V ξ (c.comp (Ext.mk₀ α) (add_zero 1)) := by
  obtain ⟨q, s, hc, hs, hd⟩ := H
  have : Mono ι := h.mono_f
  have := h.epi_g
  obtain ⟨t, ht⟩ : ∃ t : E ⟶ Injective.under B, ι ≫ t = α ≫ Injective.ι B := ⟨_, Injective.comp_factorThru _ _⟩
  have h0 : ι ≫ t ≫ cokernel.π (Injective.ι B) = 0 := by
    rw [← Category.assoc, ht, Category.assoc, cokernel.condition, comp_zero]
  obtain ⟨u, hu⟩ : ∃ u : Q ⟶ cokernel (Injective.ι B), p ≫ u = t ≫ cokernel.π _ := h.exact.desc' _ h0
  refine ⟨q ≫ u, sectionMap₂ t V s, ?_, ?_, fun T a b => ?_⟩
  · rw [hc, Ext.comp_assoc_of_third_deg_zero, sesE_naturality h (injSES B) α t u ht.symm hu.symm, Ext.mk₀_comp_mk₀_assoc]
  · rw [← ap_comp, ← hu, ap_comp, hs, ap_comp]
  · rw [← sectionMap_restrict, ← sectionMap_restrict, ← map_sub, hd, ← ap_comp, ht, ap_comp, e]

theorem pullback_shortExact (g : X' ⟶ X) (h : (ShortComplex.mk ι p w).ShortExact) :
    (ShortComplex.mk ((pb Λ g).map ι) ((pb Λ g).map p) ((ShortComplex.mk ι p w).map (pb Λ g)).zero).ShortExact :=
  h.map_of_exact (pb Λ g)

theorem Dat.pull {h : (ShortComplex.mk ι p w).ShortExact} {V : X.Etale} {ζ c} (H : Dat h V ζ c) (g : X' ⟶ X) {V' : X'.Etale}
    (φ : V' ⟶ (bcE g).obj V) {W : X.Etale} (p₁ p₂ : W ⟶ V) (k : ∀ T : X'.Etale, (T ⟶ V') → (T ⟶ V') → (T ⟶ (bcE g).obj W))
    (k₁ : ∀ T a b, a ≫ φ = k T a b ≫ (bcE g).map p₁) (k₂ : ∀ T a b, b ≫ φ = k T a b ≫ (bcE g).map p₂) :
    Dat (pullback_shortExact g h) V' (fun T a b => rs _ (k T a b) (un g A W (ζ W p₁ p₂)))
      ((Ext.mk₀ (pullbackConstantIso g (ModuleCat.of Λ Λ)).inv).comp (c.mapExactFunctor (pb Λ g)) (zero_add 1)) := by
  obtain ⟨q, s, hc, hs, hd⟩ := H
  refine ⟨(pullbackConstantIso g (ModuleCat.of Λ Λ)).inv ≫ (pb Λ g).map q, rs _ φ (un g E V s), ?_, ?_, fun T a b => ?_⟩
  · have e : (shortExactExtClass h).mapExactFunctor (pb Λ g) = shortExactExtClass (pullback_shortExact g h) := Ext.mapExactFunctor_extClass (pb Λ g) h
    rw [hc, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, e, Ext.mk₀_comp_mk₀_assoc]
  · have e : sectionMap₂ (pullbackConstantIso g (ModuleCat.of Λ Λ)).hom V' (rs _ φ (un g _ V (constantSheafSection (ModuleCat.of Λ Λ) V (LocallyConstant.const _ (1 : Λ))))) =
        constantSheafSection (ModuleCat.of Λ Λ) V' (LocallyConstant.const _ (1 : Λ)) := rs_un_sec_eq_sec_comap g _ V _ φ
    rw [← e, ← ap_comp, Iso.hom_inv_id_assoc, sectionMap_restrict, sectionMap_restrict, ← pullbackUnit_sectionMap, ← pullbackUnit_sectionMap, hs]
  · rw [← restrict_section_comp, ← restrict_section_comp, k₁ T a b, k₂ T a b, restrict_section_comp, restrict_section_comp, ← un_rs_naturality, ← un_rs_naturality, ← map_sub, ← map_sub, hd, pullbackUnit_sectionMap, sectionMap_restrict]
end

def bl (g : X' ⟶ X) {T : X'.Etale} {U : X.Etale} (u : T.left ⟶ U.left) (h : u ≫ eh U = eh T ≫ g) : T ⟶ (bcE g).obj U :=
  etaleHomMk ((etaleBaseChange_isPullback g U).lift u (eh T) h) ((etaleBaseChange_isPullback g U).lift_snd _ _ _)

theorem bl_left_comp_etaleBaseChangeFst (g : X' ⟶ X) {T : X'.Etale} {U : X.Etale} (u : T.left ⟶ U.left) (h : u ≫ eh U = eh T ≫ g) :
    (bl g u h).left ≫ etaleBaseChangeFst g U = u := (etaleBaseChange_isPullback g U).lift_fst _ _ _

theorem comp_bl_eq_bl_comp_map (g : X' ⟶ X) {T V' : X'.Etale} {V W : X.Etale} (a : T ⟶ V') (r : W ⟶ V) (u : V'.left ⟶ V.left) (h) (v : T.left ⟶ W.left) (h')
    (e : a.left ≫ u = v ≫ r.left) : a ≫ bl g u h = bl g v h' ≫ (bcE g).map r := by
  refine e_ext ((etaleBaseChange_isPullback g V).hom_ext ?_ ((e_w _).trans (e_w _).symm))
  rw [e_comp_left, e_comp_left, Category.assoc, Category.assoc, bl_left_comp_etaleBaseChangeFst, etaleBaseChange_map_fst, ← Category.assoc, bl_left_comp_etaleBaseChangeFst, e]

theorem val_comap (π : Y ⟶ X) {M : Type} (z : LocallyConstant (pullback π π : Scheme.{0}) M) {S T : Scheme.{0}} (a b : T ⟶ Y) (h) (u : S ⟶ T)
    (a' b' : S ⟶ Y) (h') (ea : u ≫ a = a') (eb : u ≫ b = b') : (val π z a b h).comap u.base.hom = val π z a' b' h' := by
  have e : u ≫ pullback.lift a b h = pullback.lift a' b' h' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ea]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, eb]
  unfold val
  rw [← e]
  rfl

theorem isClass_iff (π : Y ⟶ X) [Etale π] (M : ModuleCat.{0} Λ) (z : LocallyConstant (pullback π π : Scheme.{0}) M) (c : ConstantSheafCohomology X M 1) :
    IsClass π M z c ↔ ∃ (E Q : Sh Λ X) (ι : (cst Λ X).obj M ⟶ E) (p : E ⟶ Q) (w : ι ≫ p = 0) (h : (ShortComplex.mk ι p w).ShortExact),
      Dat h (Scheme.Etale.mk π) (fun T a b => constantSheafSection M T (val π z a.left b.left ((e_w a).trans (e_w b).symm))) c := Iff.rfl

theorem isClass_pull (π : Y ⟶ X) [Etale π] (M : ModuleCat.{0} Λ) (z c) (H : IsClass π M z c) {Y' : Scheme.{0}} (π' : Y' ⟶ X') [Etale π']
    (g : X' ⟶ X) (g' : Y' ⟶ Y) (hg : g' ≫ π = π' ≫ g) (h) :
    IsClass π' M (val π z (pullback.fst π' π' ≫ g') (pullback.snd π' π' ≫ g') h) (ConstantSheafCohomology.pull g M 1 c) := by
  obtain ⟨E, Q, ι, p, w, hS, H⟩ := (isClass_iff π M z c).1 H
  have sq : ∀ {T : Scheme.{0}} (a : T ⟶ Y') (t : T ⟶ X'), a ≫ π' = t → (a ≫ g') ≫ π = t ≫ g := fun a t e => by
    rw [Category.assoc, hg, ← Category.assoc, e]
  let W : X.Etale := Scheme.Etale.mk (pullback.fst π π ≫ π)
  let p₁ : W ⟶ Scheme.Etale.mk π := etaleHomMk (pullback.fst π π) rfl
  let p₂ : W ⟶ Scheme.Etale.mk π := etaleHomMk (pullback.snd π π) pullback.condition.symm
  let v : ∀ T : X'.Etale, (T ⟶ Scheme.Etale.mk π') → (T ⟶ Scheme.Etale.mk π') → (T.left ⟶ pullback π π) := fun T a b =>
    pullback.lift _ _ ((sq a.left _ (e_w a)).trans (sq b.left _ (e_w b)).symm)
  have hv : ∀ T a b, v T a b ≫ pullback.fst π π ≫ π = eh T ≫ g := fun T a b =>
    (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).symm.trans (sq a.left _ (e_w a)))
  have H₁ := H.pull g (V' := Scheme.Etale.mk π') (bl g g' hg) p₁ p₂ (fun T a b => bl g (U := W) (v T a b) (hv T a b))
    (fun T a b => comp_bl_eq_bl_comp_map g a p₁ _ _ _ _ (pullback.lift_fst _ _ _).symm) (fun T a b => comp_bl_eq_bl_comp_map g b p₂ _ _ _ _ (pullback.lift_snd _ _ _).symm)
  refine (isClass_iff π' M _ _).2 ⟨_, _, _, _, _, _, H₁.toInj (pullbackConstantIso g M).hom fun T a b => ?_⟩
  refine (rs_un_sec_eq_sec_comap g M W _ _).trans (congrArg (constantSheafSection M T) ?_)
  refine (congrArg (fun l : T.left ⟶ W.left => LocallyConstant.comap l.base.hom _) (bl_left_comp_etaleBaseChangeFst g (U := W) (v T a b) (hv T a b))).trans ?_
  exact (val_comap π z (pullback.fst π π) (pullback.snd π π) pullback.condition (v T a b) _ _
      ((sq a.left _ (e_w a)).trans (sq b.left _ (e_w b)).symm) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
    (val_comap π z _ _ h (pullback.lift (f := π') (g := π') a.left b.left ((e_w a).trans (e_w b).symm)) _ _ _
      (pullback.lift_fst_assoc _ _ _ _) (pullback.lift_snd_assoc _ _ _ _)).symm

end CechClass
open CechClass

theorem cechClassAdditiveNatural_holds : CechClassAdditiveNatural := by
  intro Λ _ M X Y π _ z c H
  refine ⟨fun z' c' H' => ?_, fun N a => ?_, fun X' Y' π' _ g g' hg h => isClass_pull π M z c H π' g g' hg h⟩
  · obtain ⟨E, Q, ι, p, w, hS, H⟩ := (isClass_iff π M z c).1 H
    obtain ⟨E', Q', ι', p', w', hS', H'⟩ := (isClass_iff π M z' c').1 H'
    have K := H.toInj (𝟙 _) fun T a b => ap_id _ T _
    have K' := H'.toInj (𝟙 _) fun T a b => ap_id _ T _
    rw [Ext.comp_mk₀_id] at K K'
    exact (isClass_iff π M _ _).2 ⟨_, _, _, _, _, _, K.add K' fun T a b =>
      (congrArg (constantSheafSection M T) (LocallyConstant.ext fun _ => rfl)).trans
        (sec_add M T (val π z a.left b.left ((e_w a).trans (e_w b).symm)) (val π z' a.left b.left ((e_w a).trans (e_w b).symm)))⟩
  · obtain ⟨E, Q, ι, p, w, hS, H⟩ := (isClass_iff π M z c).1 H
    exact (isClass_iff π N _ _).2 ⟨_, _, _, _, _, _, H.toInj ((cst Λ X).map a) fun T u v => sec_map a T _⟩

end MainClauses.ArithmeticGeometry.AbelGeometry
