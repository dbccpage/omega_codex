import Gln.Results.AllFields.AbelianVarieties.CohomologySteps
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.CechKernel
variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}}

lemma val_comp (π : Y ⟶ X) {M : Type} (z : LocallyConstant (pullback π π : Scheme.{0}) M) {T T' : Scheme.{0}} (g : T' ⟶ T) (a b : T ⟶ Y)
    (h : a ≫ π = b ≫ π) (a' b' : T' ⟶ Y) (h' : a' ≫ π = b' ≫ π) (ha : g ≫ a = a') (hb : g ≫ b = b') :
    val π z a' b' h' = (val π z a b h).comap g.base.hom := by
  have e : pullback.lift a' b' h' = g ≫ pullback.lift a b h := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ha]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hb]
  rw [val, val, e]
  rfl

lemma sec_map (M : ModuleCat.{0} Λ) {V W : X.Etale} (a : W ⟶ V) (m : LocallyConstant V.left M) :
    (((cst Λ X).obj M).obj.map a.op).hom (constantSheafSection M V m) = constantSheafSection M W (m.comap a.left.base.hom) :=
  (nat_apply4c (lcIso X M).inv.hom a.op m).symm

lemma κ_sec (M : ModuleCat.{0} Λ) (V : X.Etale) (m : LocallyConstant V.left M) : ((lcκ X M).hom.app (op V)).hom (constantSheafSection M V m) = m :=
  congrArg (fun φ : lcSheaf X M ⟶ lcSheaf X M => (φ.hom.app (op V)).hom m) (lcIso X M).inv_hom_id

lemma sec_κ (M : ModuleCat.{0} Λ) (V : X.Etale) (x : ((cst Λ X).obj M).obj.obj (op V)) : constantSheafSection M V (((lcκ X M).hom.app (op V)).hom x) = x :=
  congrArg (fun φ : (cst Λ X).obj M ⟶ (cst Λ X).obj M => (φ.hom.app (op V)).hom x) (lcIso X M).hom_inv_id

lemma sec_injective (M : ModuleCat.{0} Λ) (V : X.Etale) : Function.Injective (constantSheafSection M V) := fun m m' h =>
  (κ_sec M V m).symm.trans ((congrArg _ h).trans (κ_sec M V m'))

lemma sec_add (M : ModuleCat.{0} Λ) (V : X.Etale) (m m' : LocallyConstant V.left M) : constantSheafSection M V (m + m') = constantSheafSection M V m + constantSheafSection M V m' :=
  ((lcIso X M).inv.hom.app (op V)).hom.map_add m m'

lemma sec_sub (M : ModuleCat.{0} Λ) (V : X.Etale) (m m' : LocallyConstant V.left M) : constantSheafSection M V (m - m') = constantSheafSection M V m - constantSheafSection M V m' :=
  ((lcIso X M).inv.hom.app (op V)).hom.map_sub m m'

lemma sec_zero (M : ModuleCat.{0} Λ) (V : X.Etale) : constantSheafSection M V 0 = 0 := ((lcIso X M).inv.hom.app (op V)).hom.map_zero

variable (Λ) in
abbrev unit (V : X.Etale) : (one Λ X).obj.obj (op V) := constantSheafSection (ModuleCat.of Λ Λ) V (LocallyConstant.const _ (1 : Λ))

lemma map_unit {F : Sh Λ X} (q : one Λ X ⟶ F) {V W : X.Etale} (a : W ⟶ V) :
    (F.obj.map a.op).hom ((q.hom.app (op V)).hom (unit Λ V)) = (q.hom.app (op W)).hom (unit Λ W) :=
  (nat_apply4c q.hom a.op _).symm.trans (congrArg _ (sec_map _ a _))

lemma unit_top : unit Λ (top X) = ((cstAdj Λ X).unit.app (ModuleCat.of Λ Λ)).hom (1 : Λ) := by
  have h := congrArg (fun φ => φ.hom (1 : Λ)) (lcκ_unit (X := X) (ModuleCat.of Λ Λ))
  exact (congrArg (constantSheafSection (ModuleCat.of Λ Λ) (top X)) h).symm.trans (sec_κ _ _ _)

lemma top_bijective (F : Sh Λ X) : Function.Bijective fun q : one Λ X ⟶ F => (q.hom.app (op (top X))).hom (unit Λ (top X)) := by
  have e : (fun q : one Λ X ⟶ F => (q.hom.app (op (top X))).hom (unit Λ (top X))) = fun q => (adjEquiv3b F ≪≫ₗ ptEquiv3b _) q := by
    funext q
    have h := congrArg (fun φ => φ.hom (1 : Λ)) ((cstAdj Λ X).homEquiv_unit _ _ q)
    exact (congrArg _ unit_top).trans h.symm
  rw [e]
  exact (adjEquiv3b F ≪≫ₗ ptEquiv3b _).bijective

lemma descent (F : Sh Λ X) (P : X.Etale) [Surjective (eh P)] (s : F.obj.obj (op P))
    (hs : ∀ (T : X.Etale) (a b : T ⟶ P), (F.obj.map a.op).hom s = (F.obj.map b.op).hom s) :
    ∃! q : one Λ X ⟶ F, (q.hom.app (op P)).hom (unit Λ P) = s := by
  let j : P ⟶ top X := etaleHomMk (eh P) (Category.comp_id _)
  obtain ⟨t, ht, hu⟩ := sh_arrows F (W := top X) (I := Unit) (Z := fun _ => P) (fun _ => j)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), (eh P).surjective x⟩) (fun _ => s) (fun _ _ T a b _ => hs T a b)
  obtain ⟨q, hq⟩ := (top_bijective F).2 t
  refine ⟨q, (map_unit q j).symm.trans ((congrArg _ hq).trans (ht ())), fun q' hq' => (top_bijective F).1 ?_⟩
  exact (hu _ fun _ => (map_unit q' j).trans hq').trans hq.symm

lemma hom_ext {F : Sh Λ X} (P : X.Etale) [Surjective (eh P)] (q q' : one Λ X ⟶ F)
    (h : (q.hom.app (op P)).hom (unit Λ P) = (q'.hom.app (op P)).hom (unit Λ P)) : q = q' :=
  (descent F P _ fun _ a b => (map_unit q' a).trans (map_unit q' b).symm).unique h rfl

section
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]

lemma exists_lift {S : ShortComplex C} (h : S.ShortExact) {A : C} (q : A ⟶ S.X₃) (hq : (Ext.mk₀.{0} q).comp h.extClass (zero_add 1) = 0) :
    ∃ r : A ⟶ S.X₂, r ≫ S.g = q := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ A h _ _ hq
  obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  exact ⟨r, (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hx)⟩

lemma boundary_zero {S : ShortComplex C} (h : S.ShortExact) {A : C} (r : A ⟶ S.X₂) : (Ext.mk₀.{0} (r ≫ S.g)).comp h.extClass (zero_add 1) = 0 := by
  rw [← Ext.mk₀_comp_mk₀_assoc, h.comp_extClass, Ext.comp_zero]

lemma zero_of_iso {A A' B B' : C} (i : A ≅ A') (j : B ≅ B') {n : ℕ} (x : Ext.{0} A B n)
    (h : ((Ext.mk₀ i.inv).comp x (zero_add n)).comp (Ext.mk₀ j.hom) (add_zero n) = 0) : x = 0 := by
  have e := congrArg (fun y => (Ext.mk₀ i.hom).comp (y.comp (Ext.mk₀ j.inv) (add_zero n)) (zero_add n)) h
  simpa using e
end

lemma lift_over (M : ModuleCat.{0} Λ) (U : X.Etale) {E Q : Sh Λ X} {j : (cst Λ X).obj M ⟶ E} {p : E ⟶ Q} {w : j ≫ p = 0}
    (h : (ShortComplex.mk j p w).ShortExact) (q : one Λ X ⟶ Q) (hq : ConstantSheafCohomology.pull (eh U) M 1 ((Ext.mk₀ q).comp h.extClass (zero_add 1)) = 0) :
    ∃ s : E.obj.obj (op U), (p.hom.app _).hom s = (q.hom.app _).hom (unit Λ U) := by
  have h0 := zero_of_iso ((constantSheafPullbackIso Λ (eh U)).app (ModuleCat.of Λ Λ)) ((constantSheafPullbackIso Λ (eh U)).app M)
    (((Ext.mk₀ q).comp h.extClass (zero_add 1)).mapExactFunctor (pb Λ (eh U))) hq
  have h1 : (Ext.mk₀ ((pb Λ (eh U)).map q)).comp (h.map_of_exact (pb Λ (eh U))).extClass (zero_add 1) = 0 := by
    rw [← Ext.mapExactFunctor_extClass _ h, ← Ext.mapExactFunctor_mk₀]
    exact (Ext.mapExactFunctor_comp _ _ _ _).symm.trans h0
  obtain ⟨r, hr⟩ := exists_lift (h.map_of_exact (pb Λ (eh U))) _ h1
  obtain ⟨s, hs⟩ := (sigEquiv3b Λ E U).surjective (((Γ' Λ U.left).map r).hom ((sectionsToPullbackGlobal Λ _ U).hom (unit Λ U)))
  refine ⟨s, (sigEquiv3b Λ Q U).injective ?_⟩
  rw [sigEquiv3b_apply] at hs
  rw [sigEquiv3b_apply, sigEquiv3b_apply]
  have n1 := congrArg (fun φ => φ.hom s) (sectionsToPullbackGlobal_naturality p U)
  have n2 := congrArg (fun φ => φ.hom (unit Λ U)) (sectionsToPullbackGlobal_naturality q U)
  have n3 := congrArg (fun φ => ((Γ' Λ U.left).map φ).hom ((sectionsToPullbackGlobal Λ _ U).hom (unit Λ U))) hr
  exact n1.trans ((congrArg ((Γ' Λ U.left).map ((pb Λ (eh U)).map p)).hom hs).trans (n3.trans n2.symm))

end MainClauses.ArithmeticGeometry.AbelGeometry.CechKernel
