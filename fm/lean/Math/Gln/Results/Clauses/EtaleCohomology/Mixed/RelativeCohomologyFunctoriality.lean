import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace RelativeEtaleCohomology

variable {Λ : Type} [CommRing Λ] {X Y Z : Scheme.{0}}

def cp (γ : Y ⟶ X) (M : ModuleCat.{0} Λ) : (pb Λ γ).obj ((cst Λ X).obj M) ⟶ (cst Λ Y).obj M := (constantSheafPullbackIso Λ γ).hom.app M

instance (γ : Y ⟶ X) (M : ModuleCat.{0} Λ) : IsIso (cp γ M) := inferInstanceAs (IsIso ((constantSheafPullbackIso Λ γ).hom.app M))

def constantToPullback (γ : Y ⟶ X) : one Λ Y ⟶ (pb Λ γ).obj (one Λ X) := (constantSheafPullbackIso Λ γ).inv.app _

def pc (δ : Z ⟶ Y) (γ : Y ⟶ X) (ε : Z ⟶ X) (h : δ ≫ γ = ε) (F : Sh Λ X) : (pb Λ ε).obj F ⟶ (pb Λ δ).obj ((pb Λ γ).obj F) :=
  (pbComp Λ δ γ ε h).inv.app F

instance (δ : Z ⟶ Y) (γ : Y ⟶ X) (ε : Z ⟶ X) (h : δ ≫ γ = ε) (F : Sh Λ X) : IsIso (pc δ γ ε h F) :=
  inferInstanceAs (IsIso ((pbComp Λ δ γ ε h).inv.app F))

@[reassoc]
theorem pc_nat (δ : Z ⟶ Y) (γ : Y ⟶ X) (ε : Z ⟶ X) (h : δ ≫ γ = ε) {F G : Sh Λ X} (a : F ⟶ G) :
    pc δ γ ε h F ≫ (pb Λ δ).map ((pb Λ γ).map a) = (pb Λ ε).map a ≫ pc δ γ ε h G := ((pbComp Λ δ γ ε h).inv.naturality a).symm

theorem pullbackCompHom_cp (δ : Z ⟶ Y) (γ : Y ⟶ X) (ε : Z ⟶ X) (h : δ ≫ γ = ε) (M : ModuleCat.{0} Λ) :
    pc δ γ ε h _ ≫ (pb Λ δ).map (cp γ M) ≫ cp δ M = cp ε M :=
  (congrArg (pc δ γ ε h _ ≫ ·) (constantSheafPullbackIso_comp_app Λ δ γ ε h M)).trans ((pbComp Λ δ γ ε h).inv_hom_id_app_assoc _ _)

def pi (F : Sh Λ X) : (pb Λ (𝟙 X)).obj F ⟶ F := (etalePullbackIdIso Λ X).hom.app F

instance (F : Sh Λ X) : IsIso (pi F) := inferInstanceAs (IsIso ((etalePullbackIdIso Λ X).hom.app F))

theorem pi_nat {F G : Sh Λ X} (a : F ⟶ G) : (pb Λ (𝟙 X)).map a ≫ pi G = pi F ≫ a := (etalePullbackIdIso Λ X).hom.naturality a

theorem map_id_eq_pi (M : ModuleCat.{0} Λ) : cp (𝟙 X) M = pi _ :=
  (congrArg (·.app M) (constantSheafPullbackIso_id Λ X)).trans (Category.comp_id _)

theorem cp_naturality (γ : Y ⟶ X) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) :
    (pb Λ γ).map ((cst Λ X).map a) ≫ cp γ N = cp γ M ≫ (cst Λ Y).map a := (constantSheafPullbackIso Λ γ).hom.naturality a

def ι (U : X.Opens) (F : Sh Λ X) : (sub Λ U).obj F ⟶ F := (subι Λ U).app F

@[reassoc]
theorem ι_nat (U : X.Opens) {F G : Sh Λ X} (a : F ⟶ G) : (sub Λ U).map a ≫ ι U G = ι U F ≫ a := (subι Λ U).naturality a

def P (γ : Y ⟶ X) {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ γ).obj F ⟶ G) (n : ℕ) : Ext (one Λ X) F n →ₗ[Λ] Ext (one Λ Y) G n :=
  (Ext.mk₀ a).postcompOfLinear Λ _ (add_zero n) ∘ₗ (Ext.mk₀ (constantToPullback γ)).precompOfLinear Λ _ (zero_add n) ∘ₗ (pb Λ γ).mapExtLinearMap Λ _ _ n

section

variable (γ : Y ⟶ X) {F F' : Sh Λ X} {G G' : Sh Λ Y}

theorem P_apply (a : (pb Λ γ).obj F ⟶ G) (n x) :
    P γ a n x = ((Ext.mk₀ (constantToPullback γ)).comp (x.mapExactFunctor (pb Λ γ)) (zero_add n)).comp (Ext.mk₀ a) (add_zero n) := rfl

theorem P_post (a : (pb Λ γ).obj F ⟶ G) (b : G ⟶ G') (n x) : (P γ a n x).comp (Ext.mk₀ b) (add_zero n) = P γ (a ≫ b) n x := by
  rw [P_apply, P_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

theorem P_ext (a : (pb Λ γ).obj F ⟶ G) (a' : (pb Λ γ).obj F' ⟶ G') {j : ℕ} (y : Ext F F' j) (z : Ext G G' j)
    (h : (y.mapExactFunctor (pb Λ γ)).comp (Ext.mk₀ a') (add_zero j) = (Ext.mk₀ a).comp z (zero_add j)) {n k : ℕ} (hk : n + j = k) (x) :
    P γ a' k (x.comp y hk) = (P γ a n x).comp z hk := by
  rw [P_apply, P_apply, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_second_deg_zero, ← h,
    ← Ext.comp_assoc _ _ _ (zero_add n) hk (by omega), Ext.comp_assoc_of_third_deg_zero]

theorem P_pre (a : (pb Λ γ).obj F' ⟶ G) (c : F ⟶ F') (n) (x : Ext (one Λ X) F n) :
    P γ a n (x.comp (Ext.mk₀ c) (add_zero n)) = P γ ((pb Λ γ).map c ≫ a) n x := by
  rw [P_ext γ ((pb Λ γ).map c) a _ (Ext.mk₀ a) (by rw [Ext.mapExactFunctor_mk₀]), P_post]

set_option backward.isDefEq.respectTransparency false in
theorem P_arrow (a : (pb Λ γ).obj F ⟶ G) (n x) : extEquiv _ _ n (P γ a n x) = (DerivedArrowOver.ofSh a).act (extEquiv _ _ n x) n := by
  rw [extEquiv_apply, extEquiv_apply, DerivedArrowOver.act_eq _ _ (zero_add _), DerivedArrowOver.comp_ofD_hom _ _ (zero_add _), DerivedArrowOver.ofSh_hom, P_apply]
  congr 1
  simp [Ext.mapExactFunctor_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, uIso, constantToPullback]

theorem P_comp (δ : Z ⟶ Y) (ε : Z ⟶ X) (h : δ ≫ γ = ε) {H : Sh Λ Z} (a : (pb Λ γ).obj F ⟶ G) (b : (pb Λ δ).obj G ⟶ H) (n x) :
    P δ b n (P γ a n x) = P ε (pc δ γ ε h F ≫ (pb Λ δ).map a ≫ b) n x := by
  apply (extEquiv _ _ n).injective
  rw [P_arrow, P_arrow, P_arrow, DerivedArrowOver.act_act _ _ _ h (zero_add _) (zero_add _) (add_zero 0), DerivedArrowOver.ofSh_comp _ _ h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem P_id (a : F ⟶ F') (n x) : P (𝟙 X) (pi F ≫ a) n x = x.comp (Ext.mk₀ a) (add_zero n) := by
  apply (extEquiv _ _ n).injective
  have h : DerivedArrowOver.ofSh (pi F ≫ a) = DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl ((singleTerm₂ Λ X).map a)) := (DerivedArrowOver.ofD_degreeZero_single_map a).symm
  rw [P_arrow, DerivedArrowOver.act_id_map _ _ (zero_add _), h, extEquiv_apply, extEquiv_apply, DerivedArrowOver.ofD_comp _ _ (zero_add _)]
  congr 1
  simp [ShiftedHom.comp_mk₀]

theorem P_bij [PreservesFiniteColimits (push Λ γ)] (G : Sh Λ Y) (n) :
    Bijective (P γ (F := (push Λ γ).obj G) (G := G) ((etalePullbackPushAdj Λ γ).counit.app G) n) := by
  have h := ((DerivedArrowOver.counit_isPush (f := γ) G).acyc n n (zero_add _)).comp (extEquiv _ _ n).bijective
  refine Bijective.of_comp_iff' (extEquiv _ _ n).bijective _ |>.1 ?_
  exact (congrArg Bijective (funext fun x => P_arrow γ _ n x)).mpr h

end

def c (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (M : ModuleCat.{0} Λ) :
    (pb Λ γ).obj ((sub Λ U).obj ((cst Λ X).obj M)) ⟶ (sub Λ V).obj ((cst Λ Y).obj M) := subPull γ U V _ ≫ (sub Λ V).map (cp γ M)

theorem pull_eq (γ : Y ⟶ X) (U V) (M : ModuleCat.{0} Λ) (n x) : RelativeEtaleCohomology₂.pull γ U V M n x = P γ (c γ U V M) n x := rfl

theorem map_eq (U : X.Opens) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (n x) :
    RelativeEtaleCohomology₂.map U a n x = x.comp (Ext.mk₀ ((sub Λ U).map ((cst Λ X).map a))) (add_zero n) := rfl

theorem forget_eq (U : X.Opens) (M : ModuleCat.{0} Λ) (n x) : RelativeEtaleCohomology₂.forget U M n x = x.comp (Ext.mk₀ (ι U _)) (add_zero n) := rfl

variable (hS : St_Sub Λ)
include hS

theorem ι_ext (U : X.Opens) {F G : Sh Λ X} {a b : G ⟶ (sub Λ U).obj F} (h : a ≫ ι U F = b ≫ ι U F) : a = b :=
  (hS.mono U F).right_cancellation _ _ h

@[reassoc]
theorem c_ι (γ : Y ⟶ X) {U V} (h : γ ⁻¹ᵁ U ≤ V) (M : ModuleCat.{0} Λ) : c γ U V M ≫ ι V _ = (pb Λ γ).map (ι U _) ≫ cp γ M := by
  rw [c, Category.assoc, ι_nat, ← Category.assoc]
  exact congrArg (· ≫ cp γ M) (hS.spec γ U V _ h)

theorem c_iso (γ : Y ⟶ X) {U V} (h : V = γ ⁻¹ᵁ U) (M : ModuleCat.{0} Λ) : IsIso (c γ U V M) := by
  subst h
  obtain ⟨e, he⟩ := hS.iso γ U
  have : IsIso (subPull γ U (γ ⁻¹ᵁ U) ((cst Λ X).obj M)) := he _ ▸ (e.app _).isIso_hom
  rw [c]
  infer_instance

theorem c_comp (γ : Y ⟶ X) (δ : Z ⟶ Y) (ε : Z ⟶ X) (h : δ ≫ γ = ε) {U V W} (h₁ : γ ⁻¹ᵁ U ≤ V) (h₂ : δ ⁻¹ᵁ V ≤ W) (M : ModuleCat.{0} Λ) :
    pc δ γ ε h _ ≫ (pb Λ δ).map (c γ U V M) ≫ c δ V W M = c ε U W M := by
  have h₃ : ε ⁻¹ᵁ U ≤ W := by
    subst h
    exact fun x hx => h₂ (h₁ hx)
  apply ι_ext hS
  rw [Category.assoc, Category.assoc, c_ι hS δ h₂, c_ι hS ε h₃, ← Functor.map_comp_assoc, c_ι hS γ h₁, Functor.map_comp, Category.assoc,
    pc_nat_assoc, pullbackCompHom_cp]

theorem c_nat (γ : Y ⟶ X) {U V} (h : γ ⁻¹ᵁ U ≤ V) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) :
    (pb Λ γ).map ((sub Λ U).map ((cst Λ X).map a)) ≫ c γ U V N = c γ U V M ≫ (sub Λ V).map ((cst Λ Y).map a) := by
  apply ι_ext hS
  rw [Category.assoc, Category.assoc, c_ι hS γ h, ι_nat, c_ι_assoc hS γ h, ← Functor.map_comp_assoc, ι_nat, Functor.map_comp, Category.assoc, cp_naturality]

theorem c_id (U : X.Opens) (M : ModuleCat.{0} Λ) : c (𝟙 X) U U M = pi _ ≫ 𝟙 _ := by
  apply ι_ext hS
  rw [c_ι hS (𝟙 X) (U := U) (V := U) (fun _ h => h), map_id_eq_pi, pi_nat, Category.comp_id]

end RelativeEtaleCohomology

open RelativeEtaleCohomology in
theorem hrs : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings := fun hS Λ _ =>
  { map_id U M i x := by rw [map_eq, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
    map_comp U M N P a b i x := by
      rw [map_eq, map_eq, map_eq, Functor.map_comp, Functor.map_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    pull_id U M i x := by rw [pull_eq, c_id (hS Λ), P_id, Ext.comp_mk₀_id]
    pull_comp γ δ U V W M i x h₁ h₂ := by rw [pull_eq, pull_eq, pull_eq, P_comp γ δ _ rfl, c_comp (hS Λ) γ δ _ rfl h₁ h₂]
    pull_map γ U V M N a i x h := by rw [pull_eq, pull_eq, map_eq, map_eq, P_pre, P_post, c_nat (hS Λ) γ h]
    forget_map U M N a i x := by
      rw [forget_eq, forget_eq, map_eq, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ι_nat, ← Ext.mk₀_comp_mk₀,
        ← Ext.comp_assoc_of_third_deg_zero]
      rfl
    forget_pull γ U V M i x h := by
      rw [forget_eq, forget_eq, pull_eq, P_post, c_ι (hS Λ) γ h, ← P_pre]
      rfl
    top {X} U M i h := by
      have h₁ : IsIso ((pb Λ (𝟙 X)).map (ι U ((cst Λ X).obj M))) := (hS Λ).inside (𝟙 X) U _ fun y => by rw [h]; trivial
      have h₂ : IsIso (pi _ ≫ ι U ((cst Λ X).obj M)) := by
        rw [← pi_nat]
        infer_instance
      have h₃ : IsIso (ι U ((cst Λ X).obj M)) := IsIso.of_isIso_comp_left (pi _) _
      refine bijective_iff_has_inverse.2 ⟨fun y => y.comp (Ext.mk₀ (inv (ι U _))) (add_zero i), fun x => ?_, fun y => ?_⟩
      · simp only [forget_eq, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
      · simp only [forget_eq, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.comp_mk₀_id]
    bot {X} U M i h := by
      have h₁ := ((hS Λ).outside (𝟙 X) U ((cst Λ X).obj M) fun y => by rw [h]; exact id).of_iso (asIso (pi _)).symm
      refine subsingleton_of_forall_eq 0 fun x => ?_
      rw [← Ext.comp_mk₀_id x, h₁.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
    arrow := ⟨fun _ _ i => extEquiv _ _ i, fun γ U V M i x => P_arrow γ (c γ U V M) i x⟩ }

end MainClauses.ArithmeticGeometry.Mixed
