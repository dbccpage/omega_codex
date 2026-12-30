import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Chow.Generic

theorem bijective_comap {U W M : Type} [TopologicalSpace U] [TopologicalSpace W] (i : C(U, W)) (hi : Topology.IsOpenEmbedding i) (dense : DenseRange i)
    (loc : ∀ x : W, ∃ O : Set W, IsOpen O ∧ x ∈ O ∧ IsPreirreducible O) : Function.Bijective (LocallyConstant.comap (Z := M) i) := by
  constructor
  · intro f g h
    ext x
    obtain ⟨y, hy⟩ := dense.exists_mem_open ((f.isLocallyConstant.isOpen_fiber (f x)).inter (g.isLocallyConstant.isOpen_fiber (g x))) ⟨x, rfl, rfl⟩
    exact hy.1.symm.trans ((DFunLike.congr_fun h y).trans hy.2)
  · intro f
    choose O op mem irr using loc
    have const (x : W) (a b : U) (ha : i a ∈ O x) (hb : i b ∈ O x) : f a = f b :=
      f.isLocallyConstant.apply_eq_of_isPreconnected ((irr x).preimage hi).isPreconnected ha hb
    choose s hs using fun x => dense.exists_mem_open (op x) ⟨x, mem x⟩
    refine ⟨⟨fun x => f (s x), (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨O x, op x, mem x, fun y hy => ?_⟩⟩, ?_⟩
    · obtain ⟨z, hz⟩ := dense.exists_mem_open ((op x).inter (op y)) ⟨y, hy, mem y⟩
      exact (const y _ _ (hs y) hz.2).trans (const x _ _ hz.1 (hs x))
    · ext a
      exact const (i a) _ _ (hs _) (mem _)

variable {κ : Type} [Field κ] {X V : Scheme.{0}} {Λ : Type} [CommRing Λ]

theorem locally_irreducible (f : X ⟶ Sp κ) [Smooth f] (x : X) : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ IsPreirreducible O := by
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, mem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsAffine U.toScheme := hU
  have : IsNoetherian U.toScheme := { __ := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ f) }
  have fin : (irreducibleComponents U.toScheme).Finite := NoetherianSpace.finite_irreducibleComponents
  let y : U.toScheme := ⟨x, mem⟩
  have op : IsOpen (irreducibleComponent y) := by
    have e : irreducibleComponent y = (⋃ C ∈ {C ∈ irreducibleComponents U.toScheme | C ≠ irreducibleComponent y}, C)ᶜ := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      refine ⟨fun h C hC m => hC.2 (PerfectRingCohomology.T.comp_eq (PerfectRingCohomology.T.stalk_dom (U.ι ≫ f)) hC.1 (irreducibleComponent_mem_irreducibleComponents y) m h), fun h => ?_⟩
      by_contra n
      exact h _ ⟨irreducibleComponent_mem_irreducibleComponents z, fun e => n (e ▸ mem_irreducibleComponent)⟩ mem_irreducibleComponent
    rw [e]
    exact ((fin.subset fun _ h => h.1).isClosed_biUnion fun C h => isClosed_of_mem_irreducibleComponents C h.1).isOpen_compl
  exact ⟨U.ι '' irreducibleComponent y, U.ι.isOpenEmbedding.isOpenMap _ op, ⟨y, mem_irreducibleComponent, rfl⟩,
    isIrreducible_irreducibleComponent.isPreirreducible.image _ U.ι.continuous.continuousOn⟩

theorem isIso_lc (f : X ⟶ Sp κ) [Smooth f] (j : V ⟶ X) [IsOpenImmersion j] (dense : DenseRange j) (M : ModuleCat.{0} Λ) : IsIso (lcψ Λ j M) := by
  have (U : X.Etaleᵒᵖ) : IsIso (((sheafToPresheaf _ _).map (lcψ Λ j M)).app U) := by
    have sq := etaleBaseChange_isPullback j U.unop
    have : IsOpenImmersion (etaleBaseChangeFst j U.unop) := MorphismProperty.of_isPullback sq.flip ‹_›
    refine (ConcreteCategory.isIso_iff_bijective _).2 (bijective_comap (etaleBaseChangeFst j U.unop).base.hom (etaleBaseChangeFst j U.unop).isOpenEmbedding ?_
      (locally_irreducible (eh U.unop ≫ f)))
    have e : Set.range (etaleBaseChangeFst j U.unop) = eh U.unop ⁻¹' Set.range j := Scheme.Pullback.range_fst _ _
    have : Dense (Set.range (etaleBaseChangeFst j U.unop)) := e ▸ Dense.preimage dense (eh U.unop).isOpenMap
    exact this
  have := NatIso.isIso_of_isIso_app ((sheafToPresheaf _ _).map (lcψ Λ j M))
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

theorem assoc {W X Y Z : Scheme.{0}} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef efg} (fg) {h₁ : e ≫ f = ef} {h₃ : ef ≫ g = efg} (h₂ : f ≫ g = fg := by simp) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ _ _ _

theorem bijective_sheaf (f : X ⟶ Sp κ) [Smooth f] (j : V ⟶ X) [IsOpenImmersion j] (dense : DenseRange j) (F : Sh Λ X) :
    Function.Bijective fun τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) ((singleTerm₂ Λ X).obj F) => (DerivedArrowOver.u j).comp τ j 0 := by
  have := isIso_lc f j dense (ModuleCat.of Λ Λ)
  have iso : IsIso ((etalePullbackPushAdj Λ j).homEquiv _ _ ((constantSheafPullbackIso Λ j).hom.app (ModuleCat.of Λ Λ))) :=
    IsIso.of_isIso_fac_right (constToLocallyConstant_pullback j (ModuleCat.of Λ Λ))
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := exists_eq_ofD_single_map a
    obtain ⟨b, rfl⟩ := exists_eq_ofD_single_map b
    have e := congrArg ((etalePullbackPushAdj Λ j).homEquiv _ _) (DerivedArrowOver.ofSh_bij.1 ((ofSh_comp_ofD_single_map _ a).symm.trans (h.trans (ofSh_comp_ofD_single_map _ b))))
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left] at e
    rw [(@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ iso) _ _).1 e]
  · intro σ
    obtain ⟨c, rfl⟩ := DerivedArrowOver.ofSh_bij.2 σ
    refine ⟨DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((etalePullbackPushAdj Λ j).homEquiv _ _ c ≫ inv ((etalePullbackPushAdj Λ j).homEquiv _ _ ((constantSheafPullbackIso Λ j).hom.app (ModuleCat.of Λ Λ))))),
      (ofSh_comp_ofD_single_map _ _).trans (congrArg _ (((etalePullbackPushAdj Λ j).homEquiv _ _).injective ?_))⟩
    rw [Adjunction.homEquiv_naturality_left]
    exact (Category.assoc _ _ _).trans ((congrArg _ (IsIso.inv_hom_id _)).trans (Category.comp_id _))

theorem bijective (f : X ⟶ Sp κ) [Smooth f] (j : V ⟶ X) [IsOpenImmersion j] (dense : DenseRange j) (P : D Λ X) [P.IsGE 0] [P.IsLE 0] :
    Function.Bijective fun τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P => (DerivedArrowOver.u j).comp τ j 0 := by
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P 0
  refine (Function.Bijective.of_comp_iff' (ha.bij j j (by simp) 0 0 rfl _) _).1 ?_
  convert (bijective_sheaf f j dense F).comp (ha.bij (𝟙 X) (𝟙 X) (by simp) 0 0 rfl _) using 1
  funext τ
  exact assoc _ _ _ _

def Kills {p : Sp κ ⟶ X} {P : D Λ X} (θ : DerivedArrowOver p 0 (done Λ _) P) : Prop :=
  ∀ (P' : D Λ (Sp κ)) (χ : DerivedArrowOver p 0 P' P), χ.IsCartesianOfDegree → ∀ τ : DerivedArrowOver (𝟙 _) 0 (done Λ _) P', τ.comp χ p 0 = θ → ∀ w : EtaleHypercohomology P' 0, τ.act w 0 = 0

theorem act_zero [IsAlgClosed κ] (f : V ⟶ Sp κ) [LocallyOfFiniteType f] (j : V ⟶ X) {K : D Λ X} (σ : DerivedArrowOver j 0 (done Λ V) K)
    (h : ∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → Kills ((DerivedArrowOver.u x).comp σ (x ≫ j) 0)) {W W' : Scheme.{0}} (b : W' ⟶ W) (e : W ⟶ X) (e' : W' ⟶ V) [Etale e'] (sq : b ≫ e = e' ≫ j)
    (φ : DerivedArrowOver b 0 ((derivedEtalePullback Λ e').obj (done Λ V)) ((derivedEtalePullback Λ e).obj K)) (hφ : φ.comp (DerivedArrowOver.cartesianArrow e K) (e' ≫ j) 0 = (DerivedArrowOver.cartesianArrow e' _).comp σ (e' ≫ j) 0) (c : EtaleHypercohomology ((derivedEtalePullback Λ e).obj K) 0) :
    φ.act c 0 = 0 := by
  obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree e' (done Λ V)).bij (𝟙 _) _ (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.u _)
  beta_reduce at hε
  have cε : ε.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hε]; exact DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine (((DerivedArrowOver.isPush_iff_isCartesianOfDegree ε).2 cε).acyc 0 0 rfl).1 (Eq.trans ?_ (Loc.act_zero ε 0).symm)
  refine h0_zero_of_points (e' ≫ f) _ fun x hx => ?_
  have w : (x ≫ b) ≫ e = (x ≫ e') ≫ j := by rw [Category.assoc, Category.assoc, sq]
  obtain ⟨τ, hτ⟩ := ((DerivedArrowOver.tr_isCartesianOfDegree K _ _ _ w).bij (𝟙 _) _ (Category.id_comp _) 0 0 rfl _).2 (((DerivedArrowOver.u x).comp ε x 0).comp φ (x ≫ b) 0)
  beta_reduce at hτ
  change (DerivedArrowOver.u x).act (ε.act (φ.act c 0) 0) 0 = 0
  rw [DerivedArrowOver.act_act (DerivedArrowOver.u x) ε _ (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.act_act _ φ _ rfl (add_zero 0) (add_zero 0) (add_zero 0), ← hτ,
    ← DerivedArrowOver.act_act τ _ c _ (add_zero 0) (add_zero 0)]
  refine h (x ≫ e') (by rw [Category.assoc, hx]) _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) τ ?_ _
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ w, ← assoc (ef := x ≫ b) (h₁ := Category.id_comp _) (h₃ := w) _ _ _ _ w, hτ, assoc _ _ _ _ sq, hφ,
    ← assoc (ef := x ≫ e') (h₁ := rfl) (h₃ := rfl) _ _ _ _ rfl, assoc _ ε _ e', hε, DerivedArrowOver.cst_comp]

theorem zero_sheaf [IsAlgClosed κ] (f : V ⟶ Sp κ) [LocallyOfFiniteType f] (j : V ⟶ X) {F : Sh Λ X} (σ : DerivedArrowOver j 0 (done Λ V) ((singleTerm₂ Λ X).obj F))
    (h : ∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → Kills ((DerivedArrowOver.u x).comp σ (x ≫ j) 0)) : σ = 0 := by
  obtain ⟨a, rfl⟩ := DerivedArrowOver.ofSh_bij.2 σ
  suffices e : (etalePullbackPushAdj Λ j).homEquiv _ _ a = 0 by
    have : a = 0 := ((etalePullbackPushAdj Λ j).homEquiv _ _).injective (e.trans (by simp [Adjunction.homEquiv_unit]))
    have z := DerivedArrowOver.ofSh_smul (0 : Λ) a
    rw [zero_smul, zero_smul] at z
    rw [this, z]
  refine (sheafToPresheaf _ _).map_injective (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
  obtain ⟨U⟩ := U
  obtain ⟨c, rfl⟩ := (etSec F U).surjective s
  have sq := etaleBaseChange_isPullback j U
  obtain ⟨φ, hφ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh U) ((singleTerm₂ Λ X).obj F)).bij (etaleBaseChangeFst j U) _ sq.w 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow (eh ((bcE j).obj U)) _).comp (DerivedArrowOver.ofSh a) (eh ((bcE j).obj U) ≫ j) 0)
  have e := etSec_arrow a ((bcE j).obj U) U (etaleBaseChangeFst j U) sq.w φ hφ c
  have i : etaleHomMk (U := (bcE j).obj U) (V := (bcE j).obj U) ((etaleBaseChange_isPullback j U).lift (etaleBaseChangeFst j U) (eh ((bcE j).obj U)) sq.w)
      ((etaleBaseChange_isPullback j U).lift_snd _ _ _) = 𝟙 _ :=
    e_ext (sq.hom_ext ((sq.lift_fst _ _ _).trans (Category.id_comp _).symm) ((sq.lift_snd _ _ _).trans (Category.id_comp _).symm))
  have z : φ.act c 0 = 0 := act_zero f j _ h _ _ _ sq.w φ hφ c
  rw [z, map_zero, i, op_id, CategoryTheory.Functor.map_id] at e
  exact e.symm

theorem zero [IsAlgClosed κ] (f : V ⟶ Sp κ) [LocallyOfFiniteType f] (j : V ⟶ X) {P : D Λ X} [P.IsGE 0] [P.IsLE 0] (σ : DerivedArrowOver j 0 (done Λ V) P)
    (h : ∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → Kills ((DerivedArrowOver.u x).comp σ (x ≫ j) 0)) : σ = 0 := by
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P 0
  refine (ha.bij j j (by simp) 0 0 rfl _).1 ((zero_sheaf f j _ fun x hx P' χ hχ τ hτ => ?_).trans (by simp))
  obtain ⟨χ, rfl⟩ := (ha.bij (x ≫ j) (x ≫ j) (by simp) 0 0 rfl _).2 χ
  refine h x hx P' χ (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hχ ha) τ ((ha.bij (x ≫ j) (x ≫ j) (by simp) 0 0 rfl _).1 ?_)
  exact (assoc _ _ _ _).trans (hτ.trans (assoc _ _ _ _).symm)

end MainClauses.ArithmeticGeometry.Chow.Generic
