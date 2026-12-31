import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.HeckeBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.GenericPointSpecialisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PointwiseEtaleTrace
variable {Λ : Type} [CommRing Λ] {C X : SmallScheme₂}
def PtTr {c : C ⟶ X} {P : D Λ X} (φ : DerivedArrowOver c 0 (done Λ C) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ X) (ι : Type) [Fintype ι] (a : ι → (Sp Ω ⟶ C))
    (h : ∀ j, a j ≫ c = y), (∀ x : Sp Ω ⟶ C, x ≫ c = y → ∃! j, a j = x) →
    (DerivedArrowOver.u y).comp τ y 0 = ∑ j, (DerivedArrowOver.u (a j)).comp φ y 0 (h j)
theorem push_fac {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush) :
    ∃ ι : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj ((push Λ c).obj (one Λ C))) P, ι.IsCartesianOfDegree ∧
      (counitArrow c (one Λ C)).comp ι c 0 = φ := by
  obtain ⟨ι, rfl⟩ := (counitArrow_isPush c (one Λ C) 0 0 (add_zero 0) P).2 φ
  exact ⟨ι, (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 (DerivedArrowOver.IsPush.of_comp _ _ hφ (counitArrow_isPush c _)), rfl⟩
theorem ext_pt {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    (τ τ' : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ X), (DerivedArrowOver.u y).comp τ y 0 = (DerivedArrowOver.u y).comp τ' y 0) :
    τ = τ' := by
  obtain ⟨ι, hι, -⟩ := push_fac hφ
  have B := fun (W : SmallScheme₂) (e : W ⟶ X) => hι.bij e e (Category.comp_id e) 0 0 (add_zero 0) (done Λ W)
  obtain ⟨t, rfl⟩ := (B X (𝟙 X)).2 τ
  obtain ⟨t', rfl⟩ := (B X (𝟙 X)).2 τ'
  dsimp only
  rw [ext_small t t' fun Ω _ _ p => ?_]
  have e := h Ω p
  rw [← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id p) (Category.comp_id _) (Category.comp_id p),
    ← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id p) (Category.comp_id _) (Category.comp_id p)] at e
  exact derivedArrow_comp_congr (Category.comp_id p) rfl ((B _ p).1 e)
theorem pt_of_isTr {c : C ⟶ X} [IsFinite c] [Etale c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (hτ : IsTr φ τ) : PtTr φ τ := by
  obtain ⟨ι, hι, rfl⟩ := push_fac hφ
  rw [(exists_isTr c hφ).unique hτ (isTr_comp (isTr_trSh c) ι hι)]
  intro Ω _ _ y I _ a h hu
  have H := isTraceArrow_trSh c (exists_isTrSh_one (Λ := Λ) c) Ω y I a h hu
  rw [← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id y) (Category.comp_id _) (Category.comp_id y), H, derivedArrow_sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact derivedArrow_comp_assoc_degree_zero _ _ _ (h j) (Category.comp_id c) (Category.comp_id y)
theorem pt_fib {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    (hτ : PtTr φ τ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ X) [Fintype {x : Sp Ω ⟶ C // x ≫ c = y}] :
    (DerivedArrowOver.u y).comp τ y 0 = ∑ x : {x : Sp Ω ⟶ C // x ≫ c = y}, (DerivedArrowOver.u x.1).comp φ y 0 x.2 :=
  hτ Ω y _ Subtype.val (fun j => j.2) fun x hx => ⟨⟨x, hx⟩, rfl, fun _ hj => Subtype.ext hj⟩
theorem isTr_of_pt {c : C ⟶ X} [IsFinite c] [Etale c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (hτ : PtTr φ τ) : IsTr φ τ := by
  obtain ⟨τ₁, h₁, -⟩ := exists_isTr c hφ
  have h₂ := pt_of_isTr hφ h₁
  have e : τ = τ₁ := ext_pt hφ τ τ₁ fun Ω _ _ y => by
    have := finite_geometric_fiber_of_isFinite c y
    have := Fintype.ofFinite {x : Sp Ω ⟶ C // x ≫ c = y}
    rw [pt_fib hτ y, pt_fib h₂ y]
  rw [e]; exact h₁
theorem isTr_iff_pt {c : C ⟶ X} [IsFinite c] [Etale c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) : IsTr φ τ ↔ PtTr φ τ := ⟨pt_of_isTr hφ, isTr_of_pt hφ⟩
theorem u_comp_congr {Y : SmallScheme₂} {Ω : Type} [Field Ω] {P : D Λ X} {f : Y ⟶ X} (φ : DerivedArrowOver f 0 (done Λ Y) P)
    {y : Sp Ω ⟶ X} {z z' : Sp Ω ⟶ Y} (e : z = z') (hz : z ≫ f = y) (hz' : z' ≫ f = y) :
    (DerivedArrowOver.u z).comp φ y 0 hz = (DerivedArrowOver.u z').comp φ y 0 hz' := by
  subst e; rfl
theorem pt_sub (Ω : Type) [Field Ω] (p : Sp Ω) : p = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
end PointwiseEtaleTrace
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace EtaleTraceUnion
open PointwiseEtaleTrace
variable {Λ : Type} [CommRing Λ]
theorem closed_of_compl {C₁ C₂ C : SmallScheme₂} (i₁ : C₁ ⟶ C) (i₂ : C₂ ⟶ C) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (hc : IsCompl (Set.range i₁) (Set.range i₂)) : IsClosedImmersion i₁ :=
  .of_isPreimmersion _ (by rw [hc.eq_compl]; exact i₂.isOpenEmbedding.isOpen_range.isClosed_compl)
theorem tr_union {C₁ C₂ C X : SmallScheme₂} (i₁ : C₁ ⟶ C) (i₂ : C₂ ⟶ C) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (c : C ⟶ X) [IsFinite c] [Etale c] {P₁ P₂ P : D Λ X} (φ₁ : DerivedArrowOver (i₁ ≫ c) 0 (done Λ C₁) P₁)
    (φ₂ : DerivedArrowOver (i₂ ≫ c) 0 (done Λ C₂) P₂) (φ : DerivedArrowOver c 0 (done Λ C) P) (τ₁ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₁)
    (τ₂ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₂) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (r₁ : DerivedArrowOver (𝟙 X) 0 P₁ P) (r₂ : DerivedArrowOver (𝟙 X) 0 P₂ P)
    (hc : IsCompl (Set.range i₁) (Set.range i₂)) (hφ₁ : φ₁.IsPush) (hφ₂ : φ₂.IsPush) (hφ : φ.IsPush)
    (hτ₁ : IsTr φ₁ τ₁) (hτ₂ : IsTr φ₂ τ₂) (hτ : IsTr φ τ)
    (e₁ : φ₁.comp r₁ (i₁ ≫ c) 0 = (DerivedArrowOver.u i₁).comp φ (i₁ ≫ c) 0)
    (e₂ : φ₂.comp r₂ (i₂ ≫ c) 0 = (DerivedArrowOver.u i₂).comp φ (i₂ ≫ c) 0) :
    τ = τ₁.comp r₁ (𝟙 X) 0 + τ₂.comp r₂ (𝟙 X) 0 := by
  classical
  have := closed_of_compl i₁ i₂ hc
  have := closed_of_compl i₂ i₁ hc.symm
  have p₁ := pt_of_isTr hφ₁ hτ₁
  have p₂ := pt_of_isTr hφ₂ hτ₂
  have p := pt_of_isTr hφ hτ
  refine ext_pt hφ _ _ fun Ω _ _ y => ?_
  have := finite_geometric_fiber_of_isFinite c y
  have := Fintype.ofFinite {x : Sp Ω ⟶ C // x ≫ c = y}
  have := finite_geometric_fiber_of_isFinite (i₁ ≫ c) y
  have := Fintype.ofFinite {x : Sp Ω ⟶ C₁ // x ≫ i₁ ≫ c = y}
  have := finite_geometric_fiber_of_isFinite (i₂ ≫ c) y
  have := Fintype.ofFinite {x : Sp Ω ⟶ C₂ // x ≫ i₂ ≫ c = y}
  rw [DerivedArrowOver.comp_add, ← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id y) (Category.comp_id _) (Category.comp_id y),
    ← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id y) (Category.comp_id _) (Category.comp_id y), pt_fib p y, pt_fib p₁ y,
    pt_fib p₂ y, derivedArrow_sum_comp, derivedArrow_sum_comp]
  have f₁ : ∀ x : {x : Sp Ω ⟶ C₁ // x ≫ i₁ ≫ c = y}, ((DerivedArrowOver.u x.1).comp φ₁ y 0 x.2).comp r₁ y 0 =
      (DerivedArrowOver.u (x.1 ≫ i₁)).comp φ y 0 (by rw [Category.assoc]; exact x.2) := fun x => by
    rw [derivedArrow_comp_assoc_degree_zero _ _ _ x.2 (Category.comp_id _) (Category.comp_id y), e₁,
      ← derivedArrow_comp_assoc_degree_zero _ _ _ rfl rfl ((Category.assoc _ _ _).trans x.2), DerivedArrowOver.cst_comp]
  have f₂ : ∀ x : {x : Sp Ω ⟶ C₂ // x ≫ i₂ ≫ c = y}, ((DerivedArrowOver.u x.1).comp φ₂ y 0 x.2).comp r₂ y 0 =
      (DerivedArrowOver.u (x.1 ≫ i₂)).comp φ y 0 (by rw [Category.assoc]; exact x.2) := fun x => by
    rw [derivedArrow_comp_assoc_degree_zero _ _ _ x.2 (Category.comp_id _) (Category.comp_id y), e₂,
      ← derivedArrow_comp_assoc_degree_zero _ _ _ rfl rfl ((Category.assoc _ _ _).trans x.2), DerivedArrowOver.cst_comp]
  rw [Finset.sum_congr rfl fun x _ => f₁ x, Finset.sum_congr rfl fun x _ => f₂ x]
  let S := {x : Sp Ω ⟶ C // x ≫ c = y}
  let e : {x : Sp Ω ⟶ C₁ // x ≫ i₁ ≫ c = y} ⊕ {x : Sp Ω ⟶ C₂ // x ≫ i₂ ≫ c = y} → S :=
    Sum.elim (fun x => ⟨x.1 ≫ i₁, by rw [Category.assoc]; exact x.2⟩)
      (fun x => ⟨x.1 ≫ i₂, by rw [Category.assoc]; exact x.2⟩)
  let F := fun s => (DerivedArrowOver.u (e s).1).comp φ y 0 (e s).2
  have m₁ : ∀ z : Sp Ω ⟶ C₁, (z ≫ i₁) (IsLocalRing.closedPoint Ω) ∈ Set.range i₁ :=
    fun z => ⟨z (IsLocalRing.closedPoint Ω), (Scheme.Hom.comp_apply _ _ _).symm⟩
  have m₂ : ∀ z : Sp Ω ⟶ C₂, (z ≫ i₂) (IsLocalRing.closedPoint Ω) ∈ Set.range i₂ :=
    fun z => ⟨z (IsLocalRing.closedPoint Ω), (Scheme.Hom.comp_apply _ _ _).symm⟩
  have he : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (Subtype.ext ((cancel_mono i₁).1 (congrArg Subtype.val hab)))
      · exfalso
        have h0 : a.1 ≫ i₁ = b.1 ≫ i₂ := congrArg Subtype.val hab
        exact Set.disjoint_left.1 hc.disjoint (m₁ a.1) (h0 ▸ m₂ b.1)
      · exfalso
        have h0 : a.1 ≫ i₂ = b.1 ≫ i₁ := congrArg Subtype.val hab
        exact Set.disjoint_left.1 hc.disjoint (h0 ▸ m₁ b.1) (m₂ a.1)
      · exact congrArg Sum.inr (Subtype.ext ((cancel_mono i₂).1 (congrArg Subtype.val hab)))
    · rintro ⟨x, hx⟩
      by_cases hp : x (IsLocalRing.closedPoint Ω) ∈ Set.range i₁
      · have hs : Set.range x ⊆ Set.range i₁ := by
          rintro _ ⟨q, rfl⟩; rw [pt_sub Ω q]; exact hp
        exact ⟨Sum.inl ⟨IsOpenImmersion.lift i₁ x hs, by rw [IsOpenImmersion.lift_fac_assoc]; exact hx⟩,
          Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩
      · have hp' : x (IsLocalRing.closedPoint Ω) ∈ Set.range i₂ := by rw [hc.symm.eq_compl]; exact hp
        have hs : Set.range x ⊆ Set.range i₂ := by
          rintro _ ⟨q, rfl⟩; rw [pt_sub Ω q]; exact hp'
        exact ⟨Sum.inr ⟨IsOpenImmersion.lift i₂ x hs, by rw [IsOpenImmersion.lift_fac_assoc]; exact hx⟩,
          Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  exact ((Fintype.sum_bijective e he F _ fun s => rfl).symm.trans (Fintype.sum_sum_type F)).trans rfl
end EtaleTraceUnion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace EtaleTraceIsomorphism
open PointwiseEtaleTrace
variable {Λ : Type} [CommRing Λ]
theorem tr_iso {C X : SmallScheme₂} (c : C ⟶ X) [IsIso c] {P : D Λ X} (φ : DerivedArrowOver c 0 (done Λ C) P)
    (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (hφ : φ.IsPush) : IsTr φ τ ↔ (DerivedArrowOver.u c).comp τ c 0 = φ := by
  classical
  let τ₀ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P := (DerivedArrowOver.u (inv c)).comp φ (𝟙 X) 0
  have c1 : (DerivedArrowOver.u c).comp τ₀ c 0 = φ := by
    rw [← derivedArrow_comp_assoc_degree_zero _ _ _ (IsIso.hom_inv_id c) (IsIso.inv_hom_id c) (Category.id_comp c), DerivedArrowOver.cst_comp,
      DerivedArrowOver.cst_id, DerivedArrowOver.id_comp]
  have c2 : ∀ τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P, (DerivedArrowOver.u c).comp τ c 0 = φ → τ = τ₀ := by
    intro τ h
    show τ = (DerivedArrowOver.u (inv c)).comp φ (𝟙 X) 0
    rw [← h, ← derivedArrow_comp_assoc_degree_zero _ _ _ (IsIso.inv_hom_id c) (Category.comp_id c) (Category.comp_id _), DerivedArrowOver.cst_comp,
      DerivedArrowOver.cst_id, DerivedArrowOver.id_comp]
  have c3 : IsTr φ τ₀ := by
    refine isTr_of_pt hφ fun Ω _ _ y I _ a h hu => ?_
    have ha : ∀ j, a j = y ≫ inv c := fun j => by rw [← h j]; simp
    obtain ⟨j₀, -, hj₀⟩ := hu (y ≫ inv c) (by simp)
    rw [Finset.sum_eq_single j₀ (fun j _ hj => absurd (hj₀ j (ha j)) hj) (by simp),
      u_comp_congr φ (ha j₀) (h j₀) (by simp),
      ← derivedArrow_comp_assoc_degree_zero _ _ _ rfl (IsIso.inv_hom_id c) (by simp), DerivedArrowOver.cst_comp]
  constructor
  · intro h
    rw [(exists_isTr c hφ).unique h c3]; exact c1
  · intro h
    rw [c2 τ h]; exact c3
end EtaleTraceIsomorphism
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace EtaleTraceComposition
open PointwiseEtaleTrace
variable {Λ : Type} [CommRing Λ]
theorem tr_comp {C' C X : SmallScheme₂} (c' : C' ⟶ C) (c : C ⟶ X) [IsFinite c'] [Etale c'] [IsFinite c] [Etale c]
    {P' : D Λ C} {P P'' : D Λ X} (φ' : DerivedArrowOver c' 0 (done Λ C') P') (τ' : DerivedArrowOver (𝟙 C) 0 (done Λ C) P')
    (φ : DerivedArrowOver c 0 (done Λ C) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (ψ : DerivedArrowOver c 0 P' P'') (t : DerivedArrowOver (𝟙 X) 0 P P'')
    (hφ' : φ'.IsPush) (hτ' : IsTr φ' τ') (hφ : φ.IsPush) (hτ : IsTr φ τ) (hψ : ψ.IsPush)
    (ht : φ.comp t c 0 = τ'.comp ψ c 0) : IsTr (φ'.comp ψ (c' ≫ c) 0) (τ.comp t (𝟙 X) 0) := by
  classical
  refine isTr_of_pt (DerivedArrowOver.IsPush.comp hφ' hψ _ _) ?_
  have p' := pt_of_isTr hφ' hτ'
  have p := pt_of_isTr hφ hτ
  intro Ω _ _ y I _ a h hu
  have := finite_geometric_fiber_of_isFinite c y
  have := Fintype.ofFinite {x : Sp Ω ⟶ C // x ≫ c = y}
  have hf : ∀ x : Sp Ω ⟶ C, Fintype {z : Sp Ω ⟶ C' // z ≫ c' = x} := fun x =>
    have := finite_geometric_fiber_of_isFinite c' x; Fintype.ofFinite _
  rw [← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id y) (Category.comp_id _) (Category.comp_id y), pt_fib p y,
    derivedArrow_sum_comp]
  have e1 : ∀ x : {x : Sp Ω ⟶ C // x ≫ c = y}, ((DerivedArrowOver.u x.1).comp φ y 0 x.2).comp t y 0 =
      ∑ z : {z : Sp Ω ⟶ C' // z ≫ c' = x.1}, (DerivedArrowOver.u z.1).comp (φ'.comp ψ (c' ≫ c) 0) y 0
        (by rw [← Category.assoc, z.2, x.2]) := by
    intro x
    rw [derivedArrow_comp_assoc_degree_zero _ _ _ x.2 (Category.comp_id c) (Category.comp_id y), ht,
      ← derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id x.1) (Category.id_comp c) x.2, pt_fib p' x.1, derivedArrow_sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact derivedArrow_comp_assoc_degree_zero _ _ _ z.2 rfl x.2
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  let σ := Σ x : {x : Sp Ω ⟶ C // x ≫ c = y}, {z : Sp Ω ⟶ C' // z ≫ c' = x.1}
  let F : σ → DerivedArrowOver y 0 (done Λ (Sp Ω)) P'' := fun p =>
    (DerivedArrowOver.u p.2.1).comp (φ'.comp ψ (c' ≫ c) 0) y 0 (by rw [← Category.assoc, p.2.2, p.1.2])
  refine (Fintype.sum_sigma F).symm.trans ?_
  let e : I → σ := fun j => ⟨⟨a j ≫ c', by rw [Category.assoc]; exact h j⟩, ⟨a j, rfl⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun j j' hjj => ?_, ?_⟩
    · have : a j = a j' := congrArg (fun p : σ => p.2.1) hjj
      exact (hu (a j') (h j')).unique this rfl
    · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
      obtain rfl : z ≫ c' = x := hz
      obtain ⟨j, hj, -⟩ := hu z ((Category.assoc _ _ _).symm.trans hx)
      subst hj
      exact ⟨j, rfl⟩
  exact (Fintype.sum_bijective e he _ F fun j => rfl).symm
end EtaleTraceComposition
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HeckeCompositionTrace
variable {Λ : Type} [CommRing Λ]
theorem traceMap_comp {C' C X : SmallScheme₂} {c' : C' ⟶ C} {c : C ⟶ X} {P' : D Λ C} {P P'' : D Λ X}
    {φ' : DerivedArrowOver c' 0 (done Λ C') P'} (hφ' : φ'.IsPush) (τ' : DerivedArrowOver (𝟙 C) 0 (done Λ C) P') {φ : DerivedArrowOver c 0 (done Λ C) P}
    (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) {ψ : DerivedArrowOver c 0 P' P''} (t : DerivedArrowOver (𝟙 X) 0 P P'')
    (ht : φ.comp t c 0 = τ'.comp ψ c 0) (hc : (φ'.comp ψ (c' ≫ c) 0).IsPush) (n : ℤ) (v : EtaleHypercohomology (done Λ C') n) :
    trL hc (τ.comp t (𝟙 X) 0) n v = trL hφ τ n (trL hφ' τ' n v) := by
  obtain ⟨w, rfl⟩ := hc.wtSurj n v
  have e1 : (φ'.comp ψ (c' ≫ c) 0).act w n = φ'.act (ψ.act w n) n := (act_act_degree_zero _ _ _ rfl).symm
  have e2 : τ'.act (ψ.act w n) n = φ.act (t.act w n) n := by
    rw [act_act_degree_zero _ _ _ (Category.id_comp c), ← ht, ← act_act_degree_zero _ _ _ (Category.comp_id c)]
  rw [trL_act_of_isPush, e1, trL_act_of_isPush, e2, trL_act_of_isPush, ← act_act_degree_zero _ _ _ (Category.id_comp _)]
theorem existsUnique_isPullPushOperator {C X' X : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (b : ℤ) :
    ∃! T, IsPullPushOperator Λ d₁ d₂ b T := by
  obtain ⟨P, φ, hφ, -, -⟩ := exists_push_integral d₂ (done Λ C)
  obtain ⟨τ, hτ, -⟩ := exists_isTr d₂ hφ
  refine ⟨_, ⟨P, φ, hφ, τ, hτ, rfl⟩, ?_⟩
  rintro T ⟨P', φ', hφ', τ', hτ', rfl⟩
  exact LinearMap.ext fun y => MiddleDegreeVanishing.TraceBaseChange.traceMap_eq_of_isTrace hφ hφ' hτ hτ' b _
theorem isPullPushOperator_comp (tr : TraceProperties Λ) {X'' X' X C C' C'' : SmallScheme₂} [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (d₁ : C ⟶ X') (d₂ : C ⟶ X)
    (d₁' : C' ⟶ X'') (d₂' : C' ⟶ X') [IsFinite d₂] [Etale d₂] [IsFinite d₂'] [Etale d₂'] (q' : C'' ⟶ C')
    (q : C'' ⟶ C) (hsq : IsPullback q' q d₂' d₁) (b : ℤ) (T : EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b)
    (T'' : EtaleHypercohomology (done Λ X'') b →ₗ[Λ] EtaleHypercohomology (done Λ X') b) (hT : IsPullPushOperator Λ d₁ d₂ b T) (hT' : IsPullPushOperator Λ d₁' d₂' b T'') :
    IsPullPushOperator Λ (q' ≫ d₁') (q ≫ d₂) b (T ∘ₗ T'') := by
  obtain ⟨P, φ, hφ, τ, hτ, rfl⟩ := hT
  obtain ⟨P', φ', hφ', τ', hτ', rfl⟩ := hT'
  have : IsFinite q := MorphismProperty.of_isPullback (P := @IsFinite) hsq inferInstance
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale) hsq inferInstance
  have : IsQuasiCompactSeparated C := IsQuasiCompactSeparated.of_hom d₂
  obtain ⟨φq, hb⟩ := exists_isBC hsq φ' (DerivedArrowOver.u q') (DerivedArrowOver.cartesianArrow d₁ P') (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφq : φq.IsPush := (universalPushforwardBaseChange_integral (Λ := Λ) d₂' d₂' (𝟙 _) (𝟙 _) (IsPullback.id_horiz d₂') d₁) φq φ' _ _ hb
    (bounded_single₂ _) hφ'
  obtain ⟨τq, hτq⟩ := (hb.c₂.bij (𝟙 C) d₁ (Category.id_comp d₁) 0 0 rfl (done Λ C)).2 ((DerivedArrowOver.u d₁).comp τ' d₁ 0)
  have hτq' : IsTr φq τq := MiddleDegreeVanishing.TraceBaseChange.isTrace_baseChange hb hτ' hτq
  obtain ⟨P'', ψ, hψ, -, -⟩ := exists_push_integral d₂ ((derivedEtalePullback Λ d₁).obj P')
  obtain ⟨t, ht⟩ := (hφ 0 0 (add_zero 0) P'').2 (τq.comp ψ d₂ 0)
  have hc : (φq.comp ψ (q ≫ d₂) 0).IsPush := DerivedArrowOver.IsPush.comp hφq hψ _ _
  refine ⟨P'', _, hc, τ.comp t (𝟙 X) 0, tr.2.1 q d₂ φq τq φ τ ψ t hφq hτq' hφ hτ hψ ht, ?_⟩
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply]
  rw [traceMap_comp hφq τq hφ τ t ht hc, puL_comp, trL_baseChange hφ' hφq hb hτq]
end HeckeCompositionTrace
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ]
theorem trApi : TraceProperties Λ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C X C' X' c c' g' g P P' φ φ' χ τ τ' hb hτ h
    exact MiddleDegreeVanishing.TraceBaseChange.isTrace_baseChange hb h hτ
  · intro C' C X c' c _ _ _ _ P' P P'' φ' τ' φ τ ψ t hφ' hτ' hφ hτ hψ ht
    exact EtaleTraceComposition.tr_comp c' c φ' τ' φ τ ψ t hφ' hτ' hφ hτ hψ ht
  · intro C₁ C₂ C X i₁ i₂ _ _ c _ _ P₁ P₂ P φ₁ φ₂ φ τ₁ τ₂ τ r₁ r₂ hc hφ₁ hφ₂ hφ hτ₁ hτ₂ hτ e₁ e₂
    exact EtaleTraceUnion.tr_union i₁ i₂ c φ₁ φ₂ φ τ₁ τ₂ τ r₁ r₂ hc hφ₁ hφ₂ hφ hτ₁ hτ₂ hτ e₁ e₂
  · intro C X c _ P φ τ hφ
    exact EtaleTraceIsomorphism.tr_iso c φ τ hφ
theorem genEq (t : TraceProperties Λ) : GenEq Λ := by
  intro K _ _ X' X _ _ f' f _ _
  refine ⟨?_, ?_, ?_⟩
  · intro C d₁ d₂ _ _ b
    exact HeckeCompositionTrace.existsUnique_isPullPushOperator d₁ d₂ b
  · intro X'' C C' C'' d₁ d₂ d₁' d₂' _ _ _ _ q' q hsq b T T' hT hT'
    exact HeckeCompositionTrace.isPullPushOperator_comp t d₁ d₂ d₁' d₂' q' q hsq b T T' hT hT'
  · intro ι _ C d₁ d₂ _ _ a hd hc b T hT
    exact SeparatedCountZero.sum_smul_pullPushOperator_eq_zero f' f ι C d₁ d₂ a hd hc b T hT
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles
namespace GenericFibreTraceExtensionality
open IntegralModel₂ MiddleDegreeVanishing CorrespondenceFibreProduct CompositeZigzag PointwiseEtaleTrace
variable {Λ : Type} [CommRing Λ]
theorem asc {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} (fg : X ⟶ Z) {efg : W ⟶ Z} (h₁ : e ≫ f = ef)
    (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
theorem u_cls {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X : SmallScheme₂} (x : Sp Ω ⟶ X) (c : EtaleHypercohomology (done Λ X) 0) :
    (DerivedArrowOver.u x).comp c x 0 = lcEquiv X (ModuleCat.of Λ Λ) c (x (closedPoint Ω)) • DerivedArrowOver.u x := by
  rw [← DerivedArrowOver.act_comp_u (DerivedArrowOver.u x) c (add_zero (0 : ℤ)), DegreeZeroClassAction.cohomology_zero_point_eq_smul_id ((DerivedArrowOver.u x).act c 0), DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp]
  exact congrArg (· • DerivedArrowOver.u x) (lcEquiv_act x (ModuleCat.of Λ Λ) c (closedPoint Ω))
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem unit_comp_weightClass {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ γ.E) :
    (DerivedArrowOver.u x).comp (γ.weightClass Λ) x 0 = (γ.w (x (closedPoint Ω)) : Λ) • DerivedArrowOver.u x := by
  rw [u_cls, WeightedCorrespondence.weightClass, LinearEquiv.apply_symm_apply]; rfl
theorem pt_w {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) {T : SmallScheme₂} (x : T ⟶ γ.E) {y : T ⟶ A.G} (h : x ≫ γ.e ≫ γ.d₂ = y) :
    ((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₂ = y ≫ A.g := by
  subst h; simp only [Category.assoc, γ.w₂]
theorem tr_pt {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hC : (γ.C.Ψ Λ).IsGE 0) (hCφ : (γ.C.φΨ Λ).IsPush) (hAφ : (A.φΨ Λ).IsPush)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ A.G) [Fintype {x : Sp Ω ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y}] :
    (DerivedArrowOver.u y).comp ((A.φΨ Λ).comp (γ.tr Λ) A.g 0) (y ≫ A.g) 0 =
      ∑ x : {x : Sp Ω ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y}, (γ.w (x.1 (closedPoint Ω)) : Λ) •
        ((DerivedArrowOver.u (x.1 ≫ γ.e)).comp (γ.C.φΨ Λ) ((x.1 ≫ γ.e) ≫ γ.C.g) 0).comp (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) (y ≫ A.g) 0
          (pt_w γ x.1 x.2) := by
  obtain ⟨χ, -, h₁, h₂⟩ := ZigzagOfCorrespondence.tr_spec γ hC hCφ hAφ
  obtain ⟨P, φ, τ, η, hφ, hτ, h₃, h₄⟩ := ZigzagOfCorrespondence.isTrace_genericTrace (Λ := Λ) γ
  rw [h₂, h₄, ← asc (DerivedArrowOver.u y) _ χ A.g (Category.comp_id y) (Category.id_comp _) rfl,
    ← asc (DerivedArrowOver.u y) τ η (𝟙 _) (Category.comp_id y) (Category.comp_id _) (Category.comp_id y),
    pt_fib (pt_of_isTr hφ hτ) y, derivedArrow_sum_comp, derivedArrow_sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (x.1 ≫ γ.e) ≫ γ.d₂ = y := (Category.assoc _ _ _).trans x.2
  rw [asc (DerivedArrowOver.u x.1) φ η (γ.e ≫ γ.d₂) x.2 (Category.comp_id _) (Category.comp_id y), h₃,
    ← asc (DerivedArrowOver.u x.1) _ (derivedPushArrow γ.d₂ _) (γ.e ≫ γ.d₂) rfl rfl hx,
    ← asc (DerivedArrowOver.u x.1) (γ.weightClass Λ) (DerivedArrowOver.u γ.e) γ.e (Category.comp_id _) (Category.id_comp _) rfl, unit_comp_weightClass, DerivedArrowOver.smul_comp,
    DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp, CompositePresentationTrace.u_comp _ _ rfl,
    asc (DerivedArrowOver.u _) (derivedPushArrow γ.d₂ _) χ (γ.C.g ≫ γ.c₂) hx γ.w₂ rfl, h₁,
    asc (DerivedArrowOver.u _) (γ.C.φΨ Λ) (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) rfl rfl]
variable {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
def gD : pullback γ'.d₂ γ.d₁ ⟶ ModelFibreProduct γ' γ :=
  pullback.lift (pullback.fst _ _ ≫ γ'.C.g) (pullback.snd _ _ ≫ γ.C.g) (by
    simp only [Category.assoc, ← γ'.w₂, ← γ.w₁]
    exact pullback.condition_assoc _)
theorem isPullback_gD (s' : IsPullback γ'.C.g γ'.d₂ γ'.c₂ A'.g) (s : IsPullback γ.C.g γ.d₂ γ.c₂ A.g) :
    IsPullback (gD γ' γ) (pullback.snd γ'.d₂ γ.d₁ ≫ γ.d₂) (aTwo γ' γ) A.g := by
  have big := (IsPullback.of_hasPullback γ'.d₂ γ.d₁).paste_horiz s'
  rw [γ.w₁, ← show gD γ' γ ≫ pullback.fst γ'.c₂ γ.c₁ = _ from pullback.lift_fst _ _ _] at big
  exact (IsPullback.of_right big (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback γ'.c₂ γ.c₁)).paste_vert s
theorem ext_xi [IsFinite γ'.d₂] [IsFinite γ.d₂] (s' : IsPullback γ'.C.g γ'.d₂ γ'.c₂ A'.g)
    (s : IsPullback γ.C.g γ.d₂ γ.c₂ A.g) (hC' : (γ'.C.Ψ Λ).IsGE 0) (hφ' : (γ'.C.φΨ Λ).IsPush) {P : D Λ A.M}
    {φ : DerivedArrowOver (aTwo γ' γ) 0 (PullbackNearbyFibreProduct Λ γ' γ) P} (hφ : φ.IsPush) (α β : DerivedArrowOver A.g 0 (done Λ A.G) P)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ A.G),
      (DerivedArrowOver.u y).comp α (y ≫ A.g) 0 = (DerivedArrowOver.u y).comp β (y ≫ A.g) 0) : α = β := by
  have := (inferInstance : Trait O K).op
  have o : ∀ B : IntegralModel₂ O K, IsOpenImmersion B.g := fun B =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) B.sq.flip inferInstance
  have := o A
  have := o γ'.C
  have e : pullback.fst γ'.d₂ γ.d₁ ≫ γ'.C.g = gD γ' γ ≫ pullback.fst γ'.c₂ γ.c₁ := (pullback.lift_fst _ _ _).symm
  obtain ⟨ψ, hψ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst γ'.c₂ γ.c₁) (γ'.C.Ψ Λ)).bij (gD γ' γ) _ rfl 0 0 (add_zero 0) (done Λ _)).2
    ((DerivedArrowOver.u (pullback.fst γ'.d₂ γ.d₁)).comp (γ'.C.φΨ Λ) _ 0 e)
  simp only at hψ
  have cψ : ψ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by
    rw [hψ]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) (EtaleDuality.StalkVanishingContraction.push_open _ hφ' (bounded_single₂ _)) _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φD, hb⟩ := exists_isBC (isPullback_gD γ' γ s' s) φ ψ (DerivedArrowOver.cartesianArrow A.g P) cψ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hD : φD.IsPush := baseChangeAlong_etale _ _ φD φ _ _ hb (bounded_pullbackNearbyFibreProduct γ' γ hC') hφ
  have B := (DerivedArrowOver.cart_isCartesianOfDegree A.g P).bij (𝟙 _) A.g (Category.id_comp _) 0 0 (add_zero 0) (done Λ A.G)
  obtain ⟨a, rfl⟩ := B.2 α
  obtain ⟨b, rfl⟩ := B.2 β
  refine congrArg (fun α : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) _ => α.comp (DerivedArrowOver.cartesianArrow A.g P) A.g 0) (ext_pt hD a b fun Ω _ _ y => ?_)
  refine ((DerivedArrowOver.cart_isCartesianOfDegree A.g P).bij y (y ≫ A.g) rfl 0 0 (add_zero 0) _).1 ?_
  simp only
  rw [asc (DerivedArrowOver.u y) a _ A.g (Category.comp_id _) (Category.id_comp _) rfl,
    asc (DerivedArrowOver.u y) b _ A.g (Category.comp_id _) (Category.id_comp _) rfl]
  exact h Ω y
end GenericFibreTraceExtensionality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CorrespondenceFibreProduct CompositeZigzag PointwiseEtaleTrace GenericFibreTraceExtensionality CompositePresentationTrace
variable {Λ : Type} [CommRing Λ] {l : ℕ}
namespace PairWeightRightPoint
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem w_pair (x' : Sp Ω ⟶ γ'.E) (x : Sp Ω ⟶ γ.E) (h : x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁) :
    ((x' ≫ γ'.e) ≫ γ'.C.g) ≫ γ'.c₂ = ((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₁ := by
  rw [pt_w γ' x' h]; simp only [Category.assoc, γ.w₁]
theorem ex_nu (x' : Sp Ω ⟶ γ'.E) (x : Sp Ω ⟶ γ.E) (h : x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁) :
    ∃ ν : DerivedArrowOver ((x ≫ γ.e) ≫ γ.C.g) 0 (done Λ (Sp Ω)) (BaseChangedPushNearby Λ γ' γ),
      ν.comp (DerivedArrowOver.cartesianArrow γ.c₁ (γ'.PP Λ)) (((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₁) 0 =
      ((DerivedArrowOver.u (x' ≫ γ'.e)).comp (γ'.C.φΨ Λ) ((x' ≫ γ'.e) ≫ γ'.C.g) 0).comp (derivedPushArrow γ'.c₂ (γ'.C.Ψ Λ))
        (((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₁) 0 (w_pair γ' γ x' x h) :=
  ((DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ (γ'.PP Λ)).bij _ _ rfl 0 0 (add_zero 0) _).2 _
variable (Λ) in
def nuP (x' : Sp Ω ⟶ γ'.E) (x : Sp Ω ⟶ γ.E) (h : x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁) :
    DerivedArrowOver ((x ≫ γ.e) ≫ γ.C.g) 0 (done Λ (Sp Ω)) (BaseChangedPushNearby Λ γ' γ) := (ex_nu γ' γ x' x h).choose
theorem left_pt (hC' : (γ'.C.Ψ Λ).IsGE 0) (hφ' : (γ'.C.φΨ Λ).IsPush) (hA' : (A'.φΨ Λ).IsPush)
    (hM : (γ.C.φΨ Λ).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (γ.C.g ≫ γ.c₁) 0 = (DerivedArrowOver.u γ.d₁).comp (A'.φΨ Λ) (γ.C.g ≫ γ.c₁) 0 γ.w₁)
    (x : Sp Ω ⟶ γ.E) [Fintype {x' : Sp Ω ⟶ γ'.E // x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁}] :
    ((DerivedArrowOver.u (x ≫ γ.e)).comp (γ.C.φΨ Λ) ((x ≫ γ.e) ≫ γ.C.g) 0).comp (nearbyToBaseChangedPush γ' γ) ((x ≫ γ.e) ≫ γ.C.g) 0 =
      ∑ x' : {x' : Sp Ω ⟶ γ'.E // x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁},
        (γ'.w (x'.1 (closedPoint Ω)) : Λ) • nuP Λ γ' γ x'.1 x x'.2 := by
  refine ((DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ (γ'.PP Λ)).bij _ (((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₁) rfl 0 0 (add_zero 0) _).1 ?_
  simp only
  have e : ((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₁ = (x ≫ γ.e ≫ γ.d₁) ≫ A'.g := by simp only [Category.assoc, γ.w₁]
  have key : ∀ (w : Sp Ω ⟶ A'.M) (hw : w = (x ≫ γ.e ≫ γ.d₁) ≫ A'.g),
      ((DerivedArrowOver.u (x ≫ γ.e ≫ γ.d₁)).comp (A'.φΨ Λ) w 0 hw.symm).comp (γ'.tr Λ) w 0 =
      ∑ x' : {x' : Sp Ω ⟶ γ'.E // x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁}, (γ'.w (x'.1 (closedPoint Ω)) : Λ) •
        ((DerivedArrowOver.u (x'.1 ≫ γ'.e)).comp (γ'.C.φΨ Λ) ((x'.1 ≫ γ'.e) ≫ γ'.C.g) 0).comp (derivedPushArrow γ'.c₂ (γ'.C.Ψ Λ)) w 0
          ((pt_w γ' x'.1 x'.2).trans hw.symm) := by
    rintro _ rfl
    rw [asc _ (A'.φΨ Λ) (γ'.tr Λ) A'.g rfl (Category.comp_id _) (Category.comp_id _)]
    exact tr_pt γ' hC' hφ' hA' _
  rw [asc _ (nearbyToBaseChangedPush γ' γ) _ γ.c₁ (Category.comp_id _) (Category.id_comp _) rfl, nearbyToBaseChangedPush_spec,
    ← asc _ (psi Λ γ.c₁ γ.d₁ γ.w₁) (γ'.tr Λ) γ.c₁ rfl (Category.comp_id _) (Category.comp_id _),
    asc (DerivedArrowOver.u _) (γ.C.φΨ Λ) _ (γ.C.g ≫ γ.c₁) rfl rfl rfl, hM,
    ← asc (DerivedArrowOver.u (x ≫ γ.e)) (DerivedArrowOver.u γ.d₁) (A'.φΨ Λ) (γ.C.g ≫ γ.c₁) (Category.assoc _ _ _) γ.w₁ e.symm, CompositePresentationTrace.u_comp, key _ e,
    derivedArrow_sum_comp]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [DerivedArrowOver.smul_comp]
  exact congrArg _ (ex_nu γ' γ x'.1 x x'.2).choose_spec.symm
variable (δ : WeightedCorrespondence A'' A) (ε : δ.E ≅ PresentationFibreProduct γ' γ)
theorem presentationToFibreProduct_snd : (ε.hom ≫ pullback.snd _ _ ≫ γ.e) ≫ γ.C.g = presentationToFibreProduct γ' γ δ ε ≫ pullback.snd γ'.c₂ γ.c₁ := by
  simp only [presentationToFibreProduct, presentationToModelFibreProduct, Category.assoc, pullback.lift_snd]
theorem right_pt (κ : DerivedArrowOver (presentationToFibreProduct γ' γ δ ε) 0 (done Λ δ.E) (PullbackNearbyFibreProduct Λ γ' γ)) (hκ : IsKap Λ γ' γ δ ε κ) (z : Sp Ω ⟶ δ.E)
    (x' : Sp Ω ⟶ γ'.E) (x : Sp Ω ⟶ γ.E) (h : x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁)
    (h' : z ≫ ε.hom ≫ pullback.fst _ _ = x')
    (hh : (z ≫ presentationToFibreProduct γ' γ δ ε) ≫ pullback.snd γ'.c₂ γ.c₁ = (x ≫ γ.e) ≫ γ.C.g) :
    ((DerivedArrowOver.u z).comp κ (z ≫ presentationToFibreProduct γ' γ δ ε) 0).comp (φBc γ' γ) ((x ≫ γ.e) ≫ γ.C.g) 0 hh = nuP Λ γ' γ x' x h := by
  refine ((DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ (γ'.PP Λ)).bij _ (((x ≫ γ.e) ≫ γ.C.g) ≫ γ.c₁) rfl 0 0 (add_zero 0) _).1 ?_
  simp only
  have e₁ : z ≫ presentationToFibreProduct γ' γ δ ε ≫ pullback.fst γ'.c₂ γ.c₁ = (x' ≫ γ'.e) ≫ γ'.C.g := by
    rw [← kk_fst, ← h']; simp only [Category.assoc]
  have e₂ : z ≫ ε.hom ≫ pullback.fst _ _ ≫ γ'.e = x' ≫ γ'.e := by rw [← h']; simp only [Category.assoc]
  rw [asc _ (φBc γ' γ) _ (pullback.fst γ'.c₂ γ.c₁ ≫ γ'.c₂) hh pullback.condition.symm rfl, (baseChangeArrow_isBaseChange γ' γ).w,
    ← asc _ (DerivedArrowOver.cartesianArrow (pullback.fst γ'.c₂ γ.c₁) (γ'.C.Ψ Λ)) (derivedPushArrow γ'.c₂ _) _ ((Category.assoc _ _ _).trans e₁) rfl
      (w_pair γ' γ x' x h),
    asc (DerivedArrowOver.u z) κ _ (presentationToFibreProduct γ' γ δ ε ≫ pullback.fst γ'.c₂ γ.c₁) rfl rfl ((Category.assoc _ _ _).trans e₁), hκ,
    ← asc (DerivedArrowOver.u z) (DerivedArrowOver.u _) (γ'.C.φΨ Λ) _ e₂ (kk_fst γ' γ δ ε) rfl, CompositePresentationTrace.u_comp]
  exact (ex_nu γ' γ x' x h).choose_spec.symm
end PairWeightRightPoint
open PairWeightRightPoint
theorem trGenX (a : ModelBasicProperties Λ l) (g : GcPt l) : TrGenX Λ l := by
  classical
  intro O K _ _ _ _ _ hl hL A'' A' A γ' γ hp' hp hC' hC δ ε hd1 hd2 hw κ hκ τE hτ η hη
  obtain ⟨h₁, h₂, -⟩ := a O K hl hL
  have := (g O K hl hL _ _ γ').2.1
  have := (g O K hl hL _ _ γ).2.1
  refine ext_xi γ' γ ((h₂ _ _ _ _ γ'.w₂).2 γ'.o₂).1 ((h₂ _ _ _ _ γ.w₂).2 γ.o₂).1 hC' (h₁ _).2.2.2.1
    (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).hφ _ _ fun Ω _ _ y => ?_
  have := finite_geometric_fiber_of_isFinite (γ.e ≫ γ.d₂) y
  have := Fintype.ofFinite {x : Sp Ω ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y}
  have hf : ∀ x : Sp Ω ⟶ γ.E, Fintype {x' : Sp Ω ⟶ γ'.E // x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁} := fun x =>
    have := finite_geometric_fiber_of_isFinite (γ'.e ≫ γ'.d₂) (x ≫ γ.e ≫ γ.d₁); Fintype.ofFinite _
  have := finite_geometric_fiber_of_isFinite (δ.e ≫ δ.d₂) y
  have := Fintype.ofFinite {z : Sp Ω ⟶ δ.E // z ≫ δ.e ≫ δ.d₂ = y}
  let σ := Σ x : {x : Sp Ω ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y}, {x' : Sp Ω ⟶ γ'.E // x' ≫ γ'.e ≫ γ'.d₂ = x.1 ≫ γ.e ≫ γ.d₁}
  let F : σ → DerivedArrowOver (y ≫ A.g) 0 (done Λ (Sp Ω)) (chosenDerivedPush γ.c₂ (BaseChangedPushNearby Λ γ' γ)) := fun p =>
    ((γ'.w (p.2.1 (closedPoint Ω)) * γ.w (p.1.1 (closedPoint Ω)) : ℤ) : Λ) •
      (nuP Λ γ' γ p.2.1 p.1.1 p.2.2).comp (derivedPushArrow γ.c₂ (BaseChangedPushNearby Λ γ' γ)) (y ≫ A.g) 0 (pt_w γ p.1.1 p.1.2)
  have L : (DerivedArrowOver.u y).comp ((A.φΨ Λ).comp ((γ.tr Λ).comp (pushedBaseChangeArrow γ' γ hC) (𝟙 _) 0) A.g 0) (y ≫ A.g) 0 = ∑ p, F p := by
    rw [← asc (A.φΨ Λ) (γ.tr Λ) _ (𝟙 _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      ← asc (DerivedArrowOver.u y) _ (pushedBaseChangeArrow γ' γ hC) A.g rfl (Category.comp_id _) (Category.comp_id _),
      tr_pt γ hC (h₁ _).2.2.2.1 (h₁ _).2.2.2.1 y, derivedArrow_sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [DerivedArrowOver.smul_comp, asc _ (derivedPushArrow γ.c₂ _) (pushedBaseChangeArrow γ' γ hC) γ.c₂ (pt_w γ x.1 x.2) (Category.comp_id _) (Category.comp_id _),
      t₂B_spec, ← asc _ (nearbyToBaseChangedPush γ' γ) _ γ.c₂ (Category.comp_id _) (Category.id_comp _) (pt_w γ x.1 x.2),
      left_pt γ' γ hC' (h₁ _).2.2.2.1 (h₁ _).2.2.2.1 (h₂ _ _ _ _ γ.w₁).1 x.1, derivedArrow_sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [DerivedArrowOver.smul_comp, smul_smul, mul_comm, ← Int.cast_mul]
  let e : {z : Sp Ω ⟶ δ.E // z ≫ δ.e ≫ δ.d₂ = y} → σ := fun z =>
    ⟨⟨z.1 ≫ ε.hom ≫ pullback.snd _ _, by
        refine Eq.trans ?_ ((congrArg (z.1 ≫ ·) hd2).symm.trans z.2)
        simp only [Category.assoc]⟩,
      ⟨z.1 ≫ ε.hom ≫ pullback.fst _ _, by simp only [Category.assoc, pullback.condition]⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun z z' h => Subtype.ext ?_, ?_⟩
    · rw [← cancel_mono ε.hom]
      refine pullback.hom_ext ?_ ?_
      · simpa only [Category.assoc] using congrArg (fun p : σ => p.2.1) h
      · simpa only [Category.assoc] using congrArg (fun p : σ => p.1.1) h
    · rintro ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩
      obtain ⟨t, rfl, rfl⟩ : ∃ t : Sp Ω ⟶ δ.E, t ≫ ε.hom ≫ pullback.snd _ _ = x ∧ t ≫ ε.hom ≫ pullback.fst _ _ = x' :=
        ⟨pullback.lift x' x hx' ≫ ε.inv, by rw [Category.assoc, ε.inv_hom_id_assoc, pullback.lift_snd],
          by rw [Category.assoc, ε.inv_hom_id_assoc, pullback.lift_fst]⟩
      exact ⟨⟨t, by rw [hd2, ← hx]; simp only [Category.assoc]⟩, rfl⟩
  refine L.trans (Eq.symm ?_)
  refine (asc (DerivedArrowOver.u y) τE η A.g (Category.comp_id _) (Category.id_comp _) rfl).symm.trans ?_
  rw [pt_fib (pt_of_isTr (derivedPushArrow_push _ (bounded_single₂ _)) hτ) y, derivedArrow_sum_comp]
  refine Fintype.sum_bijective e he _ F fun z => ?_
  have hh : (z.1 ≫ presentationToFibreProduct γ' γ δ ε) ≫ pullback.snd γ'.c₂ γ.c₁ = ((e z).1.1 ≫ γ.e) ≫ γ.C.g := by
    rw [Category.assoc, ← presentationToFibreProduct_snd]; simp only [e, Category.assoc]
  have ha : (z.1 ≫ presentationToFibreProduct γ' γ δ ε) ≫ aTwo γ' γ = y ≫ A.g := by
    rw [← Category.assoc, hh]; exact pt_w γ _ (e z).1.2
  have hwz : δ.w (z.1 (closedPoint Ω)) = γ'.w ((e z).2.1 (closedPoint Ω)) * γ.w ((e z).1.1 (closedPoint Ω)) := by
    rw [hw]; rfl
  refine (asc (DerivedArrowOver.u z.1) _ η _ z.2 (presentationToFibreProduct_compositeZigzag_second_leg γ' γ hp' hp hC' hC δ ε hd2).symm rfl).trans ?_
  rw [hη]
  refine (asc (DerivedArrowOver.u z.1) _ _ _ rfl rfl ha).symm.trans ?_
  rw [← asc (DerivedArrowOver.u z.1) (δ.weightClass Λ) κ _ (Category.comp_id _) (Category.id_comp _) rfl, unit_comp_weightClass, DerivedArrowOver.smul_comp, hwz]
  refine (DerivedArrowOver.smul_comp _ _ _ _ _).trans (congrArg _ ?_)
  refine (asc _ (φBc γ' γ) (derivedPushArrow γ.c₂ _) (aTwo γ' γ) hh rfl (pt_w γ _ (e z).1.2)).symm.trans ?_
  rw [right_pt γ' γ δ ε κ hκ z.1 _ _ (e z).2.2 rfl hh]
theorem opComp (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (i : ImgEx l) (g : GcPt l) (d : OpDef Λ l) (o : OperatorZigzag Λ l) : OpComp Λ l :=
  opComp_of_tr p a i g d o (trGenX a g)
end NearbyCycles
end
end
