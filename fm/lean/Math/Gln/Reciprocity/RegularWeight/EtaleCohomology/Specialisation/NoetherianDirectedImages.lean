import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.Limits
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Fiber
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FiniteSchemes
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.TraceMap
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
section
open CategoryTheory Limits
noncomputable section
namespace NearbyCycles
namespace NoetherianDirectedImages
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem epi_of_top {A F : C} (f : A ⟶ F) (h : imageSubobject f = ⊤) : Epi f := by
  have : IsIso (imageSubobject f).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 h
  rw [← imageSubobject_arrow_comp f]
  infer_instance

theorem core {I : Type} [Category I] [IsCofiltered I] {F : C} [IsNoetherianObject F]
    (A : I → C) (u : ∀ j, A j ⟶ F)
    (dir : ∀ {j k : I} (_ : j ⟶ k), imageSubobject (u k) ≤ imageSubobject (u j))
    (cov : ∀ Q : Subobject F, (∀ j, imageSubobject (u j) ≤ Q) → Q = ⊤) :
    ∃ i, ∀ j (_ : j ⟶ i), Epi (u j) := by
  obtain ⟨M, ⟨i, rfl⟩, hM⟩ := (wellFounded_gt (α := Subobject F)).has_min
    (Set.range fun j => imageSubobject (u j)) ⟨_, ⟨(IsCofiltered.nonempty (C := I)).some, rfl⟩⟩
  have key : ∀ j, imageSubobject (u j) ≤ imageSubobject (u i) := by
    intro j
    have h1 := dir (IsCofiltered.minToLeft i j)
    have h2 := dir (IsCofiltered.minToRight i j)
    have e : imageSubobject (u (IsCofiltered.min i j)) = imageSubobject (u i) := by
      by_contra hne
      exact hM _ ⟨_, rfl⟩ (lt_of_le_of_ne h1 (Ne.symm hne))
    exact h2.trans e.le
  have htop := cov _ key
  exact ⟨i, fun j a => epi_of_top _ (top_le_iff.1 (htop ▸ dir a))⟩

theorem core_fin {I : Type} [Category I] [IsCofiltered I] (s : Finset ℤ) (Q : ℤ → I → Prop)
    (hQ : ∀ m ∈ s, ∃ i, ∀ j (_ : j ⟶ i), Q m j) :
    ∃ i, ∀ j (_ : j ⟶ i), ∀ m ∈ s, Q m j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(IsCofiltered.nonempty (C := I)).some, fun _ _ m hm => absurd hm (by simp)⟩
  | insert m s hm ih =>
    obtain ⟨i₁, h₁⟩ := ih fun m' hm' => hQ m' (Finset.mem_insert_of_mem hm')
    obtain ⟨i₂, h₂⟩ := hQ m (Finset.mem_insert_self _ _)
    refine ⟨IsCofiltered.min i₁ i₂, fun j a m' hm' => ?_⟩
    rcases Finset.mem_insert.1 hm' with rfl | hm'
    · exact h₂ j (a ≫ IsCofiltered.minToRight _ _)
    · exact h₁ j (a ≫ IsCofiltered.minToLeft _ _) m' hm'

end NoetherianDirectedImages
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ClosedPointFiniteFibre

theorem rat_of_closed {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (s : X ⟶ Sp k) [LocallyOfFiniteType s]
    {x : X} (hx : IsClosed {x}) : ∃ v : Sp k ⟶ X, v ≫ s = 𝟙 _ ∧ v (closedPoint k) = x := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  have : LocallyOfFiniteType (X.fromSpecResidueField x) := isClosed_singleton_iff_locallyOfFiniteType.1 hx
  have : IsFinite (X.fromSpecResidueField x ≫ s) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ s)
  have hfin : φ.hom.Finite := by rw [← IsFinite.SpecMap_iff, hφ]; infer_instance
  have hb := IsAlgClosed.ringHom_bijective_of_isIntegral φ.hom (RingHom.IsIntegral.of_finite hfin)
  let e := RingEquiv.ofBijective φ.hom hb
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ X.fromSpecResidueField x, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext z
    exact e.symm_apply_apply z
  · exact Scheme.fromSpecResidueField_apply x _

theorem desc_id_surj (k : Type) [Field k] :
    Function.Surjective (Scheme.descResidueField (Scheme.stalkClosedPointTo (𝟙 (Sp k)))).hom := by
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k (Sp k) (𝟙 _)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((Sp k).fromSpecResidueField ((𝟙 (Sp k) : Sp k ⟶ Sp k) (closedPoint k)))
  rw [← hφ, ← Spec.map_comp] at h
  have h' := Spec.map_injective (h.trans (Spec.map_id _).symm)
  intro z
  refine ⟨φ.hom z, ?_⟩
  exact congrArg (fun f => f.hom z) h'

theorem res_iso {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (s : X ⟶ Sp k) [LocallyOfFiniteType s]
    {x : X} (hx : IsClosed {x}) : IsIso (X.fromSpecResidueField x ≫ s) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  have : LocallyOfFiniteType (X.fromSpecResidueField x) := isClosed_singleton_iff_locallyOfFiniteType.1 hx
  have : IsFinite (X.fromSpecResidueField x ≫ s) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ s)
  have hfin : φ.hom.Finite := by rw [← IsFinite.SpecMap_iff, hφ]; infer_instance
  have hb := IsAlgClosed.ringHom_bijective_of_isIntegral φ.hom (RingHom.IsIntegral.of_finite hfin)
  rw [← hφ]
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
  infer_instance

theorem canon {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (s : X ⟶ Sp k) [LocallyOfFiniteType s]
    (y : X) (hy : IsClosed {y}) (v : Sp k ⟶ X) (hv : v ≫ s = 𝟙 _) (hpt : v (closedPoint k) = y) :
    haveI := res_iso s hy; v = inv (X.fromSpecResidueField y ≫ s) ≫ X.fromSpecResidueField y := by
  subst hpt
  have := res_iso s hy
  have e1 := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X v
  set a := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo v))
  have ha : a = inv (X.fromSpecResidueField (v (closedPoint k)) ≫ s) := by
    apply IsIso.eq_inv_of_inv_hom_id
    rw [← Category.assoc, e1, hv]
  conv_lhs => rw [← e1]
  rw [ha]

theorem rat_eq {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (s : X ⟶ Sp k) [LocallyOfFiniteType s]
    {v v' : Sp k ⟶ X} (hv : v ≫ s = 𝟙 _) (hv' : v' ≫ s = 𝟙 _) (h : v (closedPoint k) = v' (closedPoint k))
    (hc : IsClosed {v (closedPoint k)}) : v = v' := by
  rw [canon s _ hc v hv rfl, canon s _ hc v' hv' h.symm]

theorem fib_sub {k : Type} [Field k] [IsAlgClosed k] {V Y' : SmallScheme₂} (c : V ⟶ Y') (sV : V ⟶ Sp k)
    [LocallyOfFiniteType sV] (sY : Y' ⟶ Sp k) [LocallyOfFiniteType sY] (hcs : c ≫ sY = sV)
    (h1 : ∀ y : Sp k ⟶ Y', y ≫ sY = 𝟙 _ → ∃! v : Sp k ⟶ V, v ≫ c = y) (y : Y') (hy : IsClosed {y}) :
    (c ⁻¹' {y}).Subsingleton := by
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace sV
  obtain ⟨yr, hyr, hyrp⟩ := rat_of_closed sY hy
  obtain ⟨v₀, -, hu⟩ := h1 yr hyr
  have hcl : ∀ x, c x = y → IsClosed ({x} : Set V) → x = v₀ (closedPoint k) := by
    intro x hx hxc
    obtain ⟨v', hv', hv'p⟩ := rat_of_closed sV hxc
    have hpt : (v' ≫ c) (closedPoint k) = y := by
      show c (v' (closedPoint k)) = y
      rw [hv'p, hx]
    have e : v' ≫ c = yr :=
      rat_eq sY (by rw [Category.assoc, hcs, hv']) hyr (hpt.trans hyrp.symm) (by rw [hpt]; exact hy)
    rw [← hv'p, hu v' e]
  have hall : ∀ x, c x = y → x = v₀ (closedPoint k) := by
    intro x hx
    have hZ : closure ({x} : Set V) ⊆ c ⁻¹' {y} :=
      closure_minimal (by simpa using hx) (hy.preimage c.continuous)
    have hsub : closure ({x} : Set V) ∩ closedPoints V ⊆ {v₀ (closedPoint k)} := by
      rintro x' ⟨hx'Z, hx'c⟩
      exact hcl x' (hZ hx'Z) hx'c
    obtain ⟨x', hx'Z, hx'c⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set V)) ⟨x, subset_closure (Set.mem_singleton x)⟩
      isClosed_closure.isLocallyClosed
    have h₁ : x ⤳ v₀ (closedPoint k) := by
      rw [specializes_iff_mem_closure, ← hcl x' (hZ hx'Z) hx'c]; exact hx'Z
    have h₂ : v₀ (closedPoint k) ⤳ x := by
      rw [specializes_iff_mem_closure]
      have : x ∈ closure (closure ({x} : Set V) ∩ closedPoints V) := by
        rw [closure_inter_closedPoints isClosed_closure]; exact subset_closure rfl
      exact closure_mono hsub this
    exact (h₁.antisymm h₂).eq
  intro a ha b hb
  rw [hall a ha, hall b hb]

set_option backward.isDefEq.respectTransparency false in
theorem c_finite {k : Type} [Field k] [IsAlgClosed k] {V Y' : SmallScheme₂} (c : V ⟶ Y') [IsProper c] (sV : V ⟶ Sp k)
    [LocallyOfFiniteType sV] (sY : Y' ⟶ Sp k) [LocallyOfFiniteType sY] (hcs : c ≫ sY = sV)
    (h1 : ∀ y : Sp k ⟶ Y', y ≫ sY = 𝟙 _ → ∃! v : Sp k ⟶ V, v ≫ c = y) : IsFinite c := by
  have : JacobsonSpace Y' := LocallyOfFiniteType.jacobsonSpace sY
  have H : ∀ y : {y : Y' // IsClosed ({y} : Set Y')}, ∃ W : Y'.Opens, y.1 ∈ W ∧ IsFinite (c ∣_ W) :=
    fun y => exists_isFinite_morphismRestrict_of_finite_preimage_singleton c y.1
      (fib_sub c sV sY hcs h1 y.1 y.2).finite
  choose W hW hWf using H
  have hcov : iSup W = ⊤ := by
    by_contra hne
    have hS : ((iSup W : Y'.Opens) : Set Y')ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      intro h
      exact hne (SetLike.coe_injective (h.trans TopologicalSpace.Opens.coe_top.symm))
    obtain ⟨y, hyS, hyc⟩ := nonempty_inter_closedPoints hS (iSup W).isOpen.isClosed_compl.isLocallyClosed
    exact hyS (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hyc⟩, hW _⟩)
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsFinite) W hcov hWf

end ClosedPointFiniteFibre
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianFactorisationBijective
variable {Λ : Type} [CommRing Λ]

theorem exists_cartesian_factorisation₂ {X Y : SmallScheme₂} {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} {β : DerivedArrowOver f 0 K' L}
    (ha : α.IsCartesianOfDegree) (hb : β.IsCartesianOfDegree) : ∃ γ : DerivedArrowOver (𝟙 X) 0 K K', γ.IsCartesianOfDegree ∧ γ.comp β f 0 = α := by
  obtain ⟨γ, hγ⟩ := (hb.bij (𝟙 X) f (by simp) 0 0 (by simp) K).2 α
  have h' : γ.comp β f 0 = α := hγ
  exact ⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := f) (k := 0) (by simp) (by simp) (by rw [h']; exact ha) hb, h'⟩

theorem u_bij {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (c : X ⟶ Sp k) [IsFinite c] (s : Sp k ⟶ X)
    (hs : s ≫ c = 𝟙 _) (hu : ∀ t : Sp k ⟶ X, t ≫ c = 𝟙 _ → t = s) (n : ℤ) :
    Function.Bijective fun z : EtaleHypercohomology (done Λ (Sp k)) n => (DerivedArrowOver.u c).act z n := by
  obtain ⟨-, hb⟩ := HH_finite_scheme_bijective_points c (done Λ X) n
  let S := {x : Sp k ⟶ X // x ≫ c = 𝟙 _}
  letI : Unique S := ⟨⟨⟨s, hs⟩⟩, fun x => Subtype.ext (hu x.1 x.2)⟩
  have hr : Function.Bijective fun z : EtaleHypercohomology (done Λ X) n => (DerivedArrowOver.cartesianArrow s (done Λ X)).act z n := by
    have e := (Equiv.piUnique fun x : S => EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj (done Λ X)) n).bijective.comp hb
    have h : (fun z : EtaleHypercohomology (done Λ X) n => (DerivedArrowOver.cartesianArrow s (done Λ X)).act z n) =
        (Equiv.piUnique fun x : S => EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj (done Λ X)) n) ∘
          (fun (z : EtaleHypercohomology (done Λ X) n) (x : S) => (DerivedArrowOver.cartesianArrow x.1 (done Λ X)).act z n) := rfl
    rw [h]; exact e
  refine (Function.Bijective.of_comp_iff' hr _).1 ?_
  have hcart : ((DerivedArrowOver.cartesianArrow s (done Λ X)).comp (DerivedArrowOver.u c) (s ≫ c) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _
  have hac := ((DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 hcart) n n (zero_add n)
  convert hac using 1
  funext z
  exact act_act_degree_zero _ _ _ rfl

theorem u_push {k : Type} [Field k] [IsAlgClosed k] {V Y' : SmallScheme₂} (c : V ⟶ Y') [IsFinite c]
    (sY : Y' ⟶ Sp k) [LocallyOfFiniteType sY]
    (h1 : ∀ y : Sp k ⟶ Y', y ≫ sY = 𝟙 _ → ∃! v : Sp k ⟶ V, v ≫ c = y) : (DerivedArrowOver.u (Λ := Λ) c).IsPush := by
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral c (done Λ V)
  obtain ⟨θ, hθ⟩ := (hφ 0 0 (add_zero 0) (done Λ Y')).2 (DerivedArrowOver.u c)
  have hθ' : φ.comp θ c 0 = DerivedArrowOver.u c := hθ
  suffices hθc : θ.IsCartesianOfDegree by
    rw [← hθ']; exact hφ.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree θ).2 hθc) (by simp) (by simp)
  refine DerivedArrowOver.isCartesianOfDegree_of_closed sY θ fun y hy => ?_
  obtain ⟨X1, g1, c1, _, P1, φ1, χ1, hBC, hφ1⟩ := exists_finite_isBC_isPush hφ y
  obtain ⟨v, hv, hvu⟩ := h1 y hy
  have sq := hBC.sq
  let s : Sp k ⟶ X1 := sq.lift v (𝟙 _) (by rw [hv, Category.id_comp])
  have hs : s ≫ c1 = 𝟙 _ := sq.lift_snd _ _ _
  have hu : ∀ t : Sp k ⟶ X1, t ≫ c1 = 𝟙 _ → t = s := by
    intro t ht
    have h2 : t ≫ g1 = v := hvu _ (by show (t ≫ g1) ≫ c = y; rw [Category.assoc, sq.w, ← Category.assoc, ht, Category.id_comp])
    exact sq.hom_ext (by rw [h2, sq.lift_fst]) (by rw [ht, hs])
  obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := y) _).bij (𝟙 _) y (by simp) 0 0 (by simp) P1).2 (χ1.comp θ y 0)
  have hε' : ε.comp (DerivedArrowOver.u y) y 0 = χ1.comp θ y 0 := hε
  have hφε : φ1.comp ε c1 0 = DerivedArrowOver.u c1 := by
    apply ((DerivedArrowOver.cst_isCartesianOfDegree (f := y) _).bij c1 (c1 ≫ y) rfl 0 0 (by simp) (done Λ X1)).1
    show (φ1.comp ε c1 0).comp (DerivedArrowOver.u y) (c1 ≫ y) 0 = (DerivedArrowOver.u c1).comp (DerivedArrowOver.u y) (c1 ≫ y) 0
    rw [derivedArrow_comp_assoc_degree_zero φ1 ε (DerivedArrowOver.u y) (Category.comp_id c1) (Category.id_comp y) rfl, hε',
      ← derivedArrow_comp_assoc_degree_zero φ1 χ1 θ sq.w.symm (Category.comp_id y) (by rw [Category.comp_id, sq.w]), hBC.w,
      derivedArrow_comp_assoc_degree_zero (DerivedArrowOver.u g1) φ θ rfl (Category.comp_id c) (by rw [Category.comp_id, sq.w]), hθ',
      DerivedArrowOver.cst_comp _ sq.w, DerivedArrowOver.cst_comp]
  have hεc : ε.IsCartesianOfDegree := by
    refine (DerivedArrowOver.isCartesianOfDegree_iff_acyc ε).2 fun n k' h => ?_
    obtain rfl : n = k' := by omega
    refine (Function.Bijective.of_comp_iff' (hφ1.acyc n n (zero_add n)) _).1 ?_
    have e : ((fun z => φ1.act z n) ∘ fun z : EtaleHypercohomology (done Λ (Sp k)) n => ε.act z n) =
        fun z => (DerivedArrowOver.u c1).act z n := by
      funext z; rw [← hφε]; exact act_act_degree_zero _ _ _ rfl
    rw [e]
    exact u_bij c1 s hs hu n
  have hχθ : (χ1.comp θ y 0).IsCartesianOfDegree := by rw [← hε']; exact hεc.comp (DerivedArrowOver.cst_isCartesianOfDegree _) (by simp) (by simp)
  obtain ⟨γ, hγ, hγe⟩ := exists_cartesian_factorisation₂ (DerivedArrowOver.cart_isCartesianOfDegree y P) hBC.c₂
  rw [← hγe, derivedArrow_comp_assoc_degree_zero γ χ1 θ (Category.id_comp y) (Category.comp_id y) (Category.comp_id y).symm]
  exact hγ.comp hχθ (by simp) (by simp)

end CartesianFactorisationBijective
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace InvariantTorsionFunctions
variable {Δ : Type} [Group Δ] {Λ : Type} [CommRing Λ]
def IsInvariantTorsionFunction (p : ℕ) (H : Subgroup Δ) (f : Δ → Λ) : Prop := p • f = 0 ∧ ∀ h ∈ H, ∀ γ, f (h * γ) = f γ
def Dzf (z : Δ) (f : Δ → Λ) : Δ → Λ := fun γ => f (z * γ) - f γ
theorem translationDifference_nsmul (z : Δ) (n : ℕ) (f : Δ → Λ) : Dzf z (n • f) = n • Dzf z f := by
  funext γ; simp [Dzf, smul_sub]
theorem isInvariantTorsionFunction_Dzf {p : ℕ} {H : Subgroup Δ} {z : Δ} (hz : z ∈ Subgroup.normalizer (H : Set Δ)) {f : Δ → Λ} (hf : IsInvariantTorsionFunction p H f) :
    IsInvariantTorsionFunction p H (Dzf z f) := by
  refine ⟨by rw [← translationDifference_nsmul, hf.1]; funext γ; simp [Dzf], fun h hh γ => ?_⟩
  have h1 : z * h * z⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.1 hz h).1 hh
  have := hf.2 _ h1 (z * γ)
  simp only [Dzf]
  rw [hf.2 h hh γ, ← this]
  congr 1; group
def leftTranslationStabilizer (f : Δ → Λ) : Subgroup Δ where
  carrier := {g | ∀ γ, f (g * γ) = f γ}
  mul_mem' {a b} ha hb γ := by simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, ha, hb]
  one_mem' γ := by simp
  inv_mem' {a} ha γ := by simp only [Set.mem_ofPred_eq] at *; rw [← ha (a⁻¹ * γ), mul_inv_cancel_left]
theorem isInvariantTorsionFunction_sup_zpowers_iff {p : ℕ} {H : Subgroup Δ} {z : Δ} {f : Δ → Λ} :
    IsInvariantTorsionFunction p (H ⊔ Subgroup.zpowers z) f ↔ IsInvariantTorsionFunction p H f ∧ Dzf z f = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun g hg => h.2 g (Subgroup.mem_sup_left hg)⟩, funext fun γ => ?_⟩
    simp [Dzf, h.2 z (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))]
  · rintro ⟨h, hd⟩
    refine ⟨h.1, fun g hg => ?_⟩
    have hS : H ⊔ Subgroup.zpowers z ≤ leftTranslationStabilizer f := sup_le (fun g hg => h.2 g hg)
      ((Subgroup.zpowers_le (H := leftTranslationStabilizer f)).2 fun γ => by
        have := congrFun hd γ; simp only [Dzf, Pi.zero_apply] at this; exact sub_eq_zero.1 this)
    exact hS hg
theorem exists_z {p : ℕ} [Fact p.Prime] [Finite Δ] (hΔ : IsPGroup p Δ) {H : Subgroup Δ} (hH : H ≠ ⊤) :
    ∃ z ∈ Subgroup.normalizer (H : Set Δ), z ∉ H ∧ z ^ p ∈ H := by
  have := hΔ.isNilpotent
  obtain ⟨w, hwN, hwH⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.2 hH))
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hΔ
  have hex : ∃ m, w ^ (p ^ m) ∈ H := ⟨n, by rw [← hn, pow_card_eq_one']; exact H.one_mem⟩
  classical
  let m := Nat.find hex
  have hm : w ^ (p ^ m) ∈ H := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun h => hwH (by have := hm; rwa [h, pow_zero, pow_one] at this)
  refine ⟨w ^ (p ^ (m - 1)), Subgroup.pow_mem _ hwN _, Nat.find_min hex (by omega), ?_⟩
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  exact hm
end InvariantTorsionFunctions
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace TranslationPadicLift
open InvariantTorsionFunctions
variable {Δ : Type} [Group Δ] {Λ : Type} [CommRing Λ]
def leftTranslationEnd (z : Δ) : Module.End Λ (Δ → Λ) where
  toFun f γ := f (z * γ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem leftTranslationEnd_pow_apply (z : Δ) (m : ℕ) (f : Δ → Λ) (γ : Δ) : (((leftTranslationEnd z : Module.End Λ (Δ → Λ)) ^ m) f) γ = f (z ^ m * γ) := by
  induction m generalizing f γ with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [leftTranslationEnd, LinearMap.coe_mk, AddHom.coe_mk]; rw [pow_succ', mul_assoc]
theorem translationDifference_iterate (z : Δ) (m : ℕ) (f : Δ → Λ) : (Dzf z)^[m] f = ((leftTranslationEnd z - 1 : Module.End Λ (Δ → Λ)) ^ m) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
    funext γ; simp [Dzf, leftTranslationEnd]
theorem translationDifference_iterate_prime_eq_zero {p : ℕ} [hp : Fact p.Prime] {H : Subgroup Δ} {z : Δ} (hzp : z ^ p ∈ H) {f : Δ → Λ}
    (hf : IsInvariantTorsionFunction p H f) : (Dzf z)^[p] f = 0 := by
  have hc : ∀ m ∈ Finset.range (p + 1), 0 < m → m < p → p.choose m • f = 0 := by
    intro m _ h1 h2
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (by omega) h2
    rw [hc, mul_comm, mul_smul, hf.1, smul_zero]
  let ev : Module.End Λ (Δ → Λ) →+ (Δ → Λ) :=
    { toFun := fun φ => φ f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ φ, ev φ = φ f := fun _ => rfl
  have hn : ∀ (n : ℕ) (g : Δ → Λ), ((-1 : Module.End Λ (Δ → Λ)) ^ n) g = ((-1 : Λ) ^ n) • g := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; simp
  have ht : ∀ m, ((leftTranslationEnd z : Module.End Λ (Δ → Λ)) ^ m * (-1) ^ (p - m) * (p.choose m : Module.End Λ (Δ → Λ))) f =
      ((leftTranslationEnd z : Module.End Λ (Δ → Λ)) ^ m) ((-1 : Λ) ^ (p - m) • (p.choose m • f)) := by
    intro m
    simp only [Module.End.mul_apply, Module.End.natCast_apply, hn]
  rw [translationDifference_iterate, sub_eq_add_neg, (Commute.neg_one_right (leftTranslationEnd z : Module.End Λ (Δ → Λ))).add_pow p, ← hev, map_sum,
    Finset.sum_range_succ, Finset.sum_eq_single 0]
  · rw [hev, hev, ht, ht]
    simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, Nat.sub_self, pow_zero, Nat.sub_zero,
      Module.End.one_apply]
    funext γ
    rw [Pi.add_apply, leftTranslationEnd_pow_apply, hf.2 _ hzp]
    simp only [Pi.zero_apply]
    rcases hp.out.eq_two_or_odd' with h2 | ho
    · subst h2
      have := congrFun hf.1 γ
      simp only [Pi.smul_apply, Pi.zero_apply] at this
      simp only [neg_one_sq, one_smul]; rw [← two_smul ℕ]; exact this
    · rw [ho.neg_one_pow, neg_one_smul, Pi.neg_apply, neg_add_cancel]
  · intro m hm hm0
    rw [hev, ht, hc m (Finset.mem_range.2 (by simp at hm; omega)) (by omega)
      (by simpa using hm), smul_zero, map_zero]
  · intro h; exact absurd (Finset.mem_range.2 hp.out.pos) h
theorem padic_lift {p k : ℕ} [hp : Fact p.Prime] (b : ZMod (p ^ k)) (hb : p • b = 0) (j : ℕ) (hj : j < k) :
    ∃ a : ZMod (p ^ k), p ^ (j + 1) • a = 0 ∧ p ^ j • a = b := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : p ^ k ∣ p * b.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast; rw [ZMod.natCast_zmod_val]; simpa [nsmul_eq_mul] using hb
  have h2 : p ^ (k - 1) ∣ b.val := by
    have e : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos ((dvd_of_eq e.symm).trans h1)
  obtain ⟨c, hc⟩ := h2
  have hz : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  refine ⟨((p ^ (k - 1 - j) * c : ℕ) : ZMod (p ^ k)), ?_, ?_⟩
  · rw [nsmul_eq_mul]; push_cast
    rw [← mul_assoc, ← pow_add, show j + 1 + (k - 1 - j) = k by omega, hz, zero_mul]
  · rw [nsmul_eq_mul]; push_cast
    rw [← mul_assoc, ← pow_add, show j + (k - 1 - j) = k - 1 by omega, ← ZMod.natCast_zmod_val b, hc]
    push_cast; ring
def InvariantTorsionFunctionLifting : Prop := ∀ (p : ℕ) [Fact p.Prime] (Δ : Type) [Group Δ] [Finite Δ] (Λ : Type) [CommRing Λ] (H : Subgroup Δ)
  (z : Δ), z ∈ Subgroup.normalizer (H : Set Δ) → z ∉ H → z ^ p ∈ H → ∀ g : Δ → Λ, IsInvariantTorsionFunction p (H ⊔ Subgroup.zpowers z) g →
  ∀ j, 1 ≤ j → j < p → ∃ f, IsInvariantTorsionFunction p H f ∧ (Dzf z)^[j + 1] f = 0 ∧ (Dzf z)^[j] f = g
end TranslationPadicLift
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace NormaliserCyclicExtension
open InvariantTorsionFunctions TranslationPadicLift
variable {p : ℕ} [hp : Fact p.Prime] {Δ : Type} [Group Δ] {H : Subgroup Δ} {z : Δ}
theorem zpow_mem_iff (hzH : z ∉ H) (hzp : z ^ p ∈ H) (n : ℤ) : z ^ n ∈ H ↔ (p : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hd
    have hg : Int.gcd n p = 1 := by
      rcases hp.out.eq_one_or_self_of_dvd _ (Int.natAbs_dvd_natAbs.2 (Int.gcd_dvd_right n p) |>.trans
        (by simp)) with h | h
      · exact h
      · exact absurd (h ▸ Int.gcd_dvd_left n p) hd
    have e := Int.gcd_eq_gcd_ab n p
    rw [hg] at e
    apply hzH
    have : z = (z ^ n) ^ (Int.gcdA n p) * (z ^ p) ^ (Int.gcdB n p) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e, Nat.cast_one, zpow_one]
    rw [this]
    exact H.mul_mem (H.zpow_mem hn _) (H.zpow_mem hzp _)
  · rintro ⟨m, rfl⟩
    rw [zpow_mul, zpow_natCast]
    exact H.zpow_mem hzp _
def mulZpowersSubgroup (mulZpowersSubgroup : z ∈ Subgroup.normalizer (H : Set Δ)) : Subgroup Δ where
  carrier := {g | ∃ h ∈ H, ∃ i : ℤ, g = h * z ^ i}
  mul_mem' := by
    rintro _ _ ⟨h, hh, i, rfl⟩ ⟨h', hh', i', rfl⟩
    have hc : z ^ i * h' * (z ^ i)⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (H : Set Δ)).zpow_mem mulZpowersSubgroup i) h').1 hh'
    refine ⟨h * (z ^ i * h' * (z ^ i)⁻¹), H.mul_mem hh hc, i + i', ?_⟩
    rw [zpow_add]; group
  one_mem' := ⟨1, H.one_mem, 0, by simp⟩
  inv_mem' := by
    rintro _ ⟨h, hh, i, rfl⟩
    have hc : z ^ (-i) * h⁻¹ * (z ^ (-i))⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (H : Set Δ)).zpow_mem mulZpowersSubgroup (-i)) h⁻¹).1 (H.inv_mem hh)
    refine ⟨z ^ (-i) * h⁻¹ * (z ^ (-i))⁻¹, hc, -i, ?_⟩
    simp only [zpow_neg, inv_inv]; group
theorem sup_zpowers_le_mulZpowersSubgroup (hzN : z ∈ Subgroup.normalizer (H : Set Δ)) : H ⊔ Subgroup.zpowers z ≤ mulZpowersSubgroup hzN :=
  sup_le (fun h hh => ⟨h, hh, 0, by simp⟩)
    ((Subgroup.zpowers_le (H := mulZpowersSubgroup hzN)).2 ⟨1, H.one_mem, 1, by simp⟩)
end NormaliserCyclicExtension
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace CosetCoordinateExistence
open InvariantTorsionFunctions TranslationPadicLift NormaliserCyclicExtension
variable {p : ℕ} [hp : Fact p.Prime] {Δ : Type} [Group Δ] {H : Subgroup Δ} {z : Δ}
theorem exists_coord (hzN : z ∈ Subgroup.normalizer (H : Set Δ)) (hzH : z ∉ H) (hzp : z ^ p ∈ H) :
    ∃ t : Δ → ZMod p, (∀ h ∈ H, ∀ γ, t (h * γ) = t γ) ∧ ∀ γ, t (z * γ) = t γ + 1 := by
  classical
  let K := H ⊔ Subgroup.zpowers z
  let r : Δ → Δ := fun γ => (Quotient.mk (QuotientGroup.rightRel K) γ).out
  have hr : ∀ γ, γ * (r γ)⁻¹ ∈ K := fun γ => by
    have : QuotientGroup.rightRel K (r γ) γ := Quotient.exact (Quotient.out_eq _)
    exact QuotientGroup.rightRel_apply.1 this
  have hrK : ∀ k ∈ K, ∀ γ, r (k * γ) = r γ := fun k hk γ => by
    simp only [r]
    congr 1
    apply Quotient.sound
    show QuotientGroup.rightRel K (k * γ) γ
    rw [QuotientGroup.rightRel_apply]
    simpa using K.inv_mem hk
  have hdec : ∀ γ, ∃ i : ℤ, ∃ h ∈ H, γ * (r γ)⁻¹ = h * z ^ i := fun γ => by
    obtain ⟨h, hh, i, e⟩ := sup_zpowers_le_mulZpowersSubgroup hzN (hr γ)
    exact ⟨i, h, hh, e⟩
  choose i hi using hdec
  have T : ∀ γ (h : Δ), h ∈ H → ∀ n : ℤ, γ * (r γ)⁻¹ = h * z ^ n → (i γ : ZMod p) = n := by
    intro γ h hh n e
    obtain ⟨h0, hh0, e0⟩ := hi γ
    rw [e0] at e
    have h1 : z ^ (i γ - n) = h0⁻¹ * h := by
      rw [zpow_sub, show h = h0 * z ^ i γ * (z ^ n)⁻¹ by rw [e]; group]
      group
    have h2 : (p : ℤ) ∣ i γ - n := (zpow_mem_iff hzH hzp _).1 (h1 ▸ H.mul_mem (H.inv_mem hh0) hh)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← neg_sub]
    exact dvd_neg.2 h2
  refine ⟨fun γ => (i γ : ZMod p), fun h hh γ => ?_, fun γ => ?_⟩
  · obtain ⟨h0, hh0, e0⟩ := hi γ
    refine T (h * γ) (h * h0) (H.mul_mem hh hh0) (i γ) ?_
    rw [hrK h (Subgroup.mem_sup_left hh), mul_assoc, e0, mul_assoc]
  · obtain ⟨h0, hh0, e0⟩ := hi γ
    have hc : z * h0 * z⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.1 hzN h0).1 hh0
    have := T (z * γ) (z * h0 * z⁻¹) hc (i γ + 1) (by
      rw [hrK z (Subgroup.mem_sup_right (Subgroup.mem_zpowers z)), mul_assoc, e0, zpow_add_one]
      group)
    simp only at this ⊢
    rw [this]; push_cast; ring
end CosetCoordinateExistence
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace TranslationDifferenceLift
open InvariantTorsionFunctions TranslationPadicLift NormaliserCyclicExtension CosetCoordinateExistence
variable {p : ℕ} [hp : Fact p.Prime] {Δ : Type} [Group Δ]
theorem translationDifference_iterate_comp {z : Δ} (t : Δ → ZMod p) (ht : ∀ γ, t (z * γ) = t γ + 1) (φ : ZMod p → ZMod p) (m : ℕ) :
    (Dzf z)^[m] (φ ∘ t) = ((fwdDiff 1)^[m] φ) ∘ t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext γ
    simp [Dzf, fwdDiff, ht]
variable {Λ : Type} [CommRing Λ]
def zmodTorsionSmulHom (x : Λ) (hx : p • x = 0) : ZMod p →+ Λ :=
  ZMod.lift p ⟨zmultiplesHom Λ x, by simp only [zmultiplesHom_apply, natCast_zsmul]; exact hx⟩
theorem psi_one (x : Λ) (hx : p • x = 0) : zmodTorsionSmulHom x hx 1 = x := by
  have := ZMod.lift_coe p ⟨zmultiplesHom Λ x, by simp only [zmultiplesHom_apply, natCast_zsmul]; exact hx⟩ 1
  simpa [zmodTorsionSmulHom] using this
theorem psi_congr {x y : Λ} (hxy : x = y) (hx : p • x = 0) (hy : p • y = 0) (a : ZMod p) :
    zmodTorsionSmulHom x hx a = zmodTorsionSmulHom y hy a := by
  subst hxy; rfl
theorem zlift : InvariantTorsionFunctionLifting := by
  intro p _ Δ _ _ Λ _ H z hzN hzH hzp g hg j hj1 hj2
  obtain ⟨t, htH, htz⟩ := exists_coord hzN hzH hzp
  let φ : ZMod p → ZMod p := fun r => (j.factorial : ZMod p)⁻¹ * r ^ j
  have hfac : (j.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial (Fact.out)]
    omega
  have hφ : φ = (j.factorial : ZMod p)⁻¹ • (fun r : ZMod p => r ^ j) := by
    funext r; simp [φ, smul_eq_mul]
  have hφj : (fwdDiff 1)^[j] φ = fun _ => 1 := by
    rw [hφ, fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
    funext r
    simp [hfac]
  have hφj1 : (fwdDiff 1)^[j + 1] φ = 0 := by
    rw [hφ, fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (by omega), smul_zero]
  have htor : ∀ γ, p • g γ = 0 := fun γ => by simpa using congrFun hg.1 γ
  have hgz : ∀ γ, g (z * γ) = g γ := hg.2 z (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
  let f : Δ → Λ := fun γ => zmodTorsionSmulHom (g γ) (htor γ) ((φ ∘ t) γ)
  have key : ∀ m, (Dzf z)^[m] f = fun γ => zmodTorsionSmulHom (g γ) (htor γ) (((Dzf z)^[m] (φ ∘ t)) γ) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext γ
      simp only [Dzf]
      rw [map_sub, psi_congr (hgz γ) _ (htor γ)]
  refine ⟨f, ⟨?_, fun h hh γ => ?_⟩, ?_, ?_⟩
  · funext γ
    simp only [Pi.smul_apply, Pi.zero_apply, f]
    rw [← map_nsmul, show p • (φ ∘ t) γ = 0 by simp [nsmul_eq_mul], map_zero]
  · simp only [f, Function.comp_apply, htH h hh γ]
    exact psi_congr (hg.2 h (Subgroup.mem_sup_left hh) γ) _ _ _
  · rw [key, translationDifference_iterate_comp t htz, hφj1]
    funext γ
    simp
  · rw [key, translationDifference_iterate_comp t htz, hφj]
    funext γ
    exact psi_one _ _
end TranslationDifferenceLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace StalkAsGlobalSections
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {Ω : Type} [Field Ω] [IsSepClosed Ω]

def stalkIsoGlobalSections (x : Sp Ω ⟶ Y) : pb Λ x ⋙ Γ' Λ (Sp Ω) ≅ stalk Λ x :=
  Functor.isoWhiskerLeft (pb Λ x) (gammaStalk_3a Λ Ω) ≪≫ stalkPullbackIso₂ Λ x (𝟙 _) ≪≫ eqToIso (by rw [Category.id_comp])

def stalkEquivHZero (x : Sp Ω ⟶ Y) (G : Sh Λ Y) :
    EtaleHypercohomology ((singleTerm₂ Λ (Sp Ω)).obj ((pb Λ x).obj G)) 0 ≃ₗ[Λ] (stalk Λ x).obj G :=
  h0Equiv _ ≪≫ₗ ((stalkIsoGlobalSections x).app G).toLinearEquiv

theorem stalkEquivHZero_nat (x : Sp Ω ⟶ Y) {G G' : Sh Λ Y} (a : G ⟶ G') (c : EtaleHypercohomology ((singleTerm₂ Λ (Sp Ω)).obj ((pb Λ x).obj G)) 0) :
    (stalk Λ x).map a (stalkEquivHZero x G c) =
      stalkEquivHZero x G' ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ x).map a))).act c 0) := by
  simp only [stalkEquivHZero, LinearEquiv.trans_apply, h0Equiv_map]
  have n := congrArg (fun φ => φ.hom (h0Equiv _ c)) ((stalkIsoGlobalSections (Λ := Λ) x).hom.naturality a)
  simp only [Functor.comp_map, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at n
  exact n.symm

end StalkAsGlobalSections
end NearbyCycles
end
end
section
open EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace AdjoinedRingGenerators
open scoped Classical in
def gens (p : ℕ) (ζ : AlgebraicClosure ℚ) : Finset (AlgebraicClosure ℚ) :=
  insert (p : AlgebraicClosure ℚ)⁻¹ (insert ζ ((Finset.Ioo 0 p).image fun i => (ζ ^ i - 1)⁻¹))
theorem exists_int (x : AlgebraicClosure ℚ) : ∃ N : ℤ, N ≠ 0 ∧ IsIntegral ℤ (N • x) :=
  IsAlgebraic.exists_integral_multiple ((IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure ℚ)).mpr
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x))
theorem mem_of_int (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [h𝒪 : Trait 𝒪 (AlgebraicClosure ℚ)]
    (x : AlgebraicClosure ℚ) (N : ℤ) (hN : IsIntegral ℤ (N • x)) (hu : IsUnit (N : 𝒪)) : x ∈ 𝒪 := by
  have := h𝒪.fr
  have := h𝒪.icl
  have h1 : IsIntegral 𝒪 (N • x) := hN.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  obtain ⟨u, hu⟩ := hu
  have e : (((u⁻¹ : 𝒪ˣ) : 𝒪) * y : 𝒪) = x := by
    have h2 : ((u : 𝒪) : AlgebraicClosure ℚ) = N := by rw [hu]; simp
    have h3 : (((u⁻¹ : 𝒪ˣ) : 𝒪) : AlgebraicClosure ℚ) * ((u : 𝒪) : AlgebraicClosure ℚ) = 1 := by
      rw [← MulMemClass.coe_mul, Units.inv_mul]; rfl
    have h4 : (y : AlgebraicClosure ℚ) = N * x := by rw [← zsmul_eq_mul, ← hy]; rfl
    rw [MulMemClass.coe_mul, h4, ← mul_assoc, ← h2, h3, one_mul]
  rw [← e]
  exact SetLike.coe_mem _

variable {R : Type} [CommRing R]
def adjRing (ψ : R →+* AlgebraicClosure ℚ) (p : ℕ) (ζ : AlgebraicClosure ℚ) : Subalgebra ψ.range (AlgebraicClosure ℚ) :=
  Algebra.adjoin ψ.range (gens p ζ : Set (AlgebraicClosure ℚ))
theorem ext_noeth [IsNoetherianRing R] (ψ : R →+* AlgebraicClosure ℚ) (p : ℕ) (ζ : AlgebraicClosure ℚ) :
    IsNoetherianRing (adjRing ψ p ζ) := by
  have : IsNoetherianRing ψ.range := isNoetherianRing_of_surjective R _ ψ.rangeRestrict ψ.rangeRestrict_surjective
  exact isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset _)
theorem gen_mem (ψ : R →+* AlgebraicClosure ℚ) (p : ℕ) (ζ : AlgebraicClosure ℚ) {x : AlgebraicClosure ℚ}
    (hx : x ∈ gens p ζ) : x ∈ adjRing ψ p ζ := Algebra.subset_adjoin hx
theorem ext_le (ψ : R →+* AlgebraicClosure ℚ) (p : ℕ) (ζ : AlgebraicClosure ℚ)
    (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (h₁ : ∀ r, ψ r ∈ 𝒪) (h₂ : ∀ x ∈ gens p ζ, x ∈ 𝒪) :
    ∀ x ∈ adjRing ψ p ζ, x ∈ 𝒪 := by
  let S : Subalgebra ψ.range (AlgebraicClosure ℚ) :=
    { 𝒪.toSubring with
      algebraMap_mem' := fun r => by
        obtain ⟨s, hs⟩ := r.2
        show (r : AlgebraicClosure ℚ) ∈ 𝒪
        rw [← hs]
        exact h₁ s }
  have hle : adjRing ψ p ζ ≤ S := Algebra.adjoin_le fun x hx => h₂ x hx
  exact fun x hx => hle hx

theorem ext_ring [IsNoetherianRing R] (ψ : R →+* AlgebraicClosure ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsNoetherianRing R') (ι : R →+* R') (ψ' : R' →+* AlgebraicClosure ℚ),
    Function.Injective ψ' ∧ ψ'.comp ι = ψ ∧ IsUnit (p : R') ∧ (∃ ζ : R', Prim p ζ) ∧
    (∃ N : ℤ, N ≠ 0 ∧ ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪),
      𝒪.subtype.comp ρ = ψ → IsUnit (N : 𝒪) → ∃ ρ' : R' →+* 𝒪, ρ'.comp ι = ρ ∧ 𝒪.subtype.comp ρ' = ψ') ∧
    ∀ r' : R', r' ≠ 0 → ∃ N : ℤ, N ≠ 0 ∧ ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
      [Trait 𝒪 (AlgebraicClosure ℚ)] (ρ' : R' →+* 𝒪), 𝒪.subtype.comp ρ' = ψ' → IsUnit (N : 𝒪) → IsUnit (ρ' r') := by
  classical
  have hp0 : (p : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have : NeZero (p : AlgebraicClosure ℚ) := ⟨hp0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) p
  have hne : ∀ i, 0 < i → i < p → ζ ^ i - 1 ≠ 0 := fun i h1 h2 =>
    sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt h1.ne' h2)
  have := ext_noeth ψ p ζ
  refine ⟨adjRing ψ p ζ, inferInstance, inferInstance, (algebraMap ψ.range (adjRing ψ p ζ)).comp ψ.rangeRestrict,
    (adjRing ψ p ζ).val.toRingHom, Subtype.val_injective, RingHom.ext fun r => rfl, ?_, ?_, ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one ⟨(p : AlgebraicClosure ℚ)⁻¹, gen_mem ψ p ζ (by simp [gens])⟩ (Subtype.ext ?_)
    show ((p : adjRing ψ p ζ) : AlgebraicClosure ℚ) * (p : AlgebraicClosure ℚ)⁻¹ = 1
    simp [hp0]
  · refine ⟨⟨ζ, gen_mem ψ p ζ (by simp [gens])⟩, Subtype.ext (by simp [hζ.pow_eq_one]), fun i h1 h2 => ?_⟩
    have hm : (ζ ^ i - 1)⁻¹ ∈ gens p ζ := by
      unfold gens
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_Ioo.2 ⟨h1, h2⟩, rfl⟩))
    refine IsUnit.of_mul_eq_one ⟨(ζ ^ i - 1)⁻¹, gen_mem ψ p ζ hm⟩ (Subtype.ext ?_)
    show ((⟨ζ, _⟩ : adjRing ψ p ζ) ^ i - 1 : adjRing ψ p ζ).1 * (ζ ^ i - 1)⁻¹ = 1
    simp [hne i h1 h2]
  · let Nof : AlgebraicClosure ℚ → ℤ := fun x => Classical.choose (exists_int x)
    refine ⟨∏ g ∈ gens p ζ, Nof g, Finset.prod_ne_zero_iff.2 fun g _ => (Classical.choose_spec (exists_int g)).1,
      fun 𝒪 _ ρ hρ hu => ?_⟩
    have h₁ : ∀ r, ψ r ∈ 𝒪 := fun r => by rw [← hρ]; exact (ρ r).2
    have h₂ : ∀ x ∈ gens p ζ, x ∈ 𝒪 := fun x hx => by
      refine mem_of_int 𝒪 x (Nof x) (Classical.choose_spec (exists_int x)).2 ?_
      have hd := map_dvd (Int.castRingHom 𝒪) (Finset.dvd_prod_of_mem Nof hx)
      simp only [eq_intCast] at hd
      exact isUnit_of_dvd_unit hd hu
    have hS := ext_le ψ p ζ 𝒪 h₁ h₂
    let ρ' : adjRing ψ p ζ →+* 𝒪 :=
      { toFun := fun x => ⟨x.1, hS x.1 x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨ρ', RingHom.ext fun r => Subtype.ext ?_, rfl⟩
    show ψ r = _
    rw [← hρ]
    rfl
  · intro r' hr'
    have hx0 : (r' : AlgebraicClosure ℚ) ≠ 0 := fun h => hr' (Subtype.ext h)
    obtain ⟨N, hN, hI⟩ := exists_int (r' : AlgebraicClosure ℚ)⁻¹
    refine ⟨N, hN, fun 𝒪 _ ρ' hρ' hu => ?_⟩
    have hx : ((ρ' r' : 𝒪) : AlgebraicClosure ℚ) = r' := congrArg (fun φ => φ r') hρ'
    have hm := mem_of_int 𝒪 _ N hI hu
    refine IsUnit.of_mul_eq_one (a := ρ' r') ⟨_, hm⟩ (Subtype.ext ?_)
    show ((ρ' r' : 𝒪) : AlgebraicClosure ℚ) * (r' : AlgebraicClosure ℚ)⁻¹ = 1
    rw [hx]
    exact mul_inv_cancel₀ hx0
end AdjoinedRingGenerators
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DegreeEquivBijection
variable {Λ : Type} [Field Λ] {l k : ℕ}
theorem deg_equiv [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {U X : SmallScheme₂} (j : U ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ Sp κ) [IsProper f] (hP : UniversalPushforwardBaseChange Λ f) (n : ℕ) [SmoothOfRelativeDimension n (j ≫ f)]
    {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) (p q : ℤ) [J.IsGE p] [J.IsLE q] (b : ℤ)
    (hfin : Finite (EtaleHypercohomology J (2 * n - b))) : Nonempty (EtaleHypercohomology (done Λ U) b ≃ EtaleHypercohomology J (2 * n - b)) := by
  obtain ⟨t, ht⟩ := poincare_open (d := n) hl j f hP he
  have h1 := ht J p q he.2 (2 * n - b) b (by omega)
  have h2 := key_bij_3g j J he.2 e he.1 b
  have h3 := he.1.bij (𝟙 U) j (Category.id_comp _) b b (add_zero b) (done Λ U)
  have : Module.Finite Λ (EtaleHypercohomology J (2 * n - b)) := Module.Finite.of_finite
  refine ⟨((Equiv.ofBijective _ h3).trans (Equiv.ofBijective _ h2).symm).trans
    ((Equiv.ofBijective _ h1).trans ?_)⟩
  exact (Module.Free.chooseBasis Λ (EtaleHypercohomology J (2 * n - b))).toDualEquiv.symm.toEquiv

theorem bij_core [Coef Λ l k] {κ κ' : Type} [Field κ] [IsAlgClosed κ] [Field κ'] [IsAlgClosed κ']
    (hl : (l : κ) ≠ 0) (hl' : (l : κ') ≠ 0)
    {U X UO XO UK XK Us Xs : SmallScheme₂} {j : U ⟶ X} {J : D Λ X} {e₀ : DerivedArrowOver j 0 (done Λ U) J}
    (he : e₀.IsExt0) (p q : ℤ) [J.IsGE p] [J.IsLE q]
    {aU : UO ⟶ U} {aX : XO ⟶ X} {jO : UO ⟶ XO} [IsOpenImmersion jO] (sqO : IsPullback jO aU aX j)
    {g : UK ⟶ UO} {gX : XK ⟶ XO} {jK : UK ⟶ XK} [IsOpenImmersion jK] (sqK : IsPullback jK g gX jO)
    {i : Us ⟶ UO} {iX : Xs ⟶ XO} {js : Us ⟶ Xs} [IsOpenImmersion js] (sqs : IsPullback js i iX jO)
    (fK : XK ⟶ Sp κ) [IsProper fK] (hP : UniversalPushforwardBaseChange Λ fK) (fs : Xs ⟶ Sp κ') [IsProper fs] (hPs : UniversalPushforwardBaseChange Λ fs) (n : ℕ)
    [SmoothOfRelativeDimension n (jK ≫ fK)] [SmoothOfRelativeDimension n (js ≫ fs)] (b : ℤ)
    (hs : AcycMap Λ iX) (hy : Function.Bijective fun c : PullbackHypercohomologyAlong J aX (2 * n - b) => c.res gX (gX ≫ aX))
    (hg : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).IsPush)
    (hfK : Finite (EtaleHypercohomology ((derivedEtalePullback Λ (gX ≫ aX)).obj J) (2 * n - b)))
    (hfs : Finite (EtaleHypercohomology ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)) (2 * n - b)))
    (hi : Function.Injective (puL Λ i b)) : Function.Bijective (puL Λ i b) := by
  obtain ⟨eO, heO, -⟩ := EtaleDuality.PullbackExtensionInjective.pullback_extensionByZero he sqO
  obtain ⟨eK, heK, -⟩ := EtaleDuality.PullbackExtensionInjective.pullback_extensionByZero he (sqK.paste_vert sqO)
  obtain ⟨es, hes, -⟩ := EtaleDuality.PullbackExtensionInjective.pullback_extensionByZero heO sqs
  have hB : Bdd ((derivedEtalePullback Λ aX).obj J) := (DerivedArrowOver.cart_isCartesianOfDegree aX J).bdd ⟨p, inferInstance⟩
  have : ((derivedEtalePullback Λ (gX ≫ aX)).obj J).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree (gX ≫ aX) J) p p (add_zero p)
  have : ((derivedEtalePullback Λ (gX ≫ aX)).obj J).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree (gX ≫ aX) J) q q (add_zero q)
  have : ((derivedEtalePullback Λ aX).obj J).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree aX J) p p (add_zero p)
  have : ((derivedEtalePullback Λ aX).obj J).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree aX J) q q (add_zero q)
  have : ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)).IsGE p := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree iX _) p p (add_zero p)
  have : ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)).IsLE q := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree iX _) q q (add_zero q)
  obtain ⟨E₁⟩ := deg_equiv hl jK fK hP n heK p q b hfK
  obtain ⟨E₂⟩ := deg_equiv hl' js fs hPs n hes p q b hfs
  have E₃ := Equiv.ofBijective _ (hs.acyc (DerivedArrowOver.cart_isCartesianOfDegree iX ((derivedEtalePullback Λ aX).obj J)) hB (2 * n - b) (2 * n - b) (zero_add _))
  have E₄ := Equiv.ofBijective _ hy
  have E₅ := Equiv.ofBijective _ (hg.acyc b b (zero_add b))
  have E : EtaleHypercohomology (done Λ UO) b ≃ EtaleHypercohomology (done Λ Us) b :=
    (E₅.trans (E₁.trans (E₄.symm.trans (E₃.trans E₂.symm))))
  have : Finite (EtaleHypercohomology (done Λ Us) b) := (Equiv.finite_iff E₂).2 hfs
  have : Finite (EtaleHypercohomology (done Λ UO) b) := (Equiv.finite_iff E).2 ‹_›
  exact ⟨hi, (Finite.injective_iff_surjective_of_equiv E).1 hi⟩
end DegreeEquivBijection
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BijectiveOverExtension
open EtaleDuality.PullbackExtensionInjective EtaleDuality.LiftPullbackSquare DegreeEquivBijection
variable {Λ : Type} [Field Λ] {l k : ℕ}
theorem bij_over [Coef Λ l k] (hF : EtaleDuality.StFin Λ l) (cd : EtaleDuality.ConstructibleComplexCalculus Λ)
    {R K : Type} [CommRing R] [IsNoetherianRing R] [Field K] [IsAlgClosed K] (hlK : (l : K) ≠ 0)
    {X U : SmallScheme₂} (f : X ⟶ Sp R) (hf : IsProj f) (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
    [SmoothOfRelativeDimension n (j ≫ f)] {J : D Λ X} {e₀ : DerivedArrowOver j 0 (done Λ U) J} (he : e₀.IsExt0)
    [J.IsGE 0] [J.IsLE 0] (hJ : EtaleDuality.IsConstructibleComplex J) (O : Type) [CommRing O] [Algebra O K] [hO : Trait O K] (ρ : R →+* O)
    (H : ∀ ⦃XO XK : SmallScheme₂⦄ (a : XO ⟶ X) (fO : XO ⟶ Sp O), IsPullback a fO f (specMapOfRingHom₂ ρ) →
      ∀ (g : XK ⟶ XO) (fK : XK ⟶ Sp K), IsPullback g fK fO (specMapOfRingHom₂ (algebraMap O K)) →
      ∀ m : ℤ, Function.Bijective fun c : PullbackHypercohomologyAlong J a m => c.res g (g ≫ a))
    {UO UK Us : SmallScheme₂} (a : UO ⟶ U) (fO : UO ⟶ Sp O) (sq : IsPullback a fO (j ≫ f) (specMapOfRingHom₂ ρ))
    (g : UK ⟶ UO) (fK : UK ⟶ Sp K) (sqK : IsPullback g fK fO (specMapOfRingHom₂ (algebraMap O K)))
    (i : Us ⟶ UO) (fs : Us ⟶ Sp (IsLocalRing.ResidueField O)) (sqs : IsPullback i fs fO (specMapOfRingHom₂ (IsLocalRing.residue O)))
    (hlO : IsUnit (l : O)) (hpush : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).IsPush)
    (hinj : ∀ b : ℤ, Function.Injective (puL Λ i b)) (b : ℤ) : Function.Bijective (puL Λ i b) := by
  have := hf.isProper
  have := hO.toSH
  have := hO.cl'
  have hls : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (hlO.map (IsLocalRing.residue O)).ne_zero
    rwa [map_natCast] at this
  have hlK' : IsUnit ((l ^ k : ℕ) : K) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 _ hlK).pow k
  have hlO' : IsUnit ((l ^ k : ℕ) : O) := by
    rw [Nat.cast_pow]
    exact hlO.pow k
  have hls' : IsUnit ((l ^ k : ℕ) : IsLocalRing.ResidueField O) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 _ hls).pow k
  obtain ⟨XO, aX, fX, sqX⟩ := exists_scheme_isPullback f (specMapOfRingHom₂ ρ)
  have hpO : IsProj fX := hf.bc ρ sqX
  obtain ⟨XK, gX, fXK, sqXK⟩ := exists_scheme_isPullback fX (specMapOfRingHom₂ (algebraMap O K))
  have hpK : IsProj fXK := hpO.bc _ sqXK
  obtain ⟨Xs, iX, fXs, sqXs⟩ := exists_scheme_isPullback fX (specMapOfRingHom₂ (IsLocalRing.residue O))
  have hps : IsProj fXs := hpO.bc _ sqXs
  obtain ⟨jO, sqO, wO⟩ := lift_sq sq sqX
  obtain ⟨jK, sqJK, wK⟩ := lift_sq (wO ▸ sqK) sqXK
  obtain ⟨js, sqJs, wS⟩ := lift_sq (wO ▸ sqs) sqXs
  have : IsOpenImmersion jO := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqO.flip ‹_›
  have : IsOpenImmersion jK := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqJK.flip ‹_›
  have : IsOpenImmersion js := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqJs.flip ‹_›
  have hsm := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := n)
  have : SmoothOfRelativeDimension n fO := hsm.of_isPullback sq ‹_›
  have : SmoothOfRelativeDimension n fK := hsm.of_isPullback sqK ‹_›
  have : SmoothOfRelativeDimension n fs := hsm.of_isPullback sqs ‹_›
  have : SmoothOfRelativeDimension n (jK ≫ fXK) := by rw [wK]; infer_instance
  have : SmoothOfRelativeDimension n (js ≫ fXs) := by rw [wS]; infer_instance
  have := hpK.isProper
  have := hpO.isProper
  have := hps.isProper
  have qa : QuasiCompact aX := MorphismProperty.of_isPullback (P := @QuasiCompact) sqX.flip inferInstance
  have qg : QuasiCompact gX := MorphismProperty.of_isPullback (P := @QuasiCompact) sqXK.flip inferInstance
  have qi : QuasiCompact iX := MorphismProperty.of_isPullback (P := @QuasiCompact) sqXs.flip inferInstance
  have cO : EtaleDuality.IsConstructibleComplex ((derivedEtalePullback Λ aX).obj J) := cd.cart aX (DerivedArrowOver.cartesianArrow aX J) (DerivedArrowOver.cart_isCartesianOfDegree aX J) hJ
  have cK : EtaleDuality.IsConstructibleComplex ((derivedEtalePullback Λ (gX ≫ aX)).obj J) := cd.cart (gX ≫ aX) (DerivedArrowOver.cartesianArrow _ J) (DerivedArrowOver.cart_isCartesianOfDegree _ J) hJ
  have cs : EtaleDuality.IsConstructibleComplex ((derivedEtalePullback Λ iX).obj ((derivedEtalePullback Λ aX).obj J)) := cd.cart iX (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) cO
  exact bij_core hlK hls he 0 0 sqO sqJK sqJs fXK (properBaseChange_of_isProj (n := l ^ k) hlK' hpK)
    fXs (properBaseChange_of_isProj (n := l ^ k) hls' hps) n b (proper_base_change_closed_point (properBaseChange_of_isProj (n := l ^ k) hlO' hpO) sqXs)
    (H aX fX sqX gX fXK sqXK (2 * n - b)) hpush (hF K hlK fXK hpK _ cK _)
    (hF _ hls fXs hps _ cs _) (hinj b)
end BijectiveOverExtension
end NearbyCycles
end
end
