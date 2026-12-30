import Gln.Results.AllFields.MultiplicativeGroup.KummerInjectivity
import Gln.Results.Clauses.EtaleCohomology.Mixed.Excision

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Gm

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} {T : Set Y}

theorem van₃ {K₁ K₂ K₃ : D Λ Y} (R : Tri K₁ K₂ K₃) (h₁ : VanOn K₁ T) (h₂ : VanOn K₂ T) : VanOn K₃ T := fun x hx =>
  (res_tri_a R x.x).1 (res_isCartesianOfDegree_of_isZero _ (h₂ x hx) (h₁ x hx))

theorem van₁ {K₁ K₂ K₃ : D Λ Y} (R : Tri K₁ K₂ K₃) (h₂ : VanOn K₂ T) (h₃ : VanOn K₃ T) : VanOn K₁ T := fun x hx =>
  (res_tri_b R x.x).1 (res_isCartesianOfDegree_of_isZero _ (h₃ x hx) (h₂ x hx))

theorem van_push {f : X ⟶ Y} {K : D Λ X} {L L' : D Λ Y} {φ : DerivedArrowOver f 0 K L} {φ' : DerivedArrowOver f 0 K L'} (h : φ.IsPush) (h' : φ'.IsPush) (v : VanOn L' T) : VanOn L T := by
  obtain ⟨e, rfl⟩ := (h 0 0 rfl L').2 φ'
  exact VanOn.pull ((DerivedArrowOver.isPush_iff_isCartesianOfDegree e).1 (DerivedArrowOver.IsPush.of_comp _ _ h' h)) v

theorem proper [IsQuasiCompactSeparated Y] {p : X ⟶ Y} (hp : UniversalPushforwardBaseChange Λ p) {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver p 0 K L} (h : φ.IsPush) (hK : Bdd K) (v : VanOn K (p ⁻¹' T)) : VanOn L T := fun x hx => by
  have : IsQuasiCompactSeparated (Sp x.Ω) := ⟨inferInstance, inferInstance⟩
  have sq := IsPullback.of_hasPullback p x.x
  obtain ⟨φ', H⟩ := exists_isBC_cart sq φ
  refine Excision₂.zero_push (hp.baseChangeAlong_of_properBaseChange x.x _ _ _ _ H hK h) (v.res_isZero _ fun w => ?_)
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, res_pt_eq (pullback.snd p x.x w) (IsLocalRing.closedPoint x.Ω)]
  exact hx

end Gm

open Gm in
theorem gmVan : St_GmVan := by
  intro Λ _ l n _ O G _ q s hl h K L L' ψ φ T hψ hφ hL v
  obtain ⟨Q⟩ := P1.nonempty O
  obtain ⟨z, z₁, _, _, z₂, z₃⟩ : ∃ z : O ⟶ Q.A, z ≫ Q.j ≫ Q.p = 𝟙 _ ∧ IsClosedImmersion z ∧
    IsClosedImmersion (z ≫ Q.j) ∧ Set.range (z ≫ Q.j) = (Set.range Q.j')ᶜ ∧ Set.range z = SectionZeroSet Q.t := Q.gam_swap.gam_inf
  obtain ⟨g, _, rfl, -, hg⟩ := chart Q.a1 h
  obtain ⟨g', hg'⟩ := gam_lift Q.j' (g ≫ Q.j) fun x => (Q.ov (g x)).2 (hg.le ⟨x, rfl⟩)
  have sq : IsPullback g' g Q.j' Q.j := IsOpenImmersion.isPullback g' g Q.j' Q.j hg'.symm
    (TopologicalSpace.Opens.ext (Set.ext fun y => (Q.ov y).trans (Set.ext_iff.1 hg y).symm))
  have hn : Inv (l ^ n) O := by
    have := IsUnit.pow n hl
    rwa [← Nat.cast_pow] at this
  have cE := DerivedArrowOver.cart_isCartesianOfDegree Q.p L
  have c := (DerivedArrowOver.cart_isCartesianOfDegree Q.j _).comp cE rfl (add_zero 0)
  have c' := (DerivedArrowOver.cart_isCartesianOfDegree Q.j' _).comp cE rfl (add_zero 0)
  have bE := cE.bdd hL
  obtain ⟨a, ha⟩ := c'.bdd hL
  obtain ⟨N, θ, hN, hθ⟩ := DerivedArrowOver.exists_push Q.j' ((derivedEtalePullback Λ Q.j').obj ((derivedEtalePullback Λ Q.p).obj L)) a
  obtain ⟨β, hβ⟩ := (hθ 0 0 rfl _).2 (DerivedArrowOver.cartesianArrow Q.j' _)
  obtain ⟨C, R, rfl⟩ := Tri.exists_fiber β
  have bC := R.bdd₁ bE ⟨a, hN⟩
  have vC : VanOn C (Set.range Q.j') := fun x hx => by
    obtain ⟨y, hy⟩ := exists_geomPoint_factor_of_mem_range x hx
    exact res_isZero_src (DerivedArrowOver.tr_isCartesianOfDegree C y Q.j' x.x hy) ((derivedEtalePullback Λ y).map_isZero (res_fib bE hθ R hβ))
  obtain ⟨L₁, L₂, L₃, R₁, φ₁, φ₂, φ₃, -, p₁, p₂, p₃⟩ := R.exists_push Q.p bC bE
  have v₁ : VanOn L₁ T := van₁ R₁ (proper (properBaseChange_projLine hn Q) p₂ bE (VanOn.pull cE v)) (van_push (hθ.comp p₃ rfl (add_zero 0)) (Q.a1'.isPush hl c' hL) v)
  obtain ⟨R', -⟩ := R.exists_pull Q.j _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨M₁, M₂, M₃, R₂, χ₁, χ₂, χ₃, -, r₁, r₂, r₃⟩ := R'.exists_push (Q.j ≫ Q.p) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd bC) (c.bdd hL)
  have i₁ := (DerivedArrowOver.cart_isCartesianOfDegree (z ≫ Q.j) C).isPush_closed (by rwa [z₂, compl_compl])
  have i₂ := (DerivedArrowOver.tr_isCartesianOfDegree C z Q.j _ rfl).isPush_closed fun x hx => VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree Q.j C) vC x ((Q.ov _).2 (by rw [z₃] at hx; exact not_not.1 hx))
  have v₃ : VanOn M₃ T := van₃ R₂ (van_push (i₂.comp r₁ z₁ (add_zero 0)) (i₁.comp p₁ ((Category.assoc _ _ _).trans z₁) (add_zero 0)) v₁)
    (van_push r₂ (Q.a1.isPush hl c hL) v)
  obtain ⟨ψ', -, hψ'⟩ := c'.gam_fac g' 0 ψ (by rw [reassoc_of% hg'])
  obtain ⟨θ', H⟩ := exists_isBC sq θ ψ' _ (hψ' hψ) (DerivedArrowOver.cart_isCartesianOfDegree Q.j N)
  exact van_push hφ ((baseChangeAlong_etale Q.j' Q.j _ _ _ _ H ⟨a, ha⟩ hθ).comp r₃ rfl (add_zero 0)) v₃

end MainClauses.ArithmeticGeometry.Mixed
