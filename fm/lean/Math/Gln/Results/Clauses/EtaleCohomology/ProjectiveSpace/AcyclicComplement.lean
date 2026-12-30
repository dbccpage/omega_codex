import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GysinClasses
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Chow.SpaceAux

variable {Λ : Type} [CommRing Λ] {X U Z : Scheme.{0}}

theorem separate {l k : ℕ} [hΛ : Coef Λ l k] {H : Type*} [AddCommGroup H] [Module Λ H] (y : H)
    (h : ∀ φ : H →ₗ[Λ] Λ, φ y = 0) : y = 0 := by
  obtain ⟨hp, hk, ⟨e⟩⟩ := hΛ
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have : Fact l.Prime := ⟨hp⟩
  letI : Module (ZMod (l ^ (k + 1))) H := Module.compHom H e.symm.toRingHom
  refine DeRhamComparison.Duality.separate (p := l) (n := k) y fun φ => ?_
  let ψ : H →ₗ[Λ] Λ :=
    { toFun := fun z => e.symm (φ z)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        have : c • a = e c • a := by
          change c • a = e.symm (e c) • a
          rw [e.symm_apply_apply]
        rw [this, map_smul, smul_eq_mul, map_mul, e.symm_apply_apply, RingHom.id_apply, smul_eq_mul] }
  exact e.symm.injective ((h ψ).trans (map_zero _).symm)

theorem tri_injective {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (a : ℤ) (h : Subsingleton (EtaleHypercohomology K₁ a)) :
    Function.Injective (T.b.actLinearMap a a) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := T.ex₂ a _ x ((DerivedArrowOver.act_id_map T.b x (zero_add a)).symm.trans hx)
  rw [Subsingleton.elim y 0, ← DerivedArrowOver.act_id_map _ _ (zero_add a)]
  exact (T.a.actLinearMap a a).map_zero

theorem tri_surjective {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (a : ℤ) (h : Subsingleton (EtaleHypercohomology K₁ (1 + a))) :
    Function.Surjective (T.b.actLinearMap a a) := by
  intro x
  obtain ⟨y, rfl⟩ := T.ex₃ a (1 + a) rfl _ x (Subsingleton.elim _ _)
  exact ⟨y, DerivedArrowOver.act_id_map T.b y (zero_add a)⟩

theorem restrict {j : U ⟶ X} [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i] (hr : Set.range j = (Set.range i)ᶜ)
    {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) (a : ℤ) :
    (Subsingleton (EtaleHypercohomology J a) → Function.Injective (puL Λ i a)) ∧ (Subsingleton (EtaleHypercohomology J (1 + a)) → Function.Surjective (puL Λ i a)) := by
  obtain ⟨R, T, hR⟩ := exists_triangle_vanOn_of_isExt0 (Loc.isCart_unit (Λ := Λ) j) he
  obtain ⟨T', A⟩ := Tri.exists_pull T i (DerivedArrowOver.cartesianArrow i J) (DerivedArrowOver.u i) (DerivedArrowOver.cartesianArrow i R) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (Loc.isCart_unit i) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have z : IsZero ((derivedEtalePullback Λ i).obj J) := Loc.isZero_of_van he.2 i fun x => by
    rw [hr, compl_compl]
    exact ⟨x, rfl⟩
  have b' : Function.Bijective (T'.b.actLinearMap a a) := ⟨tri_injective T' a (subsingleton_HH_of_isZero_complex z _), tri_surjective T' a (subsingleton_HH_of_isZero_complex z _)⟩
  have c : Function.Bijective ((DerivedArrowOver.cartesianArrow i R).actLinearMap a a) := ((DerivedArrowOver.cart_isCartesianOfDegree i R).isPush_closed (hr ▸ hR)).acyc a a (zero_add a)
  have sq : T'.b.actLinearMap a a ∘ puL Λ i a = (DerivedArrowOver.cartesianArrow i R).actLinearMap a a ∘ T.b.actLinearMap a a := by
    funext x
    change T'.b.act ((DerivedArrowOver.u i).act x a) a = (DerivedArrowOver.cartesianArrow i R).act (T.b.act x a) a
    rw [Loc.aa _ _ _ (Category.id_comp i), Loc.aa _ _ _ (Category.comp_id i), A.b]
  constructor
  · intro h
    have := c.1.comp (tri_injective T a h)
    rw [← sq] at this
    exact this.of_comp
  · intro h
    have := c.2.comp (tri_surjective T a h)
    rw [← sq] at this
    exact (Function.Surjective.of_comp_iff' b' _).1 this

variable {l k : ℕ} [hΛ : Coef Λ l k]

include hΛ

theorem exists_ext (j : U ⟶ X) [IsOpenImmersion j] {d : ℤ} {t : EtaleHypercohomology (done Λ X) d →ₗ[Λ] Λ} (ht : Perfect t) :
    ∃ (J : D Λ X) (e : DerivedArrowOver j 0 (done Λ U) J), e.IsExt0 ∧ ∀ a b : ℤ, b + a = d → Subsingleton (EtaleHypercohomology (done Λ U) b) → Subsingleton (EtaleHypercohomology J a) := by
  obtain ⟨J, e, he, ge, le⟩ := exists_isExt0 j (done Λ U)
  have := ge 0 inferInstance
  have := le 0 inferInstance
  refine ⟨J, e, he, fun a b hab h => ?_⟩
  have h₁ := (he.1.bij (𝟙 U) j (Category.id_comp j) b b (add_zero b) (done Λ U)).2.subsingleton
  have h₂ := (key_bij_3g j J he.2 (DerivedArrowOver.u j) (Loc.isCart_unit j) b).1.subsingleton
  have h₃ := (ht J 0 0 a b hab).2.subsingleton
  refine subsingleton_of_forall_eq 0 fun y => separate (Λ := Λ) y fun φ => ?_
  rw [Subsingleton.elim φ 0, LinearMap.zero_apply]

theorem bijective_of_perfect [ConnectedSpace X] {d : ℤ} {t : EtaleHypercohomology (done Λ X) d →ₗ[Λ] Λ} (ht : Perfect t) : Function.Bijective t := by
  refine ⟨DeRhamComparison.Duality.trace_injective ht separate, ?_⟩
  have key (r : Λ) (hr : ∀ y, r * t y = 0) : r = 0 := by
    have h0 : r • DerivedArrowOver.id (done Λ X) = (0 : Λ) • DerivedArrowOver.id (done Λ X) := ht.inj0 _ _ fun y => by
      rw [DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, map_smul, map_smul, smul_eq_mul, hr, zero_smul]
    obtain ⟨x⟩ : Nonempty X := inferInstance
    let g : Sp (X.residueField x) ⟶ X := X.fromSpecResidueField x
    have h1 := congrArg (puL Λ g 0) h0
    rw [map_smul, map_smul, puL_one] at h1
    exact smul_id_inj h1
  intro c
  have : (LinearMap.range t).mkQ c = 0 := separate (Λ := Λ) _ fun φ => by
    have h1 : φ ((LinearMap.range t).mkQ 1) = 0 := key _ fun y => by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
        show (LinearMap.range t).mkQ (t y) = 0 from (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩, map_zero]
    rw [← mul_one c, ← smul_eq_mul, map_smul, map_smul, h1, smul_zero]
  exact (Submodule.Quotient.mk_eq_zero _).1 this

theorem affine {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) (b : ℤ) (hb : b ≠ 0) :
    ∀ (m : ℕ) (A : Scheme.{0}) (f : A ⟶ Sp κ) (t : Fin m → Γ(A, ⊤)), IsAff f t → Subsingleton (EtaleHypercohomology (done Λ A) b) := by
  have iso {A B : Scheme.{0}} (φ : A ⟶ B) [IsIso φ] (h : Subsingleton (EtaleHypercohomology (done Λ B) b)) : Subsingleton (EtaleHypercohomology (done Λ A) b) :=
    (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (Loc.isCart_unit (Λ := Λ) φ)).acyc b b (zero_add b)).2.subsingleton
  intro m
  induction m with
  | zero =>
    intro A f t h
    have h0 : IsAff (𝟙 (Sp κ)) (fun _ : Fin 0 => 0) := fun T g s =>
      ⟨g, ⟨Category.comp_id g, fun i => i.elim0⟩, fun a ha => (Category.comp_id a).symm.trans ha.1⟩
    obtain ⟨φ, _, -⟩ := h0.iso' h
    refine iso φ (subsingleton_of_forall_eq 0 fun c => ?_)
    rcases lt_or_gt_of_ne hb with hb | hb
    · exact sheaf_cohomology_neg_eq_zero _ b hb c
    · exact sheaf_cohomology_pos_eq_zero_strictlyHenselian _ b hb c
  | succ m ih =>
    intro A f t h
    obtain ⟨B, g, s, hB⟩ := exists_isAff (Sp (MvPolynomial (Fin m) κ)) Unit
    have hB' : IsAffineLineOver g (s ()) := hB
    obtain ⟨φ, _, -⟩ := ((isAff_spec κ (Fin m)).succ hB').iso' h
    have := ih _ _ _ (isAff_spec κ (Fin m))
    exact iso φ ((hB'.isPush (Loc.inv_of hl (specMapOfRingHom₂ (algebraMap κ _))) (Loc.isCart_unit (Λ := Λ) g) (Loc.bdd_one _)).acyc b b (zero_add b)).2.subsingleton

end MainClauses.ArithmeticGeometry.Chow.SpaceAux
