import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.PGroups
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

theorem finite_of_points {k : Type} [Field k] [IsAlgClosed k] {G : Scheme.{0}} (f : G ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (h : Finite {p : Spec (.of k) ⟶ G // p ≫ f = 𝟙 _}) : Finite G := by
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have h1 : (closedPoints G).Finite := Set.finite_coe_iff.1 (Finite.of_equiv _ (pointEquivClosedPoint f))
  have h2 : IsClosed (closedPoints G) := by
    rw [← Set.biUnion_of_singleton (closedPoints G)]
    exact h1.isClosed_biUnion fun x hx => hx
  have h3 : closedPoints G = Set.univ := by rw [← h2.closure_eq, closure_closedPoints]
  exact Set.finite_univ_iff.1 (h3 ▸ h1)

theorem isFinite_of_points {k : Type} [Field k] [IsAlgClosed k] {G : Scheme.{0}} (f : G ⟶ Spec (.of k)) [IsProper f]
    (h : Finite {p : Spec (.of k) ⟶ G // p ≫ f = 𝟙 _}) : IsFinite f := by
  have := finite_of_points f h
  have : LocallyQuasiFinite f := .of_finite_preimage_singleton f fun _ => Set.toFinite _
  exact .of_isProper_of_locallyQuasiFinite f

theorem closedPoints_subsingleton {X : Type} [TopologicalSpace X] [IrreducibleSpace X] (h : topologicalKrullDim X = 0) : (closedPoints X).Subsingleton := by
  intro x hx y _
  let a : TopologicalSpace.IrreducibleCloseds X := ⟨{x}, isIrreducible_singleton, hx⟩
  let b : TopologicalSpace.IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have h1 : IsMax a := Order.krullDim_nonpos_iff_forall_isMax.1 h.le a
  have h2 : b ≤ a := h1 (show a ≤ b from Set.subset_univ _)
  exact (show y ∈ ({x} : Set X) from h2 (Set.mem_univ y)).symm

theorem finite_points_of_dim_zero {k : Type} [Field k] [IsAlgClosed k] {G : Scheme.{0}} (f : G ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace G]
    (h : topologicalKrullDim G = 0) : Finite {p : Spec (.of k) ⟶ G // p ≫ f = 𝟙 _} := by
  have : Finite (closedPoints G) := (closedPoints_subsingleton h).finite
  exact Finite.of_equiv _ (pointEquivClosedPoint f).symm

theorem isDominant_of_points {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of K)) {N W : Scheme.{0}} (f : N ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (e : W ⟶ N) (h : ∀ y : Spec (.of Ω) ⟶ N, y ≫ f = s → ∃ w, w ≫ e = y) : IsDominant e := by
  have : Surjective s := ⟨fun x => ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  have : JacobsonSpace ↥(pullback f s) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f s)
  have h1 : Dense (closedPoints ↥(pullback f s)) := dense_iff_closure_eq.2 closure_closedPoints
  have h2 : Dense (pullback.fst f s '' closedPoints ↥(pullback f s)) :=
    (pullback.fst f s).surjective.denseRange.dense_image (pullback.fst f s).continuous h1
  refine ⟨h2.mono ?_⟩
  rintro _ ⟨x, hx', rfl⟩
  have hx : IsClosed {x} := hx'
  obtain ⟨w, hw⟩ := h (pointOfClosedPoint (pullback.snd f s) x hx ≫ pullback.fst f s) (by
    rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc])
  let a : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  refine ⟨w a, ?_⟩
  rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]

section
variable {K : Type} [Field K]

theorem one_left (A : AbelianVariety K) (T : Over (Spec (.of K))) :
    (1 : T ⟶ A.X).left = T.hom ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X).left :=
  (congrArg (fun z : T ⟶ A.X => z.left) (MonObj.comp_one (Over.homMk T.hom (Category.comp_id _) : T ⟶ Over.mk (𝟙 (Spec (.of K)))))).symm

theorem mem_kernel_iff {A B : AbelianVariety K} (φ : A.X ⟶ B.X) (T : Over (Spec (.of K))) (x : T ⟶ A.X) :
    (∃ t, t ≫ pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left = x.left) ↔ x ≫ φ = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : t ≫ pullback.snd φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left = T.hom := by
      have h2 := Over.w (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X)
      have h3 := t ≫= pullback.condition (f := φ.left) (g := (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left) =≫ B.X.hom
      rw [Category.assoc, Category.assoc, h2, Over.w φ, ← Category.assoc, ht, Over.w x] at h3
      exact (h3.trans (congrArg (t ≫ ·) (Category.comp_id _))).symm
    refine Over.OverMorphism.ext ?_
    rw [one_left, ← h1, Category.assoc, ← pullback.condition, ← Category.assoc, ht]
    rfl
  · intro h
    refine ⟨pullback.lift x.left T.hom ?_, pullback.lift_fst _ _ _⟩
    exact (congrArg (fun z : T ⟶ B.X => z.left) h).trans (one_left B T)

theorem kernel_isSubgroupScheme (A B : AbelianVariety K) (φ : A.X ⟶ B.X) (hφ : IsMonHom φ) :
    IsSubgroupScheme A (pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left) := by
  have : IsClosedImmersion (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left := by
    have : IsClosedImmersion ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left ≫ B.X.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of K))))
    exact .of_comp _ B.X.hom
  refine ⟨inferInstance, fun T => ⟨(mem_kernel_iff φ T 1).2 (MonObj.one_comp φ), fun x y hx hy => (mem_kernel_iff φ T _).2 ?_⟩⟩
  rw [MonObj.mul_comp, GrpObj.inv_comp, (mem_kernel_iff φ T x).1 hx, (mem_kernel_iff φ T y).1 hy, inv_one, _root_.mul_one]

theorem isClosedImmersion_of_isReduced (A B : AbelianVariety K) (φ : A.X ⟶ B.X) (hφ : IsMonHom φ) (h : ∀ y : A.BarPt, y ≫ φ = 1 → y = 1)
    [IsReduced (pullback φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left)] : IsClosedImmersion φ.left := by
  obtain ⟨hκ, hG⟩ := kernel_isSubgroupScheme A B φ hφ
  have hm := mem_kernel_iff φ
  generalize pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left = κ at hκ hG hm
  obtain ⟨e, he⟩ := (hG (Over.mk (𝟙 _))).1
  have : IsDominant e := isDominant_of_points (specAlong (algebraMap K (AlgebraicClosure K))).hom (κ ≫ A.X.hom) e fun y hy => by
    have h1 := h (Over.homMk (y ≫ κ) ((Category.assoc _ _ _).trans hy)) ((hm _ _).1 ⟨y, rfl⟩)
    refine ⟨(specAlong (algebraMap K (AlgebraicClosure K))).hom, ?_⟩
    rw [← cancel_mono κ, Category.assoc, he]
    exact ((congrArg (fun z : A.BarPt => z.left) h1).trans (one_left A _)).symm
  have h2 := Over.w (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X)
  have h3 : κ = (κ ≫ A.X.hom) ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X).left := by
    refine ext_of_isDominant_of_isSeparated A.X.hom ?_ e ?_
    · rw [Category.assoc, h2]
      exact (Category.comp_id _).symm
    · rw [← Category.assoc, ← Category.assoc, he, h2]
      exact (Category.id_comp _).symm
  have h4 : ∀ (T : Over (Spec (.of K))) (x : T ⟶ A.X), x ≫ φ = 1 → x = 1 := fun T x hx => by
    obtain ⟨t, ht⟩ := (hm T x).2 hx
    refine Over.OverMorphism.ext ?_
    rw [one_left, ← Over.w x, ← ht, Category.assoc, Category.assoc, ← Category.assoc κ, ← h3]
  have : Mono φ := ⟨fun {T} x y hxy => mul_inv_eq_one.1 (h4 T _ (by rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]))⟩
  have : Mono φ.left := inferInstanceAs (Mono ((Over.forget _).map φ))
  have : IsProper (φ.left ≫ B.X.hom) := by rw [Over.w φ]; infer_instance
  have : IsProper φ.left := .of_comp φ.left B.X.hom
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩

theorem subgroup_closed {A : AbelianVariety K} {G : Scheme.{0}} {κ : G ⟶ A.X.left} (h : IsSubgroupScheme A κ) (T : Over (Spec (.of K))) (x : T ⟶ A.X) (hx : ∃ t, t ≫ κ = x.left) :
    (∃ t, t ≫ κ = (x⁻¹).left) ∧ ∀ y : T ⟶ A.X, (∃ t, t ≫ κ = y.left) → ∃ t, t ≫ κ = (y * x).left := by
  have h1 := (h.2 T).2 1 x (h.2 T).1 hx
  rw [_root_.one_mul] at h1
  refine ⟨h1, fun y hy => ?_⟩
  have h2 := (h.2 T).2 y x⁻¹ hy h1
  rwa [inv_inv] at h2

theorem dim_eq_zero (hc : St_count) [IsAlgClosed K] {A C : AbelianVariety K} (j : C.X ⟶ A.X) (hj : IsMonHom j) [Mono j.left] (ℓ g : ℕ) (hℓ : ℓ.Prime) (hK : (ℓ : K) ≠ 0)
    (hg : SmoothOfRelativeDimension g C.X.hom) (P : A.Pt → Prop) (hP : ∀ y : C.Pt, P (y ≫ j)) (h : Finite {x : A.Pt // P x ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1}) : g = 0 := by
  by_contra hg0
  let e : C.Pt →* A.Pt := MonoidHom.mk' (· ≫ j) fun a b => MonObj.mul_comp a b j
  have h1 : ∀ m : ℕ, (ℓ ^ m) ^ (2 * g) ≤ Nat.card {x : A.Pt // P x ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1} := fun m => by
    rw [← hc K K (algebraMap K K) C g (ℓ ^ m) hg (by exact_mod_cast pow_ne_zero m hK)]
    refine Nat.card_le_card_of_injective (fun y => ⟨e y.1, hP y.1, m, by rw [← map_pow, y.2, map_one]⟩) fun a b hab => Subtype.ext (Over.OverMorphism.ext ?_)
    rw [← cancel_mono j.left]
    exact congrArg (fun z : {x : A.Pt // P x ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1} => z.1.left) hab
  generalize Nat.card {x : A.Pt // P x ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1} = N at h1
  have h2 : N < ℓ ^ N := Nat.lt_pow_self hℓ.one_lt
  have h3 : ℓ ^ N ≤ (ℓ ^ N) ^ (2 * g) := Nat.le_self_pow (by omega) _
  have := h1 N
  omega
end

end MainClauses.AbelianCuspForms.PGroups
