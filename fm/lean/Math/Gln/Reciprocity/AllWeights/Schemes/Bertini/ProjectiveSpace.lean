import Gln.Reciprocity.AllWeights.Schemes.Bertini.HomogeneousCoordinates

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

attribute [local instance] MvPolynomial.gradedAlgebra


namespace ProjectiveSpaceGluing

theorem ext_near {X Y : Scheme.{0}} {f f' : X ⟶ Y}
    (h : ∀ x : X, ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧ j ≫ f = j ≫ f') : f = f' := by
  choose B j hj hx e using h
  exact Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X (fun x => Spec (B x)) j (fun x => ⟨x, hx x⟩) hj) _ _ e

theorem ext_affine {X Y : Scheme.{0}} {f f' : X ⟶ Y} (h : ∀ (B : CommRingCat.{0}) (j : Spec B ⟶ X), j ≫ f = j ≫ f') : f = f' :=
  ext_near fun x => ⟨_, X.affineOpenCover.f (X.affineOpenCover.idx x), X.affineOpenCover.map_prop _, X.affineOpenCover.covers x, h _ _⟩

end ProjectiveSpaceGluing

theorem exists_glue {X Y : Scheme.{0}} (Rel : ∀ B : CommRingCat.{0}, (Spec B ⟶ X) → (Spec B ⟶ Y) → Prop)
    (comp : ∀ B C (φ : B ⟶ C) g h, Rel B g h → Rel C (Spec.map φ ≫ g) (Spec.map φ ≫ h))
    (unique : ∀ B g h h', Rel B g h → Rel B g h' → h = h')
    (total : ∀ x : X, ∃ B g h, IsOpenImmersion g ∧ x ∈ Set.range g ∧ Rel B g h) : ∃ μ : X ⟶ Y, ∀ B g h, Rel B g h → g ≫ μ = h := by
  have key : ∀ {B C : CommRingCat.{0}} {g h g' h'}, Rel B g h → Rel C g' h' → ∀ {T : Scheme.{0}} (p : T ⟶ Spec B) (q : T ⟶ Spec C),
      p ≫ g = q ≫ g' → p ≫ h = q ≫ h' := by
    intro B C g h g' h' r r' T p q e
    refine ProjectiveSpaceGluing.ext_affine fun A j => ?_
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ p)
    obtain ⟨φ', hφ'⟩ := Spec.map_surjective (j ≫ q)
    have r₁ := comp _ _ φ _ _ r
    have r₂ := comp _ _ φ' _ _ r'
    rw [hφ, Category.assoc, e] at r₁
    rw [hφ', Category.assoc] at r₂
    simpa only [Category.assoc] using unique _ _ _ _ r₁ r₂
  choose B g h hg hx r using total
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X (fun x => Spec (B x)) g (fun x => ⟨x, hx x⟩) hg
  have compat : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ h x = pullback.snd _ _ ≫ h y := fun x y =>
    key (r x) (r y) _ _ pullback.condition
  have fac : ∀ x, g x ≫ 𝒰.glueMorphisms h compat = h x := fun x => 𝒰.ι_glueMorphisms h compat x
  refine ⟨𝒰.glueMorphisms h compat, fun C g' h' r' => ?_⟩
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ g') _ _ fun (x : X) => ?_
  change pullback.fst g' (g x) ≫ g' ≫ _ = pullback.fst g' (g x) ≫ h'
  rw [pullback.condition_assoc, fac x]
  exact (key r' (r x) _ _ pullback.condition).symm

variable {R R' : Type} [CommRing R] [CommRing R']

namespace ProjectiveSpaceGluing

variable {N : ℕ} {T : Scheme.{0}}

theorem exists_keep (s : T ⟶ Space R N) (t : T ⟶ Spec (.of R')) : ∃ μ : T ⟶ Space R' N, μ ≫ Space.π R' N = t ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (N + 1) → B), HasCoords (g ≫ s) a → HasCoords (g ≫ μ) a := by
  have step : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (N + 1) → B), HasCoords (g ≫ s) a →
      ∃ h : Spec B ⟶ Space R' N, HasCoords h a ∧ h ≫ Space.π R' N = g ≫ t := fun B g a ha =>
    exists_of_coords (g ≫ t) ha.unit.choose_spec
  obtain ⟨μ, hμ⟩ := exists_glue (X := T) (Y := Space R' N)
    (fun B g h => ∃ a, HasCoords (g ≫ s) a ∧ HasCoords h a ∧ h ≫ Space.π R' N = g ≫ t)
    (by
      rintro B C φ g h ⟨a, h₁, h₂, h₃⟩
      refine ⟨_, ?_, h₂.comp φ, ?_⟩
      · rw [Category.assoc]; exact h₁.comp φ
      · rw [Category.assoc, h₃, Category.assoc])
    (by
      rintro B g h h' ⟨a, h₁, h₂, h₃⟩ ⟨a', h₁', h₂', h₃'⟩
      obtain ⟨u, hu, e⟩ := h₁.exists_unit h₁'
      obtain rfl : a' = fun l => u * a l := funext e
      exact (h₂.scale hu).ext h₂' (h₃.trans h₃'.symm))
    (by
      intro x
      obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near s x
      obtain ⟨h, h₁, h₂⟩ := step B j a ha
      exact ⟨B, j, h, hj, hx, a, ha, h₁, h₂⟩)
  refine ⟨μ, ext_near fun x => ?_, fun B g a ha => ?_⟩
  · obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near s x
    obtain ⟨h, h₁, h₂⟩ := step B j a ha
    refine ⟨B, j, hj, hx, ?_⟩
    rw [← Category.assoc, hμ B j h ⟨a, ha, h₁, h₂⟩, h₂]
  · obtain ⟨h, h₁, h₂⟩ := step B g a ha
    rw [hμ B g h ⟨a, ha, h₁, h₂⟩]
    exact h₁

theorem ext_coords {u v : T ⟶ Space R' N} (w : T ⟶ Space R N) (base : u ≫ Space.π R' N = v ≫ Space.π R' N)
    (hu : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (N + 1) → B), HasCoords (g ≫ u) a → HasCoords (g ≫ w) a)
    (hv : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (N + 1) → B), HasCoords (g ≫ v) a → HasCoords (g ≫ w) a) : u = v := by
  refine ext_near fun x => ?_
  obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near u x
  refine ⟨B, j, hj, hx, ext_near fun y => ?_⟩
  obtain ⟨C, k, a', hk, hy, ha'⟩ := exists_coords_near (j ≫ v) y
  refine ⟨C, k, hk, hy, ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective k
  have h₁ := ha.comp φ
  rw [← Category.assoc] at h₁ ha'
  obtain ⟨c, hc, e⟩ := (hu _ _ _ h₁).exists_unit (hv _ _ _ ha')
  obtain rfl : a' = fun l => c * φ.hom (a l) := funext e
  rw [← Category.assoc, ← Category.assoc]
  exact (h₁.scale hc).ext ha' (by rw [Category.assoc, base, ← Category.assoc])

theorem surjective_zero (R : Type) [CommRing R] (N : ℕ) :
    Function.Surjective (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)) := by
  rintro ⟨F, hF⟩
  have h : F.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hF
  exact ⟨F.coeff 0, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h).symm⟩

end ProjectiveSpaceGluing

theorem Space.exists_isPullback (ψ : R →+* R') (N : ℕ) : ∃ m : Space R' N ⟶ Space R N,
    IsPullback m (Space.π R' N) (Space.π R N) (Spec.map (CommRingCat.ofHom ψ)) ∧
      ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ Space R' N) (a : Fin (N + 1) → B), HasCoords g a ↔ HasCoords (g ≫ m) a := by
  obtain ⟨m, w, hm⟩ := ProjectiveSpaceGluing.exists_keep (R := R') (R' := R) (𝟙 (Space R' N)) (Space.π R' N ≫ Spec.map (CommRingCat.ofHom ψ))
  simp only [Category.comp_id] at hm
  have inj : ∀ {T : Scheme.{0}} {u v : T ⟶ Space R' N}, u ≫ m = v ≫ m → u ≫ Space.π R' N = v ≫ Space.π R' N → u = v := by
    intro T u v e base
    refine ProjectiveSpaceGluing.ext_coords (u ≫ m) base (fun B g a ha => ?_) (fun B g a ha => ?_)
    · rw [← Category.assoc]; exact hm _ _ _ ha
    · rw [e, ← Category.assoc]; exact hm _ _ _ ha
  have lift : ∀ {T : Scheme.{0}} (s : T ⟶ Space R N) (t : T ⟶ Spec (.of R')),
      s ≫ Space.π R N = t ≫ Spec.map (CommRingCat.ofHom ψ) → ∃ μ : T ⟶ Space R' N, μ ≫ m = s ∧ μ ≫ Space.π R' N = t := by
    intro T s t e
    obtain ⟨μ, h₁, h₂⟩ := ProjectiveSpaceGluing.exists_keep s t
    refine ⟨μ, ProjectiveSpaceGluing.ext_coords (μ ≫ m) ?_ (fun B g a ha => ha) (fun B g a ha => ?_), h₁⟩
    · rw [Category.assoc, w, ← Category.assoc, h₁, e]
    · rw [← Category.assoc]; exact hm _ _ _ (h₂ _ _ _ ha)
  refine ⟨m, ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (lift s.fst s.snd s.condition).choose)
    (fun s => (lift s.fst s.snd s.condition).choose_spec.1) (fun s => (lift s.fst s.snd s.condition).choose_spec.2)
    (fun s μ h₁ h₂ => inj (h₁.trans (lift s.fst s.snd s.condition).choose_spec.1.symm)
      (h₂.trans (lift s.fst s.snd s.condition).choose_spec.2.symm))⟩⟩, fun B g a => ⟨hm B g a, fun ha => ?_⟩⟩
  obtain ⟨g', h₁, h₂⟩ := exists_of_coords (g ≫ Space.π R' N) ha.unit.choose_spec
  obtain rfl : g' = g := inj ((hm _ _ _ h₁).ext ha (by
    rw [Category.assoc g' m, Category.assoc g m, w, ← Category.assoc g', ← Category.assoc g, h₂])) h₂
  exact h₁

theorem Space.isProper (R : Type) [CommRing R] (N : ℕ) : IsProper (Space.π R N) := by
  haveI : IsScalarTower R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0) (MvPolynomial (Fin (N + 1)) R) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0) (MvPolynomial (Fin (N + 1)) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (ProjectiveSpaceGluing.surjective_zero R N)
  infer_instance

variable {X X' : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}

theorem IsVariety.isProper (h : IsVariety d f) : IsProper f := by
  obtain ⟨-, N, e, he, rfl⟩ := h
  haveI := Space.isProper R N
  exact inferInstanceAs (IsProper (e ≫ Space.π R N))

theorem IsVariety.baseChange (h : IsVariety d f) {ψ : R →+* R'} {f' : X' ⟶ Spec (.of R')} {p : X' ⟶ X}
    (square : IsPullback p f' f (Spec.map (CommRingCat.ofHom ψ))) : IsVariety d f' := by
  obtain ⟨smooth, N, e, he, hf⟩ := h
  obtain ⟨m, hm, -⟩ := Space.exists_isPullback ψ N
  have hf' : e ≫ Space.π R N = f := hf
  have w : (p ≫ e) ≫ Space.π R N = f' ≫ Spec.map (CommRingCat.ofHom ψ) := by rw [Category.assoc, hf', square.w]
  have top : IsPullback p (hm.lift _ _ w) e m :=
    IsPullback.of_bot (by rw [hm.lift_snd, hf']; exact square) (hm.lift_fst _ _ w).symm hm
  exact ⟨(smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback square smooth, N, hm.lift _ _ w,
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback top he, hm.lift_snd _ _ w⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
