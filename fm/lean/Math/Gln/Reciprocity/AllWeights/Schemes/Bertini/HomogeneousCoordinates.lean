import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

attribute [local instance] MvPolynomial.gradedAlgebra


abbrev Space (R : Type) [CommRing R] (N : ℕ) : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)

abbrev Space.π (R : Type) [CommRing R] (N : ℕ) : Space R N ⟶ Spec (.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))

variable {R : Type} [CommRing R] {N : ℕ} {B C : CommRingCat.{0}}

theorem X_mem (i : Fin (N + 1)) : MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 := MvPolynomial.isHomogeneous_X R i

def ratio (i l : Fin (N + 1)) : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) :=
  Away.mk _ (X_mem i) 1 (MvPolynomial.X l) (X_mem l)

def HasCoords (g : Spec B ⟶ Space R N) (a : Fin (N + 1) → B) : Prop :=
  ∃ (i : Fin (N + 1)) (ψ : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) →+* B),
    g = Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos ∧ IsUnit (a i) ∧ ∀ l, ψ (ratio i l) * a i = a l

namespace HomogeneousCoordinates

open MvPolynomial

section

variable {S : Type} [CommRing S]

def const (f : MvPolynomial (Fin (N + 1)) R) : R →+* Away (homogeneousSubmodule (Fin (N + 1)) R) f :=
  (algebraMap (homogeneousSubmodule (Fin (N + 1)) R 0) _).comp (algebraMap R _)

theorem val_const (f : MvPolynomial (Fin (N + 1)) R) (r : R) : (const f r).val = algebraMap _ (Localization.Away f) (MvPolynomial.C r : MvPolynomial (Fin (N + 1)) R) := rfl

def lift (φ : MvPolynomial (Fin (N + 1)) R →+* S) (f : MvPolynomial (Fin (N + 1)) R) (unit : IsUnit (φ f)) :
    Away (homogeneousSubmodule (Fin (N + 1)) R) f →+* S :=
  (IsLocalization.Away.lift f unit).comp (algebraMap _ (Localization.Away f))

variable {φ : MvPolynomial (Fin (N + 1)) R →+* S} {f : MvPolynomial (Fin (N + 1)) R}

theorem lift_const (unit : IsUnit (φ f)) (r : R) : lift φ f unit (const f r) = φ (MvPolynomial.C r) := by
  rw [lift, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_const, IsLocalization.Away.lift_eq]

theorem lift_mk (unit : IsUnit (φ f)) {d : ℕ} (hf : f ∈ homogeneousSubmodule (Fin (N + 1)) R d) (n : ℕ) (x : MvPolynomial (Fin (N + 1)) R)
    (hx : x ∈ homogeneousSubmodule (Fin (N + 1)) R (n • d)) : lift φ f unit (Away.mk _ hf n x hx) * φ f ^ n = φ x := by
  rw [lift, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk, ← map_pow,
    ← IsLocalization.Away.lift_eq (S := Localization.Away f) f unit (f ^ n), ← map_mul, Localization.mk_eq_mk',
    ← IsLocalization.Away.lift_eq (S := Localization.Away f) f unit x]
  congr 1
  exact IsLocalization.mk'_spec (Localization.Away f) x (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

theorem lift_awayMap {g x : MvPolynomial (Fin (N + 1)) R} {d e : ℕ} (hf : f ∈ homogeneousSubmodule (Fin (N + 1)) R d)
    (hg : g ∈ homogeneousSubmodule (Fin (N + 1)) R e) (hx : x = f * g) (unit : IsUnit (φ f)) (unit' : IsUnit (φ x)) :
    (lift φ x unit').comp (awayMap _ hg hx) = lift φ f unit := by
  refine RingHom.ext fun y => ?_
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ hf y
  rw [RingHom.comp_apply, awayMap_mk]
  refine (unit'.pow n).mul_right_cancel ?_
  rw [lift_mk, map_mul, map_pow, ← lift_mk unit hf n s hs, hx, map_mul, mul_pow, mul_assoc]

theorem eval₂_scale {F : MvPolynomial (Fin (N + 1)) R} {m : ℕ} (form : F.IsHomogeneous m) (ρ : R →+* S) (a : Fin (N + 1) → S) (u : S) :
    F.eval₂ ρ (fun l => a l * u) = F.eval₂ ρ a * u ^ m := by
  rw [eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hm : ∑ l, s l = m := by
    rw [← Finsupp.degree_eq_sum]
    by_contra ne
    exact mem_support_iff.mp hs (form.coeff_eq_zero ne)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm, mul_assoc]

theorem eval₂_ratio (i : Fin (N + 1)) (n : ℕ) (F : MvPolynomial (Fin (N + 1)) R) (hF : F ∈ homogeneousSubmodule (Fin (N + 1)) R (n • 1)) :
    F.eval₂ (const _) (ratio i) = Away.mk _ (X_mem i) n F hF := by
  have form : F.IsHomogeneous n := by simpa using hF
  have unit : IsUnit (algebraMap _ (Localization.Away (X i : MvPolynomial (Fin (N + 1)) R)) (X i : MvPolynomial (Fin (N + 1)) R)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have spec (n : ℕ) (F : MvPolynomial (Fin (N + 1)) R) (hF : F ∈ homogeneousSubmodule (Fin (N + 1)) R (n • 1)) :
      (Away.mk _ (X_mem i) n F hF).val * algebraMap _ _ (X i : MvPolynomial (Fin (N + 1)) R) ^ n = algebraMap _ _ F := by
    rw [Away.val_mk, Localization.mk_eq_mk', ← map_pow]
    exact IsLocalization.mk'_spec _ F (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) R))
  apply val_injective
  refine (unit.pow n).mul_right_cancel ?_
  rw [spec, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, ← eval₂_scale form]
  conv_rhs => rw [← eval₂_eta F, eval₂_comp_left]
  congr 1
  funext l
  have := spec 1 (X l) (X_mem l)
  rw [pow_one] at this
  exact this

theorem map_mk {i : Fin (N + 1)} {ψ : Away (homogeneousSubmodule (Fin (N + 1)) R) (X i) →+* S} {a : Fin (N + 1) → S}
    (h : ∀ l, ψ (ratio i l) * a i = a l) (n : ℕ) (F : MvPolynomial (Fin (N + 1)) R) (hF : F ∈ homogeneousSubmodule (Fin (N + 1)) R (n • 1)) :
    ψ (Away.mk _ (X_mem i) n F hF) * a i ^ n = F.eval₂ (ψ.comp (const _)) a := by
  have form : F.IsHomogeneous n := by simpa using hF
  rw [← eval₂_ratio, eval₂_comp_left, ← eval₂_scale form]
  congr 1
  exact funext h

theorem unit_eval (ρ : R →+* S) {a : Fin (N + 1) → S} {i : Fin (N + 1)} (unit : IsUnit (a i)) : IsUnit (eval₂Hom ρ a (X i)) := by
  simpa using unit

theorem eq_lift {i : Fin (N + 1)} {ψ : Away (homogeneousSubmodule (Fin (N + 1)) R) (X i) →+* S} {a : Fin (N + 1) → S}
    (unit : IsUnit (a i)) (h : ∀ l, ψ (ratio i l) * a i = a l) : ψ = lift (eval₂Hom (ψ.comp (const _)) a) (X i) (unit_eval _ unit) := by
  refine RingHom.ext fun y => ?_
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ (X_mem i) y
  refine (unit.pow n).mul_right_cancel ?_
  have := lift_mk (unit_eval (ψ.comp (const _)) unit) (X_mem i) n s hs
  rw [eval₂Hom_X'] at this
  rw [map_mk h, this]
  rfl

theorem lift_ratio (ρ : R →+* S) {a : Fin (N + 1) → S} {i : Fin (N + 1)} (unit : IsUnit (a i)) (l : Fin (N + 1)) :
    lift (eval₂Hom ρ a) (X i) (unit_eval ρ unit) (ratio i l) * a i = a l := by
  have := lift_mk (unit_eval ρ unit) (X_mem i) 1 (X l) (X_mem l)
  rw [eval₂Hom_X', eval₂Hom_X', pow_one] at this
  exact this

end

theorem ratio_self (i : Fin (N + 1)) : (ratio i i : Away (homogeneousSubmodule (Fin (N + 1)) R) (X i)) = 1 := by
  apply val_injective
  rw [ratio, Away.val_mk, val_one]
  simp only [pow_one]
  exact Localization.mk_self (⟨X i, 1, pow_one _⟩ : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) R))

theorem chart_π (i : Fin (N + 1)) (ψ : Away (homogeneousSubmodule (Fin (N + 1)) R) (X i) →+* B) :
    (Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι _ (X i) (X_mem i) one_pos) ≫ Space.π R N =
      Spec.map (CommRingCat.ofHom (ψ.comp (const _))) := by
  rw [Category.assoc, Space.π, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem base_eq {i : Fin (N + 1)} {ψ : Away (homogeneousSubmodule (Fin (N + 1)) R) (X i) →+* B} {ρ : R →+* B}
    (base : (Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι _ (X i) (X_mem i) one_pos) ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ)) :
    ψ.comp (const _) = ρ := by
  rw [chart_π] at base
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective base)

theorem exists_base (s : Spec B ⟶ Spec (.of R)) : ∃ ρ : R →+* B, s = Spec.map (CommRingCat.ofHom ρ) := by
  obtain ⟨ρ, rfl⟩ := Spec.map_surjective s
  exact ⟨ρ.hom, rfl⟩

theorem eq_chart {g : Spec B ⟶ Space R N} {a : Fin (N + 1) → B} (h : HasCoords g a) {ρ : R →+* B}
    (base : g ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ)) {j : Fin (N + 1)} (unit : IsUnit (a j)) :
    g = Spec.map (CommRingCat.ofHom (lift (eval₂Hom ρ a) (X j) (unit_eval ρ unit))) ≫ Proj.awayι _ (X j) (X_mem j) one_pos := by
  obtain ⟨i, ψ, rfl, unit', h⟩ := h
  obtain rfl := base_eq base
  have both : IsUnit (eval₂Hom (ψ.comp (const _)) a (X i * X j)) := by
    rw [map_mul]
    exact (unit_eval _ unit').mul (unit_eval _ unit)
  have e : ψ = _ := (eq_lift unit' h).trans (lift_awayMap (X_mem i) (X_mem j) rfl _ both).symm
  rw [← lift_awayMap (X_mem j) (X_mem i) (mul_comm _ _) _ both]
  conv_lhs => rw [e]
  rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

theorem mem_basicOpen {g : Spec B ⟶ Space R N} {a : Fin (N + 1) → B} (h : HasCoords g a) {ρ : R →+* B}
    (base : g ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ))
    {F : MvPolynomial (Fin (N + 1)) R} {m : ℕ} (form : F.IsHomogeneous m) (pos : 0 < m) (z : Spec B) :
    g z ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) R) F ↔ F.eval₂ ρ a ∉ z.asIdeal := by
  obtain ⟨i, ψ, rfl, unit, h⟩ := h
  obtain rfl := base_eq base
  have hF : F ∈ homogeneousSubmodule (Fin (N + 1)) R m := form
  have e : ψ (Away.isLocalizationElem (X_mem i) hF) * a i ^ m = F.eval₂ (ψ.comp (const _)) a := by
    rw [map_mk h, pow_one]
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage, Proj.awayι_preimage_basicOpen _ (X_mem i) one_pos hF pos, ← e,
    Ideal.mul_unit_mem_iff_mem _ (unit.pow m)]
  rfl

theorem exists_chart (x : Space R N) : ∃ i, x ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) R) (X i) := by
  have top : Algebra.adjoin (homogeneousSubmodule (Fin (N + 1)) R 0) (Set.range (X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)) = ⊤ := by
    refine top_le_iff.mp fun F _ => ?_
    induction F using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, isHomogeneous_C _ r⟩ : homogeneousSubmodule (Fin (N + 1)) R 0)
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p l hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨l, rfl⟩)
  exact TopologicalSpace.Opens.mem_iSup.mp ((Proj.iSup_basicOpen_eq_top' _ _ (fun l => ⟨1, X_mem l⟩) top).ge (Set.mem_univ x))

theorem coords_of_chart (g : Spec B ⟶ Space R N) (i : Fin (N + 1))
    (h : ∀ z, g z ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) R) (X i)) : ∃ a, HasCoords g a := by
  have range : Set.range g ⊆ Set.range (Proj.awayι (homogeneousSubmodule (Fin (N + 1)) R) (X i) (X_mem i) one_pos) := by
    rintro _ ⟨z, rfl⟩
    have := h z
    rw [← Proj.opensRange_awayι _ _ (X_mem i) one_pos] at this
    exact this
  obtain ⟨ψ, hψ⟩ := exists_base (IsOpenImmersion.lift _ g range)
  refine ⟨fun l => ψ (ratio i l), i, ψ, ?_, ?_, fun l => ?_⟩
  · rw [← hψ, IsOpenImmersion.lift_fac]
  · simp [ratio_self]
  · simp [ratio_self]

end HomogeneousCoordinates

open HomogeneousCoordinates

variable {g g' : Spec B ⟶ Space R N} {a a' : Fin (N + 1) → B}

theorem HasCoords.unit (h : HasCoords g a) : ∃ i, IsUnit (a i) := by
  obtain ⟨i, -, -, unit, -⟩ := h
  exact ⟨i, unit⟩

theorem HasCoords.comp (h : HasCoords g a) (φ : B ⟶ C) : HasCoords (Spec.map φ ≫ g) fun l => φ.hom (a l) := by
  obtain ⟨i, ψ, rfl, unit, h⟩ := h
  refine ⟨i, φ.hom.comp ψ, ?_, unit.map _, fun l => ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [RingHom.comp_apply, ← map_mul, h]

theorem HasCoords.scale (h : HasCoords g a) {u : B} (hu : IsUnit u) : HasCoords g fun l => u * a l := by
  obtain ⟨i, ψ, rfl, unit, h⟩ := h
  refine ⟨i, ψ, rfl, hu.mul unit, fun l => ?_⟩
  rw [mul_left_comm, h]

theorem HasCoords.ext (h : HasCoords g a) (h' : HasCoords g' a) (base : g ≫ Space.π R N = g' ≫ Space.π R N) : g = g' := by
  obtain ⟨ρ, hρ⟩ := exists_base (g' ≫ Space.π R N)
  obtain ⟨i, unit⟩ := h.unit
  exact (eq_chart h (base.trans hρ) unit).trans (eq_chart h' hρ unit).symm

theorem exists_of_coords (s : Spec B ⟶ Spec (.of R)) {i} (unit : IsUnit (a i)) : ∃ g, HasCoords g a ∧ g ≫ Space.π R N = s := by
  obtain ⟨ρ, rfl⟩ := exists_base s
  refine ⟨_, ⟨i, _, rfl, unit, lift_ratio ρ unit⟩, ?_⟩
  rw [chart_π]
  congr 2
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply, lift_const, MvPolynomial.eval₂Hom_C]

theorem HasCoords.exists_unit (h : HasCoords g a) (h' : HasCoords g a') : ∃ u : B, IsUnit u ∧ ∀ l, a' l = u * a l := by
  obtain ⟨ρ, hρ⟩ := exists_base (g ≫ Space.π R N)
  obtain ⟨j, unit'⟩ := h'.unit
  have unit : IsUnit (a j) := by
    by_contra not
    obtain ⟨I, max, mem⟩ := exists_max_ideal_of_mem_nonunits not
    have e := HomogeneousCoordinates.mem_basicOpen h hρ (MvPolynomial.isHomogeneous_X R j) one_pos ⟨I, max.isPrime⟩
    have e' := HomogeneousCoordinates.mem_basicOpen h' hρ (MvPolynomial.isHomogeneous_X R j) one_pos ⟨I, max.isPrime⟩
    rw [MvPolynomial.eval₂_X] at e e'
    exact e.mp (e'.mpr fun mem' => max.ne_top (Ideal.eq_top_of_isUnit_mem _ mem' unit')) mem
  have e := (eq_chart h hρ unit).symm.trans (eq_chart h' hρ unit')
  rw [cancel_mono] at e
  have e' : HomogeneousCoordinates.lift _ _ (unit_eval ρ unit) = HomogeneousCoordinates.lift _ _ (unit_eval ρ unit') := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  obtain ⟨v, hv⟩ := unit.exists_right_inv
  refine ⟨a' j * v, unit'.mul (IsUnit.of_mul_eq_one_right _ hv), fun l => ?_⟩
  have h1 := lift_ratio ρ unit l
  have h2 := lift_ratio ρ unit' l
  rw [e'] at h1
  linear_combination (a' j * v) * h1 - h2 - (HomogeneousCoordinates.lift _ _ (unit_eval ρ unit') (ratio j l) * a' j) * hv

theorem exists_coords_field {K : Type} [Field K] (g : Spec (.of K) ⟶ Space R N) : ∃ a, HasCoords g a := by
  obtain ⟨i, hi⟩ := exists_chart (g default)
  exact coords_of_chart g i fun z => by rwa [Subsingleton.elim z default]

theorem exists_coords_near {T : Scheme.{0}} (e : T ⟶ Space R N) (x : T) :
    ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ T) (a : Fin (N + 1) → B), IsOpenImmersion j ∧ x ∈ Set.range j ∧ HasCoords (j ≫ e) a := by
  obtain ⟨i, hi⟩ := exists_chart (e x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, le⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((e ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) : T.Opens) : Set T) from hi) (TopologicalSpace.Opens.isOpen _)
  have hU : IsAffineOpen U := hU
  obtain ⟨a, ha⟩ := coords_of_chart (hU.fromSpec ≫ e) i fun z => by
    rw [Scheme.Hom.comp_apply]
    exact le (hU.range_fromSpec ▸ ⟨z, rfl⟩)
  exact ⟨_, hU.fromSpec, a, inferInstance, hU.range_fromSpec ▸ hx, ha⟩

theorem HasCoords.mem_basicOpen (h : HasCoords g a) {ρ : R →+* B} (base : g ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ))
    {F : MvPolynomial (Fin (N + 1)) R} {m : ℕ} (form : F.IsHomogeneous m) (pos : 0 < m) (z : Spec B) :
    g z ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) F ↔ F.eval₂ ρ a ∉ z.asIdeal :=
  HomogeneousCoordinates.mem_basicOpen h base form pos z

theorem exists_eval₂_ratio (i : Fin (N + 1)) (y : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) :
    ∃ F : MvPolynomial (Fin (N + 1)) R, F.eval₂ ((algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0) _).comp (algebraMap R _))
      (ratio i) = y := by
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ (X_mem i) y
  exact ⟨s, eval₂_ratio i n s hs⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
