import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties EtaleCohomologyTheory.Loc
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ fn IsAff IsAffineLineOver Contr)

namespace MainClauses.ArithmeticGeometry.Chow.FirstOrderChartsLocalClass

variable {κ : Type} [Field κ]

theorem exists_dual {R : Type} [CommRing R] (ι : κ →+* R) (e : R →+* κ) (he : ∀ c, e (ι c) = c) {f : R}
    (hf : f ∉ RingHom.ker e * RingHom.ker e) :
    ∃ g : R →+* DualNumber κ, (∀ t, (g t).fst = e t) ∧ (∀ c, g (ι c) = algebraMap κ _ c) ∧ g f ≠ 0 := by
  let := ι.toAlgebra
  obtain ⟨μ, hμ, hμ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (RingHom.ker e * RingHom.ker e).restrictScalars κ) hf inferInstance
  have sq : ∀ s t : R, μ ((s - ι (e s)) * (t - ι (e t))) = 0 := fun s t => by
    have : μ _ ∈ Submodule.map μ ((RingHom.ker e * RingHom.ker e).restrictScalars κ) :=
      Submodule.mem_map_of_mem (Ideal.mul_mem_mul (r := s - ι (e s)) (s := t - ι (e t)) (by simp [RingHom.mem_ker, he]) (by simp [RingHom.mem_ker, he]))
    rwa [hμ', Submodule.mem_bot] at this
  have sm : ∀ (c : κ) (t : R), μ (ι c * t) = c * μ t := fun c t => map_smul μ c t
  refine ⟨{ toFun := fun t => (e t, μ (t - ι (e t))), map_one' := ?_, map_mul' := fun s t => ?_, map_zero' := ?_, map_add' := fun s t => ?_ },
    fun t => rfl, fun c => ?_, fun h => ?_⟩
  · refine TrivSqZeroExt.ext (map_one e) ?_
    show μ (1 - ι (e 1)) = 0
    simp
  · refine TrivSqZeroExt.ext (map_mul e s t) (Eq.trans ?_ (DualNumber.snd_mul _ _).symm)
    show μ (s * t - ι (e (s * t))) = e s * μ (t - ι (e t)) + μ (s - ι (e s)) * e t
    rw [mul_comm (μ _), ← sm, ← sm, ← add_zero (μ _ + μ _), ← sq s t, ← map_add, ← map_add, map_mul, map_mul]
    congr 1
    ring
  · refine TrivSqZeroExt.ext (map_zero e) ?_
    show μ (0 - ι (e 0)) = 0
    simp
  · refine TrivSqZeroExt.ext (map_add e s t) ?_
    show μ (s + t - ι (e (s + t))) = μ (s - ι (e s)) + μ (t - ι (e t))
    rw [← map_add, map_add e, map_add ι]
    congr 1
    ring
  · refine TrivSqZeroExt.ext (he c) ?_
    show μ (ι c - ι (e (ι c))) = 0
    rw [he, sub_self, map_zero]
  · have h₁ : e f = 0 := congrArg TrivSqZeroExt.fst h
    have h₂ : μ (f - ι (e f)) = 0 := congrArg TrivSqZeroExt.snd h
    rw [h₁, map_zero, sub_zero] at h₂
    exact hμ h₂

variable {V A : Scheme.{0}}

theorem exists_point [IsAffine V] {S : CommRingCat.{0}} (g : Γ(V, ⊤) ⟶ S) : ∃ w : Spec S ⟶ V, w.appTop ≫ (Scheme.ΓSpecIso S).hom = g := by
  refine ⟨Spec.map g ≫ V.isoSpec.inv, ?_⟩
  have : V.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso _).hom = 𝟙 _ := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv]
    simp
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, reassoc_of% this]

theorem mem_sq [IsAffine V] (q : V ⟶ Sp κ) (y : Sp κ ⟶ V) (hy : y ≫ q = 𝟙 _) (f : Γ(V, ⊤))
    (h : ∀ w, IsVector q y w → fn w f = 0) : f ∈ van (y (pt κ)) * van (y (pt κ)) := by
  have hv : van (y (pt κ)) = RingHom.ker (ev y) := Ideal.ext fun t => ev_van y t
  by_contra hf
  rw [hv] at hf
  obtain ⟨g, g₁, g₂, g₃⟩ := exists_dual ((Scheme.ΓSpecIso (.of κ)).inv ≫ q.appTop).hom (ev y) (fun c => by
    show ev y (fn q ((Scheme.ΓSpecIso (.of κ)).inv c)) = c
    rw [← ev_comp, hy]
    simp [ev]) hf
  obtain ⟨w, hw⟩ := exists_point (S := .of (DualNumber κ)) (CommRingCat.ofHom g)
  refine g₃ ?_
  have := h w ⟨ext_of_isAffine ?_, ext_of_isAffine ?_⟩
  · have e : g f = (Scheme.ΓSpecIso (.of (DualNumber κ))).hom (fn w f) := (congrArg (fun k => k.hom f) hw).symm
    rw [e, this, map_zero]
  · rw [← cancel_mono (Scheme.ΓSpecIso (.of κ)).hom, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, reassoc_of% hw]
    exact CommRingCat.hom_ext (RingHom.ext g₁)
  · rw [hy, Category.comp_id, ← cancel_mono (Scheme.ΓSpecIso (.of (DualNumber κ))).hom, Scheme.Hom.comp_appTop, Category.assoc, hw,
      Scheme.ΓSpecIso_naturality, ← Iso.inv_comp_eq]
    exact CommRingCat.hom_ext (RingHom.ext g₂)

theorem contr [IsAffine V] [IsAffine A] (c b : V ⟶ A) [Etale b] (x : V) {ι : Type} (τ : ι → Γ(A, ⊤)) (hτ : van (c x) = Ideal.span (Set.range τ))
    (h : ∀ i, fn c (τ i) ∈ van x * van x) : Contr c b x := by
  show _ ≤ _
  rw [map_maximalIdeal_stalkMap_of_etale b, ← van_map x, ← van_map (c x), hτ, ← Ideal.map_mul, Ideal.map_map, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have e := Scheme.Hom.germ_stalkMap_apply c ⊤ x trivial (τ i)
  exact e ▸ Ideal.mem_map_of_mem _ (h i)

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem exists_open (d : ℕ) (x : Space κ d) : ∃ u : Sp (MvPolynomial (Fin d) κ) ⟶ Space κ d, IsOpenImmersion u ∧
    u ≫ Space.π κ d = specMapOfRingHom₂ (algebraMap κ _) ∧ x ∈ Set.range u := by
  obtain ⟨i, hi⟩ := HomogeneousCoordinates.exists_chart x
  rw [← Proj.opensRange_awayι _ _ (X_mem i) one_pos] at hi
  obtain ⟨y, rfl⟩ := hi
  let e := RingEquiv.ofBijective _ (DeRhamComparison.ProjectiveSpaceSmooth.bijective_chart κ i)
  have : IsIso (CommRingCat.ofHom e.symm.toRingHom) := e.symm.toCommRingCatIso.isIso_hom
  obtain ⟨y', hy⟩ := (Spec.map (CommRingCat.ofHom e.symm.toRingHom)).surjective y
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Proj.awayι _ _ (X_mem i) one_pos, inferInstance, ?_, y', by rw [Scheme.Hom.comp_apply, hy]⟩
  refine (HomogeneousCoordinates.chart_π (B := .of (MvPolynomial (Fin d) κ)) i e.symm.toRingHom).trans (congrArg specMapOfRingHom₂ (RingHom.ext fun r => ?_))
  exact e.symm_apply_eq.2 (MvPolynomial.eval₂Hom_C _ _ r).symm

end MainClauses.ArithmeticGeometry.Chow.FirstOrderChartsLocalClass
