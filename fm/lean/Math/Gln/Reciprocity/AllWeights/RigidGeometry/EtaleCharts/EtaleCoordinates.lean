import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.AdmissibleBlowup

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Charts

theorem away_padic : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine IsLocalization.Away.mk _ (by rw [map_natCast]; exact hp.isUnit) (fun s => ?_)
    fun a b h => ⟨0, by rw [IsFractionRing.injective ℤ_[p] ℚ_[p] h]⟩
  obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) s
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨b.valuation, a * ↑(PadicInt.unitCoeff hb0)⁻¹, ?_⟩
  have e : (p : ℤ_[p]) ^ b.valuation = b * ↑(PadicInt.unitCoeff hb0)⁻¹ := by
    rw [Units.eq_mul_inv_iff_mul_eq, mul_comm]
    exact (PadicInt.unitCoeff_spec hb0).symm
  rw [← map_pow, e, map_mul, map_mul, ← mul_assoc]
  exact congrArg (· * _) h

theorem exists_coordinates {d : ℕ} {T : Type} [CommRing T] [Algebra ℤ_[p] T]
    (h : (algebraMap ℤ_[p] T).IsStandardSmoothOfRelativeDimension d) :
    ∃ x : Fin d → T, (MvPolynomial.aeval (R := ℤ_[p]) x).toRingHom.Etale := by
  obtain ⟨g, hC, hg⟩ := h.exists_etale_mvPolynomial
  refine ⟨fun i => g (MvPolynomial.X i), ?_⟩
  convert hg
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
  · simpa using (RingHom.congr_fun hC r).symm
  · simp

theorem locallyFramed_of_locally {d : ℕ} {S : Type} [CommRing S] [Algebra ℤ_[p] S] (ft : Algebra.FiniteType ℤ_[p] S)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap ℤ_[p] (Localization.Away (p : S)))) :
    LocallyFramed p d S := by
  obtain ⟨s, top, hs⟩ := (RingHom.locally_iff_finite _ _).1 h
  let t : Fin s.card → Localization.Away (p : S) := fun l => (s.equivFin.symm l).1
  let f : Fin s.card → S := fun l => (IsLocalization.Away.sec (p : S) (t l)).1
  have ass (l) : Associated (algebraMap S _ (f l)) (t l) := IsLocalization.Away.associated_sec_fst (p : S) (t l)
  have one : algebraMap S (Localization.Away (p : S)) 1 ∈ (Ideal.span (Set.range f)).map (algebraMap S (Localization.Away (p : S))) := by
    rw [map_one, ← Ideal.eq_top_iff_one, eq_top_iff, ← top, Ideal.span_le]
    intro y hy
    have : y = t (s.equivFin ⟨y, hy⟩) := by simp [t]
    rw [this]
    exact Ideal.mem_of_dvd _ (ass _).dvd (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (p : S)) _ _ _).1 one
  refine ⟨ft, s.card, b, f, by simpa using hb, fun l => exists_coordinates ?_⟩
  have : IsLocalization.Away ((p : S) * f l) (Localization.Away (t l)) :=
    IsLocalization.Away.mul_of_associated (p : S) (f l) (t l) (ass l)
  let e := IsLocalization.algEquiv (Submonoid.powers ((p : S) * f l)) (Localization.Away (t l)) (Localization.Away ((p : S) * f l))
  convert RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ e.toRingEquiv (hs (t l) (s.equivFin.symm l).2)
  ext a
  exact (e.commutes (algebraMap ℤ_[p] S a)).symm

variable {ι : Type} [Finite ι] {R : ι → Type} [∀ i, CommRing (R i)]

theorem eq_desc {X : Scheme.{0}} (w : Spec (.of (∀ i, R i)) ⟶ X) : w = inv (sigmaSpec fun i => CommRingCat.of (R i)) ≫
    Sigma.desc fun i => Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w := by
  rw [IsIso.eq_inv_comp]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [ι_sigmaSpec_assoc, Sigma.ι_desc]

theorem of_pi (P : MorphismProperty Scheme.{0}) {Q : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop}
    [HasRingHomProperty P Q] {X : Scheme.{0}} (w : Spec (.of (∀ i, R i)) ⟶ X)
    (h : ∀ i, P (Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w)) : P w := by
  rw [eq_desc w, P.cancel_left_of_respectsIso]
  exact IsZariskiLocalAtSource.sigmaDesc h

theorem of_iso (P : MorphismProperty Scheme.{0}) {Q : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop}
    [HasRingHomProperty P Q] {X Y Z : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (w : Y ⟶ Z) (h : P (e ≫ w)) : P w :=
  (P.cancel_left_of_respectsIso e w).1 h

theorem exists_equiv (p : ℕ) : ∃ e : Localization.Away (p : ∀ i, R i) ≃+* ∀ i, Localization.Away (p : R i),
    ∀ (a : ∀ i, R i) i, e (algebraMap _ _ a) i = algebraMap _ _ (a i) := by
  have (i : ι) : IsLocalization ((Submonoid.powers (p : ∀ i, R i)).map (Pi.evalRingHom R i)) (Localization.Away (p : R i)) := by
    rw [Submonoid.map_powers]
    exact Localization.isLocalization
  refine ⟨RingEquiv.ofBijective _ (IsLocalization.bijective_lift_piRingHom_algebraMap_comp_piEvalRingHom R
    (fun i => Localization.Away (p : R i)) _ (Submonoid.powers (p : ∀ i, R i))), fun a i => ?_⟩
  rw [RingEquiv.ofBijective_apply, IsLocalization.lift_eq]
  rfl

theorem etale_pi {A : Type} [CommRing A] {g : A →+* ∀ i, R i} (h : ∀ i, ((Pi.evalRingHom R i).comp g).Etale) : g.Etale := by
  refine (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom g)).1 (of_pi @Etale _ fun i => ?_)
  rw [← Spec.map_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 (h i)

theorem framed_pi {d : ℕ} [∀ i, Algebra ℤ_[p] (R i)] (h : ∀ i, Framed p d (R i)) : Framed p d (∀ i, R i) := by
  have (i : ι) : Algebra.FinitePresentation ℤ_[p] (R i) := Algebra.FinitePresentation.of_finiteType.1 (h i).1
  refine ⟨inferInstance, ?_⟩
  choose x hx using fun i => (h i).2
  obtain ⟨e, he⟩ := exists_equiv (R := R) p
  refine ⟨fun j => e.symm fun i => x i j, ?_⟩
  have : (MvPolynomial.aeval (R := ℤ_[p]) fun j i => x i j).toRingHom.Etale := etale_pi fun i => by
    convert hx i
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_ <;> simp
  convert RingHom.Etale.respectsIso.left _ e.symm this
  refine MvPolynomial.ringHom_ext (fun r => e.injective (funext fun i => ?_)) fun j => ?_
  · simpa [← IsScalarTower.algebraMap_apply] using he (algebraMap ℤ_[p] _ r) i
  · simp

end Charts

theorem locallyFramed_of_smooth {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} [LocallyOfFiniteType f]
    (sm : SmoothOfRelativeDimension d (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))))
    {S : Type} [CommRing S] [Algebra ℤ_[p] S] (j : Spec (.of S) ⟶ X) [IsOpenImmersion j]
    (base : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] S))) : LocallyFramed p d S := by
  have := Charts.away_padic (p := p)
  have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] S))) := base ▸ inferInstance
  refine Charts.locallyFramed_of_locally
    (RingHom.finiteType_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 ft)) ?_
  have hu : IsUnit (algebraMap ℤ_[p] (Localization.Away (p : S)) p) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : S)) (p : S)
  let q := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
  have : IsOpenImmersion q := IsOpenImmersion.of_isLocalization (p : ℤ_[p])
  let a := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (p : S))))
  have : IsOpenImmersion a := IsOpenImmersion.of_isLocalization (p : S)
  let g := Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (S := ℚ_[p]) (p : ℤ_[p]) hu))
  have gq : g ≫ q = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (Localization.Away (p : S)))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
  have sq : (a ≫ j) ≫ f = g ≫ q := by
    rw [gq, Category.assoc, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have : IsOpenImmersion (pullback.lift _ _ sq ≫ pullback.fst f q) := by
    rw [pullback.lift_fst]
    infer_instance
  have := IsOpenImmersion.of_comp (pullback.lift _ _ sq) (pullback.fst f q)
  have : SmoothOfRelativeDimension (0 + (d + 0)) (pullback.lift _ _ sq ≫ pullback.snd f q ≫ q) := inferInstance
  rw [pullback.lift_snd_assoc, gq, zero_add, add_zero] at this
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).1 this

structure IsPatch (d : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (v : Spec (.of R) ⟶ X) : Prop where
  base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] R))
  framed : Framed p d R
  etale : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (p : R)))) ≫ v)

theorem IsPatch.pi {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} {ι : Type} [Finite ι] {R : ι → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra ℤ_[p] (R i)] {v : ∀ i, Spec (.of (R i)) ⟶ X} (h : ∀ i, IsPatch d f (v i)) :
    ∃ w : Spec (.of (∀ i, R i)) ⟶ X, IsPatch d f w ∧ ∀ i, Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w = v i := by
  let w : Spec (.of (∀ i, R i)) ⟶ X := inv (sigmaSpec fun i => CommRingCat.of (R i)) ≫ Sigma.desc v
  have hw (i : ι) : Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w = v i := by
    rw [← ι_sigmaSpec fun i => CommRingCat.of (R i), Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]
  refine ⟨w, ⟨?_, Charts.framed_pi fun i => (h i).framed, ?_⟩, hw⟩
  · rw [Charts.eq_desc (w ≫ f), Charts.eq_desc (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (∀ i, R i))))]
    congr 2
    funext i
    rw [← Category.assoc, hw, (h i).base, ← Spec.map_comp]
    rfl
  · obtain ⟨e, he⟩ := Charts.exists_equiv (R := R) p
    refine Charts.of_iso @Etale (Spec.map e.toCommRingCatIso.hom) _ (Charts.of_pi @Etale _ fun i => ?_)
    have := (h i).etale
    rw [← hw, ← Spec.map_comp_assoc] at this
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    convert this using 3
    ext a
    exact he a i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
