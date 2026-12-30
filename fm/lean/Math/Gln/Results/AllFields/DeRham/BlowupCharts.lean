import Gln.Results.AllFields.DeRham.PeriodSheafDefs

set_option autoImplicit false

noncomputable section

open MvPolynomial ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime]

namespace Charts

variable (p) in
def Good (d : ℕ) {T : Type} [CommRing T] [Algebra ℤ_[p] T] (a : T) : Prop :=
  ∀ (L : Type) [CommRing L] [Algebra ℤ_[p] L] (ψ : T →ₐ[ℤ_[p]] L), ψ.toRingHom.Etale → IsUnit (ψ (p * a)) →
    ∃ x : Fin d → L, (aeval (R := ℤ_[p]) x).toRingHom.Etale

variable {d : ℕ} {T : Type} [CommRing T] [Algebra ℤ_[p] T]

theorem Good.mul {a : T} (h : Good p d a) (b : T) : Good p d (a * b) := fun L _ _ ψ hψ u =>
  h L ψ hψ (by rw [← mul_assoc, map_mul] at u; exact isUnit_of_mul_isUnit_left u)

theorem etale_trivial {A B : Type} [CommRing A] [CommRing B] [Subsingleton B] (g : A →+* B) : g.Etale := by
  letI := g.toAlgebra
  have : IsLocalization.Away (0 : A) B :=
    IsLocalization.Away.mk _ (isUnit_of_subsingleton _) (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩) fun _ _ _ => ⟨1, by simp⟩
  exact Algebra.Etale.of_isLocalizationAway (0 : A)

theorem good_zero : Good p d (0 : T) := fun L _ _ ψ _ u => by
  rw [mul_zero, map_zero, isUnit_zero_iff] at u
  have := subsingleton_of_zero_eq_one u
  exact ⟨0, etale_trivial _⟩

theorem good_of {a : T} {x : Fin d → Localization.Away ((p : T) * a)} (hx : (aeval (R := ℤ_[p]) x).toRingHom.Etale) :
    Good p d a := fun L _ _ ψ hψ u => by
  let χ : Localization.Away ((p : T) * a) →+* L := IsLocalization.Away.lift (g := ψ.toRingHom) _ u
  have hχ (s : T) : χ (algebraMap T _ s) = ψ s := IsLocalization.Away.lift_eq (g := ψ.toRingHom) _ u s
  have et : χ.Etale := by
    letI := ψ.toRingHom.toAlgebra
    letI := χ.toAlgebra
    have : IsScalarTower T (Localization.Away ((p : T) * a)) L := .of_algebraMap_eq fun s => (hχ s).symm
    have : Algebra.Etale T L := hψ
    have : Algebra.Etale T (Localization.Away ((p : T) * a)) := .of_isLocalizationAway ((p : T) * a)
    exact Algebra.Etale.of_restrictScalars T _ _
  refine ⟨fun i => χ (x i), ?_⟩
  convert RingHom.Etale.stableUnderComposition _ _ hx et using 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => by simp
  simpa [← IsScalarTower.algebraMap_apply] using (hχ (algebraMap ℤ_[p] T r)).symm

variable {S : Type} [CommRing S] [Algebra ℤ_[p] S]

theorem mem_one {I : Ideal S} (h : LocallyFramed p d (S ⧸ I)) :
    ∃ b : ℕ, (p : S) ^ b ∈ Ideal.span {a | Good p d (Ideal.Quotient.mk I a)} := by
  obtain ⟨-, m, b, f, mem, hx⟩ := h
  refine ⟨b, ?_⟩
  have le : I ≤ Ideal.span {a | Good p d (Ideal.Quotient.mk I a)} := fun a ha => Ideal.subset_span (by
    change Good p d (Ideal.Quotient.mk I a)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact good_zero)
  rw [← Ideal.mem_quotient_iff_mem le, map_pow, map_natCast]
  refine Ideal.span_le.2 ?_ mem
  rintro _ ⟨l, rfl⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f l)
  obtain ⟨x, hx⟩ := hx l
  have g : Good p d (Ideal.Quotient.mk I a) := ha ▸ good_of hx
  exact ha ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span g)

theorem mem_all {ι : Type} [Finite ι] {d : ι → ℕ} {I : ι → Ideal S} (h : ∀ t, LocallyFramed p (d t) (S ⧸ I t)) :
    ∃ (m b : ℕ) (f : Fin m → S), (p : S) ^ b ∈ Ideal.span (Set.range f) ∧
      ∀ l t, Good p (d t) (Ideal.Quotient.mk (I t) (f l)) := by
  classical
  have key (s : Finset ι) : ∃ b : ℕ, (p : S) ^ b ∈ Ideal.span {a | ∀ t ∈ s, Good p (d t) (Ideal.Quotient.mk (I t) a)} := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Ideal.subset_span fun t ht => absurd ht (Finset.notMem_empty t)⟩
    | insert t s _ ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := mem_one (h t)
      have := Ideal.mul_mem_mul hc hb
      rw [Ideal.span_mul_span, ← pow_add] at this
      refine ⟨c + b, Ideal.span_mono ?_ this⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩ u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · simpa only [map_mul] using Good.mul hx _
      · simpa only [map_mul, mul_comm] using Good.mul (hy u hu) (Ideal.Quotient.mk (I u) x)
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := key Finset.univ
  obtain ⟨m, c, f, e⟩ := Submodule.mem_span_set'.1 hb
  refine ⟨m, b, fun l => f l, ?_, fun l t => (f l).2 t (Finset.mem_univ t)⟩
  rw [← e]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Ideal.subset_span ⟨l, rfl⟩)

theorem framed {R L : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing L] [Algebra S L] [Algebra R L] (φ : S →ₐ[ℤ_[p]] R)
    (tower : (algebraMap R L).comp φ.toRingHom = algebraMap S L) {a : S} [IsLocalization.Away ((p : S) * a) L]
    [IsLocalization.Away (p : R) L] (ft : Algebra.FiniteType ℤ_[p] R) {I : Ideal S} (h : Good p d (Ideal.Quotient.mk I a)) :
    Framed p d (R ⧸ I.map φ) := by
  let W := Localization.Away (p : R ⧸ I.map φ)
  let ψ : (S ⧸ I) →ₐ[ℤ_[p]] W :=
    (IsScalarTower.toAlgHom ℤ_[p] (R ⧸ I.map φ) W).comp (Ideal.quotientMapₐ (I.map φ) φ Ideal.le_comap_map)
  letI := ψ.toRingHom.toAlgebra
  have : IsLocalization ((Submonoid.powers (p : R)).map (Ideal.Quotient.mk (I.map φ))) W := by
    rw [Submonoid.map_powers, map_natCast]
    exact Localization.isLocalization
  have loc : IsLocalization ((Submonoid.powers ((p : S) * a)).map (Ideal.Quotient.mk I)) W := by
    refine IsLocalization.of_surjective _ L _ Ideal.Quotient.mk_surjective
      (IsLocalization.map W (Ideal.Quotient.mk (I.map φ)) (Submonoid.powers (p : R)).le_comap_map)
      (IsLocalization.map_surjective_of_surjective _ _ _ Ideal.Quotient.mk_surjective) ?_ ?_
    · rw [← tower, ← RingHom.comp_assoc, IsLocalization.map_comp]
      rfl
    · refine (IsLocalization.ker_map (S := L) W (Ideal.Quotient.mk (I.map φ)) rfl).le.trans ?_
      rw [Ideal.mk_ker, Ideal.mk_ker, ← tower, ← Ideal.map_map]
      rfl
  rw [Submonoid.map_powers, map_mul, map_natCast] at loc
  exact ⟨inferInstance, h W ψ (Algebra.Etale.of_isLocalizationAway ((p : S ⧸ I) * Ideal.Quotient.mk I a))
    (IsLocalization.Away.algebraMap_isUnit (S := W) ((p : S ⧸ I) * Ideal.Quotient.mk I a))⟩

end Charts

theorem charts (p : ℕ) [Fact p.Prime] : St_Charts p := by
  intro S _ _ ι _ d I ft h
  obtain ⟨m, b, f, mem, hx⟩ := Charts.mem_all h
  refine ⟨m, fun l => Blowup.chart p f l, inferInstance, inferInstance,
    fun l => IsScalarTower.toAlgHom ℤ_[p] S _, fun l => ?_, fun A _ hA y => ?_⟩
  · haveI := Blowup.isLocalization f l mem
    let ε := IsLocalization.algEquiv (Submonoid.powers (p : Blowup.chart p f l))
      (Localization.Away ((p : S) * f l)) (Localization.Away (p : Blowup.chart p f l))
    have hε : ε.toRingEquiv.toRingHom.Etale := .of_bijective ε.bijective
    have ft' : Algebra.FiniteType ℤ_[p] (Blowup.chart p f l) :=
      ft.trans (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
    refine ⟨ft', ?_, fun t => Charts.framed (L := Localization.Away ((p : S) * f l)) _ rfl ft' (hx l t)⟩
    have h0 : (algebraMap S (Localization.Away ((p : S) * f l))).Etale :=
      RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway ((p : S) * f l))
    convert RingHom.Etale.stableUnderComposition _ _ h0 hε using 1
    exact RingHom.ext fun s => (ε.commutes (algebraMap S _ s)).symm
  · obtain ⟨e, he, hd⟩ := hA.exists_pieces (b := b) (fun i => y (f i)) (by
      have := Ideal.mem_map_of_mem y mem
      rwa [Ideal.map_span, ← Set.range_comp, map_pow, map_natCast] at this)
    refine ⟨e, he, fun l => Blowup.exists_lift f l mem (hA.quotient (he.idem l)).tf _ fun i => ?_⟩
    have h1 : Ideal.Quotient.mk (Ideal.span {1 - e l}) (e l) = 1 :=
      (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _) : Ideal.Quotient.mk _ (1 : A) = _).symm
    have := map_dvd (Ideal.Quotient.mk (Ideal.span {1 - e l})) (hd l i)
    rwa [map_mul, h1, one_mul] at this

end MainClauses.ArithmeticGeometry.Mixed.Dr
