import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Results.Clauses.Motives.Projectors.SpreadingCorrespondence
import Gln.Results.Clauses.Motives.Projectors.SpreadingFiniteness

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry.Projector.Model (factor isPullback_map)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Model

section etale

variable {T Z S P : Scheme.{0}} {q : T ⟶ Z} {φ : T ⟶ S} {Φ : Z ⟶ P} {j : S ⟶ P}

theorem smooth_iff [LocallyOfFinitePresentation Φ] [Flat j] [SurjectiveOnStalks j] (h : IsPullback q φ Φ j) :
    Smooth φ ↔ ∀ t, q t ∈ Φ.smoothLocus := by
  have : Smooth φ ↔ Smooth (pullback.snd Φ j) := by
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [← h.isoPullback_inv_snd]
      infer_instance
    · rw [← h.isoPullback_hom_snd]
      infer_instance
  rw [this, ← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  refine ⟨fun H t => ?_, fun H y _ => (Smooth.formallySmooth_iff Φ j y).mpr ?_⟩
  · rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_apply]
    exact (Smooth.formallySmooth_iff Φ j _).mp (H trivial)
  · have := H (h.isoPullback.inv y)
    rwa [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst] at this

theorem etale_iff [LocallyOfFinitePresentation Φ] [LocallyOfFinitePresentation (pullback.diagonal Φ)] [Flat j] [SurjectiveOnStalks j]
    (h : IsPullback q φ Φ j) : Etale φ ↔ ∀ t, q t ∈ Φ.smoothLocus ⊓ (pullback.diagonal Φ).smoothLocus := by
  have stable := SurjectiveOnStalks.stableUnderBaseChange.{0}
  obtain ⟨s, e, hs⟩ := factor (IsPullback.of_hasPullback Φ Φ) ((IsPullback.of_hasPullback φ φ).paste_horiz h) q h.w
  have : Flat s := MorphismProperty.of_isPullback (P := @Flat) (hs.paste_vert h).flip inferInstance
  have : SurjectiveOnStalks s := MorphismProperty.of_isPullback (P := @SurjectiveOnStalks) (hs.paste_vert h).flip inferInstance
  have h' : IsPullback q (pullback.diagonal φ) (pullback.diagonal Φ) s :=
    isPullback_map hs (IsPullback.id_vert q) (pullback.diagonal_snd φ) (pullback.diagonal_snd Φ) (pullback.hom_ext
      (by rw [Category.assoc, Category.assoc, e, pullback.diagonal_fst, pullback.diagonal_fst_assoc, Category.comp_id])
      (by rw [Category.assoc, Category.assoc, hs.w, pullback.diagonal_snd, pullback.diagonal_snd_assoc, Category.comp_id]))
  refine ⟨fun _ t => ⟨(smooth_iff h).mp inferInstance t, (smooth_iff h').mp inferInstance t⟩, fun H => ?_⟩
  have := (smooth_iff h).mpr fun t => (H t).1
  have := (smooth_iff h').mpr fun t => (H t).2
  have := IsOpenImmersion.of_flat_of_mono (pullback.diagonal φ)
  exact Etale.of_formallyUnramified_of_flat φ

theorem exists_etale [IsLocallyNoetherian P] [IsProper Φ] [Flat j] [SurjectiveOnStalks j] (h : IsPullback q φ Φ j) [Etale φ] :
    ∃ V : P.Opens, Etale (Φ ∣_ V) ∧ ∀ x, j x ∈ V := by
  have := LocallyOfFiniteType.isLocallyNoetherian Φ
  let O := Φ.smoothLocus ⊓ (pullback.diagonal Φ).smoothLocus
  let V : P.Opens := ⟨(Φ '' (O : Set Z)ᶜ)ᶜ, (Φ.isClosedMap _ O.2.isClosed_compl).isOpen_compl⟩
  refine ⟨V, (etale_iff (isPullback_morphismRestrict Φ V).flip).mpr fun t => ?_, ?_⟩
  · by_contra ht
    exact t.2 ⟨t.1, ht, rfl⟩
  · rintro x ⟨y, hy, e⟩
    obtain ⟨w, rfl, -⟩ := Scheme.exists_preimage_of_isPullback h y x e
    exact hy ((etale_iff h).mp inferInstance w)

end etale

section projective

variable {R R' : Type} [CommRing R] [CommRing R'] {T Y Z : Scheme.{0}} {y : Y ⟶ Sp R} {z : Z ⟶ Sp R}

theorem proper (h : IsProjective z) : IsProper z := by
  obtain ⟨n, e, he, rfl⟩ := h
  have := Space.isProper R n
  infer_instance

theorem baseChange (h : IsProjective z) {ψ : R →+* R'} {t : T ⟶ Sp R'} {p : T ⟶ Z} (square : IsPullback p t z (spectrumMap₂ ψ)) : IsProjective t := by
  obtain ⟨n, e, he, rfl⟩ := h
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback ψ n
  have w := (Category.assoc _ _ _).trans square.w
  exact ⟨n, sq.lift _ _ w, MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_map sq square (sq.lift_snd _ _ w) rfl (sq.lift_fst _ _ w).symm) he, sq.lift_snd _ _ w⟩

theorem product (maps : St_maps) (hy : IsProjective y) (hz : IsProjective z) : IsProjective (pullback.snd y z ≫ z) := by
  obtain ⟨n, e, he, rfl⟩ := hy
  obtain ⟨n', e', he', rfl⟩ := hz
  obtain ⟨k, ⟨h₁, h₂, -⟩, closed, -⟩ := (maps R).2.1 _ n n' (pullback.fst (e ≫ Space.π R n) (e' ≫ Space.π R n') ≫ e) (pullback.snd _ _ ≫ e')
    (by rw [Category.assoc, Category.assoc, pullback.condition]) ((n + 1) * n' + n) (finProdFinEquiv (m := n + 1) (n := n' + 1)).symm
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion.{0} := ⟨fun f g _ _ => inferInstanceAs (IsClosedImmersion (f ≫ g))⟩
  exact ⟨_, k, closed (MorphismProperty.pullbackMap (P := @IsClosedImmersion.{0}) he he' rfl rfl), (h₁.trans h₂.symm).trans (Category.assoc _ _ _)⟩

theorem exists_closure (maps : St_maps) {ψ : R →+* R'} [Flat (spectrumMap₂ ψ)] [Mono (spectrumMap₂ ψ)] {g : T ⟶ Sp R'} (hg : IsProjective g) (hy : IsProjective y)
    (G : T ⟶ Y) (hG : G ≫ y = g ≫ spectrumMap₂ ψ) :
    ∃ (C : Scheme.{0}) (a : C ⟶ Y) (q : T ⟶ C), IsProjective (a ≫ y) ∧ IsPullback q g (a ≫ y) (spectrumMap₂ ψ) ∧ q ≫ a = G := by
  obtain ⟨n, i, hi, rfl⟩ := hg
  obtain ⟨m, hP, -⟩ := Space.exists_isPullback ψ n
  have hw := product maps ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩ hy
  generalize Space.π R n = z at hP hw
  generalize Space.π R' n = z' at hP hG ⊢
  let w : pullback z y ⟶ Sp R := pullback.snd z y ≫ y
  have sq := IsPullback.of_hasPullback w (spectrumMap₂ ψ)
  let Γ : T ⟶ pullback z y := pullback.lift (i ≫ m) G (by rw [hG, Category.assoc, Category.assoc, hP.w])
  have Γ₁ : Γ ≫ pullback.fst z y = i ≫ m := pullback.lift_fst _ _ _
  have Γ₂ : Γ ≫ pullback.snd z y = G := pullback.lift_snd _ _ _
  let e : T ⟶ pullback w (spectrumMap₂ ψ) := pullback.lift Γ (i ≫ z') (by rw [← hG, ← Γ₂, Category.assoc])
  have e₁ : e ≫ pullback.fst w (spectrumMap₂ ψ) = Γ := pullback.lift_fst _ _ _
  have e₂ : e ≫ pullback.snd w (spectrumMap₂ ψ) = i ≫ z' := pullback.lift_snd _ _ _
  let t : pullback w (spectrumMap₂ ψ) ⟶ Space R' n := hP.lift (pullback.fst w (spectrumMap₂ ψ) ≫ pullback.fst z y) (pullback.snd w (spectrumMap₂ ψ))
    (by rw [Category.assoc, pullback.condition]; exact sq.w)
  have t₁ : t ≫ m = pullback.fst w (spectrumMap₂ ψ) ≫ pullback.fst z y := hP.lift_fst _ _ _
  have t₂ : t ≫ z' = pullback.snd w (spectrumMap₂ ψ) := hP.lift_snd _ _ _
  have : IsProper (t ≫ z') := t₂ ▸ MorphismProperty.of_isPullback (P := @IsProper) sq (proper hw)
  have : IsSeparated t := IsSeparated.of_comp t z'
  have retract : e ≫ t = i := hP.hom_ext (by rw [Category.assoc, t₁, ← Category.assoc, e₁, Γ₁]) (by rw [Category.assoc, t₂, e₂])
  have : IsClosedImmersion (e ≫ t) := by rwa [retract]
  have : IsClosedImmersion e := IsClosedImmersion.of_comp e t
  have : Flat (pullback.fst w (spectrumMap₂ ψ)) := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : QuasiCompact (pullback.fst w (spectrumMap₂ ψ)) := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e (pullback.fst w (spectrumMap₂ ψ))).paste_vert sq
  rw [e₂] at square
  obtain ⟨N, u, hu, eu⟩ := hw
  refine ⟨_, (e ≫ pullback.fst w (spectrumMap₂ ψ)).imageι ≫ pullback.snd z y, (e ≫ pullback.fst w (spectrumMap₂ ψ)).toImage,
    ⟨N, (e ≫ pullback.fst w (spectrumMap₂ ψ)).imageι ≫ u, inferInstance, by rw [Category.assoc, Category.assoc, eu]⟩, ?_, ?_⟩
  · rwa [Category.assoc]
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, e₁, Γ₂]

end projective

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {T Y Z : Scheme.{0}} {d : ℕ} {g : T ⟶ Sp k}

theorem flat : Flat (spectrumMap₂ (algebraMap (𝓞 k) k)) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors (𝓞 k))))

theorem pre : IsPreimmersion (spectrumMap₂ (algebraMap (𝓞 k) k)) := IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 k)) (S := k)

omit [NumberField k] in
theorem comp (v : HeightOneSpectrum (𝓞 k)) : spectrumMap₂ (LocalizedIntegers.toK v) ≫ spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v)) = spectrumMap₂ (algebraMap (𝓞 k) k) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (LocalizedIntegers.toK v).comp _ = _ from RingHom.ext (GoodReductionPurity.localRingToField_algebraMap v)]

theorem meets (V : (Space (𝓞 k) d).Opens) {x} (hx : x ∈ V) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
    ∃ y ∈ V, Space.π (𝓞 k) d y = spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v)) (IsLocalRing.closedPoint (LocalizedIntegers v)) := by
  have : SmoothOfRelativeDimension d (Space.π (𝓞 k) d) := DeRhamComparison.smooth_proj (𝓞 k) d
  have : Smooth (Space.π (𝓞 k) d) := SmoothOfRelativeDimension.smooth d _
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hsub⟩ := (PrimeSpectrum.isBasis_basic_opens (R := 𝓞 k)).exists_subset_of_mem_open
    (Set.mem_image_of_mem (Space.π (𝓞 k) d) hx) ((Space.π (𝓞 k) d).isOpenMap _ V.2)
  have ne : s ≠ 0 := by
    rintro rfl
    exact hs (Ideal.zero_mem _)
  refine (Ideal.finite_factors (I := Ideal.span {s}) (by simpa using ne)).eventually_cofinite_notMem.mono fun v hv => hsub fun m => ?_
  have hv' : s ∉ v.asIdeal := fun m => hv (Ideal.dvd_span_singleton.mpr m)
  have m' : algebraMap (𝓞 k) (LocalizedIntegers v) s ∈ (IsLocalRing.closedPoint (LocalizedIntegers v)).asIdeal := m
  exact (IsLocalRing.closedPoint (LocalizedIntegers v)).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ m' (IsLocalization.map_units (LocalizedIntegers v) (⟨s, hv'⟩ : v.asIdeal.primeCompl)))

theorem spread {z : Z ⟶ Sp (𝓞 k)} {q : T ⟶ Z} (hz : IsProjective z) (hT : IsPullback q g z (spectrumMap₂ (algebraMap (𝓞 k) k)))
    {m : Space k d ⟶ Space (𝓞 k) d} (sq : IsPullback m (Space.π k d) (Space.π (𝓞 k) d) (spectrumMap₂ (algebraMap (𝓞 k) k)))
    {φ : T ⟶ Space k d} {Φ : Z ⟶ Space (𝓞 k) d} (hφ : φ ≫ Space.π k d = g) (hΦ : Φ ≫ Space.π (𝓞 k) d = z) (e : q ≫ Φ = φ ≫ m) (fin : IsFinite φ)
    {V : (Space k d).Opens} (ne : Nonempty V) (et : Etale (φ ∣_ V)) (dense : Dense ((φ ⁻¹ᵁ V : T.Opens) : Set T)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ (Z' : Scheme.{0}) (g' : Z' ⟶ Sp (LocalizedIntegers v)) (j : Z' ⟶ Z),
      IsPullback j g' z (spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v))) → Spread d g' := by
  have space := Space.isProper (𝓞 k) d
  have : IsProper (Φ ≫ Space.π (𝓞 k) d) := hΦ ▸ proper hz
  have : IsProper Φ := .of_comp Φ (Space.π (𝓞 k) d)
  have := LocallyOfFiniteType.isLocallyNoetherian (Space.π (𝓞 k) d)
  have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip pre
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
  have hq := isPullback_map sq hT hφ hΦ e
  obtain ⟨_, -, generic⟩ := factor hq (ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap (𝓞 k) k) Φ hΦ) _ (sq.lift_fst _ (pullback.snd _ _) pullback.condition)
  obtain ⟨V₀, et₀, mem⟩ := exists_etale ((isPullback_morphismRestrict φ V).flip.paste_horiz hq)
  replace mem (x) (hx : x ∈ V) : m x ∈ V₀ := mem ⟨x, hx⟩
  obtain ⟨x, hx⟩ := ne
  filter_upwards [meets V₀ (mem x hx), Projector.st_finite k Z _ z _ Φ hΦ (proper hz) space
    (MorphismProperty.of_isPullback (P := @IsFinite) generic fin)] with v ⟨y, hy, ey⟩ fin' Z' g' j hj
  obtain ⟨m', sq', -⟩ := Space.exists_isPullback (algebraMap (𝓞 k) (LocalizedIntegers v)) d
  have w := (Category.assoc _ Φ _).trans ((congrArg (_ ≫ ·) hΦ).trans hj.w)
  have l₁ := sq'.lift_fst _ _ w
  have l₂ := sq'.lift_snd _ _ w
  generalize sq'.lift _ _ w = φ' at l₁ l₂
  have hj' := isPullback_map sq' hj l₂ hΦ l₁.symm
  obtain ⟨_, -, near⟩ := factor (ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap (𝓞 k) (LocalizedIntegers v)) Φ hΦ) hj' _ (pullback.lift_fst m' _ sq'.w)
  obtain ⟨_, -, restrict⟩ := factor (isPullback_morphismRestrict Φ V₀).flip
    ((isPullback_morphismRestrict φ' (m' ⁻¹ᵁ V₀)).flip.paste_horiz hj') (m' ∣_ V₀) (morphismRestrict_ι _ _)
  obtain ⟨p, rfl, ep⟩ := Scheme.exists_preimage_of_isPullback sq' y _ ey
  obtain ⟨s, es, hs⟩ := factor hT ((IsPullback.of_hasPullback g' (spectrumMap₂ (LocalizedIntegers.toQ v))).paste_horiz hj) (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))
    (by rw [← comp v, ← Category.assoc, ShimuraTowerCohomology.spectrumMap_comp_localizedIntegers])
  have : UniversallyOpen s := MorphismProperty.of_isPullback (P := @UniversallyOpen) hs.flip inferInstance
  refine ⟨baseChange hz hj, φ', m' ⁻¹ᵁ V₀, l₂, MorphismProperty.of_isPullback (P := @IsFinite) near fin',
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) restrict et₀, ⟨p, hy, ep⟩, (dense.preimage s.isOpenMap).mono fun t ht => ?_⟩
  have := mem _ ht
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← e, ← Category.assoc, es, Category.assoc, ← l₁, ← Category.assoc,
    Scheme.Hom.comp_apply] at this
  exact this

theorem exists_spread (maps : St_maps) (proj : St_projection) (pure : IsPure d g) {y : Y ⟶ Sp (𝓞 k)} (hy : IsProjective y) (G : T ⟶ Y)
    (hG : G ≫ y = g ≫ spectrumMap₂ (algebraMap (𝓞 k) k)) : ∃ (C : Scheme.{0}) (z : C ⟶ Sp (𝓞 k)) (a : C ⟶ Y) (q : T ⟶ C), IsProjective z ∧ a ≫ y = z ∧
      IsPullback q g z (spectrumMap₂ (algebraMap (𝓞 k) k)) ∧ q ≫ a = G ∧ ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
        ∀ (Z' : Scheme.{0}) (g' : Z' ⟶ Sp (LocalizedIntegers v)) (j : Z' ⟶ C), IsPullback j g' z (spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v))) → Spread d g' := by
  have := flat (k := k)
  have := pre (k := k)
  obtain ⟨n, e, he, eg⟩ := pure.1
  obtain ⟨M, φ, V, ⟨hφ, -⟩, fin, ne, et, dense, -⟩ := proj k d n T e (eg ▸ pure) ⊥ (by simp)
  rw [eg] at hφ
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback (algebraMap (𝓞 k) k) d
  have w : (φ ≫ m) ≫ Space.π (𝓞 k) d = G ≫ y := by rw [Category.assoc, sq.w, ← Category.assoc, hφ, hG]
  obtain ⟨C, a, q, ha, hC, eq⟩ := exists_closure maps pure.1 (product maps ⟨d, 𝟙 _, inferInstance, Category.id_comp _⟩ hy) (pullback.lift _ _ w)
    (by rw [← Category.assoc, pullback.lift_snd, hG])
  exact ⟨C, _, a ≫ pullback.snd _ _, q, ha, Category.assoc _ _ _, hC, by rw [← Category.assoc, eq, pullback.lift_snd],
    spread ha hC sq (Φ := a ≫ pullback.fst _ _) hφ (by rw [Category.assoc, pullback.condition])
      (by rw [← Category.assoc, eq, pullback.lift_fst]) fin ne et dense⟩

end Model

open Model in
theorem st_model (maps : St_maps) (proj : St_projection) : St_model := by
  intro k _ X f d c hf
  have smooth := hf.1
  have pure : IsPure d f := ⟨hf.2, ⊤, dense_univ, by simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) ((⊤ : X.Opens).ι ≫ f))⟩
  obtain ⟨Y₁, n₁, e₁, he₁, p₁, h₁⟩ := Etale.exists_integralModel hf
  obtain ⟨Y, y, -, p₀, hy, -, hY, -, spreadY⟩ := exists_spread maps proj pure ⟨n₁, e₁, he₁, rfl⟩ p₁ h₁.w
  obtain ⟨n, e, he, ey⟩ := id hy
  have good := Etale.IsIntegralModel.eventually hf (e := e) ⟨he, p₀, ey ▸ hY⟩
  rw [ey] at good
  have w₁ : (c.a ≫ p₀) ≫ y = c.g ≫ spectrumMap₂ (algebraMap (𝓞 k) k) := by rw [Category.assoc, hY.w, ← Category.assoc, c.ha]
  have w₂ : (c.b ≫ p₀) ≫ y = c.g ≫ spectrumMap₂ (algebraMap (𝓞 k) k) := by rw [Category.assoc, hY.w, ← Category.assoc, c.hb]
  obtain ⟨C₀, z, a, q₀, -, az, hC, ha, spreadC⟩ := exists_spread maps proj c.pure (product maps hy hy) (pullback.lift _ _ (w₁.trans w₂.symm))
    (by rw [← Category.assoc, pullback.lift_snd, w₂])
  filter_upwards [good, spreadY, spreadC] with v ⟨Y', f₀, j, ⟨variety, _⟩, hj⟩ sY sC
  have hi := IsPullback.of_hasPullback z (spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v)))
  obtain ⟨p, pj, hp⟩ := factor hj hY _ (comp v)
  obtain ⟨q, qi, hq⟩ := factor hi hC _ (comp v)
  have lift (α : C₀ ⟶ Y) (γ : c.Z ⟶ X) (hα : α ≫ y = z) (hγ : γ ≫ f = c.g) (b : q₀ ≫ α = γ ≫ p₀) :
      ∃ β : bc z (algebraMap (𝓞 k) (LocalizedIntegers v)) ⟶ Y', β ≫ f₀ = pullback.snd _ _ ∧ q ≫ β = γ ≫ p := by
    have w := (Category.assoc _ α y).trans ((congrArg (_ ≫ ·) hα).trans hi.w)
    refine ⟨hj.lift _ _ w, hj.lift_snd _ _ _, hj.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hj.lift_fst, ← Category.assoc, qi, b, Category.assoc, pj]
    · rw [Category.assoc, hj.lift_snd, hq.w, Category.assoc, hp.w, ← Category.assoc, hγ]
  obtain ⟨β₁, b₁, u₁⟩ := lift (a ≫ pullback.fst y y) c.a (by rw [Category.assoc, pullback.condition, az]) c.ha
    (by rw [← Category.assoc, ha, pullback.lift_fst])
  obtain ⟨β₂, b₂, u₂⟩ := lift (a ≫ pullback.snd y y) c.b (by rw [Category.assoc, az]) c.hb (by rw [← Category.assoc, ha, pullback.lift_snd])
  exact ⟨Y', _, f₀, _, p, q, β₁, β₂, variety, sY _ _ _ hj, sC _ _ _ hi, hp, hq, b₁, b₂, u₁, u₂⟩

end MainClauses.ArithmeticGeometry.Chow
