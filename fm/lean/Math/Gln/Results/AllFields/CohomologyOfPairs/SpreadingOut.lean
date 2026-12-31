import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Spread

theorem range_eq {Z' Y' Z Y : Scheme.{0}} {q : Z' ⟶ Z} {i' : Z' ⟶ Y'} {i : Z ⟶ Y} {j : Y' ⟶ Y} (h : IsPullback q i' i j) :
    Set.range i' = j ⁻¹' Set.range i := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨q z, by rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback h z t hz
    exact ⟨w, hw⟩

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {Y M : Scheme.{0}} {g : Y ⟶ Spec (.of k)} {p : Y ⟶ M}

theorem eventually_subset {y : M ⟶ Spec (.of (𝓞 k))} [IsProper y] (hY : IsPullback p g y (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) k))) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (h : p ⁻¹' A ⊆ p ⁻¹' B) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
      ∀ t ∈ A, y t ∈ Set.range (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v))) → t ∈ B := by
  have : CompactSpace M := QuasiCompact.compactSpace_of_compactSpace y
  have : IsNoetherian M := { __ := LocallyOfFiniteType.isLocallyNoetherian y }
  obtain ⟨S, fin, closed, irr, rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have key (T : Set M) (hT : T ∈ S) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
      ∀ t ∈ T, y t ∈ Set.range (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v))) → t ∈ B := by
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober (irr T hT) (closed T hT)
    by_cases bot : PrimeSpectrum.asIdeal (R := 𝓞 k) (y ξ) = ⊥
    · have mem : ξ ∈ Set.range p := by
        rw [range_eq hY.flip]
        refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k), PrimeSpectrum.ext (R := 𝓞 k) (Eq.trans ?_ bot.symm)⟩
        exact Ideal.comap_bot_of_injective (algebraMap (𝓞 k) k) (IsFractionRing.injective (𝓞 k) k)
      obtain ⟨x, rfl⟩ := mem
      have : p x ∈ B := h ⟨T, hT, hξ.mem⟩
      exact .of_forall fun v t ht _ => (hξ.specializes ht).mem_closed hB this
    · obtain ⟨s, mem, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
      refine (Ideal.finite_factors (I := Ideal.span {s}) (by simpa using ne)).eventually_cofinite_notMem.mono fun v hv t ht ⟨P, hP⟩ => ?_
      have hv' : s ∉ v.asIdeal := fun m => hv (Ideal.dvd_span_singleton.mpr m)
      have le := (PrimeSpectrum.le_iff_specializes (R := 𝓞 k) (y ξ) (y t)).2 ((hξ.specializes ht).map y.continuous)
      have m : s ∈ PrimeSpectrum.asIdeal (R := 𝓞 k) (y t) := le mem
      rw [← hP] at m
      have m' : algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v) s ∈ PrimeSpectrum.asIdeal (R := UnitarySimilitudeShimura.LocalizedIntegers v) P := m
      exact absurd (Ideal.eq_top_of_isUnit_mem _ m' (IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers v) (⟨s, hv'⟩ : v.asIdeal.primeCompl)))
        (PrimeSpectrum.isPrime (R := UnitarySimilitudeShimura.LocalizedIntegers v) P).ne_top
  exact ((eventually_all_finite fin).2 key).mono fun v hv t ⟨T, hT, ht⟩ => hv T hT t ht

theorem member {n : ℕ} {e : M ⟶ Space (𝓞 k) n} [IsClosedImmersion e] (hY : IsPullback p g (e ≫ Space.π (𝓞 k) n) (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) k)))
    {Z : Scheme.{0}} (i : Z ⟶ Y) [IsClosedImmersion i] {d : ℕ} (hi : IsVariety d (i ≫ g)) :
    ∃ C : Set M, IsClosed C ∧ p ⁻¹' C = Set.range i ∧ ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
      ∀ (Y₀ : Scheme.{0}) (g₀ : Y₀ ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers v)) (j : Y₀ ⟶ M), IsPullback j g₀ (e ≫ Space.π (𝓞 k) n) (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v))) →
        ∃ (Z₀ : Scheme.{0}) (i₀ : Z₀ ⟶ Y₀), IsClosedImmersion i₀ ∧ (∃ d, UnitarySimilitudeShimura.SP d (i₀ ≫ g₀)) ∧ Set.range i₀ = j ⁻¹' C := by
  have pre := IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 k)) (S := k)
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors (𝓞 k))))
  have : IsPreimmersion p := MorphismProperty.of_isPullback (P := @IsPreimmersion) hY.flip pre
  have : Flat p := MorphismProperty.of_isPullback (P := @Flat) hY.flip flat
  have : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) hY.flip inferInstance
  have sq := GoodModelAlmostAllPrimes.isPullback_toImage i p
  have closed : IsClosedImmersion (i ≫ p).imageι := inferInstance
  have model : Etale.IsIntegralModel (i ≫ g) ((i ≫ p).imageι ≫ e) := ⟨inferInstance, _, by rw [Category.assoc]; exact sq.paste_vert hY⟩
  refine ⟨Set.range (i ≫ p).imageι, (i ≫ p).imageι.isClosedEmbedding.isClosed_range, (range_eq sq).symm, ?_⟩
  filter_upwards [model.eventually hi] with v ⟨Z₀, f₀, q, ⟨variety, _⟩, hq⟩ Y₀ g₀ j hj
  rw [Category.assoc] at hq
  have w := (Category.assoc _ _ _).trans hq.w
  have snd := hj.lift_snd _ _ w
  rw [← snd] at hq variety
  have sq₀ := hq.of_bot (hj.lift_fst _ _ w).symm hj
  exact ⟨Z₀, _, MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq₀ closed, ⟨d, variety.sp⟩, range_eq sq₀⟩

end Spread

open Spread in
theorem spread : St_Spread := by
  intro k _ Y g Q O W ⟨fam, smooth⟩ ⟨a, Z, i, hi, hO⟩ ⟨b, Z', i', hi', hW⟩
  obtain ⟨d, hg⟩ := smooth _ _ fam.top
  rw [Category.id_comp] at hg
  obtain ⟨M, n, e, model⟩ := Etale.exists_integralModel hg
  have good := model.eventually hg
  obtain ⟨he, p₀, hY⟩ := model
  have := Space.isProper (𝓞 k) n
  let S : Set (Set Y) := infClosure (Set.range (fun c => Set.range (i c)) ∪ Set.range fun c => Set.range (i' c))
  have fin : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).infClosure
  have inf {T T' : Set Y} (h : T ∈ S) (h' : T' ∈ S) : T ∩ T' ∈ S := infClosed_infClosure h h'
  have left (c) : Set.range (i c) ∈ S := subset_infClosure (Or.inl ⟨c, rfl⟩)
  have right (c) : Set.range (i' c) ∈ S := subset_infClosure (Or.inr ⟨c, rfl⟩)
  have mem : S ⊆ {T | ∃ (X : Scheme.{0}) (m : X ⟶ Y), Q X m ∧ Set.range m = T} := by
    refine infClosure_min ?_ ?_
    · rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨_, _, hi c, rfl⟩, ⟨_, _, hi' c, rfl⟩]
    · rintro _ ⟨X, m, h, rfl⟩ _ ⟨X', m', h', rfl⟩
      exact fam.inter _ _ _ _ h h'
  clear_value S
  have := fin.to_subtype
  have all (T : S) : ∃ C : Set M, IsClosed C ∧ p₀ ⁻¹' C = T.1 ∧ ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
      ∀ (Y₀ : Scheme.{0}) (g₀ : Y₀ ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers v)) (j : Y₀ ⟶ M), IsPullback j g₀ (e ≫ Space.π (𝓞 k) n) (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v))) →
        ∃ (Z₀ : Scheme.{0}) (i₀ : Z₀ ⟶ Y₀), IsClosedImmersion i₀ ∧ (∃ d, UnitarySimilitudeShimura.SP d (i₀ ≫ g₀)) ∧ Set.range i₀ = j ⁻¹' C := by
    obtain ⟨X, m, h, eq⟩ := mem T.2
    obtain ⟨d, hd⟩ := smooth _ _ h
    have := fam.closed _ _ h
    rw [← eq]
    exact member hY m hd
  choose C closed generic near using all
  have eq (T T' : S) : p₀ ⁻¹' C ⟨_, inf T.2 T'.2⟩ = p₀ ⁻¹' (C T ∩ C T') := by rw [Set.preimage_inter, generic, generic, generic]
  filter_upwards [good, eventually_all.2 near,
    eventually_all.2 fun T => eventually_all.2 fun T' => eventually_subset hY (closed _) ((closed _).inter (closed _)) (eq T T').le,
    eventually_all.2 fun T => eventually_all.2 fun T' => eventually_subset hY ((closed _).inter (closed _)) (closed _) (eq T T').ge]
    with v ⟨Y₀, g₀, j, ⟨variety, _⟩, hj⟩ near le ge
  choose Z₀ i₀ closed₀ sp range using fun T => near T Y₀ g₀ j hj
  have comp : UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK v) ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v)) = UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) k) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (UnitarySimilitudeShimura.LocalizedIntegers.toK v).comp _ = _ from RingHom.ext (GoodReductionPurity.localRingToField_algebraMap v)]
  obtain ⟨p, pj, hp⟩ : ∃ p : Y ⟶ Y₀, p ≫ j = p₀ ∧ IsPullback p g g₀ (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK v)) := by
    have hY' : IsPullback p₀ g (e ≫ Space.π (𝓞 k) n) (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK v) ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v))) := by
      rw [comp]; exact hY
    exact ⟨_, hj.lift_fst _ _ _, hY'.of_right' hj⟩
  have lies (t : Y₀) : (e ≫ Space.π (𝓞 k) n) (j t) ∈ Set.range (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers v))) :=
    (range_eq hj.flip).le ⟨t, rfl⟩
  let Q₀ (X : Scheme.{0}) (m : X ⟶ Y₀) : Prop :=
    IsClosedImmersion m ∧ (∃ d, UnitarySimilitudeShimura.SP d (m ≫ g₀)) ∧ (Set.range m = Set.univ ∨ ∃ T, Set.range m = j ⁻¹' C T)
  have member₀ (T) : Q₀ _ (i₀ T) := ⟨closed₀ T, sp T, Or.inr ⟨T, range T⟩⟩
  have cover (U : Y.Opens) {a : ℕ} (T : Fin a → S) (hU : (U : Set Y)ᶜ = ⋃ c, (T c).1) : ∃ U₀ : Y₀.Opens, IsCovered Q₀ U₀ ∧ p ⁻¹ᵁ U₀ = U := by
    refine ⟨⟨(⋃ c, Set.range (i₀ (T c)))ᶜ, (isClosed_iUnion_of_finite fun c => ?_).isOpen_compl⟩,
      ⟨a, _, fun c => i₀ (T c), fun c => member₀ _, compl_compl _⟩, TopologicalSpace.Opens.ext (compl_injective ?_)⟩
    · rw [range]
      exact (closed _).preimage j.continuous
    · rw [hU]
      change (p ⁻¹' (⋃ c, Set.range (i₀ (T c)))ᶜ)ᶜ = _
      rw [Set.preimage_compl, compl_compl, Set.preimage_iUnion]
      refine Set.iUnion_congr fun c => ?_
      rw [range, ← generic, ← pj]
      ext t
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Scheme.Hom.comp_apply]
  obtain ⟨O₀, cO, pO⟩ := cover O (fun c => ⟨_, left c⟩) hO
  obtain ⟨W₀, cW, pW⟩ := cover W (fun c => ⟨_, right c⟩) hW
  refine ⟨Y₀, g₀, p, Q₀, O₀, W₀, hp, ⟨⟨fun _ _ h => h.1, ⟨inferInstance, ⟨d, ?_⟩, Or.inl (Set.range_eq_univ.2 fun t => ⟨t, rfl⟩)⟩, ?_⟩,
    fun _ _ h => h.2.1⟩, cO, cW, pO, pW⟩
  · rw [Category.id_comp]
    exact variety.sp
  · intro X m X' m' h h'
    obtain univ | ⟨T, hT⟩ := h.2.2
    · exact ⟨X', m', h', by rw [univ, Set.univ_inter]⟩
    obtain univ | ⟨T', hT'⟩ := h'.2.2
    · exact ⟨X, m, h, by rw [univ, Set.inter_univ]⟩
    refine ⟨_, _, member₀ ⟨_, inf T.2 T'.2⟩, ?_⟩
    rw [range, hT, hT']
    exact Set.ext fun t => ⟨fun ht => le T T' _ ht (lies t), fun ht => ge T T' _ ht (lies t)⟩

end MainClauses.ArithmeticGeometry.Mixed
