import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace MixedBaseChange

variable {κ : Type} [Field κ] {X Y : Scheme.{0}} (f : X ⟶ Sp κ)

def td (x : X) : Cardinal := @Algebra.trdeg κ (X.residueField x) _ _ (resAlg f x)

theorem res_spec (x : X) : X.fromSpecResidueField x ≫ f = specMapOfRingHom₂ (@algebraMap κ (X.residueField x) _ _ (resAlg f x)) :=
  (Spec.map_preimage _).symm

theorem exists_nat {c : Cardinal.{0}} {d : ℕ} (h : c < d) : ∃ e : ℕ, c = e :=
  Cardinal.lt_aleph0.1 (h.trans Cardinal.natCast_lt_aleph0)

theorem small_iff (T : Set X) (d : ℕ) : IsSmall f T d ↔ ∀ x ∈ T, td f x < d := by
  constructor
  · intro h x hx
    let := resAlg f x
    exact h (X.residueField x) (X.fromSpecResidueField x) (res_spec f x) inferInstance
      ((congrArg (· ∈ T) (X.fromSpecResidueField_apply x _)).mpr hx)
  · intro h Ω _ _ x hx hp hT
    have h' := h _ hT
    obtain ⟨e, he⟩ := exists_nat h'
    exact ((TranscendenceDegreeLEOn.pt_iff f _ e).2 he.le Ω x hx hp rfl).trans_lt (he ▸ h')

theorem td_comp_of_isIntegral (j : Y ⟶ X) (y : Y) (h : (j.residueFieldMap y).hom.IsIntegral) : td (j ≫ f) y = td f (j y) := by
  let := resAlg f (j y)
  let := resAlg (j ≫ f) y
  let := (j.residueFieldMap y).hom.toAlgebra
  have e : Spec.preimage (Y.fromSpecResidueField y ≫ j ≫ f) =
      Spec.preimage (X.fromSpecResidueField (j y) ≫ f) ≫ j.residueFieldMap y := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, ← Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have : IsScalarTower κ (X.residueField (j y)) (Y.residueField y) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom e)
  have : Algebra.IsIntegral (X.residueField (j y)) (Y.residueField y) := ⟨h⟩
  have := trdeg_add_eq κ (X.residueField (j y)) (A := Y.residueField y)
  rw [trdeg_eq_zero (R := X.residueField (j y)), add_zero] at this
  exact this.symm

theorem td_comp_of_locallyQuasiFinite (j : Y ⟶ X) [LocallyQuasiFinite j] (y : Y) : td (j ≫ f) y = td f (j y) := by
  have : LocallyQuasiFinite (Spec.map (j.residueFieldMap y) ≫ X.fromSpecResidueField _) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]; infer_instance
  have := LocallyQuasiFinite.of_comp (Spec.map (j.residueFieldMap y)) (X.fromSpecResidueField _)
  have := IsFinite.of_locallyQuasiFinite (Spec.map (j.residueFieldMap y))
  exact td_comp_of_isIntegral f j y (IsIntegralHom.SpecMap_iff.1 inferInstance)

theorem integral_of_stalks {K A Ω : Type} [Field K] [CommRing A] [Field Ω] (φ : K →+* A) (ψ : A →+* Ω) (hφ : φ.IsIntegral)
    (hψ : ψ.SurjectiveOnStalks) : (ψ.comp φ).IsIntegral := by
  let := φ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : Algebra.IsIntegral K A := ⟨hφ⟩
  have h := trdeg_le_of_stalks (⟨ψ, fun _ => rfl⟩ : A →ₐ[K] Ω) hψ
  rw [trdeg_eq_zero (R := K) (A := A ⧸ _), nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact (Algebra.IsAlgebraic.isIntegral (K := K) (A := Ω)).1

theorem td_comp_of_isIntegralHom (j : Y ⟶ X) [IsIntegralHom j] (y : Y) : td (j ≫ f) y = td f (j y) := by
  have : IsIntegralHom (j.fiberToSpecResidueField (j y)) := inferInstanceAs (IsIntegralHom (pullback.snd j (X.fromSpecResidueField (j y))))
  have : SurjectiveOnStalks (j.asFiberHom y ≫ j.fiberι _) := by
    rw [Scheme.Hom.asFiberHom_fiberι]; infer_instance
  have := SurjectiveOnStalks.of_comp (j.asFiberHom y) (j.fiberι _)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((j.fiber (j y)).isoSpec.inv ≫ j.fiberToSpecResidueField (j y))
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j.asFiberHom y ≫ (j.fiber (j y)).isoSpec.hom)
  have e : φ ≫ ψ = j.residueFieldMap y := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, hψ, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.asFiberHom_fiberToSpecResidueField]
  refine td_comp_of_isIntegral f j y ?_
  rw [← e]
  exact integral_of_stalks φ.hom ψ.hom (IsIntegralHom.SpecMap_iff.1 (hφ ▸ inferInstance))
    (SurjectiveOnStalks.Spec_iff.1 (hψ ▸ inferInstance))

theorem td_le_td_comp_algebraMap {k : Type} [Field k] [Algebra k κ] (x : X) : td f x ≤ td (f ≫ specMapOfRingHom₂ (algebraMap k κ)) x := by
  let := resAlg f x
  let := resAlg (f ≫ specMapOfRingHom₂ (algebraMap k κ)) x
  have e : Spec.preimage (X.fromSpecResidueField x ≫ f ≫ specMapOfRingHom₂ (algebraMap k κ)) =
      CommRingCat.ofHom (algebraMap k κ) ≫ Spec.preimage (X.fromSpecResidueField x ≫ f) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc]
  have : IsScalarTower k κ (X.residueField x) := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom e)
  exact le_add_self.trans (trdeg_add_eq k κ (A := X.residueField x)).le

theorem isSmall_preimage_iff_of_quasiFinite (j : Y ⟶ X) [LocallyQuasiFinite j] (T d) : IsSmall (j ≫ f) (j ⁻¹' T) d ↔ IsSmall f (T ∩ Set.range j) d := by
  simp only [small_iff, td_comp_of_locallyQuasiFinite]
  exact ⟨fun h _ ⟨hx, y, e⟩ => e ▸ h y (show j y ∈ T from e ▸ hx), fun h y hy => h _ ⟨hy, y, rfl⟩⟩

theorem trdeg_lt {Ω : Type} [Field Ω] [Algebra κ Ω] {d : ℕ} (ψ : MvPolynomial (Fin d) κ →ₐ[κ] Ω)
    (h : (ψ : MvPolynomial (Fin d) κ →+* Ω).SurjectiveOnStalks) (hk : RingHom.ker (ψ : MvPolynomial (Fin d) κ →+* Ω) ≠ ⊥) :
    Algebra.trdeg κ Ω < d := by
  refine (trdeg_le_of_stalks ψ h).trans_lt (lt_of_not_ge fun hd => hk ?_)
  have hp := RingHom.ker_isPrime (ψ : MvPolynomial (Fin d) κ →+* Ω)
  generalize RingHom.ker (ψ : MvPolynomial (Fin d) κ →+* Ω) = I at hd hp
  have e : MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ κ I (MvPolynomial.X i)) = Ideal.Quotient.mkₐ κ I :=
    (MvPolynomial.aeval_unique _).symm
  have top : Algebra.adjoin κ (Set.range fun i => Ideal.Quotient.mkₐ κ I (MvPolynomial.X i)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, e, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective κ I
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i => Ideal.Quotient.mkₐ κ I (MvPolynomial.X i))) (MvPolynomial (Fin d) κ ⧸ I) :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x, top ▸ trivial⟩ : Algebra.adjoin κ (Set.range fun i => Ideal.Quotient.mkₐ κ I (MvPolynomial.X i)))⟩
  have : FaithfulSMul κ (MvPolynomial (Fin d) κ ⧸ I) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have b := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ
    (fun i => Ideal.Quotient.mkₐ κ I (MvPolynomial.X i)) (by simpa using hd)).1
  rw [algebraicIndependent_iff_injective_aeval, e] at b
  rw [← Ideal.mk_ker (I := I)]
  exact (RingHom.injective_iff_ker_eq_bot _).1 b

theorem td_lt_of_mvPolynomial_ne_bot {d : ℕ} (q : Sp (MvPolynomial (Fin d) κ)) (hq : PrimeSpectrum.asIdeal q ≠ ⊥) :
    td (specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin d) κ))) q < d := by
  let := resAlg (specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin d) κ))) q
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective ((Sp (MvPolynomial (Fin d) κ)).fromSpecResidueField q)
  have e : CommRingCat.ofHom (algebraMap κ (MvPolynomial (Fin d) κ)) ≫ ψ =
      Spec.preimage ((Sp (MvPolynomial (Fin d) κ)).fromSpecResidueField q ≫ specMapOfRingHom₂ (algebraMap κ _)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hψ]
  refine trdeg_lt ⟨ψ.hom, fun r => congrArg (fun a => a.hom r) e⟩ (SurjectiveOnStalks.Spec_iff.1 (hψ ▸ inferInstance)) fun h => hq ?_
  have := (Sp (MvPolynomial (Fin d) κ)).fromSpecResidueField_apply q (⊥ : PrimeSpectrum _)
  rw [← hψ] at this
  exact (congrArg PrimeSpectrum.asIdeal this).symm.trans h

theorem small (d : ℕ) (W : X.Opens) [IsIntegral X] [SmoothOfRelativeDimension d f] (hW : (W : Set X).Nonempty) :
    IsSmall f (W : Set X)ᶜ d := by
  refine (small_iff f _ d).2 fun x hx => ?_
  obtain ⟨U, e, hU, -, he, w⟩ := exists_chart f (isAff_spec κ (Fin d)) x
  have h1 : td f x = td (U.ι ≫ f) ⟨x, hU⟩ := (td_comp_of_locallyQuasiFinite f U.ι ⟨x, hU⟩).symm
  rw [h1, ← w]
  refine (td_comp_of_locallyQuasiFinite _ e _).trans_lt (td_lt_of_mvPolynomial_ne_bot _ fun h => hx ?_)
  have hη := genericPoint_specializes x
  have hs : (⟨genericPoint X, hη.mem_open U.2 hU⟩ : U.toScheme) ⤳ (⟨x, hU⟩ : U.toScheme) :=
    U.ι.isOpenEmbedding.isInducing.specializes_iff.1 hη
  have h2 := (PrimeSpectrum.le_iff_specializes _ _).2 (hs.map e.continuous)
  have h3 : e ⟨genericPoint X, hη.mem_open U.2 hU⟩ = e ⟨x, hU⟩ :=
    PrimeSpectrum.ext ((le_bot_iff.1 (h ▸ h2)).trans h.symm)
  obtain ⟨O, hO, h4⟩ := isOpen_inter_eq_singleton_of_mem_discrete (e.isDiscrete_preimage_singleton (e ⟨x, hU⟩)) (x := ⟨x, hU⟩) rfl
  have h5 : (⟨genericPoint X, hη.mem_open U.2 hU⟩ : U.toScheme) ∈ O ∩ e ⁻¹' {e ⟨x, hU⟩} :=
    ⟨hs.mem_open hO (h4.ge rfl).1, h3⟩
  replace h5 := h4.le h5
  obtain ⟨y, hy⟩ := hW
  have h6 : genericPoint X = x := congrArg Subtype.val h5
  exact (congrArg (· ∈ (W : Set X)) h6).mp ((genericPoint_specializes y).mem_open W.2 hy)

theorem exists_generic {S : Type} [TopologicalSpace S] [TopologicalSpace.NoetherianSpace S] [QuasiSober S] {T : Set S}
    (hT : IsLocallyClosed T) {y : S} (hy : y ∈ closure T) : ∃ x ∈ T, y ∈ closure {x} := by
  obtain ⟨O, Z, hO, hZ, rfl⟩ := hT
  obtain ⟨C, hf, hc, hi, rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have : closure (O ∩ ⋃₀ C) ⊆ ⋃ t ∈ {t ∈ C | (t ∩ O).Nonempty}, t :=
    closure_minimal (fun x ⟨h, t, ht, hx⟩ => Set.mem_biUnion (show t ∈ {t ∈ C | (t ∩ O).Nonempty} from ⟨ht, x, hx, h⟩) hx)
      ((hf.sep _).isClosed_biUnion fun t ht => hc t ht.1)
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 (this hy)
  obtain ⟨x, hx⟩ := QuasiSober.sober (hi t ht.1) (hc t ht.1)
  exact ⟨x, ⟨(hx.mem_open_set_iff hO).2 ht.2, t, ht.1, hx.mem⟩, hx.def ▸ hyt⟩

theorem small_closure [LocallyOfFiniteType f] (T d) (h : IsSmall f T d) (hT : IsLocallyClosed T) : IsSmall f (closure T) d := by
  rw [small_iff] at h ⊢
  intro y hy
  obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq y
  have : IsNoetherian (X.affineCover.X i) := { __ := LocallyOfFiniteType.isLocallyNoetherian (X.affineCover.f i ≫ f) }
  obtain ⟨x, hx, hxy⟩ := exists_generic (hT.preimage (X.affineCover.f i).continuous)
    ((X.affineCover.f i).isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hy)
  have h' := h _ hx
  rw [← td_comp_of_locallyQuasiFinite] at h' ⊢
  obtain ⟨e, he⟩ := exists_nat h'
  exact ((TranscendenceDegreeLEOn.pt_iff _ _ e).1 (TranscendenceDegreeLEOn.spec _ ((TranscendenceDegreeLEOn.pt_iff _ _ e).2 he.le) hxy)).trans_lt (he ▸ h')

theorem relProj_id : IsRelProj f (𝟙 X) := by
  obtain ⟨P, q, s, hq, hs⟩ : ∃ (P : Scheme.{0}) (q : P ⟶ Sp κ) (s : Sp κ ⟶ P), EtaleCohomologyTheory.IsProj q ∧ s ≫ q = 𝟙 _ := by
    obtain ⟨a, ha, -⟩ := (projLine_chart_isA1 κ 0 1 (by decide) _ (𝟙 _) fun _ => 0).exists
    exact ⟨_, ProjSpace.π κ 1, _, ⟨1, 𝟙 _, inferInstance, Category.id_comp _⟩, (Category.assoc _ _ _).trans ha⟩
  have w : 𝟙 X ≫ f = (f ≫ s) ≫ q := by simp [hs]
  have := hq.isProper
  have : IsFinite (pullback.lift _ _ w ≫ pullback.fst f q) := by
    rw [pullback.lift_fst]; infer_instance
  exact ⟨P, q, f ≫ s, w, hq, .of_comp _ (pullback.fst f q)⟩

theorem relProj_comp {Z : Scheme.{0}} (π : Y ⟶ X) (i : Z ⟶ Y) [IsFinite i] : IsRelProj f π → IsRelProj f (i ≫ π) := by
  rintro ⟨P, q, e, h, hq, hf⟩
  refine ⟨P, q, i ≫ e, by simp [h], hq, ?_⟩
  have : pullback.lift (i ≫ π) (i ≫ e) (by simp [h]) = i ≫ pullback.lift π e h := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
  rw [this]; infer_instance

theorem pbc (π : Y ⟶ X) (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (hl : (l : κ) ≠ 0) : IsRelProj f π → IsProper π ∧ UniversalPushforwardBaseChange Λ π := by
  rintro ⟨P, q, e, h, hq, hf⟩
  have := hq.isProper
  have u : IsUnit ((l ^ n : ℕ) : κ) := by rw [Nat.cast_pow]; exact (pow_ne_zero n hl).isUnit
  have h1 : IsProper (pullback.lift π e h ≫ pullback.fst f q) := inferInstance
  have h2 := (universalPushforwardBaseChange_integral (Λ := Λ) (pullback.lift π e h)).comp ((properBaseChange_of_isProj u hq).bc (IsPullback.of_hasPullback f q).flip)
  rw [pullback.lift_fst] at h1 h2
  exact ⟨h1, h2⟩

theorem isRelProj_of_isPullback_field {κ' : Type} [Field κ'] (φ : κ →+* κ') {X' Y' : Scheme.{0}} {f' : X' ⟶ Sp κ'} {g : X' ⟶ X} (sq : IsPullback g f' f (specMapOfRingHom₂ φ))
    {π : Y ⟶ X} {π' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq' : IsPullback g' π' π g) : IsRelProj f π → IsRelProj f' π' := by
  rintro ⟨P, q, e, h, hq, hf⟩
  have w : (g' ≫ e) ≫ q = (π' ≫ f') ≫ specMapOfRingHom₂ φ := by rw [Category.assoc, ← h, sq'.w_assoc, sq.w, Category.assoc]
  refine ⟨_, pullback.snd q (specMapOfRingHom₂ φ), pullback.lift _ _ w, (pullback.lift_snd _ _ _).symm, hq.bc φ (.of_hasPullback _ _), ?_⟩
  have b : IsPullback (pullback.map f' (pullback.snd q (specMapOfRingHom₂ φ)) f q g (pullback.fst _ _) (specMapOfRingHom₂ φ) sq.w.symm pullback.condition.symm)
      (pullback.fst _ _) (pullback.fst f q) g := by
    refine .of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f q).flip
    rw [pullback.lift_snd, sq.w]
    exact (IsPullback.of_hasPullback f' _).flip.paste_horiz (.of_hasPullback q _)
  refine MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_bot (h₁₁ := g') ?_ ?_ b) hf
  · rw [pullback.lift_fst, pullback.lift_fst]; exact sq'
  · apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, sq'.w]

theorem isIso_restrict_of_isPullback {X' Y' : Scheme.{0}} {g : X' ⟶ X} {π : Y ⟶ X} {π' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g' π' π g) (W : X.Opens)
    (h : IsIso (π ∣_ W)) : IsIso (π' ∣_ g ⁻¹ᵁ W) := by
  have s := (isPullback_morphismRestrict π' (g ⁻¹ᵁ W)).paste_vert sq.flip
  rw [← morphismRestrict_ι] at s
  exact (IsPullback.of_bot' s (isPullback_morphismRestrict π W)).isIso_fst_of_isIso h

theorem isSmall_baseChange {k : Type} [Field k] [Algebra k κ] [Algebra.IsIntegral k κ] (a : Y ⟶ Sp k) (T d) (h : IsSmall a T d) :
    IsSmall (pullback.snd a (specMapOfRingHom₂ (algebraMap k κ))) (pullback.fst a (specMapOfRingHom₂ (algebraMap k κ)) ⁻¹' T) d := by
  rw [small_iff] at h ⊢
  intro y hy
  have : IsIntegralHom (specMapOfRingHom₂ (algebraMap k κ)) := IsIntegralHom.SpecMap_iff.2 (Algebra.IsIntegral.isIntegral (R := k))
  refine (td_le_td_comp_algebraMap (k := k) _ y).trans_lt ?_
  rw [← pullback.condition, td_comp_of_isIntegralHom]
  exact h _ hy

theorem bc_snd {κ' : Type} [Field κ'] (φ : κ →+* κ') (π : Y ⟶ X) :
    UnitarySimilitudeShimura.bcMap (f := π ≫ f) φ π rfl ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem isPullback_fst_bcMap {κ' : Type} [Field κ'] (φ : κ →+* κ') (π : Y ⟶ X) :
    IsPullback (pullback.fst (π ≫ f) (specMapOfRingHom₂ φ)) (UnitarySimilitudeShimura.bcMap (f := π ≫ f) φ π rfl) π (pullback.fst f (specMapOfRingHom₂ φ)) := by
  refine .of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback f (specMapOfRingHom₂ φ))
  rw [bc_snd]
  exact .of_hasPullback _ _

end MixedBaseChange

open MixedBaseChange in
theorem baseChange_laws : SchemeBaseChangeLaws where
  small f d W _ _ h := small f d W h
  restrict f j _ T d := isSmall_preimage_iff_of_quasiFinite f j T d
  closure f _ T d := small_closure f T d
  finite f j _ d := by simpa using isSmall_preimage_iff_of_quasiFinite f j Set.univ d
  comp f π i _ := ⟨relProj_id f, relProj_comp f π i⟩
  pbc f π Λ _ _ _ _ := pbc f π Λ
  relProjective f π := isRelProj_of_isPullback_field f _ (.of_hasPullback _ _) (isPullback_fst_bcMap f _ π)
  iso f π W := isIso_restrict_of_isPullback (isPullback_fst_bcMap f _ π) W
  modif {k _ _} f d π W h := by
    refine ⟨isRelProj_of_isPullback_field f _ (.of_hasPullback _ _) (isPullback_fst_bcMap f _ π) h.1, isIso_restrict_of_isPullback (isPullback_fst_bcMap f _ π) W h.2.1,
      isSmall_baseChange f _ d h.2.2.1, ?_⟩
    rw [bc_snd, ← Scheme.Hom.comp_preimage, ← (isPullback_fst_bcMap f _ π).w]
    exact isSmall_baseChange (π ≫ f) _ d h.2.2.2

end MainClauses.ArithmeticGeometry.Mixed
