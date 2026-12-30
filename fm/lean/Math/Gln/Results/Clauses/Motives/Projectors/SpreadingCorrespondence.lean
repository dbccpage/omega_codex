import Gln.Results.Clauses.Motives.Projectors.Steps
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Projector

namespace Model

theorem factor {C X C' X' Z Y : Scheme.{0}} {q : C ⟶ Z} {c : C ⟶ X} {a : Z ⟶ Y} {p : X ⟶ Y} {q' : C' ⟶ Z} {c' : C' ⟶ X'} {p' : X' ⟶ Y}
    (h : IsPullback q c a p) (h' : IsPullback q' c' a p') (r : X' ⟶ X) (e : r ≫ p = p') : ∃ s : C' ⟶ C, s ≫ q = q' ∧ IsPullback s c' c r := by
  subst e
  exact ⟨_, h.lift_fst _ _ _, h'.of_right' h⟩

theorem isPullback_map {C X Z Y S' S : Scheme.{0}} {q : C ⟶ Z} {c : C ⟶ X} {a : Z ⟶ Y} {p : X ⟶ Y} {f : X ⟶ S'} {g : C ⟶ S'} {y : Y ⟶ S}
    {z : Z ⟶ S} {m : S' ⟶ S} (hX : IsPullback p f y m) (hC : IsPullback q g z m) (hc : c ≫ f = g) (ha : a ≫ y = z) (e : q ≫ a = c ≫ p) :
    IsPullback q c a p := by
  subst hc ha
  exact hC.of_bot e hX

theorem exists_closure {C Z V S' S : Scheme.{0}} {q : C ⟶ Z} {g : C ⟶ S'} {z : Z ⟶ S} {m : S' ⟶ S} [Flat m] [Mono m] [QuasiCompact m] [IsProper z]
    (hC : IsPullback q g z m) (v : V ⟶ S) [IsProper v] (G : C ⟶ V) (hG : G ≫ v = g ≫ m) :
    ∃ (C₀ : Scheme.{0}) (a : C₀ ⟶ V) (q₀ : C ⟶ C₀), IsProper (a ≫ v) ∧ IsPullback q₀ g (a ≫ v) m ∧ q₀ ≫ a = G := by
  let w : pullback z v ⟶ S := pullback.snd z v ≫ v
  have sq := IsPullback.of_hasPullback w m
  let Γ : C ⟶ pullback z v := pullback.lift q G (hC.w.trans hG.symm)
  have Γ₁ : Γ ≫ pullback.fst z v = q := pullback.lift_fst _ _ _
  have Γ₂ : Γ ≫ pullback.snd z v = G := pullback.lift_snd _ _ _
  let e : C ⟶ pullback w m := pullback.lift Γ g (by rw [← hG, ← Γ₂, Category.assoc])
  have e₁ : e ≫ pullback.fst w m = Γ := pullback.lift_fst _ _ _
  have e₂ : e ≫ pullback.snd w m = g := pullback.lift_snd _ _ _
  let t : pullback w m ⟶ C := hC.lift (pullback.fst w m ≫ pullback.fst z v) (pullback.snd w m)
    (by rw [Category.assoc, pullback.condition]; exact sq.w)
  have t₁ : t ≫ q = pullback.fst w m ≫ pullback.fst z v := hC.lift_fst _ _ _
  have t₂ : t ≫ g = pullback.snd w m := hC.lift_snd _ _ _
  have : IsProper (pullback.snd z v) := MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) inferInstance
  have proper : IsProper w := inferInstanceAs (IsProper (pullback.snd z v ≫ v))
  have : IsProper (t ≫ g) := t₂ ▸ MorphismProperty.of_isPullback (P := @IsProper) sq proper
  have : IsSeparated t := IsSeparated.of_comp t g
  have retract : e ≫ t = 𝟙 C := hC.hom_ext (by rw [Category.assoc, t₁, ← Category.assoc, e₁, Γ₁, Category.id_comp])
    (by rw [Category.assoc, t₂, e₂, Category.id_comp])
  have : IsClosedImmersion (e ≫ t) := by rw [retract]; infer_instance
  have : IsClosedImmersion e := IsClosedImmersion.of_comp e t
  have : Flat (pullback.fst w m) := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : QuasiCompact (pullback.fst w m) := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e (pullback.fst w m)).paste_vert sq
  rw [e₂] at square
  refine ⟨_, (e ≫ pullback.fst w m).imageι ≫ pullback.snd z v, (e ≫ pullback.fst w m).toImage, inferInstance, ?_, ?_⟩
  · rwa [Category.assoc]
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, e₁, Γ₂]

end Model

open Model in
theorem st_model : St_model := by
  intro finite k _ X f d c hf
  obtain ⟨Y, n, e, model⟩ := Etale.exists_integralModel hf
  obtain ⟨Z, n', e', he', q₁, hZ⟩ := Etale.exists_integralModel c.variety
  have good := model.eventually hf
  obtain ⟨he, p₀, hY⟩ := model
  have := Space.isProper (𝓞 k) n
  have := Space.isProper (𝓞 k) n'
  have proper : IsProper (e ≫ Space.π (𝓞 k) n) := inferInstance
  generalize e ≫ Space.π (𝓞 k) n = y at good hY proper
  have := IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 k)) (S := k)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors (𝓞 k))))
  have : IsProper (pullback.snd y y) := MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) proper
  have w₁ : (c.c₁ ≫ p₀) ≫ y = c.g ≫ spectrumMap₂ (algebraMap (𝓞 k) k) := by rw [Category.assoc, hY.w, ← Category.assoc, c.h₁]
  have w₂ : (c.c₂ ≫ p₀) ≫ y = c.g ≫ spectrumMap₂ (algebraMap (𝓞 k) k) := by rw [Category.assoc, hY.w, ← Category.assoc, c.h₂]
  obtain ⟨C₀, a, q₀, proper', hC, ha⟩ := exists_closure hZ (pullback.snd y y ≫ y) (pullback.lift _ _ (w₁.trans w₂.symm))
    (by rw [← Category.assoc, pullback.lift_snd, w₂])
  have a₁ : (a ≫ pullback.fst y y) ≫ y = a ≫ pullback.snd y y ≫ y := by rw [Category.assoc, pullback.condition]
  have a₂ : (a ≫ pullback.snd y y) ≫ y = a ≫ pullback.snd y y ≫ y := Category.assoc _ _ _
  have b₁ : q₀ ≫ a ≫ pullback.fst y y = c.c₁ ≫ p₀ := by rw [← Category.assoc, ha, pullback.lift_fst]
  have b₂ : q₀ ≫ a ≫ pullback.snd y y = c.c₂ ≫ p₀ := by rw [← Category.assoc, ha, pullback.lift_snd]
  generalize a ≫ pullback.snd y y ≫ y = z at proper' hC a₁ a₂
  generalize a ≫ pullback.fst y y = α₁ at a₁ b₁
  generalize a ≫ pullback.snd y y = α₂ at a₂ b₂
  obtain ⟨_, -, generic⟩ := factor (isPullback_map hY hC c.h₂ a₂ b₂) (ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap (𝓞 k) k) α₂ a₂) _
    (hY.lift_fst _ (pullback.snd _ _) pullback.condition)
  filter_upwards [good, finite k C₀ Y z y α₂ a₂ proper' proper (MorphismProperty.of_isPullback (P := @IsFinite) generic c.finite)]
    with v ⟨Y', f₀, j, ⟨variety, _⟩, hj⟩ fin
  have comp : spectrumMap₂ (LocalizedIntegers.toK v) ≫ spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v)) = spectrumMap₂ (algebraMap (𝓞 k) k) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (LocalizedIntegers.toK v).comp _ = _ from RingHom.ext (GoodReductionPurity.localRingToField_algebraMap v)]
  have hi := IsPullback.of_hasPullback z (spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v)))
  obtain ⟨p, pj, hp⟩ := factor hj hY _ comp
  obtain ⟨q, qi, hq⟩ := factor hi hC _ comp
  have lift (α : C₀ ⟶ Y) (γ : c.C ⟶ X) (hα : α ≫ y = z) (hγ : γ ≫ f = c.g) (b : q₀ ≫ α = γ ≫ p₀) :
      ∃ β : bc z (algebraMap (𝓞 k) (LocalizedIntegers v)) ⟶ Y', pullback.fst _ _ ≫ α = β ≫ j ∧ β ≫ f₀ = pullback.snd _ _ ∧ q ≫ β = γ ≫ p := by
    have w := (Category.assoc _ α y).trans ((congrArg (_ ≫ ·) hα).trans hi.w)
    refine ⟨hj.lift _ _ w, (hj.lift_fst _ _ _).symm, hj.lift_snd _ _ _, hj.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hj.lift_fst, ← Category.assoc, qi, b, Category.assoc, pj]
    · rw [Category.assoc, hj.lift_snd, hq.w, Category.assoc, hp.w, ← Category.assoc, hγ]
  obtain ⟨β₁, -, h₁, u₁⟩ := lift α₁ c.c₁ a₁ c.h₁ b₁
  obtain ⟨β₂, l₂, h₂, u₂⟩ := lift α₂ c.c₂ a₂ c.h₂ b₂
  obtain ⟨_, -, near⟩ := factor (ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap (𝓞 k) (LocalizedIntegers v)) α₂ a₂) (isPullback_map hj hi h₂ a₂ l₂) _
    (pullback.lift_fst j f₀ hj.w)
  obtain ⟨_, -, geometric⟩ := factor (isPullback_map hp hq c.h₂ h₂ u₂) (ShimuraTowerCohomology.bcMap_isPullback (φ := LocalizedIntegers.toQ v) β₂ h₂) _
    (hp.lift_fst _ (pullback.snd _ _ ≫ spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)) (by rw [Category.assoc, ShimuraTowerCohomology.spectrumMap_comp_localizedIntegers, pullback.condition]))
  exact ⟨Y', f₀, p, ⟨_, _, β₁, β₂, h₁, h₂, MorphismProperty.of_isPullback (P := @IsFinite) near fin,
    MorphismProperty.of_isPullback (P := @IsFinite) geometric c.finite, MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) geometric c.etale⟩,
    q, variety, hp, hq, u₁, u₂⟩

end MainClauses.ArithmeticGeometry.Projector
