import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteLevel
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.Mixed.Unr

theorem range_eq {P X Y Z : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) : Set.range b = g ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨a z, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h.w]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback h x y hx
    exact ⟨z, hz⟩

def pullbackFamily {Y Y₀ : Scheme.{0}} (q : Y ⟶ Y₀) (Q : ∀ Z : Scheme.{0}, (Z ⟶ Y₀) → Prop) (Z : Scheme.{0}) (i : Z ⟶ Y) : Prop :=
  ∃ (Z₀ : Scheme.{0}) (i₀ : Z₀ ⟶ Y₀) (b : Z ⟶ Z₀), Q Z₀ i₀ ∧ IsPullback b i i₀ q

theorem family {Y Y₀ : Scheme.{0}} (q : Y ⟶ Y₀) {Q} (h : IsFamily Q) : IsFamily (pullbackFamily q Q) where
  closed := fun _ _ ⟨_, i₀, _, h₀, hp⟩ => MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp (h.closed _ i₀ h₀)
  top := ⟨_, _, q, h.top, IsPullback.of_vert_isIso ⟨by simp⟩⟩
  inter := fun _ _ _ _ ⟨_, i₀, _, h₀, hp⟩ ⟨_, i₁, _, h₁, hp'⟩ => by
    obtain ⟨Z, c, hc, hr⟩ := h.inter _ _ _ _ h₀ h₁
    refine ⟨_, pullback.snd c q, ⟨_, c, _, hc, IsPullback.of_hasPullback c q⟩, ?_⟩
    rw [range_eq hp, range_eq hp', range_eq (IsPullback.of_hasPullback c q), hr, Set.preimage_inter]

theorem covered {Y Y₀ : Scheme.{0}} (q : Y ⟶ Y₀) {Q} {U : Y₀.Opens} (h : IsCovered Q U) : IsCovered (pullbackFamily q Q) (q ⁻¹ᵁ U) := by
  obtain ⟨n, Z, i, hi, hU⟩ := h
  refine ⟨n, _, fun a => pullback.snd (i a) q, fun a => ⟨_, _, _, hi a, IsPullback.of_hasPullback _ _⟩, ?_⟩
  change q ⁻¹' (U : Set Y₀)ᶜ = _
  rw [hU, Set.preimage_iUnion]
  exact Set.iUnion_congr fun a => (range_eq (IsPullback.of_hasPullback (i a) q)).symm

theorem smoothOver {R₀ R : Type} [CommRing R₀] [CommRing R] (φ : R₀ →+* R) {Y Y₀ : Scheme.{0}} {q : Y ⟶ Y₀} {g : Y ⟶ Sp R} {g₀ : Y₀ ⟶ Sp R₀}
    (hq : IsPullback q g g₀ (specMapOfRingHom₂ φ)) {Q} (h : IsSmoothOver Q g₀) : IsSmoothOver (pullbackFamily q Q) g := by
  refine ⟨family q h.1, ?_⟩
  rintro Z i ⟨_, i₀, b, h₀, hp⟩
  obtain ⟨d, hd⟩ := h.2 _ _ h₀
  have hs := hp.paste_vert hq
  refine ⟨d, ?_⟩
  rw [← hs.isoPullback_hom_snd]
  exact sp_comp_of_fe (sp_pullback_snd_spm hd φ) _ ⟨inferInstance, inferInstance⟩

theorem specMap_comp_specMap₂₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) : specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ (b.comp a) :=
  (Spec.map_comp _ _).symm

theorem fix {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) {R₀ R K : Type} [CommRing R₀] [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] (φ : R₀ →+* R)
    (γ : R →+* R) (σ : K →+* K) (h₀ : γ.comp φ = φ) (h₁ : (IsLocalRing.residue R).comp γ = IsLocalRing.residue R)
    (h₂ : σ.comp (algebraMap R K) = (algebraMap R K).comp γ) {X₀ X X' : Scheme.{0}} {f₀ : X₀ ⟶ Sp R₀} {f : X ⟶ Sp R} {f' : X' ⟶ Sp K} {a : X ⟶ X₀} {a' : X' ⟶ X₀}
    (h : IsPullback a f f₀ (specMapOfRingHom₂ φ)) (h' : IsPullback a' f' f₀ (specMapOfRingHom₂ ((algebraMap R K).comp φ))) (W : X₀.Opens) (hL : IsLisse Λ K f (a ⁻¹ᵁ W))
    (τ : X' ⟶ X') (t₁ : τ ≫ a' = a') (t₂ : τ ≫ f' = f' ≫ specMapOfRingHom₂ σ) (i : ℕ) (x) :
    RelativeEtaleCohomology₂.pull τ (a' ⁻¹ᵁ W) (a' ⁻¹ᵁ W) (ModuleCat.of Λ Λ) i x = x := by
  obtain ⟨c, c₁, c₂⟩ : ∃ c : X ⟶ X, c ≫ a = a ∧ c ≫ f = f ≫ specMapOfRingHom₂ γ :=
    ⟨h.lift a (f ≫ specMapOfRingHom₂ γ) (by rw [Category.assoc, specMap_comp_specMap₂₂, h₀, h.w]), h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  obtain ⟨e, e₁, e₂⟩ : ∃ e : X' ⟶ X, e ≫ a = a' ∧ e ≫ f = f' ≫ specMapOfRingHom₂ (algebraMap R K) :=
    ⟨h.lift a' (f' ≫ specMapOfRingHom₂ _) (by rw [Category.assoc, specMap_comp_specMap₂₂, h'.w]), h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  subst e₁
  have he : IsPullback e f' f (specMapOfRingHom₂ (algebraMap R K)) := IsPullback.of_right (by rw [specMap_comp_specMap₂₂]; exact h') e₂ h
  have hs := IsPullback.of_hasPullback f (specMapOfRingHom₂ (IsLocalRing.residue R))
  generalize pullback.fst f (specMapOfRingHom₂ (IsLocalRing.residue R)) = s at hs
  have sc : s ≫ c = s := h.hom_ext (by rw [Category.assoc, c₁]) (by rw [Category.assoc, c₂, ← Category.assoc, hs.w, Category.assoc, specMap_comp_specMap₂₂, h₁])
  have ec : τ ≫ e = e ≫ c := h.hom_ext (by rw [Category.assoc, t₁, Category.assoc, c₁])
    (by rw [Category.assoc, e₂, ← Category.assoc, t₂, Category.assoc, Category.assoc, c₂, ← Category.assoc e, e₂, Category.assoc, specMap_comp_specMap₂₂, specMap_comp_specMap₂₂, h₂])
  have cW : c ⁻¹ᵁ a ⁻¹ᵁ W ≤ a ⁻¹ᵁ W := by rw [← Scheme.Hom.comp_preimage, c₁]
  have tW : τ ⁻¹ᵁ e ⁻¹ᵁ a ⁻¹ᵁ W ≤ e ⁻¹ᵁ a ⁻¹ᵁ W := by rw [← Scheme.Hom.comp_preimage e, ← Scheme.Hom.comp_preimage, t₁]
  have hc (y) : RelativeEtaleCohomology₂.pull c (a ⁻¹ᵁ W) (a ⁻¹ᵁ W) (ModuleCat.of Λ Λ) i y = y :=
    (hL.2 s _ hs i).1 (by rw [← H.pull_comp _ _ _ _ _ _ _ _ cW le_rfl, sc])
  have key (x) : RelativeEtaleCohomology₂.pull τ (e ⁻¹ᵁ a ⁻¹ᵁ W) (e ⁻¹ᵁ a ⁻¹ᵁ W) (ModuleCat.of Λ Λ) i x = x := by
    obtain ⟨y, rfl⟩ := (hL.1 e _ he i).2 x
    rw [← H.pull_comp _ _ _ _ _ _ _ _ le_rfl tW, ec, H.pull_comp _ _ _ _ _ _ _ _ cW le_rfl, hc]
  exact key x

theorem inertia {k : CharactersWithLocalConditions.Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (g : Gal(CharactersWithLocalConditions.Qb/k)) (hg : g ∈ v.P.inertia Gal(CharactersWithLocalConditions.Qb/k)) :
    ∃ γ : UnitarySimilitudeShimura.ClosureValuationRing v.P →+* UnitarySimilitudeShimura.ClosureValuationRing v.P, γ.comp v.toO = v.toO ∧ (IsLocalRing.residue _).comp γ = IsLocalRing.residue _ ∧
      (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) CharactersWithLocalConditions.Qb) = (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) CharactersWithLocalConditions.Qb).comp γ := by
  have hi : g.restrictScalars ℚ ∈ v.P.inertia CharactersWithLocalConditions.G := fun x => hg x
  have hd : g.restrictScalars ℚ ∈ CharactersWithLocalConditions.Dec v.P ⊓ CharactersWithLocalConditions.Gal k :=
    ⟨Ideal.inertia_le_stabilizer _ hi, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => g.commutes ⟨x, hx⟩⟩
  refine ⟨Van.Tr.gO v _ hd, Van.Tr.gO_comp_toO v _ hd, ?_, Van.Tr.comp_toQ_eq_toQ_comp_gO v _ hd⟩
  refine IsLocalization.ringHom_ext v.P.primeCompl (RingHom.ext fun x => ?_)
  have hx : Van.Tr.gO v _ hd (algebraMap _ _ x) = algebraMap _ _ (g.restrictScalars ℚ • x) := Localization.localRingHom_to_map _ _ _ _ x
  simp only [RingHom.comp_apply]
  rw [hx, ← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.P _).2 (hi x)

theorem unit {k : CharactersWithLocalConditions.Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (ℓ : ℕ) (h : (ℓ : 𝓞 k) ∉ w.asIdeal) : IsUnit (ℓ : UnitarySimilitudeShimura.ClosureValuationRing v.P) := by
  have := (IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers w) (⟨ℓ, h⟩ : w.asIdeal.primeCompl)).map v.toO
  simpa using this

theorem crossing (hHR : RelativeCohomologyLawsAllRings) (hChg : St_Chg) (hSpread : St_Spread) (hSpec : St_Spec) (k : CharactersWithLocalConditions.Fld) [NumberField k] {Y O : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (Q)
    (j : O ⟶ Y) [IsOpenImmersion j] (W : Y.Opens) (hQ : IsSmoothFamily Q g) (hO : IsCovered Q j.opensRange) (hW : IsCovered Q W) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 k) in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (ℓ : 𝓞 k) ∉ w.asIdeal → ∀ v : UnitarySimilitudeShimura.Over k w,
      ∀ s ∈ v.P.inertia Gal(CharactersWithLocalConditions.Qb/k), ∀ n x, (relTower (j ≫ g) (j ⁻¹ᵁ W) ℓ i).act s n x = x := by
  filter_upwards [hSpread k g Q _ W hQ hO hW] with w ⟨Y₀, g₀, p, Q₀, O₀, W₀, hp, hQ₀, hO₀, hW₀, eO, eW⟩ ℓ _ i hℓ v s hs n x
  subst eW
  rcases n with _ | n
  · exact ((hChg ℓ 0).1 _ i).elim _ _
  obtain ⟨e, he⟩ := (hChg ℓ (n + 1)).2
  obtain ⟨γ, h₀, h₁, h₂⟩ := inertia v s hs
  have := Van.trait_OP v.P
  obtain ⟨d, hd, -⟩ := hQ₀.2 _ _ hQ₀.1.top
  rw [Category.id_comp] at hd
  have : Smooth g₀ := SmoothOfRelativeDimension.smooth d g₀
  have : IsNoetherianRing (UnitarySimilitudeShimura.LocalizedIntegers w) := IsLocalization.isNoetherianRing w.asIdeal.primeCompl _ inferInstance
  have : IsLocallyNoetherian Y₀ := LocallyOfFiniteType.isLocallyNoetherian g₀
  have hq := IsPullback.of_hasPullback g₀ (specMapOfRingHom₂ v.toO)
  generalize pullback.fst g₀ (specMapOfRingHom₂ v.toO) = q at hq
  have hj := IsPullback.of_hasPullback O₀.ι q
  have hL := hSpec (ZMod (ℓ ^ (n + 1))) (l := ℓ) (n := n + 1) _ CharactersWithLocalConditions.Qb (unit v ℓ hℓ) _ _ (pullback.snd O₀.ι q) (q ⁻¹ᵁ W₀) (smoothOver _ hq hQ₀)
    (by rw [Scheme.Hom.opensRange_pullbackSnd, Scheme.Opens.opensRange_ι]; exact covered q hO₀) (covered q hW₀)
  rw [← Scheme.Hom.comp_preimage, ← hj.w, Scheme.Hom.comp_preimage] at hL
  obtain ⟨p', hp'⟩ : ∃ p' : O ⟶ O₀, p' ≫ O₀.ι = j ≫ p := ⟨_, IsOpenImmersion.lift_fac O₀.ι (j ≫ p) (by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    have : j y ∈ p ⁻¹ᵁ O₀ := eO ▸ ⟨y, rfl⟩
    exact this)⟩
  have hO' := (IsOpenImmersion.isPullback p' j O₀.ι p hp'.symm (by rw [Scheme.Opens.opensRange_ι, eO])).paste_vert hp
  have hη := (IsPullback.of_hasPullback (j ≫ g) (specMapOfRingHom₂ (algebraMap k CharactersWithLocalConditions.Qb))).paste_horiz hO'
  have hr : (algebraMap k CharactersWithLocalConditions.Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w) = (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) CharactersWithLocalConditions.Qb).comp v.toO := (Van.toQ_comp v).symm
  rw [specMap_comp_specMap₂₂, hr] at hη
  have hV : (pullback.fst (j ≫ g) (specMapOfRingHom₂ (algebraMap k CharactersWithLocalConditions.Qb)) ≫ p') ⁻¹ᵁ O₀.ι ⁻¹ᵁ W₀ = fibreOpen (j ≫ g) (j ⁻¹ᵁ p ⁻¹ᵁ W₀) := by
    rw [← Scheme.Hom.comp_preimage, Category.assoc, hp']
    rfl
  have key := fix (hHR _) v.toO γ _ h₀ h₁ h₂ (hj.paste_vert hq) hη _ hL (gal (j ≫ g) s) (by rw [← Category.assoc, gal_fst])
    (galMap_snd _ _ _ (RingHom.ext s.commutes)) i
  rw [hV] at key
  obtain ⟨y, rfl⟩ := (e (fibreOpen (j ≫ g) (j ⁻¹ᵁ p ⁻¹ᵁ W₀)) i).surjective x
  refine (he (gal (j ≫ g) s) _ _ i y ?_).symm.trans (congrArg _ (key y))
  rw [← Scheme.Hom.comp_preimage, gal_fst]

theorem space {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (T : St_Tow G ℓ) {A : Tower G ℓ} (hA : A.Lawful) (g : G) (h : ∀ n x, A.act g n x = x) : A.space.act g = 1 := by
  have : A.limMap A (A.act g) = LinearMap.id := LinearMap.ext fun x => Subtype.ext (funext fun n => (T.act hA g x n).trans (h n _))
  change (A.limMap A (A.act g)).baseChange ℚ_[ℓ] = LinearMap.id
  rw [this, LinearMap.baseChange_id]

theorem transfer {G K : Type} [Field K] {A B : OperatorSpace G K} (h : A.Iso B) {g : G} (hg : A.act g = 1) : B.act g = 1 := by
  obtain ⟨e, he⟩ := h
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  exact (he g y).symm.trans (by rw [hg]; rfl)

theorem pair (hT : TowerLimitLaws) (hHR : RelativeCohomologyLawsAllRings) (hChg : St_Chg) (hRed : St_Reduce) (hSpread : St_Spread) (hSpec : St_Spec) (k : CharactersWithLocalConditions.Fld) [NumberField k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U : X.Opens) (hf : IsSeparatedOfFiniteType f) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 k) in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (ℓ : 𝓞 k) ∉ w.asIdeal → IsUnramifiedAt (relative f U ℓ i) w := by
  obtain ⟨Y, O, g, Q, j, _, W, hQ, hO, hW, hu⟩ := hRed k f U hf
  filter_upwards [crossing hHR hChg hSpread hSpec k g Q j W hQ hO hW] with w hw ℓ _ i hℓ P hP hPw s hs
  obtain ⟨u, hu, hi⟩ := hu ℓ i
  exact space (hT _ ℓ) hu.left s fun n x => hi n ((hu.act s n x).trans (hw ℓ (i + 1) hℓ ⟨P, hP, hPw.over⟩ s hs n _))

end Unr

theorem unramified : TowerLimitLaws → RelativeCohomologyLawsAllRings → St_Chg → St_Rels → St_Reduce → St_Spread → St_Spec → Unramified := by
  intro hT hHR hChg hRel hRed hSpread hSpec k _ X f U hf
  filter_upwards [Unr.pair hT hHR hChg hRed hSpread hSpec k f U hf, Unr.pair hT hHR hChg hRed hSpread hSpec k f ⊤ hf] with w h h' ℓ _ i hℓ
  refine ⟨fun P hP hPw s hs => ?_, h ℓ i hℓ⟩
  obtain ⟨a, b⟩ := (hRel k ℓ).top f i
  exact Unr.transfer b (Unr.transfer ((hT _ ℓ).iso a).1 (h' ℓ i hℓ P hP hPw s hs))

end MainClauses.ArithmeticGeometry.Mixed
