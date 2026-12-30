import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.NearbyCycles
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ProjectiveCompactification
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.PointSupportedTrace
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (l : ℕ)

def SpecialFibreLocalEquation : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (n : ℕ) (Y : A.M.Opens) (Z : Set A.M)
  [SmoothOfRelativeDimension n (Y.ι ≫ A.f)], IsClosed Z → Z ⊆ A.sp → DivLoc A Y Z → ∀ z : Y.toScheme, Y.ι.base z ∈ Z →
  ∃ (V : Y.toScheme.Opens) (Vs : SmallScheme₂) (_ : IsQuasiCompactSeparated Vs) (g : Vs ⟶ Sp (ResidueField O)) (_ : SmoothOfRelativeDimension n g)
    (i : Vs ⟶ V.toScheme) (_ : IsClosedImmersion i) (t : Γ(Vs, ⊤)),
    z ∈ V ∧ i ≫ V.ι ≫ Y.ι ≫ A.f = g ≫ specMapOfRingHom₂ (residue O) ∧ Set.range i.base = (V.ι ≫ Y.ι).base ⁻¹' A.sp ∧
    HasTransversalTangentAtZeros g t ∧ i.base ⁻¹' ((V.ι ≫ Y.ι).base ⁻¹' Z) = SectionZeroSet t

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AffineOpenSpecialFibre
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem not_mem_range_closedPoint_of_generic (A : IntegralModel₂ O K) (hm : maximalIdeal O ≠ ⊥) (p : A.M) (hp : p ∈ Set.range A.g) :
    A.f p ∉ Set.range (specMapOfRingHom₂ (residue O)).base := by
  rintro ⟨r, hr⟩
  obtain ⟨q, rfl⟩ := hp
  have e1 : A.f (A.g q) = specMapOfRingHom₂ (algebraMap O K) (A.fG q) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, A.sq.w]
  have h1 : (A.f (A.g q)).asIdeal = ⊥ := by
    rw [e1]
    have := Trait.fr (O := O) (K := K)
    haveI := (A.fG q).isPrime
    have hq : (A.fG q).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    change Ideal.comap (algebraMap O K) (A.fG q).asIdeal = ⊥
    rw [hq, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]
  have h2 : (A.f (A.g q)).asIdeal = maximalIdeal O := by
    rw [← hr]
    haveI := r.isPrime
    have hr0 : r.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    change Ideal.comap (residue O) r.asIdeal = _
    rw [hr0, ← RingHom.ker_eq_comap_bot, ker_residue]
  exact hm (h2.symm.trans h1)

theorem spec_fib (A : IntegralModel₂ O K) (n : ℕ) (hm : maximalIdeal O ≠ ⊥) {V : SmallScheme₂} [IsAffine V] (v : V ⟶ A.M)
    [IsOpenImmersion v] [SmoothOfRelativeDimension n (v ≫ A.f)] :
    ∃ (Vs : SmallScheme₂) (_ : IsQuasiCompactSeparated Vs) (g : Vs ⟶ Sp (ResidueField O)) (_ : SmoothOfRelativeDimension n g) (i : Vs ⟶ V)
      (_ : IsClosedImmersion i), i ≫ v ≫ A.f = g ≫ specMapOfRingHom₂ (residue O) ∧ Set.range i.base = v.base ⁻¹' A.sp := by
  haveI : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := O))
  haveI : SmoothOfRelativeDimension n (pullback.snd (v ≫ A.f) (specMapOfRingHom₂ (residue O))) :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) (IsPullback.of_hasPullback _ _) inferInstance
  haveI : IsAffine (pullback (v ≫ A.f) (specMapOfRingHom₂ (residue O))) :=
    isAffine_of_isAffineHom (pullback.fst (v ≫ A.f) (specMapOfRingHom₂ (residue O)))
  refine ⟨pullback (v ≫ A.f) (specMapOfRingHom₂ (residue O)), ⟨inferInstance, inferInstance⟩, pullback.snd _ _, inferInstance,
    pullback.fst _ _, inferInstance, pullback.condition, ?_⟩
  rw [Scheme.Pullback.range_fst]
  ext p
  simp only [Set.mem_preimage]
  constructor
  · intro h hg
    exact not_mem_range_closedPoint_of_generic A hm (v p) hg (by rwa [Scheme.Hom.comp_apply] at h)
  · intro h
    have hc : v p ∈ Set.range A.g ∪ Set.range (pullback.fst A.f (specMapOfRingHom₂ (residue O))) := by
      rw [ModelNoetherianSpace.cover A]; exact Set.mem_univ _
    rcases hc with hc | ⟨w, hw⟩
    · exact (h hc).elim
    · refine ⟨pullback.snd A.f (specMapOfRingHom₂ (residue O)) w, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]

end AffineOpenSpecialFibre
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericWeightSymmetry

def weightedCoverWeight {κ : Type} [Field κ] {E Γ : SmallScheme₂} (c : E ⟶ Γ) (w : LocallyConstant E ℤ) (Λ : Type) [CommRing Λ]
    (a : Sp κ ⟶ Γ) : Λ :=
  ((∑ᶠ e : {e : Sp κ ⟶ E // e ≫ c = a}, w (e.1 (closedPoint κ)) : ℤ) : Λ)

variable (Λ : Type) [CommRing Λ] (l : ℕ)

def FieldFunctionalSymmetry : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) (n : ℕ)
  ⦃X X' V V' G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) (f' : X' ⟶ Sp κ) [IsProper f] [IsProper f'], UniversalPushforwardBaseChange Λ f → UniversalPushforwardBaseChange Λ f' →
  ∀ (j : V ⟶ X) (j' : V' ⟶ X') [IsOpenImmersion j] [IsOpenImmersion j'] [IsAffine V] [IsAffine V']
  [SmoothOfRelativeDimension n (j ≫ f)] [SmoothOfRelativeDimension n (j' ≫ f')]
  (p₁ : G ⟶ X') (p₂ : G ⟶ X) [IsProper p₁] [IsProper p₂], p₁ ≫ f' = p₂ ≫ f → UniversalPushforwardBaseChange Λ p₁ → UniversalPushforwardBaseChange Λ p₂ →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q₁ : Γ ⟶ V') (q₂ : Γ ⟶ V), jΓ ≫ p₁ = q₁ ≫ j' → jΓ ≫ p₂ = q₂ ≫ j →
    Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j →
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q₂ = x}.Finite) →
    (∀ x : Sp κ ⟶ V', x ≫ j' ≫ f' = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q₁ = x}.Finite) →
  ∀ ⦃E E₂ E₁ : SmallScheme₂⦄ (c : E ⟶ Γ) [IsFinite c] [Etale (c ≫ q₂)] [Etale (c ≫ q₁)] (o₂ : E ⟶ E₂) (o₁ : E ⟶ E₁)
    [IsOpenImmersion o₂] [IsOpenImmersion o₁] (r₂ : E₂ ⟶ V) (r₁ : E₁ ⟶ V') [IsFinite r₂] [Etale r₂] [IsFinite r₁]
    [Etale r₁], o₂ ≫ r₂ = c ≫ q₂ → o₁ ≫ r₁ = c ≫ q₁ → ∀ w : LocallyConstant E ℤ,
  ∀ ⦃JV : D Λ X⦄ ⦃JV' : D Λ X'⦄ ⦃JG : D Λ G⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eV' : DerivedArrowOver j' 0 (done Λ V') JV')
    (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eV.IsExt0 → eV'.IsExt0 → eG.IsExt0 →
  ∀ ⦃P : D Λ X⦄ ⦃P' : D Λ X'⦄ (φ : DerivedArrowOver p₂ 0 JG P) (φ' : DerivedArrowOver p₁ 0 JG P'), φ.IsPush → φ'.IsPush →
  ∀ (u : DerivedArrowOver (𝟙 X) 0 JV P) (u' : DerivedArrowOver (𝟙 X') 0 JV' P'),
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → IsStalkWeight jΓ eG φ u (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) (weightedCoverWeight c w Λ)) →
    (∀ x : Sp κ ⟶ V', x ≫ j' ≫ f' = 𝟙 _ → IsStalkWeight jΓ eG φ' u' (x ≫ j') ((DerivedArrowOver.u x).comp eV' (x ≫ j') 0) (weightedCoverWeight c w Λ)) →
  ∀ (tV : EtaleHypercohomology JV (2 * n) →ₗ[Λ] Λ) (tV' : EtaleHypercohomology JV' (2 * n) →ₗ[Λ] Λ),
    Norm (l ^ k) hζ f eV n tV → Norm (l ^ k) hζ f' eV' n tV' → PerfOn (Set.range j) tV → PerfOn (Set.range j') tV' →
  ∀ (w₂ : EtaleHypercohomology P (2 * n)) (w₁ : EtaleHypercohomology P' (2 * n)), φ.act w₂ (2 * n) = φ'.act w₁ (2 * n) →
    tV (u.act w₂ (2 * n)) = tV' (u'.act w₁ (2 * n))

end GenericWeightSymmetry
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightUniquenessBaseChange
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ]

def WeightUniqueness : Prop := ∀ ⦃X G Γ : SmallScheme₂⦄ (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p → ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ]
  ⦃JG : D Λ G⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eG.IsExt0 → ∀ ⦃P K : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ (u : DerivedArrowOver (𝟙 X) 0 K P) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X) (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K),
  {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x}.Finite → ∀ m₁ m₂ : (Sp Ω ⟶ Γ) → Λ, IsStalkWeight jΓ eG φ u x ε m₁ →
    IsStalkWeight jΓ eG φ u x ε m₂ → ∀ a : Sp Ω ⟶ Γ, a ≫ jΓ ≫ p = x → m₁ a = m₂ a

def WeightBaseChange : Prop := ∀ ⦃X X' G G' Γ Γ' : SmallScheme₂⦄ (p : G ⟶ X) (p' : G' ⟶ X') (g : X' ⟶ X) (g' : G' ⟶ G),
  IsPullback g' p' p g → ∀ (jΓ : Γ ⟶ G) (jΓ' : Γ' ⟶ G') (h : Γ' ⟶ Γ) [IsOpenImmersion jΓ] [IsOpenImmersion jΓ'],
  ∀ sqΓ : IsPullback h jΓ' jΓ g',
  ∀ ⦃JG : D Λ G⦄ ⦃JG' : D Λ G'⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) (eG' : DerivedArrowOver jΓ' 0 (done Λ Γ') JG') (ψ : DerivedArrowOver g' 0 JG' JG),
    eG.IsExt0 → eG'.IsExt0 → eG'.comp ψ (jΓ' ≫ g') 0 = (DerivedArrowOver.u h).comp eG (jΓ' ≫ g') 0 sqΓ.w →
  ∀ ⦃P K : D Λ X⦄ ⦃P' K' : D Λ X'⦄ (φ : DerivedArrowOver p 0 JG P) (φ' : DerivedArrowOver p' 0 JG' P') (χ : DerivedArrowOver g 0 P' P), IsBC φ' φ ψ χ →
  ∀ (u : DerivedArrowOver (𝟙 X) 0 K P) (u' : DerivedArrowOver (𝟙 X') 0 K' P') (κ : DerivedArrowOver g 0 K' K), u'.comp χ g 0 = κ.comp u g 0 →
  ∀ {Ω : Type} [Field Ω] (x' : Sp Ω ⟶ X') (ε' : DerivedArrowOver x' 0 (done Λ (Sp Ω)) K') (m : (Sp Ω ⟶ Γ) → Λ),
    IsStalkWeight jΓ eG φ u (x' ≫ g) (ε'.comp κ (x' ≫ g) 0) m → IsStalkWeight jΓ' eG' φ' u' x' ε' fun a' => m (a' ≫ h)

def QfK : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (x : Sp K ⟶ A.G), x ≫ A.fG = 𝟙 _ → {z : Sp K ⟶ γ.C.M | z ≫ γ.c₂ = x ≫ A.g}.Finite

variable (l : ℕ) in
def WtLc : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (V V' : A.M.Opens) [Smooth (V.ι ≫ A.f)]
  [Smooth (V'.ι ≫ A.f)], A.HasProperBaseChange Λ → ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V'),
  (∀ (x : Sp K ⟶ V.toScheme) (xG : Sp K ⟶ A.G), xG ≫ A.fG = 𝟙 _ → x ≫ V.ι = xG ≫ A.g →
    IsStalkWeight L.jΓ L.eG L.φ L.u (x ≫ L.j) ((DerivedArrowOver.u x).comp L.eV (x ≫ L.j) 0) fun a =>
      ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = a ≫ (γ.Γo V' V).ι},
        γ.w (e.1 (closedPoint K)) : ℤ) : Λ)) ∧
  ∀ (x : Sp K ⟶ V'.toScheme) (xG : Sp K ⟶ A.G), xG ≫ A.fG = 𝟙 _ → x ≫ V'.ι = xG ≫ A.g →
    IsStalkWeight L.jΓ L.eG L.φ' L.u' (x ≫ L.j') ((DerivedArrowOver.u x).comp L.eV' (x ≫ L.j') 0) fun a =>
      ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = a ≫ (γ.Γo V' V).ι},
        γ.w (e.1 (closedPoint K)) : ℤ) : Λ)

end WeightUniquenessBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreRange
open IntegralModel₂ MiddleDegreeVanishing

theorem ptEq {A B C D : SmallScheme₂} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (h : a ≫ b = c ≫ d) (z : A) :
    b (a z) = d (c z) := by
  have := congrArg (fun m : A ⟶ D => m z) h
  exact this

theorem range_snd_eq_preimage_range {P X Y Z : SmallScheme₂} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback fst snd f g) :
    Set.range snd = g ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fst z, ptEq sq.w z⟩
  · rintro ⟨x, hx⟩
    obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hx
    refine ⟨sq.isoPullback.inv t, ?_⟩
    rw [← ht]
    show (sq.isoPullback.inv ≫ snd) t = _
    rw [IsPullback.isoPullback_inv_snd]

variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem generic_fibre_localData {A : IntegralModel₂ O K} {γ : WeightedCorrespondence A A} {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V')
    ⦃Xe Ve : SmallScheme₂⦄ (ie : Xe ⟶ L.X) (fe : Xe ⟶ Sp K) (sqe : IsPullback ie fe L.f (specMapOfRingHom₂ (algebraMap O K)))
    (je : Ve ⟶ Xe) (jee : Ve ⟶ V.toScheme) (sqw : IsPullback jee je L.j ie)
    ⦃Xe' Ve' : SmallScheme₂⦄ (ie' : Xe' ⟶ L.X') (fe' : Xe' ⟶ Sp K) (sqe' : IsPullback ie' fe' L.f' (specMapOfRingHom₂ (algebraMap O K)))
    (je' : Ve' ⟶ Xe') (jee' : Ve' ⟶ V'.toScheme) (sqw' : IsPullback jee' je' L.j' ie') :
    ∃ (Ge Γe : SmallScheme₂) (gG : Ge ⟶ L.G) (p₁e : Ge ⟶ Xe') (p₂e : Ge ⟶ Xe) (jΓe : Γe ⟶ Ge)
      (hΓ : Γe ⟶ (γ.Γo V' V).toScheme) (q₁e : Γe ⟶ Ve') (q₂e : Γe ⟶ Ve),
      IsPullback gG p₂e L.p₂ ie ∧ IsPullback gG p₁e L.p₁ ie' ∧ IsPullback hΓ jΓe L.jΓ gG ∧ IsOpenImmersion jΓe ∧
      p₁e ≫ fe' = p₂e ≫ fe ∧ jΓe ≫ p₁e = q₁e ≫ je' ∧ jΓe ≫ p₂e = q₂e ≫ je ∧ q₂e ≫ jee = hΓ ≫ L.q₂ ∧
      q₁e ≫ jee' = hΓ ≫ L.q₁ ∧ Set.range jΓe = p₁e ⁻¹' Set.range je' ∩ p₂e ⁻¹' Set.range je := by
  have sqG := IsPullback.of_hasPullback L.p₂ ie
  set gG := pullback.fst L.p₂ ie
  set p₂e := pullback.snd L.p₂ ie
  have w₁ : (gG ≫ L.p₁) ≫ L.f' = (p₂e ≫ fe) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [Category.assoc, L.hp, ← Category.assoc, sqG.w, Category.assoc, sqe.w, Category.assoc]
  set p₁e := sqe'.lift (gG ≫ L.p₁) (p₂e ≫ fe) w₁
  have hp₁ : p₁e ≫ ie' = gG ≫ L.p₁ := sqe'.lift_fst _ _ _
  have hf₁ : p₁e ≫ fe' = p₂e ≫ fe := sqe'.lift_snd _ _ _
  have sq₁ : IsPullback gG p₁e L.p₁ ie' := by
    refine IsPullback.of_bot ?_ hp₁.symm sqe'
    have o := sqG.paste_vert sqe
    rw [hf₁, L.hp]
    exact o
  have sqΓ := IsPullback.of_hasPullback L.jΓ gG
  set hΓ := pullback.fst L.jΓ gG
  set jΓe := pullback.snd L.jΓ gG
  have wq₂ : (hΓ ≫ L.q₂) ≫ L.j = (jΓe ≫ p₂e) ≫ ie := by
    rw [Category.assoc, ← L.h₂, ← Category.assoc, sqΓ.w, Category.assoc, sqG.w, Category.assoc]
  have wq₁ : (hΓ ≫ L.q₁) ≫ L.j' = (jΓe ≫ p₁e) ≫ ie' := by
    rw [Category.assoc, ← L.h₁, ← Category.assoc, sqΓ.w, Category.assoc, Category.assoc, hp₁]
  refine ⟨_, _, gG, p₁e, p₂e, jΓe, hΓ, sqw'.lift _ _ wq₁, sqw.lift _ _ wq₂, sqG, sq₁, sqΓ, inferInstance, hf₁,
    (sqw'.lift_snd _ _ _).symm, (sqw.lift_snd _ _ _).symm, sqw.lift_fst _ _ _, sqw'.lift_fst _ _ _, ?_⟩
  rw [range_snd_eq_preimage_range sqΓ, range_snd_eq_preimage_range sqw, range_snd_eq_preimage_range sqw', L.rng]
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff]
  rw [ptEq sqG.w z, ptEq hp₁.symm z]

end GenericFibreRange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace EtaleCoverSide
open IntegralModel₂ MiddleDegreeVanishing

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem isOpenImmersion_spm_algebraMap : IsOpenImmersion (specMapOfRingHom₂ (algebraMap O K)) := (inferInstance : Trait O K).op

theorem g_op (A : IntegralModel₂ O K) : IsOpenImmersion A.g := by
  have := isOpenImmersion_spm_algebraMap (O := O) (K := K)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance

omit [Trait O K] in
theorem exists_isPullback_genericFibre_open (A : IntegralModel₂ O K) (V : A.M.Opens) ⦃X Xe Ve : SmallScheme₂⦄ (f : X ⟶ Sp O) (j : V.toScheme ⟶ X)
    (hj : j ≫ f = V.ι ≫ A.f) (ie : Xe ⟶ X) (fe : Xe ⟶ Sp K) (sqe : IsPullback ie fe f (specMapOfRingHom₂ (algebraMap O K)))
    (je : Ve ⟶ Xe) (jee : Ve ⟶ V.toScheme) (sqw : IsPullback jee je j ie) :
    ∃ v : Ve ⟶ A.G, IsPullback jee v V.ι A.g ∧ v ≫ A.fG = je ≫ fe := by
  have w : (jee ≫ V.ι) ≫ A.f = (je ≫ fe) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [Category.assoc, ← hj, ← Category.assoc, sqw.w, Category.assoc, sqe.w, Category.assoc]
  refine ⟨A.sq.lift _ _ w, ?_, A.sq.lift_snd _ _ _⟩
  refine IsPullback.of_bot ?_ (A.sq.lift_fst _ _ _).symm A.sq
  rw [A.sq.lift_snd]
  have o := sqw.paste_vert sqe
  rw [hj] at o
  exact o

theorem eside (A C : IntegralModel₂ O K) {E : SmallScheme₂} (e : E ⟶ C.G) (c : C.M ⟶ A.M) (d : C.G ⟶ A.G) (hd : d ≫ A.g = C.g ≫ c)
    [IsFinite (e ≫ d)] [Etale (e ≫ d)] (V : A.M.Opens) ⦃X Xe Ve Γe : SmallScheme₂⦄ (f : X ⟶ Sp O) (j : V.toScheme ⟶ X)
    (hj : j ≫ f = V.ι ≫ A.f) (ie : Xe ⟶ X) (fe : Xe ⟶ Sp K) (sqe : IsPullback ie fe f (specMapOfRingHom₂ (algebraMap O K)))
    (je : Ve ⟶ Xe) (jee : Ve ⟶ V.toScheme) (sqw : IsPullback jee je j ie) (gC : Γe ⟶ C.G) [IsOpenImmersion gC]
    (q : Γe ⟶ Ve) (hq : gC ≫ C.g ≫ c = q ≫ jee ≫ V.ι) (hqf : gC ≫ C.fG = q ≫ je ≫ fe) (hdf : d ≫ A.fG = C.fG) :
    ∃ (E₂ : SmallScheme₂) (r₂ : E₂ ⟶ Ve) (o₂ : pullback e gC ⟶ E₂), IsFinite r₂ ∧ Etale r₂ ∧ IsOpenImmersion o₂ ∧
      o₂ ≫ r₂ = pullback.snd e gC ≫ q := by
  have := g_op (O := O) (K := K) A
  obtain ⟨v, specialOpenSquare, hvf⟩ := exists_isPullback_genericFibre_open A V f j hj ie fe sqe je jee sqw
  have hv : IsOpenImmersion v := by
    have := isOpenImmersion_spm_algebraMap (O := O) (K := K)
    have : IsOpenImmersion ie := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqe.flip inferInstance
    have : IsOpenImmersion jee := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqw.flip inferInstance
    have : IsOpenImmersion (v ≫ A.g) := by rw [← specialOpenSquare.w]; infer_instance
    exact IsOpenImmersion.of_comp v A.g
  have hgd : gC ≫ d = q ≫ v := by
    apply A.sq.hom_ext
    · rw [Category.assoc, hd, Category.assoc, hq, specialOpenSquare.w]
    · rw [Category.assoc, hdf, hqf, Category.assoc, hvf]
  let o₂ : pullback e gC ⟶ pullback (e ≫ d) v :=
    pullback.lift (pullback.fst e gC) (pullback.snd e gC ≫ q)
      (by rw [← Category.assoc, pullback.condition, Category.assoc, hgd, Category.assoc])
  refine ⟨pullback (e ≫ d) v, pullback.snd (e ≫ d) v, o₂, inferInstance, inferInstance, ?_, pullback.lift_snd _ _ _⟩
  have : IsOpenImmersion (o₂ ≫ pullback.fst (e ≫ d) v) := by rw [pullback.lift_fst]; infer_instance
  exact IsOpenImmersion.of_comp o₂ (pullback.fst (e ≫ d) v)

end EtaleCoverSide
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace OpenCorrespondenceClosedImmersion
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem closed_Γo {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (V' : A'.M.Opens) (V : A.M.Opens) :
    ∃ (q₁ : (γ.Γo V' V).toScheme ⟶ V'.toScheme) (q₂ : (γ.Γo V' V).toScheme ⟶ V.toScheme)
      (_ : q₁ ≫ V'.ι = (γ.Γo V' V).ι ≫ γ.c₁) (_ : q₂ ≫ V.ι = (γ.Γo V' V).ι ≫ γ.c₂)
      (w : q₁ ≫ V'.ι ≫ A'.f = q₂ ≫ V.ι ≫ A.f), IsClosedImmersion (pullback.lift q₁ q₂ w) := by
  let q₁ := γ.c₁.resLE V' (γ.Γo V' V) inf_le_right
  let q₂ := γ.c₂.resLE V (γ.Γo V' V) inf_le_left
  have hq₁ : q₁ ≫ V'.ι = (γ.Γo V' V).ι ≫ γ.c₁ := Scheme.Hom.resLE_comp_ι _ _
  have hq₂ : q₂ ≫ V.ι = (γ.Γo V' V).ι ≫ γ.c₂ := Scheme.Hom.resLE_comp_ι _ _
  have w : q₁ ≫ V'.ι ≫ A'.f = q₂ ≫ V.ι ≫ A.f := by
    rw [reassoc_of% hq₁, reassoc_of% hq₂, γ.o₁, γ.o₂]
  refine ⟨q₁, q₂, hq₁, hq₂, w, ?_⟩
  let m := pullback.map (V'.ι ≫ A'.f) (V.ι ≫ A.f) A'.f A.f V'.ι V.ι (𝟙 _) (by simp) (by simp)
  haveI : IsOpenImmersion m := MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl
  let c := pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm)
  have H : (γ.Γo V' V).ι ≫ c = pullback.lift q₁ q₂ w ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [m, pullback.map]
      rw [pullback.lift_fst, pullback.lift_fst_assoc, hq₁]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      dsimp only [m, pullback.map]
      rw [pullback.lift_snd, pullback.lift_snd_assoc, hq₂]
  have H' : c ⁻¹ᵁ m.opensRange = (γ.Γo V' V).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    ext x
    show c x ∈ Set.range m ↔ x ∈ γ.c₂ ⁻¹ᵁ V ⊓ γ.c₁ ⁻¹ᵁ V'
    rw [Scheme.Pullback.range_map]
    have e1 : pullback.fst A'.f A.f (c x) = γ.c₁ x := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    have e2 : pullback.snd A'.f A.f (c x) = γ.c₂ x := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    simp only [Set.mem_inter_iff, Set.mem_preimage, e1, e2, Scheme.Opens.range_ι]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hpb := IsOpenImmersion.isPullback (pullback.lift q₁ q₂ w) (γ.Γo V' V).ι m c H H'
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance

end OpenCorrespondenceClosedImmersion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ClosedImmersionTransport
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem closed_transport {Γ V V' S : SmallScheme₂} (q₁ : Γ ⟶ V') (q₂ : Γ ⟶ V) {a a' : V' ⟶ S} {b b' : V ⟶ S}
    (ha : a = a') (hb : b = b') (w : q₁ ≫ a = q₂ ≫ b) (w' : q₁ ≫ a' = q₂ ≫ b')
    [IsClosedImmersion (pullback.lift q₁ q₂ w)] : IsClosedImmersion (pullback.lift q₁ q₂ w') := by
  subst ha hb
  assumption

theorem geo (Λ : Type) [CommRing Λ] {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (V' : A'.M.Opens) (V : A.M.Opens)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hpbc : ∀ {X : SmallScheme₂} (f : X ⟶ Sp O), IsProj f → UniversalPushforwardBaseChange Λ f) :
    ∃ (X : SmallScheme₂) (f : X ⟶ Sp O) (j : V.toScheme ⟶ X) (X' : SmallScheme₂) (f' : X' ⟶ Sp O) (j' : V'.toScheme ⟶ X')
      (G : SmallScheme₂) (p₁ : G ⟶ X') (p₂ : G ⟶ X) (_ : p₁ ≫ f' = p₂ ≫ f) (jΓ : (γ.Γo V' V).toScheme ⟶ G)
      (q₁ : (γ.Γo V' V).toScheme ⟶ V'.toScheme) (q₂ : (γ.Γo V' V).toScheme ⟶ V.toScheme),
      IsProj f ∧ IsOpenImmersion j ∧ j ≫ f = V.ι ≫ A.f ∧ IsProj f' ∧ IsOpenImmersion j' ∧ j' ≫ f' = V'.ι ≫ A'.f ∧
      IsProper p₁ ∧ IsProper p₂ ∧ UniversalPushforwardBaseChange Λ p₁ ∧ UniversalPushforwardBaseChange Λ p₂ ∧ IsOpenImmersion jΓ ∧
      q₁ ≫ V'.ι = (γ.Γo V' V).ι ≫ γ.c₁ ∧ q₂ ≫ V.ι = (γ.Γo V' V).ι ≫ γ.c₂ ∧
      jΓ ≫ p₁ = q₁ ≫ j' ∧ jΓ ≫ p₂ = q₂ ≫ j ∧ Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j := by
  obtain ⟨X, f, j, pf, oj, hj⟩ := AffineOpenProjectiveEmbedding.exists_proj_aff A.f V hV
  obtain ⟨X', f', j', pf', oj', hj'⟩ := AffineOpenProjectiveEmbedding.exists_proj_aff A'.f V' hV'
  obtain ⟨q₁, q₂, hq₁, hq₂, w, hcl⟩ := OpenCorrespondenceClosedImmersion.closed_Γo γ V' V
  have w' : q₁ ≫ j' ≫ f' = q₂ ≫ j ≫ f := by rw [hj, hj']; exact w
  haveI := closed_transport q₁ q₂ hj'.symm hj.symm w w'
  haveI : IsAffine V.toScheme := hV
  haveI : IsAffine V'.toScheme := hV'
  haveI : CompactSpace (γ.Γo V' V).toScheme := (pullback.lift q₁ q₂ w).isClosedEmbedding.compactSpace
  haveI : IsProper f := pf.isProper
  haveI : IsProper f' := pf'.isProper
  haveI : QuasiSeparatedSpace ↥(pullback f' f) := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f' f ≫ f)
  obtain ⟨G, p₁, p₂, hp, jΓ, pr₁, pr₂, b₁, b₂, oΓ, h₁, h₂, hr⟩ :=
    CompactifiedCorrespondence.exists_G Λ f f' (hpbc f pf) (hpbc f' pf') j j' q₁ q₂ w'
  exact ⟨X, f, j, X', f', j', G, p₁, p₂, hp, jΓ, q₁, q₂, pf, oj, hj, pf', oj', hj', pr₁, pr₂, b₁, b₂, oΓ, hq₁, hq₂,
    h₁, h₂, hr⟩

end ClosedImmersionTransport
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

structure GeometricCompactificationData (Λ : Type) [CommRing Λ] (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (V V' : A.M.Opens) where
  X : SmallScheme₂
  f : X ⟶ Sp O
  pf : IsProj f
  j : V.toScheme ⟶ X
  oj : IsOpenImmersion j
  hj : j ≫ f = V.ι ≫ A.f
  X' : SmallScheme₂
  f' : X' ⟶ Sp O
  pf' : IsProj f'
  j' : V'.toScheme ⟶ X'
  oj' : IsOpenImmersion j'
  hj' : j' ≫ f' = V'.ι ≫ A.f
  G : SmallScheme₂
  p₁ : G ⟶ X'
  p₂ : G ⟶ X
  hp : p₁ ≫ f' = p₂ ≫ f
  pr₁ : IsProper p₁
  pr₂ : IsProper p₂
  pb₁ : UniversalPushforwardBaseChange Λ p₁
  pb₂ : UniversalPushforwardBaseChange Λ p₂
  jΓ : (γ.Γo V' V).toScheme ⟶ G
  oΓ : IsOpenImmersion jΓ
  q₁ : (γ.Γo V' V).toScheme ⟶ V'.toScheme
  q₂ : (γ.Γo V' V).toScheme ⟶ V.toScheme
  hq₁ : q₁ ≫ V'.ι = (γ.Γo V' V).ι ≫ γ.c₁
  hq₂ : q₂ ≫ V.ι = (γ.Γo V' V).ι ≫ γ.c₂
  h₁ : jΓ ≫ p₁ = q₁ ≫ j'
  h₂ : jΓ ≫ p₂ = q₂ ≫ j
  rng : Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j

variable (Λ : Type) [CommRing Λ] (l : ℕ)
def CohEx : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → A.spᶜ ⊆ s.Y → s.F ⊆ A.sp → γ.Adm s s → γ.HasFiniteTargets s.Y s.Y →
  γ.flip.HasFiniteTargets s.Y s.Y → ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  GeometricCompactificationData Λ A γ V V' → Nonempty (LocalCompactificationData (Λ := Λ) A γ V V')

theorem lcEx_of (k : ℕ) [Coef Λ l k] (hC : CohEx Λ l) : LcEx Λ l := by
  intro O K _ _ _ _ _ hl hL A γ n s _ hPB hsp hF hAdm hQF hQF' x x' W W' hx hx' hW hW'
  obtain ⟨V, hVa, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨V', hVa', hxV', hVW'⟩ := exists_isAffineOpen_mem_and_subset hx'
  have hVle : V ≤ W := hVW
  have hVle' : V' ≤ W' := hVW'
  have hlk : IsUnit (((l ^ k : ℕ) : O)) := by push_cast; exact hl.pow k
  have hpbc : ∀ {X : SmallScheme₂} (f : X ⟶ Sp O), IsProj f → UniversalPushforwardBaseChange Λ f := fun f hf => properBaseChange_of_isProj (Λ := Λ) (n := l ^ k) hlk hf
  obtain ⟨X, f, j, X', f', j', G, p₁, p₂, hp, jΓ, q₁, q₂, pf, oj, hj, pf', oj', hj', pr₁, pr₂, b₁, b₂, oΓ, hq₁, hq₂,
    h₁, h₂, hr⟩ := ClosedImmersionTransport.geo Λ γ V' V hVa hVa' hpbc
  refine ⟨V, V', hxV, hxV', hVle, hVle', hVa, hVa', hC O K hl hL A γ n s hPB hsp hF hAdm hQF hQF' V V'
    (hVle.trans hW) (hVle'.trans hW') hVa hVa' ⟨X, f, pf, j, oj, hj, X', f', pf', j', oj', hj', G, p₁, p₂, hp, pr₁,
    pr₂, b₁, b₂, jΓ, oΓ, q₁, q₂, hq₁, hq₂, h₁, h₂, hr⟩⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def CompactifiedArrowExistence : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (n : ℕ) (V : A.M.Opens)
  [SmoothOfRelativeDimension n (V.ι ≫ A.f)] (Γ : γ.C.M.Opens), A'.HasProperBaseChange Λ → A.HasProperBaseChange Λ → IsAffineOpen V →
  Γ ≤ γ.c₂ ⁻¹ᵁ V → ∀ (X : SmallScheme₂) (f : X ⟶ Sp O) (j : V.toScheme ⟶ X) [IsOpenImmersion j], IsProj f →
  j ≫ f = V.ι ≫ A.f → ∀ (G : SmallScheme₂) (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p → ∀ (jΓ : Γ.toScheme ⟶ G), IsOpenImmersion jΓ →
  ∀ (q : Γ.toScheme ⟶ V.toScheme), q ≫ V.ι = Γ.ι ≫ γ.c₂ → jΓ ≫ p = q ≫ j →
  ∀ ⦃JV : D Λ X⦄ (eV : DerivedArrowOver j 0 (done Λ V.toScheme) JV), eV.IsExt0 →
  ∀ ⦃JG : D Λ G⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ.toScheme) JG), eG.IsExt0 → ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ ⦃JC : D Λ γ.C.M⦄ (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∃ u : DerivedArrowOver (𝟙 X) 0 JV P, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ V.toScheme),
    ∃ m : (Sp Ω ⟶ Γ.toScheme) → Λ,
    IsStalkWeight Γ.ι eC (derivedPushArrow γ.c₂ JC) ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) (x ≫ V.ι) (A.frm Λ (x ≫ V.ι)) m ∧
    IsStalkWeight jΓ eG φ u (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) m

theorem cohEx_of (hU : CompactifiedArrowExistence Λ l) : CohEx Λ l := by
  intro O K _ _ _ _ _ hl hL A γ n s _ hPB hsp hF hAdm hQF hQF' V V' hV hV' hVa hVa' g
  obtain ⟨X, f, pf, j, oj, hj, X', f', pf', j', oj', hj', G, p₁, p₂, hp, pr₁, pr₂, pb₁, pb₂, jΓ, oΓ, q₁, q₂, hq₁, hq₂,
    h₁, h₂, rng⟩ := g
  haveI := oj
  haveI := oj'
  haveI := pr₁
  haveI := pr₂
  haveI := oΓ
  haveI : SmoothOfRelativeDimension n (V.ι ≫ A.f) := by
    have h : SmoothOfRelativeDimension (0 + n) (A.M.homOfLE hV ≫ s.Y.ι ≫ A.f) := inferInstance
    rw [zero_add, ← Category.assoc, Scheme.homOfLE_ι] at h
    exact h
  haveI : SmoothOfRelativeDimension n (V'.ι ≫ A.f) := by
    have h : SmoothOfRelativeDimension (0 + n) (A.M.homOfLE hV' ≫ s.Y.ι ≫ A.f) := inferInstance
    rw [zero_add, ← Category.assoc, Scheme.homOfLE_ι] at h
    exact h
  obtain ⟨JV, eV, hV0, -, -⟩ := exists_isExt0 (Λ := Λ) j (done Λ V.toScheme)
  obtain ⟨JV', eV', hV0', -, -⟩ := exists_isExt0 (Λ := Λ) j' (done Λ V'.toScheme)
  obtain ⟨JG, eG, hG, -, -⟩ := exists_isExt0 (Λ := Λ) jΓ (done Λ (γ.Γo V' V).toScheme)
  obtain ⟨JC, eC, hC, -, -⟩ := exists_isExt0 (Λ := Λ) (γ.Γo V' V).ι (done Λ (γ.Γo V' V).toScheme)
  obtain ⟨a, ha⟩ := ProperBaseChangeSpecialization.bounded_of_isExtensionByZero hG
  obtain ⟨P, φ, -, hφ⟩ := DerivedArrowOver.exists_push p₂ JG a
  obtain ⟨P', φ', -, hφ'⟩ := DerivedArrowOver.exists_push p₁ JG a
  obtain ⟨κC, hκC, -⟩ := existsUnique_isKap (γ.Γo V' V).ι (Category.comp_id _) (DerivedArrowOver.id_isCartesianOfDegree (done Λ γ.C.M)) hC
  have hle : γ.Γo V' V ≤ γ.c₂ ⁻¹ᵁ V := inf_le_left
  have hle' : γ.Γo V' V ≤ γ.flip.c₂ ⁻¹ᵁ V' := inf_le_right
  obtain ⟨u, hu⟩ := hU O K hl hL A A γ n V (γ.Γo V' V) hPB hPB hVa hle X f j pf hj G p₂ pb₂ jΓ oΓ
    q₂ hq₂ h₂ eV hV0 eG hG φ hφ eC hC κC hκC
  obtain ⟨u', hu'⟩ := hU O K hl hL A A γ.flip n V' (γ.Γo V' V) hPB hPB hVa' hle' X' f' j' pf' hj' G p₁
    pb₁ jΓ oΓ q₁ hq₁ h₁ eV' hV0' eG hG φ' hφ' eC hC κC hκC
  exact ⟨LocalCompactificationData.mk X f pf j hj X' f' pf' j' hj' G p₁ p₂ hp pb₁ pb₂ jΓ q₁ q₂ hq₁ hq₂ h₁ h₂ rng JV eV hV0 JV' eV' hV0'
    JG eG hG P φ hφ P' φ' hφ' u u' JC eC hC κC hκC hu hu'⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def WtEx : Prop := ∀ ⦃S G Γ : SmallScheme₂⦄ [IsQuasiCompactSeparated S] (p : G ⟶ S) [IsProper p], UniversalPushforwardBaseChange Λ p → ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ]
  ⦃JG : D Λ G⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eG.IsExt0 → ∀ ⦃P : D Λ S⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ ⦃K : D Λ S⦄ (u : DerivedArrowOver (𝟙 S) 0 K P) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ S)
    (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K), ∃ m : (Sp Ω ⟶ Γ) → Λ, IsStalkWeight jΓ eG φ u x ε m

def CompactifiedWeightTransport : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (n : ℕ) (V : A.M.Opens)
  [SmoothOfRelativeDimension n (V.ι ≫ A.f)] (Γ : γ.C.M.Opens), A'.HasProperBaseChange Λ → A.HasProperBaseChange Λ → IsAffineOpen V →
  Γ ≤ γ.c₂ ⁻¹ᵁ V → ∀ (X : SmallScheme₂) (f : X ⟶ Sp O) (j : V.toScheme ⟶ X) [IsOpenImmersion j], IsProj f →
  j ≫ f = V.ι ≫ A.f → ∀ (G : SmallScheme₂) (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p → ∀ (jΓ : Γ.toScheme ⟶ G), IsOpenImmersion jΓ →
  ∀ (q : Γ.toScheme ⟶ V.toScheme), q ≫ V.ι = Γ.ι ≫ γ.c₂ → jΓ ≫ p = q ≫ j →
  ∀ ⦃JV : D Λ X⦄ (eV : DerivedArrowOver j 0 (done Λ V.toScheme) JV), eV.IsExt0 →
  ∀ ⦃JG : D Λ G⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ.toScheme) JG), eG.IsExt0 → ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ ⦃JC : D Λ γ.C.M⦄ (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∃ u : DerivedArrowOver (𝟙 X) 0 JV P, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ V.toScheme) (m : (Sp Ω ⟶ Γ.toScheme) → Λ),
    IsStalkWeight Γ.ι eC (derivedPushArrow γ.c₂ JC) ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) (x ≫ V.ι) (A.frm Λ (x ≫ V.ι)) m →
    IsStalkWeight jΓ eG φ u (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) m

theorem compactifiedArrowExistence_of (hD : OpDef Λ l) (hW : WtEx Λ) (hT : CompactifiedWeightTransport Λ l) : CompactifiedArrowExistence Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ n V _ Γ hPB' hPB hVa hle X f j _ pf hj G p _ pb jΓ oΓ q hq h JV eV hV JG eG hG P φ
    hφ JC eC hC κC hκC
  obtain ⟨u, hu⟩ := hT O K hl hL A' A γ n V Γ hPB' hPB hVa hle X f j pf hj G p pb jΓ oΓ q hq h eV hV eG hG φ hφ eC hC κC
    hκC
  refine ⟨u, fun Ω _ _ x => ?_⟩
  have hc : UniversalPushforwardBaseChange Λ γ.c₂ := (hD O K hl hL A' A γ hPB').1
  obtain ⟨m, hm⟩ := hW γ.c₂ hc Γ.ι eC hC (derivedPushArrow γ.c₂ JC) (derivedPushArrow_push γ.c₂ (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero hC))
    ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) Ω (x ≫ V.ι) (A.frm Λ (x ≫ V.ι))
  exact ⟨m, hm, hu Ω x m hm⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem lcEx (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hD : OpDef Λ l)
    (hS : CompactificationIndependence Λ) (hW : WtEx Λ) (hT : CompactifiedWeightTransport Λ l) : LcEx Λ l :=
  lcEx_of Λ l k (cohEx_of Λ l (compactifiedArrowExistence_of Λ l hD hW hT))

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.FrameWeightTransfer
variable {Λ : Type} [CommRing Λ]

theorem frS_comp_eq_u_comp {V G Γ G' : SmallScheme₂} {p : G ⟶ V} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {P : D Λ V}
    (φ : DerivedArrowOver p 0 JG P) {Ω : Type} [Field Ω] {x : Sp Ω ⟶ V} {g' : G' ⟶ G} {p' : G' ⟶ Sp Ω} {J' : D Λ G'}
    {P' : D Λ (Sp Ω)} {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' JG} {χ : DerivedArrowOver x 0 P' P} (hbc : IsBC φ' φ ψ χ)
    (a : Sp Ω ⟶ Γ) (a' : Sp Ω ⟶ G') (h1 : a' ≫ p' = 𝟙 _) (h2 : a' ≫ g' = a ≫ jΓ) (hx : a ≫ jΓ ≫ p = x) :
    ((frS eG ψ a a' h2).comp φ' (𝟙 _) 0 h1).comp χ (a ≫ jΓ ≫ p) 0 (by rw [Category.id_comp, hx]) =
      (DerivedArrowOver.u a).comp (eG.comp φ (jΓ ≫ p) 0) (a ≫ jΓ ≫ p) 0 := by
  have hs : (frS eG ψ a a' h2).comp ψ (a ≫ jΓ) 0 h2 = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0 := by
    have := (hbc.c₁.bij a' (a ≫ jΓ) h2 0 0 (by simp) (done Λ (Sp Ω))).2 ((DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0)
    exact Classical.epsilon_spec (p := fun r : DerivedArrowOver a' 0 (done Λ (Sp Ω)) J' => r.comp ψ (a ≫ jΓ) 0 h2 = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0) this
  have e1 : a' ≫ g' ≫ p = a ≫ jΓ ≫ p := by rw [← Category.assoc, h2, Category.assoc]
  rw [DerivedArrowOver.comp_assoc (frS eG ψ a a' h2) φ' χ (ef := 𝟙 _) (fg := g' ≫ p) (efg := a ≫ jΓ ≫ p) (a := 0) (b := 0) (c := 0)
    h1 hbc.sq.w.symm (by rw [Category.id_comp, hx]) (by simp) (by simp) (by simp), hbc.w,
    ← DerivedArrowOver.comp_assoc (frS eG ψ a a' h2) ψ φ (ef := a ≫ jΓ) (fg := g' ≫ p) (efg := a ≫ jΓ ≫ p) (a := 0) (b := 0) (c := 0)
    h2 rfl (by rw [Category.assoc]) (by simp) (by simp) (by simp), hs,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) eG φ (ef := a ≫ jΓ) (fg := jΓ ≫ p) (efg := a ≫ jΓ ≫ p) (a := 0) (b := 0) (c := 0)
    rfl rfl (by rw [Category.assoc]) (by simp) (by simp) (by simp)]

theorem sum_eq {V G Γ G' : SmallScheme₂} {p : G ⟶ V} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {P : D Λ V}
    (φ : DerivedArrowOver p 0 JG P) {Ω : Type} [Field Ω] {x : Sp Ω ⟶ V} {g' : G' ⟶ G} {p' : G' ⟶ Sp Ω} {J' : D Λ G'}
    {P' : D Λ (Sp Ω)} {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' JG} {χ : DerivedArrowOver x 0 P' P} (hbc : IsBC φ' φ ψ χ)
    (m : (Sp Ω ⟶ Γ) → Λ) (w : EtaleHypercohomology P' 0) (F : (Sp Ω ⟶ Γ) → DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P')
    (hF : ∀ a (ha : a ≫ jΓ ≫ p = x), (F a).comp χ (a ≫ jΓ ≫ p) 0 (by rw [Category.id_comp, ha]) =
      (DerivedArrowOver.u a).comp (eG.comp φ (jΓ ≫ p) 0) (a ≫ jΓ ≫ p) 0) :
    (∑ᶠ a : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a ≫ jΓ},
      m a.1 • (frS eG ψ a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act (φ'.act w 0) 0) =
      ∑ᶠ a ∈ {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x}, m a • (F a).act w 0 := by
  have key : ∀ a : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a ≫ jΓ},
      m a.1 • (frS eG ψ a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act (φ'.act w 0) 0 =
        m a.1 • (F a.1).act w 0 := by
    intro a
    have hh := Classical.choose_spec a.2
    have ha : a.1 ≫ jΓ ≫ p = x := by
      rw [← Category.assoc, ← hh.2, Category.assoc, hbc.sq.w, ← Category.assoc, hh.1, Category.id_comp]
    congr 1
    rw [DerivedArrowOver.act_act (frS eG ψ a.1 (Classical.choose a.2) hh.2) φ' w (ef := 𝟙 _) (a := 0) (b := 0) (d := 0) hh.1
      (by simp) (by simp) (by simp)]
    congr 1
    apply (hbc.c₂.bij (𝟙 _) (a.1 ≫ jΓ ≫ p) (by rw [Category.id_comp, ha]) 0 0 (by simp) (done Λ (Sp Ω))).1
    simp only
    rw [frS_comp_eq_u_comp eG φ hbc a.1 (Classical.choose a.2) hh.1 hh.2 ha, hF a.1 ha]
  rw [finsum_congr key]
  have hset : {a : Sp Ω ⟶ Γ | ∃ a' : Sp Ω ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a ≫ jΓ} = {a | a ≫ jΓ ≫ p = x} := by
    ext a
    constructor
    · rintro ⟨a', h1, h2⟩
      show a ≫ jΓ ≫ p = x
      rw [← Category.assoc, ← h2, Category.assoc, hbc.sq.w, ← Category.assoc, h1, Category.id_comp]
    · intro ha
      refine ⟨hbc.sq.lift (a ≫ jΓ) (𝟙 _) (by rw [Category.assoc]; exact ha.trans (Category.id_comp x).symm), ?_, ?_⟩
      · exact hbc.sq.lift_snd _ _ _
      · exact hbc.sq.lift_fst _ _ _
  rw [← hset]
  exact finsum_set_coe_eq_finsum_mem (f := fun a => m a • (F a).act w 0) _

theorem wt_transfer {V Γ GA GB : SmallScheme₂} {pA : GA ⟶ V} {pB : GB ⟶ V} {jA : Γ ⟶ GA} {jB : Γ ⟶ GB}
    (hj : jA ≫ pA = jB ≫ pB) {JA : D Λ GA} {JB : D Λ GB} (eA : DerivedArrowOver jA 0 (done Λ Γ) JA) (eB : DerivedArrowOver jB 0 (done Λ Γ) JB)
    {PA PB : D Λ V} (φA : DerivedArrowOver pA 0 JA PA) (φB : DerivedArrowOver pB 0 JB PB) (ι : DerivedArrowOver (𝟙 V) 0 PA PB) (κ : DerivedArrowOver (𝟙 V) 0 PB PA)
    (hκ : κ.IsCartesianOfDegree) (hκι : κ.comp ι (𝟙 V) 0 = DerivedArrowOver.id PB) (hικ : ι.comp κ (𝟙 V) 0 = DerivedArrowOver.id PA)
    (hc : eB.comp φB (jB ≫ pB) 0 = (eA.comp φA (jA ≫ pA) 0).comp ι (jB ≫ pB) 0 (by rw [Category.comp_id, hj]))
    {K : D Λ V} (u : DerivedArrowOver (𝟙 V) 0 K PA) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ V) (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K)
    (m : (Sp Ω ⟶ Γ) → Λ) (hA : IsStalkWeight jA eA φA u x ε m) : IsStalkWeight jB eB φB (u.comp ι (𝟙 V) 0) x ε m := by
  intro G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  have hχA : (χ.comp κ x 0).IsCartesianOfDegree := hbc.c₂.comp hκ (by simp) (by simp)
  have sqA := IsPullback.of_hasPullback pA x
  obtain ⟨φ'A, hbcA⟩ := exists_isBC sqA φA (DerivedArrowOver.cartesianArrow (pullback.fst pA x) JA) (χ.comp κ x 0) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχA
  have hτA : τ'.comp (χ.comp κ x 0) x 0 = ε.comp u x 0 := by
    rw [← DerivedArrowOver.comp_assoc τ' χ κ (ef := x) (fg := x) (efg := x) (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hτ,
      DerivedArrowOver.comp_assoc ε (u.comp ι (𝟙 V) 0) κ (ef := x) (fg := 𝟙 V) (efg := x) (a := 0) (b := 0) (c := 0) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc u ι κ (ef := 𝟙 V) (fg := 𝟙 V) (efg := 𝟙 V) (a := 0) (b := 0) (c := 0) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), hικ, DerivedArrowOver.comp_id]
  rw [hA φ'A (DerivedArrowOver.cartesianArrow _ JA) (χ.comp κ x 0) hbcA τ' hτA w]
  let F : (Sp Ω ⟶ Γ) → DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P' := fun a => Classical.epsilon fun β =>
    ∀ ha : a ≫ jA ≫ pA = x, β.comp (χ.comp κ x 0) (a ≫ jA ≫ pA) 0 (by rw [Category.id_comp, ha]) =
      (DerivedArrowOver.u a).comp (eA.comp φA (jA ≫ pA) 0) (a ≫ jA ≫ pA) 0
  have hFA : ∀ a (ha : a ≫ jA ≫ pA = x), (F a).comp (χ.comp κ x 0) (a ≫ jA ≫ pA) 0 (by rw [Category.id_comp, ha]) =
      (DerivedArrowOver.u a).comp (eA.comp φA (jA ≫ pA) 0) (a ≫ jA ≫ pA) 0 := by
    intro a ha
    have ex : ∃ β : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P', ∀ ha : a ≫ jA ≫ pA = x,
        β.comp (χ.comp κ x 0) (a ≫ jA ≫ pA) 0 (by rw [Category.id_comp, ha]) =
          (DerivedArrowOver.u a).comp (eA.comp φA (jA ≫ pA) 0) (a ≫ jA ≫ pA) 0 := by
      obtain ⟨β, hβ⟩ := (hχA.bij (𝟙 _) (a ≫ jA ≫ pA) (by rw [Category.id_comp, ha]) 0 0 (by simp)
        (done Λ (Sp Ω))).2 ((DerivedArrowOver.u a).comp (eA.comp φA (jA ≫ pA) 0) (a ≫ jA ≫ pA) 0)
      exact ⟨β, fun _ => hβ⟩
    exact Classical.epsilon_spec ex ha
  have hFB : ∀ a (ha : a ≫ jB ≫ pB = x), (F a).comp χ (a ≫ jB ≫ pB) 0 (by rw [Category.id_comp, ha]) =
      (DerivedArrowOver.u a).comp (eB.comp φB (jB ≫ pB) 0) (a ≫ jB ≫ pB) 0 := by
    intro a ha
    have ha' : a ≫ jA ≫ pA = x := by rw [hj]; exact ha
    have h1 := congrArg (fun t => DerivedArrowOver.comp t ι (a ≫ jB ≫ pB) 0 (by rw [Category.comp_id, hj]) (by simp)) (hFA a ha')
    rw [DerivedArrowOver.comp_assoc (F a) (χ.comp κ x 0) ι (ef := a ≫ jA ≫ pA) (fg := x) (efg := a ≫ jB ≫ pB) (a := 0) (b := 0)
        (c := 0) (by rw [Category.id_comp, ha']) (by simp) (by rw [Category.comp_id, hj]) (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc χ κ ι (ef := x) (fg := 𝟙 V) (efg := x) (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp), hκι, DerivedArrowOver.comp_id,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (eA.comp φA (jA ≫ pA) 0) ι (ef := a ≫ jA ≫ pA) (fg := jB ≫ pB) (efg := a ≫ jB ≫ pB)
        (a := 0) (b := 0) (c := 0) rfl (by rw [Category.comp_id, hj]) (by rw [Category.comp_id, hj]) (by simp)
        (by simp) (by simp), ← hc] at h1
    exact h1
  rw [sum_eq eA φA hbcA m w F hFA, sum_eq eB φB hbc m w F hFB, hj]

end NearbyCycles.FrameWeightTransfer
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ]

def PushExt : Prop := ∀ ⦃X V G Γ : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (j : V ⟶ X) [IsOpenImmersion j] (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q : Γ ⟶ V), jΓ ≫ p = q ≫ j →
  ∀ ⦃JG : D Λ G⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eG.IsExt0 → ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ ⦃M : D Λ V⦄ ⦃JM : D Λ X⦄ (eM : DerivedArrowOver j 0 M JM), eM.IsExt0 → ∀ b : DerivedArrowOver j 0 M P,
    ∃! a : DerivedArrowOver (𝟙 X) 0 JM P, eM.comp a j 0 (Category.comp_id _) (add_zero 0) = b

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles

theorem pushExt (Λ : Type) [CommRing Λ] : PushExt Λ := by
  intro X V G Γ _ j _ p _ hp jΓ _ q hq JG eG hG P φ hφ M JM eM hM b
  have hv : VanOn P (Set.range j)ᶜ := by
    refine vanOn_push_of_properBaseChange hp (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero hG) hφ hG.2 fun z hz hzΓ => hz ?_
    obtain ⟨g, rfl⟩ := hzΓ
    exact ⟨q g, by rw [← Scheme.Hom.comp_apply, ← hq, Scheme.Hom.comp_apply]⟩
  exact (key_bij_3g j P hv eM hM.1 0).existsUnique b

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FrameComparisonEquality
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem frm_eq (l : ℕ) (hM : ModelProperties Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) (A : IntegralModel₂ O K) (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] :
    ∃ θ : DerivedArrowOver V.ι 0 (done Λ V.toScheme) (A.Ψ Λ), θ.IsCartesianOfDegree ∧ ∀ (Ω : Type) [Field Ω] (x : Sp Ω ⟶ V.toScheme),
      (DerivedArrowOver.u x).comp θ (x ≫ V.ι) 0 = A.frm Λ (x ≫ V.ι) := by
  have hA := hM O K hl hL
  have hpush : (A.φΨ Λ).IsPush := ((hA.1 A).2.2.2.1)
  obtain ⟨η, hη⟩ := (hpush.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (by simp) (done Λ A.M)).2 (DerivedArrowOver.u A.g)
  have heta : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := Classical.epsilon_spec (p := fun η : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M) =>
    (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) ⟨η, hη⟩
  have hc : ((DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)).comp (A.eta Λ) V.ι 0).IsCartesianOfDegree := hA.2.2.2.2 A V.ι (A.eta Λ) heta
  set c := (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)).comp (A.eta Λ) V.ι 0 with hcdef
  obtain ⟨α, hα⟩ := (hc.bij (𝟙 V.toScheme) V.ι (Category.id_comp _) 0 0 (by simp) (done Λ V.toScheme)).2 (DerivedArrowOver.u V.ι)
  have hα' : α.comp c V.ι 0 = DerivedArrowOver.u V.ι := hα
  have h1 : (α.comp c V.ι 0).IsCartesianOfDegree := by rw [hα']; exact DerivedArrowOver.cst_isCartesianOfDegree _
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 hc
  refine ⟨α.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) V.ι 0, hαc.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by simp) (by simp), ?_⟩
  intro Ω _ x
  have a1 : ((DerivedArrowOver.u x).comp (α.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) V.ι 0) (x ≫ V.ι) 0).comp (A.eta Λ) (x ≫ V.ι) 0 =
      (DerivedArrowOver.u x).comp ((α.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) V.ι 0).comp (A.eta Λ) V.ι 0) (x ≫ V.ι) 0 :=
    DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id _) (Category.comp_id _) (by simp) (by simp) (by simp)
  have a2 : (α.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) V.ι 0).comp (A.eta Λ) V.ι 0 = α.comp c V.ι 0 :=
    DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by simp) (by simp) (by simp)
  have hP : ((DerivedArrowOver.u x).comp (α.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) V.ι 0) (x ≫ V.ι) 0).comp (A.eta Λ) (x ≫ V.ι) 0 =
      DerivedArrowOver.u (x ≫ V.ι) := by
    rw [a1, a2, hα']
    exact DerivedArrowOver.cst_comp _ rfl
  have hF : (A.frm Λ (x ≫ V.ι)).comp (A.eta Λ) (x ≫ V.ι) 0 = DerivedArrowOver.u (x ≫ V.ι) :=
    Classical.epsilon_spec (p := fun e : DerivedArrowOver (x ≫ V.ι) 0 (done Λ (Sp Ω)) (A.Ψ Λ) =>
      e.comp (A.eta Λ) (x ≫ V.ι) 0 = DerivedArrowOver.u (x ≫ V.ι)) ⟨_, hP⟩
  have bc := (DerivedArrowOver.cart_isCartesianOfDegree V.ι (A.Ψ Λ)).bij x (x ≫ V.ι) rfl 0 0 (by simp) (done Λ (Sp Ω))
  obtain ⟨β₀, hβ₀⟩ := bc.2 ((DerivedArrowOver.u x).comp (α.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) V.ι 0) (x ≫ V.ι) 0)
  obtain ⟨β₁, hβ₁⟩ := bc.2 (A.frm Λ (x ≫ V.ι))
  have hβ₀' : β₀.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) (x ≫ V.ι) 0 = _ := hβ₀
  have hβ₁' : β₁.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) (x ≫ V.ι) 0 = _ := hβ₁
  have key : ∀ β : DerivedArrowOver x 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ V.ι).obj (A.Ψ Λ)),
      (β.comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) (x ≫ V.ι) 0).comp (A.eta Λ) (x ≫ V.ι) 0 = β.comp c (x ≫ V.ι) 0 := fun β =>
    DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id _) (Category.comp_id _) (by simp) (by simp) (by simp)
  have e01 : β₀ = β₁ := by
    apply (hc.bij x (x ≫ V.ι) rfl 0 0 (by simp) (done Λ (Sp Ω))).1
    show β₀.comp c (x ≫ V.ι) 0 = β₁.comp c (x ≫ V.ι) 0
    rw [← key, ← key, hβ₀', hβ₁', hP, hF]
  rw [← hβ₀', ← hβ₁', e01]

end FrameComparisonEquality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles

theorem shrInd (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : CompactificationIndependence Λ := by
  intro V Γ G₁ G₂ _ _ _ p₁ p₂ _ _ hp₁ hp₂ j₁ j₂ _ _ _ w J₁ J₂ e₁ e₂ he₁ he₂ P₁ P₂ φ₁ φ₂ hφ₁ hφ₂
  have : IsQuasiCompactSeparated Γ := IsQuasiCompactSeparated.of_hom j₁
  obtain ⟨H, jH, _, h₁, h₂, hq₁, hq₂, hj₁, hj₂, hh, sq₁, sq₂⟩ := PreimageRangeCompactification.exists_H p₁ p₂ hp₁ hp₂ j₁ j₂ w
  obtain ⟨JH, eH, heH, -, -⟩ := exists_isExt0 jH (done Λ Γ)
  obtain ⟨ψ₁, hψ₁, hψe₁⟩ := PushExtensionByZero.exists_isPush_extensionByZero_of_eq hq₁ hj₁ sq₁ heH he₁
  obtain ⟨ψ₂, hψ₂, hψe₂⟩ := PushExtensionByZero.exists_isPush_extensionByZero_of_eq hq₂ hj₂ sq₂ heH he₂
  have hπ₁ : (ψ₁.comp φ₁ (h₁ ≫ p₁) 0).IsPush := hψ₁.comp hφ₁ rfl (by simp)
  have hπ₂ : (ψ₂.comp φ₂ (h₁ ≫ p₁) 0 hh.symm).IsPush := hψ₂.comp hφ₂ hh.symm (by simp)
  obtain ⟨ι, hι⟩ := (hπ₂.bij (𝟙 V) (h₁ ≫ p₁) (by simp) 0 0 (by simp) P₁).2 (ψ₁.comp φ₁ (h₁ ≫ p₁) 0)
  beta_reduce at hι
  have hιp : ι.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (by rw [hι]; exact hπ₁) hπ₂
  have hιc : ι.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 hιp
  obtain ⟨κ, hκ, hικ, hκι⟩ := hιc.exists_inv 0 (by simp)
  have hc : e₁.comp φ₁ (j₁ ≫ p₁) 0 = (e₂.comp φ₂ (j₂ ≫ p₂) 0).comp ι (j₁ ≫ p₁) 0 (by rw [Category.comp_id, w]) := by
    rw [← hψe₁, ← hψe₂,
      DerivedArrowOver.comp_assoc eH ψ₁ φ₁ (ef := j₁) (fg := h₁ ≫ p₁) (efg := j₁ ≫ p₁) (a := 0) (b := 0) (c := 0) hj₁ rfl
        (by rw [← hj₁, Category.assoc]) (by simp) (by simp) (by simp), ← hι,
      DerivedArrowOver.comp_assoc eH ψ₂ φ₂ (ef := j₂) (fg := h₁ ≫ p₁) (efg := j₂ ≫ p₂) (a := 0) (b := 0) (c := 0) hj₂ hh.symm
        rfl (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc eH (ψ₂.comp φ₂ (h₁ ≫ p₁) 0 hh.symm) ι (ef := j₂ ≫ p₂) (fg := h₁ ≫ p₁) (efg := j₁ ≫ p₁) (a := 0)
        (b := 0) (c := 0) (by rw [← hj₂, Category.assoc, hh]) (by simp) (by rw [Category.comp_id, w]) (by simp)
        (by simp) (by simp)]
  have hc' : e₂.comp φ₂ (j₂ ≫ p₂) 0 = (e₁.comp φ₁ (j₁ ≫ p₁) 0).comp κ (j₂ ≫ p₂) 0 (by rw [Category.comp_id, w]) := by
    rw [hc, DerivedArrowOver.comp_assoc (e₂.comp φ₂ (j₂ ≫ p₂) 0) ι κ (ef := j₁ ≫ p₁) (fg := 𝟙 V) (efg := j₂ ≫ p₂) (a := 0) (b := 0)
      (c := 0) (by rw [Category.comp_id, w]) (by simp) (by rw [Category.comp_id, w]) (by simp) (by simp) (by simp),
      hικ, DerivedArrowOver.comp_id]
  refine ⟨ι, hιc, fun K u₂ Ω _ x ε m => ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · exact FrameWeightTransfer.wt_transfer w.symm e₂ e₁ φ₂ φ₁ ι κ hκ hκι hικ hc u₂ x ε m hA
  · have := FrameWeightTransfer.wt_transfer w e₁ e₂ φ₁ φ₂ κ ι hιc hικ hκι hc' (u₂.comp ι (𝟙 V) 0) x ε m hB
    rwa [DerivedArrowOver.comp_assoc u₂ ι κ (ef := 𝟙 V) (fg := 𝟙 V) (efg := 𝟙 V) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hικ, DerivedArrowOver.comp_id] at this

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocallyConstantMultiplication

variable (Λ : Type) [CommRing Λ] (l : ℕ)

def locallyConstantMul₂ {E : SmallScheme₂} (w : LocallyConstant E ℤ) : EtaleHypercohomology (done Λ E) 0 :=
  (lcEquiv E (ModuleCat.of Λ Λ)).symm (w.map (Int.cast : ℤ → Λ))

def OneSidedFunctionalIdentity : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) (n : ℕ)
  ⦃X V G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) [IsProper f], UniversalPushforwardBaseChange Λ f →
  ∀ (j : V ⟶ X) [IsOpenImmersion j] [IsAffine V] [SmoothOfRelativeDimension n (j ≫ f)]
  (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q : Γ ⟶ V), jΓ ≫ p = q ≫ j →
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q = x}.Finite) →
  ∀ ⦃E E₂ : SmallScheme₂⦄ (c : E ⟶ Γ) [IsFinite c] [Etale (c ≫ q)] (o : E ⟶ E₂) [IsOpenImmersion o] (r : E₂ ⟶ V)
    [IsFinite r] [Etale r], o ≫ r = c ≫ q → ∀ w : LocallyConstant E ℤ,
  ∀ ⦃Eb : SmallScheme₂⦄ (i : E ⟶ Eb) [IsOpenImmersion i] (h : Eb ⟶ G) [IsProper h], UniversalPushforwardBaseChange Λ h → ∀ (hih : i ≫ h = c ≫ jΓ),
    h ⁻¹' Set.range jΓ = Set.range i →
  ∀ ⦃JV : D Λ X⦄ ⦃JG : D Λ G⦄ ⦃JE : D Λ Eb⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    (eE : DerivedArrowOver i 0 (done Λ E) JE), eV.IsExt0 → eG.IsExt0 → eE.IsExt0 →
  ∀ (ψ : DerivedArrowOver h 0 JE JG), eE.comp ψ (i ≫ h) 0 = (DerivedArrowOver.u c).comp eG (i ≫ h) 0 (by rw [hih]) →
  ∀ (ω : DerivedArrowOver (𝟙 Eb) 0 JE JE), eE.comp ω i 0 = (locallyConstantMul₂ Λ w).comp eE i 0 →
  ∀ (fE : Eb ⟶ Sp κ), h ≫ p ≫ f = fE →
  ∀ (tV : EtaleHypercohomology JV (2 * n) →ₗ[Λ] Λ) (tE : EtaleHypercohomology JE (2 * n) →ₗ[Λ] Λ), Norm (l ^ k) hζ f eV n tV → PerfOn (Set.range j) tV →
    Norm (l ^ k) hζ fE eE n tE →
  ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush → ∀ u : DerivedArrowOver (𝟙 X) 0 JV P,
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ →
      IsStalkWeight jΓ eG φ u (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) (GenericWeightSymmetry.weightedCoverWeight c w Λ)) →
  ∀ w₂ : EtaleHypercohomology P (2 * n), tV (u.act w₂ (2 * n)) = tE (ω.act (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (2 * n))

theorem unit_of_prim {κ : Type} [Field κ] {l k : ℕ} (hl : l.Prime) (hk : 0 < k) {ζ : κ} (hζ : Prim (l ^ k) ζ) :
    IsUnit ((l ^ k : ℕ) : κ) := by
  have h1 : 1 < l ^ k := Nat.one_lt_pow hk.ne' hl.one_lt
  have hu := hζ.2 1 one_pos h1
  rw [pow_one] at hu
  rw [isUnit_iff_ne_zero, Nat.cast_pow]
  refine pow_ne_zero _ fun hl0 => ?_
  have : Fact l.Prime := ⟨hl⟩
  have : CharP κ l := (CharP.charP_iff_prime_eq_zero hl).2 hl0
  have : (ζ - 1) ^ (l ^ k) = 0 := by rw [sub_pow_char_pow, hζ.1, one_pow, sub_self]
  exact hu.ne_zero (pow_eq_zero_iff (pow_ne_zero _ hl.ne_zero) |>.1 this)

theorem exists_cover_compactification {X G Γ E Eb₂ : SmallScheme₂} (p : G ⟶ X) [IsProper p] (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (c : E ⟶ Γ)
    [IsFinite c] (pb : Eb₂ ⟶ X) [IsProper pb] (i₂ : E ⟶ Eb₂) [IsOpenImmersion i₂] [QuasiCompact i₂]
    (hw : i₂ ≫ pb = c ≫ jΓ ≫ p) :
    ∃ (Eb : SmallScheme₂) (i : E ⟶ Eb) (h : Eb ⟶ G) (π : Eb ⟶ Eb₂), IsOpenImmersion i ∧ IsProper h ∧ IsProper π ∧ i ≫ h = c ≫ jΓ ∧
      i ≫ π = i₂ ∧ π ≫ pb = h ≫ p ∧ h ⁻¹' Set.range jΓ = Set.range i ∧ π ⁻¹' Set.range i₂ = Set.range i ∧
      (∀ (Λ : Type) [CommRing Λ], UniversalPushforwardBaseChange Λ pb → UniversalPushforwardBaseChange Λ h) ∧ ∀ (Λ : Type) [CommRing Λ], UniversalPushforwardBaseChange Λ p → UniversalPushforwardBaseChange Λ π := by
  let ι : E ⟶ pullback pb p := pullback.lift i₂ (c ≫ jΓ) (by rw [hw, Category.assoc])
  have hιf : ι ≫ pullback.fst pb p = i₂ := pullback.lift_fst _ _ _
  have hιs : ι ≫ pullback.snd pb p = c ≫ jΓ := pullback.lift_snd _ _ _
  have : IsImmersion ι := by
    have : IsImmersion (ι ≫ pullback.fst pb p) := by rw [hιf]; infer_instance
    exact IsImmersion.of_comp ι (pullback.fst pb p)
  have : QuasiCompact ι := by
    have : QuasiCompact (ι ≫ pullback.fst pb p) := by rw [hιf]; infer_instance
    exact QuasiCompact.of_comp ι (pullback.fst pb p)
  refine ⟨ι.image, ι.toImage, ι.imageι ≫ pullback.snd pb p, ι.imageι ≫ pullback.fst pb p, inferInstance,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.toImage_imageι_assoc, hιs]
  · rw [Scheme.Hom.toImage_imageι_assoc, hιf]
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · apply Set.Subset.antisymm
    · rintro z ⟨v, hv⟩
      have hyc : ι.imageι z ∈ closure (Set.range ι) := by
        have : ι.imageι z ∈ Set.range ι.imageι := ⟨z, rfl⟩
        rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker] at this
      let m : pullback pb (jΓ ≫ p) ⟶ pullback pb p :=
        pullback.lift (pullback.fst pb (jΓ ≫ p)) (pullback.snd pb (jΓ ≫ p) ≫ jΓ)
          (by rw [pullback.condition, Category.assoc])
      have hmf : m ≫ pullback.fst pb p = pullback.fst pb (jΓ ≫ p) := pullback.lift_fst _ _ _
      have hms : m ≫ pullback.snd pb p = pullback.snd pb (jΓ ≫ p) ≫ jΓ := pullback.lift_snd _ _ _
      have sq : IsPullback m (pullback.snd pb (jΓ ≫ p)) (pullback.snd pb p) jΓ := by
        refine IsPullback.of_right ?_ hms (IsPullback.of_hasPullback pb p)
        rw [hmf]; exact IsPullback.of_hasPullback pb (jΓ ≫ p)
      have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
      let ιV : E ⟶ pullback pb (jΓ ≫ p) := pullback.lift i₂ c (by rw [hw])
      have hιV : ιV ≫ m = ι := by
        apply pullback.hom_ext
        · rw [Category.assoc, hmf, pullback.lift_fst, hιf]
        · rw [Category.assoc, hms, pullback.lift_snd_assoc, hιs]
      have : UniversallyClosed (ιV ≫ pullback.snd pb (jΓ ≫ p)) := by
        rw [pullback.lift_snd]; infer_instance
      have : UniversallyClosed ιV := UniversallyClosed.of_comp_of_isSeparated ιV (pullback.snd pb (jΓ ≫ p))
      have hcl : IsClosed (Set.range ιV) := ιV.isClosedMap.isClosed_range
      have hzv : pullback.snd pb p (ι.imageι z) = jΓ v := by rw [hv]; rfl
      obtain ⟨w', hw'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd pb p) (g := jΓ)
        (ι.imageι z) v hzv
      set w := sq.isoPullback.inv w'
      have hmw : m w = ι.imageι z := by
        rw [← hw'1]; show (sq.isoPullback.inv ≫ m) w' = _; rw [IsPullback.isoPullback_inv_fst]
      have hwc : w ∈ closure (Set.range ιV) := by
        rw [m.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
        show m w ∈ closure (Set.range (ιV ≫ m).base)
        rw [hιV, hmw]; exact hyc
      rw [hcl.closure_eq] at hwc
      obtain ⟨u, hu⟩ := hwc
      refine ⟨u, ι.imageι.isClosedEmbedding.injective ?_⟩
      show (ι.toImage ≫ ι.imageι) u = _
      rw [Scheme.Hom.toImage_imageι, ← hmw, ← hu, ← hιV]; rfl
    · rintro _ ⟨u, rfl⟩
      refine ⟨c u, ?_⟩
      show (c ≫ jΓ) u = (ι.toImage ≫ ι.imageι ≫ pullback.snd pb p) u
      rw [Scheme.Hom.toImage_imageι_assoc, hιs]
  · apply Set.Subset.antisymm
    · rintro z ⟨v, hv⟩
      have hyc : ι.imageι z ∈ closure (Set.range ι) := by
        have : ι.imageι z ∈ Set.range ι.imageι := ⟨z, rfl⟩
        rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker] at this
      let m : pullback (i₂ ≫ pb) p ⟶ pullback pb p :=
        pullback.lift (pullback.fst (i₂ ≫ pb) p ≫ i₂) (pullback.snd (i₂ ≫ pb) p)
          (by rw [Category.assoc, pullback.condition])
      have hmf : m ≫ pullback.fst pb p = pullback.fst (i₂ ≫ pb) p ≫ i₂ := pullback.lift_fst _ _ _
      have hms : m ≫ pullback.snd pb p = pullback.snd (i₂ ≫ pb) p := pullback.lift_snd _ _ _
      have sq : IsPullback m (pullback.fst (i₂ ≫ pb) p) (pullback.fst pb p) i₂ := by
        refine IsPullback.of_right ?_ hmf (IsPullback.of_hasPullback pb p).flip
        rw [hms]; exact (IsPullback.of_hasPullback (i₂ ≫ pb) p).flip
      have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
      let ιE : E ⟶ pullback (i₂ ≫ pb) p := pullback.lift (𝟙 E) (c ≫ jΓ) (by rw [Category.id_comp, hw, Category.assoc])
      have hιE : ιE ≫ m = ι := by
        apply pullback.hom_ext
        · rw [Category.assoc, hmf, pullback.lift_fst_assoc, Category.id_comp, hιf]
        · rw [Category.assoc, hms, pullback.lift_snd, hιs]
      have : UniversallyClosed (ιE ≫ pullback.fst (i₂ ≫ pb) p) := by
        rw [pullback.lift_fst]; infer_instance
      have : UniversallyClosed ιE := UniversallyClosed.of_comp_of_isSeparated ιE (pullback.fst (i₂ ≫ pb) p)
      have hcl : IsClosed (Set.range ιE) := ιE.isClosedMap.isClosed_range
      have hzv : pullback.fst pb p (ι.imageι z) = i₂ v := by rw [hv]; rfl
      obtain ⟨w', hw'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst pb p) (g := i₂)
        (ι.imageι z) v hzv
      set w := sq.isoPullback.inv w'
      have hmw : m w = ι.imageι z := by
        rw [← hw'1]; show (sq.isoPullback.inv ≫ m) w' = _; rw [IsPullback.isoPullback_inv_fst]
      have hwc : w ∈ closure (Set.range ιE) := by
        rw [m.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
        show m w ∈ closure (Set.range (ιE ≫ m).base)
        rw [hιE, hmw]; exact hyc
      rw [hcl.closure_eq] at hwc
      obtain ⟨u, hu⟩ := hwc
      refine ⟨u, ι.imageι.isClosedEmbedding.injective ?_⟩
      show (ι.toImage ≫ ι.imageι) u = _
      rw [Scheme.Hom.toImage_imageι, ← hmw, ← hu, ← hιE]; rfl
    · rintro _ ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      show i₂ u = (ι.toImage ≫ ι.imageι ≫ pullback.fst pb p) u
      rw [Scheme.Hom.toImage_imageι_assoc, hιf]
  · intro Λ _ hpb
    exact (universalPushforwardBaseChange_integral _).comp (hpb.bc (IsPullback.of_hasPullback pb p))
  · intro Λ _ hpp
    exact (universalPushforwardBaseChange_integral _).comp (hpp.bc (IsPullback.of_hasPullback pb p).flip)

end LocallyConstantMultiplication
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompatibleExtensionArrows

variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem exists_psi_omega {G Γ E Eb : SmallScheme₂} (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (c : E ⟶ Γ) (i : E ⟶ Eb)
    [IsOpenImmersion i] (h : Eb ⟶ G) (hih : i ≫ h = c ≫ jΓ) (hr : h ⁻¹' Set.range jΓ = Set.range i)
    {JG : D Λ G} {JE : D Λ Eb} {eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG} {eE : DerivedArrowOver i 0 (done Λ E) JE} (heG : eG.IsExt0)
    (heE : eE.IsExt0) (w : LocallyConstant E ℤ) :
    ∃ (ψ : DerivedArrowOver h 0 JE JG) (ω : DerivedArrowOver (𝟙 Eb) 0 JE JE), eE.comp ψ (i ≫ h) 0 = (DerivedArrowOver.u c).comp eG (i ≫ h) 0 hih.symm ∧
      eE.comp ω i 0 = (LocallyConstantMultiplication.locallyConstantMul₂ Λ w).comp eE i 0 := by
  have sq : IsPullback i c h jΓ := by
    refine (IsOpenImmersion.isPullback c i jΓ h hih ?_).flip
    ext1
    simpa using hr
  obtain ⟨ψ, hψ, -⟩ := heG.bij sq eE heE.1 0 (DerivedArrowOver.u c)
  have sq' : IsPullback i (𝟙 E) (𝟙 Eb) i := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨ω, hω, -⟩ := heE.bij sq' eE heE.1 0 (LocallyConstantMultiplication.locallyConstantMul₂ Λ w)
  refine ⟨ψ, ω, hψ, ?_⟩
  have T : ∀ (g : E ⟶ Eb) (hg : i ≫ 𝟙 Eb = g), eE.comp ω i 0 = (LocallyConstantMultiplication.locallyConstantMul₂ Λ w).comp eE i 0 := by
    rintro g rfl
    exact hω
  exact T _ rfl

end CompatibleExtensionArrows

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem fieldFunctionalSymmetry_of_oneSided (hS : LocallyConstantMultiplication.OneSidedFunctionalIdentity Λ l) : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l := by
  intro k _ κ _ _ ζ hζ n X X' V V' G Γ f f' _ _ hf hf' j j' _ _ _ _ _ _ p₁ p₂ _ _ hp hp₁ hp₂ jΓ _ q₁ q₂ h₁ h₂ _
    hfin₂ hfin₁ E E₂ E₁ c _ _ _ o₂ o₁ _ _ r₂ r₁ _ _ _ _ ho₂ ho₁ w JV JV' JG eV eV' eG heV heV' heG P P' φ φ' hφ hφ'
    u u' hu hu' tV tV' hNV hNV' hPV hPV' w₂ w₁ hw
  have hU : IsUnit ((l ^ k : ℕ) : κ) := LocallyConstantMultiplication.unit_of_prim (Coef.pr Λ) (Coef.pos Λ) hζ
  obtain ⟨Eb₂, i₂, pb₂, _, _, hw₂, -, hpbc⟩ := FiniteCoverCompactification.cpt f j r₂
  have hpb₂ : UniversalPushforwardBaseChange Λ pb₂ := hpbc Λ (l ^ k) hU
  have : IsLocallyNoetherian Eb₂ := LocallyOfFiniteType.isLocallyNoetherian (pb₂ ≫ f)
  have : CompactSpace Eb₂ := QuasiCompact.compactSpace_of_compactSpace (pb₂ ≫ f)
  have : IsNoetherian Eb₂ := {}
  have := (o₂ ≫ i₂).isOpenEmbedding.isInducing.noetherianSpace
  have hw3 : (o₂ ≫ i₂) ≫ pb₂ = c ≫ jΓ ≫ p₂ := by
    rw [Category.assoc, hw₂, ← Category.assoc, ho₂, Category.assoc, h₂]
  obtain ⟨Eb, i, h, -, _, _, _, hih, -, -, hr, -, hpbcG, -⟩ := LocallyConstantMultiplication.exists_cover_compactification p₂ jΓ c pb₂ (o₂ ≫ i₂) hw3
  have hph : UniversalPushforwardBaseChange Λ h := hpbcG Λ hpb₂
  obtain ⟨JE, eE, heE, -⟩ := exists_isExt0 i (done Λ E)
  obtain ⟨ψ, ω, hψ, hω⟩ := CompatibleExtensionArrows.exists_psi_omega jΓ c i h hih hr heG heE w
  have : SmoothOfRelativeDimension n (i ≫ h ≫ p₂ ≫ f) := by
    have e : i ≫ h ≫ p₂ ≫ f = (c ≫ q₂) ≫ j ≫ f := by
      rw [← Category.assoc, hih, Category.assoc, ← Category.assoc jΓ, h₂, Category.assoc, Category.assoc]
    have := smoothOfRelativeDimension_comp 0 n (c ≫ q₂) (j ≫ f)
    rw [zero_add] at this
    rw [e]; exact this
  have hPE : UniversalPushforwardBaseChange Λ (h ≫ p₂ ≫ f) := hph.comp (hp₂.comp hf)
  obtain ⟨tE, -, hNE⟩ := exists_perfOn_norm_of_smooth hζ (d := n) hPE heE
  have e₂ := hS k κ hζ n f hf j p₂ hp₂ jΓ q₂ h₂ hfin₂ c o₂ r₂ ho₂ w i h hph hih hr eV eG eE heV heG heE ψ hψ ω hω
    (h ≫ p₂ ≫ f) rfl tV tE hNV hPV hNE φ hφ u hu w₂
  have e₁ := hS k κ hζ n f' hf' j' p₁ hp₁ jΓ q₁ h₁ hfin₁ c o₁ r₁ ho₁ w i h hph hih hr eV' eG eE heV' heG heE ψ hψ ω hω
    (h ≫ p₂ ≫ f) (by rw [hp]) tV' tE hNV' hPV' hNE φ' hφ' u' hu' w₁
  rw [e₂, e₁, hw]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightDeterminesArrow

variable (Λ : Type) [CommRing Λ]

def WtDetX : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃X V G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) [IsProper f]
  (j : V ⟶ X) [IsOpenImmersion j] [IsAffine V] [LocallyOfFiniteType (j ≫ f)] (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q : Γ ⟶ V), jΓ ≫ p = q ≫ j →
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q = x}.Finite) →
  ∀ ⦃JV : D Λ X⦄ ⦃JG : D Λ G⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eV.IsExt0 → eG.IsExt0 →
  ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush → ∀ u₁ u₂ : DerivedArrowOver (𝟙 X) 0 JV P,
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → ∃ m : (Sp κ ⟶ Γ) → Λ,
      IsStalkWeight jΓ eG φ u₁ (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) m ∧
        IsStalkWeight jΓ eG φ u₂ (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) m) →
    u₁ = u₂

variable {Λ}

theorem ext_of_res {X V : SmallScheme₂} {j : V ⟶ X} [IsOpenImmersion j] {JV P : D Λ X} {eV : DerivedArrowOver j 0 (done Λ V) JV}
    (heV : eV.IsCartesianOfDegree) (hP : VanOn P (Set.range j)ᶜ) {u₁ u₂ : DerivedArrowOver (𝟙 X) 0 JV P}
    (b : DerivedArrowOver (𝟙 V) 0 (done Λ V) ((derivedEtalePullback Λ j).obj P)) (h₁ : eV.comp u₁ j 0 = b.comp (DerivedArrowOver.cartesianArrow j P) j 0)
    (h₂ : eV.comp u₂ j 0 = b.comp (DerivedArrowOver.cartesianArrow j P) j 0) : u₁ = u₂ := by
  have hE : (DerivedArrowOver.cartesianArrow j P).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hP⟩
  have sq : IsPullback j (𝟙 V) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, -, ha⟩ := hE.bij sq eV heV 0 b
  exact (ha u₁ h₁).trans (ha u₂ h₂).symm

theorem wtDetX (hD : WtDet Λ) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) : WtDetX Λ := by
  intro κ _ _ X V G Γ f _ j _ _ _ p _ hp jΓ _ q hq hfin JV JG eV eG heV heG P φ hφ u₁ u₂ hw
  have : X.IsSeparated := ⟨by rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
  have : IsQuasiCompactSeparated X := ⟨QuasiCompact.compactSpace_of_compactSpace f, inferInstance⟩
  have : IsQuasiCompactSeparated V := of_affine4l V
  have : JG.IsGE 0 := (isGE_and_isLE_of_isExt0 heG).1
  have hvan : VanOn P (Set.range j)ᶜ := by
    have h0 := NearbyCycles.PushExtensionByZero.van_push hp heG hφ
    intro y hy
    apply h0 y
    rintro ⟨t, ht⟩
    apply hy
    refine ⟨q t, ?_⟩
    show (q ≫ j) t = _
    rw [← hq]; exact ht
  let g' := pullback.fst p j
  let pV := pullback.snd p j
  have sq : IsPullback g' pV p j := IsPullback.of_hasPullback p j
  have hpV : UniversalPushforwardBaseChange Λ pV := hp.bc sq
  let ψ := DerivedArrowOver.cartesianArrow g' JG
  let χ := DerivedArrowOver.cartesianArrow j P
  obtain ⟨φV, hbc⟩ := exists_isBC sq φ ψ χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφV : φV.IsPush := hp.baseChangeAlong_of_properBaseChange j φV φ ψ χ hbc ⟨0, inferInstance⟩ hφ
  let jΓV : Γ ⟶ pullback p j := pullback.lift jΓ q hq
  have hjΓV : jΓV ≫ g' = jΓ := pullback.lift_fst _ _ _
  have hjΓVs : jΓV ≫ pV = q := pullback.lift_snd _ _ _
  have : IsOpenImmersion jΓV := by
    have : IsOpenImmersion (jΓV ≫ g') := by rw [hjΓV]; infer_instance
    exact IsOpenImmersion.of_comp jΓV g'
  have hrg : ∀ z, g' z ∈ Set.range jΓ → z ∈ Set.range jΓV := by
    rintro z ⟨t, ht⟩
    refine ⟨t, g'.isOpenEmbedding.injective ?_⟩
    show (jΓV ≫ g') t = g' z
    rw [hjΓV]; exact ht
  have sqΓ : IsPullback (𝟙 Γ) jΓV jΓ g' := by
    refine IsOpenImmersion.isPullback (𝟙 Γ) jΓV jΓ g' (by rw [hjΓV, Category.id_comp]) ?_
    ext z
    constructor
    · intro hz; exact hrg z hz
    · rintro ⟨t, rfl⟩
      exact ⟨t, by show jΓ t = (jΓV ≫ g') t; rw [hjΓV]⟩
  obtain ⟨eGV, heGV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g' JG).bij jΓV jΓ hjΓV 0 0 (by simp) (done Λ Γ)).2 eG
  replace heGV : eGV.comp ψ jΓ 0 hjΓV = eG := heGV
  have heGV0 : eGV.IsExt0 := by
    refine ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp hjΓV (zero_add 0) (by rw [heGV]; exact heG.1) (DerivedArrowOver.cart_isCartesianOfDegree _ _), ?_⟩
    intro y hy
    have hz := heG.2 (y.map g') (fun h => hy (hrg y.pt h))
    exact hz.of_iso ((derivedPullbackCompIso Λ y.x g' _ rfl).app JG)
  have hcomp : eGV.comp ψ (jΓV ≫ g') 0 = (DerivedArrowOver.u (𝟙 Γ)).comp eG (jΓV ≫ g') 0 sqΓ.w := by
    have T : ∀ (e : Γ ⟶ G) (he : jΓ = e) (h1 : jΓV ≫ g' = e) (h2 : 𝟙 Γ ≫ jΓ = e),
        eGV.comp ψ e 0 h1 = (DerivedArrowOver.u (𝟙 Γ)).comp eG e 0 h2 := by
      rintro e rfl h1 h2
      rw [show DerivedArrowOver.u (𝟙 Γ) = DerivedArrowOver.id (done Λ Γ) from DerivedArrowOver.cst_id _, DerivedArrowOver.id_comp]
      exact heGV
    exact T _ hjΓV.symm _ _
  obtain ⟨b₁, hb₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j P).bij (𝟙 V) j (by simp) 0 0 (by simp) (done Λ V)).2 (eV.comp u₁ j 0)
  obtain ⟨b₂, hb₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j P).bij (𝟙 V) j (by simp) 0 0 (by simp) (done Λ V)).2 (eV.comp u₂ j 0)
  have hw' : ∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → ∃ m : (Sp κ ⟶ Γ) → Λ,
      IsStalkWeight jΓV eGV φV b₁ x (DerivedArrowOver.u x) m ∧ IsStalkWeight jΓV eGV φV b₂ x (DerivedArrowOver.u x) m := by
    intro x hx
    obtain ⟨m, h1, h2⟩ := hw x hx
    exact ⟨fun a => m (a ≫ 𝟙 Γ),
      hB p pV j g' sq jΓ jΓV (𝟙 Γ) sqΓ eG eGV ψ heG heGV0 hcomp φ φV χ hbc u₁ b₁ eV hb₁ x (DerivedArrowOver.u x) m h1,
      hB p pV j g' sq jΓ jΓV (𝟙 Γ) sqΓ eG eGV ψ heG heGV0 hcomp φ φV χ hbc u₂ b₂ eV hb₂ x (DerivedArrowOver.u x) m h2⟩
  have hfin' : ∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ jΓV ≫ pV = x}.Finite := by
    intro x hx
    simp only [hjΓVs]
    exact hfin x hx
  have hb : b₁ = b₂ := hD κ (j ≫ f) pV hpV jΓV hfin' eGV heGV0 φV hφV b₁ b₂ hw'
  exact ext_of_res heV.1 hvan b₁ hb₁.symm (hb ▸ hb₂.symm)

end WeightDeterminesArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CoverSideWeights

variable (Λ : Type) [CommRing Λ] (l : ℕ)

def WeightedTraceArrowExists : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) (n : ℕ)
  ⦃X V G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) [IsProper f], UniversalPushforwardBaseChange Λ f →
  ∀ (j : V ⟶ X) [IsOpenImmersion j] [IsAffine V] [SmoothOfRelativeDimension n (j ≫ f)]
  (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q : Γ ⟶ V), jΓ ≫ p = q ≫ j →
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q = x}.Finite) →
  ∀ ⦃E E₂ : SmallScheme₂⦄ (c : E ⟶ Γ) [IsFinite c] [Etale (c ≫ q)] (o : E ⟶ E₂) [IsOpenImmersion o] (r : E₂ ⟶ V)
    [IsFinite r] [Etale r], o ≫ r = c ≫ q → ∀ w : LocallyConstant E ℤ,
  ∀ ⦃Eb : SmallScheme₂⦄ (i : E ⟶ Eb) [IsOpenImmersion i] (h : Eb ⟶ G) [IsProper h], UniversalPushforwardBaseChange Λ h → ∀ (hih : i ≫ h = c ≫ jΓ),
    h ⁻¹' Set.range jΓ = Set.range i →
  ∀ ⦃JV : D Λ X⦄ ⦃JG : D Λ G⦄ ⦃JE : D Λ Eb⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    (eE : DerivedArrowOver i 0 (done Λ E) JE), eV.IsExt0 → eG.IsExt0 → eE.IsExt0 →
  ∀ (ψ : DerivedArrowOver h 0 JE JG), eE.comp ψ (i ≫ h) 0 = (DerivedArrowOver.u c).comp eG (i ≫ h) 0 (by rw [hih]) →
  ∀ (ω : DerivedArrowOver (𝟙 Eb) 0 JE JE), eE.comp ω i 0 = (LocallyConstantMultiplication.locallyConstantMul₂ Λ w).comp eE i 0 →
  ∀ (fE : Eb ⟶ Sp κ), h ≫ p ≫ f = fE →
  ∀ (tV : EtaleHypercohomology JV (2 * n) →ₗ[Λ] Λ) (tE : EtaleHypercohomology JE (2 * n) →ₗ[Λ] Λ), Norm (l ^ k) hζ f eV n tV → PerfOn (Set.range j) tV →
    Norm (l ^ k) hζ fE eE n tE →
  ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush → ∃ u₀ : DerivedArrowOver (𝟙 X) 0 JV P,
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ →
      IsStalkWeight jΓ eG φ u₀ (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) (GenericWeightSymmetry.weightedCoverWeight c w Λ)) ∧
    ∀ w₂ : EtaleHypercohomology P (2 * n), tV (u₀.act w₂ (2 * n)) = tE (ω.act (ψ.act (φ.act w₂ (2 * n)) (2 * n)) (2 * n))

variable {Λ l}

theorem oneSidedFunctionalIdentity_of (hX : WeightDeterminesArrow.WtDetX Λ) (hW : WeightedTraceArrowExists Λ l) : LocallyConstantMultiplication.OneSidedFunctionalIdentity Λ l := by
  intro k _ κ _ _ ζ hζ n X V G Γ f _ hf j _ _ _ p _ hp jΓ _ q hq hfin E E₂ c _ _ o _ r _ _ ho w Eb i _ h _ hph hih hr
    JV JG JE eV eG eE heV heG heE ψ hψ ω hω fE hfE tV tE hNV hPV hNE P φ hφ u hu w₂
  obtain ⟨u₀, hu₀, ht⟩ := hW k κ hζ n f hf j p hp jΓ q hq hfin c o r ho w i h hph hih hr eV eG eE heV heG heE ψ hψ
    ω hω fE hfE tV tE hNV hPV hNE φ hφ
  have e : u = u₀ := hX κ f j p hp jΓ q hq hfin eV eG heV heG φ hφ u u₀ fun x hx => ⟨_, hu x hx, hu₀ x hx⟩
  rw [e]
  exact ht w₂

end CoverSideWeights

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem fieldFunctionalSymmetry_of_weights (hD : WtDet Λ) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) (hW : CoverSideWeights.WeightedTraceArrowExists Λ l) : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l :=
  fieldFunctionalSymmetry_of_oneSided Λ l (CoverSideWeights.oneSidedFunctionalIdentity_of (WeightDeterminesArrow.wtDetX hD hB) hW)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TraceIdentityComparison

variable {Λ : Type} [CommRing Λ]

theorem isTr_id (E : SmallScheme₂) : IsTr (DerivedArrowOver.id (done Λ E)) (DerivedArrowOver.id (done Λ E)) := by
  intro T X' g g' c' P' φ' χ hb ι _ a ha hu τ' hτ' n w
  by_cases hT : IsEmpty T
  · have hz : IsZero ((derivedEtalePullback Λ (𝟙 T)).obj (done Λ T)) := isZero_of_small _ fun x _ => (hT.false x.pt).elim
    have hs : ∀ K : D Λ T, Subsingleton (EtaleHypercohomology K n) := fun K => ⟨fun x y => hz.eq_of_src x y⟩
    exact @Subsingleton.elim _ (hs _) _ _
  rw [not_isEmpty_iff] at hT
  obtain ⟨t⟩ := hT
  have hag : ∀ j, a j ≫ g' = g := fun j => by
    rw [← Category.comp_id (a j ≫ g'), Category.assoc, hb.sq.w, ← Category.assoc, ha j, Category.id_comp]
  have hsame : ∀ j j', a j = a j' := fun j j' => hb.sq.hom_ext (by rw [hag, hag]) (by rw [ha, ha])
  let s : T ⟶ X' := hb.sq.lift g (𝟙 T) (by simp)
  have hsa : ∀ j, a j = s := fun j => hb.sq.hom_ext (by rw [hag, hb.sq.lift_fst]) (by rw [ha, hb.sq.lift_snd])
  obtain ⟨j₀, -, huniq⟩ := hu (s t)
  have hall : ∀ j, j = j₀ := fun j => huniq j ⟨t, by rw [hsa]⟩
  rw [Finset.sum_eq_single j₀ (fun b _ hb' => (hb' (hall b)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  have T3 : ∀ (q : X' ⟶ E) (hq : g' = q) (h1 : g' ≫ 𝟙 E = q) (h2 : (0 : ℤ) + 0 = 0) (h3 : a j₀ ≫ q = g)
      (h4 : (0 : ℤ) + 0 = 0),
      (DerivedArrowOver.u (a j₀)).comp ((DerivedArrowOver.u g').comp (DerivedArrowOver.id (done Λ E)) q 0 h1 h2) g 0 h3 h4 = DerivedArrowOver.u g := by
    rintro q rfl h1 h2 h3 h4
    rw [DerivedArrowOver.comp_id]
    exact DerivedArrowOver.cst_comp _ _
  have key : τ' = (DerivedArrowOver.u (a j₀)).comp φ' (𝟙 T) 0 (ha j₀) := by
    apply (hb.c₂.bij (𝟙 T) g (Category.id_comp g) 0 0 (add_zero 0) (done Λ T)).1
    show τ'.comp χ g 0 (Category.id_comp g) = ((DerivedArrowOver.u (a j₀)).comp φ' (𝟙 T) 0 (ha j₀)).comp χ g 0 (Category.id_comp g)
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u (a j₀)) φ' χ (ef := 𝟙 T) (fg := g' ≫ 𝟙 E) (efg := g) (a := 0) (b := 0) (c := 0) (ha j₀)
      hb.sq.w.symm (Category.id_comp g) (by simp) (by simp) (by simp), hb.w, T3 _ (Category.comp_id g').symm]
    rw [DerivedArrowOver.comp_id] at hτ'
    exact hτ'
  rw [key, ← DerivedArrowOver.act_act (DerivedArrowOver.u (a j₀)) φ' w (a := n) (b := n) (d := 0) (ha j₀) (zero_add n) (zero_add n) (add_zero 0)]

variable (Λ) in
theorem normalised_functional_push_eq (l k : ℕ) [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) (n : ℕ)
    {E E₂ Eb Eb₂ : SmallScheme₂} (f₂ : Eb₂ ⟶ Sp κ) [IsProper f₂] (hf₂ : UniversalPushforwardBaseChange Λ f₂) (j₂ : E₂ ⟶ Eb₂) [IsOpenImmersion j₂]
    [SmoothOfRelativeDimension n (j₂ ≫ f₂)] (o : E ⟶ E₂) [IsOpenImmersion o] {m : E ⟶ Eb₂} [IsOpenImmersion m] (hm : o ≫ j₂ = m)
    (i : E ⟶ Eb) [IsOpenImmersion i]
    (π : Eb ⟶ Eb₂) [IsProper π] (hπ : UniversalPushforwardBaseChange Λ π) (hiπ : i ≫ π = m)
    (hr : π ⁻¹' Set.range m = Set.range i)
    {J₂ JE' : D Λ Eb₂} {JE : D Λ Eb} {e₂ : DerivedArrowOver j₂ 0 (done Λ E₂) J₂} {e' : DerivedArrowOver m 0 (done Λ E) JE'}
    {eE : DerivedArrowOver i 0 (done Λ E) JE} (he' : e'.IsExt0) (heE : eE.IsExt0)
    {κ₂ : DerivedArrowOver (𝟙 Eb₂) 0 J₂ JE'} (hκ : IsKap o hm e₂ e' κ₂) {ζ₁ : DerivedArrowOver π 0 JE JE'} (hζ₁ : ζ₁.IsPush)
    (hζe : eE.comp ζ₁ m 0 hiπ = e') {t₂ : EtaleHypercohomology J₂ (2 * n) →ₗ[Λ] Λ} {tE : EtaleHypercohomology JE (2 * n) →ₗ[Λ] Λ}
    (hN₂ : Norm (l ^ k) hζ f₂ e₂ n t₂) (hNE : Norm (l ^ k) hζ (π ≫ f₂) eE n tE) (y : EtaleHypercohomology JE' (2 * n)) :
    t₂ (κ₂.act y (2 * n)) = tE (ζ₁.act y (2 * n)) := by
  have : SmoothOfRelativeDimension n (m ≫ f₂) := by
    have := smoothOfRelativeDimension_comp 0 n o (j₂ ≫ f₂)
    rw [zero_add] at this
    rw [← hm, Category.assoc]; exact this
  have : SmoothOfRelativeDimension n (i ≫ π ≫ f₂) := by rw [← Category.assoc, hiπ]; exact this
  have hPE : UniversalPushforwardBaseChange Λ (π ≫ f₂) := hπ.comp hf₂
  obtain ⟨t₀, hP₀, hN₀⟩ := exists_perfOn_norm_of_smooth hζ (d := n) hPE heE
  have htE : tE = t₀ := norm_trace_unique hζ hPE heE hNE hN₀
  have hPE' : PerfOn (Set.range i) tE := htE ▸ hP₀
  have hNV := norm_comp_actL hζ f₂ hκ hN₂
  have hpush : (DerivedArrowOver.id (done Λ E)).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree _)
  have T : ∀ (q : E ⟶ Eb₂) (hq : m = q) (h1 : i ≫ π = q) (h2 : (0 : ℤ) + 0 = 0) (h3 : 𝟙 E ≫ m = q)
      (h4 : (0 : ℤ) + 0 = 0), eE.comp ζ₁ q 0 h1 h2 = (DerivedArrowOver.id (done Λ E)).comp e' q 0 h3 h4 := by
    rintro q rfl h1 h2 h3 h4
    rw [DerivedArrowOver.id_comp]; exact hζe
  have hc1 := T _ hiπ.symm rfl rfl (by rw [Category.id_comp, hiπ]) rfl
  have hc2 : e'.comp (DerivedArrowOver.id JE') m 0 = (DerivedArrowOver.id (done Λ E)).comp e' m 0 := by
    rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  have e1 := finiteEtaleTraceCompatibility_holds Λ l k κ hζ n f₂ hf₂ (π ≫ f₂) hPE m i π rfl (𝟙 E) (by rw [hiπ, Category.id_comp]) hr hπ
    e' eE he' heE ζ₁ hζ₁ (DerivedArrowOver.id JE') (DerivedArrowOver.id (done Λ E)) (DerivedArrowOver.id (done Λ E)) e' hpush (isTr_id E) he'.1 hc1 hc2
    _ tE hNV hNE hPE' y
  have e2 : (DerivedArrowOver.id JE').act y (2 * n) = y := by rw [DerivedArrowOver.act_id_map, DerivedArrowOver.id_comp]
  rw [e2] at e1
  exact e1

end TraceIdentityComparison
end NearbyCycles
end
end
