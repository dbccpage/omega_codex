import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.IntegralBase
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.DeepLevelAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TraceComputation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura
noncomputable section
namespace EichlerShimuraIwahori.SpecHomExtension
variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]

theorem eq_of_spec_comp_specMap_eq (hi : Function.Injective (algebraMap A S)) {E : CommRingCat.{0}}
    {a b : E ⟶ CommRingCat.of A}
    (h : spectrumMap₂ (algebraMap A S) ≫ Spec.map a = spectrumMap₂ (algebraMap A S) ≫ Spec.map b) : a = b := by
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h' := Spec.map_injective h
  ext x
  apply hi
  exact congrArg (fun q => q.hom x) h'

theorem hom_uniq (hi : Function.Injective (algebraMap A S)) {Z X : SmallScheme₃} (c : Z ⟶ X) [IsFinite c]
    (z z' : Sp A ⟶ Z) (h : z ≫ c = z' ≫ c) (h' : spectrumMap₂ (algebraMap A S) ≫ z = spectrumMap₂ (algebraMap A S) ≫ z') :
    z = z' := by
  let P := pullback (z ≫ c) c
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst (z ≫ c) c)
  let e := P.isoSpec
  let s : Sp A ⟶ P := pullback.lift (𝟙 _) z (by simp)
  let s' : Sp A ⟶ P := pullback.lift (𝟙 _) z' (by simp [h])
  have f1 : s ≫ pullback.fst (z ≫ c) c = 𝟙 _ := pullback.lift_fst _ _ _
  have f2 : s ≫ pullback.snd (z ≫ c) c = z := pullback.lift_snd _ _ _
  have g1 : s' ≫ pullback.fst (z ≫ c) c = 𝟙 _ := pullback.lift_fst _ _ _
  have g2 : s' ≫ pullback.snd (z ≫ c) c = z' := pullback.lift_snd _ _ _
  have hs : spectrumMap₂ (algebraMap A S) ≫ s = spectrumMap₂ (algebraMap A S) ≫ s' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, f1, g1]
    · rw [Category.assoc, Category.assoc, f2, g2, h']
  have ha : s ≫ e.hom = Spec.map (Spec.preimage (s ≫ e.hom)) := (Spec.map_preimage _).symm
  have hb : s' ≫ e.hom = Spec.map (Spec.preimage (s' ≫ e.hom)) := (Spec.map_preimage _).symm
  have hab : Spec.preimage (s ≫ e.hom) = Spec.preimage (s' ≫ e.hom) := by
    apply eq_of_spec_comp_specMap_eq (S := S) hi
    rw [← ha, ← hb, ← Category.assoc, ← Category.assoc, hs]
  have hss : s = s' := by
    have : s ≫ e.hom = s' ≫ e.hom := by rw [ha, hb, hab]
    exact (cancel_mono e.hom).1 this
  rw [← f2, ← g2, hss]

theorem hom_ex (hi : Function.Injective (algebraMap A S)) (hc : IsIntegrallyClosedIn A S)
    {Z X : SmallScheme₃} (c : Z ⟶ X) [IsFinite c] (x : Sp A ⟶ X) (y : Sp S ⟶ Z)
    (h : y ≫ c = spectrumMap₂ (algebraMap A S) ≫ x) :
    ∃ z : Sp A ⟶ Z, z ≫ c = x ∧ spectrumMap₂ (algebraMap A S) ≫ z = y := by
  let P := pullback x c
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst x c)
  let e := P.isoSpec
  let w : Sp S ⟶ P := pullback.lift (spectrumMap₂ (algebraMap A S)) y h.symm
  let ρ := Spec.preimage (e.inv ≫ pullback.fst x c)
  let ψ := Spec.preimage (w ≫ e.hom)
  have w1 : w ≫ pullback.fst x c = spectrumMap₂ (algebraMap A S) := pullback.lift_fst _ _ _
  have w2 : w ≫ pullback.snd x c = y := pullback.lift_snd _ _ _
  have hρ : Spec.map ρ = e.inv ≫ pullback.fst x c := Spec.map_preimage _
  have hψ : Spec.map ψ = w ≫ e.hom := Spec.map_preimage _
  have hρψ : ρ ≫ ψ = CommRingCat.ofHom (algebraMap A S) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hρ, hψ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact w1
  have hfin : IsFinite (Spec.map ρ) := by rw [hρ]; infer_instance
  have hρf : ρ.hom.Finite := (IsFinite.SpecMap_iff ρ).1 hfin
  have hint : ∀ a, ∃ b : A, algebraMap A S b = ψ.hom a := by
    intro a
    have h1 : ρ.hom.IsIntegralElem a := hρf.to_isIntegral a
    have h2 : IsIntegral A (ψ.hom a) := by
      obtain ⟨P, hP, hP0⟩ := h1
      refine ⟨P, hP, ?_⟩
      have h3 := congrArg ψ.hom hP0
      rw [map_zero, Polynomial.hom_eval₂] at h3
      have h4 : ψ.hom.comp ρ.hom = algebraMap A S := congrArg CommRingCat.Hom.hom hρψ
      rwa [h4] at h3
    exact hc.isIntegral_iff.1 h2
  choose σ₀ hσ₀ using hint
  let σ : Γ(P, ⊤) →+* A :=
    { toFun := σ₀
      map_one' := hi (by rw [hσ₀]; simp)
      map_mul' := fun a b => hi (by rw [map_mul, hσ₀, hσ₀, hσ₀]; simp)
      map_zero' := hi (by rw [hσ₀]; simp)
      map_add' := fun a b => hi (by rw [map_add, hσ₀, hσ₀, hσ₀]; simp) }
  have hσ : CommRingCat.ofHom σ ≫ CommRingCat.ofHom (algebraMap A S) = ψ := by
    ext a; exact hσ₀ a
  have hρσ : ρ ≫ CommRingCat.ofHom σ = 𝟙 _ := by
    ext a
    apply hi
    have := congrArg (fun q => q.hom a) hρψ
    simp only [← hσ] at this
    exact this
  let s : Sp A ⟶ P := Spec.map (CommRingCat.ofHom σ) ≫ e.inv
  have hs1 : s ≫ pullback.fst x c = 𝟙 _ := by
    simp only [s, Category.assoc]
    rw [← hρ, ← Spec.map_comp, hρσ, Spec.map_id]
  have hs2 : spectrumMap₂ (algebraMap A S) ≫ s = w := by
    simp only [s]
    rw [← Category.assoc, ← Spec.map_comp, hσ, hψ]
    simp
  refine ⟨s ≫ pullback.snd x c, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs1, Category.id_comp]
  · rw [← Category.assoc, hs2, w2]
end EichlerShimuraIwahori.SpecHomExtension
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions MorphismProperty
noncomputable section
namespace EichlerShimuraIwahori.OpenCoverOfSection
variable {k : Fld}

theorem exists_geometric_point_mem_closed {T : SmallScheme₃} (h : T ⟶ Sp k) [LocallyOfFiniteType h] (Z : Set T) (hZ : IsClosed Z)
    (hn : Z.Nonempty) : ∃ q : Sp Qb ⟶ T, q ≫ h = spectrumMap₂ (algebraMap k Qb) ∧ ∀ x, q x ∈ Z := by
  have : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace h
  obtain ⟨t, htZ, htc⟩ : (Z ∩ closedPoints T).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have := closure_inter_closedPoints hZ
    rw [hc, closure_empty] at this
    exact hn.ne_empty this.symm
  have hl : LocallyOfFiniteType (T.fromSpecResidueField t) :=
    isClosed_singleton_iff_locallyOfFiniteType.1 htc
  let φ : CommRingCat.of k ⟶ T.residueField t := Spec.preimage (T.fromSpecResidueField t ≫ h)
  have hφ : Spec.map φ = T.fromSpecResidueField t ≫ h := Spec.map_preimage _
  have h1 : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have h2 : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  let := φ.hom.toAlgebra
  have h3 : Algebra.FiniteType k (T.residueField t) := h2
  have h4 : Module.Finite k (T.residueField t) := finite_of_finite_type_of_isJacobsonRing _ _
  let l : T.residueField t →ₐ[k] Qb := IsAlgClosed.lift
  have hl2 : l.toRingHom.comp φ.hom = algebraMap k Qb := by
    ext a; exact l.commutes a
  refine ⟨spectrumMap₂ l.toRingHom ≫ T.fromSpecResidueField t, ?_, fun x => ?_⟩
  · rw [Category.assoc, ← hφ, ← hl2]
    exact (Spec.map_comp _ _).symm
  · have : (spectrumMap₂ l.toRingHom ≫ T.fromSpecResidueField t) x = t :=
      (by simp only [Scheme.Hom.comp_apply]; exact Scheme.fromSpecResidueField_apply _ _)
    rw [this]; exact htZ

theorem exists_geometric_point_mem_open {T : SmallScheme₃} (h : T ⟶ Sp k) [LocallyOfFiniteType h] (V : T.Opens)
    (hn : (V : Set T).Nonempty) : ∃ q : Sp Qb ⟶ T, q ≫ h = spectrumMap₂ (algebraMap k Qb) ∧ ∀ x, q x ∈ V := by
  obtain ⟨t, ht⟩ := hn
  obtain ⟨q, hq, -⟩ := exists_geometric_point_mem_closed (V.ι ≫ h) Set.univ isClosed_univ ⟨⟨t, ht⟩, trivial⟩
  refine ⟨q ≫ V.ι, by rw [Category.assoc, hq], fun x => ?_⟩
  simp only [Scheme.Hom.comp_apply]
  exact (q x).2

theorem surj {S T : SmallScheme₃} (b : S ⟶ T) [IsFinite b] (h : T ⟶ Sp k) [LocallyOfFiniteType h]
    (H : ∀ q : Sp Qb ⟶ T, q ≫ h = spectrumMap₂ (algebraMap k Qb) → ∃ y : Sp Qb ⟶ S, y ≫ b = q) :
    Surjective b := by
  constructor
  by_contra hc
  have hcl : IsClosed (Set.range b) := b.isClosedMap.isClosed_range
  let V : T.Opens := ⟨(Set.range b)ᶜ, hcl.isOpen_compl⟩
  have hn : (V : Set T).Nonempty := by
    rw [Function.Surjective, ] at hc
    push Not at hc
    obtain ⟨t, ht⟩ := hc
    exact ⟨t, by rintro ⟨s, hs⟩; exact ht s hs⟩
  obtain ⟨q, hq, hq2⟩ := exists_geometric_point_mem_open h V hn
  obtain ⟨y, rfl⟩ := H q hq
  obtain ⟨x⟩ : Nonempty (Sp Qb) := inferInstance
  exact hq2 x ⟨y x, by simp⟩

theorem cover {T : SmallScheme₃} (h : T ⟶ Sp k) [LocallyOfFiniteType h] (W : Set T) (hW : IsOpen W)
    (H : ∀ q : Sp Qb ⟶ T, q ≫ h = spectrumMap₂ (algebraMap k Qb) → ∃ x, q x ∈ W) : ∀ t, t ∈ W := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht⟩ := hc
  obtain ⟨q, hq, hq2⟩ := exists_geometric_point_mem_closed h Wᶜ hW.isClosed_compl ⟨t, ht⟩
  obtain ⟨x, hx⟩ := H q hq
  exact hq2 x hx

set_option backward.isDefEq.respectTransparency.types false in
theorem open_of_section {S P : SmallScheme₃} (s : S ⟶ P) (q : P ⟶ S) [LocallyOfFiniteType q]
    [FormallyUnramified q] (h : s ≫ q = 𝟙 _) : IsOpenImmersion s := by
  have : HasOfPostcompProperty @IsOpenImmersion (@LocallyOfFiniteType ⊓ @FormallyUnramified) := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro X Y f ⟨hft, hfu⟩
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  exact MorphismProperty.of_postcomp _ s q (W' := @LocallyOfFiniteType ⊓ @FormallyUnramified)
    ⟨inferInstance, inferInstance⟩ (by rw [h]; infer_instance)
end EichlerShimuraIwahori.OpenCoverOfSection
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain PerfectRingCohomology CC PerfectRingCohomology.EtaleSheafToFunctor
noncomputable section
namespace EichlerShimuraIwahori.LocalisationInjectivity
open EichlerShimuraIwahori.SpecHomExtension
variable {p : ℕ} [Fact p.Prime]
abbrev specInvertPrime (c : PerfectTestObject p) : Sp (TestRingInvertP c) ⟶ Sp c.A := spectrumMap₂ (algebraMap c.A (TestRingInvertP c))
theorem algebraMap_invertPrime_injective (c : PerfectTestObject p) : Function.Injective (algebraMap c.A (TestRingInvertP c)) := by
  apply IsLocalization.injective (M := Submonoid.powers (p : c.A))
  have h : (p : c.A) ∈ nonZeroDivisors c.A :=
    mem_nonZeroDivisors_iff_right.2 fun x hx => c.tz.td.1 x (by rwa [mul_comm])
  exact Submonoid.powers_le.2 h
theorem closedA (c : PerfectTestObject p) : IsIntegrallyClosedIn c.A (TestRingInvertP c) := (c.genA.loc (TestRingInvertP c)).2.2.1
theorem specInvertPrime_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') : spectrumMap₂ (gP a) ≫ specInvertPrime c = specInvertPrime c' ≫ spectrumMap₂ a.g := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x; exact awayTransitionMap_algebraMap a x
theorem ext_uniq (c : PerfectTestObject p) {Z Y : SmallScheme₃} (e : Z ⟶ Y) [IsFinite e] (z z' : Sp c.A ⟶ Z)
    (h : z ≫ e = z' ≫ e) (h' : specInvertPrime c ≫ z = specInvertPrime c ≫ z') : z = z' :=
  hom_uniq (algebraMap_invertPrime_injective c) e z z' h h'
def extA (c : PerfectTestObject p) {Z Y : SmallScheme₃} (e : Z ⟶ Y) [IsFinite e] (x : Sp c.A ⟶ Y) (y : Sp (TestRingInvertP c) ⟶ Z)
    (h : y ≫ e = specInvertPrime c ≫ x) : Sp c.A ⟶ Z :=
  (hom_ex (algebraMap_invertPrime_injective c) (closedA c) e x y h).choose
theorem ext_e (c : PerfectTestObject p) {Z Y : SmallScheme₃} (e : Z ⟶ Y) [IsFinite e] (x : Sp c.A ⟶ Y) (y : Sp (TestRingInvertP c) ⟶ Z)
    (h : y ≫ e = specInvertPrime c ≫ x) : extA c e x y h ≫ e = x :=
  (hom_ex (algebraMap_invertPrime_injective c) (closedA c) e x y h).choose_spec.1
theorem ext_s (c : PerfectTestObject p) {Z Y : SmallScheme₃} (e : Z ⟶ Y) [IsFinite e] (x : Sp c.A ⟶ Y) (y : Sp (TestRingInvertP c) ⟶ Z)
    (h : y ≫ e = specInvertPrime c ≫ x) : specInvertPrime c ≫ extA c e x y h = y :=
  (hom_ex (algebraMap_invertPrime_injective c) (closedA c) e x y h).choose_spec.2

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}
theorem mono_spec_toK : Mono (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  have : Epi (CommRingCat.ofHom (LocalizedIntegers.toK w)) := by
    constructor
    intro R a b h
    have e : algebraMap (𝓞 k) k = (LocalizedIntegers.toK w).comp (algebraMap (𝓞 k) (LocalizedIntegers w)) :=
      (IsLocalization.lift_comp _).symm
    ext x
    have h2 : a.hom.comp (algebraMap (𝓞 k) k) = b.hom.comp (algebraMap (𝓞 k) k) := by
      rw [e, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
      congr 1
      exact congrArg (fun q => (q : CommRingCat.Hom _ _).hom) h
    exact RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 k)) h2) x
  change Mono (Scheme.Spec.map (CommRingCat.ofHom (LocalizedIntegers.toK w)).op)
  infer_instance
end EichlerShimuraIwahori.LocalisationInjectivity
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain PerfectRingCohomology CC PerfectRingCohomology.EtaleSheafToFunctor
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.PointLiftGroupAction
open EichlerShimuraIwahori.LocalisationInjectivity EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f) {j : Qb →+* PadicHodge.Qp p} (hj : PadicHodge.Ind j v.P)
def fieldToInvertPrime (c : PerfectTestObject p) : k →+* TestRingInvertP c := ((oP c).comp (Z.emb v hj).j).comp (algebraMap k Qb)
theorem ring_eq (c : PerfectTestObject p) : (algebraMap c.A (TestRingInvertP c)).comp (c.o.comp (Z.io v hj)) =
    (fieldToInvertPrime v hj c).comp (LocalizedIntegers.toK w) := by
  have h : (fieldToInvertPrime v hj c).comp (LocalizedIntegers.toK w) = ((oP c).comp (Z.emb v hj).j).comp (LocalizedIntegers.toQ w) := rfl
  rw [h, RingHom.comp_assoc, (Z.emb v hj).h, ← RingHom.comp_assoc]
  ext x; exact (awayStructureMap_algebraMap c _).symm
theorem localisation_point_square_comm {Y : SmallScheme₃} {g : Y ⟶ Sp (LocalizedIntegers w)} (c : PerfectTestObject p) (y : (pt (Z.io v hj) g).obj c) :
    (specInvertPrime c ≫ y.1) ≫ g = spectrumMap₂ (fieldToInvertPrime v hj c) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
  rw [Category.assoc, y.2]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ring_eq]
def genericPointLift (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) : Sp (TestRingInvertP c) ⟶ D.S :=
  D.pb₀.lift (specInvertPrime c ≫ y.1) (spectrumMap₂ (fieldToInvertPrime v hj c)) (localisation_point_square_comm v hj c y)
theorem genericPointLift_comp_inclusion (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    genericPointLift v D hj c y ≫ D.j₀ = specInvertPrime c ≫ y.1 := D.pb₀.lift_fst _ _ _
theorem genericPointLift_comp_structureMap (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    genericPointLift v D hj c y ≫ D.b ≫ D.fK = spectrumMap₂ (fieldToInvertPrime v hj c) := D.pb₀.lift_snd _ _ _
variable {v hj} in
theorem j₀_cancel {T : SmallScheme₃} (a b : T ⟶ D.S) (h : a ≫ D.j₀ = b ≫ D.j₀) : a = b := by
  have := mono_spec_toK (w := w)
  refine D.pb₀.hom_ext h ((cancel_mono (spectrumMap₂ (LocalizedIntegers.toK w))).1 ?_)
  rw [Category.assoc a, Category.assoc b, ← D.pb₀.w, ← Category.assoc, ← Category.assoc, h]
theorem eq_of_comp_jX_eq {T : SmallScheme₃} (a b : T ⟶ D.XK) (h : a ≫ D.jX = b ≫ D.jX) : a = b := by
  have := mono_spec_toK (w := w)
  refine D.pbX.hom_ext h ((cancel_mono (spectrumMap₂ (LocalizedIntegers.toK w))).1 ?_)
  rw [Category.assoc a, Category.assoc b, ← D.pbX.w, ← Category.assoc, ← Category.assoc, h]
theorem genericPointLift_unique (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) (u : Sp (TestRingInvertP c) ⟶ D.S)
    (hu : u ≫ D.j₀ = specInvertPrime c ≫ y.1) : u = genericPointLift v D hj c y :=
  j₀_cancel D _ _ (hu.trans (genericPointLift_comp_inclusion v D hj c y).symm)
theorem genericPointLift_map {c c' : PerfectTestObject p} (a : c ⟶ c') (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    genericPointLift v D hj c' ((pt (Z.io v hj) D.c₀.g).map a y) = spectrumMap₂ (gP a) ≫ genericPointLift v D hj c y := by
  symm
  apply genericPointLift_unique
  rw [Category.assoc, genericPointLift_comp_inclusion, ← Category.assoc, LocalisationInjectivity.specInvertPrime_naturality, Category.assoc]
  rfl
def extC (cr : IntegralCorrespondence f) (c : PerfectTestObject p) (x : Sp c.A ⟶ X) (y : Sp (TestRingInvertP c) ⟶ cr.C)
    (h : y ≫ cr.c₂ = specInvertPrime c ≫ x) : Sp c.A ⟶ cr.C :=
  haveI := cr.fin; EichlerShimuraIwahori.LocalisationInjectivity.extA c cr.c₂ x y h
theorem integralExtension_comp_snd (cr : IntegralCorrespondence f) (c : PerfectTestObject p) (x : Sp c.A ⟶ X) (y : Sp (TestRingInvertP c) ⟶ cr.C)
    (h : y ≫ cr.c₂ = specInvertPrime c ≫ x) : extC cr c x y h ≫ cr.c₂ = x :=
  haveI := cr.fin; ext_e c cr.c₂ x y h
theorem specInvertPrime_comp_integralExtension (cr : IntegralCorrespondence f) (c : PerfectTestObject p) (x : Sp c.A ⟶ X) (y : Sp (TestRingInvertP c) ⟶ cr.C)
    (h : y ≫ cr.c₂ = specInvertPrime c ≫ x) : specInvertPrime c ≫ extC cr c x y h = y :=
  haveI := cr.fin; ext_s c cr.c₂ x y h
theorem correspondence_point_ext (cr : IntegralCorrespondence f) (c : PerfectTestObject p) (z z' : Sp c.A ⟶ cr.C) (h : z ≫ cr.c₂ = z' ≫ cr.c₂)
    (h' : specInvertPrime c ≫ z = specInvertPrime c ≫ z') : z = z' :=
  haveI := cr.fin; ext_uniq c cr.c₂ z z' h h'
theorem integralExtension_congr (cr : IntegralCorrespondence f) (c : PerfectTestObject p) {x x' : Sp c.A ⟶ X} {y y' : Sp (TestRingInvertP c) ⟶ cr.C}
    (h : y ≫ cr.c₂ = specInvertPrime c ≫ x) (h' : y' ≫ cr.c₂ = specInvertPrime c ≫ x') (hx : x = x') (hy : y = y') :
    extC cr c x y h = extC cr c x' y' h' := by subst hx hy; rfl
theorem integralExtension_map (cr : IntegralCorrespondence f) {c c' : PerfectTestObject p} (u : c ⟶ c') (x : Sp c.A ⟶ X) (y : Sp (TestRingInvertP c) ⟶ cr.C)
    (h : y ≫ cr.c₂ = specInvertPrime c ≫ x) (x' : Sp c'.A ⟶ X) (y' : Sp (TestRingInvertP c') ⟶ cr.C)
    (h' : y' ≫ cr.c₂ = specInvertPrime c' ≫ x') (hx : x' = spectrumMap₂ u.g ≫ x) (hy : y' = spectrumMap₂ (gP u) ≫ y) :
    extC cr c' x' y' h' = spectrumMap₂ u.g ≫ extC cr c x y h := by
  apply correspondence_point_ext
  · rw [integralExtension_comp_snd, Category.assoc, integralExtension_comp_snd, hx]
  · rw [specInvertPrime_comp_integralExtension, ← Category.assoc, ← LocalisationInjectivity.specInvertPrime_naturality, Category.assoc, specInvertPrime_comp_integralExtension, hy]
theorem h_eta (a : D.J) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    (genericPointLift v D hj c y ≫ D.j a) ≫ (D.c a).c₂ = specInvertPrime c ≫ (y.1 ≫ D.c₀.c₂) := by
  rw [Category.assoc, D.ov a, ← D.ov₀, ← Category.assoc, genericPointLift_comp_inclusion, Category.assoc]
theorem h_tau (g : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    (genericPointLift v D hj c y ≫ D.t g ≫ D.j₀) ≫ D.c₀.c₂ = specInvertPrime c ≫ (y.1 ≫ D.c₀.c₂) := by
  rw [Category.assoc, Category.assoc, D.ov₀, ← Category.assoc (D.t g), D.t_over, ← D.ov₀,
    ← Category.assoc, genericPointLift_comp_inclusion, Category.assoc]
def correspondenceExtendedPoint (a : D.J) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) : Sp c.A ⟶ (D.c a).C :=
  extC (D.c a) c (y.1 ≫ D.c₀.c₂) (genericPointLift v D hj c y ≫ D.j a) (h_eta v D hj a c y)
def translatedExtendedPoint (g : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) : Sp c.A ⟶ D.c₀.C :=
  extC D.c₀ c (y.1 ≫ D.c₀.c₂) (genericPointLift v D hj c y ≫ D.t g ≫ D.j₀) (h_tau v D hj g c y)
def eta₀F (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) : (pt (Z.io v hj) f).obj c :=
  ⟨y.1 ≫ D.c₀.c₂, by rw [Category.assoc, D.c₀.h₂]; exact y.2⟩
def correspondencePointMap (a : D.J) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) : (pt (Z.io v hj) f).obj c :=
  ⟨correspondenceExtendedPoint v D hj a c y ≫ (D.c a).c₁, by
    rw [Category.assoc, (D.c a).h₁, ← (D.c a).h₂, ← Category.assoc, correspondenceExtendedPoint, integralExtension_comp_snd, Category.assoc,
      D.c₀.h₂]
    exact y.2⟩
def translationPointMap (g : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) : (pt (Z.io v hj) D.c₀.g).obj c :=
  ⟨translatedExtendedPoint v D hj g c y, by
    rw [← D.c₀.h₂, ← Category.assoc, translatedExtendedPoint, integralExtension_comp_snd, Category.assoc, D.c₀.h₂]
    exact y.2⟩
theorem eta₀F_map {c c' : PerfectTestObject p} (u : c ⟶ c') (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    eta₀F v D hj c' ((pt (Z.io v hj) D.c₀.g).map u y) = (pt (Z.io v hj) f).map u (eta₀F v D hj c y) :=
  Subtype.ext (Category.assoc _ _ _)
theorem correspondenceExtendedPoint_map (a : D.J) {c c' : PerfectTestObject p} (u : c ⟶ c') (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    correspondenceExtendedPoint v D hj a c' ((pt (Z.io v hj) D.c₀.g).map u y) = spectrumMap₂ u.g ≫ correspondenceExtendedPoint v D hj a c y := by
  apply integralExtension_map
  · exact Category.assoc _ _ _
  · rw [genericPointLift_map, Category.assoc]
theorem correspondencePointMap_map (a : D.J) {c c' : PerfectTestObject p} (u : c ⟶ c') (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    correspondencePointMap v D hj a c' ((pt (Z.io v hj) D.c₀.g).map u y) = (pt (Z.io v hj) f).map u (correspondencePointMap v D hj a c y) :=
  Subtype.ext ((congrArg (· ≫ (D.c a).c₁) (correspondenceExtendedPoint_map v D hj a u y)).trans (Category.assoc _ _ _))
theorem translatedExtendedPoint_map (g : D.Δ) {c c' : PerfectTestObject p} (u : c ⟶ c') (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    translatedExtendedPoint v D hj g c' ((pt (Z.io v hj) D.c₀.g).map u y) = spectrumMap₂ u.g ≫ translatedExtendedPoint v D hj g c y := by
  apply integralExtension_map
  · exact Category.assoc _ _ _
  · rw [genericPointLift_map, Category.assoc]
theorem translationPointMap_map (g : D.Δ) {c c' : PerfectTestObject p} (u : c ⟶ c') (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    translationPointMap v D hj g c' ((pt (Z.io v hj) D.c₀.g).map u y) = (pt (Z.io v hj) D.c₀.g).map u (translationPointMap v D hj g c y) :=
  Subtype.ext (translatedExtendedPoint_map v D hj g u y)
theorem translationPointMap_comp_snd (g : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    (translationPointMap v D hj g c y).1 ≫ D.c₀.c₂ = y.1 ≫ D.c₀.c₂ := integralExtension_comp_snd _ _ _ _ (h_tau v D hj g c y)
theorem specInvertPrime_comp_translationPointMap (g : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    specInvertPrime c ≫ (translationPointMap v D hj g c y).1 = genericPointLift v D hj c y ≫ D.t g ≫ D.j₀ := specInvertPrime_comp_integralExtension _ _ _ _ (h_tau v D hj g c y)
theorem genericPointLift_translationPointMap (g : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    genericPointLift v D hj c (translationPointMap v D hj g c y) = genericPointLift v D hj c y ≫ D.t g := by
  symm
  apply genericPointLift_unique
  rw [specInvertPrime_comp_translationPointMap, Category.assoc]
theorem translationPointMap_mul (g g' : D.Δ) (c : PerfectTestObject p) (y : (pt (Z.io v hj) D.c₀.g).obj c) :
    translationPointMap v D hj (g * g') c y = translationPointMap v D hj g' c (translationPointMap v D hj g c y) := by
  apply Subtype.ext
  refine integralExtension_congr D.c₀ c (h_tau v D hj (g * g') c y) (h_tau v D hj g' c (translationPointMap v D hj g c y))
    (translationPointMap_comp_snd v D hj g c y).symm ?_
  rw [genericPointLift_translationPointMap, D.t_mul]; simp only [Category.assoc]
end EichlerShimuraIwahori.PointLiftGroupAction
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain PerfectRingCohomology CC PerfectRingCohomology.EtaleSheafToFunctor
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FiniteTypeOpenCover
open EichlerShimuraIwahori.LocalisationInjectivity EichlerShimuraIwahori.PointLiftGroupAction EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f) {j : Qb →+* PadicHodge.Qp p} (hj : PadicHodge.Ind j v.P) {d : ℕ}
theorem locallyOfFiniteType_fK (hS : SP d f) : LocallyOfFiniteType D.fK := by
  have h1 : SmoothOfRelativeDimension d f := hS.1
  have h2 : Smooth f := SmoothOfRelativeDimension.smooth d f
  have h3 : LocallyOfFiniteType f := inferInstance
  exact MorphismProperty.of_isPullback D.pbX h3
theorem surj_b (hS : SP d f) : Surjective D.b := by
  have := D.fe.1
  have := locallyOfFiniteType_fK D hS
  exact OpenCoverOfSection.surj D.b D.fK fun q hq => by
    obtain ⟨y, hy⟩ := D.surj ⟨q, hq⟩
    exact ⟨y.1, hy⟩
theorem eta_surjective (hS : SP d f) (c : PerfectTestObject p) (x : (pt (Z.io v hj) f).obj c) :
    ∃ y, eta₀F v D hj c y = x := by
  have h1 := D.fe.2
  have h2 := surj_b D hS
  let x' : Sp (TestRingInvertP c) ⟶ D.XK := D.pbX.lift (specInvertPrime c ≫ x.1) (spectrumMap₂ (fieldToInvertPrime v hj c)) (localisation_point_square_comm v hj c x)
  have hx' : x' ≫ D.jX = specInvertPrime c ≫ x.1 := D.pbX.lift_fst _ _ _
  have h3 : Function.Surjective (pullback.snd D.b x') := fun q => by
    obtain ⟨s, hs⟩ := h2.surj (x' q)
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback s q hs
    exact ⟨z, hz⟩
  obtain ⟨s, hs⟩ := (c.splitP (TestRingInvertP c)).sec' _ (pullback.snd D.b x') h3
  let y' : Sp (TestRingInvertP c) ⟶ D.S := s ≫ pullback.fst D.b x'
  have hy' : y' ≫ D.b = x' := by
    have : y' ≫ D.b = s ≫ pullback.snd D.b x' ≫ x' := by
      rw [← pullback.condition]; simp only [y', Category.assoc]
    rw [this, ← Category.assoc, hs, Category.id_comp]
  have h4 : (y' ≫ D.j₀) ≫ D.c₀.c₂ = specInvertPrime c ≫ x.1 := by
    rw [Category.assoc, D.ov₀, ← Category.assoc, hy', hx']
  refine ⟨⟨extC D.c₀ c x.1 (y' ≫ D.j₀) h4, ?_⟩, Subtype.ext (integralExtension_comp_snd _ _ _ _ h4)⟩
  rw [← D.c₀.h₂, ← Category.assoc, integralExtension_comp_snd]
  exact x.2
def translationGraph (g : D.Δ) : D.S ⟶ pullback D.b D.b :=
  pullback.lift (𝟙 _) (D.t g) (by rw [Category.id_comp, D.t_over])
theorem translationGraph_fst (g : D.Δ) : translationGraph D g ≫ pullback.fst D.b D.b = 𝟙 _ := pullback.lift_fst _ _ _
theorem translationGraph_snd (g : D.Δ) : translationGraph D g ≫ pullback.snd D.b D.b = D.t g := pullback.lift_snd _ _ _
theorem isOpenImmersion_translationGraph (g : D.Δ) : IsOpenImmersion (translationGraph D g) := by
  have := D.fe.2
  exact OpenCoverOfSection.open_of_section _ (pullback.fst D.b D.b) (translationGraph_fst D g)
theorem exists_mem_range_translationGraph (hS : SP d f) (t : ↥(pullback D.b D.b)) : ∃ g, t ∈ Set.range (translationGraph D g) := by
  have h1 := locallyOfFiniteType_fK D hS
  have h2 := D.fe.1
  have h3 : IsOpen (⋃ g, Set.range (translationGraph D g)) := isOpen_iUnion fun g => by
    have := isOpenImmersion_translationGraph D g
    exact (translationGraph D g).isOpenEmbedding.isOpen_range
  have := OpenCoverOfSection.cover (pullback.fst D.b D.b ≫ D.b ≫ D.fK) _ h3 (fun q hq => ?_) t
  · simpa using this
  · have hb : (q ≫ pullback.fst D.b D.b) ≫ D.b = (q ≫ pullback.snd D.b D.b) ≫ D.b := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have ha : (q ≫ pullback.fst D.b D.b) ≫ D.b ≫ D.fK = spectrumMap₂ (algebraMap k Qb) := by
      rw [Category.assoc]; exact hq
    have ha' : (q ≫ pullback.snd D.b D.b) ≫ D.b ≫ D.fK = spectrumMap₂ (algebraMap k Qb) := by
      rw [← Category.assoc, ← hb, Category.assoc]; exact ha
    obtain ⟨g, hg⟩ := D.trans ⟨_, ha⟩ ⟨_, ha'⟩ hb
    have hq2 : q = (q ≫ pullback.fst D.b D.b) ≫ translationGraph D g := by
      apply pullback.hom_ext
      · rw [Category.assoc, translationGraph_fst, Category.comp_id]
      · rw [Category.assoc, translationGraph_snd]; exact hg
    obtain ⟨x⟩ : Nonempty (Sp Qb) := inferInstance
    refine ⟨x, Set.mem_iUnion.2 ⟨g, ⟨(q ≫ pullback.fst D.b D.b) x, ?_⟩⟩⟩
    conv_rhs => rw [hq2]
    simp only [Scheme.Hom.comp_apply]
end EichlerShimuraIwahori.FiniteTypeOpenCover
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain PerfectRingCohomology CC PerfectRingCohomology.EtaleSheafToFunctor
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IdempotentLiftingFibres
open EichlerShimuraIwahori.LocalisationInjectivity EichlerShimuraIwahori.PointLiftGroupAction EichlerShimuraIwahori.FiniteTypeOpenCover EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f) {j : Qb →+* PadicHodge.Qp p} (hj : PadicHodge.Ind j v.P) {d : ℕ}
theorem lift_idem (c : PerfectTestObject p) {n : ℕ} (e : Fin n → TestRingInvertP c) (he : CompleteOrthogonalIdempotents e) :
    ∃ ε : Fin n → c.A, CompleteOrthogonalIdempotents ε ∧ ∀ i, algebraMap c.A (TestRingInvertP c) (ε i) = e i := by
  have h := fun i => ((c.genA.loc (TestRingInvertP c)).2.2.2 (e i) (he.idem i)).exists
  choose ε h1 h2 using h
  refine ⟨ε, ⟨⟨h1, fun i i' hn => algebraMap_invertPrime_injective c ?_⟩, algebraMap_invertPrime_injective c ?_⟩, h2⟩
  · rw [map_mul, h2, h2, map_zero]; exact he.ortho hn
  · rw [map_sum, map_one, ← he.complete]; exact Finset.sum_congr rfl fun i _ => h2 i
theorem piecewise_orbit_of_eta_eq (hS : SP d f) (c : PerfectTestObject p) (y y' : (pt (Z.io v hj) D.c₀.g).obj c)
    (h : eta₀F v D hj c y = eta₀F v D hj c y') :
    HoldsOnIdempotentPieces c fun c' u => ∃ g, (pt (Z.io v hj) D.c₀.g).map u y' =
      translationPointMap v D hj g c' ((pt (Z.io v hj) D.c₀.g).map u y) := by
  have hc : y.1 ≫ D.c₀.c₂ = y'.1 ≫ D.c₀.c₂ := congrArg Subtype.val h
  let u₁ := genericPointLift v D hj c y
  let u₂ := genericPointLift v D hj c y'
  have h1 : u₁ ≫ D.b = u₂ ≫ D.b := by
    apply eq_of_comp_jX_eq D
    rw [Category.assoc, Category.assoc, ← D.ov₀, ← Category.assoc, ← Category.assoc, genericPointLift_comp_inclusion, genericPointLift_comp_inclusion,
      Category.assoc, Category.assoc, hc]
  let m : Sp (TestRingInvertP c) ⟶ pullback D.b D.b := pullback.lift u₁ u₂ h1
  have m1 : m ≫ pullback.fst D.b D.b = u₁ := pullback.lift_fst _ _ _
  have m2 : m ≫ pullback.snd D.b D.b = u₂ := pullback.lift_snd _ _ _
  have het : ∀ g, Etale (pullback.snd (translationGraph D g) m) := fun g => by
    have := isOpenImmersion_translationGraph D g
    infer_instance
  have hcov : ∀ q, ∃ g, ∃ t, pullback.snd (translationGraph D g) m t = q := fun q => by
    obtain ⟨g, s, hs⟩ := exists_mem_range_translationGraph D hS (m q)
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback s q hs
    exact ⟨g, z, hz⟩
  obtain ⟨n, e, kk, hce, hall⟩ := (c.splitP (TestRingInvertP c)).fam D.Δ (fun g => pullback (translationGraph D g) m)
    (fun g => pullback.snd (translationGraph D g) m) het hcov
  obtain ⟨ε, hε, hεe⟩ := lift_idem c e hce
  refine ⟨n, ε, hε, fun i c' u hu => ⟨kk i, ?_⟩⟩
  have hone : gP u (e i) = 1 := by
    rw [← hεe, awayTransitionMap_algebraMap, hu, map_one]
  obtain ⟨r, hr⟩ := hall i (.of (TestRingInvertP c')) (CommRingCat.ofHom (gP u)) (by
    change IsUnit (gP u (e i)); rw [hone]; exact isUnit_one)
  have hr' : r ≫ pullback.snd (translationGraph D (kk i)) m = spectrumMap₂ (gP u) := hr
  let z : Sp (TestRingInvertP c') ⟶ D.S := r ≫ pullback.fst (translationGraph D (kk i)) m
  have hz : z ≫ translationGraph D (kk i) = spectrumMap₂ (gP u) ≫ m := by
    simp only [z, Category.assoc]
    rw [pullback.condition, ← Category.assoc, hr']
  have z1 : z = spectrumMap₂ (gP u) ≫ u₁ := by
    have := congrArg (· ≫ pullback.fst D.b D.b) hz
    simpa only [Category.assoc, translationGraph_fst, m1, Category.comp_id] using this
  have z2 : z ≫ D.t (kk i) = spectrumMap₂ (gP u) ≫ u₂ := by
    have := congrArg (· ≫ pullback.snd D.b D.b) hz
    simpa only [Category.assoc, translationGraph_snd, m2] using this
  apply Subtype.ext
  apply correspondence_point_ext D.c₀ c'
  · rw [translationPointMap_comp_snd]
    change (spectrumMap₂ u.g ≫ y'.1) ≫ D.c₀.c₂ = (spectrumMap₂ u.g ≫ y.1) ≫ D.c₀.c₂
    rw [Category.assoc, Category.assoc, hc]
  · rw [specInvertPrime_comp_translationPointMap, genericPointLift_map, ← z1, ← Category.assoc, z2, Category.assoc, genericPointLift_comp_inclusion v D hj c y', ← Category.assoc,
      LocalisationInjectivity.specInvertPrime_naturality, Category.assoc]
    rfl
end EichlerShimuraIwahori.IdempotentLiftingFibres
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain PerfectRingCohomology CC PerfectRingCohomology.EtaleSheafToFunctor
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.PointNaturalMaps
open EichlerShimuraIwahori.LocalisationInjectivity EichlerShimuraIwahori.PointLiftGroupAction EichlerShimuraIwahori.FiniteTypeOpenCover EichlerShimuraIwahori.IdempotentLiftingFibres EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime] {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f) {j : Qb →+* PadicHodge.Qp p} (hj : PadicHodge.Ind j v.P)
def eta₀N : pt (Z.io v hj) D.c₀.g ⟶ pt (Z.io v hj) f where
  app c := TypeCat.ofHom (eta₀F v D hj c)
  naturality c c' u := by ext y; exact eta₀F_map v D hj u y
def correspondenceNatTrans (a : D.J) : pt (Z.io v hj) D.c₀.g ⟶ pt (Z.io v hj) f where
  app c := TypeCat.ofHom (correspondencePointMap v D hj a c)
  naturality c c' u := by ext y; exact correspondencePointMap_map v D hj a u y
def translationNatTrans (g : D.Δ) : pt (Z.io v hj) D.c₀.g ⟶ pt (Z.io v hj) D.c₀.g where
  app c := TypeCat.ofHom (translationPointMap v D hj g c)
  naturality c c' u := by ext y; exact translationPointMap_map v D hj g u y
theorem y_fst {Y : SmallScheme₃} {g : Y ⟶ Sp (LocalizedIntegers w)} (c : TestObjectOverScheme (Z.io v hj) g) :
    EtaleSheafToFunctor.y (Z.emb v hj) c ≫ pullback.fst _ _ = specInvertPrime c.1 ≫ c.2.1 := pullback.lift_fst _ _ _
theorem y_snd {Y : SmallScheme₃} {g : Y ⟶ Sp (LocalizedIntegers w)} (c : TestObjectOverScheme (Z.io v hj) g) :
    EtaleSheafToFunctor.y (Z.emb v hj) c ≫ pullback.snd _ _ = spectrumMap₂ ((oP c.1).comp (Z.emb v hj).j) :=
  pullback.lift_snd _ _ _
theorem lies₀ : Lies (Z.emb v hj) (eta₀N v D hj) (bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂) := by
  intro c
  apply pullback.hom_ext
  · have hb : bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ D.c₀.c₂ :=
      pullback.lift_fst _ _ _
    refine (y_fst v hj (g := f) (CategoryTheory.Functor.Elements.mk (obj := c.1) _)).trans ?_
    rw [Category.assoc, hb, ← Category.assoc, y_fst]
    exact (Category.assoc _ _ _).symm
  · have hb : bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 _ :=
      pullback.lift_snd _ _ _
    refine (y_snd v hj (g := f) (CategoryTheory.Functor.Elements.mk (obj := c.1) _)).trans ?_
    rw [Category.assoc, hb, Category.comp_id, y_snd]
theorem lies_correspondenceNatTrans (kp : bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ D.S) (a : D.J) (γ : bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ bc f (LocalizedIntegers.toQ w))
    (h1 : kp ≫ D.j₀ = pullback.fst _ _) (h2 : γ ≫ pullback.fst _ _ = kp ≫ D.j a ≫ (D.c a).c₁)
    (h3 : γ ≫ pullback.snd _ _ = pullback.snd _ _) : Lies (Z.emb v hj) (correspondenceNatTrans v D hj a) γ := by
  intro c
  have hk : EtaleSheafToFunctor.y (Z.emb v hj) c ≫ kp = genericPointLift v D hj c.1 c.2 := by
    apply genericPointLift_unique
    rw [Category.assoc, h1, y_fst]
  apply pullback.hom_ext
  · refine (y_fst v hj (g := f) (CategoryTheory.Functor.Elements.mk (obj := c.1) _)).trans ?_
    rw [Category.assoc, h2, ← Category.assoc, hk]
    change specInvertPrime c.1 ≫ correspondenceExtendedPoint v D hj a c.1 c.2 ≫ (D.c a).c₁ = _
    rw [← Category.assoc, correspondenceExtendedPoint, specInvertPrime_comp_integralExtension, Category.assoc]
  · refine (y_snd v hj (g := f) (CategoryTheory.Functor.Elements.mk (obj := c.1) _)).trans ?_
    rw [Category.assoc, h3, y_snd]
end EichlerShimuraIwahori.PointNaturalMaps
namespace EichlerShimuraIwahori
open EichlerShimuraIwahori.LocalisationInjectivity EichlerShimuraIwahori.PointLiftGroupAction EichlerShimuraIwahori.FiniteTypeOpenCover EichlerShimuraIwahori.IdempotentLiftingFibres EichlerShimuraIwahori.PointNaturalMaps
theorem geo : Geo := by
  intro p _ k _ w v X f d D hS hp j hj
  refine ⟨eta₀N v D hj, correspondenceNatTrans v D hj, translationNatTrans v D hj, ?_, ?_, ?_, ?_, lies₀ v D hj, ?_, ?_⟩
  · intro g g'
    ext c y
    exact translationPointMap_mul v D hj g g' c y
  · intro g
    ext c y
    exact Subtype.ext (translationPointMap_comp_snd v D hj g c y)
  · intro c x
    exact eta_surjective v D hj hS c x
  · intro c y y' h
    exact piecewise_orbit_of_eta_eq v D hj hS c y y' h
  · intro kp a γ h1 h2 h3
    exact lies_correspondenceNatTrans v D hj kp a γ h1 h2 h3
  · intro c y
    refine ⟨genericPointLift v D hj c y, ?_, fun a => ?_⟩
    · change specInvertPrime c ≫ y.1 ≫ D.c₀.c₂ = _
      rw [← D.ov₀, ← Category.assoc, ← Category.assoc, genericPointLift_comp_inclusion]
    · change specInvertPrime c ≫ correspondenceExtendedPoint v D hj a c y ≫ (D.c a).c₁ = _
      rw [← Category.assoc, correspondenceExtendedPoint, specInvertPrime_comp_integralExtension, Category.assoc]
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SubrepresentationTransfer
variable {l : ℕ} [Fact l.Prime] {V H : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup H] [Module ℚ_[l] H]
  {U : Submodule ℚ_[l] V} (Ψ : H ≃ₗ[ℚ_[l]] U)

def bLin : TensorProduct ℚ_[l] (Ql l) H →ₗ[Ql l] TensorProduct ℚ_[l] (Ql l) V :=
  (U.subtype ∘ₗ Ψ.toLinearMap).baseChange (Ql l)

theorem baseChangeMap_intertwines (f : Module.End ℚ_[l] V) (f' : Module.End ℚ_[l] H) (hf : ∀ x, f (Ψ x) = Ψ (f' x)) (x) :
    bLin Ψ (f'.baseChange (Ql l) x) = f.baseChange (Ql l) (bLin Ψ x) := by
  have e : (U.subtype ∘ₗ Ψ.toLinearMap) ∘ₗ f' = f ∘ₗ (U.subtype ∘ₗ Ψ.toLinearMap) := by
    ext y; simp [hf y]
  simp only [bLin]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

theorem exists_baseChangeMap_eq_of_mem_baseChange {a} (ha : a ∈ U.baseChange (Ql l)) : ∃ x, bLin Ψ x = a := by
  obtain ⟨y, hy⟩ := ha
  refine ⟨Ψ.symm.toLinearMap.baseChange (Ql l) y, ?_⟩
  rw [← hy]; simp only [bLin]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.comp_assoc]
  congr 2; ext z; simp

theorem subT_transfer (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] V) (σ : G → Module.End ℚ_[l] H)
    (hint : ∀ g ∈ Hs, ∀ x, ρ g (Ψ x) = Ψ (σ g x)) (E : ℕ) (h : ℕ → Module.End ℚ_[l] V)
    (h' : ℕ → Module.End ℚ_[l] H) (hh : ∀ e < E, ∀ x, h e (Ψ x) = Ψ (h' e x)) {n : ℕ}
    (r : Rep n (Ql l)) (Tm : ℕ → Matrix (Fin n) (Fin n) (Ql l)) :
    EichlerShimuraIwahori.IsSubquotientWithOperators Hs ρ U E h r Tm → EichlerShimuraIwahori.IsSubquotientWithOperators Hs σ ⊤ E h' r Tm := by
  rintro ⟨A, π, hA, hπ, hst, hT⟩
  refine ⟨A.comap (bLin Ψ), π ∘ₗ (bLin Ψ).restrict (fun x hx => hx), by rw [Submodule.baseChange_top]; exact le_top,
    ?_, ?_, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := hπ y
    obtain ⟨x, hx⟩ := exists_baseChangeMap_eq_of_mem_baseChange Ψ (hA a.2)
    refine ⟨⟨x, show bLin Ψ x ∈ A by rw [hx]; exact a.2⟩, ?_⟩
    simp only [LinearMap.comp_apply]; congr 1; exact Subtype.ext hx
  · intro g hg x
    obtain ⟨h', e'⟩ := hst g hg ⟨bLin Ψ x, x.2⟩
    refine ⟨show bLin Ψ _ ∈ A by rw [baseChangeMap_intertwines Ψ _ _ (hint g hg)]; exact h', ?_⟩
    show π ⟨bLin Ψ _, _⟩ = (r g).val *ᵥ (π ⟨bLin Ψ x, x.2⟩)
    rw [← e']; congr 1; exact Subtype.ext (baseChangeMap_intertwines Ψ _ _ (hint g hg) x)
  · intro e he x
    obtain ⟨h'', e'⟩ := hT e he ⟨bLin Ψ x, x.2⟩
    refine ⟨show bLin Ψ _ ∈ A by rw [baseChangeMap_intertwines Ψ _ _ (hh e he)]; exact h'', ?_⟩
    show π ⟨bLin Ψ _, _⟩ = Tm e *ᵥ (π ⟨bLin Ψ x, x.2⟩)
    rw [← e']; congr 1; exact Subtype.ext (baseChangeMap_intertwines Ψ _ _ (hh e he) x)
end EichlerShimuraIwahori.SubrepresentationTransfer
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SubrepresentationModel
open EichlerShimuraIwahori.SubrepresentationTransfer EichlerShimuraIwahori.DeepLevelPointSurjective EichlerShimuraIwahori.CorrespondencePointPermutation EichlerShimuraIwahori.HeckeOperatorGenericFibre
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {E : ℕ} {φ : ℕ → UnitarySimilitudeGroupType B C → ℤ} {hφ : ∀ e, HFn K (φ e)}
variable (M : Model T E₀ K ψ) (hK : T.sm K)
variable {l : ℕ} [Fact l.Prime] {W : Coh l} (hW : WeilCoh W) (K₀ : SmallLevel₂ T) {i : ℕ}

theorem subT_model (v : Over k w) {n : ℕ} (r : Rep n (Ql l)) (Tm : ℕ → Matrix (Fin n) (Fin n) (Ql l))
    (hs : EichlerShimuraIwahori.IsSubquotientWithOperators (loc k v.P) (rho hW (T := T) (W := W) (i := i)) (subgroupFixedVectors K (RR hW K₀)) E
      (fun e => hk K (RR hW K₀) (φ e)) r Tm) :
    EichlerShimuraIwahori.IsSubquotientWithOperators (loc k v.P) (W.gal M.f (LocalizedIntegers.toQ w) i) ⊤ E (HeckeOpGenericFibre M hK hW K₀ (hφ := hφ)) r Tm :=
  subT_transfer (Th hW K₀ (K := ⟨K, hK⟩) M) (loc k v.P) (rho hW) (W.gal M.f (LocalizedIntegers.toQ w) i)
    (fun g hg u => Th_gal hW K₀ (K := ⟨K, hK⟩) M (Subgroup.mem_inf.1 hg).2 u) E (fun e => hk K (RR hW K₀) (φ e))
    (HeckeOpGenericFibre M hK hW K₀ (hφ := hφ)) (fun e he u => (heckeAction_deepLevel_compat M hK hW K₀ (hφ := hφ) e u).symm) r Tm hs
end EichlerShimuraIwahori.SubrepresentationModel
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace ConjugatedEndomorphismMatrix

def conjugatedMatrix₂ {l N : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module (Ql l) V] {W : Submodule (Ql l) V}
    (Y : GL (Fin N) (Ql l)) (b : Module.Basis (Fin N) (Ql l) W) (f : Module.End (Ql l) W) :
    Matrix (Fin N) (Fin N) (Ql l) :=
  Y.val * LinearMap.toMatrix b b f * Y⁻¹.val

section tm
variable {l N : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module (Ql l) V] {W : Submodule (Ql l) V}
  (Y : GL (Fin N) (Ql l)) (b : Module.Basis (Fin N) (Ql l) W)

theorem conjugatedMatrix_mul (f f' : Module.End (Ql l) W) : conjugatedMatrix₂ Y b f * conjugatedMatrix₂ Y b f' = conjugatedMatrix₂ Y b (f * f') := by
  simp only [conjugatedMatrix₂, LinearMap.toMatrix_mul b]
  calc Y.val * LinearMap.toMatrix b b f * Y⁻¹.val * (Y.val * LinearMap.toMatrix b b f' * Y⁻¹.val)
      = Y.val * LinearMap.toMatrix b b f * (Y⁻¹.val * Y.val) * LinearMap.toMatrix b b f' * Y⁻¹.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, Matrix.mul_assoc (Y.val)]

theorem commute_tmat_of_comm {f f' : Module.End (Ql l) W} (h : f * f' = f' * f) : Commute (conjugatedMatrix₂ Y b f) (conjugatedMatrix₂ Y b f') := by
  change conjugatedMatrix₂ Y b f * conjugatedMatrix₂ Y b f' = conjugatedMatrix₂ Y b f' * conjugatedMatrix₂ Y b f
  rw [conjugatedMatrix_mul, conjugatedMatrix_mul, h]

theorem tmat_pow_eq (f : Module.End (Ql l) W) (m : ℕ) : conjugatedMatrix₂ Y b f ^ m = conjugatedMatrix₂ Y b (f ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, conjugatedMatrix₂, Module.End.one_eq_id, LinearMap.toMatrix_id, Matrix.mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  | succ m ih => rw [pow_succ, ih, conjugatedMatrix_mul, pow_succ]

theorem tmat_sub_scalar (f : Module.End (Ql l) W) (c : Ql l) :
    conjugatedMatrix₂ Y b f - Matrix.scalar (Fin N) c = conjugatedMatrix₂ Y b (f - c • 1) := by
  simp only [conjugatedMatrix₂, map_sub, map_smul, Module.End.one_eq_id, LinearMap.toMatrix_id, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

theorem isNilpotent_tmat_sub_scalar {f : Module.End (Ql l) W} {c : Ql l} {m : ℕ} (h : (f - c • 1) ^ m = 0) :
    IsNilpotent (conjugatedMatrix₂ Y b f - Matrix.scalar (Fin N) c) :=
  ⟨m, by rw [tmat_sub_scalar, tmat_pow_eq, h]; simp [conjugatedMatrix₂]⟩

theorem tmat_mulVec_equivFun (f : Module.End (Ql l) W) (x : W) :
    conjugatedMatrix₂ Y b f *ᵥ (Y.val *ᵥ b.equivFun x) = Y.val *ᵥ b.equivFun (f x) := by
  rw [conjugatedMatrix₂, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]
end tm
end ConjugatedEndomorphismMatrix
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace SubrepresentationCriterion
open ConjugatedEndomorphismMatrix
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem subT_of (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    {W : Submodule (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1)))} (b : Module.Basis (Fin N) (Ql l) W)
    (hW : ∀ g, ∀ x ∈ W, GaloisOnFixedVectors X K g x ∈ W) {H : Subgroup G} (hH : H ≤ Gal k) {Rw : Rep N (Ql l)}
    (hRw : ∀ g ∈ Gal k, (Rw g).val = LinearMap.toMatrix b b ((GaloisOnFixedVectors X K g).restrict (hW g)))
    {r₀ : Rep N (Ol l)} (Y : GL (Fin N) (Ql l)) (hY : ∀ g ∈ Gal k, gen r₀ g = Y * Rw g * Y⁻¹) (E : ℕ)
    (φ : ℕ → UnitarySimilitudeGroupType B C → ℤ) (hφ : ∀ e, HFn K (φ e))
    (hWh : ∀ e, ∀ x ∈ W, genV (Ql l) (X.R (N - 1)) ⟨φ e, hφ e⟩ x ∈ W) :
    IsSubquotientWithOperators H (X.ρ (N - 1)) (subgroupFixedVectors K (X.R (N - 1))) E (fun e => hk K (X.R (N - 1)) (φ e)) (gen r₀)
      (fun e => conjugatedMatrix₂ Y b ((genV (Ql l) (X.R (N - 1)) ⟨φ e, hφ e⟩).restrict (hWh e))) := by
  let j₀ := (subgroupFixedVectors K (X.R (N - 1))).subtype.baseChange (Ql l)
  have hj : Function.Injective j₀ := by
    have : (j₀ : _ → _) = (subgroupFixedVectors K (X.R (N - 1))).subtype.lTensor (Ql l) := LinearMap.baseChange_eq_ltensor _
    rw [this]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  let e := Submodule.equivMapOfInjective j₀ hj W
  let π : W.map j₀ →ₗ[Ql l] (Fin N → Ql l) :=
    (Matrix.toLin' Y.val) ∘ₗ b.equivFun.toLinearMap ∘ₗ e.symm.toLinearMap
  have hkey : ∀ g ∈ Gal k, ∀ w', (X.ρ (N - 1) g).baseChange (Ql l) (j₀ w') = j₀ (GaloisOnFixedVectors X K g w') := fun g hg w' => by
    rw [galoisOnFixedVectors_of_mem X K hg]
    have h1 : (X.ρ (N - 1) g) ∘ₗ (subgroupFixedVectors K (X.R (N - 1))).subtype =
        (subgroupFixedVectors K (X.R (N - 1))).subtype ∘ₗ galoisRestrictFixedVectors K (pack_cg X (N - 1) hg) := rfl
    have h2 := congrArg (LinearMap.baseChange (Ql l)) h1
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2
    exact LinearMap.congr_fun h2 w'
  have hkeyH : ∀ i, ∀ w', (hk K (X.R (N - 1)) (φ i)).baseChange (Ql l) (j₀ w') =
      j₀ (genV (Ql l) (X.R (N - 1)) ⟨φ i, hφ i⟩ w') := fun i w' => by
    have h1 : (hk K (X.R (N - 1)) (φ i)) ∘ₗ (subgroupFixedVectors K (X.R (N - 1))).subtype =
        (subgroupFixedVectors K (X.R (N - 1))).subtype ∘ₗ heckeOperatorOnFixedVectors (X.R (N - 1)) ⟨φ i, hφ i⟩ := rfl
    have h2 := congrArg (LinearMap.baseChange (Ql l)) h1
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2
    exact LinearMap.congr_fun h2 w'
  have hπ : ∀ w : W, π (e w) = Y.val *ᵥ b.equivFun w := fun w => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
  refine ⟨W.map j₀, π, Submodule.map_le_iff_le_comap.2 fun x _ => LinearMap.mem_range_self _ x, ?_, ?_, ?_⟩
  · intro t
    refine ⟨e (b.equivFun.symm (Y⁻¹.val *ᵥ t)), ?_⟩
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · intro g hg x
    have hgk := hH hg
    obtain ⟨w, rfl⟩ := e.surjective x
    have e1 : (X.ρ (N - 1) g).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) = j₀ (GaloisOnFixedVectors X K g w) :=
      hkey g hgk w
    have hm : (X.ρ (N - 1) g).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) ∈ W.map j₀ := by
      rw [e1]; exact ⟨_, hW g w w.2, rfl⟩
    refine ⟨hm, ?_⟩
    let w₂ : W := ⟨GaloisOnFixedVectors X K g w, hW g w w.2⟩
    have e2 : (⟨_, hm⟩ : W.map j₀) = e w₂ := Subtype.ext e1
    rw [e2]
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    have e3 : b.equivFun w₂ = (Rw g).val *ᵥ b.equivFun w := by
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, hRw g hgk]
      exact (LinearMap.toMatrix_mulVec_repr b b ((GaloisOnFixedVectors X K g).restrict (hW g)) w).symm
    have hconj : (gen r₀ g).val * Y.val = Y.val * (Rw g).val := by
      have h : gen r₀ g * Y = Y * Rw g := by rw [hY g hgk, inv_mul_cancel_right]
      exact congrArg Units.val h
    rw [e3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
  · intro i _ x
    obtain ⟨w, rfl⟩ := e.surjective x
    have e1 : (hk K (X.R (N - 1)) (φ i)).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) =
        j₀ (genV (Ql l) (X.R (N - 1)) ⟨φ i, hφ i⟩ w) := hkeyH i w
    have hm : (hk K (X.R (N - 1)) (φ i)).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) ∈ W.map j₀ := by
      rw [e1]; exact ⟨_, hWh i w w.2, rfl⟩
    refine ⟨hm, ?_⟩
    let w₂ : W := ⟨genV (Ql l) (X.R (N - 1)) ⟨φ i, hφ i⟩ w, hWh i w w.2⟩
    have e2 : (⟨_, hm⟩ : W.map j₀) = e w₂ := Subtype.ext e1
    rw [e2]
    exact (hπ w₂).trans ((tmat_mulVec_equivFun Y b ((genV (Ql l) (X.R (N - 1)) ⟨φ i, hφ i⟩).restrict (hWh i)) w).symm.trans
      (congrArg (conjugatedMatrix₂ Y b ((genV (Ql l) (X.R (N - 1)) ⟨φ i, hφ i⟩).restrict (hWh i)) *ᵥ ·) (hπ w).symm))
end SubrepresentationCriterion
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace RestrictionCommutation
section abs
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

theorem range_st {E G : Module.End L V} (hG : G * E = E * G) : ∀ x ∈ LinearMap.range E, G x ∈ LinearMap.range E := by
  rintro _ ⟨t, rfl⟩
  exact ⟨G t, by rw [← Module.End.mul_apply, ← hG, Module.End.mul_apply]⟩

theorem restrict_comm {G G' : Module.End L V} {W : Submodule L V} (hW : ∀ x ∈ W, G x ∈ W)
    (hW' : ∀ x ∈ W, G' x ∈ W) (h : G * G' = G' * G) : G.restrict hW * G'.restrict hW' = G'.restrict hW' * G.restrict hW :=
  LinearMap.ext fun x => Subtype.ext (by
    simp only [Module.End.mul_apply, LinearMap.coe_restrict_apply]
    rw [← Module.End.mul_apply, h, Module.End.mul_apply])

theorem restrict_pow_coe {A : Module.End L V} {W : Submodule L V} (hA : ∀ x ∈ W, A x ∈ W) (m : ℕ) (x : W) :
    (((A.restrict hA) ^ m) x : V) = (A ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ', Module.End.mul_apply]

theorem nil_restrict {E G : Module.End L V} (hE : E * E = E) (hG : G * E = E * G) {lam : L} {m : ℕ}
    (h : (E * G * E - lam • E) ^ m = 0) : ((G.restrict (range_st hG)) - lam • 1) ^ m = 0 := by
  have hid : ∀ x ∈ LinearMap.range E, E x = x := by
    rintro _ ⟨t, rfl⟩; rw [← Module.End.mul_apply, hE]
  have hA : ∀ x ∈ LinearMap.range E, (E * G * E - lam • E) x ∈ LinearMap.range E := fun x _ =>
    ⟨G (E x) - lam • x, by simp [Module.End.mul_apply, map_sub, map_smul]⟩
  have e : G.restrict (range_st hG) - lam • 1 = (E * G * E - lam • E).restrict hA :=
    LinearMap.ext fun x => Subtype.ext (by
      change G x - lam • (x : V) = E (G (E x)) - lam • E x
      rw [hid _ x.2, hid _ (range_st hG _ x.2)])
  rw [e]
  exact LinearMap.ext fun x => Subtype.ext (by rw [restrict_pow_coe, h]; rfl)
end abs

section pack
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem genV_comm_of_hecke_comm {K : Subgroup (UnitarySimilitudeGroupType B C)} {F V₀ : Type} [Field F] [Algebra F (Ql l)] [AddCommGroup V₀] [Module F V₀]
    {R₀ : UnitarySimilitudeGroupType B C →* Module.End F V₀} {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ)
    (hc : ∀ φ', HFn K φ' → ∀ x ∈ subgroupFixedVectors K R₀, hk K R₀ φ (hk K R₀ φ' x) = hk K R₀ φ' (hk K R₀ φ x)) (g : LevelHeckeFunctions K) :
    genV (Ql l) R₀ ⟨φ, hφ⟩ * genV (Ql l) R₀ g = genV (Ql l) R₀ g * genV (Ql l) R₀ ⟨φ, hφ⟩ := by
  have : heckeOperatorOnFixedVectors R₀ ⟨φ, hφ⟩ ∘ₗ heckeOperatorOnFixedVectors R₀ g = heckeOperatorOnFixedVectors R₀ g ∘ₗ heckeOperatorOnFixedVectors R₀ ⟨φ, hφ⟩ :=
    LinearMap.ext fun y => Subtype.ext (hc g.1 g.2 y.1 y.2)
  have h2 := congrArg (LinearMap.baseChange (Ql l)) this
  rwa [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2

theorem ev_comm {K : Subgroup (UnitarySimilitudeGroupType B C)} {F V₀ : Type} [Field F] [Algebra F (Ql l)] [AddCommGroup V₀] [Module F V₀]
    {R₀ : UnitarySimilitudeGroupType B C →* Module.End F V₀} {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ)
    (hc : ∀ φ', HFn K φ' → ∀ x ∈ subgroupFixedVectors K R₀, hk K R₀ φ (hk K R₀ φ' x) = hk K R₀ φ' (hk K R₀ φ x))
    (f : LevelHeckeFunctions K →₀ Ql l) (sw : LevelHeckeFunctions K → LevelHeckeFunctions K) :
    genV (Ql l) R₀ ⟨φ, hφ⟩ * EVf R₀ f sw = EVf R₀ f sw * genV (Ql l) R₀ ⟨φ, hφ⟩ := by
  rw [EVf, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, genV_comm_of_hecke_comm hφ hc]

theorem heckeOperator_comm_galoisAction (X : Pack T E₀ l) {K : Subgroup (UnitarySimilitudeGroupType B C)} (g : LevelHeckeFunctions K) (γ : G) :
    genV (Ql l) (X.R (N - 1)) g * GaloisOnFixedVectors X K γ = GaloisOnFixedVectors X K γ * genV (Ql l) (X.R (N - 1)) g := by
  by_cases h : γ ∈ Gal k
  · rw [galoisOnFixedVectors_of_mem X K h]; exact gen_gal_comm _ _
  · rw [GaloisOnFixedVectors, dif_neg h, mul_one, one_mul]
end pack
end RestrictionCommutation
end EichlerShimuraIwahori
end
end
