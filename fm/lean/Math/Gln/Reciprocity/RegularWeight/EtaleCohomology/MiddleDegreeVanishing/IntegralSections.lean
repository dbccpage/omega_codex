import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.GlobalSectionsCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.AffineKummerCovers
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Gln.Reciprocity.RegularWeight.Schemes.SmoothSchemes.EtaleChart
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IntegralSectionWeights
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem g_mono (A : IntegralModel₂ O K) : Mono A.g := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
  infer_instance

omit [Trait O K] in
theorem gen_g {A : IntegralModel₂ O K} (c : A.Pt) : c.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ c.1 :=
  A.sq.lift_fst _ _ _

theorem gen_map {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (c : γ.C.Pt) : c.gen ≫ γ.d₂ = (c.map γ.c₂ γ.o₂).gen := by
  have := g_mono A
  rw [← cancel_mono A.g, Category.assoc, γ.w₂, ← Category.assoc, gen_g, gen_g]
  show _ = specMapOfRingHom₂ (algebraMap O K) ≫ c.1 ≫ γ.c₂
  rw [Category.assoc]

theorem fin_over {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (y : A.Pt)
    (hfin : {z : Sp K ⟶ γ.C.G | z ≫ γ.d₂ = y.gen}.Finite) (hinj : Function.Injective (Pt.gen : γ.C.Pt → _)) :
    {c : γ.C.Pt | c.map γ.c₂ γ.o₂ = y}.Finite :=
  (hfin.preimage hinj.injOn).subset fun c hc => by
    have hc' : c.map γ.c₂ γ.o₂ = y := hc
    show c.gen ≫ γ.d₂ = y.gen
    rw [gen_map, hc']

theorem inner_eq {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (c : γ.C.Pt) (t : Sp K ⟶ γ.C.M)
    (ht : t = specMapOfRingHom₂ (algebraMap O K) ≫ c.1) :
    (∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ zz : Sp K ⟶ γ.C.G, e ≫ γ.e = zz ∧ zz ≫ γ.C.g = t},
      γ.w (e.1 (closedPoint K))) = γ.wt c := by
  have := g_mono γ.C
  have hiff : ∀ e : Sp K ⟶ γ.E, e ≫ γ.e = c.gen ↔ ∃ zz : Sp K ⟶ γ.C.G, e ≫ γ.e = zz ∧ zz ≫ γ.C.g = t :=
    fun e => ⟨fun h => ⟨_, h, by rw [gen_g, ht]⟩, fun ⟨zz, h1, h2⟩ => by
      rw [h1, ← cancel_mono γ.C.g, h2, gen_g, ht]⟩
  unfold WeightedCorrespondence.wt
  exact (finsum_comp_equiv (Equiv.subtypeEquivRight hiff)
    (f := fun e : {e : Sp K ⟶ γ.E // ∃ zz : Sp K ⟶ γ.C.G, e ≫ γ.e = zz ∧ zz ≫ γ.C.g = t} =>
      γ.w (e.1 (closedPoint K)))).symm

omit [Trait O K] in
theorem open_top (V : (Sp O).Opens) [IsLocalRing O] (hV : closedPoint O ∈ V) : V = ⊤ :=
  eq_top_iff.2 fun x _ => (IsLocalRing.specializes_closedPoint x).mem_open V.2 hV

end IntegralSectionWeights

open IntegralModel₂ in
theorem wtMatch_holds (Λ : Type) [CommRing Λ] : GenericWeightMatching.WtMatch Λ := by
  intro O K _ _ _ _ A' A γ Γ y hfin hinj Z Γz gZ f hZ gΓ jz hΓ a h
  have hf : ∀ z : Sp O ⟶ Γz, z ≫ jz ≫ f = 𝟙 _ → (z ≫ jz ≫ gZ) ≫ γ.C.f = 𝟙 _ := fun z hz => by
    rw [← γ.o₂]
    simp only [Category.assoc]
    rw [reassoc_of% hZ.w, y.2, Category.comp_id]
    exact hz
  let φ : {z : Sp O ⟶ Γz // z ≫ jz ≫ f = 𝟙 _ ∧ specMapOfRingHom₂ (residue O) ≫ z = a} →
      {c : γ.C.Pt // c.map γ.c₂ γ.o₂ = y ∧ c.red = γ.qt Γ (a ≫ gΓ) h} := fun z =>
    ⟨⟨z.1 ≫ jz ≫ gZ, hf z.1 z.2.1⟩, Subtype.ext (by
      show (z.1 ≫ jz ≫ gZ) ≫ γ.c₂ = y.1
      simp only [Category.assoc]
      rw [hZ.w, reassoc_of% z.2.1]), Subtype.ext (by
      show specMapOfRingHom₂ (residue O) ≫ z.1 ≫ jz ≫ gZ = (a ≫ gΓ) ≫ Γ.ι
      rw [← hΓ.w, reassoc_of% z.2.2, Category.assoc])⟩
  have hinjφ : Function.Injective φ := by
    intro z z' hzz
    have h1 : z.1 ≫ jz ≫ gZ = z'.1 ≫ jz ≫ gZ := congrArg (fun c => c.1.1) hzz
    have h2 : z.1 ≫ jz = z'.1 ≫ jz := hZ.hom_ext (by simpa only [Category.assoc] using h1)
      (by rw [Category.assoc, Category.assoc, z.2.1, z'.2.1])
    have h3 : z.1 ≫ gΓ = z'.1 ≫ gΓ := by
      rw [← cancel_mono Γ.ι, Category.assoc, Category.assoc, hΓ.w, reassoc_of% h2]
    exact Subtype.ext (hΓ.hom_ext h3 h2)
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc1, hc2⟩
    have hc1' : c.1 ≫ γ.c₂ = y.1 := congrArg Subtype.val hc1
    have hc2' : specMapOfRingHom₂ (residue O) ≫ c.1 = (a ≫ gΓ) ≫ Γ.ι := congrArg Subtype.val hc2
    have hcl : (specMapOfRingHom₂ (residue O)) (closedPoint (ResidueField O)) = closedPoint O :=
      IsLocalRing.comap_closedPoint (residue O)
    have hV : c.1 ⁻¹ᵁ Γ = ⊤ := IntegralSectionWeights.open_top _ (by
      show c.1 (closedPoint O) ∈ Γ
      have e1 : c.1 (closedPoint O) = ((a ≫ gΓ) ≫ Γ.ι) (closedPoint (ResidueField O)) := by
        rw [← hcl, ← hc2']; rfl
      rw [e1]
      exact (Set.ext_iff.1 (Scheme.Opens.range_ι Γ) _).1 ⟨(a ≫ gΓ) (closedPoint (ResidueField O)), rfl⟩)
    have hr : Set.range c.1 ⊆ Set.range Γ.ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      have : p ∈ c.1 ⁻¹ᵁ Γ := hV ▸ trivial
      exact this
    let c' := IsOpenImmersion.lift Γ.ι c.1 hr
    have hc' : c' ≫ Γ.ι = c.1 := IsOpenImmersion.lift_fac _ _ _
    let zZ := hZ.lift c.1 (𝟙 _) (by rw [hc1', Category.id_comp])
    have hzZ1 : zZ ≫ gZ = c.1 := hZ.lift_fst _ _ _
    have hzZ2 : zZ ≫ f = 𝟙 _ := hZ.lift_snd _ _ _
    let zΓ := hΓ.lift c' zZ (by rw [hc', hzZ1])
    have hzΓ1 : zΓ ≫ gΓ = c' := hΓ.lift_fst _ _ _
    have hzΓ2 : zΓ ≫ jz = zZ := hΓ.lift_snd _ _ _
    have haf : a ≫ jz ≫ f = specMapOfRingHom₂ (residue O) := by
      rw [← h, ← Category.comp_id (a ≫ jz ≫ f), ← y.2, ← γ.o₂]
      simp only [Category.assoc]
      rw [← reassoc_of% hZ.w, ← reassoc_of% hΓ.w]
    have ha : specMapOfRingHom₂ (residue O) ≫ zΓ = a := by
      refine hΓ.hom_ext ?_ (hZ.hom_ext ?_ ?_)
      · rw [← cancel_mono Γ.ι]
        simp only [Category.assoc]
        rw [reassoc_of% hzΓ1, hc', hc2', Category.assoc]
      · simp only [Category.assoc]
        rw [reassoc_of% hzΓ2, hzZ1, ← hΓ.w, hc2', Category.assoc]
      · simp only [Category.assoc]
        rw [reassoc_of% hzΓ2, hzZ2, Category.comp_id, haf]
    refine ⟨⟨zΓ, by rw [reassoc_of% hzΓ2, hzZ2], ha⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show zΓ ≫ jz ≫ gZ = c.1
    rw [reassoc_of% hzΓ2, hzZ1]
  have : Finite {c : γ.C.Pt // c.map γ.c₂ γ.o₂ = y ∧ c.red = γ.qt Γ (a ≫ gΓ) h} :=
    Set.Finite.to_subtype (s := {c : γ.C.Pt | c.map γ.c₂ γ.o₂ = y ∧ c.red = γ.qt Γ (a ≫ gΓ) h})
      ((IntegralSectionWeights.fin_over γ y hfin hinj).subset fun c hc => hc.1)
  let eqv := Equiv.ofBijective φ ⟨hinjφ, hsurj⟩
  have hc := map_finsum (Int.castRingHom Λ)
    (f := fun c : {c : γ.C.Pt // c.map γ.c₂ γ.o₂ = y ∧ c.red = γ.qt Γ (a ≫ gΓ) h} => γ.wt c.1) (Set.toFinite _)
  simp only [eq_intCast] at hc
  rw [hc, ← finsum_comp_equiv eqv]
  refine finsum_congr fun z => ?_
  congr 1
  refine IntegralSectionWeights.inner_eq γ (φ z).1 _ ?_
  show _ = specMapOfRingHom₂ (algebraMap O K) ≫ z.1 ≫ jz ≫ gZ
  simp only [Category.assoc]
  rw [hΓ.w]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DivisorClassRestriction
variable {Λ : Type} [CommRing Λ]
theorem comp_mv {W X X' Y : SmallScheme₂} {f : W ⟶ X} {g : X ⟶ Y} {f' : W ⟶ X'} {g' : X' ⟶ Y} {n m n' m' k k' : ℤ}
    {K : D Λ W} {L : D Λ X} {M : D Λ Y} {L' : D Λ X'} (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (φ' : DerivedArrowOver f' n' K L')
    (ψ' : DerivedArrowOver g' m' L' M) {fg fg' : W ⟶ Y} (e : fg = fg') (ek : k = k') (h : f ≫ g = fg) (hk : n + m = k)
    (h' : f' ≫ g' = fg) (hk' : n' + m' = k') (hh : φ.comp ψ fg k h hk = φ'.comp ψ' fg k h' (hk'.trans ek.symm)) :
    φ.comp ψ fg' k' (h.trans e) (hk.trans ek) = φ'.comp ψ' fg' k' (h'.trans e) hk' := by
  subst e ek; exact hh
theorem fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]; rfl

theorem preimage_sectionZeroSet {X Y : SmallScheme₂} (a : X ⟶ Y) (t : Γ(Y, ⊤)) : a ⁻¹' SectionZeroSet t = SectionZeroSet (fn a t) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, fn]
  show _ ↔ x ∉ X.basicOpen ((a.app ⊤) t)
  rw [← Scheme.preimage_basicOpen]
  rfl
theorem restriction_sectionZeroSet_compatibility {N : ℕ} [Tor Λ N] {G X' V' Γ : SmallScheme₂} (p₁ : G ⟶ X') (j' : V' ⟶ X') [IsOpenImmersion j']
    (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q₁ : Γ ⟶ V') (hq : jΓ ≫ p₁ = q₁ ≫ j') (t' ζV : Γ(V', ⊤)) (hζV : Prim N ζV)
    {ζΓ : Γ(Γ, ⊤)} (hζΓ : Prim N ζΓ) (eζ : ζΓ = fn q₁ ζV)
    {JG QG : D Λ G} {QΓ : D Λ Γ} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) (heG : eG.IsExt0) (eQ : DerivedArrowOver jΓ 0 QΓ QG)
    (heQ : eQ.IsExt0) (ρΓ : DerivedArrowOver (𝟙 Γ) 0 QΓ (done Λ Γ)) (hρΓ : IsRes (SectionZeroSet (fn q₁ t')) ρΓ) (θG : DerivedArrowOver (𝟙 G) 2 JG QG)
    (hθG : (kummerGysinArrow N hζΓ (fn q₁ t') hρΓ).comp eQ jΓ 2 = eG.comp θG jΓ 2)
    (ρG : DerivedArrowOver (𝟙 G) 0 QG JG) (hρG : IsRes (p₁ ⁻¹' (j' '' SectionZeroSet t')) ρG) (wG : eQ.comp ρG jΓ 0 = ρΓ.comp eG jΓ 0)
    {P' L₃ : D Λ X'} (φ' : DerivedArrowOver p₁ 0 JG P') (hφ' : φ'.IsPush) (φ₃ : DerivedArrowOver p₁ 0 QG L₃) (r : DerivedArrowOver (𝟙 X') 0 L₃ P')
    (hr : ρG.comp φ' p₁ 0 = φ₃.comp r p₁ 0) (θ' : DerivedArrowOver (𝟙 X') 2 P' L₃) (hθ' : φ'.comp θ' p₁ 2 = θG.comp φ₃ p₁ 2)
    (ρK : DerivedArrowOver (𝟙 V') 0 ((derivedEtalePullback Λ j').obj L₃) ((derivedEtalePullback Λ j').obj P')) (hρK : IsRes (SectionZeroSet t') ρK)
    (wK : ρK.comp (DerivedArrowOver.cartesianArrow j' P') j' 0 = (DerivedArrowOver.cartesianArrow j' L₃).comp r j' 0) :
    (DerivedArrowOver.cartesianArrow j' P').comp θ' j' 2 = (kummerGysinArrow N hζV t' hρK).comp (DerivedArrowOver.cartesianArrow j' L₃) j' 2 := by
  have sq : IsPullback (pullback.fst p₁ j') (pullback.snd p₁ j') p₁ j' := IsPullback.of_hasPullback p₁ j'
  set gV := pullback.fst p₁ j'
  set pV := pullback.snd p₁ j'
  have hw : gV ≫ p₁ = pV ≫ j' := sq.w
  set jΓV : Γ ⟶ pullback p₁ j' := pullback.lift jΓ q₁ hq
  have h₁ : jΓV ≫ gV = jΓ := pullback.lift_fst _ _ _
  have h₂ : jΓV ≫ pV = q₁ := pullback.lift_snd _ _ _
  have : IsOpenImmersion (jΓV ≫ gV) := by rw [h₁]; infer_instance
  have : IsOpenImmersion jΓV := IsOpenImmersion.of_comp jΓV gV
  have sqid : IsPullback jΓV (𝟙 Γ) (𝟙 _) jΓV := IsPullback.of_vert_isIso ⟨by simp⟩
  have sqΓ : IsPullback jΓV (𝟙 Γ) gV jΓ := by
    have := sqid.paste_horiz (IsKernelPair.id_of_mono gV)
    simpa [h₁] using this
  have hcZ := DerivedArrowOver.cart_isCartesianOfDegree j' L₃
  have hc := DerivedArrowOver.cart_isCartesianOfDegree j' P'
  obtain ⟨cG, hcG⟩ : ∃ c : DerivedArrowOver gV 0 ((derivedEtalePullback Λ gV).obj JG) JG, c.IsCartesianOfDegree := ⟨_, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩
  obtain ⟨cQG, hcQG⟩ : ∃ c : DerivedArrowOver gV 0 ((derivedEtalePullback Λ gV).obj QG) QG, c.IsCartesianOfDegree := ⟨_, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩
  have hbd : Bdd JG := heG.bdd_c3 (bounded_single₂ _)
  obtain ⟨φV, hBC⟩ := exists_isBC sq φ' cG (DerivedArrowOver.cartesianArrow j' P') hcG hc
  have hφV : φV.IsPush := baseChangeAlong_etale p₁ j' φV φ' cG _ hBC hbd hφ'
  obtain ⟨ψ', hψ'⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcZ pV (gV ≫ p₁) hw.symm 0 0 (by norm_num) _).2 (cQG.comp φ₃ (gV ≫ p₁) 0)
  obtain ⟨ρGV, hρGVd⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcG (𝟙 _) gV (Category.id_comp _) 0 0 (by norm_num) _).2 (cQG.comp ρG gV 0)
  dsimp only at hψ' hρGVd
  have hset : gV ⁻¹' (p₁ ⁻¹' (j' '' SectionZeroSet t')) = SectionZeroSet (fn pV t') := by
    rw [← preimage_sectionZeroSet, ← Set.preimage_comp]
    ext x
    have e1 : p₁ (gV x) = j' (pV x) := by
      have := congrArg (fun h => h.base x) hw
      simpa using this
    simp only [Set.mem_preimage, Function.comp_apply, e1]
    exact (j'.isOpenEmbedding.injective).mem_set_image
  have hρGV : IsRes (SectionZeroSet (fn pV t')) ρGV := hset ▸ IsRes.isRes_preimage_of_isCartesianOfDegree cG hρG hcG hcQG hρGVd.symm
  obtain ⟨eGV, heGVd⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcG jΓV jΓ h₁ 0 0 (by norm_num) _).2 eG
  obtain ⟨eQV, heQVd⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcQG jΓV jΓ h₁ 0 0 (by norm_num) _).2 eQ
  dsimp only at heGVd heQVd
  have heGVc : eGV.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp h₁ (by norm_num) (heGVd ▸ heG.1) hcG
  have heQV : eQV.IsExt0 := ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp h₁ (by norm_num) (heQVd ▸ heQ.1) hcQG, vanOn_derivedEtalePullback sqΓ heQ.2⟩
  have wΓ : eQV.comp ρGV jΓV 0 = ρΓ.comp eGV jΓV 0 := by
    apply (DerivedArrowOver.IsCartesianOfDegree.bij hcG jΓV jΓ h₁ 0 0 (by norm_num) _).1
    dsimp only
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) eQV ρGV cG (Category.comp_id _) (Category.id_comp _) h₁ (by norm_num) (by norm_num) (by norm_num),
      hρGVd, ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) eQV cQG ρG h₁ (Category.comp_id _) (Category.comp_id _) (by norm_num) (by norm_num)
        (by norm_num), heQVd, wG, ← heGVd,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) ρΓ eGV cG (Category.id_comp _) h₁ h₁ (by norm_num) (by norm_num) (by norm_num)]
  have hζGV : Prim N (fn pV ζV) := hζV.fn pV
  obtain ⟨θGV, hθGVd⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcQG (𝟙 _) gV (Category.id_comp _) 2 2 (by norm_num) _).2 (cG.comp θG gV 2)
  dsimp only at hθGVd
  have eb := bet_naturality hζGV eGV eQV wΓ hζΓ (by rw [eζ, ← h₂, fn_comp]) (by rw [← h₂, fn_comp]) hρΓ hρGV
  have hθβ : θGV = kummerGysinArrow N hζGV (fn pV t') hρGV := by
    obtain ⟨a, -, ha⟩ := heQV.bij sqid eGV heGVc 2 (kummerGysinArrow N hζΓ (fn q₁ t') hρΓ)
    have hθ1 : eGV.comp θGV jΓV 2 = (kummerGysinArrow N hζΓ (fn q₁ t') hρΓ).comp eQV jΓV 2 := by
      apply (DerivedArrowOver.IsCartesianOfDegree.bij hcQG jΓV jΓ h₁ 2 2 (by norm_num) _).1
      dsimp only
      rw [DerivedArrowOver.comp_assoc (a := 2) (b := 2) (c := 2) eGV θGV cQG (Category.comp_id _) (Category.id_comp _) h₁
          (by norm_num) (by norm_num) (by norm_num), hθGVd,
        ← DerivedArrowOver.comp_assoc (a := 0) (b := 2) (c := 2) eGV cG θG h₁ (Category.comp_id _) (Category.comp_id _)
          (by norm_num) (by norm_num) (by norm_num), heGVd, ← hθG, ← heQVd,
        DerivedArrowOver.comp_assoc (a := 2) (b := 0) (c := 2) _ eQV cQG (Category.id_comp _) h₁ h₁
          (by norm_num) (by norm_num) (by norm_num)]
    rw [ha θGV (comp_mv _ _ _ _ (Category.comp_id _).symm rfl _ _ _ _ hθ1),
      ha _ (comp_mv _ _ _ _ (Category.comp_id _).symm (by norm_num) _ _ _ _ eb.symm)]
  have hBw := hBC.w
  have wψ : ψ'.comp ρK pV 0 = ρGV.comp φV pV 0 := by
    apply (DerivedArrowOver.IsCartesianOfDegree.bij hc pV (gV ≫ p₁) hw.symm 0 0 (by norm_num) _).1
    dsimp only
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) ψ' ρK _ (Category.comp_id _) (Category.id_comp _) hw.symm
        (by norm_num) (by norm_num) (by norm_num), wK,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) ψ' _ r hw.symm (Category.comp_id _) (Category.comp_id _)
        (by norm_num) (by norm_num) (by norm_num), hψ',
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) cQG φ₃ r rfl (Category.comp_id _) (Category.comp_id _)
        (by norm_num) (by norm_num) (by norm_num), ← hr,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) cQG ρG φ' (Category.comp_id _) (Category.id_comp _) rfl
        (by norm_num) (by norm_num) (by norm_num), ← hρGVd,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) ρGV cG φ' (Category.id_comp _) rfl rfl
        (by norm_num) (by norm_num) (by norm_num), ← hBw,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) ρGV φV _ (Category.id_comp _) hw.symm hw.symm
        (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨θ'V, hθ'V⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcZ (𝟙 V') j' (Category.id_comp _) 2 2 (by norm_num) _).2
    ((DerivedArrowOver.cartesianArrow j' P').comp θ' j' 2)
  dsimp only at hθ'V
  have hA : φV.comp θ'V pV 2 = θGV.comp ψ' pV 2 := by
    apply (DerivedArrowOver.IsCartesianOfDegree.bij hcZ pV (gV ≫ p₁) hw.symm 2 2 (by norm_num) _).1
    dsimp only
    rw [DerivedArrowOver.comp_assoc (a := 2) (b := 2) (c := 2) φV θ'V _ (Category.comp_id _) (Category.id_comp _) hw.symm
        (by norm_num) (by norm_num) (by norm_num), hθ'V,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 2) (c := 2) φV _ θ' hw.symm (Category.comp_id _) (Category.comp_id _)
        (by norm_num) (by norm_num) (by norm_num), hBw,
      DerivedArrowOver.comp_assoc (a := 0) (b := 2) (c := 2) cG φ' θ' rfl (Category.comp_id _) (Category.comp_id _)
        (by norm_num) (by norm_num) (by norm_num), hθ',
      ← DerivedArrowOver.comp_assoc (a := 2) (b := 2) (c := 2) cG θG φ₃ (Category.comp_id _) (Category.id_comp _) rfl
        (by norm_num) (by norm_num) (by norm_num), ← hθGVd,
      DerivedArrowOver.comp_assoc (a := 2) (b := 0) (c := 2) θGV cQG φ₃ (Category.id_comp _) rfl rfl
        (by norm_num) (by norm_num) (by norm_num), ← hψ',
      ← DerivedArrowOver.comp_assoc (a := 2) (b := 0) (c := 2) θGV ψ' _ (Category.id_comp _) hw.symm hw.symm
        (by norm_num) (by norm_num) (by norm_num)]
  have hB := bet_naturality hζV φV ψ' wψ hζGV rfl rfl hρGV hρK
  have hθ'β : θ'V = kummerGysinArrow N hζV t' hρK := by
    apply (DerivedArrowOver.IsPush.bij hφV (𝟙 V') pV (Category.comp_id _) 2 2 (by norm_num) _).1
    dsimp only
    rw [hA, hθβ]
    exact comp_mv _ _ _ _ rfl (by norm_num) _ _ _ _ hB
  rw [← hθ'V, hθ'β]
end DivisorClassRestriction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompactificationRestrictionPush
variable {Λ : Type} [CommRing Λ]
theorem lift_pt {U X : SmallScheme₂} (i : U ⟶ X) [IsOpenImmersion i] (x : GPt X) (hx : x.pt ∈ Set.range i) :
    ∃ y : Sp x.Ω ⟶ U, y ≫ i = x.x := by
  refine ⟨IsOpenImmersion.lift i x.x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨z, rfl⟩
  have : z = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
  subst this
  exact hx
theorem exists_restriction_extensionByZero {G X' V' Γ : SmallScheme₂} (p₁ : G ⟶ X') (j' : V' ⟶ X') [IsOpenImmersion j'] (jΓ : Γ ⟶ G)
    [IsOpenImmersion jΓ] (q₁ : Γ ⟶ V') (hq : jΓ ≫ p₁ = q₁ ≫ j') (t' : Γ(V', ⊤)) {JG QG : D Λ G} {QΓ : D Λ Γ}
    (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) (heG : eG.IsExt0) (eQ : DerivedArrowOver jΓ 0 QΓ QG) (heQ : eQ.IsExt0)
    (ρΓ : DerivedArrowOver (𝟙 Γ) 0 QΓ (done Λ Γ)) (hρΓ : IsRes (SectionZeroSet (fn q₁ t')) ρΓ) :
    ∃ ρG : DerivedArrowOver (𝟙 G) 0 QG JG, eQ.comp ρG jΓ 0 = ρΓ.comp eG jΓ 0 ∧ IsRes (p₁ ⁻¹' (j' '' SectionZeroSet t')) ρG := by
  have sqid : IsPullback jΓ (𝟙 Γ) (𝟙 G) jΓ := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, ha, -⟩ := heG.bij sqid eQ heQ.1 0 ρΓ
  have ha' : eQ.comp a jΓ 0 = ρΓ.comp eG jΓ 0 :=
    DivisorClassRestriction.comp_mv _ _ _ _ (Category.comp_id _) rfl _ _ _ _ ha
  refine ⟨a, ha', ?_⟩
  have hw : eQ.ce ≫ a.ce = ρΓ.ce ≫ eG.ce := by
    have := congrArg DerivedArrowOver.ce ha'
    simpa only [DerivedArrowOver.comp_ce] using this
  refine cpt_isRes_push (lift_pt jΓ) heG.1 heQ.1 heG.2 heQ.2 hw ?_
  have hset : jΓ ⁻¹' (p₁ ⁻¹' (j' '' SectionZeroSet t')) = SectionZeroSet (fn q₁ t') := by
    rw [← DivisorClassRestriction.preimage_sectionZeroSet]
    ext x
    have e1 : p₁ (jΓ x) = j' (q₁ x) := by
      have := congrArg (fun h => h.base x) hq
      simpa using this
    simp only [Set.mem_preimage, e1]
    exact (j'.isOpenEmbedding.injective).mem_set_image
  rw [hset]; exact hρΓ
theorem push_r {G X' : SmallScheme₂} [IsQuasiCompactSeparated X'] (p₁ : G ⟶ X') (hp : UniversalPushforwardBaseChange Λ p₁) {T : Set X'} {JG QG : D Λ G} (hJ : Bdd JG)
    (ρG : DerivedArrowOver (𝟙 G) 0 QG JG) (hρG : IsRes (p₁ ⁻¹' T) ρG) {P' : D Λ X'} (φ' : DerivedArrowOver p₁ 0 JG P') (hφ' : φ'.IsPush) :
    ∃ (L₃ : D Λ X') (φ₃ : DerivedArrowOver p₁ 0 QG L₃) (r : DerivedArrowOver (𝟙 X') 0 L₃ P'),
      φ₃.IsPush ∧ ρG.comp φ' p₁ 0 = φ₃.comp r p₁ 0 ∧ IsRes T r := by
  obtain ⟨J₀, R, hR⟩ := Tri.exists_fiber ρG
  have hs : IsSub (p₁ ⁻¹' T) R.a := R.isSub_iff_isRes.2 (hR ▸ hρG)
  have bJ := MiddleDegreeVanishing.LocalisedPushforwardBounded.bdd_sub hs hJ
  obtain ⟨L₁, L₃, T', φ₁, φ₃, A, p1, p3⟩ := push_tri R bJ hJ hφ'
  have v1 : VanOn L₁ T := vanOn_push_of_properBaseChange hp bJ p1 hs.1 fun z h => h
  have v3 : VanOn L₃ Tᶜ := vanOn_push_of_properBaseChange hp (MiddleDegreeVanishing.LocalisedPushforwardBounded.bdd_res hρG hJ) p3 hρG.1 fun z h => h
  have hr : IsRes T T'.b := T'.isSub_iff_isRes.1 ⟨v1, fun x hx => (res_tri_a T' x.x).2 (v3 x hx)⟩
  exact ⟨L₃, φ₃, T'.b, p3, hR ▸ A.b, hr⟩
end CompactificationRestrictionPush
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DivisorClassAnnihilation
variable {Λ : Type} [CommRing Λ]
theorem kill {N : ℕ} [Tor Λ N] {G X' V' Γ : SmallScheme₂} (p₁ : G ⟶ X') (j' : V' ⟶ X') [IsOpenImmersion j']
    (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q₁ : Γ ⟶ V') (hq : jΓ ≫ p₁ = q₁ ≫ j') (t' ζV : Γ(V', ⊤)) (hζV : Prim N ζV)
    {ζΓ : Γ(Γ, ⊤)} (hζΓ : Prim N ζΓ) (eζ : ζΓ = fn q₁ ζV)
    {JG QG : D Λ G} {QΓ : D Λ Γ} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) (heG : eG.IsExt0) (eQ : DerivedArrowOver jΓ 0 QΓ QG)
    (heQ : eQ.IsExt0) (ρΓ : DerivedArrowOver (𝟙 Γ) 0 QΓ (done Λ Γ)) (hρΓ : IsRes (SectionZeroSet (fn q₁ t')) ρΓ) (θG : DerivedArrowOver (𝟙 G) 2 JG QG)
    (hθG : (kummerGysinArrow N hζΓ (fn q₁ t') hρΓ).comp eQ jΓ 2 = eG.comp θG jΓ 2)
    (ρG : DerivedArrowOver (𝟙 G) 0 QG JG) (hρG : IsRes (p₁ ⁻¹' (j' '' SectionZeroSet t')) ρG) (wG : eQ.comp ρG jΓ 0 = ρΓ.comp eG jΓ 0)
    {P' L₃ : D Λ X'} (φ' : DerivedArrowOver p₁ 0 JG P') (hφ' : φ'.IsPush) (φ₃ : DerivedArrowOver p₁ 0 QG L₃) (r : DerivedArrowOver (𝟙 X') 0 L₃ P')
    (hr : ρG.comp φ' p₁ 0 = φ₃.comp r p₁ 0) (hrr : IsRes (j' '' SectionZeroSet t') r)
    (θ' : DerivedArrowOver (𝟙 X') 2 P' L₃) (hθ' : φ'.comp θ' p₁ 2 = θG.comp φ₃ p₁ 2)
    {JV' Q' : D Λ X'} (eV' : DerivedArrowOver j' 0 (done Λ V') JV') (heV' : eV'.IsExt0) (ρ' : DerivedArrowOver (𝟙 X') 0 Q' JV')
    (hρ' : IsRes (j' '' SectionZeroSet t') ρ') (u' : DerivedArrowOver (𝟙 X') 0 JV' P') (hu : ρ'.comp u' (𝟙 X') 0 = 0) :
    u'.comp θ' (𝟙 X') 2 = 0 := by
  have hinj : Function.Injective j' := j'.isOpenEmbedding.injective
  have hc := DerivedArrowOver.cart_isCartesianOfDegree j' P'
  have hcZ := DerivedArrowOver.cart_isCartesianOfDegree j' L₃
  have hd := DerivedArrowOver.cart_isCartesianOfDegree j' Q'
  obtain ⟨ρK, wK⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hc (𝟙 V') j' (Category.id_comp _) 0 0 (by norm_num) _).2
    ((DerivedArrowOver.cartesianArrow j' L₃).comp r j' 0)
  dsimp only at wK
  have hρK : IsRes (SectionZeroSet t') ρK := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.cartesianArrow j' P') hrr hc hcZ wK.symm
    rwa [Set.preimage_image_eq _ hinj] at this
  have hRB := DivisorClassRestriction.restriction_sectionZeroSet_compatibility p₁ j' jΓ q₁ hq t' ζV hζV hζΓ eζ eG heG eQ heQ ρΓ hρΓ θG hθG ρG hρG wG φ' hφ' φ₃ r hr
    θ' hθ' ρK hρK wK
  obtain ⟨ρΛ, wΛ⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij heV'.1 (𝟙 V') j' (Category.id_comp _) 0 0 (by norm_num) _).2
    ((DerivedArrowOver.cartesianArrow j' Q').comp ρ' j' 0)
  dsimp only at wΛ
  have hρΛ : IsRes (SectionZeroSet t') ρΛ := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree eV' hρ' heV'.1 hd wΛ.symm
    rwa [Set.preimage_image_eq _ hinj] at this
  obtain ⟨ub, wu⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hc (𝟙 V') j' (Category.id_comp _) 0 0 (by norm_num) _).2 (eV'.comp u' j' 0)
  dsimp only at wu
  have h0 : ρΛ.comp ub (𝟙 V') 0 = 0 := by
    apply (DerivedArrowOver.IsCartesianOfDegree.bij hc (𝟙 V') j' (Category.id_comp _) 0 0 (by norm_num) _).1
    dsimp only
    have e : (ρΛ.comp ub (𝟙 V') 0).comp (DerivedArrowOver.cartesianArrow j' P') j' 0 = (DerivedArrowOver.cartesianArrow j' Q').comp (ρ'.comp u' (𝟙 X') 0) j' 0 := by
      apply DerivedArrowOver.eq_of_ce_eq
      have a1 := congrArg DerivedArrowOver.ce wΛ
      have a2 := congrArg DerivedArrowOver.ce wu
      simp only [DerivedArrowOver.comp_ce] at a1 a2 ⊢
      rw [Category.assoc, a2, ← Category.assoc, a1, Category.assoc]
    rw [e, hu, DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]
  obtain ⟨uR, huR, uq⟩ := IsRes.lift (m := 0) ub hρΛ hρK (V'.basicOpen t').isOpen.isClosed_compl fun _ h => h
  have huR0 : uR = 0 := (uq 0 (by dsimp only; rw [DerivedArrowOver.zero_comp, h0])).symm
  have hb := bet_naturality hζV ub uR huR hζV (by simp [fn]) (by simp [fn]) hρΛ hρK
  rw [huR0, DerivedArrowOver.comp_zero] at hb
  have hz : ub.comp (kummerGysinArrow N hζV t' hρK) (𝟙 V') 2 = 0 := by
    exact hb.symm
  have hE : (DerivedArrowOver.cartesianArrow j' L₃).IsExt0 :=
    ⟨hcZ, fun x hx => hrr.1 x fun h => hx (Set.image_subset_range _ _ h)⟩
  have sqid : IsPullback j' (𝟙 V') (𝟙 X') j' := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, -, ha⟩ := hE.bij sqid eV' heV'.1 2 (0 : DerivedArrowOver (𝟙 V') 2 (done Λ V') ((derivedEtalePullback Λ j').obj L₃))
  rw [ha (u'.comp θ' (𝟙 X') 2) ?_, ha 0 ?_]
  · dsimp only; rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]
  · have e2 : eV'.comp (u'.comp θ' (𝟙 X') 2) (j' ≫ 𝟙 X') 2 =
        (ub.comp (kummerGysinArrow N hζV t' hρK) (𝟙 V') 2).comp (DerivedArrowOver.cartesianArrow j' L₃) (j' ≫ 𝟙 X') 2 := by
      apply DerivedArrowOver.eq_of_ce_eq
      have a1 := congrArg DerivedArrowOver.ce wu
      have a2 := congrArg DerivedArrowOver.ce hRB
      simp only [DerivedArrowOver.comp_ce] at a1 a2 ⊢
      rw [← Category.assoc, ← a1, Category.assoc, a2, Category.assoc]
    dsimp only; rw [e2, hz, DerivedArrowOver.zero_comp]
end DivisorClassAnnihilation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardVanishingOffZeros
variable {Λ : Type} [CommRing Λ]
theorem zero_act' {X : SmallScheme₂} {m n k : ℤ} {K L : D Λ X} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver (𝟙 X) m K L).act c k h = 0 := by
  have := DerivedArrowOver.add_act (0 : DerivedArrowOver (𝟙 X) m K L) 0 c h
  rw [add_zero] at this
  exact (left_eq_add.1 this)
theorem pushforward_vanishes_off_zero_locus {X V V' G Γ : SmallScheme₂} [IsQuasiCompactSeparated X] (j : V ⟶ X) (p₂ : G ⟶ X) (hP₂ : UniversalPushforwardBaseChange Λ p₂)
    (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q₁ : Γ ⟶ V') (q₂ : Γ ⟶ V) (hq₂ : jΓ ≫ p₂ = q₂ ≫ j)
    (t' : Γ(V', ⊤)) (t : Γ(V, ⊤)) (hZ : ∀ z : Γ, q₁ z ∈ SectionZeroSet t' ↔ q₂ z ∈ SectionZeroSet t) {QΓ : D Λ Γ} {QG : D Λ G}
    (eQ : DerivedArrowOver jΓ 0 QΓ QG) (heQ : eQ.IsExt0) (hQΓ : VanOn QΓ (SectionZeroSet (fn q₁ t'))ᶜ) (hQG : Bdd QG) {PZ : D Λ X}
    (φZ : DerivedArrowOver p₂ 0 QG PZ) (hφZ : φZ.IsPush) : VanOn PZ (j '' SectionZeroSet t)ᶜ := by
  refine vanOn_push_of_properBaseChange hP₂ hQG hφZ (vanOn_image_union_compl_of_isExt0 heQ hQΓ) fun z hz => ?_
  by_cases hr : z ∈ Set.range jΓ
  · obtain ⟨γ, rfl⟩ := hr
    left
    refine ⟨γ, ?_, rfl⟩
    rw [← DivisorClassRestriction.preimage_sectionZeroSet]
    intro h1
    apply hz
    refine ⟨q₂ γ, (hZ γ).1 h1, ?_⟩
    have := congrArg (fun h => h.base γ) hq₂
    simpa using this.symm
  · exact Or.inr hr
end PushforwardVanishingOffZeros
open PushforwardVanishingOffZeros in
theorem shLoc (Λ : Type) [CommRing Λ] (l : ℕ) (hP : SmoothDivisorPurity Λ l) : ShLoc Λ l := by
  intro k _ κ _ _ ζ hζ n X X' V V' G Γ f f' _ _ hPf hproperBaseChange j j' _ _ _ _ p₁ p₂ hp hP₁ hP₂ jΓ _ q₁ q₂ hq₁ hq₂ hΓ t' t
    _ _ hZ JV JV' JG eV eV' eG heV heV' heG P P' φ φ' hφ hφ' u u' tV tV' _ _ hPV hPV' hsym Q' ρ' hρ' hu QΓ ρΓ hρΓ
    hζΓ QG eQ heQ θG hθG PZ φZ hφZ hPZ θ hθ
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsQuasiCompactSeparated X' := IsQuasiCompactSeparated.of_hom f'
  have hJG : Bdd JG := heG.bdd_c3 (bounded_single₂ _)
  have hQΓ : Bdd QΓ := by
    obtain ⟨a, ha⟩ := (bounded_single₂ (one Λ Γ) : Bdd (done Λ Γ))
    exact ⟨a, hρΓ.isGE a⟩
  have hQG : Bdd QG := heQ.bdd_c3 hQΓ
  obtain ⟨ρG, wG, hρG⟩ := CompactificationRestrictionPush.exists_restriction_extensionByZero p₁ j' jΓ q₁ hq₁ t' eG heG eQ heQ ρΓ hρΓ
  obtain ⟨L₃, φ₃, r, hφ₃, hr, hrr⟩ := CompactificationRestrictionPush.push_r p₁ hP₁ hJG ρG hρG φ' hφ'
  obtain ⟨θ', hθ'⟩ := (DerivedArrowOver.IsPush.bij hφ' (𝟙 X') p₁ (Category.comp_id _) 2 2 (by norm_num) L₃).2 (θG.comp φ₃ p₁ 2)
  dsimp only at hθ'
  have hk := DivisorClassAnnihilation.kill p₁ j' jΓ q₁ hq₁ t' (cn (j' ≫ f') ζ) (hζ.cn (j' ≫ f')) hζΓ
    (by simp only [cn]; exact DivisorClassRestriction.fn_comp _ _ _) eG heG eQ heQ ρΓ hρΓ θG hθG ρG hρG wG φ' hφ' φ₃ r hr hrr θ'
    hθ' eV' heV' ρ' hρ' u' hu
  have hv := pushforward_vanishes_off_zero_locus j p₂ hP₂ jΓ q₁ q₂ hq₂ t' t hZ eQ heQ hρΓ.1 hQG φZ hφZ
  have hvan : VanOn PZ (Set.range j)ᶜ := fun x hx => hv x fun h => hx (Set.image_subset_range _ _ h)
  obtain ⟨a, ha⟩ := hφZ.bdd hQG
  have hb := hPV PZ a 0 hvan (2 * (n : ℤ) - 2) 2 (by omega)
  apply hb.1
  apply LinearMap.ext
  intro w
  show tV ((u.comp θ (𝟙 X) 2).act w (2 * (n : ℤ)) _) = tV ((0 : DerivedArrowOver (𝟙 X) 2 JV PZ).act w (2 * (n : ℤ)) _)
  rw [zero_act', map_zero, ← DerivedArrowOver.act_act (a := 2 * (n : ℤ)) (d := 2) u θ w (Category.comp_id _) (by omega) (by omega)
    (by omega)]
  obtain ⟨y, hy⟩ := (hφ₃.acyc (2 * (n : ℤ) - 2) (2 * (n : ℤ) - 2) (by omega)).2 (φZ.act w (2 * (n : ℤ) - 2))
  dsimp only at hy
  rw [hsym (θ.act w (2 * (n : ℤ))) (θ'.act y (2 * (n : ℤ))) ?_]
  · rw [DerivedArrowOver.act_act (a := 2 * (n : ℤ)) (d := 2) u' θ' y (Category.comp_id _) (by omega) (by omega) (by omega), hk,
      zero_act', map_zero]
  · rw [DerivedArrowOver.act_act (a := 2 * (n : ℤ)) (d := 2) φ θ w (Category.comp_id _) (by omega) (by omega) (by omega), hθ,
      ← DerivedArrowOver.act_act (a := 2 * (n : ℤ) - 2) (d := 2) θG φZ w (Category.id_comp _) (by omega) (by omega) (by omega),
      DerivedArrowOver.act_act (a := 2 * (n : ℤ)) (d := 2) φ' θ' y (Category.comp_id _) (by omega) (by omega) (by omega), hθ',
      ← DerivedArrowOver.act_act (a := 2 * (n : ℤ) - 2) (d := 2) θG φ₃ y (Category.id_comp _) (by omega) (by omega) (by omega), hy]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalPurityReduction
open HomPurity HomPurityPullback PurityFromLocalCase
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem hp_congr {Y : SmallScheme₂} {N : ℕ} [Tor Λ N] {ζ₁ ζ₂ t₁ t₂ : Γ(Y, ⊤)} (h₁ : Prim N ζ₁) (h₂ : Prim N ζ₂)
    (e₁ : ζ₁ = ζ₂) (e₂ : t₁ = t₂) (h : HomPurity₂ Λ N h₁ t₁) : HomPurity₂ Λ N h₂ t₂ := by
  subst e₁ e₂; exact h
theorem loc_of (hC : ChartT) (hA : HyperplaneHomPurity Λ l) (hR : RootOfUnityLocallyConstant) (hD : TransversalZeroRelativeDimensionZero) : PurityFromLocalCase.LocalPurityAtDivisorPoints Λ l := by
  intro k hΛ κ _ _ hl n Y _ g _ t hdiv ζ hζ x₀ hx₀ hz₀
  cases n with
  | zero => exact absurd (hD κ g t hdiv x₀ hx₀) hz₀
  | succ n =>
  obtain ⟨ξ, hξ1, hξ2, hξ3⟩ := hdiv x₀ hx₀ hz₀
  obtain ⟨V, v, hvo, -, h, hmem, hch, h0⟩ := hC κ n g t x₀ hx₀ hz₀ ⟨ξ, hξ1, hξ2, hξ3⟩
  obtain ⟨A, a, s, c, isAffineOpen_coverInter, hc, hca, hcs⟩ := hch
  have hr : Set.range x₀ ⊆ Set.range v := by
    rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w (closedPoint κ)]; exact hmem
  have hy₀ : IsOpenImmersion.lift v x₀ hr ≫ v = x₀ := IsOpenImmersion.lift_fac v x₀ hr
  obtain ⟨W, ζ₀, hW, hprim, heq⟩ := hR κ (v ≫ g) (IsOpenImmersion.lift v x₀ hr)
    (by rw [← Category.assoc, hy₀, hx₀]) (l ^ k) (pow_pos hΛ.pr.pos k) (fn v ζ) (hζ.fn v)
  have := hc
  have HV := hp_pull (hprim.cn a) (W.ι ≫ c) (hA k κ hl n a s isAffineOpen_coverInter (hprim.cn a))
  have e1 : fn (W.ι ≫ c) (cn a ζ₀) = fn (W.ι ≫ v) ζ := by
    rw [h1_fn_comp W.ι v, heq]
    simp only [cn]
    rw [← h1_fn_comp, Category.assoc, hca]
  have e2 : fn (W.ι ≫ c) (s 0) = fn (W.ι ≫ v) t := by
    rw [h1_fn_comp, hcs 0, h0, ← h1_fn_comp]
  have hpt : ∀ w, (IsOpenImmersion.lift v x₀ hr ≫ v) w = x₀ w := fun w => by rw [hy₀]
  exact ⟨W, W.ι ≫ v, inferInstance, ⟨⟨_, hW⟩, hpt _⟩, hp_congr _ (hζ.fn (W.ι ≫ v)) e1 e2 HV⟩
end LocalPurityReduction
theorem smoothDivisorPurity_of_hyperplaneHomPurity (Λ : Type) [CommRing Λ] (l : ℕ) (hC : ChartT) (hA : HyperplaneHomPurity Λ l) (hR : RootOfUnityLocallyConstant) (hD : TransversalZeroRelativeDimensionZero) :
    SmoothDivisorPurity Λ l :=
  PurityFromLocalCase.smoothDivisorPurity_of_locT (LocalPurityReduction.loc_of hC hA hR hD)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Polynomial
noncomputable section
namespace NearbyCycles
namespace SectionPullbackIdentity
theorem fn_one_id {Y : SmallScheme₂} (s : Γ(Y, ⊤)) : fn (𝟙 Y) s = s := by simp [fn]
end SectionPullbackIdentity
open SectionPullbackIdentity in
theorem rootOfUnityLocallyConstant_holds : RootOfUnityLocallyConstant := by
  intro κ _ _ V g x hx N hN ζ hζ
  classical
  let ι : κ →+* Γ(V, ⊤) := g.appTop.hom.comp (Scheme.ΓSpecIso (.of κ)).inv.hom
  let e : Γ(V, ⊤) →+* κ := (Scheme.ΓSpecIso (.of κ)).hom.hom.comp x.appTop.hom
  have hι : ∀ z, ι z = fn g ((Scheme.ΓSpecIso (.of κ)).inv z) := fun z => rfl
  have he : ∀ z, e (ι z) = z := by
    intro z
    show (Scheme.ΓSpecIso (.of κ)).hom (fn x (ι z)) = z
    rw [hι, ← h1_fn_comp, hx, fn_one_id, Iso.inv_hom_id_apply]
  let ζ₀ := e ζ
  have hp : Prim N ζ₀ := hζ.map e
  have hpr : IsPrimitiveRoot ζ₀ N := IsPrimitiveRoot.mk_of_lt ζ₀ hN hp.1 fun i hi hi' h => by
    have := (hp.2 i hi hi').ne_zero
    rw [h, sub_self] at this
    exact this rfl
  have hpoly := X_pow_sub_one_eq_prod hN hpr
  have h0 : ∏ μ ∈ nthRootsFinset N (1 : κ), (ζ - ι μ) = 0 := by
    have := congrArg (Polynomial.eval₂ ι ζ) hpoly
    rw [Polynomial.eval₂_finset_prod] at this
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hζ.1, sub_self] at this
    exact this.symm
  have hmem : ζ₀ ∈ nthRootsFinset N (1 : κ) := (mem_nthRootsFinset hN (1 : κ)).2 hp.1
  rw [← Finset.mul_prod_erase _ _ hmem] at h0
  set w := ∏ μ ∈ (nthRootsFinset N (1 : κ)).erase ζ₀, (ζ - ι μ) with hw
  have hew : e w ≠ 0 := by
    rw [hw, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun μ hμ => ?_
    rw [map_sub, he]
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hunit : IsUnit (fn x w) := by
    have h1 : IsUnit ((Scheme.ΓSpecIso (.of κ)).hom (fn x w)) := isUnit_iff_ne_zero.2 hew
    have h2 := h1.map (Scheme.ΓSpecIso (.of κ)).inv.hom
    rwa [show (Scheme.ΓSpecIso (.of κ)).inv.hom ((Scheme.ΓSpecIso (.of κ)).hom (fn x w)) = fn x w from
      Iso.hom_inv_id_apply _ _] at h2
  let W : V.Opens := V.basicOpen w
  have hxW : x (closedPoint κ) ∈ W := gam_mem_of_unit x w hunit _
  have hu : IsUnit (fn W.ι w) := gam_unit_of_mem W.ι w fun p => p.2
  have h3 : fn W.ι (ζ - ι ζ₀) * fn W.ι w = 0 := by
    rw [← map_mul, h0, map_zero]
  have h4 : fn W.ι (ζ - ι ζ₀) = 0 := hu.mul_left_eq_zero.1 h3
  have h5 : fn W.ι ζ - fn W.ι (ι ζ₀) = 0 := by rw [← h4]; exact (map_sub W.ι.appTop.hom ζ (ι ζ₀)).symm
  refine ⟨W, ζ₀, hxW, hp, ?_⟩
  rw [sub_eq_zero.1 h5, hι, ← h1_fn_comp]
  rfl
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NilpotentKernel
theorem ker_nil (κ : Type) [Field κ] :
    IsNilpotent (specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom).ker := by
  rw [Scheme.ker_of_isAffine, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply]
  refine IsNilpotent.map ?_ _
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
  have key : ∀ r ∈ RingHom.ker (specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom).appTop.hom,
      ((Scheme.ΓSpecIso (.of (DualNumber κ))).hom r).fst = 0 := by
    intro r hr
    have h := congrArg (Scheme.ΓSpecIso (.of κ)).hom hr
    rw [map_zero] at h
    rw [← h]
    have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ κ).toRingHom)
    exact (congrArg (fun f => f.hom r) this).symm
  refine Ideal.mul_le.2 fun r hr s hs => ?_
  rw [Ideal.mem_bot]
  apply (Scheme.ΓSpecIso (.of (DualNumber κ))).commRingCatIsoToRingEquiv.injective
  show (Scheme.ΓSpecIso (.of (DualNumber κ))).hom (r * s) = (Scheme.ΓSpecIso (.of (DualNumber κ))).hom 0
  rw [map_mul, map_zero]
  have e1 := key r hr
  have e2 := key s hs
  ext
  · simp [TrivSqZeroExt.fst_mul, e1, e2]
  · simp [TrivSqZeroExt.snd_mul, e1, e2]
end NilpotentKernel
open NilpotentKernel in
theorem transversalZeroRelativeDimensionZero_holds : TransversalZeroRelativeDimensionZero := by
  intro κ _ _ Y g _ t hdiv x hx
  by_contra hz
  obtain ⟨ξ, hξ1, hξ2, hξ3⟩ := hdiv x hx hz
  have : Etale g := (Etale.iff_smoothOfRelativeDimension_zero g).2 inferInstance
  have : IsClosedImmersion (specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom) :=
    IsClosedImmersion.spec_of_surjective _ fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hi : specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ specMapOfRingHom₂ (algebraMap κ (DualNumber κ)) = 𝟙 _ := by
    rw [spm_comp_spm_eq]
    have : ((TrivSqZeroExt.fstHom κ κ κ).toRingHom).comp (algebraMap κ (DualNumber κ)) = RingHom.id κ := by
      ext a; rfl
    rw [this]
    show Spec.map (CommRingCat.ofHom (RingHom.id κ)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have e : ξ = specMapOfRingHom₂ (algebraMap κ (DualNumber κ)) ≫ x := by
    refine FormallyUnramified.hom_ext (specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom) (ker_nil κ) g ?_ ?_
    · rw [hξ2, ← Category.assoc, hi, Category.id_comp]
    · rw [hξ1, Category.assoc, hx, Category.comp_id]
  have h0 : fn x t = 0 := by
    by_contra hne
    apply hz
    refine gam_mem_of_unit x t ?_ _
    have h1 : IsUnit ((Scheme.ΓSpecIso (.of κ)).hom (fn x t)) := isUnit_iff_ne_zero.2 fun h => hne (by
      have := congrArg (Scheme.ΓSpecIso (.of κ)).inv h
      rwa [Iso.hom_inv_id_apply, map_zero] at this)
    have h2 := h1.map (Scheme.ΓSpecIso (.of κ)).inv.hom
    rwa [show (Scheme.ΓSpecIso (.of κ)).inv.hom ((Scheme.ΓSpecIso (.of κ)).hom (fn x t)) = fn x t from
      Iso.hom_inv_id_apply _ _] at h2
  apply hξ3
  rw [e, h1_fn_comp, h0]
  exact map_zero _
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
theorem smoothDivisorPurity_of_relativeDimZero (Λ : Type) [CommRing Λ] (l : ℕ) (hD : TransversalZeroRelativeDimensionZero) : SmoothDivisorPurity Λ l :=
  smoothDivisorPurity_of_hyperplaneHomPurity Λ l chartT (hyperplaneHomPurity_holds Λ l) rootOfUnityLocallyConstant_holds hD
theorem smoothDivisorPurity_holds (Λ : Type) [CommRing Λ] (l : ℕ) : SmoothDivisorPurity Λ l :=
  smoothDivisorPurity_of_relativeDimZero Λ l transversalZeroRelativeDimensionZero_holds
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Topology
noncomputable section
namespace NearbyCycles
namespace GeometricFibrePoints
variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem fib_geom {G' Γ' : SmallScheme₂} (p' : G' ⟶ Sp κ) [LocallyOfFiniteType p'] (jx : Γ' ⟶ G') [IsOpenImmersion jx]
    (hfin : {s : Sp κ ⟶ Γ' | s ≫ jx ≫ p' = 𝟙 _}.Finite) :
    Finite Γ' ∧ IsClosed (Set.range jx) ∧ IsFinite (jx ≫ p') := by
  have hJG : JacobsonSpace G' := LocallyOfFiniteType.jacobsonSpace p'
  have hJΓ : JacobsonSpace Γ' := LocallyOfFiniteType.jacobsonSpace (jx ≫ p')
  have hcp : (closedPoints Γ').Finite := by
    have : Finite {s : Sp κ ⟶ Γ' // s ≫ jx ≫ p' = 𝟙 _} := hfin.to_subtype
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (pointEquivClosedPoint (jx ≫ p')))
  have hd : DiscreteTopology Γ' := JacobsonSpace.discreteTopology hcp
  have hall : closedPoints Γ' = Set.univ := Set.eq_univ_of_forall fun y => isClosed_discrete {y}
  have hfinΓ : Finite Γ' := Set.finite_univ_iff.1 (hall ▸ hcp)
  have hpre := jx.isOpenEmbedding.preimage_closedPoints
  have hcl : ∀ y : Γ', IsClosed ({jx y} : Set G') := fun y => by
    have : y ∈ jx ⁻¹' closedPoints G' := by rw [hpre, hall]; trivial
    exact this
  refine ⟨hfinΓ, ?_, ?_⟩
  · rw [← Set.iUnion_singleton_eq_range]
    exact isClosed_iUnion_of_finite hcl
  · have : LocallyQuasiFinite (jx ≫ p') :=
      LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
    have : QuasiCompact (jx ≫ p') := quasiCompact_of_compactSpace _
    have : IsLocallyArtinian (Sp κ) := Scheme.isLocallyArtinianScheme_Spec.2 inferInstance
    exact IsFinite.of_locallyQuasiFinite _

end GeometricFibrePoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreSectionsFinite
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ]

theorem subsingleton_cohomology_of_isZero₂ {X : SmallScheme₂} {K : D Λ X} (hz : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  have hz' : IsZero ((shiftFunctor (D Λ X) n).obj K) := (shiftFunctor (D Λ X) n).map_isZero hz
  exact ⟨fun a b => show a.hom = b.hom from hz'.eq_of_tgt _ _⟩

omit [IsAlgClosed κ] in
theorem finite_sections_fibre {V Γ G : SmallScheme₂} (p : G ⟶ V) (jΓ : Γ ⟶ G) (x : Sp κ ⟶ V)
    (h : {a : Sp κ ⟶ Γ | a ≫ jΓ ≫ p = x}.Finite) :
    {s : Sp κ ⟶ pullback jΓ (pullback.fst p x) |
      s ≫ pullback.snd jΓ (pullback.fst p x) ≫ pullback.snd p x = 𝟙 _}.Finite := by
  refine Set.Finite.of_finite_image (f := fun s => s ≫ pullback.fst jΓ (pullback.fst p x)) (h.subset ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : s ≫ pullback.snd jΓ (pullback.fst p x) ≫ pullback.snd p x = 𝟙 _ := hs
    show (s ≫ pullback.fst jΓ (pullback.fst p x)) ≫ jΓ ≫ p = x
    rw [Category.assoc, pullback.condition_assoc, pullback.condition, reassoc_of% hs']
  · intro s hs t ht hst
    have hs' : s ≫ pullback.snd jΓ (pullback.fst p x) ≫ pullback.snd p x = 𝟙 _ := hs
    have ht' : t ≫ pullback.snd jΓ (pullback.fst p x) ≫ pullback.snd p x = 𝟙 _ := ht
    have hst' : s ≫ pullback.fst jΓ (pullback.fst p x) = t ≫ pullback.fst jΓ (pullback.fst p x) := hst
    refine pullback.hom_ext hst' (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, hst', Category.assoc]
    · rw [Category.assoc, hs', Category.assoc, ht']

theorem subsingleton_cohomology_of_clopen {X A : SmallScheme₂} (jx : A ⟶ X) [IsOpenImmersion jx] (W : X.Opens) (hWr : (W : Set X) = (Set.range jx)ᶜ)
    (K : D Λ X) (n : ℤ) (h1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ jx).obj K) n)) (h2 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ W.ι).obj K) n)) :
    Subsingleton (EtaleHypercohomology K n) := by
  let U : Bool → SmallScheme₂ := fun b => Bool.rec W.toScheme A b
  let u : ∀ b, U b ⟶ X := fun b => Bool.rec (motive := fun b => U b ⟶ X) W.ι jx b
  have : ∀ b, IsOpenImmersion (u b) := by
    intro b; cases b
    · exact (inferInstance : IsOpenImmersion W.ι)
    · exact (inferInstance : IsOpenImmersion jx)
  have : ∀ b, Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (u b)).obj K) n) := by
    intro b; cases b
    · exact h2
    · exact h1
  refine (HH_disjoint_union_bijective u (fun y => ?_) K n).1.subsingleton
  have hr : Set.range (u false) = (Set.range jx)ᶜ := (Scheme.Opens.range_ι W).trans hWr
  by_cases hy : y ∈ Set.range jx
  · refine ⟨true, hy, ?_⟩
    intro b hb; cases b
    · rw [hr] at hb; exact absurd hy hb
    · rfl
  · refine ⟨false, by show y ∈ Set.range (u false); rw [hr]; exact hy, ?_⟩
    intro b hb; cases b
    · rfl
    · exact absurd hb hy

theorem subsingleton_fibre_cohomology_of_pos {V Γ G : SmallScheme₂} (p : G ⟶ V) [LocallyOfFiniteType p] (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ]
    (x : Sp κ ⟶ V) (hfin : {a : Sp κ ⟶ Γ | a ≫ jΓ ≫ p = x}.Finite) {JG : D Λ G} [JG.IsLE 0]
    (hv : VanOn JG (Set.range jΓ)ᶜ) (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (pullback.fst p x)).obj JG) n) := by
  obtain ⟨-, hC, hFin⟩ := GeometricFibrePoints.fib_geom (pullback.snd p x) (pullback.snd jΓ (pullback.fst p x))
    (finite_sections_fibre p jΓ x hfin)
  let G' := pullback p x
  let g' : G' ⟶ G := pullback.fst p x
  let jx := pullback.snd jΓ g'
  let J' := (derivedEtalePullback Λ g').obj JG
  have hJ' : J'.IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree g' JG) 0 0 (add_zero 0)
  let W : G'.Opens := ⟨(Set.range jx)ᶜ, hC.isOpen_compl⟩
  have hW : IsZero ((derivedEtalePullback Λ W.ι).obj J') := isZero_of_small _ fun y _ => by
    have hc : ((DerivedArrowOver.cartesianArrow y.x _).comp ((DerivedArrowOver.cartesianArrow W.ι J').comp (DerivedArrowOver.cartesianArrow g' JG) (W.ι ≫ g') 0)
        (y.x ≫ W.ι ≫ g') 0).IsCartesianOfDegree :=
      (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) _ _
    refine isZero_of_isCartesianOfDegree_of_isZero_pullback hc (hv ⟨y.Ω, y.x ≫ W.ι ≫ g'⟩ ?_)
    rintro ⟨γ, hγ⟩
    have hγ' : jΓ γ = g' (W.ι (y.x (closedPoint y.Ω))) := by
      rw [hγ]; rfl
    obtain ⟨w, -, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := jΓ) (g := g') γ _ hγ'
    have hm : W.ι (y.x (closedPoint y.Ω)) ∈ Set.range W.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at hm
    exact hm ⟨w, hw2⟩
  have hΓ : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ jx).obj J') n) := by
    have hK : ((derivedEtalePullback Λ jx).obj J').IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree jx J') 0 0 (add_zero 0)
    obtain ⟨-, hb⟩ := HH_finite_scheme_bijective_points (jx ≫ pullback.snd p x) ((derivedEtalePullback Λ jx).obj J') n
    have : ∀ s : {s : Sp κ ⟶ pullback jΓ g' // s ≫ jx ≫ pullback.snd p x = 𝟙 _},
        Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ s.1).obj ((derivedEtalePullback Λ jx).obj J')) n) := fun s => by
      have : ((derivedEtalePullback Λ s.1).obj ((derivedEtalePullback Λ jx).obj J')).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 0 (add_zero 0)
      exact (isLE_iff_hypercohomology _ 0).1 this n hn
    exact hb.1.subsingleton
  exact subsingleton_cohomology_of_clopen jx W rfl J' n hΓ (subsingleton_cohomology_of_isZero₂ hW n)

theorem fib_le {V Γ G : SmallScheme₂} [IsQuasiCompactSeparated V] (p : G ⟶ V) [LocallyOfFiniteType p] (hp : UniversalPushforwardBaseChange Λ p) (jΓ : Γ ⟶ G)
    [IsOpenImmersion jΓ] {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) (he : eG.IsExt0) {P : D Λ V}
    (φ : DerivedArrowOver p 0 JG P) (hφ : φ.IsPush) (x : Sp κ ⟶ V) (hfin : {a : Sp κ ⟶ Γ | a ≫ jΓ ≫ p = x}.Finite) :
    ∃ (P' : D Λ (Sp κ)) (χ : DerivedArrowOver x 0 P' P), χ.IsCartesianOfDegree ∧ P'.IsLE 0 := by
  have : JG.IsLE 0 := isLE_of_isExt0 he 0
  have : JG.IsGE 0 := isGE_of_isExt0 he 0
  have : IsQuasiCompactSeparated (Sp κ) := ⟨inferInstance, inferInstance⟩
  have sq : IsPullback (pullback.fst p x) (pullback.snd p x) p x := IsPullback.of_hasPullback p x
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG) (DerivedArrowOver.cartesianArrow x P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hbc' : BCAlong Λ p x := hp p (𝟙 G) (𝟙 V) (IsPullback.of_horiz_isIso ⟨by simp⟩) x
  have hφ' : φ'.IsPush := hbc' φ' φ _ _ hbc ⟨0, inferInstance⟩ hφ
  refine ⟨_, DerivedArrowOver.cartesianArrow x P, DerivedArrowOver.cart_isCartesianOfDegree _ _, ?_⟩
  rw [isLE_iff_hypercohomology]
  intro n hn
  have := subsingleton_fibre_cohomology_of_pos p jΓ x hfin he.2 n hn
  exact ((hφ'.acyc n n (zero_add n)).1).subsingleton

end FibreSectionsFinite
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem wtDet (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : WtDet Λ := by
  intro κ _ _ V Γ G _ f _ p _ hp jΓ _ hfin JG eG he P φ hφ u₁ u₂ hw
  have : JG.IsGE 0 := isGE_of_isExt0 he 0
  exact WeightDeterminedByFibre.wtDet_of_fib f eG φ hφ (fun x hx => FibreSectionsFinite.fib_le p hp jΓ eG he φ hφ x (hfin x hx)) u₁ u₂ hw

end NearbyCycles
end
end
