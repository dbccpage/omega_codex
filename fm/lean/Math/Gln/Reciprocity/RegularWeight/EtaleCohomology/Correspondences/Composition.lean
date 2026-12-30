import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.NearbyCycles
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.GenericFiniteness
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeCorrespondenceGeometry
open IntegralModel₂ MiddleDegreeVanishing ModelSeparatedProperDense
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s)
abbrev CorrespondenceFibreProduct₂ : SmallScheme₂ := pullback κ'.c₂ κ.c₁
abbrev fOne : CorrespondenceFibreProduct₂ κ' κ ⟶ A''.M := pullback.fst κ'.c₂ κ.c₁ ≫ κ'.c₁
abbrev fTwo : CorrespondenceFibreProduct₂ κ' κ ⟶ A.M := pullback.snd κ'.c₂ κ.c₁ ≫ κ.c₂
theorem fo : fOne κ' κ ≫ A''.f = fTwo κ' κ ≫ A.f := by
  simp only [fOne, fTwo, Category.assoc, κ'.o]
  rw [pullback.condition_assoc, κ.o]
abbrev hF : CorrespondenceFibreProduct₂ κ' κ ⟶ pullback A''.f A.f := pullback.lift (fOne κ' κ) (fTwo κ' κ) (fo κ' κ)
theorem fTwo_proper : IsProper (fTwo κ' κ) := by infer_instance
theorem universallyClosed_hF : UniversallyClosed (hF κ' κ) := by
  have : IsProper (fTwo κ' κ) := fTwo_proper κ' κ
  have : UniversallyClosed (hF κ' κ ≫ pullback.snd A''.f A.f) := by rw [pullback.lift_snd]; infer_instance
  exact UniversallyClosed.of_comp_of_isSeparated (hF κ' κ) (pullback.snd A''.f A.f)
theorem hF_qc : QuasiCompact (hF κ' κ) := by
  have : IsProper (fTwo κ' κ) := fTwo_proper κ' κ
  have : QuasiCompact (hF κ' κ ≫ pullback.snd A''.f A.f) := by rw [pullback.lift_snd]; infer_instance
  exact QuasiCompact.of_comp (hF κ' κ) (pullback.snd A''.f A.f)
abbrev Im : SmallScheme₂ := (hF κ' κ).image
abbrev cOne : Im κ' κ ⟶ A''.M := (hF κ' κ).imageι ≫ pullback.fst A''.f A.f
abbrev cTwo : Im κ' κ ⟶ A.M := (hF κ' κ).imageι ≫ pullback.snd A''.f A.f
theorem co : cOne κ' κ ≫ A''.f = cTwo κ' κ ≫ A.f := by
  simp only [cOne, cTwo, Category.assoc, pullback.condition]
theorem cLift : pullback.lift (cOne κ' κ) (cTwo κ' κ) (co κ' κ) = (hF κ' κ).imageι :=
  pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd])
theorem cCl : IsClosedImmersion (pullback.lift (cOne κ' κ) (cTwo κ' κ) (co κ' κ)) := by
  rw [cLift]; infer_instance
theorem qs_image : IsQuasiCompactSeparated (Im κ' κ) := by
  have := hF_qc κ' κ
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst A''.f A.f)
  have := QuasiCompact.compactSpace_of_compactSpace (hF κ' κ).imageι
  exact ⟨inferInstance, sepOf (cOne κ' κ ≫ A''.f)⟩
theorem rng : Set.range (hF κ' κ).imageι ⊆ Set.range (hF κ' κ) := by
  have := hF_qc κ' κ; have := universallyClosed_hF κ' κ
  exact rangeSub (hF κ' κ) (𝟙 _) (hF κ' κ) (Category.id_comp _) (hF κ' κ).isClosedMap.isClosed_range
theorem cTwo_proper : IsProper (cTwo κ' κ) := by
  have := hF_qc κ' κ; have := universallyClosed_hF κ' κ; have := fTwo_proper κ' κ
  have : UniversallyClosed (hF κ' κ ≫ pullback.snd A''.f A.f) := by rw [pullback.lift_snd]; infer_instance
  exact properOf (hF κ' κ).imageι (pullback.snd A''.f A.f) (hF κ' κ) (rng κ' κ)
theorem im_pt (z : Im κ' κ) : ∃ w : CorrespondenceFibreProduct₂ κ' κ, cOne κ' κ z = fOne κ' κ w ∧ cTwo κ' κ z = fTwo κ' κ w := by
  obtain ⟨w, hw⟩ := rng κ' κ ⟨z, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, ← hw, ← Scheme.Hom.comp_apply, pullback.lift_fst]
  · rw [Scheme.Hom.comp_apply, ← hw, ← Scheme.Hom.comp_apply, pullback.lift_snd]
theorem mid (w : CorrespondenceFibreProduct₂ κ' κ) : κ'.c₂ (pullback.fst κ'.c₂ κ.c₁ w) = κ.c₁ (pullback.snd κ'.c₂ κ.c₁ w) := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
theorem adF (z : Im κ' κ) (h : cTwo κ' κ z ∈ s.F) : cOne κ' κ z ∈ s''.F := by
  obtain ⟨w, h₁, h₂⟩ := im_pt κ' κ z
  rw [h₂, fTwo, Scheme.Hom.comp_apply] at h
  rw [h₁, fOne, Scheme.Hom.comp_apply]
  exact κ'.adF _ (by rw [mid]; exact κ.adF _ h)
theorem adY (z : Im κ' κ) (hY : cTwo κ' κ z ∈ (s.Y : Set A.M)) (hF : cOne κ' κ z ∉ s''.F) :
    cTwo κ' κ z ∈ s.t.T ∧ cOne κ' κ z ∈ (s''.Y : Set A''.M) ∧ cOne κ' κ z ∈ s''.t.T ∧
      (cTwo κ' κ z ∈ s.t.T' → cOne κ' κ z ∈ s''.t.T') := by
  obtain ⟨w, h₁, h₂⟩ := im_pt κ' κ z
  rw [h₂, fTwo, Scheme.Hom.comp_apply] at hY ⊢
  rw [h₁, fOne, Scheme.Hom.comp_apply] at hF ⊢
  have hm : κ.c₁ (pullback.snd κ'.c₂ κ.c₁ w) ∉ s'.F := fun hm => hF (κ'.adF _ (by rw [mid]; exact hm))
  obtain ⟨hT, hmY, hmT, hT'⟩ := κ.adY _ hY hm
  obtain ⟨-, hY'', hT'', hT'''⟩ := κ'.adY _ (by rw [mid]; exact hmY) hF
  exact ⟨hT, hY'', hT'', fun h => hT''' (by rw [mid]; exact hT' h)⟩
theorem hF_locallyOfFiniteType : LocallyOfFiniteType (hF κ' κ) := by
  have : IsProper (fTwo κ' κ) := fTwo_proper κ' κ
  have : LocallyOfFiniteType (hF κ' κ ≫ pullback.snd A''.f A.f) := by rw [pullback.lift_snd]; infer_instance
  exact locallyOfFiniteType_of_comp (hF κ' κ) (pullback.snd A''.f A.f)
theorem lift_pt (a : Sp (ResidueField O) ⟶ Im κ' κ) :
    ∃ v : Sp (ResidueField O) ⟶ CorrespondenceFibreProduct₂ κ' κ, v ≫ hF κ' κ = a ≫ (hF κ' κ).imageι := by
  have := hF_qc κ' κ; have := hF_locallyOfFiniteType κ' κ
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  obtain ⟨w, hw⟩ := rng κ' κ ⟨a (closedPoint _), rfl⟩
  obtain ⟨g, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := hF κ' κ) (g := a ≫ (hF κ' κ).imageι) w
    (closedPoint _) (by rw [hw]; rfl)
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (hF κ' κ) (a ≫ (hF κ' κ).imageι))
  obtain ⟨y, -, hy⟩ := (isClosed_univ (X := ↥(pullback (hF κ' κ) (a ≫ (hF κ' κ).imageι)))).exists_closed_singleton
    ⟨g, Set.mem_univ _⟩
  obtain ⟨σ, -⟩ := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_of_isClosed (pullback.snd (hF κ' κ) (a ≫ (hF κ' κ).imageι)) hy
  refine ⟨σ.1 ≫ pullback.fst _ _, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, σ.2, Category.id_comp]
theorem ap {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (p : X) : g (f p) = h p := by
  rw [← e, Scheme.Hom.comp_apply]
theorem middle_point_mem_L {c : κ.C} {c' : κ'.C} (e : κ'.c₂ c' = κ.c₁ c) (hY : κ.c₂ c ∈ (s.Y : Set A.M)) (hL : κ'.c₁ c' ∈ s''.L) :
    κ.c₁ c ∈ s'.L := by
  have hL' : κ'.c₁ c' ∈ (s''.Y : Set A''.M) ∩ (s''.t.T \ s''.t.T') := hL
  have hpF : κ'.c₁ c' ∉ s''.F := fun h => Set.disjoint_left.1 s''.dj h hL'.1
  have hm : κ.c₁ c ∉ s'.F := fun hm => hpF (κ'.adF _ (by rw [e]; exact hm))
  obtain ⟨-, hmY, hmT, -⟩ := κ.adY c hY hm
  obtain ⟨-, -, -, h4⟩ := κ'.adY c' (by rw [e]; exact hmY) hpF
  show κ.c₁ c ∈ (s'.Y : Set A'.M) ∩ (s'.t.T \ s'.t.T')
  exact ⟨hmY, hmT, fun hT' => hL'.2.2 (h4 (by rw [e]; exact hT'))⟩
theorem fin (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ (s.Y : Set A.M)) :
    Finite {a : Sp (ResidueField O) ⟶ Im κ' κ // a ≫ cTwo κ' κ = x.1 ∧ cOne κ' κ (a (closedPoint _)) ∈ s''.L} := by
  classical
  have h1 := κ.fin x hx
  let B := {b : Sp (ResidueField O) ⟶ κ.C // b ≫ κ.c₂ = x.1 ∧ κ.c₁ (b (closedPoint _)) ∈ s'.L}
  have h2 : ∀ b : B, Finite {b' : Sp (ResidueField O) ⟶ κ'.C //
      b' ≫ κ'.c₂ = (κ.tgt x b.1 b.2.1).1 ∧ κ'.c₁ (b' (closedPoint _)) ∈ s''.L} := fun b =>
    κ'.fin (κ.tgt x b.1 b.2.1) (by
      exact b.2.2.1)
  let g : (Σ b : B, {b' : Sp (ResidueField O) ⟶ κ'.C //
      b' ≫ κ'.c₂ = (κ.tgt x b.1 b.2.1).1 ∧ κ'.c₁ (b' (closedPoint _)) ∈ s''.L}) → (Sp (ResidueField O) ⟶ A''.M) :=
    fun r => r.2.1 ≫ κ'.c₁
  have hr : ∀ a : {a : Sp (ResidueField O) ⟶ Im κ' κ // a ≫ cTwo κ' κ = x.1 ∧ cOne κ' κ (a (closedPoint _)) ∈ s''.L},
      a.1 ≫ cOne κ' κ ∈ Set.range g := by
    rintro ⟨a, ha, hL⟩
    obtain ⟨v, hv⟩ := lift_pt κ' κ a
    have hs := hv =≫ pullback.snd A''.f A.f
    have hf := hv =≫ pullback.fst A''.f A.f
    simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst] at hs hf
    have e2 : (v ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₂ = x.1 := by rw [Category.assoc, hs]; exact ha
    have e1 : (v ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₁ = a ≫ cOne κ' κ := by rw [Category.assoc]; exact hf
    have e3 : (v ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₂ = (v ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₁ := by
      rw [Category.assoc, pullback.condition, Category.assoc]
    have hL'' : κ'.c₁ ((v ≫ pullback.fst κ'.c₂ κ.c₁) (closedPoint _)) ∈ s''.L :=
      (congrArg (· ∈ s''.L) (ap e1 (closedPoint _))).mpr hL
    have e3p : κ'.c₂ ((v ≫ pullback.fst κ'.c₂ κ.c₁) (closedPoint _)) = κ.c₁ ((v ≫ pullback.snd κ'.c₂ κ.c₁) (closedPoint _)) :=
      (ap e3 _).trans (Scheme.Hom.comp_apply _ _ _)
    have hm := middle_point_mem_L κ' κ e3p ((congrArg (· ∈ (s.Y : Set A.M)) (ap e2 (closedPoint _))).mpr hx) hL''
    exact ⟨⟨⟨v ≫ pullback.snd κ'.c₂ κ.c₁, e2, hm⟩, ⟨v ≫ pullback.fst κ'.c₂ κ.c₁, e3, hL''⟩⟩, e1⟩
  have := h2
  refine Finite.of_injective (fun a => (⟨a.1 ≫ cOne κ' κ, hr a⟩ : Set.range g)) ?_
  intro a₁ a₂ h
  have h' : a₁.1 ≫ cOne κ' κ = a₂.1 ≫ cOne κ' κ := congrArg Subtype.val h
  apply Subtype.ext
  apply (cancel_mono (hF κ' κ).imageι).1
  rw [← cLift]
  exact pullback.hom_ext (by simp only [Category.assoc, pullback.lift_fst]; exact h') (by simp only [Category.assoc, pullback.lift_snd]; exact a₁.2.1.trans a₂.2.1.symm)
end
end CompositeCorrespondenceGeometry
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeCutCorrespondence
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s)
def compositeCorrespondence (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (P : D Λ A.M)
    (φ : DerivedArrowOver (cTwo κ' κ) 0 ((derivedEtalePullback Λ (cOne κ' κ)).obj (s''.ob (A''.Ψ Λ))) P) (hφ : φ.IsPush)
    (u : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) P) : CutCohomologicalCorrespondence Λ A'' A s'' s where
  C := Im κ' κ
  qs := qs_image κ' κ
  c₁ := cOne κ' κ
  c₂ := cTwo κ' κ
  o := co κ' κ
  cl := cCl κ' κ
  pr := cTwo_proper κ' κ
  pbc := pbc
  P := P
  φ := φ
  hφ := hφ
  u := u
  adF := adF κ' κ
  adY := adY κ' κ
  fin := fin κ' κ
theorem pbc_image_snd (h : A''.HasProperBaseChange Λ) : UniversalPushforwardBaseChange Λ (cTwo κ' κ) :=
  h A.f (cOne κ' κ) (cTwo κ' κ) (co κ' κ) (cCl κ' κ) (cTwo_proper κ' κ)
end
def WtSum {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ κ.C⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄
    ⦃P' : D Λ (Sp (ResidueField O))⦄ (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
    (χ : DerivedArrowOver x.1 0 P' κ.P), IsBC φ' κ.φ ψ χ → ∀ τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) P',
    τ'.comp χ x.1 0 = (s.fr Λ x.1).comp κ.u x.1 0 → ∀ w : EtaleHypercohomology P' 0,
    τ'.act w 0 = ∑ᶠ a : κ.LiftableFibrePoints x g' p', ((ρ x a.tg : ℤ) : Λ) • (κ.frB ψ a).act (φ'.act w 0) 0
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s)
theorem wtSupp (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (h' : κ'.IsWt ρ') (h : κ.IsWt ρ)
    (hL : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0)
    (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) (x'' : A''.SpecialFibrePoints₂) (hx'' : x''.pt ∈ s''.L)
    (hn : ¬ ∃ a : Sp (ResidueField O) ⟶ Im κ' κ, a ≫ cTwo κ' κ = x.1 ∧ a ≫ cOne κ' κ = x''.1) :
    lin ρ' (ρ x) x'' = 0 := by
  rw [lin, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun x' _ => ?_
  show ((ρ x x') • ρ' x') x'' = 0
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hx' : x'.pt ∈ s'.L
  · by_cases hb : ∃ b : Sp (ResidueField O) ⟶ κ.C, b ≫ κ.c₂ = x.1 ∧ b ≫ κ.c₁ = x'.1
    · obtain ⟨b, hb₂, hb₁⟩ := hb
      by_cases hb' : ∃ b' : Sp (ResidueField O) ⟶ κ'.C, b' ≫ κ'.c₂ = x'.1 ∧ b' ≫ κ'.c₁ = x''.1
      · obtain ⟨b', hb'₂, hb'₁⟩ := hb'
        exfalso
        refine hn ⟨pullback.lift b' b (hb'₂.trans hb₁.symm) ≫ (hF κ' κ).toImage, ?_, ?_⟩
        · rw [Category.assoc, Scheme.Hom.toImage_imageι_assoc, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, hb₂]
        · rw [Category.assoc, Scheme.Hom.toImage_imageι_assoc, pullback.lift_fst, ← Category.assoc,
            pullback.lift_fst, hb'₁]
      · rw [h'.1 x' hx' x'' hx'' hb', mul_zero]
    · rw [h.1 x hx x' hx' hb, zero_mul]
  · rw [hL x hx x' hx', zero_mul]
end
variable (Λ) (l : ℕ)
def CompCoh : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A'' A' A : IntegralModel₂ O K) (s'' : TruncationPiece A''.M) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s),
    A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → IsSmoothLocusPiece A'' s'' → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    ∃ (P : D Λ A.M) (φ : DerivedArrowOver (cTwo κ' κ) 0 ((derivedEtalePullback Λ (cOne κ' κ)).obj (s''.ob (A''.Ψ Λ))) P) (hφ : φ.IsPush)
      (u : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) P) (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)),
      (∀ b y y' z, κ'.IsOp b y y' → κ.IsOp b y' z → (compositeCorrespondence κ' κ pbc P φ hφ u).IsOp b y z) ∧
      ∀ (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ), κ'.IsWt ρ' → κ.IsWt ρ →
        (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) →
        WtSum (compositeCorrespondence κ' κ pbc P φ hφ u) fun x => lin ρ' (ρ x)
end CompositeCutCorrespondence
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem rlComp {k : ℕ} [Coef Λ l k] (hc : CompositeCutCorrespondence.CompCoh Λ l) : RealisationComposition Λ l := by
  intro O K _ _ _ _ _ hl hLf A'' A' A s'' s' s T' T ρ' ρ hPB'' hPB' hR' hR hρ
  obtain ⟨h1', -, κ', hop', hwt'⟩ := hR'
  obtain ⟨h1, h2, κ, hop, hwt⟩ := hR
  obtain ⟨P, φ, hφ, u, pbc, hOp, hWt⟩ := hc O K hl hLf A'' A' A s'' s' s κ' κ hPB'' hPB' h1' h1 h2
  exact ⟨h1', h2, CompositeCutCorrespondence.compositeCorrespondence κ' κ pbc P φ hφ u, fun b y => hOp b y _ _ (hop' b y) (hop b _),
    fun x hx x'' hx'' hn => CompositeCutCorrespondence.wtSupp κ' κ ρ' ρ hwt' hwt hρ x hx x'' hx'' hn, hWt ρ' ρ hwt' hwt hρ⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeWeightCoherence
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s)
theorem sqF : IsPullback (pullback.fst κ'.c₂ κ.c₁) (pullback.snd κ'.c₂ κ.c₁) κ'.c₂ κ.c₁ :=
  IsPullback.of_hasPullback _ _
abbrev kF : D Λ (CorrespondenceFibreProduct₂ κ' κ) := (derivedEtalePullback Λ (pullback.fst κ'.c₂ κ.c₁)).obj ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ)))
def fibreProductBaseChange : DerivedArrowOver (pullback.snd κ'.c₂ κ.c₁) 0 (kF κ' κ) ((derivedEtalePullback Λ κ.c₁).obj κ'.P) :=
  (exists_isBC_cart (sqF κ' κ) κ'.φ).choose
theorem fibreProductBaseChange_isBC : IsBC (fibreProductBaseChange κ' κ) κ'.φ (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P) :=
  (exists_isBC_cart (sqF κ' κ) κ'.φ).choose_spec
abbrev pushPullOfSecondComplex : D Λ A.M := chosenDerivedPush κ.c₂ ((derivedEtalePullback Λ κ.c₁).obj κ'.P)
def uMid : DerivedArrowOver (𝟙 A.M) 0 κ.P (pushPullOfSecondComplex κ' κ) :=
  (κ.hφ.ex_c3 (Category.comp_id κ.c₂) (add_zero 0)
    ((pullbackArrow₃ κ.c₁ κ'.u).comp (derivedPushArrow κ.c₂ _) κ.c₂ 0 (Category.id_comp _) (add_zero 0))).choose
theorem uMid_spec : κ.φ.comp (uMid κ' κ) κ.c₂ 0 (Category.comp_id κ.c₂) (add_zero 0) =
    (pullbackArrow₃ κ.c₁ κ'.u).comp (derivedPushArrow κ.c₂ _) κ.c₂ 0 (Category.id_comp _) (add_zero 0) :=
  (κ.hφ.ex_c3 (Category.comp_id κ.c₂) (add_zero 0)
    ((pullbackArrow₃ κ.c₁ κ'.u).comp (derivedPushArrow κ.c₂ _) κ.c₂ 0 (Category.id_comp _) (add_zero 0))).choose_spec
def fibreProductPush : DerivedArrowOver (fTwo κ' κ) 0 (kF κ' κ) (pushPullOfSecondComplex κ' κ) := (fibreProductBaseChange κ' κ).comp (derivedPushArrow κ.c₂ _) (fTwo κ' κ) 0 rfl (add_zero 0)
def uF : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) (pushPullOfSecondComplex κ' κ) := κ.u.comp (uMid κ' κ) (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0)
abbrev kI : D Λ (Im κ' κ) := (derivedEtalePullback Λ (cOne κ' κ)).obj (s''.ob (A''.Ψ Λ))
abbrev pI : D Λ A.M := chosenDerivedPush (cTwo κ' κ) (kI κ' κ)
abbrev imagePush : DerivedArrowOver (cTwo κ' κ) 0 (kI κ' κ) (pI κ' κ) := derivedPushArrow (cTwo κ' κ) (kI κ' κ)
theorem tOne : (hF κ' κ).toImage ≫ cOne κ' κ = fOne κ' κ := by
  rw [cOne, Scheme.Hom.toImage_imageι_assoc, pullback.lift_fst]
theorem tTwo : (hF κ' κ).toImage ≫ cTwo κ' κ = fTwo κ' κ := by
  rw [cTwo, Scheme.Hom.toImage_imageι_assoc, pullback.lift_snd]
def cartesianToImage : DerivedArrowOver (hF κ' κ).toImage 0 (kF κ' κ) (kI κ' κ) :=
  ((DerivedArrowOver.cart_isCartesianOfDegree (cOne κ' κ) (s''.ob (A''.Ψ Λ))).ex_c3 (tOne κ' κ) (add_zero 0)
    ((DerivedArrowOver.cartesianArrow _ _).comp (DerivedArrowOver.cartesianArrow κ'.c₁ (s''.ob (A''.Ψ Λ))) (fOne κ' κ) 0 rfl (add_zero 0))).choose
theorem cartesianToImage_comp : (cartesianToImage κ' κ).comp (DerivedArrowOver.cartesianArrow (cOne κ' κ) (s''.ob (A''.Ψ Λ))) (fOne κ' κ) 0 (tOne κ' κ) (add_zero 0) =
    (DerivedArrowOver.cartesianArrow _ _).comp (DerivedArrowOver.cartesianArrow κ'.c₁ (s''.ob (A''.Ψ Λ))) (fOne κ' κ) 0 rfl (add_zero 0) :=
  ((DerivedArrowOver.cart_isCartesianOfDegree (cOne κ' κ) (s''.ob (A''.Ψ Λ))).ex_c3 (tOne κ' κ) (add_zero 0)
    ((DerivedArrowOver.cartesianArrow _ _).comp (DerivedArrowOver.cartesianArrow κ'.c₁ (s''.ob (A''.Ψ Λ))) (fOne κ' κ) 0 rfl (add_zero 0))).choose_spec
def alphaI : DerivedArrowOver (𝟙 A.M) 0 (pushPullOfSecondComplex κ' κ) (pI κ' κ) := Classical.epsilon fun a =>
  (fibreProductPush κ' κ).comp a (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0) =
    (cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0)
def uI : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) (pI κ' κ) :=
  (uF κ' κ).comp (alphaI κ' κ) (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0)
end
variable (Λ) (l : ℕ)
def CompOp : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A'' A' A : IntegralModel₂ O K) (s'' : TruncationPiece A''.M) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s),
    A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → IsSmoothLocusPiece A'' s'' → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    ∀ (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (hφ : (imagePush κ' κ).IsPush) (b : ℤ) y y' z, κ'.IsOp b y y' → κ.IsOp b y' z →
      (CompositeCutCorrespondence.compositeCorrespondence κ' κ pbc (pI κ' κ) (imagePush κ' κ) hφ (uI κ' κ)).IsOp b y z
def CompWt : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A'' A' A : IntegralModel₂ O K) (s'' : TruncationPiece A''.M) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s),
    A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → IsSmoothLocusPiece A'' s'' → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    ∀ (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (hφ : (imagePush κ' κ).IsPush) (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ),
      κ'.IsWt ρ' → κ.IsWt ρ → (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) →
      CompositeCutCorrespondence.WtSum (CompositeCutCorrespondence.compositeCorrespondence κ' κ pbc (pI κ' κ) (imagePush κ' κ) hφ (uI κ' κ)) fun x => lin ρ' (ρ x)
variable {Λ l}
theorem compCoh (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (ho : CompOp Λ l) (hw : CompWt Λ l) : CompositeCutCorrespondence.CompCoh Λ l := by
  intro O K _ _ _ _ _ hl hLf A'' A' A s'' s' s κ' κ h1 h2 h3 h4 h5
  have hB : Bdd (kI κ' κ) :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (CorrespondenceActionVanishing.bdd_ob_nearbyCycles hP s'' ((hM O K hl hLf).1 A'').2.2.1)
  exact ⟨pI κ' κ, imagePush κ' κ, derivedPushArrow_push _ hB, uI κ' κ, CompositeCutCorrespondence.pbc_image_snd κ' κ h1,
    ho O K hl hLf A'' A' A s'' s' s κ' κ h1 h2 h3 h4 h5 _ _,
    hw O K hl hLf A'' A' A s'' s' s κ' κ h1 h2 h3 h4 h5 _ _⟩
end CompositeWeightCoherence
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem rlComp' {k : ℕ} [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (ho : CompositeWeightCoherence.CompOp Λ l)
    (hw : CompositeWeightCoherence.CompWt Λ l) : RealisationComposition Λ l :=
  rlComp (k := k) (CompositeWeightCoherence.compCoh hP hM ho hw)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeOperator
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence
variable {Λ : Type} [CommRing Λ]
theorem aa {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) {b : ℤ} (c : EtaleHypercohomology L b) (h : e ≫ f = ef) :
    α.act (φ.act c b) b = (α.comp φ ef 0 h (add_zero 0)).act c b :=
  DerivedArrowOver.act_act α φ c h (zero_add b) (zero_add b) (add_zero 0)
theorem pullbackMap_comp_cart {X Y : SmallScheme₂} (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') :
    (pullbackArrow₃ f a).comp (DerivedArrowOver.cartesianArrow f K') f 0 (Category.id_comp _) (add_zero 0) =
      (DerivedArrowOver.cartesianArrow f K).comp a f 0 (Category.comp_id _) (add_zero 0) :=
  Classical.epsilon_spec ((DerivedArrowOver.cart_isCartesianOfDegree f K').ex_c3 (Category.id_comp f) (add_zero 0) _)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {l : ℕ}
theorem compOp (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) : CompOp Λ l := by
  intro O K _ _ _ _ _ hl hLf A'' A' A s'' s' s κ' κ h1 h2 h3 h4 h5 pbc hφ b y y' z hy' hz
  obtain ⟨w', hw'1, hw'2⟩ := hy'
  obtain ⟨w, hw1, hw2⟩ := hz
  have hB'' : Bdd (s''.ob (A''.Ψ Λ)) := CorrespondenceActionVanishing.bdd_ob_nearbyCycles hP s'' ((hM O K hl hLf).1 A'').2.2.1
  have hK' : Bdd ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hB''
  have hP' : Bdd κ'.P := κ'.hφ.bdd hK'
  have hQ : Bdd ((derivedEtalePullback Λ κ.c₁).obj κ'.P) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hP'
  have hF : (fibreProductBaseChange κ' κ).IsPush := κ'.pbc.baseChangeAlong_of_properBaseChange κ.c₁ _ _ _ _ (fibreProductBaseChange_isBC κ' κ) hK' κ'.hφ
  have hR : (derivedPushArrow κ.c₂ ((derivedEtalePullback Λ κ.c₁).obj κ'.P)).IsPush := derivedPushArrow_push _ hQ
  have hQp : (fibreProductPush κ' κ).IsPush := DerivedArrowOver.IsPush.comp hF hR rfl (add_zero 0)
  have hα : (fibreProductPush κ' κ).comp (alphaI κ' κ) (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0) =
      (cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0) :=
    Classical.epsilon_spec (hQp.ex_c3 (Category.comp_id _) (add_zero 0) _)
  obtain ⟨wI, hwI⟩ := (hφ.acyc b b (zero_add b)).2 ((DerivedArrowOver.cartesianArrow (cOne κ' κ) (s''.ob (A''.Ψ Λ))).act y b)
  refine ⟨wI, hwI, ?_⟩
  have e1 : (uI κ' κ).act wI b = κ.u.act ((uMid κ' κ).act ((alphaI κ' κ).act wI b) b) b :=
    (aa (uF κ' κ) (alphaI κ' κ) wI (Category.id_comp _)).symm.trans (aa κ.u (uMid κ' κ) _ (Category.id_comp _)).symm
  have hwI' : (imagePush κ' κ).act wI b = (DerivedArrowOver.cartesianArrow (cOne κ' κ) (s''.ob (A''.Ψ Λ))).act y b := hwI
  have hq : (derivedPushArrow κ.c₂ ((derivedEtalePullback Λ κ.c₁).obj κ'.P)).act ((alphaI κ' κ).act wI b) b = (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P).act w' b := by
    apply (hF.acyc b b (zero_add b)).1
    show (fibreProductBaseChange κ' κ).act _ b = (fibreProductBaseChange κ' κ).act _ b
    calc (fibreProductBaseChange κ' κ).act ((derivedPushArrow κ.c₂ _).act ((alphaI κ' κ).act wI b) b) b
        = (fibreProductPush κ' κ).act ((alphaI κ' κ).act wI b) b := aa _ _ _ rfl
      _ = ((fibreProductPush κ' κ).comp (alphaI κ' κ) (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0)).act wI b := aa _ _ _ _
      _ = ((cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0)).act wI b := by rw [hα]
      _ = (cartesianToImage κ' κ).act ((imagePush κ' κ).act wI b) b := (aa _ _ _ _).symm
      _ = (cartesianToImage κ' κ).act ((DerivedArrowOver.cartesianArrow (cOne κ' κ) (s''.ob (A''.Ψ Λ))).act y b) b := by rw [hwI']
      _ = ((cartesianToImage κ' κ).comp (DerivedArrowOver.cartesianArrow (cOne κ' κ) _) (fOne κ' κ) 0 (tOne κ' κ) (add_zero 0)).act y b := aa _ _ _ _
      _ = ((DerivedArrowOver.cartesianArrow _ _).comp (DerivedArrowOver.cartesianArrow κ'.c₁ (s''.ob (A''.Ψ Λ))) (fOne κ' κ) 0 rfl (add_zero 0)).act y b := by
          rw [cartesianToImage_comp]
      _ = (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) _).act ((DerivedArrowOver.cartesianArrow κ'.c₁ (s''.ob (A''.Ψ Λ))).act y b) b := (aa _ _ _ _).symm
      _ = (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) _).act (κ'.φ.act w' b) b := by rw [hw'1]
      _ = ((DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) _).comp κ'.φ (pullback.fst κ'.c₂ κ.c₁ ≫ κ'.c₂) 0 rfl
            (add_zero 0)).act w' b := aa _ _ _ _
      _ = ((fibreProductBaseChange κ' κ).comp (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P) (pullback.fst κ'.c₂ κ.c₁ ≫ κ'.c₂) 0 (sqF κ' κ).w.symm
            (add_zero 0)).act w' b := by rw [← (fibreProductBaseChange_isBC κ' κ).w]
      _ = (fibreProductBaseChange κ' κ).act ((DerivedArrowOver.cartesianArrow κ.c₁ κ'.P).act w' b) b := (aa _ _ _ _).symm
  have hm : (uMid κ' κ).act ((alphaI κ' κ).act wI b) b = w := by
    apply (κ.hφ.acyc b b (zero_add b)).1
    show κ.φ.act _ b = κ.φ.act _ b
    calc κ.φ.act ((uMid κ' κ).act ((alphaI κ' κ).act wI b) b) b
        = (κ.φ.comp (uMid κ' κ) κ.c₂ 0 (Category.comp_id κ.c₂) (add_zero 0)).act ((alphaI κ' κ).act wI b) b :=
          aa _ _ _ _
      _ = ((pullbackArrow₃ κ.c₁ κ'.u).comp (derivedPushArrow κ.c₂ _) κ.c₂ 0 (Category.id_comp _) (add_zero 0)).act
            ((alphaI κ' κ).act wI b) b := by rw [uMid_spec]
      _ = (pullbackArrow₃ κ.c₁ κ'.u).act ((derivedPushArrow κ.c₂ _).act ((alphaI κ' κ).act wI b) b) b := (aa _ _ _ _).symm
      _ = (pullbackArrow₃ κ.c₁ κ'.u).act ((DerivedArrowOver.cartesianArrow κ.c₁ κ'.P).act w' b) b := by rw [hq]
      _ = ((pullbackArrow₃ κ.c₁ κ'.u).comp (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P) κ.c₁ 0 (Category.id_comp _) (add_zero 0)).act w' b := aa _ _ _ _
      _ = ((DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))).comp κ'.u κ.c₁ 0 (Category.comp_id _) (add_zero 0)).act w' b := by
          rw [pullbackMap_comp_cart]
      _ = (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))).act (κ'.u.act w' b) b := (aa _ _ _ _).symm
      _ = κ.φ.act w b := by rw [hw'2, hw1]
  show (uI κ' κ).act wI b = z
  rw [e1, hm, hw2]
end CompositeOperator
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem rlComp_of_compWt {k : ℕ} [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hw : CompositeWeightCoherence.CompWt Λ l) : RealisationComposition Λ l :=
  rlComp' (k := k) hP hM (CompositeOperator.compOp hP hM) hw
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem wtL_of_genericFibreWeightsAgree (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (_hP : PieceCalculus Λ) (hM : ModelProperties Λ l)
    (hD : OpDef Λ l) (hG : GenericFibreWeightsAgree Λ l) : WtL Λ l :=
  weightStatement_of_separable_inputs (specialFibreWeights_of_finLift finLift) hG (wtMatch_holds Λ) genFin_holds hM hD

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreProductWeightStatements
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s)
def FibreProductFibre (x : A.SpecialFibrePoints₂) {G' : SmallScheme₂} (g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ) (p' : G' ⟶ Sp (ResidueField O)) : Type :=
  {v : Sp (ResidueField O) ⟶ CorrespondenceFibreProduct₂ κ' κ // v ≫ fTwo κ' κ = x.1 ∧ fOne κ' κ (v (closedPoint _)) ∈ s''.L ∧
    ∃ v' : Sp (ResidueField O) ⟶ G', v' ≫ p' = 𝟙 _ ∧ v' ≫ g' = v}
variable {κ' κ}
variable {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)}
theorem FibreProductFibre.two (v : FibreProductFibre κ' κ x g' p') : (v.1 ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₂ = x.1 := by
  rw [Category.assoc]; exact v.2.1
def FibreProductFibre.middleTarget (v : FibreProductFibre κ' κ x g' p') : A'.SpecialFibrePoints₂ := κ.tgt x (v.1 ≫ pullback.snd κ'.c₂ κ.c₁) v.two
theorem FibreProductFibre.mid (v : FibreProductFibre κ' κ x g' p') : (v.1 ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₂ = v.middleTarget.1 := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]; rfl
def FibreProductFibre.tgO (v : FibreProductFibre κ' κ x g' p') : A''.SpecialFibrePoints₂ := κ'.tgt v.middleTarget (v.1 ≫ pullback.fst κ'.c₂ κ.c₁) v.mid
def FibreProductFibre.up (v : FibreProductFibre κ' κ x g' p') : Sp (ResidueField O) ⟶ G' := Classical.choose v.2.2.2
theorem FibreProductFibre.up_spec (v : FibreProductFibre κ' κ x g' p') : v.up ≫ p' = 𝟙 _ ∧ v.up ≫ g' = v.1 := Classical.choose_spec v.2.2.2
variable (κ' κ) in
def frF {Ω : Type} [Field Ω] (a : Sp Ω ⟶ CorrespondenceFibreProduct₂ κ' κ) : DerivedArrowOver a 0 (done Λ (Sp Ω)) (kF κ' κ) :=
  Classical.epsilon fun r => r.comp (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))))
    (a ≫ pullback.fst κ'.c₂ κ.c₁) 0 rfl = κ'.frC (a ≫ pullback.fst κ'.c₂ κ.c₁)
def liftedFibreFrame {J' : D Λ G'} (ψ : DerivedArrowOver g' 0 J' (kF κ' κ)) (v : FibreProductFibre κ' κ x g' p') : DerivedArrowOver v.up 0 (done Λ _) J' :=
  Classical.epsilon fun r => r.comp ψ v.1 0 v.up_spec.2 = frF κ' κ v.1
variable (κ' κ) in
def WtF (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄
    ⦃Q' : D Λ (Sp (ResidueField O))⦄ (φ' : DerivedArrowOver p' 0 J' Q') (ψ : DerivedArrowOver g' 0 J' (kF κ' κ)) (χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)),
    IsBC φ' (fibreProductPush κ' κ) ψ χ → ∀ τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) Q',
    τ'.comp χ x.1 0 = (s.fr Λ x.1).comp (uF κ' κ) x.1 0 → ∀ w : EtaleHypercohomology Q' 0,
    τ'.act w 0 = ∑ᶠ v : FibreProductFibre κ' κ x g' p', ((ρ x v.middleTarget * ρ' v.middleTarget v.tgO : ℤ) : Λ) • (liftedFibreFrame ψ v).act (φ'.act w 0) 0
end
variable (Λ) (l : ℕ)
def CompWtF : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A'' A' A : IntegralModel₂ O K) (s'' : TruncationPiece A''.M) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s),
    A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → IsSmoothLocusPiece A'' s'' → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    ∀ (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ), κ'.IsWt ρ' → κ.IsWt ρ →
      (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) → WtF κ' κ ρ' ρ
end FibreProductWeightStatements
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceFrames
variable {Λ : Type} [CommRing Λ]
theorem ca {V W X Y : SmallScheme₂} {e : V ⟶ W} {f : W ⟶ X} {g : X ⟶ Y} {J : D Λ V} {K' : D Λ W} {L : D Λ X} {M : D Λ Y}
    (α : DerivedArrowOver e 0 J K') (φ : DerivedArrowOver f 0 K' L) (ψ : DerivedArrowOver g 0 L M) {ef : V ⟶ X} {fg : W ⟶ Y} {efg : V ⟶ Y}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁ (add_zero 0)).comp ψ efg 0 h₃ (add_zero 0) =
      α.comp (φ.comp ψ fg 0 h₂ (add_zero 0)) efg 0 (by rw [← h₃, ← h₂, ← h₁, Category.assoc]) (add_zero 0) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
theorem pullbackMap_comp_cart {X Y : SmallScheme₂} (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') :
    (pullbackArrow₃ f a).comp (DerivedArrowOver.cartesianArrow f K') f 0 (Category.id_comp _) (add_zero 0) =
      (DerivedArrowOver.cartesianArrow f K).comp a f 0 (Category.comp_id _) (add_zero 0) :=
  Classical.epsilon_spec ((DerivedArrowOver.cart_isCartesianOfDegree f K').ex_c3 (Category.id_comp f) (add_zero 0) _)
theorem act_eq {G' E' : SmallScheme₂} {J' : D Λ G'} {M : D Λ E'} {g' : G' ⟶ E'} {ψ : DerivedArrowOver g' 0 J' M} (hψ : ψ.IsCartesianOfDegree)
    {Ω : Type} [Field Ω] {u₁ u₂ : Sp Ω ⟶ G'} (e : u₁ = u₂) (m : Sp Ω ⟶ E') (h1 : u₁ ≫ g' = m) (h2 : u₂ ≫ g' = m)
    (r₁ : DerivedArrowOver u₁ 0 (done Λ (Sp Ω)) J') (r₂ : DerivedArrowOver u₂ 0 (done Λ (Sp Ω)) J') (hr : r₁.comp ψ m 0 h1 = r₂.comp ψ m 0 h2)
    (v : EtaleHypercohomology J' 0) : r₁.act v 0 = r₂.act v 0 := by
  subst e
  rw [(DerivedArrowOver.IsCartesianOfDegree.bij hψ u₁ m h1 0 0 (by simp) _).1 hr]
theorem aa {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) {b : ℤ} (c : EtaleHypercohomology L b) (h : e ≫ f = ef) :
    α.act (φ.act c b) b = (α.comp φ ef 0 h (add_zero 0)).act c b :=
  DerivedArrowOver.act_act α φ c h (zero_add b) (zero_add b) (add_zero 0)
theorem baseChange_unique₂ {X X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} {K : D Λ X} {L : D Λ S}
    {K' : D Λ X'} {L' : D Λ S'} {φ₁ φ₂ : DerivedArrowOver p' 0 K' L'} {φ : DerivedArrowOver p 0 K L} {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g 0 L' L}
    (h₁ : IsBC φ₁ φ ψ χ) (h₂ : IsBC φ₂ φ ψ χ) : φ₁ = φ₂ :=
  (DerivedArrowOver.IsCartesianOfDegree.bij h₁.c₂ p' (g' ≫ p) h₁.sq.w.symm 0 0 (add_zero 0) K').1 (h₁.w.trans h₂.w.symm)
theorem baseChange_comp₂ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : SmallScheme₂} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {a₁ : Y₁ ⟶ Y₂} {a₂ : Y₂ ⟶ Y₃}
    {g₁ : Y₁ ⟶ X₁} {g₂ : Y₂ ⟶ X₂} {g₃ : Y₃ ⟶ X₃} {K₁ : D Λ X₁} {K₂ : D Λ X₂} {K₃ : D Λ X₃}
    {M₁ : D Λ Y₁} {M₂ : D Λ Y₂} {M₃ : D Λ Y₃} {φ₁ : DerivedArrowOver f₁ 0 K₁ K₂} {φ₂ : DerivedArrowOver f₂ 0 K₂ K₃}
    {φ₁' : DerivedArrowOver a₁ 0 M₁ M₂} {φ₂' : DerivedArrowOver a₂ 0 M₂ M₃} {ψ₁ : DerivedArrowOver g₁ 0 M₁ K₁} {ψ₂ : DerivedArrowOver g₂ 0 M₂ K₂} {ψ₃ : DerivedArrowOver g₃ 0 M₃ K₃}
    (H₁ : IsBC φ₁' φ₁ ψ₁ ψ₂) (H₂ : IsBC φ₂' φ₂ ψ₂ ψ₃) {a : Y₁ ⟶ Y₃} {f : X₁ ⟶ X₃} (ha : a₁ ≫ a₂ = a)
    (hf : f₁ ≫ f₂ = f) : IsBC (φ₁'.comp φ₂' a 0 ha) (φ₁.comp φ₂ f 0 hf) ψ₁ ψ₃ := by
  subst ha hf
  refine ⟨H₁.sq.paste_vert H₂.sq, H₁.c₁, H₂.c₂, ?_⟩
  have e1 := ca φ₁' φ₂' ψ₃ rfl H₂.sq.w.symm (show (a₁ ≫ a₂) ≫ g₃ = g₁ ≫ f₁ ≫ f₂ by
    rw [Category.assoc, ← H₂.sq.w, ← Category.assoc, ← H₁.sq.w, Category.assoc])
  have e2 := ca φ₁' ψ₂ φ₂ H₁.sq.w.symm rfl (show (g₁ ≫ f₁) ≫ f₂ = g₁ ≫ f₁ ≫ f₂ from Category.assoc _ _ _)
  have e3 := ca ψ₁ φ₁ φ₂ rfl rfl (show (g₁ ≫ f₁) ≫ f₂ = g₁ ≫ f₁ ≫ f₂ from Category.assoc _ _ _)
  rw [e1, H₂.w, ← e2, H₁.w, e3]
theorem isBC_congr_base {X X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g₁ g₂ : S' ⟶ S} {K : D Λ X}
    {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' 0 K' L'} {φ : DerivedArrowOver p 0 K L} {ψ : DerivedArrowOver g' 0 K' K}
    {χ : DerivedArrowOver g₁ 0 L' L} (H : IsBC φ' φ ψ χ) (hg : g₁ = g₂) :
    IsBC φ' φ ψ (χ.comp (DerivedArrowOver.id L) g₂ 0 (by rw [Category.comp_id, hg]) (add_zero 0)) := by
  subst hg; simpa only [DerivedArrowOver.comp_id] using H
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
theorem frC_comp_cart (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) :
    (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ _) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁) :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) =>
      r.comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁))
    ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ _) a (a ≫ κ.c₁) rfl 0 0 (by simp) _).2 _)
theorem frC_comp_cart_of_eq (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) (m : Sp Ω ⟶ A'.M) (hm : a ≫ κ.c₁ = m) :
    (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ _) m 0 hm = s'.fr Λ m := by
  subst hm; exact frC_comp_cart κ a
theorem frB_comp (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))} (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p') :
    (κ.frB ψ a).comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a.up 0 (done Λ (Sp (ResidueField O))) J' => r.comp ψ a.1 0 a.up_spec.2 = κ.frC a.1)
    ((DerivedArrowOver.IsCartesianOfDegree.bij hψ a.up a.1 a.up_spec.2 0 0 (by simp) _).2 _)
end
end CorrespondenceFrames
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreBaseChangeSquare
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂)
abbrev CorrespondenceFibre₅ : SmallScheme₂ := pullback κ.c₂ x.1
abbrev gC : CorrespondenceFibre₅ κ x ⟶ κ.C := pullback.fst _ _
abbrev correspondenceFibreStructureMap : CorrespondenceFibre₅ κ x ⟶ Sp (ResidueField O) := pullback.snd _ _
theorem sqC : IsPullback (gC κ x) (correspondenceFibreStructureMap κ x) κ.c₂ x.1 := IsPullback.of_hasPullback _ _
def correspondenceArrowBaseChange : DerivedArrowOver (correspondenceFibreStructureMap κ x) 0 ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) ((derivedEtalePullback Λ x.1).obj κ.P) :=
  (exists_isBC_cart (sqC κ x) κ.φ).choose
theorem isBC_phx : IsBC (correspondenceArrowBaseChange κ x) κ.φ (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.1 κ.P) := (exists_isBC_cart (sqC κ x) κ.φ).choose_spec
def tx : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp (ResidueField O))) ((derivedEtalePullback Λ x.1).obj κ.P) :=
  Classical.choose ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree x.1 κ.P) (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((s.fr Λ x.1).comp κ.u x.1 0 (Category.comp_id _)))
theorem tx_comp_cart_eq_frame_comp : (tx κ x).comp (DerivedArrowOver.cartesianArrow x.1 κ.P) x.1 0 (Category.id_comp _) = (s.fr Λ x.1).comp κ.u x.1 0 (Category.comp_id _) :=
  Classical.choose_spec ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree x.1 κ.P) (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((s.fr Λ x.1).comp κ.u x.1 0 (Category.comp_id _)))
variable {x} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ)
def pushArrowBaseChange : DerivedArrowOver (correspondenceFibreStructureMap κ x) 0 ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P)) Q' :=
  (exists_isBC (sqC κ x) (derivedPushArrow κ.c₂ _) (DerivedArrowOver.cartesianArrow (gC κ x) _) χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hbc.c₂).choose
theorem isBC_rQ : IsBC (pushArrowBaseChange κ' κ hbc) (derivedPushArrow κ.c₂ _) (DerivedArrowOver.cartesianArrow (gC κ x) _) χ :=
  (exists_isBC (sqC κ x) (derivedPushArrow κ.c₂ _) (DerivedArrowOver.cartesianArrow (gC κ x) _) χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hbc.c₂).choose_spec
def qq : G' ⟶ CorrespondenceFibre₅ κ x := pullback.lift (g' ≫ pullback.snd κ'.c₂ κ.c₁) p' (by rw [Category.assoc]; exact hbc.sq.w)
theorem qq_comp_pC : qq κ' κ hbc ≫ correspondenceFibreStructureMap κ x = p' := pullback.lift_snd _ _ _
theorem qq_comp_gC : qq κ' κ hbc ≫ gC κ x = g' ≫ pullback.snd κ'.c₂ κ.c₁ := pullback.lift_fst _ _ _
theorem isPullback_compositeFibre : IsPullback g' (qq κ' κ hbc) (pullback.snd κ'.c₂ κ.c₁) (gC κ x) :=
  IsPullback.of_bot (by rw [qq_comp_pC]; exact hbc.sq) (qq_comp_gC κ' κ hbc).symm (sqC κ x)
def baseChangePhiF : DerivedArrowOver (qq κ' κ hbc) 0 J' ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P)) :=
  (exists_isBC (isPullback_compositeFibre κ' κ hbc) (fibreProductBaseChange κ' κ) ψ (DerivedArrowOver.cartesianArrow (gC κ x) _) hbc.c₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _)).choose
theorem baseChangePhiF_isBC : IsBC (baseChangePhiF κ' κ hbc) (fibreProductBaseChange κ' κ) ψ (DerivedArrowOver.cartesianArrow (gC κ x) _) :=
  (exists_isBC (isPullback_compositeFibre κ' κ hbc) (fibreProductBaseChange κ' κ) ψ (DerivedArrowOver.cartesianArrow (gC κ x) _) hbc.c₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _)).choose_spec
theorem phi_dec : φ' = (baseChangePhiF κ' κ hbc).comp (pushArrowBaseChange κ' κ hbc) p' 0 (qq_comp_pC κ' κ hbc) :=
  baseChange_unique₂ hbc (baseChange_comp₂ (baseChangePhiF_isBC κ' κ hbc) (isBC_rQ κ' κ hbc) (qq_comp_pC κ' κ hbc) rfl)
def mM : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ x.1).obj κ.P) Q' :=
  Classical.choose ((DerivedArrowOver.IsCartesianOfDegree.bij hbc.c₂ (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.1 κ.P).comp (uMid κ' κ) x.1 0 (Category.comp_id _)))
theorem mM_comp₂ : (mM κ' κ hbc).comp χ x.1 0 (Category.id_comp _) =
    (DerivedArrowOver.cartesianArrow x.1 κ.P).comp (uMid κ' κ) x.1 0 (Category.comp_id _) :=
  Classical.choose_spec ((DerivedArrowOver.IsCartesianOfDegree.bij hbc.c₂ (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.1 κ.P).comp (uMid κ' κ) x.1 0 (Category.comp_id _)))
theorem fiberPush_comp_eq_pullbackMap_comp : (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)).comp (pushArrowBaseChange κ' κ hbc) (correspondenceFibreStructureMap κ x) 0 (Category.id_comp _) =
    (correspondenceArrowBaseChange κ x).comp (mM κ' κ hbc) (correspondenceFibreStructureMap κ x) 0 (Category.comp_id _) :=
  isBC_square_comm (isBC_phx κ x) (isBC_rQ κ' κ hbc) (pullbackArrow₃ κ.c₁ κ'.u) (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)) (uMid κ' κ) (mM κ' κ hbc)
    (pullbackMap_comp_cart _ _) (mM_comp₂ κ' κ hbc) (uMid_spec κ' κ).symm
end FibreBaseChangeSquare
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ComparisonTauAction
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂}
  {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ)
theorem tau_eq {τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) Q'}
    (hτ : τ'.comp χ x.1 0 = (s.fr Λ x.1).comp (uF κ' κ) x.1 0) :
    τ' = (tx κ x).comp (mM κ' κ hbc) (𝟙 _) 0 (Category.id_comp _) := by
  refine (DerivedArrowOver.IsCartesianOfDegree.bij hbc.c₂ (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).1 ?_
  show τ'.comp χ x.1 0 _ _ = ((tx κ x).comp (mM κ' κ hbc) (𝟙 _) 0 (Category.id_comp _)).comp χ x.1 0 _ _
  rw [hτ, ca (tx κ x) (mM κ' κ hbc) χ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    mM_comp₂, ← ca (tx κ x) (DerivedArrowOver.cartesianArrow x.1 κ.P) (uMid κ' κ) (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _), tx_comp_cart_eq_frame_comp,
    ca (s.fr Λ x.1) κ.u (uMid κ' κ) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)]
  rfl
theorem tau_act {τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) Q'}
    (hτ : τ'.comp χ x.1 0 = (s.fr Λ x.1).comp (uF κ' κ) x.1 0) {ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (hW : κ.IsWt ρ)
    (hx : x.pt ∈ s.L) (w : EtaleHypercohomology Q' 0) :
    τ'.act w 0 = ∑ᶠ b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x), ((ρ x b.tg : ℤ) : Λ) •
      (κ.frB (DerivedArrowOver.cartesianArrow (gC κ x) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) b).act
        ((pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)).act ((pushArrowBaseChange κ' κ hbc).act w 0) 0) 0 := by
  rw [tau_eq κ' κ hbc hτ, ← aa (tx κ x) (mM κ' κ hbc) w (Category.id_comp _),
    hW.2 x hx (correspondenceArrowBaseChange κ x) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.1 κ.P) (isBC_phx κ x) (tx κ x) (tx_comp_cart_eq_frame_comp κ x)]
  refine finsum_congr fun b => ?_
  rw [aa (correspondenceArrowBaseChange κ x) (mM κ' κ hbc) w (Category.comp_id _), ← fiberPush_comp_eq_pullbackMap_comp κ' κ hbc, ← aa]
end ComparisonTauAction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IteratedBaseChangeAction
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare
variable {Λ : Type} [CommRing Λ]
theorem isBC_comp_congr {X X' S' S T : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {e : S' ⟶ T} {f : T ⟶ S}
    {g₁ g₂ : S' ⟶ S} {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {M : D Λ T} {φ' : DerivedArrowOver p' 0 K' L'}
    {φ : DerivedArrowOver p 0 K L} {ψ : DerivedArrowOver g' 0 K' K} {a : DerivedArrowOver e 0 L' M} {c : DerivedArrowOver f 0 M L} (h₁ : e ≫ f = g₁) (h₂ : e ≫ f = g₂)
    (H : IsBC φ' φ ψ (a.comp c g₁ 0 h₁)) : IsBC φ' φ ψ (a.comp c g₂ 0 h₂) := by
  obtain rfl : g₁ = g₂ := h₁.symm.trans h₂
  exact H
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂}
  {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x))
abbrev CompositeFibre : SmallScheme₂ := pullback (qq κ' κ hbc) b.up
abbrev fB : CompositeFibre κ' κ hbc b ⟶ G' := pullback.fst _ _
abbrev pB : CompositeFibre κ' κ hbc b ⟶ Sp (ResidueField O) := pullback.snd _ _
def phB : DerivedArrowOver (pB κ' κ hbc b) 0 ((derivedEtalePullback Λ (fB κ' κ hbc b)).obj J')
    ((derivedEtalePullback Λ b.up).obj ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P))) :=
  (exists_isBC_cart (IsPullback.of_hasPullback (qq κ' κ hbc) b.up) (baseChangePhiF κ' κ hbc)).choose
theorem phB_isBC : IsBC (phB κ' κ hbc b) (baseChangePhiF κ' κ hbc) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow b.up _) :=
  (exists_isBC_cart (IsPullback.of_hasPullback (qq κ' κ hbc) b.up) (baseChangePhiF κ' κ hbc)).choose_spec
theorem up_comp_fst_eq_target : b.up ≫ gC κ x ≫ κ.c₁ = b.tg.1 := by
  rw [← Category.assoc, b.up_spec.2]; rfl
abbrev chC : DerivedArrowOver (gC κ x ≫ κ.c₁) 0 ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P)) κ'.P :=
  (DerivedArrowOver.cartesianArrow (gC κ x) _).comp (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P) (gC κ x ≫ κ.c₁) 0 rfl
abbrev chB : DerivedArrowOver b.tg.1 0 ((derivedEtalePullback Λ b.up).obj ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P))) κ'.P :=
  (DerivedArrowOver.cartesianArrow b.up _).comp (chC κ' κ (x := x)) b.tg.1 0 (up_comp_fst_eq_target κ b)
abbrev psB : DerivedArrowOver (fB κ' κ hbc b ≫ g' ≫ pullback.fst κ'.c₂ κ.c₁) 0 ((derivedEtalePullback Λ (fB κ' κ hbc b)).obj J')
    ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))) :=
  (DerivedArrowOver.cartesianArrow (fB κ' κ hbc b) J').comp (ψ.comp (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) _) (g' ≫ pullback.fst κ'.c₂ κ.c₁) 0 rfl)
    (fB κ' κ hbc b ≫ g' ≫ pullback.fst κ'.c₂ κ.c₁) 0 rfl
theorem phB_isBC_phi : IsBC (phB κ' κ hbc b) κ'.φ (psB κ' κ hbc b) (chB κ' κ b) := by
  have T1 := IsBC.trans4i (baseChangePhiF_isBC κ' κ hbc) (fibreProductBaseChange_isBC κ' κ)
  have T2 := IsBC.trans4i (phB_isBC κ' κ hbc b) T1
  exact isBC_comp_congr _ _ T2
theorem chC_isCartesianOfDegree : (chC κ' κ (x := x)).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (add_zero 0)
def tB : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp (ResidueField O))) ((derivedEtalePullback Λ b.up).obj ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P))) :=
  Classical.choose ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (chC_isCartesianOfDegree κ' κ) (up_comp_fst_eq_target κ b) (add_zero 0))
    (𝟙 _) b.tg.1 (Category.id_comp _) 0 0 (add_zero 0) _).2 ((s'.fr Λ b.tg.1).comp κ'.u b.tg.1 0 (Category.comp_id _)))
theorem tB_comp_chB : (tB κ' κ b).comp (chB κ' κ b) b.tg.1 0 (Category.id_comp _) =
    (s'.fr Λ b.tg.1).comp κ'.u b.tg.1 0 (Category.comp_id _) :=
  Classical.choose_spec ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (chC_isCartesianOfDegree κ' κ) (up_comp_fst_eq_target κ b) (add_zero 0))
    (𝟙 _) b.tg.1 (Category.id_comp _) 0 0 (add_zero 0) _).2 ((s'.fr Λ b.tg.1).comp κ'.u b.tg.1 0 (Category.comp_id _)))
theorem pbm_comp_chC : (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)).comp (chC κ' κ (x := x)) (gC κ x ≫ κ.c₁) 0 (Category.id_comp _) =
    ((DerivedArrowOver.cartesianArrow (gC κ x) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))).comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (gC κ x ≫ κ.c₁) 0
      rfl).comp κ'.u (gC κ x ≫ κ.c₁) 0 (Category.comp_id _) := by
  rw [← ca (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)) (DerivedArrowOver.cartesianArrow (gC κ x) _) (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P) (Category.id_comp _) rfl rfl,
    pullbackMap_comp_cart, ca (DerivedArrowOver.cartesianArrow (gC κ x) _) (pullbackArrow₃ κ.c₁ κ'.u) (DerivedArrowOver.cartesianArrow κ.c₁ κ'.P) (Category.comp_id _)
      (Category.id_comp _) rfl, pullbackMap_comp_cart,
    ← ca (DerivedArrowOver.cartesianArrow (gC κ x) _) (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) κ'.u rfl (Category.comp_id _) (Category.comp_id _)]
theorem tB_eq_pullback_act (y : EtaleHypercohomology ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P)) 0) :
    (tB κ' κ b).act ((DerivedArrowOver.cartesianArrow b.up _).act y 0) 0 =
      (κ.frB (DerivedArrowOver.cartesianArrow (gC κ x) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) b).act ((pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)).act y 0) 0 := by
  rw [aa (tB κ' κ b) (DerivedArrowOver.cartesianArrow b.up _) y (Category.id_comp _), aa _ (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)) y (Category.comp_id _)]
  congr 1
  refine (DerivedArrowOver.IsCartesianOfDegree.bij (chC_isCartesianOfDegree κ' κ) b.up b.tg.1 (up_comp_fst_eq_target κ b) 0 0 (add_zero 0) _).1 ?_
  show ((tB κ' κ b).comp (DerivedArrowOver.cartesianArrow b.up _) b.up 0 _ _).comp (chC κ' κ) b.tg.1 0 _ _ =
    ((κ.frB (DerivedArrowOver.cartesianArrow (gC κ x) _) b).comp (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)) b.up 0 _ _).comp (chC κ' κ) b.tg.1 0 _ _
  rw [ca (tB κ' κ b) (DerivedArrowOver.cartesianArrow b.up _) (chC κ' κ) (Category.id_comp _) (up_comp_fst_eq_target κ b) (up_comp_fst_eq_target κ b)]
  erw [tB_comp_chB κ' κ b]
  rw [ca _ (pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)) (chC κ' κ) (Category.comp_id _) (Category.id_comp _) (up_comp_fst_eq_target κ b),
    pbm_comp_chC, ← ca _ _ κ'.u (up_comp_fst_eq_target κ b) (Category.comp_id _) (Category.comp_id _),
    ← ca _ (DerivedArrowOver.cartesianArrow (gC κ x) _) (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) b.up_spec.2 rfl
      (show b.1 ≫ κ.c₁ = b.tg.1 from rfl),
    frB_comp κ (DerivedArrowOver.cart_isCartesianOfDegree _ _) b, frC_comp_cart_of_eq κ b.1 b.tg.1 rfl]
end IteratedBaseChangeAction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IteratedFibreMaps
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare IteratedBaseChangeAction
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  {κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s'} {κ : CutCohomologicalCorrespondence Λ A' A s' s}
theorem frF_comp_cart_eq_frC {Ω : Type} [Field Ω] (a : Sp Ω ⟶ CorrespondenceFibreProduct₂ κ' κ) :
    (frF κ' κ a).comp (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))))
      (a ≫ pullback.fst κ'.c₂ κ.c₁) 0 rfl = κ'.frC (a ≫ pullback.fst κ'.c₂ κ.c₁) :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a 0 (done Λ (Sp Ω)) (kF κ' κ) => r.comp (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁)
    ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ)))) (a ≫ pullback.fst κ'.c₂ κ.c₁) 0 rfl = κ'.frC (a ≫ pullback.fst κ'.c₂ κ.c₁))
    ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree _ _) a (a ≫ pullback.fst κ'.c₂ κ.c₁) rfl 0 0 (by simp) _).2 _)
variable {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
theorem liftedFibreFrame_spec {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} (hψ : ψ.IsCartesianOfDegree) (v : FibreProductFibre κ' κ x g' p') :
    (liftedFibreFrame ψ v).comp ψ v.1 0 v.up_spec.2 = frF κ' κ v.1 :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver v.up 0 (done Λ (Sp (ResidueField O))) J' => r.comp ψ v.1 0 v.up_spec.2 = frF κ' κ v.1)
    ((DerivedArrowOver.IsCartesianOfDegree.bij hψ v.up v.1 v.up_spec.2 0 0 (by simp) _).2 _)
variable {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x))
abbrev gB : CompositeFibre κ' κ hbc b ⟶ κ'.C := fB κ' κ hbc b ≫ g' ≫ pullback.fst κ'.c₂ κ.c₁
theorem fB_comp_eq_pB : fB κ' κ hbc b ≫ p' = pB κ' κ hbc b := by
  have h := congrArg (fun t => fB κ' κ hbc b ≫ t) (qq_comp_pC κ' κ hbc)
  rw [← h, ← Category.assoc, pullback.condition, Category.assoc, b.up_spec.1, Category.comp_id]
theorem fB_comp_snd_eq_pB_comp : fB κ' κ hbc b ≫ g' ≫ pullback.snd κ'.c₂ κ.c₁ = pB κ' κ hbc b ≫ b.1 := by
  have h := congrArg (fun t => fB κ' κ hbc b ≫ t) (qq_comp_gC κ' κ hbc)
  rw [← h, ← Category.assoc, pullback.condition, Category.assoc, b.up_spec.2]
abbrev FbB (g'' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ) (p'' : G' ⟶ Sp (ResidueField O)) : Type :=
  {v : FibreProductFibre κ' κ x g'' p'' // v.1 ≫ pullback.snd κ'.c₂ κ.c₁ = b.1}
def toF (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) : FbB b g' p' := by
  refine ⟨⟨pullback.lift b'.1 b.1 (Classical.choose b'.2), ?_, ?_, b'.up ≫ fB κ' κ hbc b, ?_, ?_⟩, ?_⟩
  · rw [fTwo, ← Category.assoc, pullback.lift_snd]; exact Classical.choose b.2
  · exact (congrArg (· ∈ s''.L) ((ap (show pullback.lift b'.1 b.1 (Classical.choose b'.2) ≫ (pullback.fst κ'.c₂ κ.c₁ ≫ κ'.c₁)
      = b'.1 ≫ κ'.c₁ by rw [← Category.assoc, pullback.lift_fst]) _).trans (ap rfl _).symm)).mpr (Classical.choose_spec b'.2).1
  · rw [Category.assoc, fB_comp_eq_pB, b'.up_spec.1]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]; exact b'.up_spec.2
    · rw [Category.assoc, Category.assoc, fB_comp_snd_eq_pB_comp, ← Category.assoc, b'.up_spec.1, Category.id_comp, pullback.lift_snd]
  · exact pullback.lift_snd _ _ _
end IteratedFibreMaps
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreProductPointTargets
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare IteratedBaseChangeAction IteratedFibreMaps
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  {κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s'} {κ : CutCohomologicalCorrespondence Λ A' A s' s}
  {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x))
theorem up_comp_qq (v : FbB b g' p') : v.1.up ≫ qq κ' κ hbc = b.up := by
  apply pullback.hom_ext
  · rw [Category.assoc, qq_comp_gC, ← Category.assoc, v.1.up_spec.2, v.2]; exact b.up_spec.2.symm
  · rw [Category.assoc, qq_comp_pC, v.1.up_spec.1]; exact b.up_spec.1.symm
def ofF (v : FbB b g' p') : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b) := by
  refine ⟨v.1.1 ≫ pullback.fst κ'.c₂ κ.c₁, ?_, ?_, pullback.lift v.1.up (𝟙 _) (by rw [Category.id_comp]; exact up_comp_qq hbc b v),
    pullback.lift_snd _ _ _, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, v.2]; rfl
  · exact (congrArg (· ∈ s''.L) ((ap rfl _).trans (ap (Category.assoc _ _ _) _).symm)).mpr v.1.2.2.1
  · show _ ≫ fB κ' κ hbc b ≫ g' ≫ _ = _
    rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, v.1.up_spec.2]
theorem toF_val_eq_lift (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) :
    (toF hbc b b').1.1 = pullback.lift b'.1 b.1 (Classical.choose b'.2) := rfl
def eqv : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b) ≃ FbB b g' p' where
  toFun := toF hbc b
  invFun := ofF hbc b
  left_inv _ := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv v := Subtype.ext (Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans v.2.symm)))
theorem toF_tgO_eq (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) : (toF hbc b b').1.tgO = b'.tg := by
  apply Subtype.ext
  show ((toF hbc b b').1.1 ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₁ = b'.1 ≫ κ'.c₁
  rw [toF_val_eq_lift, pullback.lift_fst]
theorem middleTarget_eq (v : FbB b g' p') : v.1.middleTarget = b.tg := Subtype.ext (by
  show (v.1.1 ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₁ = b.1 ≫ κ.c₁
  rw [v.2])
end FibreProductPointTargets
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FrameValueEquality
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare IteratedBaseChangeAction IteratedFibreMaps FibreProductPointTargets
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
theorem frB_comp_of_eq (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))} (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p')
    (m : Sp (ResidueField O) ⟶ κ.C) (hm : a.1 = m) : (κ.frB ψ a).comp ψ m 0 (a.up_spec.2.trans hm) = κ.frC m := by
  subst hm; exact frB_comp κ hψ a
variable {κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s'} {κ : CutCohomologicalCorrespondence Λ A' A s' s}
  {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x))
theorem hg1 (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) :
    (b'.up ≫ fB κ' κ hbc b) ≫ g' = (toF hbc b b').1.1 := by
  apply pullback.hom_ext
  · rw [toF_val_eq_lift, pullback.lift_fst]; simp only [Category.assoc]; exact b'.up_spec.2
  · rw [toF_val_eq_lift, pullback.lift_snd]; simp only [Category.assoc]
    rw [fB_comp_snd_eq_pB_comp hbc b, ← Category.assoc, b'.up_spec.1, Category.id_comp]
theorem hp1 (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) : (b'.up ≫ fB κ' κ hbc b) ≫ p' = 𝟙 _ := by
  rw [Category.assoc, fB_comp_eq_pB hbc b, b'.up_spec.1]
theorem val_eq (w : EtaleHypercohomology Q' 0) (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) :
    (κ'.frB (psB κ' κ hbc b) b').act ((phB κ' κ hbc b).act ((DerivedArrowOver.cartesianArrow b.up _).act ((pushArrowBaseChange κ' κ hbc).act w 0) 0) 0) 0 =
      (liftedFibreFrame ψ (toF hbc b b').1).act (φ'.act w 0) 0 := by
  have e1 : ∀ y : EtaleHypercohomology ((derivedEtalePullback Λ (gC κ x)).obj ((derivedEtalePullback Λ κ.c₁).obj κ'.P)) 0, (phB κ' κ hbc b).act ((DerivedArrowOver.cartesianArrow b.up _).act y 0) 0 =
      (DerivedArrowOver.cartesianArrow (fB κ' κ hbc b) J').act ((baseChangePhiF κ' κ hbc).act y 0) 0 := fun y => by
    rw [aa _ _ y (pullback.condition (f := qq κ' κ hbc) (g := b.up)).symm, (phB_isBC κ' κ hbc b).w, ← aa]
  have e2 : φ'.act w 0 = (baseChangePhiF κ' κ hbc).act ((pushArrowBaseChange κ' κ hbc).act w 0) 0 := by
    rw [aa _ _ w (qq_comp_pC κ' κ hbc), ← phi_dec κ' κ hbc]
  rw [e1, ← e2, aa _ (DerivedArrowOver.cartesianArrow (fB κ' κ hbc b) J') _ rfl]
  have hup : b'.up ≫ fB κ' κ hbc b = (toF hbc b b').1.up :=
    hbc.sq.hom_ext ((hg1 hbc b b').trans (toF hbc b b').1.up_spec.2.symm)
      ((hp1 hbc b b').trans (toF hbc b b').1.up_spec.1.symm)
  refine act_eq hbc.c₁ hup _ (hg1 hbc b b') (toF hbc b b').1.up_spec.2 _ _ ?_ _
  rw [liftedFibreFrame_spec hbc.c₁]
  refine (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst κ'.c₂ κ.c₁) ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))))
    (toF hbc b b').1.1 ((toF hbc b b').1.1 ≫ pullback.fst κ'.c₂ κ.c₁) rfl 0 0 (add_zero 0) _).1 ?_
  show _ = (frF κ' κ (toF hbc b b').1.1).comp _ _ 0 rfl (add_zero 0)
  rw [frF_comp_cart_eq_frC]
  beta_reduce
  rw [ca _ ψ (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) _) (hg1 hbc b b') rfl rfl,
    ca (κ'.frB (psB κ' κ hbc b) b') (DerivedArrowOver.cartesianArrow (fB κ' κ hbc b) J') _ rfl rfl
      (show (b'.up ≫ fB κ' κ hbc b) ≫ g' ≫ pullback.fst κ'.c₂ κ.c₁ = (toF hbc b b').1.1 ≫ pullback.fst κ'.c₂ κ.c₁ by
        rw [← Category.assoc, hg1 hbc b b'])]
  exact frB_comp_of_eq κ' (phB_isBC_phi κ' κ hbc b).c₁ b' _ (by rw [toF_val_eq_lift, pullback.lift_fst])
end FrameValueEquality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PerPointWeight
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare IteratedBaseChangeAction IteratedFibreMaps FibreProductPointTargets FrameValueEquality
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  {κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s'} {κ : CutCohomologicalCorrespondence Λ A' A s' s}
  {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
  (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x))
theorem target_pt_mem_L : b.tg.pt ∈ s'.L := by
  show (b.1 ≫ κ.c₁) (closedPoint _) ∈ s'.L
  exact (congrArg (· ∈ s'.L) (ap (rfl : b.1 ≫ κ.c₁ = _) _)).mp (Classical.choose_spec b.2).1
theorem eqv_apply (b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) : eqv hbc b b' = toF hbc b b' := rfl
theorem act_eq_finsum_liftedFibreFrame {ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ} (hW' : κ'.IsWt ρ') (w : EtaleHypercohomology Q' 0) :
    (κ.frB (DerivedArrowOver.cartesianArrow (gC κ x) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) b).act
        ((pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)).act ((pushArrowBaseChange κ' κ hbc).act w 0) 0) 0 =
      ∑ᶠ v : FbB b g' p', ((ρ' b.tg v.1.tgO : ℤ) : Λ) • (liftedFibreFrame ψ v.1).act (φ'.act w 0) 0 := by
  rw [← tB_eq_pullback_act κ' κ b, hW'.2 b.tg (target_pt_mem_L b) (phB κ' κ hbc b) (psB κ' κ hbc b) (chB κ' κ b) (phB_isBC_phi κ' κ hbc b)
    (tB κ' κ b) (tB_comp_chB κ' κ b), ← finsum_comp_equiv (eqv hbc b)]
  refine finsum_congr fun b' => ?_
  rw [eqv_apply, toF_tgO_eq, val_eq]
end PerPointWeight
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeFrame
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CompositeOperator
variable {Λ : Type} [CommRing Λ]
theorem as0 {V W X Y : SmallScheme₂} {e : V ⟶ W} {f : W ⟶ X} {g : X ⟶ Y} {ef : V ⟶ X} {fg : W ⟶ Y} {efg : V ⟶ Y}
    {J : D Λ V} {K : D Λ W} {L : D Λ X} {M : D Λ Y} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M)
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁ (add_zero 0)).comp ψ efg 0 h₃ (add_zero 0) = α.comp (φ.comp ψ fg 0 h₂ (add_zero 0)) efg 0 h₄ (add_zero 0) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂)
abbrev gF : pullback (fTwo κ' κ) x.1 ⟶ CorrespondenceFibreProduct₂ κ' κ := pullback.fst _ _
abbrev pF : pullback (fTwo κ' κ) x.1 ⟶ Sp (ResidueField O) := pullback.snd _ _
theorem sqX : IsPullback (gF κ' κ x) (pF κ' κ x) (fTwo κ' κ) x.1 := IsPullback.of_hasPullback _ _
def fibreProductPushAtPoint : DerivedArrowOver (pF κ' κ x) 0 ((derivedEtalePullback Λ (gF κ' κ x)).obj (kF κ' κ)) ((derivedEtalePullback Λ x.1).obj (pushPullOfSecondComplex κ' κ)) :=
  (exists_isBC_cart (sqX κ' κ x) (fibreProductPush κ' κ)).choose
theorem fibreProductPushAtPoint_isBC : IsBC (fibreProductPushAtPoint κ' κ x) (fibreProductPush κ' κ) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.1 (pushPullOfSecondComplex κ' κ)) :=
  (exists_isBC_cart (sqX κ' κ x) (fibreProductPush κ' κ)).choose_spec
def compositeFunctionalAtPoint : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp (ResidueField O))) ((derivedEtalePullback Λ x.1).obj (pushPullOfSecondComplex κ' κ)) :=
  ((DerivedArrowOver.cart_isCartesianOfDegree x.1 (pushPullOfSecondComplex κ' κ)).ex_c3 (Category.id_comp x.1) (add_zero 0)
    ((s.fr Λ x.1).comp (uF κ' κ) x.1 0 (Category.comp_id _) (add_zero 0))).choose
theorem compositeFunctionalAtPoint_comp : (compositeFunctionalAtPoint κ' κ x).comp (DerivedArrowOver.cartesianArrow x.1 (pushPullOfSecondComplex κ' κ)) x.1 0 (Category.id_comp x.1) (add_zero 0) =
    (s.fr Λ x.1).comp (uF κ' κ) x.1 0 (Category.comp_id _) (add_zero 0) :=
  ((DerivedArrowOver.cart_isCartesianOfDegree x.1 (pushPullOfSecondComplex κ' κ)).ex_c3 (Category.id_comp x.1) (add_zero 0)
    ((s.fr Λ x.1).comp (uF κ' κ) x.1 0 (Category.comp_id _) (add_zero 0))).choose_spec
variable {G' : SmallScheme₂} {g' : G' ⟶ Im κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' (kI κ' κ)} {χ : DerivedArrowOver x.1 0 P' (pI κ' κ)}
def mX (hb : IsBC φ' (imagePush κ' κ) ψ χ) : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ x.1).obj (pushPullOfSecondComplex κ' κ)) P' :=
  (hb.c₂.ex_c3 (Category.id_comp x.1) (add_zero 0)
    ((DerivedArrowOver.cartesianArrow x.1 (pushPullOfSecondComplex κ' κ)).comp (alphaI κ' κ) x.1 0 (Category.comp_id _) (add_zero 0))).choose
theorem mX_comp_eq_cart_comp_alphaI (hb : IsBC φ' (imagePush κ' κ) ψ χ) : (mX κ' κ x hb).comp χ x.1 0 (Category.id_comp x.1) (add_zero 0) =
    (DerivedArrowOver.cartesianArrow x.1 (pushPullOfSecondComplex κ' κ)).comp (alphaI κ' κ) x.1 0 (Category.comp_id _) (add_zero 0) :=
  (hb.c₂.ex_c3 (Category.id_comp x.1) (add_zero 0)
    ((DerivedArrowOver.cartesianArrow x.1 (pushPullOfSecondComplex κ' κ)).comp (alphaI κ' κ) x.1 0 (Category.comp_id _) (add_zero 0))).choose_spec
theorem tau_eq (hb : IsBC φ' (imagePush κ' κ) ψ χ) (τ' : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp (ResidueField O))) P')
    (hτ : τ'.comp χ x.1 0 (Category.id_comp x.1) (add_zero 0) = (s.fr Λ x.1).comp (uI κ' κ) x.1 0 (Category.comp_id _) (add_zero 0)) :
    τ' = (compositeFunctionalAtPoint κ' κ x).comp (mX κ' κ x hb) (𝟙 _) 0 (Category.id_comp _) (add_zero 0) := by
  apply hb.c₂.inj_c3 (Category.id_comp x.1) (add_zero 0)
  rw [hτ, as0 _ _ _ (Category.id_comp _) (Category.id_comp x.1) (Category.id_comp x.1) (Category.id_comp x.1), mX_comp_eq_cart_comp_alphaI,
    ← as0 _ _ _ (Category.id_comp x.1) (Category.comp_id _) (Category.comp_id _) (Category.id_comp x.1), compositeFunctionalAtPoint_comp,
    as0 _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  rfl
def tX (hb : IsBC φ' (imagePush κ' κ) ψ χ) : pullback (fTwo κ' κ) x.1 ⟶ G' :=
  hb.sq.lift (gF κ' κ x ≫ (hF κ' κ).toImage) (pF κ' κ x) (by rw [Category.assoc, tTwo]; exact (sqX κ' κ x).w)
theorem tX_comp_eq_gF_comp_toImage (hb : IsBC φ' (imagePush κ' κ) ψ χ) : tX κ' κ x hb ≫ g' = gF κ' κ x ≫ (hF κ' κ).toImage :=
  hb.sq.lift_fst _ _ _
theorem tX_comp_eq_pF (hb : IsBC φ' (imagePush κ' κ) ψ χ) : tX κ' κ x hb ≫ p' = pF κ' κ x := hb.sq.lift_snd _ _ _
def cartesianFibreArrow (hb : IsBC φ' (imagePush κ' κ) ψ χ) : DerivedArrowOver (tX κ' κ x hb) 0 ((derivedEtalePullback Λ (gF κ' κ x)).obj (kF κ' κ)) J' :=
  (hb.c₁.ex_c3 (tX_comp_eq_gF_comp_toImage κ' κ x hb) (add_zero 0)
    ((DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)).comp (cartesianToImage κ' κ) (gF κ' κ x ≫ (hF κ' κ).toImage) 0 rfl (add_zero 0))).choose
theorem cartesianFibreArrow_comp (hb : IsBC φ' (imagePush κ' κ) ψ χ) : (cartesianFibreArrow κ' κ x hb).comp ψ (gF κ' κ x ≫ (hF κ' κ).toImage) 0
    (tX_comp_eq_gF_comp_toImage κ' κ x hb) (add_zero 0) =
    (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)).comp (cartesianToImage κ' κ) (gF κ' κ x ≫ (hF κ' κ).toImage) 0 rfl (add_zero 0) :=
  (hb.c₁.ex_c3 (tX_comp_eq_gF_comp_toImage κ' κ x hb) (add_zero 0)
    ((DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)).comp (cartesianToImage κ' κ) (gF κ' κ x ≫ (hF κ' κ).toImage) 0 rfl (add_zero 0))).choose_spec
theorem sq_m (hb : IsBC φ' (imagePush κ' κ) ψ χ)
    (hα : (fibreProductPush κ' κ).comp (alphaI κ' κ) (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0) =
      (cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0)) :
    (fibreProductPushAtPoint κ' κ x).comp (mX κ' κ x hb) (pF κ' κ x) 0 (Category.comp_id _) (add_zero 0) =
      (cartesianFibreArrow κ' κ x hb).comp φ' (pF κ' κ x) 0 (tX_comp_eq_pF κ' κ x hb) (add_zero 0) := by
  have hw1 : pF κ' κ x ≫ x.1 = gF κ' κ x ≫ fTwo κ' κ := (sqX κ' κ x).w.symm
  have hIt : (gF κ' κ x ≫ (hF κ' κ).toImage) ≫ cTwo κ' κ = gF κ' κ x ≫ fTwo κ' κ := by rw [Category.assoc, tTwo]
  have h4a : tX κ' κ x hb ≫ g' ≫ cTwo κ' κ = gF κ' κ x ≫ fTwo κ' κ := by
    rw [← Category.assoc, tX_comp_eq_gF_comp_toImage, hIt]
  apply hb.c₂.inj_c3 hw1 (add_zero 0)
  rw [as0 _ _ _ (Category.comp_id _) (Category.id_comp x.1) hw1 hw1, mX_comp_eq_cart_comp_alphaI,
    ← as0 _ _ _ hw1 (Category.comp_id _) (Category.comp_id _) hw1, (fibreProductPushAtPoint_isBC κ' κ x).w,
    as0 _ _ _ rfl (Category.comp_id _) (Category.comp_id _) rfl, hα,
    ← as0 _ _ _ rfl (tTwo κ' κ) hIt rfl, ← cartesianFibreArrow_comp κ' κ x hb,
    as0 _ _ _ (tX_comp_eq_gF_comp_toImage κ' κ x hb) rfl hIt h4a, ← hb.w,
    ← as0 _ _ _ (tX_comp_eq_pF κ' κ x hb) hb.sq.w.symm hw1 h4a]
theorem frC_comp_cart_eq_fr (b' : Sp (ResidueField O) ⟶ κ'.C) {f : Sp (ResidueField O) ⟶ A''.M} (e : b' ≫ κ'.c₁ = f) :
    (κ'.frC b').comp (DerivedArrowOver.cartesianArrow κ'.c₁ (s''.ob (A''.Ψ Λ))) f 0 e (add_zero 0) = s''.fr Λ f := by
  subst e
  exact Classical.epsilon_spec ((DerivedArrowOver.cart_isCartesianOfDegree κ'.c₁ (s''.ob (A''.Ψ Λ))).ex_c3 rfl (add_zero 0) (s''.fr Λ (b' ≫ κ'.c₁)))
theorem frF_comp_cart_eq_frC₂ (a : Sp (ResidueField O) ⟶ CorrespondenceFibreProduct₂ κ' κ) :
    (frF κ' κ a).comp (DerivedArrowOver.cartesianArrow (pullback.fst κ'.c₂ κ.c₁) ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))))
      (a ≫ pullback.fst κ'.c₂ κ.c₁) 0 rfl (add_zero 0) = κ'.frC (a ≫ pullback.fst κ'.c₂ κ.c₁) :=
  Classical.epsilon_spec ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst κ'.c₂ κ.c₁) _).ex_c3 rfl (add_zero 0) _)
theorem frF_comp_cartesianToImage (a : Sp (ResidueField O) ⟶ CorrespondenceFibreProduct₂ κ' κ) {c : Sp (ResidueField O) ⟶ Im κ' κ}
    (hc : a ≫ (hF κ' κ).toImage = c) (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (P : D Λ A.M)
    (φ : DerivedArrowOver (cTwo κ' κ) 0 ((derivedEtalePullback Λ (cOne κ' κ)).obj (s''.ob (A''.Ψ Λ))) P) (hφ : φ.IsPush)
    (u : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) P) :
    (frF κ' κ a).comp (cartesianToImage κ' κ) c 0 hc (add_zero 0) = (CompositeCutCorrespondence.compositeCorrespondence κ' κ pbc P φ hφ u).frC c := by
  have e1 : a ≫ fOne κ' κ = c ≫ cOne κ' κ := by rw [← hc, Category.assoc, tOne]
  have e2 : (a ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₁ = c ≫ cOne κ' κ := by rw [Category.assoc]; exact e1
  have hr : ((frF κ' κ a).comp (cartesianToImage κ' κ) c 0 hc (add_zero 0)).comp (DerivedArrowOver.cartesianArrow (cOne κ' κ) (s''.ob (A''.Ψ Λ)))
      (c ≫ cOne κ' κ) 0 rfl (add_zero 0) = s''.fr Λ (c ≫ cOne κ' κ) := by
    rw [as0 _ _ _ hc (tOne κ' κ) rfl e1, cartesianToImage_comp, ← as0 _ _ _ rfl rfl e2 e1, frF_comp_cart_eq_frC₂, frC_comp_cart_eq_fr κ' _ e2]
  have hs := Classical.epsilon_spec (p := fun r : DerivedArrowOver c 0 (done Λ _) ((derivedEtalePullback Λ (cOne κ' κ)).obj (s''.ob (A''.Ψ Λ))) =>
    r.comp (DerivedArrowOver.cartesianArrow (cOne κ' κ) (s''.ob (A''.Ψ Λ))) (c ≫ cOne κ' κ) 0 = s''.fr Λ (c ≫ cOne κ' κ)) ⟨_, hr⟩
  exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).inj_c3 rfl (add_zero 0) (hr.trans hs.symm)
end
end CompositeFrame
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ImageFrameValues
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CompositeOperator CompositeFrame
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ Im κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' (kI κ' κ)} {χ : DerivedArrowOver x.1 0 P' (pI κ' κ)}
  (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (hφ : (imagePush κ' κ).IsPush)
abbrev kap : CutCohomologicalCorrespondence Λ A'' A s'' s := CompositeCutCorrespondence.compositeCorrespondence κ' κ pbc (pI κ' κ) (imagePush κ' κ) hφ (uI κ' κ)
theorem img_c (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) : (v.1 ≫ (hF κ' κ).toImage) ≫ cTwo κ' κ = x.1 :=
  (Category.assoc _ _ _).trans ((congrArg (v.1 ≫ ·) (tTwo κ' κ)).trans v.2.1)
theorem img_g (hb : IsBC φ' (imagePush κ' κ) ψ χ) (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) :
    (v.up ≫ tX κ' κ x hb) ≫ g' = v.1 ≫ (hF κ' κ).toImage :=
  (Category.assoc _ _ _).trans ((congrArg (v.up ≫ ·) (tX_comp_eq_gF_comp_toImage κ' κ x hb)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (hF κ' κ).toImage) v.up_spec.2)))
theorem img_p (hb : IsBC φ' (imagePush κ' κ) ψ χ) (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) :
    (v.up ≫ tX κ' κ x hb) ≫ p' = 𝟙 _ :=
  (Category.assoc _ _ _).trans ((congrArg (v.up ≫ ·) (tX_comp_eq_pF κ' κ x hb)).trans v.up_spec.1)
def img (hb : IsBC φ' (imagePush κ' κ) ψ χ) (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) : (kap κ' κ pbc hφ).LiftableFibrePoints x g' p' :=
  ⟨v.1 ≫ (hF κ' κ).toImage, img_c κ' κ x v,
    (congrArg (· ∈ s''.L) (ap ((Category.assoc _ _ _).trans (congrArg (v.1 ≫ ·) (tOne κ' κ))) (closedPoint _))).mpr v.2.2.1,
    v.up ≫ tX κ' κ x hb, img_p κ' κ x hb v, img_g κ' κ x hb v⟩
theorem img_up (hb : IsBC φ' (imagePush κ' κ) ψ χ) (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) :
    v.up ≫ tX κ' κ x hb = (img κ' κ x pbc hφ hb v).up := by
  have h := (img κ' κ x pbc hφ hb v).up_spec
  exact hb.sq.hom_ext ((img_g κ' κ x hb v).trans h.2.symm) ((img_p κ' κ x hb v).trans h.1.symm)
theorem liftedFibreFrame_spec (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) :
    (liftedFibreFrame (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) v).comp (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) v.1 0 v.up_spec.2 (add_zero 0) =
      frF κ' κ v.1 :=
  Classical.epsilon_spec ((DerivedArrowOver.cart_isCartesianOfDegree (gF κ' κ x) (kF κ' κ)).ex_c3 v.up_spec.2 (add_zero 0) _)
theorem frame_img (hb : IsBC φ' (imagePush κ' κ) ψ χ) (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) :
    (liftedFibreFrame (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) v).comp (cartesianFibreArrow κ' κ x hb) (img κ' κ x pbc hφ hb v).up 0
      (img_up κ' κ x pbc hφ hb v) (add_zero 0) = (kap κ' κ pbc hφ).frB ψ (img κ' κ x pbc hφ hb v) := by
  have h4 : v.up ≫ gF κ' κ x ≫ (hF κ' κ).toImage = (img κ' κ x pbc hφ hb v).1 :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (hF κ' κ).toImage) v.up_spec.2)
  have hr : ((liftedFibreFrame (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) v).comp (cartesianFibreArrow κ' κ x hb) (img κ' κ x pbc hφ hb v).up 0
      (img_up κ' κ x pbc hφ hb v) (add_zero 0)).comp ψ (img κ' κ x pbc hφ hb v).1 0
      (img κ' κ x pbc hφ hb v).up_spec.2 (add_zero 0) = (kap κ' κ pbc hφ).frC (img κ' κ x pbc hφ hb v).1 := by
    refine (as0 _ _ _ (img_up κ' κ x pbc hφ hb v) (tX_comp_eq_gF_comp_toImage κ' κ x hb) (img κ' κ x pbc hφ hb v).up_spec.2 h4).trans ?_
    rw [cartesianFibreArrow_comp]
    refine (as0 (efg := (img κ' κ x pbc hφ hb v).1) _ _ _ v.up_spec.2 rfl rfl h4).symm.trans ?_
    rw [liftedFibreFrame_spec]
    exact frF_comp_cartesianToImage κ' κ v.1 (rfl : v.1 ≫ (hF κ' κ).toImage = (img κ' κ x pbc hφ hb v).1) pbc _ _ hφ _
  have hs := Classical.epsilon_spec (p := fun r : DerivedArrowOver (img κ' κ x pbc hφ hb v).up 0 (done Λ _) J' =>
    r.comp ψ (img κ' κ x pbc hφ hb v).1 0 (img κ' κ x pbc hφ hb v).up_spec.2 =
      (kap κ' κ pbc hφ).frC (img κ' κ x pbc hφ hb v).1) ⟨_, hr⟩
  exact hb.c₁.inj_c3 (img κ' κ x pbc hφ hb v).up_spec.2 (add_zero 0) (hr.trans hs.symm)
theorem val_img (hb : IsBC φ' (imagePush κ' κ) ψ χ)
    (hα : (fibreProductPush κ' κ).comp (alphaI κ' κ) (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0) =
      (cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0))
    (w : EtaleHypercohomology P' 0) (v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x)) :
    (liftedFibreFrame (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) v).act ((fibreProductPushAtPoint κ' κ x).act ((mX κ' κ x hb).act w 0) 0) 0 =
      ((kap κ' κ pbc hφ).frB ψ (img κ' κ x pbc hφ hb v)).act (φ'.act w 0) 0 := by
  rw [aa (fibreProductPushAtPoint κ' κ x) (mX κ' κ x hb) w (Category.comp_id _), sq_m κ' κ x hb hα,
    ← aa (cartesianFibreArrow κ' κ x hb) φ' w (tX_comp_eq_pF κ' κ x hb),
    aa (liftedFibreFrame (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) v) (cartesianFibreArrow κ' κ x hb) _ (img_up κ' κ x pbc hφ hb v), frame_img]
end
end ImageFrameValues
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightSumRegrouping
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CompositeOperator CompositeFrame ImageFrameValues
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
section
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ Im κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' (kI κ' κ)} {χ : DerivedArrowOver x.1 0 P' (pI κ' κ)}
  (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (hφ : (imagePush κ' κ).IsPush)
theorem regroup (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (h' : κ'.IsWt ρ') (h : κ.IsWt ρ)
    (hL : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) (hx : x.pt ∈ s.L)
    (hb : IsBC φ' (imagePush κ' κ) ψ χ) {M : Type*} [AddCommGroup M] [Module Λ M] (f : (kap κ' κ pbc hφ).LiftableFibrePoints x g' p' → M) :
    ∑ᶠ v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x), ((ρ x v.middleTarget * ρ' v.middleTarget v.tgO : ℤ) : Λ) • f (img κ' κ x pbc hφ hb v) =
      ∑ᶠ a : (kap κ' κ pbc hφ).LiftableFibrePoints x g' p', ((lin ρ' (ρ x) a.tg : ℤ) : Λ) • f a := by
  classical
  let G : (kap κ' κ pbc hφ).LiftableFibrePoints x g' p' × A'.SpecialFibrePoints₂ → M := fun q =>
    ((ρ x q.2 * ρ' q.2 q.1.tg : ℤ) : Λ) • f q.1
  let Φ : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x) → (kap κ' κ pbc hφ).LiftableFibrePoints x g' p' × A'.SpecialFibrePoints₂ :=
    fun v => (img κ' κ x pbc hφ hb v, v.middleTarget)
  have hY : x.pt ∈ (s.Y : Set A.M) := hx.1
  have htg : ∀ v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x), v.tgO = (img κ' κ x pbc hφ hb v).tg := fun v =>
    Subtype.ext ((Category.assoc _ _ _).trans ((congrArg (v.1 ≫ ·) (tOne κ' κ)).symm.trans (Category.assoc _ _ _).symm))
  have hB : Finite ((kap κ' κ pbc hφ).LiftableFibrePoints x g' p') := by
    have := fin κ' κ x hY
    exact Finite.of_injective (β := {a : Sp (ResidueField O) ⟶ Im κ' κ // a ≫ cTwo κ' κ = x.1 ∧
      cOne κ' κ (a (closedPoint _)) ∈ s''.L}) (fun a => ⟨a.1, a.2.choose, a.2.choose_spec.1⟩)
      (fun a b h => Subtype.ext (by have e := congrArg Subtype.val h; exact e))
  have hinj : Function.Injective Φ := by
    intro v₁ v₂ hv
    have hI : v₁.1 ≫ (hF κ' κ).toImage = v₂.1 ≫ (hF κ' κ).toImage := congrArg Subtype.val (congrArg Prod.fst hv)
    have hM : (v₁.1 ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₁ = (v₂.1 ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₁ :=
      congrArg Subtype.val (congrArg Prod.snd hv)
    have hs : v₁.1 ≫ pullback.snd κ'.c₂ κ.c₁ = v₂.1 ≫ pullback.snd κ'.c₂ κ.c₁ := by
      apply (cancel_mono (pullback.lift κ.c₁ κ.c₂ κ.o)).1
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst]; simpa only [Category.assoc] using hM
      · simp only [Category.assoc, pullback.lift_snd]
        exact (Category.assoc _ _ _).symm.trans (v₁.two.trans v₂.two.symm) |>.trans (Category.assoc _ _ _)
    have h1 : (v₁.1 ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₁ = (v₂.1 ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₁ := by
      have e : ∀ v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x),
          (v.1 ≫ pullback.fst κ'.c₂ κ.c₁) ≫ κ'.c₁ = (v.1 ≫ (hF κ' κ).toImage) ≫ cOne κ' κ := fun v =>
        (Category.assoc _ _ _).trans ((congrArg (v.1 ≫ ·) (tOne κ' κ)).symm.trans (Category.assoc _ _ _).symm)
      rw [e, e, hI]
    have hf : v₁.1 ≫ pullback.fst κ'.c₂ κ.c₁ = v₂.1 ≫ pullback.fst κ'.c₂ κ.c₁ := by
      apply (cancel_mono (pullback.lift κ'.c₁ κ'.c₂ κ'.o)).1
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst]; simpa only [Category.assoc] using h1
      · simp only [Category.assoc, pullback.lift_snd]
        simpa only [Category.assoc] using v₁.mid.trans ((congrArg Subtype.val (congrArg Prod.snd hv)).trans v₂.mid.symm)
    exact Subtype.ext (pullback.hom_ext hf hs)
  have hsupp : Function.support G ⊆ Set.range Φ := by
    rintro ⟨a, x'⟩ hG
    have hne : ρ x x' * ρ' x' a.tg ≠ 0 := fun h0 => hG (by simp only [G, h0, Int.cast_zero, zero_smul])
    have hρ : ρ x x' ≠ 0 := left_ne_zero_of_mul hne
    have hρ' : ρ' x' a.tg ≠ 0 := right_ne_zero_of_mul hne
    have hx' : x'.pt ∈ s'.L := by
      by_contra hc; exact hρ (hL x hx x' hc)
    obtain ⟨b, hb₂, hb₁⟩ : ∃ b : Sp (ResidueField O) ⟶ κ.C, b ≫ κ.c₂ = x.1 ∧ b ≫ κ.c₁ = x'.1 := by
      by_contra hc; exact hρ (h.1 x hx x' hx' hc)
    have htgL : a.tg.pt ∈ s''.L := a.2.choose_spec.1
    obtain ⟨b', hb'₂, hb'₁⟩ : ∃ b' : Sp (ResidueField O) ⟶ κ'.C, b' ≫ κ'.c₂ = x'.1 ∧ b' ≫ κ'.c₁ = a.tg.1 := by
      by_contra hc; exact hρ' (h'.1 x' hx' a.tg htgL hc)
    let v₀ : Sp (ResidueField O) ⟶ CorrespondenceFibreProduct₂ κ' κ := pullback.lift b' b (hb'₂.trans hb₁.symm)
    have e₂ : v₀ ≫ fTwo κ' κ = x.1 := by simp only [v₀, fTwo, pullback.lift_snd_assoc, hb₂]
    have e₁ : v₀ ≫ fOne κ' κ = a.tg.1 := by simp only [v₀, fOne, pullback.lift_fst_assoc, hb'₁]
    have hv₀L : fOne κ' κ (v₀ (closedPoint _)) ∈ s''.L := (congrArg (· ∈ s''.L) (ap e₁ (closedPoint _))).mpr htgL
    let v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x) := ⟨v₀, e₂, hv₀L,
      pullback.lift v₀ (𝟙 _) (by rw [e₂, Category.id_comp]), pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
    refine ⟨v, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      show v₀ ≫ (hF κ' κ).toImage = a.1
      apply (cancel_mono (hF κ' κ).imageι).1
      rw [Category.assoc, Scheme.Hom.toImage_imageι]
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (v₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (e₁.trans (Category.assoc _ _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (v₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
          (e₂.trans (a.2.choose.symm.trans (Category.assoc _ _ _).symm)))
    · apply Subtype.ext
      show (v₀ ≫ pullback.snd κ'.c₂ κ.c₁) ≫ κ.c₁ = x'.1
      rw [pullback.lift_snd, hb₁]
  have hfin : (Function.support G).Finite := by
    have := hB
    refine (Set.finite_univ.prod (ρ x).support.finite_toSet).subset fun q hq => ⟨trivial, ?_⟩
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0; exact hq (by simp only [G, h0, zero_mul, Int.cast_zero, zero_smul])
  calc ∑ᶠ v : FibreProductFibre κ' κ x (gF κ' κ x) (pF κ' κ x), ((ρ x v.middleTarget * ρ' v.middleTarget v.tgO : ℤ) : Λ) • f (img κ' κ x pbc hφ hb v)
      = ∑ᶠ v, G (Φ v) := finsum_congr fun v => by simp only [G, Φ, htg v]
    _ = ∑ᶠ q ∈ Set.range Φ, G q := (finsum_mem_range hinj).symm
    _ = ∑ᶠ q, G q := by rw [finsum_mem_def, Set.indicator_eq_self.2 hsupp]
    _ = ∑ᶠ a, ∑ᶠ x', G (a, x') := finsum_curry G hfin
    _ = _ := finsum_congr fun a => by
      rw [finsum_eq_sum_of_support_subset (s := (ρ x).support) _ (fun x' hx' =>
        Finsupp.mem_support_iff.2 fun h0 => hx' (by simp only [G, h0, zero_mul, Int.cast_zero, zero_smul])),
        ]
      simp only [G]
      rw [← Finset.sum_smul]
      congr 1
      rw [lin, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum, Int.cast_sum]
      rfl
end
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s)
theorem wtSum_of (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (h' : κ'.IsWt ρ') (h : κ.IsWt ρ)
    (hL : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) (hw : WtF κ' κ ρ' ρ)
    (hα : (fibreProductPush κ' κ).comp (alphaI κ' κ) (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0) =
      (cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0))
    (pbc : UniversalPushforwardBaseChange Λ (cTwo κ' κ)) (hφ : (imagePush κ' κ).IsPush) :
    CompositeCutCorrespondence.WtSum (kap κ' κ pbc hφ) fun x => lin ρ' (ρ x) := by
  intro x hx G' g' p' J' P' φ' ψ χ hb τ' hτ w
  rw [tau_eq κ' κ x hb τ' hτ, ← aa (compositeFunctionalAtPoint κ' κ x) (mX κ' κ x hb) w (Category.id_comp _),
    hw x hx (fibreProductPushAtPoint κ' κ x) (DerivedArrowOver.cartesianArrow (gF κ' κ x) (kF κ' κ)) (DerivedArrowOver.cartesianArrow x.1 (pushPullOfSecondComplex κ' κ)) (fibreProductPushAtPoint_isBC κ' κ x) (compositeFunctionalAtPoint κ' κ x)
      (compositeFunctionalAtPoint_comp κ' κ x) ((mX κ' κ x hb).act w 0)]
  rw [← regroup κ' κ x pbc hφ ρ' ρ h' h hL hx hb]
  exact finsum_congr fun v => by rw [val_img κ' κ x pbc hφ hb hα w v]
end WeightSumRegrouping
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeWeightProof
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CompositeOperator CompositeFrame ImageFrameValues WeightSumRegrouping
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {l : ℕ}
theorem alpha_spec {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
    (κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s') (κ : CutCohomologicalCorrespondence Λ A' A s' s) (hB'' : Bdd (s''.ob (A''.Ψ Λ))) :
    (fibreProductPush κ' κ).comp (alphaI κ' κ) (fTwo κ' κ) 0 (Category.comp_id _) (add_zero 0) =
      (cartesianToImage κ' κ).comp (imagePush κ' κ) (fTwo κ' κ) 0 (tTwo κ' κ) (add_zero 0) := by
  have hK' : Bdd ((derivedEtalePullback Λ κ'.c₁).obj (s''.ob (A''.Ψ Λ))) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hB''
  have hQ : Bdd ((derivedEtalePullback Λ κ.c₁).obj κ'.P) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (κ'.hφ.bdd hK')
  have hF : (fibreProductBaseChange κ' κ).IsPush := κ'.pbc.baseChangeAlong_of_properBaseChange κ.c₁ _ _ _ _ (fibreProductBaseChange_isBC κ' κ) hK' κ'.hφ
  have hQp : (fibreProductPush κ' κ).IsPush := DerivedArrowOver.IsPush.comp hF (derivedPushArrow_push _ hQ) rfl (add_zero 0)
  exact Classical.epsilon_spec (hQp.ex_c3 (Category.comp_id _) (add_zero 0) _)
theorem compWt (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hW : CompWtF Λ l) : CompWt Λ l := by
  intro O K _ _ _ _ _ hl hLf A'' A' A s'' s' s κ' κ h1 h2 h3 h4 h5 pbc hφ ρ' ρ hw' hw hL
  exact wtSum_of κ' κ ρ' ρ hw' hw hL (hW O K hl hLf A'' A' A s'' s' s κ' κ h1 h2 h3 h4 h5 ρ' ρ hw' hw hL)
    (alpha_spec κ' κ (CorrespondenceActionVanishing.bdd_ob_nearbyCycles hP s'' ((hM O K hl hLf).1 A'').2.2.1)) pbc hφ
end CompositeWeightProof
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem rlComp_of_compWtF {k : ℕ} [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hW : FibreProductWeightStatements.CompWtF Λ l) : RealisationComposition Λ l :=
  rlComp_of_compWt (k := k) hP hM (CompositeWeightProof.compWt hP hM hW)
end NearbyCycles
end
end
