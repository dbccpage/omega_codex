import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.GenericPointSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FiniteMorphismPoints
open IntegralModel₂

theorem finite_pts {E Y : SmallScheme₂} (f : E ⟶ Y) [IsFinite f] {K : Type} [Field K] [IsAlgClosed K] (y : Sp K ⟶ Y) :
    {x : Sp K ⟶ E | x ≫ f = y}.Finite := by
  have hfin : Finite (pullback f y : SmallScheme₂) := by
    have h1 := (pullback.snd f y).finite_preimage_singleton (closedPoint K)
    exact Set.finite_univ_iff.mp (h1.subset fun p _ ↦ Subsingleton.elim _ _)
  have hcl : Finite (closedPoints (pullback f y : SmallScheme₂)) := Set.toFinite _ |>.to_subtype
  let F : {x : Sp K ⟶ E // x ≫ f = y} → {p : Sp (K) ⟶ pullback f y // p ≫ pullback.snd f y = 𝟙 _} :=
    fun x ↦ ⟨pullback.lift x.1 (𝟙 _) (by rw [x.2, Category.id_comp]), pullback.lift_snd _ _ _⟩
  have hF : Function.Injective F := by
    intro x₁ x₂ h
    apply Subtype.ext
    have := congrArg (fun p ↦ p.1 ≫ pullback.fst f y) h
    simp only [F] at this
    rwa [pullback.lift_fst, pullback.lift_fst] at this
  have : Finite {p : Sp (K) ⟶ pullback f y // p ≫ pullback.snd f y = 𝟙 _} :=
    Finite.of_equiv _ (pointEquivClosedPoint (pullback.snd f y)).symm
  have : Finite {x : Sp K ⟶ E // x ≫ f = y} := Finite.of_injective F hF
  exact Set.finite_coe_iff.mp this

theorem lift_pt {E X : SmallScheme₂} (e : E ⟶ X) [IsFinite e] [Surjective e] {K : Type} [Field K] [IsAlgClosed K]
    (u : Sp K ⟶ X) : ∃ x : Sp K ⟶ E, x ≫ e = u := by
  have : CompactSpace (pullback e u : SmallScheme₂) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd e u)
  obtain ⟨p, -⟩ := (pullback.snd e u).surjective (closedPoint K)
  obtain ⟨q, -, hq⟩ := IsClosed.exists_closed_singleton (X := (pullback e u : SmallScheme₂)) isClosed_univ ⟨p, trivial⟩
  refine ⟨pointOfClosedPoint (pullback.snd e u) q hq ≫ pullback.fst e u, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]

end FiniteMorphismPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IntegralPointsOfModels
open IntegralModel₂ FiniteMorphismPoints
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem g_open (A : IntegralModel₂ O K) : IsOpenImmersion A.g := by
  have := (inferInstance : Trait O K).op
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance

omit [Trait O K] in
theorem gen_g {A : IntegralModel₂ O K} (z : A.Pt) : z.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ z.1 :=
  A.sq.lift_fst _ _ _

theorem gen_map {A B : IntegralModel₂ O K} (z : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) (d : A.G ⟶ B.G)
    (w : d ≫ B.g = A.g ≫ a) : (z.map a h).gen = z.gen ≫ d := by
  have := g_open B
  rw [← cancel_mono B.g, Category.assoc, w, ← Category.assoc, gen_g, gen_g, Category.assoc]
  rfl

theorem red_map {A B : IntegralModel₂ O K} (z : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (z.map a h).red.pt = a z.red.pt := by
  simp only [Pt.red, Pt.map, SpecialFibrePoints₂.pt]
  rw [← Category.assoc]; rfl

omit [Trait O K] in
theorem isFinite_and_isFinite_of_isPullback {C A : IntegralModel₂ O K} (c : C.M ⟶ A.M) [IsProper c] (d : C.G ⟶ A.G) (hpb : IsPullback C.g d c A.g)
    {E : SmallScheme₂} (e : E ⟶ C.G) [Surjective e] [IsFinite (e ≫ d)] : IsFinite d ∧ IsFinite e := by
  have : IsProper d := MorphismProperty.of_isPullback (P := @IsProper) hpb inferInstance
  have : LocallyQuasiFinite d := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton d fun y ↦ ?_
    refine (((e ≫ d).finite_preimage_singleton y).image e).subset ?_
    intro x hx
    obtain ⟨x', rfl⟩ := e.surjective x
    exact ⟨x', by simpa [Scheme.Hom.comp_apply] using hx, rfl⟩
  have : IsFinite d := .of_isProper_of_locallyQuasiFinite d
  exact ⟨this, IsFinite.of_comp e d⟩

theorem quasiCompactSeparated_of_isFinite {E X : SmallScheme₂} (f : E ⟶ X) [IsFinite f] [IsQuasiCompactSeparated X] : IsQuasiCompactSeparated E :=
  ⟨QuasiCompact.compactSpace_of_compactSpace f, ⟨by rw [← terminal.comp_from f]; infer_instance⟩⟩

def ValuativeLiftingOfProper (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] : Prop :=
  ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) [IsProper a] (h : a ≫ A.f = A'.f) (y : A.Pt) (x : Sp K ⟶ A'.G),
    x ≫ A'.g ≫ a = y.gen ≫ A.g → ∃! z : A'.Pt, z.gen = x ∧ z.map a h = y

variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)

theorem pt_of (hv : ValuativeLiftingOfProper O K) {y : A.Pt} (x : Sp K ⟶ γ.E) (h2 : x ≫ γ.e ≫ γ.d₂ = y.gen) :
    ∃ z : γ.C.Pt, z.gen = x ≫ γ.e ∧ z.map γ.c₂ γ.o₂ = y := by
  refine (hv γ.C A γ.c₂ γ.o₂ y (x ≫ γ.e) ?_).exists
  rw [← h2, ← γ.w₂]; simp only [Category.assoc]

theorem rel_iff (hv : ValuativeLiftingOfProper O K) (hinj : Function.Injective (Pt.gen : A'.Pt → _)) [IsFinite γ.e] [IsAlgClosed K]
    (y' : A'.Pt) (y : A.Pt) :
    γ.Rel y' y ↔ ∃ x : Sp K ⟶ γ.E, x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen := by
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨x, hx⟩ := lift_pt γ.e z.gen
    refine ⟨x, ?_, ?_⟩
    · rw [← Category.assoc, hx, ← gen_map z γ.c₁ γ.o₁ γ.d₁ γ.w₁, h1]
    · rw [← Category.assoc, hx, ← gen_map z γ.c₂ γ.o₂ γ.d₂ γ.w₂, h2]
  · rintro ⟨x, h1, h2⟩
    obtain ⟨z, hz1, hz2⟩ := pt_of γ hv x h2
    refine ⟨z, hinj ?_, hz2⟩
    rw [gen_map z γ.c₁ γ.o₁ γ.d₁ γ.w₁, hz1, Category.assoc, h1]

end IntegralPointsOfModels
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceCountOperator
open IntegralModel₂ FiniteMorphismPoints IntegralPointsOfModels
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)

theorem finite_correspondence_points_over [IsFinite γ.d₂] [IsAlgClosed K] (hinj : Function.Injective (Pt.gen : γ.C.Pt → _)) (y : A.Pt) :
    {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite := by
  refine Set.Finite.of_finite_image ((finite_pts γ.d₂ y.gen).subset ?_) hinj.injOn
  rintro _ ⟨z, hz, rfl⟩
  change z.gen ≫ γ.d₂ = y.gen
  rw [← gen_map z γ.c₂ γ.o₂ γ.d₂ γ.w₂, hz]

omit [Trait O K] in
open scoped Classical in
theorem hecke_single_apply (y : A.Pt) (y' : A'.Pt) (hfin : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) :
    γ.hk (Finsupp.single y 1) y' =
      ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, if z.1.map γ.c₁ γ.o₁ = y' then γ.wt z.1 else 0 := by
  have : Finite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} := hfin.to_subtype
  simp only [WeightedCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
  have := Fintype.ofFinite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

open scoped Classical in
theorem hk_eq (hv : ValuativeLiftingOfProper O K) (hinj : ∀ B : IntegralModel₂ O K, Function.Injective (Pt.gen : B.Pt → _)) [IsFinite γ.d₂]
    [IsAlgClosed K] (y' : A'.Pt) (y : A.Pt) :
    γ.hk (Finsupp.single y 1) y' = ∑ᶠ x : {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen},
      γ.w (x.1 (closedPoint K)) := by
  have hZ := finite_correspondence_points_over γ (hinj _) y
  rw [hecke_single_apply γ y y' hZ]
  have : Finite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} := hZ.to_subtype
  have : Finite {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen} :=
    ((finite_pts (γ.e ≫ γ.d₂) y.gen).subset fun x hx ↦ hx.2).to_subtype
  let π : {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen} →
      {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} :=
    fun x ↦ ⟨(pt_of γ hv x.1 x.2.2).choose, (pt_of γ hv x.1 x.2.2).choose_spec.2⟩
  have hπ : ∀ x, (π x).1.gen = x.1 ≫ γ.e := fun x ↦ (pt_of γ hv x.1 x.2.2).choose_spec.1
  have := Fintype.ofFinite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}
  have := Fintype.ofFinite {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen}
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise π]
  refine Fintype.sum_congr _ _ fun z ↦ ?_
  split_ifs with hz
  · let eqv : {x // π x = z} ≃ {x : Sp K ⟶ γ.E // x ≫ γ.e = z.1.gen} :=
      { toFun := fun x ↦ ⟨x.1.1, by rw [← hπ, x.2]⟩
        invFun := fun x ↦ ⟨⟨x.1, by rw [← Category.assoc, x.2, ← gen_map _ γ.c₁ γ.o₁ γ.d₁ γ.w₁, hz],
          by rw [← Category.assoc, x.2, ← gen_map _ γ.c₂ γ.o₂ γ.d₂ γ.w₂, z.2]⟩,
          Subtype.ext (hinj _ (by rw [hπ]; exact x.2))⟩
        left_inv := fun x ↦ rfl
        right_inv := fun x ↦ rfl }
    rw [WeightedCorrespondence.wt, ← finsum_eq_sum_of_fintype]
    exact (finsum_comp_equiv eqv).symm
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨x, hx⟩ -
    exfalso
    apply hz
    rw [← hx]
    exact hinj _ (by rw [gen_map _ γ.c₁ γ.o₁ γ.d₁ γ.w₁, hπ, Category.assoc, x.2.1])

end CorrespondenceCountOperator
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AdmissibleOfGenericPoints
open IntegralModel₂ IntegralPointsOfModels
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K}

omit [Trait O K] in
theorem map_notMem_specialFibre {C B : IntegralModel₂ O K} (c : C.M ⟶ B.M) (d : C.G ⟶ B.G) (w : d ≫ B.g = C.g ≫ c) (z : C.M)
    (hz : z ∉ C.sp) : c z ∉ B.sp := by
  simp only [IntegralModel₂.sp, Set.mem_compl_iff, not_not] at hz ⊢
  obtain ⟨u, rfl⟩ := hz
  refine ⟨d u, ?_⟩
  have e := congrArg (fun f : C.G ⟶ B.M ↦ f u) w
  simpa [Scheme.Hom.comp_apply] using e

theorem adm_of (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M)
    (hex : ∀ S : Set γ.C.M, IsLocallyClosed S → S ⊆ γ.C.sp → S.Nonempty → ∃ z : γ.C.Pt, z.red.pt ∈ S)
    (hF : s.F ⊆ A.sp) (hY : A'.spᶜ ⊆ s'.Y) (hT : s.t.T ⊆ A.sp) (hT' : s.t.T' ⊆ A.sp)
    (H : ∀ y' y, γ.Rel y' y → (y.red.pt ∈ s.F → y'.red.pt ∈ s'.F) ∧ (y.red.pt ∈ s.Y → y'.red.pt ∉ s'.F →
      y'.red.pt ∈ s'.Y ∧ (y.red.pt ∈ s.t.T → y'.red.pt ∈ s'.t.T) ∧ (y.red.pt ∈ s.t.T' → y'.red.pt ∈ s'.t.T'))) :
    γ.Adm s' s := by
  have key : ∀ S : Set γ.C.M, IsLocallyClosed S → S ⊆ γ.C.sp → (∀ z : γ.C.Pt, z.red.pt ∉ S) → ∀ z, z ∉ S :=
    fun S hS hsp hno z hz ↦ by
      obtain ⟨z0, hz0⟩ := hex S hS hsp ⟨z, hz⟩
      exact hno z0 hz0
  have g₁ := map_notMem_specialFibre γ.c₁ γ.d₁ γ.w₁
  have g₂ := map_notMem_specialFibre γ.c₂ γ.d₂ γ.w₂
  have oY := (s.Y.isOpen.preimage γ.c₂.continuous).isLocallyClosed
  have oF := (s'.cF.preimage γ.c₁.continuous).isOpen_compl.isLocallyClosed
  intro z
  refine ⟨fun hz ↦ ?_, fun hz hnF ↦ ⟨?_, fun h3 ↦ ?_, fun h4 ↦ ?_⟩⟩
  · change γ.c₂ z ∈ s.F at hz
    by_contra hn
    refine key {z | γ.c₂ z ∈ s.F ∧ γ.c₁ z ∉ s'.F} ?_ ?_ ?_ z ⟨hz, hn⟩
    · exact (s.cF.preimage γ.c₂.continuous).isLocallyClosed.inter oF
    · rintro w ⟨h1, -⟩
      by_contra hw
      exact g₂ w hw (hF h1)
    · rintro z0 ⟨h1, h2⟩
      rw [← red_map z0 γ.c₂ γ.o₂] at h1
      rw [← red_map z0 γ.c₁ γ.o₁] at h2
      exact h2 ((H _ _ ⟨z0, rfl, rfl⟩).1 h1)
  · change γ.c₂ z ∈ s.Y at hz
    by_contra hn
    refine key {z | γ.c₂ z ∈ s.Y ∧ γ.c₁ z ∉ s'.F ∧ γ.c₁ z ∉ s'.Y} ?_ ?_ ?_ z ⟨hz, hnF, hn⟩
    · exact oY.inter (oF.inter (s'.Y.isOpen.isClosed_compl.preimage γ.c₁.continuous).isLocallyClosed)
    · rintro w ⟨-, -, h3⟩
      by_contra hw
      exact h3 (hY (g₁ w hw))
    · rintro z0 ⟨h1, h2, h3⟩
      rw [← red_map z0 γ.c₂ γ.o₂] at h1
      rw [← red_map z0 γ.c₁ γ.o₁] at h2 h3
      exact h3 ((H _ _ ⟨z0, rfl, rfl⟩).2 h1 h2).1
  · change γ.c₂ z ∈ s.Y at hz
    change γ.c₂ z ∈ s.t.T at h3
    by_contra hn
    refine key {z | γ.c₂ z ∈ s.Y ∧ γ.c₁ z ∉ s'.F ∧ γ.c₂ z ∈ s.t.T ∧ γ.c₁ z ∉ s'.t.T} ?_ ?_ ?_ z ⟨hz, hnF, h3, hn⟩
    · exact oY.inter (oF.inter ((s.t.cT.preimage γ.c₂.continuous).isLocallyClosed.inter
        (s'.t.cT.preimage γ.c₁.continuous).isOpen_compl.isLocallyClosed))
    · rintro w ⟨-, -, h3, -⟩
      by_contra hw
      exact g₂ w hw (hT h3)
    · rintro z0 ⟨h1, h2, h3, h4⟩
      rw [← red_map z0 γ.c₂ γ.o₂] at h1 h3
      rw [← red_map z0 γ.c₁ γ.o₁] at h2 h4
      exact h4 (((H _ _ ⟨z0, rfl, rfl⟩).2 h1 h2).2.1 h3)
  · change γ.c₂ z ∈ s.Y at hz
    change γ.c₂ z ∈ s.t.T' at h4
    by_contra hn
    refine key {z | γ.c₂ z ∈ s.Y ∧ γ.c₁ z ∉ s'.F ∧ γ.c₂ z ∈ s.t.T' ∧ γ.c₁ z ∉ s'.t.T'} ?_ ?_ ?_ z ⟨hz, hnF, h4, hn⟩
    · exact oY.inter (oF.inter ((s.t.cT'.preimage γ.c₂.continuous).isLocallyClosed.inter
        (s'.t.cT'.preimage γ.c₁.continuous).isOpen_compl.isLocallyClosed))
    · rintro w ⟨-, -, h3, -⟩
      by_contra hw
      exact g₂ w hw (hT' h3)
    · rintro z0 ⟨h1, h2, h3, h4⟩
      rw [← red_map z0 γ.c₂ γ.o₂] at h1 h3
      rw [← red_map z0 γ.c₁ γ.o₁] at h2 h4
      exact h4 (((H _ _ ⟨z0, rfl, rfl⟩).2 h1 h2).2.2 h3)

end AdmissibleOfGenericPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ FiniteMorphismPoints IntegralPointsOfModels CorrespondenceCountOperator AdmissibleOfGenericPoints
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem gcPt (a : ModelBasicProperties Λ l) : GcPt l := by
  intro O K _ _ _ _ _ hl hL A' A γ
  obtain ⟨h1, h2, -, hv⟩ := a O K hl hL
  have : IsAlgClosed K := Trait.cl (O := O)
  have hinj : ∀ B : IntegralModel₂ O K, Function.Injective (Pt.gen : B.Pt → _) := fun B ↦ (h1 B).2.2.2.2.2.2.1
  obtain ⟨f₁, fe⟩ := isFinite_and_isFinite_of_isPullback γ.c₁ γ.d₁ ((h2 γ.C A' γ.c₁ γ.d₁ γ.w₁).2 γ.o₁).1 γ.e
  obtain ⟨f₂, -⟩ := isFinite_and_isFinite_of_isPullback γ.c₂ γ.d₂ ((h2 γ.C A γ.c₂ γ.d₂ γ.w₂).2 γ.o₂).1 γ.e
  have : IsQuasiCompactSeparated A.G := (h1 A).2.1
  refine ⟨f₁, f₂, fe, quasiCompactSeparated_of_isFinite (γ.e ≫ γ.d₂), rel_iff γ hv (hinj _), fun y ↦ ⟨finite_pts _ _, fun x hx ↦ ?_⟩,
    fun y' y ↦ hk_eq γ hv hinj y' y⟩
  obtain ⟨z, hz1, -⟩ := pt_of γ hv x hx
  refine ⟨z.map γ.c₁ γ.o₁, show x ≫ γ.e ≫ γ.d₁ = (z.map γ.c₁ γ.o₁).gen by rw [gen_map z γ.c₁ γ.o₁ γ.d₁ γ.w₁, hz1, Category.assoc], fun y'' hy'' ↦ hinj _ ?_⟩
  rw [← hy'', gen_map z γ.c₁ γ.o₁ γ.d₁ γ.w₁, hz1, Category.assoc]

theorem hecke_flip_and_support (a : ModelBasicProperties Λ l) : ForallTraits l fun O K _ _ _ _ ↦ ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A),
    (∀ y, {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) ∧
    (∀ y y', γ.hk (Finsupp.single y 1) y' = γ.kh (Finsupp.single y' 1) y) ∧
    (∀ y y', γ.hk (Finsupp.single y 1) y' ≠ 0 → γ.Rel y' y) ∧ γ.flip.hk = γ.kh := by
  intro O K _ _ _ _ _ hl hL A' A γ
  obtain ⟨h1, h2, -, hv⟩ := a O K hl hL
  have : IsAlgClosed K := Trait.cl (O := O)
  have hinj : ∀ B : IntegralModel₂ O K, Function.Injective (Pt.gen : B.Pt → _) := fun B ↦ (h1 B).2.2.2.2.2.2.1
  obtain ⟨f₁, fe⟩ := isFinite_and_isFinite_of_isPullback γ.c₁ γ.d₁ ((h2 γ.C A' γ.c₁ γ.d₁ γ.w₁).2 γ.o₁).1 γ.e
  obtain ⟨f₂, -⟩ := isFinite_and_isFinite_of_isPullback γ.c₂ γ.d₂ ((h2 γ.C A γ.c₂ γ.d₂ γ.w₂).2 γ.o₂).1 γ.e
  have hflip : γ.flip.hk = γ.kh := rfl
  have : IsFinite γ.flip.d₂ := f₁
  refine ⟨finite_correspondence_points_over γ (hinj _), fun y y' ↦ ?_, fun y y' hne ↦ ?_, hflip⟩
  · rw [← hflip, hk_eq γ hv hinj y' y, hk_eq γ.flip hv hinj y y']
    exact (finsum_comp_equiv (Equiv.subtypeEquivRight fun x ↦ and_comm)).symm
  · by_contra hR
    apply hne
    rw [rel_iff γ hv (hinj _)] at hR
    simp only [not_exists, not_and] at hR
    rw [hk_eq γ hv hinj y' y]
    have : IsEmpty {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen} :=
      ⟨fun x ↦ hR x.1 x.2.1 x.2.2⟩
    exact finsum_of_isEmpty _

theorem admissible_of_points (a : ModelBasicProperties Λ l) : ForallTraits l fun O K _ _ _ _ ↦
    ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), s.F ⊆ A.sp → s'.F ⊆ A'.sp → A'.spᶜ ⊆ s'.Y →
    s.t.T ⊆ A.sp → s.t.T' ⊆ A.sp →
    (∀ y' y, γ.Rel y' y → (y.red.pt ∈ s.F → y'.red.pt ∈ s'.F) ∧ (y.red.pt ∈ s.Y → y'.red.pt ∉ s'.F →
      y'.red.pt ∈ s'.Y ∧ (y.red.pt ∈ s.t.T → y'.red.pt ∈ s'.t.T) ∧ (y.red.pt ∈ s.t.T' → y'.red.pt ∈ s'.t.T'))) →
    γ.Adm s' s := by
  intro O K _ _ _ _ _ hl hL A' A γ s' s hF _ hY hT hT' H
  exact adm_of γ s' s ((a O K hl hL).1 γ.C).2.2.2.2.2.2.2.2 hF hY hT hT' H

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreRange₂

theorem mem_range_specMap_iff_eq_bot (O K : Type) [CommRing O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K))
    (q : Sp O) : q ∈ Set.range (specMapOfRingHom₂ (algebraMap O K)).base ↔ q.asIdeal = ⊥ := by
  constructor
  · rintro ⟨s, rfl⟩
    show s.asIdeal.comap (algebraMap O K) = ⊥
    rw [@Ideal.eq_bot_of_prime _ _ s.asIdeal s.isPrime]
    exact (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun a ha => hinj (by rw [ha, map_zero])
  · intro hq
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    show (⊥ : Ideal K).comap (algebraMap O K) = q.asIdeal
    rw [hq]
    exact (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun a ha => hinj (by rw [ha, map_zero])

theorem genFib {O K : Type} [CommRing O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K))
    (A : IntegralModel₂ O K) (q : A.M) : q ∈ Set.range A.g.base ↔ (A.f.base q).asIdeal = ⊥ := by
  have e := A.sq.isoPullback_hom_fst
  have hr : Set.range A.g.base = Set.range (pullback.fst A.f (specMapOfRingHom₂ (algebraMap O K))).base := by
    ext r
    constructor
    · rintro ⟨r', rfl⟩
      refine ⟨A.sq.isoPullback.hom.base r', ?_⟩
      rw [← Scheme.Hom.comp_apply, e]
    · rintro ⟨r', rfl⟩
      refine ⟨A.sq.isoPullback.inv.base r', ?_⟩
      rw [← A.sq.isoPullback_inv_fst, Scheme.Hom.comp_apply]
  rw [hr]
  have := Scheme.Pullback.range_fst A.f (specMapOfRingHom₂ (algebraMap O K))
  rw [show Set.range (pullback.fst A.f (specMapOfRingHom₂ (algebraMap O K))).base =
    Set.range (pullback.fst A.f (specMapOfRingHom₂ (algebraMap O K))) from rfl, this]
  exact mem_range_specMap_iff_eq_bot O K hinj _

end GenericFibreRange₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ZigzagOperatorMap
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem le_rfl' {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem pre_le {X Y : SmallScheme₂} (g : Y ⟶ X) (s : TruncationPiece X) : (s.pre g).TruncationPieceLeOver g s := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem pre_comp_le {X Y Z : SmallScheme₂} {h : Z ⟶ Y} {g : Y ⟶ X} {k : Z ⟶ X} (hk : h ≫ g = k) (s : TruncationPiece X) :
    (s.pre k).TruncationPieceLeOver h (s.pre g) := by
  subst hk
  exact fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem exists_linearMap_zigzag_isOp_iff (p : PieceCalculus Λ) {X' X : SmallScheme₂} [IsQuasiCompactSeparated X] {K' : D Λ X'} {K : D Λ X} (ζ : CorrespondenceZigzag K' K) (s' : TruncationPiece X')
    (s : TruncationPiece X) (b : ℤ) : ∃ T : EtaleHypercohomology (s'.ob K') b →ₗ[Λ] EtaleHypercohomology (s.ob K) b, ∀ y z, ζ.IsOp s' s b y z ↔ z = T y := by
  have hp : (TruncationPiece.lo (s.pre ζ.a₂) s ζ.φ).IsPush := p.push s ζ.φ ζ.pbc ζ.bdd ζ.hφ
  let e := LinearEquiv.ofBijective ((TruncationPiece.lo (s.pre ζ.a₂) s ζ.φ).actLinearMap b b) (hp.acyc b b (zero_add b))
  refine ⟨(TruncationPiece.lo s s ζ.τ).actLinearMap b b ∘ₗ e.symm.toLinearMap ∘ₗ (TruncationPiece.lo (s.pre ζ.a₂) s' ζ.α).actLinearMap b b,
    fun y z => ⟨?_, ?_⟩⟩
  · rintro ⟨w, h1, h2⟩
    have hw : w = e.symm ((TruncationPiece.lo (s.pre ζ.a₂) s' ζ.α).act y b) := by
      rw [LinearEquiv.eq_symm_apply]; exact h1
    subst h2; rw [hw]; rfl
  · rintro rfl
    exact ⟨e.symm ((TruncationPiece.lo (s.pre ζ.a₂) s' ζ.α).act y b), e.apply_symm_apply _, rfl⟩
theorem zigzag_admissible_and_isOp_of_map (p : PieceCalculus Λ) {X' X : SmallScheme₂} {K' : D Λ X'} {K : D Λ X} (hK' : Bdd K') (hK : Bdd K)
    (ζ ζ' : CorrespondenceZigzag K' K) (h : ζ.C ⟶ ζ'.C) (h₁ : h ≫ ζ'.a₁ = ζ.a₁) (h₂ : h ≫ ζ'.a₂ = ζ.a₂) (β : DerivedArrowOver h 0 ζ.Q ζ'.Q)
    (χ : DerivedArrowOver (𝟙 X) 0 ζ.P ζ'.P) (e1 : β.comp ζ'.α ζ.a₁ 0 = ζ.α) (e2 : ζ.φ.comp χ ζ.a₂ 0 = β.comp ζ'.φ ζ.a₂ 0)
    (e3 : ζ.τ.comp χ (𝟙 X) 0 = ζ'.τ) (s' : TruncationPiece X') (s : TruncationPiece X) (ha : ζ'.Adm s' s) :
    ζ.Adm s' s ∧ ∀ b y z, ζ'.IsOp s' s b y z → ζ.IsOp s' s b y z := by
  have L1 : (s.pre ζ.a₂).TruncationPieceLeOver h (s.pre ζ'.a₂) := pre_comp_le h₂ s
  have hA : ζ.Adm s' s := by
    have := p.le_comp L1 ha
    rw [h₁] at this; exact this
  refine ⟨hA, fun b y z ⟨w', hw1, hw2⟩ => ⟨(TruncationPiece.lo s s χ).act w' b, ?_, ?_⟩⟩
  · have hP := ζ.hφ.bdd ζ.bdd
    have hP' := ζ'.hφ.bdd ζ'.bdd
    rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id ζ.a₂) (zero_add b) (zero_add b) (add_zero (0:ℤ)),
      p.comp ζ.a₂ (Category.comp_id ζ.a₂) (add_zero 0) ζ.φ χ (pre_le _ _) (le_rfl' s) ζ.bdd hP hP', e2,
      ← p.comp ζ.a₂ h₂ (add_zero 0) β ζ'.φ L1 (pre_le _ _) ζ.bdd ζ'.bdd hP',
      ← DerivedArrowOver.act_act _ _ _ h₂ (zero_add b) (zero_add b) (add_zero (0:ℤ)), hw1,
      DerivedArrowOver.act_act _ _ _ h₁ (zero_add b) (zero_add b) (add_zero (0:ℤ)),
      p.comp ζ.a₁ h₁ (add_zero 0) β ζ'.α L1 ha ζ.bdd ζ'.bdd hK', e1]
  · have hP := ζ.hφ.bdd ζ.bdd
    have hP' := ζ'.hφ.bdd ζ'.bdd
    rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 X)) (zero_add b) (zero_add b) (add_zero (0:ℤ)),
      p.comp (𝟙 X) (Category.comp_id (𝟙 X)) (add_zero 0) ζ.τ χ (le_rfl' s) (le_rfl' s) hK hP hP', e3, hw2]
end ZigzagOperatorMap
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ZigzagOfCorrespondence
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem bdd_done (X : SmallScheme₂) : Bdd (done Λ X) := bounded_single₂ _
theorem isTrace_genericTrace {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : γ.IsWeightedTrace Λ (γ.trG Λ) := by
  have hφ := derivedPushArrow_push (γ.e ≫ γ.d₂) (bdd_done (Λ := Λ) γ.E)
  obtain ⟨τE, hτ, -⟩ := exists_isTr (γ.e ≫ γ.d₂) hφ
  obtain ⟨η, hη⟩ := (hφ.bij (𝟙 A.G) (γ.e ≫ γ.d₂) (Category.comp_id _) 0 0 (add_zero 0)
    (chosenDerivedPush γ.d₂ (done Λ γ.C.G))).2 (((γ.weightClass Λ).comp (DerivedArrowOver.u γ.e) γ.e 0).comp (derivedPushArrow γ.d₂ _) (γ.e ≫ γ.d₂) 0)
  exact Classical.epsilon_spec (p := γ.IsWeightedTrace Λ) ⟨τE.comp η (𝟙 A.G) 0, _, derivedPushArrow _ _, τE, η, hφ, hτ, hη, rfl⟩
theorem chi_push {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hC : (γ.C.Ψ Λ).IsGE 0) (hCφ : (γ.C.φΨ Λ).IsPush)
    (χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ))
    (h : (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0) :
    χ.IsPush := by
  have h1 : ((γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) (γ.C.g ≫ γ.c₂) 0).IsPush :=
    DerivedArrowOver.IsPush.comp hCφ (derivedPushArrow_push _ ⟨0, hC⟩) rfl (add_zero 0)
  rw [← h] at h1
  exact DerivedArrowOver.IsPush.of_comp γ.w₂ (add_zero 0) h1 (derivedPushArrow_push _ (bdd_done _))
theorem exists_chi {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) :
    ∃ χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ),
      (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0 :=
  ((derivedPushArrow_push γ.d₂ (bdd_done (Λ := Λ) _)).bij A.g (γ.C.g ≫ γ.c₂) γ.w₂ 0 0 (add_zero 0) (γ.PP Λ)).2 _
theorem tr_spec {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hC : (γ.C.Ψ Λ).IsGE 0) (hCφ : (γ.C.φΨ Λ).IsPush)
    (hAφ : (A.φΨ Λ).IsPush) : ∃ χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ), χ.IsPush ∧
      (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0 ∧
      (A.φΨ Λ).comp (γ.tr Λ) A.g 0 = (γ.trG Λ).comp χ A.g 0 := by
  obtain ⟨χ, hχ⟩ := exists_chi (Λ := Λ) γ
  obtain ⟨τ, hτ⟩ := (hAφ.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) (γ.PP Λ)).2
    ((γ.trG Λ).comp χ A.g 0)
  have := Classical.epsilon_spec (p := fun τ : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (γ.PP Λ) =>
    ∃ χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ),
      (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0 ∧
      (A.φΨ Λ).comp τ A.g 0 = (γ.trG Λ).comp χ A.g 0) ⟨τ, χ, hχ, hτ⟩
  obtain ⟨χ', h1, h2⟩ := this
  exact ⟨χ', chi_push γ hC hCφ χ' h1, h1, h2⟩
def zigzagOfWeightedCorrespondence {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hC : (γ.C.Ψ Λ).IsGE 0) :
    CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ) where
  C := γ.C.M
  a₁ := γ.c₁
  a₂ := γ.c₂
  pbc := hp
  Q := γ.C.Ψ Λ
  bdd := ⟨0, hC⟩
  α := psi Λ γ.c₁ γ.d₁ γ.w₁
  P := γ.PP Λ
  φ := derivedPushArrow γ.c₂ _
  hφ := derivedPushArrow_push _ ⟨0, hC⟩
  τ := γ.tr Λ
theorem op_spec (p : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hC : (γ.C.Ψ Λ).IsGE 0)
    (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (b : ℤ) (y : HS Λ A' s' b) (z : HS Λ A s b) :
    γ.IsOp Λ s' s b y z ↔ z = γ.op Λ s' s b y := by
  obtain ⟨T, hT⟩ := ZigzagOperatorMap.exists_linearMap_zigzag_isOp_iff p (zigzagOfWeightedCorrespondence γ hp hC) s' s b
  have e : ∀ y z, γ.IsOp Λ s' s b y z ↔ z = T y := hT
  have hop : ∀ y, γ.IsOp Λ s' s b y (γ.op Λ s' s b y) :=
    Classical.epsilon_spec (p := fun T : HS Λ A' s' b →ₗ[Λ] HS Λ A s b => ∀ y, γ.IsOp Λ s' s b y (T y))
      ⟨T, fun y => (e y (T y)).2 rfl⟩
  rw [e, (e y _).1 (hop y)]
end ZigzagOfCorrespondence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TraceComparison
variable {Λ : Type} [CommRing Λ]
theorem u_id_eq (X : SmallScheme₂) : DerivedArrowOver.u (Λ := Λ) (𝟙 X) = DerivedArrowOver.id _ := DerivedArrowOver.cst_id _
theorem tr_cmp (t : TraceProperties Λ) {E Y : SmallScheme₂} (c : E ⟶ Y) [IsFinite c] [Etale c] {P P' : D Λ Y}
    {φ : DerivedArrowOver c 0 (done Λ E) P} {φ' : DerivedArrowOver c 0 (done Λ E) P'} (hφ : φ.IsPush) (hφ' : φ'.IsPush)
    {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P} {τ' : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P'} (hτ : IsTr φ τ) (hτ' : IsTr φ' τ') :
    ∃ ι : DerivedArrowOver (𝟙 Y) 0 P P', φ.comp ι (𝟙 E ≫ c) 0 (by simp) = (DerivedArrowOver.u (𝟙 E)).comp φ' (𝟙 E ≫ c) 0 ∧
      τ.comp ι (𝟙 Y) 0 = τ' := by
  obtain ⟨ι, hι⟩ := (hφ.bij (𝟙 Y) (𝟙 E ≫ c) (by simp) 0 0 (add_zero 0) P').2
    ((DerivedArrowOver.u (𝟙 E)).comp φ' (𝟙 E ≫ c) 0)
  have hu : (DerivedArrowOver.u (Λ := Λ) (𝟙 E)).IsPush := by
    rw [DerivedArrowOver.isPush_iff_isCartesianOfDegree]; exact DerivedArrowOver.cst_isCartesianOfDegree _
  have hιp : ι.IsPush := by
    have : ((DerivedArrowOver.u (𝟙 E)).comp φ' (𝟙 E ≫ c) 0).IsPush := DerivedArrowOver.IsPush.comp hu hφ' rfl (add_zero 0)
    rw [← hι] at this
    exact DerivedArrowOver.IsPush.of_comp _ (add_zero 0) this hφ
  have hιc : ι.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 hιp
  obtain ⟨τ'', h''⟩ := (hιc.bij (𝟙 Y) (𝟙 Y) (by simp) 0 0 (add_zero 0) (done Λ Y)).2
    ((DerivedArrowOver.u (𝟙 Y)).comp τ' (𝟙 Y) 0)
  have hbc : IsBC φ φ' (DerivedArrowOver.u (𝟙 E)) ι := ⟨IsPullback.id_horiz c, DerivedArrowOver.cst_isCartesianOfDegree _, hιc, hι⟩
  have htr : IsTr φ τ'' := t.1 φ' φ ι τ' τ'' hbc h'' hτ'
  have e : τ'' = τ := (exists_isTr c hφ).unique htr hτ
  refine ⟨ι, hι, ?_⟩
  rw [← e]; refine h''.trans ?_; rw [u_id_eq, DerivedArrowOver.id_comp]
end TraceComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ZigzagCorrespondenceCommonCover
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem geoFib {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (ζ : CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ)) (hf : ζ.a₁ ≫ A'.f = ζ.a₂ ≫ A.f)
    (k : γ.E ⟶ ζ.C) (hk₁ : k ≫ ζ.a₁ = (γ.e ≫ γ.d₁) ≫ A'.g) (hk₂ : k ≫ ζ.a₂ = (γ.e ≫ γ.d₂) ≫ A.g) :
    ∃ (C₁ : SmallScheme₂) (_ : IsQuasiCompactSeparated C₁) (h : C₁ ⟶ ζ.C) (h' : C₁ ⟶ γ.C.M) (k₁ : γ.E ⟶ C₁), UniversalPushforwardBaseChange Λ (h ≫ ζ.a₂) ∧
      h' ≫ γ.c₁ = h ≫ ζ.a₁ ∧ h' ≫ γ.c₂ = h ≫ ζ.a₂ ∧ k₁ ≫ h = k ∧ k₁ ≫ h' = γ.e ≫ γ.C.g := by
  have : IsQuasiCompactSeparated (pullback (pullback.lift ζ.a₁ ζ.a₂ hf) (pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm))) :=
    IsQuasiCompactSeparated.of_hom (pullback.fst _ _)
  have hc := pullback.condition (f := pullback.lift ζ.a₁ ζ.a₂ hf)
    (g := pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm))
  refine ⟨pullback (pullback.lift ζ.a₁ ζ.a₂ hf) (pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm)), this,
    pullback.fst _ _, pullback.snd _ _, pullback.lift k (γ.e ≫ γ.C.g) ?_, ?_, ?_, ?_,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [hk₁, ← γ.w₁, Category.assoc]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [hk₂, ← γ.w₂, Category.assoc]
  · exact UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) ζ.pbc
  · have := congrArg (· ≫ pullback.fst A'.f A.f) hc
    simp only [Category.assoc, pullback.lift_fst] at this
    exact this.symm
  · have := congrArg (· ≫ pullback.snd A'.f A.f) hc
    simp only [Category.assoc, pullback.lift_snd] at this
    exact this.symm
end ZigzagCorrespondenceCommonCover
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ZigzagOperatorEq
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem hom_comp_assoc_degree_zero {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0).comp ψ efg 0 = α.comp (φ.comp ψ fg 0) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
theorem zigzag_isOp_iff_eq_op (p : PieceCalculus Λ) (t : TraceProperties Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (ζ : CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ))
    (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hA' : (A'.Ψ Λ).IsGE 0) (hA : (A.Ψ Λ).IsGE 0) (hAφ : (A.φΨ Λ).IsPush)
    (hC : (γ.C.Ψ Λ).IsGE 0) (hCφ : (γ.C.φΨ Λ).IsPush)
    (hpsi : (γ.C.φΨ Λ).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (γ.C.g ≫ γ.c₁) 0 =
      (DerivedArrowOver.u γ.d₁).comp (A'.φΨ Λ) (γ.C.g ≫ γ.c₁) 0 γ.w₁)
    (hP : ζ.Pres γ) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hγ : γ.Adm s' s) (hζ : ζ.Adm s' s) (b : ℤ)
    (y : HS Λ A' s' b) (z : HS Λ A s b) : ζ.IsOp s' s b y z ↔ z = γ.op Λ s' s b y := by
  obtain ⟨hf, k, hk₁, hk₂, κ, Pp, φp, τE, η, hκ, hφp, hτE, hη, hτζ⟩ := hP
  obtain ⟨C₁, hQS, h, h', k₁, hpb, hh₁, hh₂, hkh, hkh'⟩ := ZigzagCorrespondenceCommonCover.geoFib (Λ := Λ) γ ζ hf k hk₁ hk₂
  obtain ⟨Pg, φg, τg, ηg, hφg, hτg, hηg, htrG⟩ := ZigzagOfCorrespondence.isTrace_genericTrace (Λ := Λ) γ
  obtain ⟨χγ, -, hχγ, htr⟩ := ZigzagOfCorrespondence.tr_spec γ hC hCφ hAφ
  obtain ⟨ι, hι1, hι2⟩ := TraceComparison.tr_cmp t (γ.e ≫ γ.d₂) hφp hφg hτE hτg
  have hE1 : (γ.e ≫ γ.C.g) ≫ γ.c₁ = k ≫ ζ.a₁ := by rw [Category.assoc, ← γ.w₁, ← Category.assoc, hk₁]
  have hE2 : (γ.e ≫ γ.C.g) ≫ γ.c₂ = k ≫ ζ.a₂ := by rw [Category.assoc, ← γ.w₂, ← Category.assoc, hk₂]
  have e11 : k₁ ≫ h ≫ ζ.a₁ = k ≫ ζ.a₁ := by rw [← Category.assoc, hkh]
  have e12 : k₁ ≫ h ≫ ζ.a₂ = k ≫ ζ.a₂ := by rw [← Category.assoc, hkh]
  have hφQ := derivedPushArrow_push k₁ (ZigzagOfCorrespondence.bdd_done (Λ := Λ) γ.E)
  have hQ := hφQ.bdd (ZigzagOfCorrespondence.bdd_done _)
  obtain ⟨β, hβ⟩ := (hφQ.bij h k hkh 0 0 (add_zero 0) ζ.Q).2 κ
  obtain ⟨β', hβ'⟩ := (hφQ.bij h' (γ.e ≫ γ.C.g) hkh' 0 0 (add_zero 0) (γ.C.Ψ Λ)).2
    ((DerivedArrowOver.u γ.e).comp (γ.C.φΨ Λ) (γ.e ≫ γ.C.g) 0)
  have hφ₁ := derivedPushArrow_push (h ≫ ζ.a₂) hQ
  obtain ⟨χ, hχ⟩ := (hφ₁.bij (𝟙 A.M) (h ≫ ζ.a₂) (Category.comp_id _) 0 0 (add_zero 0) ζ.P).2
    (β.comp ζ.φ (h ≫ ζ.a₂) 0)
  obtain ⟨χ', hχ'⟩ := (hφ₁.bij (𝟙 A.M) (h ≫ ζ.a₂) (Category.comp_id _) 0 0 (add_zero 0) (γ.PP Λ)).2
    (β'.comp (derivedPushArrow γ.c₂ _) (h ≫ ζ.a₂) 0 hh₂)
  obtain ⟨η₁, hη₁⟩ := (hφp.bij A.g (k ≫ ζ.a₂) hk₂.symm 0 0 (add_zero 0) (chosenDerivedPush (h ≫ ζ.a₂) (chosenDerivedPush k₁ (done Λ γ.E)))).2
    (((γ.weightClass Λ).comp (derivedPushArrow k₁ _) k₁ 0).comp (derivedPushArrow (h ≫ ζ.a₂) _) (k ≫ ζ.a₂) 0 e12)
  obtain ⟨τ₁, hτ₁⟩ := (hAφ.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) _).2 (τE.comp η₁ A.g 0)
  dsimp only at hβ hβ' hχ hχ' hη₁ hτ₁
  have K1 : η₁.comp χ A.g 0 = η := by
    apply (hφp.bij A.g (k ≫ ζ.a₂) hk₂.symm 0 0 (add_zero 0) ζ.P).1
    dsimp only
    rw [← hom_comp_assoc_degree_zero φp η₁ χ hk₂.symm (Category.comp_id _) (Category.comp_id _), hη₁,
      hom_comp_assoc_degree_zero _ _ χ e12 (Category.comp_id _) (Category.comp_id _), hχ,
      ← hom_comp_assoc_degree_zero _ β ζ.φ hkh rfl rfl, hom_comp_assoc_degree_zero (γ.weightClass Λ) _ β (Category.id_comp _) hkh hkh, hβ, hη]
  have K2 : τ₁.comp χ (𝟙 A.M) 0 = ζ.τ := by
    apply (hAφ.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) ζ.P).1
    dsimp only
    rw [← hom_comp_assoc_degree_zero (A.φΨ Λ) τ₁ χ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hτ₁,
      hom_comp_assoc_degree_zero τE η₁ χ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), K1, hτζ]
  have K3 : β'.comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (h ≫ ζ.a₁) 0 hh₁ = β.comp ζ.α (h ≫ ζ.a₁) 0 := by
    apply (hφQ.bij (h ≫ ζ.a₁) (k ≫ ζ.a₁) e11 0 0 (add_zero 0) (A'.Ψ Λ)).1
    dsimp only
    rw [← hom_comp_assoc_degree_zero _ β' _ hkh' hh₁ hE1, hβ', hom_comp_assoc_degree_zero (DerivedArrowOver.u γ.e) (γ.C.φΨ Λ) _ rfl rfl hE1, hpsi,
      ← hom_comp_assoc_degree_zero (DerivedArrowOver.u γ.e) (DerivedArrowOver.u γ.d₁) (A'.φΨ Λ) rfl γ.w₁ hk₁.symm, DerivedArrowOver.cst_comp _ rfl,
      ← hom_comp_assoc_degree_zero _ β ζ.α hkh rfl rfl, hβ, hκ]
  have K4a : η₁.comp χ' A.g 0 = (ι.comp ηg (𝟙 A.G) 0).comp χγ A.g 0 := by
    apply (hφp.bij A.g (k ≫ ζ.a₂) hk₂.symm 0 0 (add_zero 0) (γ.PP Λ)).1
    dsimp only
    rw [← hom_comp_assoc_degree_zero φp η₁ χ' hk₂.symm (Category.comp_id _) (Category.comp_id _), hη₁,
      hom_comp_assoc_degree_zero _ _ χ' e12 (Category.comp_id _) (Category.comp_id _), hχ',
      ← hom_comp_assoc_degree_zero _ β' (derivedPushArrow γ.c₂ _) hkh' hh₂ hE2, hom_comp_assoc_degree_zero (γ.weightClass Λ) _ β' (Category.id_comp _) hkh' hkh', hβ',
      ← hom_comp_assoc_degree_zero (γ.weightClass Λ) (DerivedArrowOver.u γ.e) (γ.C.φΨ Λ) (Category.id_comp _) rfl rfl,
      hom_comp_assoc_degree_zero _ (γ.C.φΨ Λ) (derivedPushArrow γ.c₂ _) rfl rfl hE2]
    rw [← hom_comp_assoc_degree_zero φp (ι.comp ηg (𝟙 A.G) 0) χγ (Category.comp_id _) (Category.id_comp _) hk₂.symm,
      ← hom_comp_assoc_degree_zero φp ι ηg (ef := 𝟙 γ.E ≫ (γ.e ≫ γ.d₂)) (by simp) (Category.comp_id _) (by simp), hι1,
      hom_comp_assoc_degree_zero (DerivedArrowOver.u (𝟙 γ.E)) φg ηg rfl (Category.comp_id _) (by simp), hηg, TraceComparison.u_id_eq, DerivedArrowOver.id_comp,
      hom_comp_assoc_degree_zero _ (derivedPushArrow γ.d₂ _) χγ rfl γ.w₂ hk₂.symm, hχγ]
  have K4 : τ₁.comp χ' (𝟙 A.M) 0 = γ.tr Λ := by
    apply (hAφ.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) (γ.PP Λ)).1
    dsimp only
    rw [← hom_comp_assoc_degree_zero (A.φΨ Λ) τ₁ χ' (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hτ₁,
      hom_comp_assoc_degree_zero τE η₁ χ' (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), K4a, htr, htrG, ← hι2,
      hom_comp_assoc_degree_zero τE ι ηg (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      hom_comp_assoc_degree_zero τE (ι.comp ηg (𝟙 A.G) 0) χγ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
  let ξ : CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ) := ⟨C₁, h ≫ ζ.a₁, h ≫ ζ.a₂, hpb, _, hQ, β.comp ζ.α (h ≫ ζ.a₁) 0, _, _, hφ₁, τ₁⟩
  have m1 := ZigzagOperatorMap.zigzag_admissible_and_isOp_of_map p ⟨0, hA'⟩ ⟨0, hA⟩ ξ ζ h rfl rfl β χ rfl hχ K2 s' s hζ
  have m2 := ZigzagOperatorMap.zigzag_admissible_and_isOp_of_map p ⟨0, hA'⟩ ⟨0, hA⟩ ξ (ZigzagOfCorrespondence.zigzagOfWeightedCorrespondence γ hp hC) h' hh₁ hh₂ β' χ' K3 hχ' K4 s' s hγ
  obtain ⟨T, hT⟩ := ZigzagOperatorMap.exists_linearMap_zigzag_isOp_iff p ξ s' s b
  have hop : (ZigzagOfCorrespondence.zigzagOfWeightedCorrespondence γ hp hC).IsOp s' s b y (γ.op Λ s' s b y) :=
    (ZigzagOfCorrespondence.op_spec p γ hp hC s' s b y _).2 rfl
  have e2 : γ.op Λ s' s b y = T y := (hT y _).1 (m2.2 b y _ hop)
  constructor
  · intro hz
    rw [(hT y z).1 (m1.2 b y z hz), e2]
  · rintro rfl
    obtain ⟨T', hT'⟩ := ZigzagOperatorMap.exists_linearMap_zigzag_isOp_iff p ζ s' s b
    have h3 := (hT' y (T' y)).2 rfl
    have e3 : T' y = T y := (hT y _).1 (m1.2 b y _ h3)
    rw [e2, ← e3]; exact h3
end ZigzagOperatorEq
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DegreeZeroClassAction
variable {Λ : Type} [CommRing Λ]
theorem cohomology_zero_point_eq_smul_id {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : EtaleHypercohomology (done Λ (Sp Ω)) 0) :
    y = (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) y (closedPoint Ω)) • DerivedArrowOver.id _ := by
  have : Subsingleton (Sp Ω) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  apply (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ)).injective
  ext p
  rw [map_smul, LocallyConstant.smul_apply, lcEquiv_id, smul_eq_mul, mul_one,
    Subsingleton.elim p (closedPoint Ω)]
theorem id_act {X : SmallScheme₂} {K : D Λ X} {n : ℤ} (v : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act v n = v := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
theorem cls_act {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X : SmallScheme₂} (b : Sp Ω ⟶ X) (c : EtaleHypercohomology (done Λ X) 0) {n : ℤ}
    (v : EtaleHypercohomology (done Λ X) n) :
    (DerivedArrowOver.u b).act (c.act v n) n = lcEquiv X (ModuleCat.of Λ Λ) c (b (closedPoint Ω)) • (DerivedArrowOver.u b).act v n := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id b) (zero_add n) (zero_add n) (add_zero (0:ℤ)),
    ← DerivedArrowOver.act_comp_u (DerivedArrowOver.u b) c (add_zero (0:ℤ)),
    ← DerivedArrowOver.act_act _ _ _ (Category.id_comp b) (zero_add n) (zero_add n) (add_zero (0:ℤ)),
    cohomology_zero_point_eq_smul_id ((DerivedArrowOver.u b).act c 0), DerivedArrowOver.smul_act _ _ _ (zero_add n), id_act]
  congr 1
  exact lcEquiv_act b _ c _
end DegreeZeroClassAction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SumOverPullback
variable {Λ : Type} [CommRing Λ]
theorem finsum_pullback_points {Ω : Type} [Field Ω] {X'' E X' C : SmallScheme₂} {p₁ : X'' ⟶ E} {e₂ : X'' ⟶ X'} {e : E ⟶ C}
    {g' : X' ⟶ C} (sq : IsPullback p₁ e₂ e g') (c' : X' ⟶ Sp Ω) {M : Type*} [AddCommMonoid M] [Module Λ M]
    (F : (Sp Ω ⟶ E) → Λ) (G : (Sp Ω ⟶ X') → M) (hB : Finite {b : Sp Ω ⟶ X'' // b ≫ e₂ ≫ c' = 𝟙 _})
    (hA : Finite {a : Sp Ω ⟶ X' // a ≫ c' = 𝟙 _}) :
    ∑ᶠ b : {b : Sp Ω ⟶ X'' // b ≫ e₂ ≫ c' = 𝟙 _}, F (b.1 ≫ p₁) • G (b.1 ≫ e₂) =
      ∑ᶠ a : {a : Sp Ω ⟶ X' // a ≫ c' = 𝟙 _},
        (∑ᶠ x' : {x' : Sp Ω ⟶ E // x' ≫ e = a.1 ≫ g'}, F x'.1) • G a.1 := by
  classical
  have := Fintype.ofFinite {b : Sp Ω ⟶ X'' // b ≫ e₂ ≫ c' = 𝟙 _}
  have := Fintype.ofFinite {a : Sp Ω ⟶ X' // a ≫ c' = 𝟙 _}
  let f : {b : Sp Ω ⟶ X'' // b ≫ e₂ ≫ c' = 𝟙 _} → {a : Sp Ω ⟶ X' // a ≫ c' = 𝟙 _} :=
    fun b => ⟨b.1 ≫ e₂, by rw [Category.assoc]; exact b.2⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv (Equiv.sigmaFiberEquiv f) (fun s => F (s.2.1.1 ≫ p₁) • G (s.2.1.1 ≫ e₂)) _
    (fun _ => rfl)).symm.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  let exists_place_above₆ : {b // f b = a} ≃ {x' : Sp Ω ⟶ E // x' ≫ e = a.1 ≫ g'} :=
    { toFun := fun b => ⟨b.1.1 ≫ p₁, by
        have h : b.1.1 ≫ e₂ = a.1 := congrArg Subtype.val b.2
        rw [Category.assoc, sq.w, ← Category.assoc, h]⟩
      invFun := fun x' => ⟨⟨sq.lift x'.1 a.1 x'.2, by rw [← Category.assoc, sq.lift_snd]; exact a.2⟩,
        Subtype.ext (sq.lift_snd _ _ _)⟩
      left_inv := fun b => by
        have h : b.1.1 ≫ e₂ = a.1 := congrArg Subtype.val b.2
        exact Subtype.ext (Subtype.ext (sq.hom_ext (by simp) (by simp [h])))
      right_inv := fun x' => Subtype.ext (sq.lift_fst _ _ _) }
  have := Fintype.ofEquiv _ exists_place_above₆
  rw [finsum_eq_sum_of_fintype, Finset.sum_smul]
  refine Fintype.sum_equiv exists_place_above₆ _ _ (fun b => ?_)
  have h : b.1.1 ≫ e₂ = a.1 := congrArg Subtype.val b.2
  simp only [exists_place_above₆, Equiv.coe_fn_mk, h]
end SumOverPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightedFibreOperator
variable {Λ : Type} [CommRing Λ]
theorem wt_main {Ω : Type} [Field Ω] [IsAlgClosed Ω] {E C Y : SmallScheme₂} (e : E ⟶ C) (d : C ⟶ Y) [IsFinite d]
    [IsFinite (e ≫ d)] [Etale (e ≫ d)] {P : D Λ Y} {φ : DerivedArrowOver (e ≫ d) 0 (done Λ E) P}
    {τE : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P} (hτE : IsTr φ τE) (c : EtaleHypercohomology (done Λ E) 0)
    (η : DerivedArrowOver (𝟙 Y) 0 P (chosenDerivedPush d (done Λ C)))
    (hη : φ.comp η (e ≫ d) 0 = (c.comp (DerivedArrowOver.u e) e 0).comp (derivedPushArrow d _) (e ≫ d) 0) (x : Sp Ω ⟶ Y) :
    IsWt (derivedPushArrow d (done Λ C)) (τE.comp η (𝟙 Y) 0) x fun z =>
      ∑ᶠ x' : {x' : Sp Ω ⟶ E // x' ≫ e = z}, lcEquiv E (ModuleCat.of Λ Λ) c (x'.1 (closedPoint Ω)) := by
  intro X' g' c' P' φ' χ hb τ' hτ' n w
  obtain ⟨X'', p₁, e₂, sq2⟩ : ∃ (X'' : SmallScheme₂) (p₁ : X'' ⟶ E) (e₂ : X'' ⟶ X'), IsPullback p₁ e₂ e g' :=
    ⟨_, _, _, IsPullback.of_hasPullback e g'⟩
  have sqo : IsPullback p₁ (e₂ ≫ c') (e ≫ d) x := sq2.paste_vert hb.sq
  have : IsFinite c' := MorphismProperty.of_isPullback (P := @IsFinite) hb.sq inferInstance
  have : IsFinite (e₂ ≫ c') := MorphismProperty.of_isPullback (P := @IsFinite) sqo inferInstance
  obtain ⟨φ'', hb''⟩ := exists_isBC sqo φ (DerivedArrowOver.u p₁) (DerivedArrowOver.cartesianArrow x P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree x P)
  obtain ⟨τ'', hτ''⟩ := hb''.wtTau τE
  have hW := IsTr.isWt' hτE x φ'' (DerivedArrowOver.cartesianArrow x P) hb'' τ'' hτ''
  obtain ⟨η', hη'⟩ := (hb.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow x P).comp η x 0)
  dsimp only at hη'
  have h6 : τ' = τ''.comp η' (𝟙 _) 0 := by
    apply (hb.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) (done Λ _)).1
    dsimp only
    rw [hτ', ZigzagOperatorEq.hom_comp_assoc_degree_zero τ'' η' χ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), hη',
      ← ZigzagOperatorEq.hom_comp_assoc_degree_zero τ'' (DerivedArrowOver.cartesianArrow x P) η (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hτ'',
      ZigzagOperatorEq.hom_comp_assoc_degree_zero (DerivedArrowOver.u x) τE η (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]
  have hM : (e₂ ≫ c') ≫ x = p₁ ≫ e ≫ d := sqo.w.symm
  have hq : e₂ ≫ g' = p₁ ≫ e := sq2.w.symm
  have h7 : φ''.comp η' (e₂ ≫ c') 0 = (((DerivedArrowOver.u p₁).act c 0).comp (DerivedArrowOver.u e₂) e₂ 0).comp φ' (e₂ ≫ c') 0 := by
    apply (hb.c₂.bij (e₂ ≫ c') (p₁ ≫ e ≫ d) hM 0 0 (add_zero 0) (done Λ X'')).1
    dsimp only
    rw [ZigzagOperatorEq.hom_comp_assoc_degree_zero φ'' η' χ (Category.comp_id _) (Category.id_comp _) hM, hη',
      ← ZigzagOperatorEq.hom_comp_assoc_degree_zero φ'' (DerivedArrowOver.cartesianArrow x P) η hM (Category.comp_id _) (Category.comp_id _), hb''.w,
      ZigzagOperatorEq.hom_comp_assoc_degree_zero (DerivedArrowOver.u p₁) φ η rfl (Category.comp_id _) (Category.comp_id _), hη,
      ← ZigzagOperatorEq.hom_comp_assoc_degree_zero (DerivedArrowOver.u p₁) (c.comp (DerivedArrowOver.u e) e 0) (derivedPushArrow d _) rfl rfl (Category.assoc _ _ _),
      ← ZigzagOperatorEq.hom_comp_assoc_degree_zero (DerivedArrowOver.u p₁) c (DerivedArrowOver.u e) (Category.comp_id _) (Category.id_comp _) rfl,
      ← DerivedArrowOver.act_comp_u (DerivedArrowOver.u p₁) c (add_zero (0:ℤ)),
      ZigzagOperatorEq.hom_comp_assoc_degree_zero _ (DerivedArrowOver.u p₁) (DerivedArrowOver.u e) (Category.id_comp _) rfl rfl, DerivedArrowOver.cst_comp _ rfl]
    rw [ZigzagOperatorEq.hom_comp_assoc_degree_zero _ φ' χ rfl hb.sq.w.symm hM, hb.w,
      ← ZigzagOperatorEq.hom_comp_assoc_degree_zero _ (DerivedArrowOver.u g') (derivedPushArrow d _) hq rfl (Category.assoc _ _ _),
      ZigzagOperatorEq.hom_comp_assoc_degree_zero _ (DerivedArrowOver.u e₂) (DerivedArrowOver.u g') (Category.id_comp _) hq hq, DerivedArrowOver.cst_comp _ hq]
  have hterm : ∀ b : Sp Ω ⟶ X'', (DerivedArrowOver.u b).act (φ''.act (η'.act w n) n) n =
      lcEquiv E (ModuleCat.of Λ Λ) c ((b ≫ p₁) (closedPoint Ω)) • (DerivedArrowOver.u (b ≫ e₂)).act (φ'.act w n) n := by
    intro b
    rw [DerivedArrowOver.act_act φ'' η' w (Category.comp_id _) (zero_add n) (zero_add n) (add_zero (0:ℤ)), h7,
      ← DerivedArrowOver.act_act _ φ' w rfl (zero_add n) (zero_add n) (add_zero (0:ℤ)),
      ← DerivedArrowOver.act_act _ (DerivedArrowOver.u e₂) _ (Category.id_comp _) (zero_add n) (zero_add n) (add_zero (0:ℤ)),
      DegreeZeroClassAction.cls_act, DerivedArrowOver.act_act (DerivedArrowOver.u b) (DerivedArrowOver.u e₂) _ rfl (zero_add n) (zero_add n) (add_zero (0:ℤ)),
      DerivedArrowOver.cst_comp _ rfl]
    congr 1
    exact lcEquiv_act p₁ _ c _
  rw [h6, ← DerivedArrowOver.act_act τ'' η' w (Category.id_comp _) (zero_add n) (zero_add n) (add_zero (0:ℤ)), hW n]
  have hB : Finite {b : Sp Ω ⟶ X'' // b ≫ e₂ ≫ c' = 𝟙 _} := (HH_finite_scheme_bijective_points (e₂ ≫ c') (done Λ X'') 0).1
  have hA : Finite {a : Sp Ω ⟶ X' // a ≫ c' = 𝟙 _} := (HH_finite_scheme_bijective_points c' (done Λ X') 0).1
  rw [finsum_congr fun b => by rw [one_smul, hterm b.1]]
  exact SumOverPullback.finsum_pullback_points sq2 c' (fun x' => lcEquiv E (ModuleCat.of Λ Λ) c (x' (closedPoint Ω)))
    (fun a => (DerivedArrowOver.u a).act (φ'.act w n) n) hB hA
theorem fin_fib {Ω : Type} [Field Ω] [IsAlgClosed Ω] {E C : SmallScheme₂} (e : E ⟶ C) [IsFinite e] (z : Sp Ω ⟶ C) :
    Finite {x' : Sp Ω ⟶ E // x' ≫ e = z} := by
  have := (HH_finite_scheme_bijective_points (Λ := ℤ) (pullback.snd e z) (done ℤ _) 0).1
  refine Finite.of_injective (fun x' => (⟨pullback.lift x'.1 (𝟙 _) (by rw [x'.2, Category.id_comp]),
    pullback.lift_snd _ _ _⟩ : {s : Sp Ω ⟶ pullback e z // s ≫ pullback.snd e z = 𝟙 _})) ?_
  intro a b h
  have := congrArg (fun s => s.1 ≫ pullback.fst e z) h
  simp only [pullback.lift_fst] at this
  exact Subtype.ext this
theorem opDef_wt {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)
    [IsFinite γ.d₂] [IsFinite γ.e] (x : Sp K ⟶ A.G) :
    IsWt (derivedPushArrow γ.d₂ (done Λ γ.C.G)) (γ.trG Λ) x fun z =>
      ((∑ᶠ x' : {x' : Sp K ⟶ γ.E // x' ≫ γ.e = z}, γ.w (x'.1 (closedPoint K)) : ℤ) : Λ) := by
  have : IsAlgClosed K := Trait.cl (O := O) (K := K)
  obtain ⟨P, φ, τE, η, -, hτE, hη, htr⟩ := ZigzagOfCorrespondence.isTrace_genericTrace (Λ := Λ) γ
  have h := wt_main γ.e γ.d₂ hτE (γ.weightClass Λ) η hη x
  rw [htr]
  convert h using 2 with z
  have := fin_fib γ.e z
  refine (AddMonoidHom.map_finsum (Int.castAddHom Λ)
    (f := fun x' : {x' : Sp K ⟶ γ.E // x' ≫ γ.e = z} => γ.w (x'.1 (closedPoint K))) (Set.toFinite _)).trans
    (finsum_congr fun x' => ?_)
  have e : lcEquiv γ.E (ModuleCat.of Λ Λ) (γ.weightClass Λ) = γ.w.map (Int.cast : ℤ → Λ) :=
    LinearEquiv.apply_symm_apply _ _
  exact (congrArg (fun f : LocallyConstant γ.E (ModuleCat.of Λ Λ) => f (x'.1 (closedPoint K))) e).symm
end WeightedFibreOperator
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem zigApi (p : PieceCalculus Λ) : ZigzagOperatorLaws Λ := fun _ _ _ _ _ hK' hK =>
  ⟨fun ζ s' s _ b => ZigzagOperatorMap.exists_linearMap_zigzag_isOp_iff p ζ s' s b,
    fun ζ ζ' h h₁ h₂ β χ e1 e2 e3 s' s ha => ZigzagOperatorMap.zigzag_admissible_and_isOp_of_map p hK' hK ζ ζ' h h₁ h₂ β χ e1 e2 e3 s' s ha⟩
theorem opZigP (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (t : TraceProperties Λ) : ZigzagOperatorOfProperBaseChange Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ ζ hp hP s' s hγ hζ b y z
  have h1 := (a O K hl hL).1
  exact ZigzagOperatorEq.zigzag_isOp_iff_eq_op p t γ ζ hp (h1 A').2.2.1 (h1 A).2.2.1 (h1 A).2.2.2.1 (h1 γ.C).2.2.1 (h1 γ.C).2.2.2.1
    ((a O K hl hL).2.1 γ.C A' γ.c₁ γ.d₁ γ.w₁).1 hP s' s hγ hζ b y z
theorem opZig (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (t : TraceProperties Λ) : OperatorZigzag Λ l := operatorZigzag_of_properBaseChange (opZigP p a t)
theorem opDefP (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (g : GcPt l) (_t : TraceProperties Λ) : OpDefP Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ hp
  have h1 := (a O K hl hL).1
  have hg := g O K hl hL A' A γ
  have : IsFinite γ.d₂ := hg.2.1
  have : IsFinite γ.e := hg.2.2.1
  exact ⟨ZigzagOfCorrespondence.isTrace_genericTrace γ, ZigzagOfCorrespondence.tr_spec γ (h1 γ.C).2.2.1 (h1 γ.C).2.2.2.1 (h1 A).2.2.2.1,
    fun x _ => WeightedFibreOperator.opDef_wt γ x, fun s' s _ b y z => ZigzagOfCorrespondence.op_spec p γ hp (h1 γ.C).2.2.1 s' s b y z⟩
theorem opDef (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (g : GcPt l) (t : TraceProperties Λ) : OpDef Λ l := operator_defined_of_properBaseChange (opDefP p a g t)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace UnitWeightTrace
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem traceMap_eq_act (t : TraceProperties Λ) {E Y : SmallScheme₂} (c : E ⟶ Y) [IsFinite c] [Etale c] {P P' : D Λ Y}
    {φ : DerivedArrowOver c 0 (done Λ E) P} {φ' : DerivedArrowOver c 0 (done Λ E) P'} (hφ : φ.IsPush) (hφ' : φ'.IsPush)
    {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P} {τ' : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P'} (hτ : IsTr φ τ) (hτ' : IsTr φ' τ')
    (b : ℤ) (x : EtaleHypercohomology (done Λ E) b) (m : EtaleHypercohomology P' b) (hm : φ'.act m b = x) : trL hφ τ b x = τ'.act m b := by
  obtain ⟨ι, h1, h2⟩ := TraceComparison.tr_cmp t c hφ' hφ hτ' hτ
  have hx : φ.act ((LinearEquiv.ofBijective (φ.actLinearMap b b) (hφ.acyc b b (zero_add b))).symm x) b = x :=
    (LinearEquiv.ofBijective (φ.actLinearMap b b) (hφ.acyc b b (zero_add b))).apply_symm_apply x
  have key : ι.act ((LinearEquiv.ofBijective (φ.actLinearMap b b) (hφ.acyc b b (zero_add b))).symm x) b = m := by
    apply (hφ'.acyc b b (zero_add b)).1
    show φ'.act (ι.act _ b) b = φ'.act m b
    rw [DerivedArrowOver.act_act _ _ _ (show c ≫ 𝟙 Y = 𝟙 E ≫ c by simp) (zero_add b) (zero_add b) (add_zero 0), h1,
      ← DerivedArrowOver.act_act _ _ _ rfl (zero_add b) (zero_add b) (add_zero 0), TraceComparison.u_id_eq, PiecePreimageIdentityAction.id_act, hx, hm]
  show τ.act _ b = _
  rw [← h2, ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0)]
  exact congrArg (fun w => τ'.act w b) key
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
omit [Trait O K] in
theorem weightClass_eq_id {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hw : ∀ x, γ.w x = 1) : γ.weightClass Λ = DerivedArrowOver.id (done Λ γ.E) := by
  unfold WeightedCorrespondence.weightClass
  rw [LinearEquiv.symm_apply_eq]
  ext x
  rw [lcEquiv_id]
  simp [hw]
theorem gen (t : TraceProperties Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hw : ∀ x, γ.w x = 1)
    (χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ))
    (h1 : (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0)
    (h2 : (A.φΨ Λ).comp (γ.tr Λ) A.g 0 = (γ.trG Λ).comp χ A.g 0)
    (hψ : (γ.C.φΨ Λ).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (γ.C.g ≫ γ.c₁) 0 =
      (DerivedArrowOver.u γ.d₁).comp (A'.φΨ Λ) (γ.C.g ≫ γ.c₁) 0 γ.w₁)
    (b : ℤ) (T : EtaleHypercohomology (done Λ A'.G) b →ₗ[Λ] EtaleHypercohomology (done Λ A.G) b) (hT : IsPullPushOperator Λ (γ.e ≫ γ.d₁) (γ.e ≫ γ.d₂) b T)
    (y0 : EtaleHypercohomology (A'.Ψ Λ) b) (w0 : EtaleHypercohomology (γ.PP Λ) b)
    (h : (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).act w0 b = (psi Λ γ.c₁ γ.d₁ γ.w₁).act y0 b) :
    (A.φΨ Λ).act ((γ.tr Λ).act w0 b) b = T ((A'.φΨ Λ).act y0 b) := by
  obtain ⟨P, φ, hφ, τ, hτ, rfl⟩ := hT
  obtain ⟨P', φ', τE, η, hφ', htr', hη, hτE⟩ := ZigzagOfCorrespondence.isTrace_genericTrace (Λ := Λ) γ
  have s1 : (derivedPushArrow γ.d₂ (done Λ γ.C.G)).act (χ.act w0 b) b = (DerivedArrowOver.u γ.d₁).act ((A'.φΨ Λ).act y0 b) b := by
    rw [DerivedArrowOver.act_act _ _ _ γ.w₂ (zero_add b) (zero_add b) (add_zero 0), h1,
      ← DerivedArrowOver.act_act _ _ _ rfl (zero_add b) (zero_add b) (add_zero 0), h,
      DerivedArrowOver.act_act _ _ _ rfl (zero_add b) (zero_add b) (add_zero 0), hψ,
      ← DerivedArrowOver.act_act _ _ _ γ.w₁ (zero_add b) (zero_add b) (add_zero 0)]
  have s2 : φ'.act (η.act (χ.act w0 b) b) b = (DerivedArrowOver.u (γ.e ≫ γ.d₁)).act ((A'.φΨ Λ).act y0 b) b := by
    rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0), hη, weightClass_eq_id γ hw, DerivedArrowOver.id_comp,
      ← DerivedArrowOver.act_act _ _ _ rfl (zero_add b) (zero_add b) (add_zero 0), s1,
      DerivedArrowOver.act_act _ _ _ rfl (zero_add b) (zero_add b) (add_zero 0), DerivedArrowOver.cst_comp]
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0), h2,
    ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0), hτE,
    ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0)]
  show _ = trL hφ τ b ((DerivedArrowOver.u (γ.e ≫ γ.d₁)).act ((A'.φΨ Λ).act y0 b) b)
  rw [traceMap_eq_act t (γ.e ≫ γ.d₂) hφ hφ' hτ htr' b _ _ s2]
end UnitWeightTrace
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
theorem opGen1 {Λ : Type} [CommRing Λ] {l : ℕ} (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (t : TraceProperties Λ) (d : OpDefP Λ l) :
    ForallTraits l fun O K _ _ _ _ =>
      ∃ e : ∀ (A : IntegralModel₂ O K) (b : ℤ), EtaleHypercohomology (done Λ A.G) b ≃ₗ[Λ] HS Λ A (TruncationPiece.all _) b,
        ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → (∀ x, γ.w x = 1) → γ.Adm (TruncationPiece.all _) (TruncationPiece.all _) ∧
          ∀ b T, IsPullPushOperator Λ (γ.e ≫ γ.d₁) (γ.e ≫ γ.d₂) b T → ∀ z,
            γ.op Λ (TruncationPiece.all _) (TruncationPiece.all _) b (e A' b z) = e A b (T z) := by
  intro O K _ _ _ _ _ hl hL
  have bddΨ : ∀ A : IntegralModel₂ O K, Bdd (A.Ψ Λ) := fun A => ⟨0, ((a O K hl hL).1 A).2.2.1⟩
  have pushΨ : ∀ A : IntegralModel₂ O K, (A.φΨ Λ).IsPush := fun A => ((a O K hl hL).1 A).2.2.2.1
  refine ⟨fun A b => (LinearEquiv.ofBijective ((A.φΨ Λ).actLinearMap b b) ((pushΨ A).acyc b b (zero_add b))).symm.trans
    (UniversalPieceEquiv.eqv p (bddΨ A) b), ?_⟩
  intro A' A γ hPB hw
  have hpbc := γ.properBaseChange_leg₂ hPB
  obtain ⟨-, ⟨χ, -, h1, h2⟩, -, hop⟩ := d O K hl hL A' A γ hpbc
  have hψ := ((a O K hl hL).2.1 γ.C A' γ.c₁ γ.d₁ γ.w₁).1
  have hadm : γ.Adm (TruncationPiece.all _) (TruncationPiece.all _) := by
    unfold WeightedCorrespondence.Adm
    rw [UniversalPieceEquiv.pre_all]
    intro y
    simp [TruncationPiece.all, ClosedPair.univ]
  refine ⟨hadm, fun b T hT z => ((hop _ _ hadm b _ _).1 ?_).symm⟩
  obtain ⟨y0, rfl⟩ : ∃ y0 : EtaleHypercohomology (A'.Ψ Λ) b, (A'.φΨ Λ).act y0 b = z :=
    ⟨_, (LinearEquiv.ofBijective ((A'.φΨ Λ).actLinearMap b b) ((pushΨ A').acyc b b (zero_add b))).apply_symm_apply z⟩
  have hy : (LinearEquiv.ofBijective ((A'.φΨ Λ).actLinearMap b b) ((pushΨ A').acyc b b (zero_add b))).symm
      ((A'.φΨ Λ).act y0 b) = y0 :=
    (LinearEquiv.ofBijective ((A'.φΨ Λ).actLinearMap b b) ((pushΨ A').acyc b b (zero_add b))).symm_apply_apply y0
  have hc₂ := derivedPushArrow_push γ.c₂ (bddΨ γ.C)
  have hPP : Bdd (γ.PP Λ) := hc₂.bdd (bddΨ γ.C)
  obtain ⟨w0, hw0⟩ : ∃ w0 : EtaleHypercohomology (γ.PP Λ) b, (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).act w0 b = (psi Λ γ.c₁ γ.d₁ γ.w₁).act y0 b :=
    ⟨_, (LinearEquiv.ofBijective ((derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).actLinearMap b b) (hc₂.acyc b b (zero_add b))).apply_symm_apply _⟩
  unfold WeightedCorrespondence.IsOp
  rw [UniversalPieceEquiv.pre_all]
  refine ⟨UniversalPieceEquiv.eqv p hPP b w0, ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hy, UniversalPieceEquiv.eqv_apply, UniversalPieceEquiv.eqv_apply,
      UniversalPieceEquiv.act_nat p _ (bddΨ γ.C) hPP (zero_add b), UniversalPieceEquiv.act_nat p _ (bddΨ γ.C) (bddΨ A') (zero_add b), hw0]
  · rw [LinearEquiv.trans_apply, UniversalPieceEquiv.eqv_apply, UniversalPieceEquiv.eqv_apply,
      UniversalPieceEquiv.act_nat p _ (bddΨ A) hPP (zero_add b)]
    congr 1
    rw [LinearEquiv.eq_symm_apply]
    exact UnitWeightTrace.gen t γ hw χ h1 h2 hψ b T hT y0 w0 hw0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeZigzag
open IntegralModel₂ MiddleDegreeVanishing CorrespondenceFibreProduct
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
theorem isPullback_correspondence_legs : IsPullback (pullback.fst γ'.c₂ γ.c₁) (pullback.snd γ'.c₂ γ.c₁) γ'.c₂ γ.c₁ :=
  IsPullback.of_hasPullback _ _
variable (Λ) in
abbrev BaseChangedPushNearby : D Λ γ.C.M := (derivedEtalePullback Λ γ.c₁).obj (γ'.PP Λ)
variable (Λ) in
abbrev PullbackNearbyFibreProduct : D Λ (ModelFibreProduct γ' γ) := (derivedEtalePullback Λ (pullback.fst γ'.c₂ γ.c₁)).obj (γ'.C.Ψ Λ)
theorem ex_φB : ∃ φ' : DerivedArrowOver (pullback.snd γ'.c₂ γ.c₁) 0 (PullbackNearbyFibreProduct Λ γ' γ) (BaseChangedPushNearby Λ γ' γ),
    IsBC φ' (derivedPushArrow γ'.c₂ (γ'.C.Ψ Λ)) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _) :=
  exists_isBC (isPullback_correspondence_legs γ' γ) _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
def φBc : DerivedArrowOver (pullback.snd γ'.c₂ γ.c₁) 0 (PullbackNearbyFibreProduct Λ γ' γ) (BaseChangedPushNearby Λ γ' γ) := (ex_φB γ' γ).choose
theorem baseChangeArrow_isBaseChange : IsBC (φBc (Λ := Λ) γ' γ) (derivedPushArrow γ'.c₂ (γ'.C.Ψ Λ)) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _) := (ex_φB γ' γ).choose_spec
variable (hp' : UniversalPushforwardBaseChange Λ γ'.c₂) (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hC' : (γ'.C.Ψ Λ).IsGE 0) (hC : (γ.C.Ψ Λ).IsGE 0)
include hp' hC' in
theorem φB_push : (φBc (Λ := Λ) γ' γ).IsPush :=
  hp'.baseChangeAlong_of_properBaseChange γ.c₁ _ _ _ _ (baseChangeArrow_isBaseChange γ' γ) ⟨0, hC'⟩ (derivedPushArrow_push _ ⟨0, hC'⟩)
include hC' in
theorem bounded_baseChangedPushNearby : Bdd (BaseChangedPushNearby Λ γ' γ) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd ((derivedPushArrow_push _ ⟨0, hC'⟩).bdd ⟨0, hC'⟩)
include hC' in
theorem bounded_pullbackNearbyFibreProduct : Bdd (PullbackNearbyFibreProduct Λ γ' γ) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd ⟨0, hC'⟩
instance qs_fibreProduct : IsQuasiCompactSeparated (ModelFibreProduct γ' γ) :=
  ⟨QuasiCompact.compactSpace_of_compactSpace (pullback.fst γ'.c₂ γ.c₁),
    ⟨by rw [← terminal.comp_from (pullback.fst γ'.c₂ γ.c₁)]; infer_instance⟩⟩
theorem exists_nearbyToBaseChangedPush : ∃ t : DerivedArrowOver (𝟙 γ.C.M) 0 (γ.C.Ψ Λ) (BaseChangedPushNearby Λ γ' γ),
    t.comp (DerivedArrowOver.cartesianArrow γ.c₁ (γ'.PP Λ)) γ.c₁ 0 = (psi Λ γ.c₁ γ.d₁ γ.w₁).comp (γ'.tr Λ) γ.c₁ 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ (γ'.PP Λ)).bij (𝟙 _) γ.c₁ (Category.id_comp _) 0 0 (add_zero 0) (γ.C.Ψ Λ)).2 _
def nearbyToBaseChangedPush : DerivedArrowOver (𝟙 γ.C.M) 0 (γ.C.Ψ Λ) (BaseChangedPushNearby Λ γ' γ) := (exists_nearbyToBaseChangedPush γ' γ).choose
theorem nearbyToBaseChangedPush_spec : (nearbyToBaseChangedPush (Λ := Λ) γ' γ).comp (DerivedArrowOver.cartesianArrow γ.c₁ (γ'.PP Λ)) γ.c₁ 0 =
    (psi Λ γ.c₁ γ.d₁ γ.w₁).comp (γ'.tr Λ) γ.c₁ 0 := (exists_nearbyToBaseChangedPush γ' γ).choose_spec
include hC in
theorem ex_t₂ : ∃ t₂ : DerivedArrowOver (𝟙 A.M) 0 (γ.PP Λ) (chosenDerivedPush γ.c₂ (BaseChangedPushNearby Λ γ' γ)),
    (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).comp t₂ γ.c₂ 0 = (nearbyToBaseChangedPush γ' γ).comp (derivedPushArrow γ.c₂ (BaseChangedPushNearby Λ γ' γ)) γ.c₂ 0 :=
  ((derivedPushArrow_push γ.c₂ ⟨0, hC⟩).bij (𝟙 A.M) γ.c₂ (Category.comp_id _) 0 0 (add_zero 0) _).2 _
def pushedBaseChangeArrow : DerivedArrowOver (𝟙 A.M) 0 (γ.PP Λ) (chosenDerivedPush γ.c₂ (BaseChangedPushNearby Λ γ' γ)) := (ex_t₂ γ' γ hC).choose
theorem t₂B_spec : (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).comp (pushedBaseChangeArrow γ' γ hC) γ.c₂ 0 =
    (nearbyToBaseChangedPush γ' γ).comp (derivedPushArrow γ.c₂ (BaseChangedPushNearby Λ γ' γ)) γ.c₂ 0 := (ex_t₂ γ' γ hC).choose_spec
def compositeZigzagOnFibreProduct : CorrespondenceZigzag (A''.Ψ Λ) (A.Ψ Λ) where
  C := ModelFibreProduct γ' γ
  a₁ := aOne γ' γ
  a₂ := aTwo γ' γ
  pbc := (hp'.bc (isPullback_correspondence_legs γ' γ)).comp hp
  Q := PullbackNearbyFibreProduct Λ γ' γ
  bdd := bounded_pullbackNearbyFibreProduct γ' γ hC'
  α := (DerivedArrowOver.cartesianArrow (pullback.fst γ'.c₂ γ.c₁) (γ'.C.Ψ Λ)).comp (psi Λ γ'.c₁ γ'.d₁ γ'.w₁) (aOne γ' γ) 0
  P := chosenDerivedPush γ.c₂ (BaseChangedPushNearby Λ γ' γ)
  φ := (φBc γ' γ).comp (derivedPushArrow γ.c₂ (BaseChangedPushNearby Λ γ' γ)) (aTwo γ' γ) 0
  hφ := (φB_push γ' γ hp' hC').comp (derivedPushArrow_push _ (bounded_baseChangedPushNearby γ' γ hC')) rfl (add_zero 0)
  τ := (γ.tr Λ).comp (pushedBaseChangeArrow γ' γ hC) (𝟙 _) 0
theorem xi_comp (p : PieceCalculus Λ) (hA' : (A'.Ψ Λ).IsGE 0) (hA : (A.Ψ Λ).IsGE 0) (hA'' : (A''.Ψ Λ).IsGE 0)
    (s'' : TruncationPiece A''.M) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (h₁ : γ'.Adm s'' s') (h₂ : γ.Adm s' s) :
    (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).Adm s'' s ∧ ∀ b x y z, γ'.IsOp Λ s'' s' b x y → γ.IsOp Λ s' s b y z →
      (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).IsOp s'' s b x z :=
  zigComp p (A''.Ψ Λ) (A'.Ψ Λ) (A.Ψ Λ) ⟨0, hA''⟩ ⟨0, hA'⟩ ⟨0, hA⟩ (ZigzagOfCorrespondence.zigzagOfWeightedCorrespondence γ' hp' hC') (ZigzagOfCorrespondence.zigzagOfWeightedCorrespondence γ hp hC)
    (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC) (pullback.fst _ _) (pullback.snd _ _) rfl rfl (DerivedArrowOver.cartesianArrow _ _) (BaseChangedPushNearby Λ γ' γ) (DerivedArrowOver.cartesianArrow _ _)
    (φBc γ' γ) (nearbyToBaseChangedPush γ' γ) (derivedPushArrow γ.c₂ (BaseChangedPushNearby Λ γ' γ)) (pushedBaseChangeArrow γ' γ hC) (baseChangeArrow_isBaseChange γ' γ) (φB_push γ' γ hp' hC') rfl
    (nearbyToBaseChangedPush_spec γ' γ) rfl (t₂B_spec γ' γ hC) rfl s'' s' s h₁ h₂
end CompositeZigzag
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositePresentationTrace
open IntegralModel₂ MiddleDegreeVanishing CorrespondenceFibreProduct CompositeZigzag
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
variable (hp' : UniversalPushforwardBaseChange Λ γ'.c₂) (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hC' : (γ'.C.Ψ Λ).IsGE 0) (hC : (γ.C.Ψ Λ).IsGE 0)
variable (δ : WeightedCorrespondence A'' A) (ε : δ.E ≅ PresentationFibreProduct γ' γ)
abbrev presentationToFibreProduct : δ.E ⟶ ModelFibreProduct γ' γ := ε.hom ≫ presentationToModelFibreProduct γ' γ
theorem kk_fst : (ε.hom ≫ pullback.fst _ _ ≫ γ'.e) ≫ γ'.C.g = presentationToFibreProduct γ' γ δ ε ≫ pullback.fst γ'.c₂ γ.c₁ := by
  simp only [presentationToFibreProduct, presentationToModelFibreProduct, Category.assoc, pullback.lift_fst]
variable (Λ) in
def IsKap (κ : DerivedArrowOver (presentationToFibreProduct γ' γ δ ε) 0 (done Λ δ.E) (PullbackNearbyFibreProduct Λ γ' γ)) : Prop :=
  κ.comp (DerivedArrowOver.cartesianArrow (pullback.fst γ'.c₂ γ.c₁) (γ'.C.Ψ Λ)) (presentationToFibreProduct γ' γ δ ε ≫ pullback.fst γ'.c₂ γ.c₁) 0 =
    (DerivedArrowOver.u (ε.hom ≫ pullback.fst _ _ ≫ γ'.e)).comp (γ'.C.φΨ Λ) (presentationToFibreProduct γ' γ δ ε ≫ pullback.fst γ'.c₂ γ.c₁) 0 (kk_fst γ' γ δ ε)
theorem ex_kap : ∃ κ, IsKap Λ γ' γ δ ε κ :=
  ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst γ'.c₂ γ.c₁) (γ'.C.Ψ Λ)).bij (presentationToFibreProduct γ' γ δ ε) _ rfl 0 0 (add_zero 0) (done Λ δ.E)).2 _
variable (hd1 : δ.e ≫ δ.d₁ = ε.hom ≫ eOne γ' γ) (hd2 : δ.e ≫ δ.d₂ = ε.hom ≫ eTwo γ' γ)
include hd1 in
theorem presentationToFibreProduct_comp_first_leg : presentationToFibreProduct γ' γ δ ε ≫ aOne γ' γ = (δ.e ≫ δ.d₁) ≫ A''.g := by
  rw [hd1, Category.assoc, Category.assoc, w₁_eq]
include hd2 in
theorem presentationToFibreProduct_comp_second_leg : presentationToFibreProduct γ' γ δ ε ≫ aTwo γ' γ = (δ.e ≫ δ.d₂) ≫ A.g := by
  rw [hd2, Category.assoc, Category.assoc, w₂_eq]
theorem u_comp {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z} (h : f ≫ g = fg) :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 h (add_zero 0) = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h
theorem u_congr {X Y Z : SmallScheme₂} {N : D Λ Z} {f : Y ⟶ Z} (φ : DerivedArrowOver f 0 (done Λ Y) N) {z z' : X ⟶ Y} {y : X ⟶ Z}
    (e : z = z') (hz : z ≫ f = y) (hz' : z' ≫ f = y) :
    (DerivedArrowOver.u (Λ := Λ) z).comp φ y 0 hz = (DerivedArrowOver.u z').comp φ y 0 hz' := by
  subst e; rfl
theorem kap_comp (hM : (γ'.C.φΨ Λ).comp (psi Λ γ'.c₁ γ'.d₁ γ'.w₁) (γ'.C.g ≫ γ'.c₁) 0 =
      (DerivedArrowOver.u γ'.d₁).comp (A''.φΨ Λ) (γ'.C.g ≫ γ'.c₁) 0 γ'.w₁)
    (κ : DerivedArrowOver (presentationToFibreProduct γ' γ δ ε) 0 (done Λ δ.E) (PullbackNearbyFibreProduct Λ γ' γ)) (hκ : IsKap Λ γ' γ δ ε κ) :
    κ.comp (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).α (presentationToFibreProduct γ' γ δ ε ≫ aOne γ' γ) 0 rfl =
      (DerivedArrowOver.u (δ.e ≫ δ.d₁)).comp (A''.φΨ Λ) (presentationToFibreProduct γ' γ δ ε ≫ aOne γ' γ) 0 (presentationToFibreProduct_comp_first_leg γ' γ δ ε hd1).symm := by
  have h3 : ((ε.hom ≫ pullback.fst _ _ ≫ γ'.e) ≫ γ'.d₁) ≫ A''.g =
      presentationToFibreProduct γ' γ δ ε ≫ pullback.fst γ'.c₂ γ.c₁ ≫ γ'.c₁ := by
    rw [presentationToFibreProduct_comp_first_leg γ' γ δ ε hd1, hd1]
    simp only [Category.assoc]
  show κ.comp ((DerivedArrowOver.cartesianArrow (pullback.fst γ'.c₂ γ.c₁) (γ'.C.Ψ Λ)).comp (psi Λ γ'.c₁ γ'.d₁ γ'.w₁) (aOne γ' γ) 0)
    (presentationToFibreProduct γ' γ δ ε ≫ aOne γ' γ) 0 = _
  rw [← DerivedArrowOver.comp_assoc κ _ _ rfl rfl (Category.assoc _ _ _) (add_zero 0) (add_zero 0) (add_zero 0), hκ,
    DerivedArrowOver.comp_assoc _ _ _ (kk_fst γ' γ δ ε) rfl (Category.assoc _ _ _) (add_zero 0) (add_zero 0) (add_zero 0), hM,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (ε.hom ≫ pullback.fst _ _ ≫ γ'.e)) (DerivedArrowOver.u γ'.d₁) (A''.φΨ Λ)
      (ef := (ε.hom ≫ pullback.fst _ _ ≫ γ'.e) ≫ γ'.d₁) rfl γ'.w₁ h3 (add_zero 0) (add_zero 0) (add_zero 0),
    u_comp _ _ rfl]
  exact u_congr _ (by rw [hd1]; simp only [Category.assoc]) _ _
include hd2 in
theorem presentationToFibreProduct_compositeZigzag_second_leg : presentationToFibreProduct γ' γ δ ε ≫ (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).a₂ = (δ.e ≫ δ.d₂) ≫ A.g := presentationToFibreProduct_comp_second_leg γ' γ δ ε hd2
variable (Λ) in
def GenTr : Prop := ∀ (κ : DerivedArrowOver (presentationToFibreProduct γ' γ δ ε) 0 (done Λ δ.E) (PullbackNearbyFibreProduct Λ γ' γ)), IsKap Λ γ' γ δ ε κ →
  ∀ (τE : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) (chosenDerivedPush (δ.e ≫ δ.d₂) (done Λ δ.E))), IsTr (derivedPushArrow (δ.e ≫ δ.d₂) (done Λ δ.E)) τE →
  ∀ (η : DerivedArrowOver A.g 0 (chosenDerivedPush (δ.e ≫ δ.d₂) (done Λ δ.E)) (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).P),
    (derivedPushArrow (δ.e ≫ δ.d₂) (done Λ δ.E)).comp η (presentationToFibreProduct γ' γ δ ε ≫ (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).a₂) 0
      (presentationToFibreProduct_compositeZigzag_second_leg γ' γ hp' hp hC' hC δ ε hd2).symm =
      ((δ.weightClass Λ).comp κ (presentationToFibreProduct γ' γ δ ε) 0).comp (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).φ (presentationToFibreProduct γ' γ δ ε ≫ (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).a₂) 0 →
    (A.φΨ Λ).comp (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).τ A.g 0 = τE.comp η A.g 0
include hd1 in
theorem pres_of (hM : (γ'.C.φΨ Λ).comp (psi Λ γ'.c₁ γ'.d₁ γ'.w₁) (γ'.C.g ≫ γ'.c₁) 0 =
      (DerivedArrowOver.u γ'.d₁).comp (A''.φΨ Λ) (γ'.C.g ≫ γ'.c₁) 0 γ'.w₁)
    (hT : GenTr Λ γ' γ hp' hp hC' hC δ ε hd2) : (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).Pres δ := by
  obtain ⟨κ, hκ⟩ := ex_kap (Λ := Λ) γ' γ δ ε
  have hφ := derivedPushArrow_push (δ.e ≫ δ.d₂) (ZigzagOfCorrespondence.bdd_done (Λ := Λ) δ.E)
  obtain ⟨τE, hτ, -⟩ := exists_isTr (δ.e ≫ δ.d₂) hφ
  obtain ⟨η, hη⟩ := (hφ.bij A.g (presentationToFibreProduct γ' γ δ ε ≫ (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).a₂) (presentationToFibreProduct_compositeZigzag_second_leg γ' γ hp' hp hC' hC δ ε hd2).symm
    0 0 (add_zero 0) (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).P).2
    (((δ.weightClass Λ).comp κ (presentationToFibreProduct γ' γ δ ε) 0).comp (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).φ (presentationToFibreProduct γ' γ δ ε ≫ (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).a₂) 0)
  exact ⟨o_eq γ' γ, presentationToFibreProduct γ' γ δ ε, presentationToFibreProduct_comp_first_leg γ' γ δ ε hd1, presentationToFibreProduct_comp_second_leg γ' γ δ ε hd2, κ, _, derivedPushArrow _ _, τE, η,
    kap_comp γ' γ hp' hp hC' hC δ ε hd1 hM κ hκ, hφ, hτ, hη, hT κ hκ τE hτ η hη⟩
end CompositePresentationTrace
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CorrespondenceFibreProduct CompositeZigzag
variable {Λ : Type} [CommRing Λ] {l : ℕ}
namespace CompositeAdmissible
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem lift_pt {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A) (δ : WeightedCorrespondence A'' A)
    (hz : ∀ z : δ.C.M, ∃ z' : ModelFibreProduct γ' γ, aOne γ' γ z' = δ.c₁ z ∧ aTwo γ' γ z' = δ.c₂ z) (z : δ.C.M) :
    ∃ (z' : γ'.C.M) (z₀ : γ.C.M), γ'.c₁ z' = δ.c₁ z ∧ γ'.c₂ z' = γ.c₁ z₀ ∧ γ.c₂ z₀ = δ.c₂ z := by
  obtain ⟨u, h1, h2⟩ := hz z
  refine ⟨pullback.fst γ'.c₂ γ.c₁ u, pullback.snd γ'.c₂ γ.c₁ u, ?_, ?_, ?_⟩
  · rw [← h1, Scheme.Hom.comp_apply]
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  · rw [← h2, Scheme.Hom.comp_apply]
theorem adm_of {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A) (δ : WeightedCorrespondence A'' A)
    (hz : ∀ z : δ.C.M, ∃ z' : ModelFibreProduct γ' γ, aOne γ' γ z' = δ.c₁ z ∧ aTwo γ' γ z' = δ.c₂ z) (s'' : TruncationPiece A''.M) (s : TruncationPiece A.M)
    (h : (s.pre (aTwo γ' γ)).TruncationPieceLeOver (aOne γ' γ) s'') : δ.Adm s'' s := by
  intro z
  obtain ⟨u, h1, h2⟩ := hz z
  obtain ⟨hF, hY⟩ := h u
  refine ⟨fun hz => ?_, fun hy hn => ?_⟩
  · show δ.c₁ z ∈ s''.F
    rw [← h1]; exact hF (show aTwo γ' γ u ∈ s.F by rw [h2]; exact hz)
  · have hy' : aTwo γ' γ u ∈ s.Y := by rw [h2]; exact hy
    have hn' : aOne γ' γ u ∉ s''.F := by rw [h1]; exact hn
    obtain ⟨y1, y2, y3⟩ := hY hy' hn'
    refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
    · show δ.c₁ z ∈ s''.Y
      rw [← h1]; exact y1
    · show δ.c₁ z ∈ s''.t.T
      rw [← h1]; exact y2 (show aTwo γ' γ u ∈ s.t.T by rw [h2]; exact ht)
    · show δ.c₁ z ∈ s''.t.T'
      rw [← h1]; exact y3 (show aTwo γ' γ u ∈ s.t.T' by rw [h2]; exact ht)
end CompositeAdmissible
variable (Λ l) in
def CompositeZigzagPresents : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A'' A' A : IntegralModel₂ O K) (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
  (hp' : UniversalPushforwardBaseChange Λ γ'.c₂) (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hC' : (γ'.C.Ψ Λ).IsGE 0) (hC : (γ.C.Ψ Λ).IsGE 0) (δ : WeightedCorrespondence A'' A)
  (ε : δ.E ≅ PresentationFibreProduct γ' γ), δ.e ≫ δ.d₁ = ε.hom ≫ eOne γ' γ → δ.e ≫ δ.d₂ = ε.hom ≫ eTwo γ' γ →
  (∀ x, δ.w x = wProd γ' γ (ε.hom x)) → (compositeZigzagOnFibreProduct γ' γ hp' hp hC' hC).Pres δ
theorem opComp_of (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (i : ImgEx l) (g : GcPt l) (d : OpDef Λ l) (o : OperatorZigzag Λ l)
    (hX : CompositeZigzagPresents Λ l) : OpComp Λ l := by
  intro O K _ _ _ _ _ hl hL A'' A' A γ' γ h'' h'
  obtain ⟨δ, ε, hd1, hd2, hw, hz⟩ := i O K hl hL A'' A (aOne γ' γ) (aTwo γ' γ) (presentationToModelFibreProduct γ' γ)
    (eOne γ' γ) (eTwo γ' γ) (wProd γ' γ) (o_eq γ' γ) (w₁_eq γ' γ) (w₂_eq γ' γ)
  have ma := a O K hl hL
  have d' := d O K hl hL A'' A' γ' h''
  have d₀ := d O K hl hL A' A γ h'
  have hC' := (ma.1 γ'.C).2.2.1
  have hC := (ma.1 γ.C).2.2.1
  refine ⟨δ, FibreProductPoints.rel_iff γ' γ g hl hL δ ε hd1 hd2, FibreProductPoints.hk_eq γ' γ g hl hL δ ε hd1 hd2 hw,
    CompositeAdmissible.lift_pt γ' γ δ hz, fun s'' s' s h1 h2 => ?_⟩
  obtain ⟨hξA, hcomp⟩ := xi_comp γ' γ d'.1 d₀.1 hC' hC p (ma.1 A').2.2.1 (ma.1 A).2.2.1 (ma.1 A'').2.2.1
    s'' s' s h1 h2
  have hδA : δ.Adm s'' s := CompositeAdmissible.adm_of γ' γ δ hz s'' s hξA
  refine ⟨hδA, fun b => LinearMap.ext fun y => ?_⟩
  have hpres := hX O K hl hL A'' A' A γ' γ d'.1 d₀.1 hC' hC δ ε hd1 hd2 hw
  have hO := o O K hl hL A'' A δ (compositeZigzagOnFibreProduct γ' γ d'.1 d₀.1 hC' hC) h'' hpres s'' s hδA hξA b
  have i1 : γ'.IsOp Λ s'' s' b y (γ'.op Λ s'' s' b y) := (d'.2.2.2.2 s'' s' h1 b y _).2 rfl
  have i2 : γ.IsOp Λ s' s b (γ'.op Λ s'' s' b y) (γ.op Λ s' s b (γ'.op Λ s'' s' b y)) :=
    (d₀.2.2.2.2 s' s h2 b _ _).2 rfl
  exact ((hO y _).1 (hcomp b _ _ _ i1 i2)).symm
variable (Λ l) in
def TrGenX : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A'' A' A : IntegralModel₂ O K) (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
  (hp' : UniversalPushforwardBaseChange Λ γ'.c₂) (hp : UniversalPushforwardBaseChange Λ γ.c₂) (hC' : (γ'.C.Ψ Λ).IsGE 0) (hC : (γ.C.Ψ Λ).IsGE 0) (δ : WeightedCorrespondence A'' A)
  (ε : δ.E ≅ PresentationFibreProduct γ' γ), δ.e ≫ δ.d₁ = ε.hom ≫ eOne γ' γ → ∀ hd2 : δ.e ≫ δ.d₂ = ε.hom ≫ eTwo γ' γ,
  (∀ x, δ.w x = wProd γ' γ (ε.hom x)) → CompositePresentationTrace.GenTr Λ γ' γ hp' hp hC' hC δ ε hd2
theorem compositeZigzagPresents_of_modelBasicProperties (a : ModelBasicProperties Λ l) (hT : TrGenX Λ l) : CompositeZigzagPresents Λ l := by
  intro O K _ _ _ _ _ hl hL A'' A' A γ' γ hp' hp hC' hC δ ε hd1 hd2 hw
  exact CompositePresentationTrace.pres_of γ' γ hp' hp hC' hC δ ε hd1 hd2 ((a O K hl hL).2.1 γ'.C A'' γ'.c₁ γ'.d₁ γ'.w₁).1
    (hT O K hl hL A'' A' A γ' γ hp' hp hC' hC δ ε hd1 hd2 hw)
theorem opComp_of_tr (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (i : ImgEx l) (g : GcPt l) (d : OpDef Λ l) (o : OperatorZigzag Λ l)
    (hT : TrGenX Λ l) : OpComp Λ l := opComp_of p a i g d o (compositeZigzagPresents_of_modelBasicProperties a hT)
end NearbyCycles
end
end
