import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.GenericPointSpecialisation
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CoverGraphCorrespondence
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem graph_closed {B A : IntegralModel₂ O K} (p : Cov B A) :
    IsClosedImmersion (pullback.lift p.π (𝟙 B.M) (p.ov.trans (Category.id_comp B.f).symm)) := by
  have h : pullback.lift p.π (𝟙 B.M) (p.ov.trans (Category.id_comp B.f).symm) ≫ pullback.snd A.f B.f = 𝟙 B.M :=
    pullback.lift_snd _ _ _
  have : IsClosedImmersion (pullback.lift p.π (𝟙 B.M) (p.ov.trans (Category.id_comp B.f).symm) ≫
      pullback.snd A.f B.f) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd A.f B.f)

def gr {B A : IntegralModel₂ O K} (p : Cov B A) : WeightedCorrespondence A B where
  C := B
  c₁ := p.π
  c₂ := 𝟙 B.M
  o₁ := p.ov
  o₂ := Category.id_comp _
  cl := graph_closed p
  d₁ := p.d
  d₂ := 𝟙 B.G
  w₁ := p.w
  w₂ := by simp
  E := B.G
  e := 𝟙 B.G
  fin₁ := by rw [Category.id_comp]; infer_instance
  et₁ := by rw [Category.id_comp]; infer_instance
  fin₂ := by rw [Category.id_comp]; infer_instance
  et₂ := by rw [Category.id_comp]; infer_instance
  w := LocallyConstant.const _ 1

theorem map_id {B : IntegralModel₂ O K} (z : B.Pt) (h : 𝟙 B.M ≫ B.f = B.f) : z.map (𝟙 B.M) h = z :=
  Subtype.ext (Category.comp_id _)

theorem gr_wt {B A : IntegralModel₂ O K} (p : Cov B A) (z : (gr p).C.Pt) : (gr p).wt z = 1 := by
  unfold WeightedCorrespondence.wt
  let u : Unique {x : Sp K ⟶ (gr p).E // x ≫ (gr p).e = z.gen} :=
    { default := ⟨z.gen, Category.comp_id _⟩
      uniq := fun x => Subtype.ext (by
        have := x.2; simp only [gr] at this ⊢; rw [Category.comp_id] at this; exact this) }
  rw [@finsum_unique _ _ _ u]
  rfl

theorem graph_apply_single {B A : IntegralModel₂ O K} (p : Cov B A) (y' : B.Pt) :
    (gr p).hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1 := by
  unfold WeightedCorrespondence.hk
  rw [Finsupp.linearCombination_single, one_smul]
  let u : Unique {z : (gr p).C.Pt // z.map (gr p).c₂ (gr p).o₂ = y'} :=
    { default := ⟨y', map_id (B := B) y' _⟩
      uniq := fun z => Subtype.ext (by
        have := z.2; rw [show z.1.map (gr p).c₂ (gr p).o₂ = z.1 from map_id (B := B) z.1 _] at this; exact this) }
  rw [@finsum_unique _ _ _ u]
  have hw : (gr p).wt (default : {z : (gr p).C.Pt // z.map (gr p).c₂ (gr p).o₂ = y'}).1 = 1 := gr_wt p _
  rw [hw]
  rfl

theorem gr_adm {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (h : s'.TruncationPieceLeOver p.π s) : (gr p).Adm s s' := by
  intro y
  exact h y

end CoverGraphCorrespondence
section
variable {Λ : Type} [CommRing Λ] {l : ℕ}
open IntegralModel₂ MiddleDegreeVanishing

theorem CoverGraphCorrespondence.op_eq_gr (hLin : OpLin Λ l) (hZ : OpZero Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {B A : IntegralModel₂ O K} (p : Cov B A) (γ : WeightedCorrespondence A B)
    (hA : A.HasProperBaseChange Λ) (hk : ∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) (s : TruncationPiece A.M)
    (s' : TruncationPiece B.M) (hγ : γ.Adm s s') (hle : s'.TruncationPieceLeOver p.π s) (hT : s'.t.T ⊆ B.sp) (b : ℤ) :
    γ.op Λ s s' b = (CoverGraphCorrespondence.gr p).op Λ s s' b := by
  obtain ⟨δ, -, hδ, hop⟩ := hLin O K hl hL A B γ (CoverGraphCorrespondence.gr p) 1 (-1) hA
  obtain ⟨hδa, hδop⟩ := hop s s' hγ (CoverGraphCorrespondence.gr_adm p s s' hle)
  have hk0 : δ.hk = 0 := by
    rw [hδ]
    apply Finsupp.lhom_ext
    intro a c
    have e : Finsupp.single a c = c • Finsupp.single a (1 : ℤ) := by rw [Finsupp.smul_single_one]
    rw [e, map_smul, map_smul]
    simp [hk, CoverGraphCorrespondence.graph_apply_single]
  have h0 := hZ O K hl hL A B δ hA hk0 s s' hδa hT b
  rw [hδop b, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace NearbyCycles
namespace PieceClosureFiniteness
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def clL {X : SmallScheme₂} (s : TruncationPiece X) : Closeds X := ⟨closure s.L, isClosed_closure⟩
abbrev ReducedClosure {X : SmallScheme₂} (s : TruncationPiece X) : SmallScheme₂ := (Scheme.IdealSheafData.vanishingIdeal (clL s)).subscheme
abbrev ιs {X : SmallScheme₂} (s : TruncationPiece X) : ReducedClosure s ⟶ X := (Scheme.IdealSheafData.vanishingIdeal (clL s)).subschemeι


theorem range_ιs {X : SmallScheme₂} (s : TruncationPiece X) : Set.range (ιs s).base = closure s.L := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem reducedClosure_incl_mem_closure {X : SmallScheme₂} (s : TruncationPiece X) (z : ReducedClosure s) : ιs s z ∈ closure s.L := by
  rw [← range_ιs]; exact ⟨z, rfl⟩

instance {X : SmallScheme₂} [IsQuasiCompactSeparated X] (s : TruncationPiece X) : IsQuasiCompactSeparated (ReducedClosure s) where
  qc := (ιs s).isClosedEmbedding.compactSpace
  sep := by
    have : IsSeparated (ιs s ≫ terminal.from X) := inferInstance
    constructor
    rw [Subsingleton.elim (terminal.from (ReducedClosure s)) (ιs s ≫ terminal.from X)]
    exact this

variable {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M)

theorem point_map_pt {X Y : IntegralModel₂ O K} (x : X.SpecialFibrePoints₂) (a : X.M ⟶ Y.M) (h : a ≫ Y.f = X.f) : (x.map a h).pt = a x.pt := rfl

theorem adF (hF : s'.F = p.π.base ⁻¹' s.F) (z : ReducedClosure s') : (ιs s' ≫ p.π) z ∈ s.F → ιs s' z ∈ s'.F := by
  intro h; rw [hF]; exact h

theorem adY (hLe : s'.TruncationPieceLeOver p.π s) (hF : s'.F = p.π.base ⁻¹' s.F)
    (hY : s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π.base ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) (hT' : ∀ y ∈ s'.L, p.π y ∉ s.t.T')
    (z : ReducedClosure s') : (ιs s' ≫ p.π) z ∈ (s.Y : Set A.M) → ιs s' z ∉ s'.F → (ιs s' ≫ p.π) z ∈ s.t.T ∧
      ιs s' z ∈ (s'.Y : Set B.M) ∧ ιs s' z ∈ s'.t.T ∧ ((ιs s' ≫ p.π) z ∈ s.t.T' → ιs s' z ∈ s'.t.T') := by
  intro hpY hnF
  have hy := reducedClosure_incl_mem_closure s' z
  have hyT : ιs s' z ∈ s'.t.T := closure_minimal (fun y hy => hy.2.1) s'.t.cT hy
  have hpY' : p.π (ιs s' z) ∈ (s.Y : Set A.M) := hpY
  have hyY : ιs s' z ∈ (s'.Y : Set B.M) := by
    rcases hY with h | h
    · rw [h]; exact hpY'
    · exact (h ⟨hpY', hy⟩).1
  have hpF : p.π (ιs s' z) ∉ s.F := fun h => hnF (by rw [hF]; exact h)
  obtain ⟨-, hTT, -⟩ := (hLe (ιs s' z)).2 hyY hpF
  refine ⟨hTT hyT, hyY, hyT, fun h => ?_⟩
  by_contra hn
  exact hT' _ ⟨hyY, hyT, hn⟩ h

theorem fin_sub (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂)
    (hβ : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') (x : A.SpecialFibrePoints₂) :
    Subsingleton {a : Sp (ResidueField O) ⟶ ReducedClosure s' // a ≫ (ιs s' ≫ p.π) = x.1 ∧ ιs s' (a (closedPoint _)) ∈ s'.L} := by
  have key : ∀ a : {a : Sp (ResidueField O) ⟶ ReducedClosure s' // a ≫ (ιs s' ≫ p.π) = x.1 ∧ ιs s' (a (closedPoint _)) ∈ s'.L},
      a.1 ≫ ιs s' = (β x).1 := by
    rintro ⟨a, ha, hL⟩
    let x' : B.SpecialFibrePoints₂ := ⟨a ≫ ιs s', by rw [← p.ov, Category.assoc, ← Category.assoc (ιs s'), ← Category.assoc a, ha, x.2]⟩
    have hx : x'.map p.π p.ov = x := Subtype.ext (by simp only [SpecialFibrePoints₂.map, x', Category.assoc]; exact ha)
    have := (hβ x' hL).2
    rw [hx] at this
    rw [this]
  constructor
  intro a a'
  apply Subtype.ext
  rw [← cancel_mono (ιs s'), key a, key a']

theorem fin_fin (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂)
    (hβ : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') (x : A.SpecialFibrePoints₂) :
    Finite {a : Sp (ResidueField O) ⟶ ReducedClosure s' // a ≫ (ιs s' ≫ p.π) = x.1 ∧ ιs s' (a (closedPoint _)) ∈ s'.L} := by
  have := fin_sub p s s' β hβ x
  infer_instance

end PieceClosureFiniteness
section
variable {Λ : Type} [CommRing Λ] {l : ℕ}
open IntegralModel₂ MiddleDegreeVanishing

theorem PieceClosureFiniteness.cover_apply_not_mem_removedClosed (hMd : ModelProperties Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M)
    (hsp : s'.t.T ⊆ B.sp) (hq : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L) :
    ∀ y ∈ s'.L, p.π y ∉ s.t.T' := by
  intro y hy hT
  have hlc : IsLocallyClosed (s'.L ∩ p.π.base ⁻¹' s.t.T') := by
    refine IsLocallyClosed.inter (IsLocallyClosed.inter s'.Y.isOpen.isLocallyClosed ?_)
      (s.t.cT'.preimage p.π.base.hom.continuous).isLocallyClosed
    rw [Set.sdiff_eq]
    exact IsLocallyClosed.inter s'.t.cT.isLocallyClosed s'.t.cT'.isOpen_compl.isLocallyClosed
  obtain ⟨y₀, hy₀⟩ := (hMd O K hl hL).1 B |>.2.2.2.2.2.2.2.2 _ hlc
    (fun z hz => hsp hz.1.2.1) ⟨y, hy, hT⟩
  exact (hq y₀.red hy₀.1).2.2 hy₀.2
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace InverseCoverWeights
open IntegralModel₂ MiddleDegreeVanishing PieceClosureFiniteness
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem graph_closed' {B A : IntegralModel₂ O K} (p : Cov B A) :
    IsClosedImmersion (pullback.lift (𝟙 B.M) p.π ((Category.id_comp B.f).trans p.ov.symm)) := by
  have h : pullback.lift (𝟙 B.M) p.π ((Category.id_comp B.f).trans p.ov.symm) ≫ pullback.fst B.f A.f = 𝟙 B.M :=
    pullback.lift_fst _ _ _
  have : IsClosedImmersion (pullback.lift (𝟙 B.M) p.π ((Category.id_comp B.f).trans p.ov.symm) ≫
      pullback.fst B.f A.f) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst B.f A.f)

variable {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M)

theorem closureIncl_comp_structureMap (s' : TruncationPiece B.M) : ιs s' ≫ B.f = (ιs s' ≫ p.π) ≫ A.f := by rw [Category.assoc, p.ov]

theorem cl_c : IsClosedImmersion (pullback.lift (ιs s') (ιs s' ≫ p.π) (closureIncl_comp_structureMap p s')) := by
  have e : pullback.lift (ιs s') (ιs s' ≫ p.π) (closureIncl_comp_structureMap p s') =
      ιs s' ≫ pullback.lift (𝟙 B.M) p.π ((Category.id_comp B.f).trans p.ov.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [e]
  have := graph_closed' p
  infer_instance

variable (Λ) in
def ψp : DerivedArrowOver p.π 0 (s'.ob (B.Ψ Λ)) (s.ob (A.Ψ Λ)) := TruncationPiece.lo s' s (psi Λ p.π p.d p.w)

variable (Λ) in
def vC : DerivedArrowOver (ιs s' ≫ p.π) 0 ((derivedEtalePullback Λ (ιs s')).obj (s'.ob (B.Ψ Λ))) (s.ob (A.Ψ Λ)) :=
  (DerivedArrowOver.cartesianArrow (ιs s') (s'.ob (B.Ψ Λ))).comp (ψp Λ p s s') (ιs s' ≫ p.π) 0

def kap (hB : B.HasProperBaseChange Λ) (hF : s'.F = p.π.base ⁻¹' s.F) (hLe : s'.TruncationPieceLeOver p.π s)
    (hY : s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π.base ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) (hT' : ∀ y ∈ s'.L, p.π y ∉ s.t.T')
    (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂) (hβ : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x')
    (hφ : (vC Λ p s s').IsPush) : CutCohomologicalCorrespondence Λ B A s' s where
  C := ReducedClosure s'
  c₁ := ιs s'
  c₂ := ιs s' ≫ p.π
  o := closureIncl_comp_structureMap p s'
  cl := cl_c p s'
  pbc := hB A.f (ιs s') (ιs s' ≫ p.π) (closureIncl_comp_structureMap p s') (cl_c p s') inferInstance
  P := s.ob (A.Ψ Λ)
  φ := vC Λ p s s'
  hφ := hφ
  u := DerivedArrowOver.id _
  adF := adF p s s' hF
  adY := adY p s s' hLe hF hY hT'
  fin := fun x _ => fin_fin p s s' β hβ x

end InverseCoverWeights
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open IntegralModel₂ MiddleDegreeVanishing

def InverseCoverWeights.GrOp : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ → IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' →
    s'.TruncationPieceLeOver p.π s → ∀ (b : ℤ) (y : HS Λ A s b), (CoverGraphCorrespondence.gr p).op Λ s s' b y = (InverseCoverWeights.ψp Λ p s s').act y b

def InverseCoverWeights.LimitPieceSupportInClosure : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (B : IntegralModel₂ O K) (s' : TruncationPiece B.M), IsSmoothLocusPiece B s' → VanOn (s'.ob (B.Ψ Λ)) (closure s'.L)ᶜ

def InverseCoverWeights.InvPush : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F →
    s'.Y ≤ p.π ⁻¹ᵁ s.Y → (s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    (InverseCoverWeights.ψp Λ p s s').IsPush

def InverseCoverWeights.WtInv : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂) (hB : B.HasProperBaseChange Λ)
    (hF : s'.F = p.π.base ⁻¹' s.F) (hLe : s'.TruncationPieceLeOver p.π s)
    (hY : s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π.base ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) (hT' : ∀ y ∈ s'.L, p.π y ∉ s.t.T')
    (hβ : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x')
    (hφ : (InverseCoverWeights.vC Λ p s s').IsPush), A.HasProperBaseChange Λ → IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.Y ≤ p.π ⁻¹ᵁ s.Y →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    (InverseCoverWeights.kap p s s' hB hF hLe hY hT' β hβ hφ).IsWt fun x => Finsupp.single (β x) 1
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GraphTraceOperator
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem tr_id {X : SmallScheme₂} {P : D Λ X} (φ τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (hφ : φ.IsPush) (ht : IsTr φ τ) : τ = φ := by
  have hc : φ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).1 hφ
  obtain ⟨c, hc'⟩ := (hφ.bij (𝟙 X) (𝟙 X) (Category.id_comp _) 0 0 (add_zero 0) (done Λ X)).2 (DerivedArrowOver.id _)
  have hT := ht (T := X) (X' := X) (g := 𝟙 X) (g' := 𝟙 X) (c' := 𝟙 X) φ (DerivedArrowOver.id P)
    ⟨IsPullback.id_horiz (𝟙 X), DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.id_isCartesianOfDegree _, by
      show φ.comp (DerivedArrowOver.id P) (𝟙 X) 0 = (DerivedArrowOver.cst (𝟙 X) _).comp φ (𝟙 X) 0
      rw [DerivedArrowOver.cst_id, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]⟩
    Unit (fun _ => 𝟙 X) (fun _ => Category.id_comp _) (fun x => ⟨(), ⟨x, rfl⟩, fun _ _ => rfl⟩) τ (by
      show τ.comp (DerivedArrowOver.id P) (𝟙 X) 0 = (DerivedArrowOver.cst (𝟙 X) _).comp τ (𝟙 X) 0
      rw [DerivedArrowOver.cst_id, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]) 0 c
  have hu : (DerivedArrowOver.u (𝟙 X) : DerivedArrowOver (𝟙 X) 0 (done Λ X) (done Λ X)) = DerivedArrowOver.id _ := DerivedArrowOver.cst_id _
  rw [Fintype.sum_unique, hu] at hT
  simp only [DerivedArrowOver.act_id_map, DerivedArrowOver.id_comp] at hT
  beta_reduce at hc'
  obtain ⟨α, hα⟩ := (hc.bij (𝟙 X) (𝟙 X) (Category.id_comp _) 0 0 (add_zero 0) (done Λ X)).2 τ
  have e1 : τ.comp c (𝟙 X) 0 = α := by
    rw [← hα, DerivedArrowOver.comp_assoc α φ c (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (add_zero 0) (add_zero 0), hc', DerivedArrowOver.comp_id]
  rw [← hα, ← e1, hT, hc']
  exact DerivedArrowOver.id_comp φ

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem graph_class_eq_id {B A : IntegralModel₂ O K} (p : Cov B A) : (CoverGraphCorrespondence.gr p).weightClass Λ = DerivedArrowOver.id (done Λ B.G) := by
  apply (lcEquiv (CoverGraphCorrespondence.gr p).E (ModuleCat.of Λ Λ)).injective
  unfold WeightedCorrespondence.weightClass
  rw [LinearEquiv.apply_symm_apply]
  ext x
  refine Eq.trans ?_ (lcEquiv_id (Λ := Λ) (X := B.G) x).symm
  simp only [CoverGraphCorrespondence.gr]
  exact Int.cast_one

theorem graph_trace_eq_chosenDerivedPush_id {B A : IntegralModel₂ O K} (p : Cov B A) (h : (CoverGraphCorrespondence.gr p).IsWeightedTrace Λ ((CoverGraphCorrespondence.gr p).trG Λ)) :
    (CoverGraphCorrespondence.gr p).trG Λ = derivedPushArrow (𝟙 B.G) (done Λ B.G) := by
  obtain ⟨P, φ, τE, η, hφ, htr, hcomp, hτ⟩ := h
  have hτE : τE = φ := tr_id (X := B.G) φ τE hφ htr
  rw [hτ, hτE]
  refine (hcomp.trans ?_ : _)
  rw [graph_class_eq_id]
  change ((DerivedArrowOver.id (done Λ B.G)).comp (DerivedArrowOver.cst (𝟙 B.G) _) (𝟙 B.G) 0).comp (derivedPushArrow (𝟙 B.G) (done Λ B.G)) (𝟙 B.G) 0 = _
  rw [DerivedArrowOver.cst_id, DerivedArrowOver.id_comp, DerivedArrowOver.id_comp]

theorem tr_gr {B A : IntegralModel₂ O K} (p : Cov B A) (hΨ : (B.φΨ Λ).IsPush)
    (htrG : (CoverGraphCorrespondence.gr p).trG Λ = derivedPushArrow (𝟙 B.G) (done Λ B.G))
    (h : ∃ χ : DerivedArrowOver B.g 0 (chosenDerivedPush (CoverGraphCorrespondence.gr p).d₂ (done Λ (CoverGraphCorrespondence.gr p).C.G)) ((CoverGraphCorrespondence.gr p).PP Λ), χ.IsPush ∧
      (derivedPushArrow (CoverGraphCorrespondence.gr p).d₂ _).comp χ ((CoverGraphCorrespondence.gr p).C.g ≫ (CoverGraphCorrespondence.gr p).c₂) 0 (CoverGraphCorrespondence.gr p).w₂ =
        ((CoverGraphCorrespondence.gr p).C.φΨ Λ).comp (derivedPushArrow (CoverGraphCorrespondence.gr p).c₂ _) ((CoverGraphCorrespondence.gr p).C.g ≫ (CoverGraphCorrespondence.gr p).c₂) 0 ∧
      (B.φΨ Λ).comp ((CoverGraphCorrespondence.gr p).tr Λ) B.g 0 = ((CoverGraphCorrespondence.gr p).trG Λ).comp χ B.g 0) :
    (CoverGraphCorrespondence.gr p).tr Λ = derivedPushArrow (𝟙 B.M) (B.Ψ Λ) := by
  obtain ⟨χ, -, h1, h2⟩ := h
  rw [htrG] at h2
  apply (hΨ.bij (𝟙 B.M) B.g (Category.comp_id _) 0 0 (add_zero 0) _).1
  change (B.φΨ Λ).comp ((CoverGraphCorrespondence.gr p).tr Λ) B.g 0 = (B.φΨ Λ).comp (derivedPushArrow (𝟙 B.M) (B.Ψ Λ)) B.g 0
  rw [h2]
  exact h1

end GraphTraceOperator
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem GraphTraceOperator.grOp (hP : PieceCalculus Λ) (hOD : OpDef Λ l) (hMd : ModelProperties Λ l) : InverseCoverWeights.GrOp Λ l := by
  intro O K _ _ _ _ _ hl hL B A p s s' hA hB hsA hsB hLe b y
  obtain ⟨-, hT, hχ, -, hop⟩ := hOD O K hl hL A B (CoverGraphCorrespondence.gr p) hA
  have hM := (hMd O K hl hL).1 B
  have htr := GraphTraceOperator.tr_gr p hM.2.2.2.1 (GraphTraceOperator.graph_trace_eq_chosenDerivedPush_id p hT) hχ
  have hbdd : Bdd (B.Ψ Λ) := ⟨0, hM.2.2.1⟩
  have hpush : (TruncationPiece.lo (s'.pre (𝟙 B.M)) s' (derivedPushArrow (𝟙 B.M) (B.Ψ Λ))).IsPush :=
    hP.push s' (derivedPushArrow (𝟙 B.M) (B.Ψ Λ)) (universalPushforwardBaseChange_integral _) hbdd (derivedPushArrow_push _ hbdd)
  obtain ⟨w, hw⟩ := (hpush.acyc b b (zero_add b)).2 ((InverseCoverWeights.ψp Λ p s s').act y b)
  symm
  refine (hop s s' (CoverGraphCorrespondence.gr_adm p s s' hLe) b y _).1 ⟨w, hw, ?_⟩
  rw [htr]
  exact hw
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing PieceClosureFiniteness InverseCoverWeights
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem rlInv (hP : PieceCalculus Λ) (hLin : OpLin Λ l) (hZ : OpZero Λ l) (hMd : ModelProperties Λ l) (hOD : OpDef Λ l) (hSu : LimitPieceSupportInClosure Λ l)
    (hIP : InvPush Λ l) (hWt : WtInv Λ l) : RealizesCoverInverse Λ l := by
  intro O K _ _ _ _ _ hl hL B A p γ s s' β hA hB hsA hsB _ hhk hLe hAdm hF hYle hY hβ1 hβ2
  have hop : ∀ b y, γ.op Λ s s' b y = (ψp Λ p s s').act y b := fun b y => by
    rw [CoverGraphCorrespondence.op_eq_gr hLin hZ hl hL p γ hA hhk s s' hAdm hLe hsB.2.2.1 b]
    exact GraphTraceOperator.grOp hP hOD hMd O K hl hL B A p s s' hA hB hsA hsB hLe b y
  have hψ : (ψp Λ p s s').IsPush := hIP hP hMd O K hl hL B A p s s' β hA hB hsA hsB hLe hF hYle hY hβ1 hβ2
  have hcart : (DerivedArrowOver.cartesianArrow (ιs s') (s'.ob (B.Ψ Λ))).IsPush :=
    DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by rw [range_ιs]; exact hSu O K hl hL B s' hsB)
  have hv : (vC Λ p s s').IsPush := hcart.comp hψ _ _
  have hbij : ∀ b, Function.Bijective (γ.op Λ s s' b) := fun b => by
    have e : (γ.op Λ s s' b : HS Λ A s b → HS Λ B s' b) = fun y => (ψp Λ p s s').act y b := funext (hop b)
    rw [e]
    exact hψ.acyc b b (zero_add b)
  have hT' := cover_apply_not_mem_removedClosed hMd hl hL p s s' hsB.2.2.1 fun x' h => (hβ1 x' h).1
  refine ⟨fun b => (LinearEquiv.ofBijective (γ.op Λ s s' b) (hbij b)).symm.toLinearMap, fun b => ⟨?_, ?_⟩,
    hsB, hsA, kap p s s' hB hF hLe hY hT' β hβ1 hv, fun b y => ?_,
    hWt O K hl hL B A p s s' β hB hF hLe hY hT' hβ1 hv hA hsA hsB hYle hβ2⟩
  · exact LinearMap.ext fun y => (LinearEquiv.ofBijective (γ.op Λ s s' b) (hbij b)).symm_apply_apply y
  · exact LinearMap.ext fun y => (LinearEquiv.ofBijective (γ.op Λ s s' b) (hbij b)).apply_symm_apply y
  · set w := (LinearEquiv.ofBijective (γ.op Λ s s' b) (hbij b)).symm y
    have hw : γ.op Λ s s' b w = y := (LinearEquiv.ofBijective (γ.op Λ s s' b) (hbij b)).apply_symm_apply y
    refine ⟨w, ?_, ?_⟩
    · show (vC Λ p s s').act w b = _
      unfold vC
      rw [← DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (ιs s') (s'.ob (B.Ψ Λ))) (ψp Λ p s s') w rfl (zero_add b) (zero_add b) (zero_add 0),
        ← hop, hw]
      rfl
    · show (DerivedArrowOver.id (s.ob (A.Ψ Λ))).act w b = w
      rw [DerivedArrowOver.act_id_map, DerivedArrowOver.id_comp]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceSupportVanishing
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X V : SmallScheme₂}

theorem piece_vanishesOn_compl (t : ClosedPair X) (K : D Λ X) : VanOn (LocalisedObject t K) (t.T \ t.T')ᶜ := by
  intro x hx
  by_cases h : x.pt ∈ t.T'
  · exact (lc t K).hι.1 x h
  · have hT : x.pt ∉ t.T := fun hT => hx ⟨hT, h⟩
    exact cpt_isZero_of_isCartesianOfDegree ((lc t K).hι.2 x h) ((lc t K).hρ.1 x hT)

theorem piece_vanishesOn_of_vanishesOn (t : ClosedPair X) {K : D Λ X} {S : Set X} (hK : VanOn K S) : VanOn (LocalisedObject t K) S := by
  intro x hx
  by_cases h : x.pt ∈ t.T'
  · exact (lc t K).hι.1 x h
  · have hP : IsZero ((derivedEtalePullback Λ x.x).obj (lc t K).P) := by
      by_cases hT : x.pt ∈ t.T
      · exact isZero_of_isCartesianOfDegree_of_isZero_pullback ((lc t K).hρ.2 x hT) (hK x hx)
      · exact (lc t K).hρ.1 x hT
    exact cpt_isZero_of_isCartesianOfDegree ((lc t K).hι.2 x h) hP

theorem piece_bounded (t : ClosedPair X) {K : D Λ X} (hK : Bdd K) : Bdd (LocalisedObject t K) := by
  obtain ⟨a, ha⟩ := hK
  have := ha
  have : (lc t K).P.IsGE a := IsRes.isGE (lc t K).hρ a
  exact ⟨a, IsSub.isGE (lc t K).hι a⟩

theorem pt_uniq {Ω : Type} [Field Ω] (z : Sp Ω) : z = closedPoint Ω := by
  exact Subsingleton.elim (α := PrimeSpectrum Ω) _ _

theorem push_open_van {k : V ⟶ X} {K : D Λ V} {M : D Λ X} {φ : DerivedArrowOver k 0 K M} (hφ : φ.IsPush) (hK : Bdd K)
    (U : X.Opens) (hv : VanOn K (k.base ⁻¹' (U : Set X))) : VanOn M U := by
  have sq := IsPullback.of_hasPullback k U.ι
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst k U.ι) K) (DerivedArrowOver.cartesianArrow U.ι M)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp' : φ'.IsPush := baseChangeAlong_etale k U.ι φ' φ _ _ hbc hK hφ
  have h0 : IsZero ((derivedEtalePullback Λ (pullback.fst k U.ι)).obj K) := by
    apply VanOn.res_isZero hv
    intro w
    show (pullback.fst k U.ι ≫ k).base w ∈ (U : Set X)
    rw [pullback.condition]
    have h := Set.mem_range_self (f := U.ι.base) ((pullback.snd k U.ι).base w)
    rw [U.range_ι] at h
    exact h
  have hU : IsZero ((derivedEtalePullback Λ U.ι).obj M) := cpt_isZero_of_push hp' h0
  intro x hx
  have hr : Set.range x.x.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [pt_uniq z, U.range_ι]
    exact hx
  have hfac : IsOpenImmersion.lift U.ι x.x hr ≫ U.ι = x.x := IsOpenImmersion.lift_fac _ _ _
  have hc := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree (IsOpenImmersion.lift U.ι x.x hr) ((derivedEtalePullback Λ U.ι).obj M))
    (DerivedArrowOver.cart_isCartesianOfDegree U.ι M) hfac (zero_add 0)
  exact cpt_isZero_of_isCartesianOfDegree hc (Functor.map_isZero _ hU)

theorem piece_vanOn_compl_closure (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : VanOn (s.ob K) (closure s.L)ᶜ := by
  have hJ : Bdd (LocalisedObject s.t K) := piece_bounded s.t hK
  have hinn : Bdd (s.inn K) := (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bdd hJ
  have hvi : VanOn (s.inn K) (s.Y.ι.base ⁻¹' (s.t.T \ s.t.T')ᶜ) :=
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) (piece_vanishesOn_compl s.t K)
  have hmid : VanOn (s.mid K) ((⟨(closure s.L)ᶜ, isClosed_closure.isOpen_compl⟩ : X.Opens) : Set X) := by
    refine push_open_van (derivedPushArrow_push s.Y.ι hinn) hinn _ (fun x hx => hvi x ?_)
    intro hm
    apply hx
    apply subset_closure
    refine ⟨?_, hm⟩
    have h := Set.mem_range_self (f := s.Y.ι.base) x.pt
    rw [s.Y.range_ι] at h
    exact h
  exact piece_vanishesOn_of_vanishesOn _ hmid

end PieceSupportVanishing

theorem limitPieceSupportInClosure_holds (Λ : Type) [CommRing Λ] (l : ℕ) : InverseCoverWeights.LimitPieceSupportInClosure Λ l := by
  intro O K _ _ _ _ _ _ _ B s' _
  exact PieceSupportVanishing.piece_vanOn_compl_closure s' ((derivedPushArrow_push B.g (bounded_single₂ _)).bdd (bounded_single₂ _))

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardOfFibres
variable {Λ : Type} [CommRing Λ] {X S : SmallScheme₂}

theorem push_of_fibres [IsQuasiCompactSeparated S] {p : X ⟶ S} (hp : UniversalPushforwardBaseChange Λ p) {K' : D Λ X} {K : D Λ S} (ψ : DerivedArrowOver p 0 K' K)
    (hK' : Bdd K')
    (h : ∀ x : GPt S, x.Small → ∀ ψx : DerivedArrowOver (pullback.snd p x.x) 0 ((derivedEtalePullback Λ (pullback.fst p x.x)).obj K')
      ((derivedEtalePullback Λ x.x).obj K), IsBC ψx ψ (DerivedArrowOver.cartesianArrow _ K') (DerivedArrowOver.cartesianArrow x.x K) → ψx.IsPush) : ψ.IsPush := by
  obtain ⟨a, ha⟩ := hK'
  have := ha
  obtain ⟨L₀, φ₀, -, hφ₀⟩ := DerivedArrowOver.exists_push p K' a
  obtain ⟨c, hc⟩ := (hφ₀.bij (𝟙 S) p (Category.comp_id p) 0 0 (add_zero 0) K).2 ψ
  have hcc : c.IsCartesianOfDegree := by
    apply DerivedArrowOver.isCartesianOfDegree_of_small c
    intro x hx
    have sq := IsPullback.of_hasPullback p x.x
    have hid : IsPullback (𝟙 X) p p (𝟙 S) := IsPullback.of_id_fst
    obtain ⟨φx, hbx⟩ := exists_isBC sq φ₀ (DerivedArrowOver.cartesianArrow (pullback.fst p x.x) K') (DerivedArrowOver.cartesianArrow x.x L₀)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hφx : φx.IsPush := hp p (𝟙 X) (𝟙 S) hid x.x φx φ₀ _ _ hbx ⟨a, ha⟩ hφ₀
    obtain ⟨ψx, hbψ⟩ := exists_isBC sq ψ (DerivedArrowOver.cartesianArrow (pullback.fst p x.x) K') (DerivedArrowOver.cartesianArrow x.x K)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hψx := h x hx ψx hbψ
    obtain ⟨d, hd⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x K).bij (𝟙 _) (x.x ≫ 𝟙 S) (by simp) 0 0 (zero_add 0)
      ((derivedEtalePullback Λ x.x).obj L₀)).2 ((DerivedArrowOver.cartesianArrow x.x L₀).comp c (x.x ≫ 𝟙 S) 0)
    simp only at hd hc
    have hinj := ((DerivedArrowOver.cart_isCartesianOfDegree x.x K).bij (pullback.snd p x.x) (pullback.fst p x.x ≫ p) sq.w.symm 0 0
      (zero_add 0) ((derivedEtalePullback Λ (pullback.fst p x.x)).obj K')).1
    have heq : φx.comp d (pullback.snd p x.x) 0 = ψx := by
      apply hinj
      simp only
      rw [DerivedArrowOver.comp_assoc φx d (DerivedArrowOver.cartesianArrow x.x K) (Category.comp_id _) (by simp : 𝟙 (Sp x.Ω) ≫ x.x = x.x ≫ 𝟙 S) sq.w.symm (add_zero 0) (add_zero 0)
        (add_zero 0), hd, ← DerivedArrowOver.comp_assoc φx (DerivedArrowOver.cartesianArrow x.x L₀) c sq.w.symm (rfl : x.x ≫ 𝟙 S = x.x ≫ 𝟙 S) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hbx.w,
        DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (pullback.fst p x.x) K') φ₀ c rfl (Category.comp_id p) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hc, ← hbψ.w]
    have hdp : d.IsPush := DerivedArrowOver.IsPush.of_comp (Category.comp_id _) (add_zero 0) (heq ▸ hψx) hφx
    rw [← hd]
    exact DerivedArrowOver.IsCartesianOfDegree.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree d).1 hdp) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by simp) (add_zero 0)
  rw [← hc]
  exact DerivedArrowOver.IsPush.comp hφ₀ ((DerivedArrowOver.isPush_iff_isCartesianOfDegree c).2 hcc) (Category.comp_id p) (add_zero 0)

end PushforwardOfFibres
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceVanishingLocus
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem properBaseChange_cover {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {B A : IntegralModel₂ O K} (p : Cov B A)
    (hB : B.HasProperBaseChange Λ) : UniversalPushforwardBaseChange Λ p.π :=
  hB A.f (𝟙 B.M) p.π ((Category.id_comp B.f).trans p.ov.symm) (InverseCoverWeights.graph_closed' p) inferInstance

theorem mem_range_ι (U : X.Opens) (z : U.toScheme) : U.ι.base z ∈ (U : Set X) := by
  have h := Set.mem_range_self (f := U.ι.base) z
  rw [U.range_ι] at h
  exact h

theorem piece_vanOn_diff (hP : PieceCalculus Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) :
    VanOn (s.ob K) ((s.Y : Set X) \ s.L) := by
  have hJ : Bdd (LocalisedObject s.t K) := PieceSupportVanishing.piece_bounded s.t hK
  have hvi : VanOn (s.inn K) (s.Y.ι.base ⁻¹' (s.t.T \ s.t.T')ᶜ) :=
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) (PieceSupportVanishing.piece_vanishesOn_compl s.t K)
  intro x hx
  have hr : Set.range x.x.base ⊆ Set.range s.Y.ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [PieceSupportVanishing.pt_uniq z, s.Y.range_ι]
    exact hx.1
  have hfac : IsOpenImmersion.lift s.Y.ι x.x hr ≫ s.Y.ι = x.x := IsOpenImmersion.lift_fac _ _ _
  have hc := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree (IsOpenImmersion.lift s.Y.ι x.x hr) (s.inn K)) (hP.res s hK) hfac
    (zero_add 0)
  refine cpt_isZero_of_isCartesianOfDegree hc (hvi ⟨x.Ω, IsOpenImmersion.lift s.Y.ι x.x hr⟩ ?_)
  intro hm
  apply hx.2
  have e : s.Y.ι.base ((IsOpenImmersion.lift s.Y.ι x.x hr).base (closedPoint x.Ω)) = x.pt := by
    show (IsOpenImmersion.lift s.Y.ι x.x hr ≫ s.Y.ι).base (closedPoint x.Ω) = x.pt
    rw [hfac]
    rfl
  refine ⟨hx.1, ?_⟩
  rw [← e]
  exact hm

theorem piece_vanOn_compl_union_boundary (hP : PieceCalculus Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) :
    VanOn (s.ob K) (s.L ∪ (closure s.L \ ((s.Y : Set X) ∪ s.F)))ᶜ := by
  intro x hx
  by_cases h1 : x.pt ∈ closure s.L
  · by_cases h2 : x.pt ∈ s.F
    · exact (lc (pairUnivClosed s.F s.cF) (s.mid K)).hι.1 x h2
    · by_cases h3 : x.pt ∈ (s.Y : Set X)
      · exact piece_vanOn_diff hP s hK x ⟨h3, fun h => hx (Or.inl h)⟩
      · exact absurd (Or.inr ⟨h1, fun h => h.elim h3 h2⟩) hx
  · exact PieceSupportVanishing.piece_vanOn_compl_closure s hK x h1

theorem map_L {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {B A : IntegralModel₂ O K} (p : Cov B A)
    (s : TruncationPiece A.M) (s' : TruncationPiece B.M)
    (hpt : ∀ T : Set B.M, IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T)
    (hT : s'.t.T ⊆ B.sp) (hLe : s'.TruncationPieceLeOver p.π s) (hF : s'.F = p.π.base ⁻¹' s.F)
    (hβ : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L) {z : B.M} (hz : z ∈ s'.L) :
    p.π.base z ∈ s.L := by
  have hnF : p.π.base z ∉ s.F := fun h => Set.disjoint_left.1 s'.dj (by rw [hF]; exact h) hz.1
  obtain ⟨h1, h2, -⟩ := (hLe z).2 hz.1 hnF
  refine ⟨h1, h2 hz.2.1, fun hT' => ?_⟩
  have hloc : IsLocallyClosed (s'.L ∩ p.π.base ⁻¹' s.t.T') :=
    (s'.Y.isOpen.isLocallyClosed.inter (s'.t.cT.isLocallyClosed.inter s'.t.cT'.isOpen_compl.isLocallyClosed)).inter
      (s.t.cT'.preimage p.π.base.hom.continuous).isLocallyClosed
  obtain ⟨y, hy⟩ := hpt _ hloc (fun w hw => hT hw.1.2.1) ⟨z, hz, hT'⟩
  exact (hβ y.red hy.1).2.2 hy.2

end PieceVanishingLocus
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def InversePushforwardOfFibres.FibInv : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F →
    s'.Y ≤ p.π ⁻¹ᵁ s.Y → (s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∀ x : GPt A.M, x.Small → x.pt ∈ s.L ∪ (closure s.L \ ((s.Y : Set A.M) ∪ s.F)) →
    ∀ ψx : DerivedArrowOver (pullback.snd p.π x.x) 0 ((derivedEtalePullback Λ (pullback.fst p.π x.x)).obj (s'.ob (B.Ψ Λ)))
      ((derivedEtalePullback Λ x.x).obj (s.ob (A.Ψ Λ))),
    IsBC ψx (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.x _) → ψx.IsPush

theorem InversePushforwardOfFibres.push_at (hP : PieceCalculus Λ) {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
    {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M)
    (hpt : ∀ T : Set B.M, IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T)
    (hB : B.HasProperBaseChange Λ) (hLB : IsSmoothLocusPiece B s') (hLe : s'.TruncationPieceLeOver p.π s) (hF : s'.F = p.π ⁻¹' s.F)
    (hY : s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L)
    (hβ : ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L)
    (exists_place_above₆ : ∀ x : GPt A.M, x.Small → x.pt ∈ s.L ∪ (closure s.L \ ((s.Y : Set A.M) ∪ s.F)) →
      ∀ ψx : DerivedArrowOver (pullback.snd p.π x.x) 0 ((derivedEtalePullback Λ (pullback.fst p.π x.x)).obj (s'.ob (B.Ψ Λ)))
        ((derivedEtalePullback Λ x.x).obj (s.ob (A.Ψ Λ))),
      IsBC ψx (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.x _) → ψx.IsPush) :
    (InverseCoverWeights.ψp Λ p s s').IsPush := by
  have hbA : Bdd (A.Ψ Λ) := (derivedPushArrow_push A.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have hbB : Bdd (B.Ψ Λ) := (derivedPushArrow_push B.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have hbB' : Bdd (s'.ob (B.Ψ Λ)) := by
    obtain ⟨a, ha⟩ := hbB
    exact ⟨a, (hP.bdd s' a ha).1⟩
  have hmL : ∀ z ∈ s'.L, p.π.base z ∈ s.L := fun z hz =>
    PieceVanishingLocus.map_L p s s' hpt hLB.2.2.1 hLe hF hβ hz
  apply PushforwardOfFibres.push_of_fibres (PieceVanishingLocus.properBaseChange_cover p hB) _ hbB'
  intro x hx ψx hbc
  by_cases hxL : x.pt ∈ s.L ∪ (closure s.L \ ((s.Y : Set A.M) ∪ s.F))
  · exact exists_place_above₆ x hx hxL ψx hbc
  have h0A : IsZero ((derivedEtalePullback Λ x.x).obj (s.ob (A.Ψ Λ))) := PieceVanishingLocus.piece_vanOn_compl_union_boundary hP s hbA x hxL
  have h0B : IsZero ((derivedEtalePullback Λ (pullback.fst p.π x.x)).obj (s'.ob (B.Ψ Λ))) := by
    apply VanOn.res_isZero (PieceVanishingLocus.piece_vanOn_compl_union_boundary hP s' hbB)
    intro w hw
    have hpw : p.π.base ((pullback.fst p.π x.x).base w) = x.pt := by
      show (pullback.fst p.π x.x ≫ p.π).base w = _
      rw [pullback.condition]
      show x.x.base ((pullback.snd p.π x.x).base w) = x.x.base (closedPoint _)
      rw [PieceSupportVanishing.pt_uniq ((pullback.snd p.π x.x).base w)]
    apply hxL
    rcases hw with hw | ⟨hcl, hnot⟩
    · left
      rw [← hpw]
      exact hmL _ hw
    · right
      refine ⟨?_, ?_⟩
      · rw [← hpw]
        have hi : p.π.base '' closure s'.L ⊆ closure (p.π.base '' s'.L) :=
          image_closure_subset_closure_image p.π.base.hom.continuous
        exact closure_mono (Set.image_subset_iff.2 hmL) (hi ⟨_, hcl, rfl⟩)
      · rintro (hYx | hFx)
        · apply hnot
          left
          rcases hY with hY | hY
          · rw [hY]
            show p.π.base _ ∈ (s.Y : Set A.M)
            rw [hpw]
            exact hYx
          · refine (hY ⟨?_, hcl⟩).1
            show p.π.base _ ∈ (s.Y : Set A.M)
            rw [hpw]
            exact hYx
        · apply hnot
          right
          rw [hF]
          show p.π.base _ ∈ s.F
          rw [hpw]
          exact hFx
  exact PushOfZeroObjects.push_of_zero ψx ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hbB') h0B h0A

theorem InversePushforwardOfFibres.invPush_of_fib (h : InversePushforwardOfFibres.FibInv Λ l) : InverseCoverWeights.InvPush Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' β hA hB hLA hLB hLe hF hYle hY hβ hβ'
  exact InversePushforwardOfFibres.push_at Λ hP p s s' (((hM O K hl hL).1 B).2.2.2.2.2.2.2.2) hB hLB hLe hF hY
    (fun x' hx' => (hβ x' hx').1) (h hP hM O K hl hL B A p s s' β hA hB hLA hLB hLe hF hYle hY hβ hβ')

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace InversePushforwardPointwise
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def restrictToClosure {X : SmallScheme₂} (s' : TruncationPiece X) : TruncationPiece X := ⟨s'.F, s'.cF, s'.Y, s'.dj, ClosedPair.cl (closure s'.L) isClosed_closure⟩

def big {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (hF : s'.F = p.π ⁻¹' s.F) : TruncationPiece B.M :=
  ⟨s'.F, s'.cF, p.π ⁻¹ᵁ s.Y, by rw [hF]; exact s.dj.preimage p.π.base, ClosedPair.cl (closure s'.L) isClosed_closure⟩

variable {B A : IntegralModel₂ O K} (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M)

theorem cl_T (hLe : s'.TruncationPieceLeOver p.π s) (hF : s'.F = p.π ⁻¹' s.F) : closure s'.L ⊆ p.π.base ⁻¹' s.t.T := by
  refine closure_minimal (fun y hy => ?_) (s.t.cT.preimage p.π.base.hom.continuous)
  have hnF : p.π.base y ∉ s.F := fun h => Set.disjoint_left.1 s'.dj (by rw [hF]; exact h) hy.1
  exact ((hLe y).2 hy.1 hnF).2.1 hy.2.1

theorem mdl_L_eq (hYle : s'.Y ≤ p.π ⁻¹ᵁ s.Y) (hY2 : p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) : (restrictToClosure s').L = s'.L := by
  ext y
  constructor
  · intro hy
    exact hY2 ⟨hYle hy.1, hy.2.1⟩
  · intro hy
    exact ⟨hy.1, subset_closure hy, Set.notMem_empty _⟩

theorem big_L (hF : s'.F = p.π ⁻¹' s.F) (hYle : s'.Y ≤ p.π ⁻¹ᵁ s.Y)
    (hY2 : p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) : (big p s s' hF).L = s'.L := by
  ext y
  constructor
  · intro hy
    exact hY2 ⟨hy.1, hy.2.1⟩
  · intro hy
    exact ⟨hYle hy.1, subset_closure hy, Set.notMem_empty _⟩

theorem mdl_le_self : (restrictToClosure s').TruncationPieceLeOver (𝟙 B.M) s' := by
  have hcl : closure s'.L ⊆ s'.t.T := closure_minimal (fun y hy => hy.2.1) s'.t.cT
  intro y
  exact ⟨fun h => h, fun hY _ => ⟨hY, fun h => hcl h, fun h => absurd h (Set.notMem_empty _)⟩⟩

theorem mdl_le_big_of_preimage (hF : s'.F = p.π ⁻¹' s.F) (hYle : s'.Y ≤ p.π ⁻¹ᵁ s.Y) :
    (restrictToClosure s').TruncationPieceLeOver (𝟙 B.M) (big p s s' hF) := by
  intro y
  exact ⟨fun h => h, fun hY _ => ⟨hYle hY, fun h => h, fun h => h⟩⟩

theorem big_le (hLe : s'.TruncationPieceLeOver p.π s) (hF : s'.F = p.π ⁻¹' s.F) : (big p s s' hF).TruncationPieceLeOver p.π s := by
  intro y
  refine ⟨fun h => ?_, fun hY _ => ⟨hY, fun h => cl_T p s s' hLe hF h, fun h => absurd h (Set.notMem_empty _)⟩⟩
  have h' : y ∈ s'.F := h
  rw [hF] at h'
  exact h'

theorem reduce (hP : PieceCalculus Λ) (hLe : s'.TruncationPieceLeOver p.π s) (hF : s'.F = p.π ⁻¹' s.F) (hYle : s'.Y ≤ p.π ⁻¹ᵁ s.Y)
    (hY2 : p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) (h : (InverseCoverWeights.ψp Λ p s (big p s s' hF)).IsPush) :
    (InverseCoverWeights.ψp Λ p s s').IsPush := by
  have hbA : Bdd (A.Ψ Λ) := (derivedPushArrow_push A.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have hbB : Bdd (B.Ψ Λ) := (derivedPushArrow_push B.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have c1 : (TruncationPiece.lo (restrictToClosure s') s' (DerivedArrowOver.id (B.Ψ Λ))).IsCartesianOfDegree :=
    hP.isoL Set.univ (mdl_le_self s') hbB rfl rfl (fun x hx => absurd trivial hx)
      (by rw [mdl_L_eq p s s' hYle hY2])
  have c2 : (TruncationPiece.lo (restrictToClosure s') (big p s s' hF) (DerivedArrowOver.id (B.Ψ Λ))).IsCartesianOfDegree :=
    hP.isoY (mdl_le_big_of_preimage p s s' hF hYle) hbB rfl hYle (fun y hy => (hY2 hy).1)
      (by rw [mdl_L_eq p s s' hYle hY2, big_L p s s' hF hYle hY2])
  have e1 := hP.comp p.π (Category.id_comp p.π) (zero_add 0) (DerivedArrowOver.id (B.Ψ Λ)) (psi Λ p.π p.d p.w)
    (mdl_le_self s') hLe hbB hbB hbA
  have e2 := hP.comp p.π (Category.id_comp p.π) (zero_add 0) (DerivedArrowOver.id (B.Ψ Λ)) (psi Λ p.π p.d p.w)
    (mdl_le_big_of_preimage p s s' hF hYle) (big_le p s s' hLe hF) hbB hbB hbA
  unfold InverseCoverWeights.ψp at h ⊢
  have h2 := DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 c2) h (Category.id_comp p.π) (zero_add 0)
  rw [e2, ← e1] at h2
  exact DerivedArrowOver.IsPush.of_comp (Category.id_comp p.π) (zero_add 0) h2 ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 c1)

end InversePushforwardPointwise
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def InversePushforwardPointwise.FibInv1 : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F → s'.Y = p.π ⁻¹ᵁ s.Y →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∀ x : GPt A.M, x.Small → x.pt ∈ s.L ∪ (closure s.L \ ((s.Y : Set A.M) ∪ s.F)) →
    ∀ ψx : DerivedArrowOver (pullback.snd p.π x.x) 0 ((derivedEtalePullback Λ (pullback.fst p.π x.x)).obj (s'.ob (B.Ψ Λ)))
      ((derivedEtalePullback Λ x.x).obj (s.ob (A.Ψ Λ))),
    IsBC ψx (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.x _) → ψx.IsPush

theorem InversePushforwardPointwise.inversePush_of_fibreInverse (h : InversePushforwardPointwise.FibInv1 Λ l) : InverseCoverWeights.InvPush Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' β hA hB hLA hLB hLe hF hYle hY hβ hβ'
  have hpt := ((hM O K hl hL).1 B).2.2.2.2.2.2.2.2
  rcases hY with hY | hY2
  · exact InversePushforwardOfFibres.push_at Λ hP p s s' hpt hB hLB hLe hF (Or.inl hY) (fun x' hx' => (hβ x' hx').1)
      (h hP hM O K hl hL B A p s s' β hA hB hLA hLB hLe hF hY hβ hβ')
  · have hsp : p.π.base ⁻¹' A.sp = B.sp := (((hM O K hl hL).2.2.2.1 B A p.π p.d p.w).2 p.ov).2
    have eL := InversePushforwardPointwise.big_L p s s' hF hYle hY2
    have hLb : IsSmoothLocusPiece B (InversePushforwardPointwise.big p s s' hF) := by
      refine ⟨hLB.1, fun z hz => ?_, fun z hz => hLB.2.2.1 ((closure_minimal (fun y hy => hy.2.1) s'.t.cT) hz), ?_⟩
      · have hz' : p.π.base z ∉ A.sp := by
          intro h'
          apply hz
          rw [← hsp]
          exact h'
        exact hLA.2.1 hz'
      · obtain ⟨Y₀, hs, hY₀⟩ := hLB.2.2.2
        exact ⟨Y₀, hs, by rw [eL]; exact hY₀⟩
    apply InversePushforwardPointwise.reduce p s s' hP hLe hF hYle hY2
    refine InversePushforwardOfFibres.push_at Λ hP p s _ hpt hB hLb (InversePushforwardPointwise.big_le p s s' hLe hF) hF (Or.inl rfl)
      (fun x' hx' => (hβ x' (by rw [← eL]; exact hx')).1) ?_
    refine h hP hM O K hl hL B A p s _ β hA hB hLA hLb (InversePushforwardPointwise.big_le p s s' hLe hF) hF rfl
      (fun x' hx' => hβ x' (by rw [eL] at hx'; exact hx')) (fun x hx => by rw [eL]; exact hβ' x hx)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def PiecePullbackPushforward.FibrePullbackIsPush : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F → s'.Y = p.π ⁻¹ᵁ s.Y →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L →
    ∀ ψx : DerivedArrowOver (pullback.snd p.π x.1) 0 ((derivedEtalePullback Λ (pullback.fst p.π x.1)).obj (s'.ob (B.Ψ Λ)))
      ((derivedEtalePullback Λ x.1).obj (s.ob (A.Ψ Λ))),
    IsBC ψx (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.1 _) → ψx.IsPush

def PiecePullbackPushforward.RestrictedPullbackIsPush : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F → s'.Y = p.π ⁻¹ᵁ s.Y →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L) →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L →
      ∀ ψx : DerivedArrowOver (pullback.snd p.π x.1) 0 ((derivedEtalePullback Λ (pullback.fst p.π x.1)).obj (s'.ob (B.Ψ Λ)))
        ((derivedEtalePullback Λ x.1).obj (s.ob (A.Ψ Λ))),
      IsBC ψx (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow x.1 _) → ψx.IsPush) →
    ∀ ψY : DerivedArrowOver (pullback.snd p.π s.Y.ι) 0 ((derivedEtalePullback Λ (pullback.fst p.π s.Y.ι)).obj (s'.ob (B.Ψ Λ)))
      ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))),
    IsBC ψY (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow s.Y.ι _) → ψY.IsPush

def PiecePullbackPushforward.PullbackPushExtension : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F → s'.Y = p.π ⁻¹ᵁ s.Y →
    (∀ ψY : DerivedArrowOver (pullback.snd p.π s.Y.ι) 0 ((derivedEtalePullback Λ (pullback.fst p.π s.Y.ι)).obj (s'.ob (B.Ψ Λ)))
        ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))),
      IsBC ψY (InverseCoverWeights.ψp Λ p s s') (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow s.Y.ι _) → ψY.IsPush) →
    (InverseCoverWeights.ψp Λ p s s').IsPush

theorem PiecePullbackPushforward.invPush_of (hQ : PiecePullbackPushforward.FibrePullbackIsPush Λ l) (hYQ : PiecePullbackPushforward.RestrictedPullbackIsPush Λ l) (hE : PiecePullbackPushforward.PullbackPushExtension Λ l) :
    InverseCoverWeights.InvPush Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' β hA hB hLA hLB hLe hF hYle hY hβ hβ'
  have key : ∀ s'' : TruncationPiece B.M, IsSmoothLocusPiece B s'' → s''.TruncationPieceLeOver p.π s → s''.F = p.π ⁻¹' s.F → s''.Y = p.π ⁻¹ᵁ s.Y →
      (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s''.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
      (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s''.L ∧ (β x).map p.π p.ov = x) →
      (InverseCoverWeights.ψp Λ p s s'').IsPush := fun s'' hL'' hLe'' hF'' hY'' h1 h2 =>
    hE hP hM O K hl hL B A p s s'' hA hB hLA hL'' hLe'' hF'' hY''
      (hYQ hP hM O K hl hL B A p s s'' hA hB hLA hL'' hLe'' hF'' hY'' (fun x' hx' => (h1 x' hx').1)
        (hQ hP hM O K hl hL B A p s s'' β hA hB hLA hL'' hLe'' hF'' hY'' h1 h2))
  rcases hY with hY | hY2
  · exact key s' hLB hLe hF hY hβ hβ'
  · have hsp : p.π.base ⁻¹' A.sp = B.sp := (((hM O K hl hL).2.2.2.1 B A p.π p.d p.w).2 p.ov).2
    have eL := InversePushforwardPointwise.big_L p s s' hF hYle hY2
    have hLb : IsSmoothLocusPiece B (InversePushforwardPointwise.big p s s' hF) := by
      refine ⟨hLB.1, fun z hz => ?_, fun z hz => hLB.2.2.1 ((closure_minimal (fun y hy => hy.2.1) s'.t.cT) hz), ?_⟩
      · have hz' : p.π.base z ∉ A.sp := by
          intro h'
          apply hz
          rw [← hsp]
          exact h'
        exact hLA.2.1 hz'
      · obtain ⟨Y₀, hs, hY₀⟩ := hLB.2.2.2
        exact ⟨Y₀, hs, by rw [eL]; exact hY₀⟩
    apply InversePushforwardPointwise.reduce p s s' hP hLe hF hYle hY2
    exact key _ hLb (InversePushforwardPointwise.big_le p s s' hLe hF) hF rfl
      (fun x' hx' => hβ x' (by rw [eL] at hx'; exact hx')) (fun x hx => by rw [eL]; exact hβ' x hx)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreSupportOfCartesian
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem beta_w {B A : IntegralModel₂ O K} (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) :
    x'.1 ≫ p.π = 𝟙 _ ≫ x.1 := by
  rw [Category.id_comp, ← h]; rfl

def pt0 {B A : IntegralModel₂ O K} (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) :
    Sp (ResidueField O) ⟶ pullback p.π x.1 := pullback.lift x'.1 (𝟙 _) (beta_w p x x' h)

theorem fibrePoint_comp_snd {B A : IntegralModel₂ O K} (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) :
    pt0 p x x' h ≫ pullback.snd p.π x.1 = 𝟙 _ := pullback.lift_snd _ _ _

theorem fibrePoint_comp_fst {B A : IntegralModel₂ O K} (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) :
    pt0 p x x' h ≫ pullback.fst p.π x.1 = x'.1 := pullback.lift_fst _ _ _

theorem isClosedImmersion_fibrePoint {B A : IntegralModel₂ O K} (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) :
    IsClosedImmersion (pt0 p x x' h) := by
  have : IsClosedImmersion (pt0 p x x' h ≫ pullback.snd p.π x.1) := by rw [fibrePoint_comp_snd]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd p.π x.1)

theorem beta_w' {B A : IntegralModel₂ O K} (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) :
    x'.1 ≫ p.π = x.1 := by
  rw [← h]; rfl

end FibreSupportOfCartesian
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open IntegralModel₂ MiddleDegreeVanishing

def FibreSupportOfCartesian.SuppFib : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F → s'.Y = p.π ⁻¹ᵁ s.Y →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    ∀ (hβ : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L),
    VanOn ((derivedEtalePullback Λ (pullback.fst p.π x.1)).obj (s'.ob (B.Ψ Λ)))
      (Set.range (FibreSupportOfCartesian.pt0 p x (β x) (hβ x hx).2).base)ᶜ

def FibreSupportOfCartesian.PullbackStalkIso : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F → s'.Y = p.π ⁻¹ᵁ s.Y →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    ∀ (hβ : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L)
    (M : D Λ (Sp (ResidueField O))) (ε : DerivedArrowOver (β x).1 0 M (s'.ob (B.Ψ Λ))), ε.IsCartesianOfDegree →
    (ε.comp (InverseCoverWeights.ψp Λ p s s') x.1 0 (FibreSupportOfCartesian.beta_w' p x (β x) (hβ x hx).2) (add_zero 0)).IsCartesianOfDegree

theorem FibreSupportOfCartesian.fibrePullbackIsPush_of (hSF : FibreSupportOfCartesian.SuppFib Λ l) (hCP : FibreSupportOfCartesian.PullbackStalkIso Λ l) : PiecePullbackPushforward.FibrePullbackIsPush Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' β hA hB hsA hsB hLe hF hY hβ hβ' x hx ψx hbc
  have h0 := (hβ' x hx).2
  have := FibreSupportOfCartesian.isClosedImmersion_fibrePoint p x (β x) h0
  have hv := hSF hP hM O K hl hL B A p s s' β hA hB hsA hsB hLe hF hY hβ hβ' x hx
  have hpa : (DerivedArrowOver.cartesianArrow (FibreSupportOfCartesian.pt0 p x (β x) h0)
      ((derivedEtalePullback Λ (pullback.fst p.π x.1)).obj (s'.ob (B.Ψ Λ)))).IsPush :=
    DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree _ _) hv
  have hχc : ((DerivedArrowOver.cartesianArrow (FibreSupportOfCartesian.pt0 p x (β x) h0) _).comp ψx (𝟙 _) 0 (FibreSupportOfCartesian.fibrePoint_comp_snd p x (β x) h0)
      (add_zero 0)).IsCartesianOfDegree := by
    apply DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := DerivedArrowOver.cartesianArrow x.1 (s.ob (A.Ψ Λ))) (fg := x.1) (k := 0) (Category.id_comp _)
      (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (FibreSupportOfCartesian.pt0 p x (β x) h0) _) ψx (DerivedArrowOver.cartesianArrow x.1 (s.ob (A.Ψ Λ)))
      (FibreSupportOfCartesian.fibrePoint_comp_snd p x (β x) h0) hbc.sq.w.symm (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0),
      hbc.w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (FibreSupportOfCartesian.pt0 p x (β x) h0) _) (DerivedArrowOver.cartesianArrow (pullback.fst p.π x.1) _)
      (InverseCoverWeights.ψp Λ p s s') (FibreSupportOfCartesian.fibrePoint_comp_fst p x (β x) h0) rfl (FibreSupportOfCartesian.beta_w' p x (β x) h0) (add_zero 0)
      (add_zero 0) (add_zero 0)]
    exact hCP hP hM O K hl hL B A p s s' β hA hB hsA hsB hLe hF hY hβ hβ' x hx _ _
      (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (FibreSupportOfCartesian.fibrePoint_comp_fst p x (β x) h0) (add_zero 0))
  exact DerivedArrowOver.IsPush.of_comp (FibreSupportOfCartesian.fibrePoint_comp_snd p x (β x) h0) (add_zero 0)
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 hχc) hpa

def FibreSupportOfCartesian.PtUniq : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (B A : IntegralModel₂ O K)
  (p : Cov B A) (x : A.SpecialFibrePoints₂) (x' : B.SpecialFibrePoints₂) (h : x'.map p.π p.ov = x) (w : ↥(pullback p.π x.1)),
  (pullback.fst p.π x.1).base w = x'.pt → w ∈ Set.range (FibreSupportOfCartesian.pt0 p x x' h).base

theorem FibreSupportOfCartesian.ptUniq_proof : FibreSupportOfCartesian.PtUniq := by
  intro O K _ _ _ _ B A p x x' h w hw
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have hs : specMapOfRingHom₂ (residue O) = x.1 ≫ A.f := x.2.symm
  have e1 : pullback.fst (pullback.fst p.π x.1) x'.1 ≫ pullback.snd p.π x.1 =
      pullback.snd (pullback.fst p.π x.1) x'.1 := by
    apply (cancel_mono (specMapOfRingHom₂ (residue O))).1
    calc (pullback.fst (pullback.fst p.π x.1) x'.1 ≫ pullback.snd p.π x.1) ≫ specMapOfRingHom₂ (residue O)
        = (pullback.fst (pullback.fst p.π x.1) x'.1 ≫ pullback.snd p.π x.1) ≫ (x.1 ≫ A.f) := congrArg _ hs
      _ = pullback.fst (pullback.fst p.π x.1) x'.1 ≫ (pullback.snd p.π x.1 ≫ x.1) ≫ A.f := by
          simp only [Category.assoc]
      _ = pullback.fst (pullback.fst p.π x.1) x'.1 ≫ (pullback.fst p.π x.1 ≫ p.π) ≫ A.f := by
          rw [pullback.condition (f := p.π) (g := x.1)]
      _ = (pullback.fst (pullback.fst p.π x.1) x'.1 ≫ pullback.fst p.π x.1) ≫ B.f := by
          simp only [Category.assoc, p.ov]
      _ = (pullback.snd (pullback.fst p.π x.1) x'.1 ≫ x'.1) ≫ B.f := by
          rw [pullback.condition (f := pullback.fst p.π x.1) (g := x'.1)]
      _ = pullback.snd (pullback.fst p.π x.1) x'.1 ≫ specMapOfRingHom₂ (residue O) := by
          rw [Category.assoc, x'.2]
  have hl : FibreSupportOfCartesian.pt0 p x x' h ≫ pullback.fst p.π x.1 = 𝟙 _ ≫ x'.1 := by
    rw [FibreSupportOfCartesian.fibrePoint_comp_fst, Category.id_comp]
  have e2 : pullback.snd (pullback.fst p.π x.1) x'.1 ≫ pullback.lift (FibreSupportOfCartesian.pt0 p x x' h) (𝟙 _) hl = 𝟙 _ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, FibreSupportOfCartesian.fibrePoint_comp_fst, Category.id_comp]
        exact pullback.condition.symm
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, FibreSupportOfCartesian.fibrePoint_comp_snd, Category.comp_id,
          Category.id_comp]
        exact e1.symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  have hr : w ∈ Set.range (pullback.fst (pullback.fst p.π x.1) x'.1).base := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨closedPoint _, hw.symm⟩
  obtain ⟨z, rfl⟩ := hr
  refine ⟨(pullback.snd (pullback.fst p.π x.1) x'.1).base z, ?_⟩
  have e3 : pullback.lift (FibreSupportOfCartesian.pt0 p x x' h) (𝟙 _) hl ≫ pullback.fst (pullback.fst p.π x.1) x'.1 =
      FibreSupportOfCartesian.pt0 p x x' h := pullback.lift_fst _ _ _
  rw [← e3]
  show (pullback.snd (pullback.fst p.π x.1) x'.1 ≫ pullback.lift (FibreSupportOfCartesian.pt0 p x x' h) (𝟙 _) hl ≫
    pullback.fst (pullback.fst p.π x.1) x'.1).base z = (pullback.fst (pullback.fst p.π x.1) x'.1).base z
  rw [← Category.assoc, e2, Category.id_comp]

theorem FibreSupportOfCartesian.suppFib_of (hPU : FibreSupportOfCartesian.PtUniq) : FibreSupportOfCartesian.SuppFib Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' β hA hB hsA hsB hLe hF hY hβ hβ' x hx
  have hbB : Bdd (B.Ψ Λ) := (derivedPushArrow_push B.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have hvan := PieceVanishingLocus.piece_vanOn_compl_union_boundary hP s' hbB
  have hMB := (hM O K hl hL).1 B
  have hMA := (hM O K hl hL).1 A
  intro w hw
  apply VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst p.π x.1) _) hvan w
  have hz : p.π.base ((pullback.fst p.π x.1).base w.pt) = x.pt := by
    show (pullback.fst p.π x.1 ≫ p.π).base w.pt = _
    rw [pullback.condition]
    show x.1.base ((pullback.snd p.π x.1).base w.pt) = x.1.base (closedPoint _)
    rw [PieceSupportVanishing.pt_uniq ((pullback.snd p.π x.1).base w.pt)]
  rintro (hL' | ⟨-, hnot⟩)
  · have hzb : (pullback.fst p.π x.1).base w.pt = (β x).pt := by
      by_contra hne
      have hlc : IsLocallyClosed (s'.L ∩ p.π.base ⁻¹' {x.pt} ∩ {(β x).pt}ᶜ) := by
        refine IsLocallyClosed.inter (IsLocallyClosed.inter (IsLocallyClosed.inter
          s'.Y.isOpen.isLocallyClosed ?_) ((hMA.2.2.2.2.1 x).2.preimage
          p.π.base.hom.continuous).isLocallyClosed) (hMB.2.2.2.2.1 (β x)).2.isOpen_compl.isLocallyClosed
        rw [Set.sdiff_eq]
        exact IsLocallyClosed.inter s'.t.cT.isLocallyClosed s'.t.cT'.isOpen_compl.isLocallyClosed
      obtain ⟨y, hy⟩ := hMB.2.2.2.2.2.2.2.2 _ hlc (fun z hz => hsB.2.2.1 hz.1.1.2.1) ⟨_, ⟨hL', hz⟩, hne⟩
      have hyx : y.red.map p.π p.ov = x := hMA.2.2.2.2.2.1 hy.1.2
      have hb := (hβ y.red hy.1.1).2
      rw [hyx] at hb
      exact hy.2 (by rw [hb]; exact Set.mem_singleton _)
    exact hw (hPU O K B A p x (β x) (hβ' x hx).2 w.pt hzb)
  · apply hnot
    left
    rw [hY]
    show p.π.base _ ∈ (s.Y : Set A.M)
    rw [hz]
    exact hx.1

theorem FibreSupportOfCartesian.fibrePullbackIsPush_of_cartPt (hCP : FibreSupportOfCartesian.PullbackStalkIso Λ l) : PiecePullbackPushforward.FibrePullbackIsPush Λ l :=
  FibreSupportOfCartesian.fibrePullbackIsPush_of Λ l (FibreSupportOfCartesian.suppFib_of Λ l FibreSupportOfCartesian.ptUniq_proof) hCP
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open IntegralModel₂ MiddleDegreeVanishing

def NQVRsa.FrNat : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (s : TruncationPiece A.M) (s' : TruncationPiece B.M), IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → s'.TruncationPieceLeOver p.π s →
    s'.F = p.π.base ⁻¹' s.F → s'.Y ≤ p.π ⁻¹ᵁ s.Y → ∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L →
      (s'.fr Λ x'.1).comp (InverseCoverWeights.ψp Λ p s s') (x'.1 ≫ p.π) 0 rfl = s.fr Λ (x'.1 ≫ p.π)

namespace NQVRsa
variable {Λ l}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem exists_lift_to_closure {B : IntegralModel₂ O K} (s' : TruncationPiece B.M) (x' : B.SpecialFibrePoints₂) (h : x'.pt ∈ s'.L) :
    ∃ a : Sp (ResidueField O) ⟶ PieceClosureFiniteness.ReducedClosure s', a ≫ PieceClosureFiniteness.ιs s' = x'.1 :=
  klift B.M (PieceClosureFiniteness.clL s') (ResidueField O) x'.1 (subset_closure h)

section
variable {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
theorem correspondenceFrame_comp_cart (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) :
    (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ _) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁) :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) => r.comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁))
    ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ _) a (a ≫ κ.c₁) rfl 0 0 (by simp) _).2 _)
theorem fibreFrame_comp (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))} (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p') :
    (κ.frB ψ a).comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a.up 0 (done Λ _) J' => r.comp ψ a.1 0 a.up_spec.2 = κ.frC a.1)
    ((DerivedArrowOver.IsCartesianOfDegree.bij hψ a.up a.1 a.up_spec.2 0 0 (by simp) _).2 _)
end

end NQVRsa

section
variable {Λ l}
open NQVRsa
theorem NQVRsa.wtInv (hFr : FrNat Λ l) : InverseCoverWeights.WtInv Λ l := by
  intro O K _ _ _ _ _ hl hL B A p s s' β hB hF hLe hY hT' hβ hφ hA hs hs' hYle hβ'
  classical
  set κ := InverseCoverWeights.kap p s s' hB hF hLe hY hT' β hβ hφ with hκ
  refine ⟨?_, ?_⟩
  · intro x hx x' hx' hn
    rw [Finsupp.single_apply]
    split_ifs with h
    · exfalso
      subst h
      obtain ⟨a, ha⟩ := exists_lift_to_closure s' (β x) (hβ' x hx).1
      refine hn ⟨a, ?_, ha⟩
      show a ≫ (PieceClosureFiniteness.ιs s' ≫ p.π) = x.1
      rw [← Category.assoc, ha]
      exact congrArg Subtype.val (hβ' x hx).2
    · rfl
  · intro x hx G' g' p' J' P' φ' ψ χ hbc τ' hτ w
    obtain ⟨a, ha⟩ := exists_lift_to_closure s' (β x) (hβ' x hx).1
    have hx1 : (β x).1 ≫ p.π = x.1 := congrArg Subtype.val (hβ' x hx).2
    have hax : a ≫ (PieceClosureFiniteness.ιs s' ≫ p.π) = x.1 := by rw [← Category.assoc, ha, hx1]
    have hmem : (PieceClosureFiniteness.ιs s') (a (closedPoint _)) ∈ s'.L := by
      have h0 : (a ≫ PieceClosureFiniteness.ιs s') (closedPoint (ResidueField O)) ∈ s'.L := by rw [ha]; exact (hβ' x hx).1
      exact h0
    have hF2 : ∀ (m : Sp (ResidueField O) ⟶ B.M) (hm : m = (β x).1) (h : m ≫ p.π = x.1),
        (s'.fr Λ m).comp (InverseCoverWeights.ψp Λ p s s') x.1 0 h = s.fr Λ x.1 := by
      intro m hm
      subst hm
      have e := hFr O K hl hL B A p s s' hs hs' hLe hF hYle (β x) (hβ' x hx).1 (by rw [(hβ' x hx).2]; exact hx)
      rw [← hx1]
      intro h
      exact e
    have hax' : a ≫ κ.c₂ = x.1 := hax
    have hmem' : κ.c₁ (a (closedPoint _)) ∈ s'.L := hmem
    let a₀ : κ.LiftableFibrePoints x g' p' := ⟨a, hax', hmem', hbc.sq.lift a (𝟙 _) (by rw [Category.id_comp]; exact hax'),
      hbc.sq.lift_snd _ _ _, hbc.sq.lift_fst _ _ _⟩
    have hsub : Subsingleton (κ.LiftableFibrePoints x g' p') := ⟨fun b b' => by
      obtain ⟨h1, h2, -⟩ := b.2
      obtain ⟨h1', h2', -⟩ := b'.2
      have := (PieceClosureFiniteness.fin_sub p s s' β hβ x).elim ⟨b.1, h1, h2⟩ ⟨b'.1, h1', h2'⟩
      have e : b.1 = b'.1 := Subtype.mk.inj this
      exact Subtype.ext e⟩
    let _ : Unique (κ.LiftableFibrePoints x g' p') := uniqueOfSubsingleton a₀
    rw [finsum_unique]
    have htg : (default : κ.LiftableFibrePoints x g' p').tg = β x := Subtype.ext (show a ≫ PieceClosureFiniteness.ιs s' = (β x).1 from ha)
    rw [htg, Finsupp.single_eq_same, Int.cast_one, one_smul]
    set b : κ.LiftableFibrePoints x g' p' := default with hb
    have hb1 : b.1 = a := rfl
    rw [DerivedArrowOver.act_act _ _ _ b.up_spec.1 (zero_add 0) (zero_add 0) (add_zero 0)]
    suffices key : (κ.frB ψ b).comp φ' (𝟙 _) 0 b.up_spec.1 = τ' by rw [key]
    apply (hbc.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).1
    show ((κ.frB ψ b).comp φ' (𝟙 _) 0 b.up_spec.1).comp χ x.1 0 (Category.id_comp _) =
      τ'.comp χ x.1 0 (Category.id_comp _)
    rw [hτ]
    rw [DerivedArrowOver.comp_assoc _ _ _ b.up_spec.1 hbc.sq.w.symm (Category.id_comp _) (zero_add 0) (zero_add 0) (add_zero 0)]
    rw [hbc.w]
    rw [← DerivedArrowOver.comp_assoc _ _ _ b.up_spec.2 rfl hax' (zero_add 0) (zero_add 0) (add_zero 0)]
    rw [fibreFrame_comp κ hbc.c₁ b]
    have hφ' : κ.φ = (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (B.Ψ Λ))).comp (InverseCoverWeights.ψp Λ p s s') (κ.c₁ ≫ p.π) 0 rfl := rfl
    have h3 : (b.1 ≫ κ.c₁) ≫ p.π = x.1 := by rw [Category.assoc]; exact hax'
    rw [hφ']
    refine (DerivedArrowOver.comp_assoc _ _ _ rfl rfl h3 (zero_add 0) (zero_add 0) (add_zero 0)).symm.trans ?_
    rw [correspondenceFrame_comp_cart κ b.1]
    exact (hF2 _ (show a ≫ PieceClosureFiniteness.ιs s' = (β x).1 from ha) _).trans (DerivedArrowOver.comp_id _).symm
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace PointLiftFrameNaturality
variable {Λ : Type} [CommRing Λ]

theorem lift_pt {X : SmallScheme₂} (U : X.Opens) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (hx : x (closedPoint Ω) ∈ U) :
    ∃ v : Sp Ω ⟶ U.toScheme, v ≫ U.ι = x := by
  refine ⟨IsOpenImmersion.lift U.ι x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨q, rfl⟩
  have : q = closedPoint Ω := Subsingleton.elim _ _
  subst this
  rw [Scheme.Opens.range_ι]
  exact hx

theorem comp_inj {X Y₀ : SmallScheme₂} (j : Y₀ ⟶ X) {K L : D Λ X} (η : DerivedArrowOver (𝟙 X) 0 K L)
    (hη : ((DerivedArrowOver.cartesianArrow j K).comp η j 0).IsCartesianOfDegree) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (w : Sp Ω ⟶ Y₀) (hw : w ≫ j = x)
    (e₁ e₂ : DerivedArrowOver x 0 (done Λ (Sp Ω)) K) (h : e₁.comp η x 0 = e₂.comp η x 0) : e₁ = e₂ := by
  obtain ⟨β₁, hβ₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij w x hw 0 0 (by omega) (done Λ (Sp Ω))).2 e₁
  obtain ⟨β₂, hβ₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij w x hw 0 0 (by omega) (done Λ (Sp Ω))).2 e₂
  simp only at hβ₁ hβ₂
  subst hβ₁ hβ₂
  congr 1
  apply (hη.bij w x hw 0 0 (by omega) (done Λ (Sp Ω))).1
  simp only
  rw [← DerivedArrowOver.comp_assoc β₁ (DerivedArrowOver.cartesianArrow j K) η (ef := x) (fg := j) (efg := x) (a := 0) (b := 0) (c := 0) hw
      (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
    ← DerivedArrowOver.comp_assoc β₂ (DerivedArrowOver.cartesianArrow j K) η (ef := x) (fg := j) (efg := x) (a := 0) (b := 0) (c := 0) hw
      (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]
  exact h

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem eta_spec {A : IntegralModel₂ O K} (h : (A.φΨ Λ).IsPush) : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := by
  obtain ⟨η, hη⟩ := (h 0 0 (by omega) (done Λ A.M)).2 (DerivedArrowOver.u A.g)
  exact Classical.epsilon_spec (p := fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) ⟨η, by simpa using hη⟩

theorem eta_nat {B A : IntegralModel₂ O K} (a : B.M ⟶ A.M) (d : B.G ⟶ A.G) (w : d ≫ A.g = B.g ≫ a)
    (hB : (B.φΨ Λ).IsPush) (hA : (A.φΨ Λ).IsPush)
    (hpsi : (B.φΨ Λ).comp (psi Λ a d w) (B.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (B.g ≫ a) 0 w) :
    (psi Λ a d w).comp (A.eta Λ) a 0 = (B.eta Λ).comp (DerivedArrowOver.u a) a 0 := by
  apply (hB.bij a (B.g ≫ a) rfl 0 0 (add_zero 0) (done Λ A.M)).1
  simp only
  rw [← DerivedArrowOver.comp_assoc (B.φΨ Λ) (psi Λ a d w) (A.eta Λ) (ef := B.g ≫ a) (fg := a) (efg := B.g ≫ a) (a := 0) (b := 0)
      (c := 0) rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega), hpsi,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u d) (A.φΨ Λ) (A.eta Λ) (ef := B.g ≫ a) (fg := A.g) (efg := B.g ≫ a) (a := 0) (b := 0)
      (c := 0) w (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega), eta_spec hA,
    ← DerivedArrowOver.comp_assoc (B.φΨ Λ) (B.eta Λ) (DerivedArrowOver.u a) (ef := B.g) (fg := a) (efg := B.g ≫ a) (a := 0) (b := 0)
      (c := 0) (Category.comp_id _) (Category.id_comp _) rfl (by omega) (by omega) (by omega), eta_spec hB,
    DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]

theorem frm_spec {A : IntegralModel₂ O K} (Y₀ : A.M.Opens) (hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree)
    {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M) (hx : x (closedPoint Ω) ∈ Y₀) :
    (A.frm Λ x).comp (A.eta Λ) x 0 = DerivedArrowOver.u x := by
  obtain ⟨w, hw⟩ := lift_pt Y₀ x hx
  obtain ⟨β, hβ⟩ := (hη.bij w x hw 0 0 (by omega) (done Λ (Sp Ω))).2 (DerivedArrowOver.u x)
  refine Classical.epsilon_spec (p := fun e : DerivedArrowOver x 0 (done Λ (Sp Ω)) (A.Ψ Λ) => e.comp (A.eta Λ) x 0 = DerivedArrowOver.u x)
    ⟨β.comp (DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)) x 0 hw, ?_⟩
  rw [DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)) (A.eta Λ) (ef := x) (fg := Y₀.ι) (efg := x) (a := 0) (b := 0) (c := 0) hw
    (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]
  exact hβ

theorem frm_nat {B A : IntegralModel₂ O K} (a : B.M ⟶ A.M) (d : B.G ⟶ A.G) (w : d ≫ A.g = B.g ≫ a)
    (hB : (B.φΨ Λ).IsPush) (hA : (A.φΨ Λ).IsPush)
    (hpsi : (B.φΨ Λ).comp (psi Λ a d w) (B.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (B.g ≫ a) 0 w)
    (Y₀' : B.M.Opens) (hη' : ((DerivedArrowOver.cartesianArrow Y₀'.ι (B.Ψ Λ)).comp (B.eta Λ) Y₀'.ι 0).IsCartesianOfDegree)
    (Y₀ : A.M.Opens) (hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree)
    {Ω : Type} [Field Ω] (x' : Sp Ω ⟶ B.M) (hx' : x' (closedPoint Ω) ∈ Y₀') (hx : (x' ≫ a) (closedPoint Ω) ∈ Y₀) :
    (B.frm Λ x').comp (psi Λ a d w) (x' ≫ a) 0 = A.frm Λ (x' ≫ a) := by
  obtain ⟨v, hv⟩ := lift_pt Y₀ (x' ≫ a) hx
  apply comp_inj Y₀.ι (A.eta Λ) hη (x' ≫ a) v hv
  rw [frm_spec Y₀ hη (x' ≫ a) hx,
    DerivedArrowOver.comp_assoc (B.frm Λ x') (psi Λ a d w) (A.eta Λ) (ef := x' ≫ a) (fg := a) (efg := x' ≫ a) (a := 0) (b := 0)
      (c := 0) rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
    eta_nat a d w hB hA hpsi,
    ← DerivedArrowOver.comp_assoc (B.frm Λ x') (B.eta Λ) (DerivedArrowOver.u a) (ef := x') (fg := a) (efg := x' ≫ a) (a := 0) (b := 0)
      (c := 0) (Category.comp_id _) (Category.id_comp _) rfl (by omega) (by omega) (by omega),
    frm_spec Y₀' hη' x' hx', DerivedArrowOver.cst_comp]

end PointLiftFrameNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace FrameUniquenessNaturality
variable {Λ : Type} [CommRing Λ]

theorem assoc0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K₁ : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K₁) (φ : DerivedArrowOver f 0 K₁ L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem fr_uniq {A : IntegralModel₂ O K} (s : TruncationPiece A.M) (x : GPt A.M) (hxT : x.pt ∈ s.t.T)
    (e₁ e₂ : DerivedArrowOver x.x 0 (done Λ (Sp x.Ω)) (s.ob (A.Ψ Λ))) (h₁ : s.IsFr Λ x.x e₁) (h₂ : s.IsFr Λ x.x e₂) : e₁ = e₂ := by
  obtain ⟨v₁, hv₁, a₁, c₁, ha₁, hc₁, hac₁⟩ := h₁
  obtain ⟨v₂, hv₂, a₂, c₂, ha₂, hc₂, hac₂⟩ := h₂
  have hv : v₁ = v₂ := by rw [← cancel_mono s.Y.ι, hv₁, hv₂]
  subst hv
  have hc : c₁ = c₂ := PointLiftFrameNaturality.comp_inj x.x (lc s.t (A.Ψ Λ)).ρ ((lc s.t (A.Ψ Λ)).hρ.2 x hxT) x.x (𝟙 _)
    (Category.id_comp _) c₁ c₂ (hc₁.trans hc₂.symm)
  subst hc
  have ha : a₁ = a₂ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t (A.Ψ Λ))).bij v₁ x.x hv₁ 0 0 (by omega) _).1
    (hac₁.trans hac₂.symm)
  subst ha
  rw [← ha₁, ← ha₂]

theorem fr_nat (hP : PieceCalculus Λ) {B A : IntegralModel₂ O K} (π : B.M ⟶ A.M) (ψ0 : DerivedArrowOver π 0 (B.Ψ Λ) (A.Ψ Λ)) (s : TruncationPiece A.M)
    (s' : TruncationPiece B.M) (hLe : s'.TruncationPieceLeOver π s) (hF : s'.F = π.base ⁻¹' s.F) (hYle : s'.Y ≤ π ⁻¹ᵁ s.Y)
    (hbB : Bdd (B.Ψ Λ)) (hbA : Bdd (A.Ψ Λ)) {Ω : Type} [Field Ω] (x' : Sp Ω ⟶ B.M)
    (e' : DerivedArrowOver x' 0 (done Λ (Sp Ω)) (s'.ob (B.Ψ Λ))) (he' : s'.IsFr Λ x' e')
    (hfrm : (B.frm Λ x').comp ψ0 (x' ≫ π) 0 = A.frm Λ (x' ≫ π)) :
    s.IsFr Λ (x' ≫ π) (e'.comp (TruncationPiece.lo s' s ψ0) (x' ≫ π) 0) := by
  obtain ⟨v', hv', a', c', ha', hc', hac'⟩ := he'
  subst ha'
  have hLo : TruncationPiece.IsLo ψ0 (TruncationPiece.lo s' s ψ0) := (hP.isLo ψ0 hLe hbB hbA _).2 rfl
  set j : s'.Y.toScheme ⟶ B.M := 𝟙 _ ≫ s'.Y.ι with hj
  set πY : s'.Y.toScheme ⟶ s.Y.toScheme := π.resLE s.Y s'.Y hYle with hπYd
  have hπY : πY ≫ s.Y.ι = j ≫ π := by rw [hπYd, hj, Scheme.Hom.resLE_comp_ι, Category.id_comp]
  have hT : (s'.t.pre j).ClosedPairMapsTo (πY ≫ s.Y.ι) s.t := by
    have key : ∀ y : s'.Y.toScheme, π (j y) ∈ s.Y ∧ (j y ∈ s'.t.T → π (j y) ∈ s.t.T) ∧
        (j y ∈ s'.t.T' → π (j y) ∈ s.t.T') := by
      intro y
      have hyY : j y ∈ (s'.Y : Set B.M) := by
        rw [hj, Category.id_comp, ← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
      have hnF : π (j y) ∉ s.F := fun h =>
        Set.disjoint_left.1 s'.dj (show j y ∈ s'.F by rw [hF]; exact h) hyY
      exact (hLe (j y)).2 hyY hnF
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · show (πY ≫ s.Y.ι) y ∈ s.t.T
      rw [hπY]; exact (key y).2.1 hy
    · show (πY ≫ s.Y.ι) y ∈ s.t.T'
      rw [hπY]; exact (key y).2.2 hy
  have hv'j : v' ≫ j = x' := by rw [hj, Category.id_comp]; exact hv'
  obtain ⟨a'', ha''⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t (B.Ψ Λ))).bij (𝟙 _) j rfl 0 0 (by omega)
    (LocalisedObject (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ)))).2
      (lo (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j (B.Ψ Λ)))
  obtain ⟨a₀, ha₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t (A.Ψ Λ))).bij πY (πY ≫ s.Y.ι) rfl 0 0 (by omega)
    (LocalisedObject (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ)))).2
      (lo hT ((DerivedArrowOver.cartesianArrow j (B.Ψ Λ)).comp ψ0 (πY ≫ s.Y.ι) 0 hπY.symm))
  simp only at ha'' ha₀
  have key := hLo (𝟙 _) πY hπY hT a'' a₀ ha'' ha₀
  obtain ⟨ψ₂, h21, h22⟩ := lo_spec (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j (B.Ψ Λ))
  have hψ₂ : ψ₂.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.cartesianArrow j (B.Ψ Λ)) (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).hρ
    (lc s'.t (B.Ψ Λ)).hρ (DerivedArrowOver.cart_isCartesianOfDegree _ _) h21
  obtain ⟨ψ₁, h11, h12⟩ := lo_spec hT ((DerivedArrowOver.cartesianArrow j (B.Ψ Λ)).comp ψ0 (πY ≫ s.Y.ι) 0 hπY.symm)
  obtain ⟨c'', hc''⟩ := (hψ₂.bij v' x' hv'j 0 0 (by omega) (done Λ (Sp Ω))).2 c'
  simp only at hc''
  subst hc''
  have hv : (v' ≫ πY) ≫ s.Y.ι = x' ≫ π := by rw [Category.assoc, hπY, ← Category.assoc, hv'j]
  have hx2 : v' ≫ (πY ≫ s.Y.ι) = x' ≫ π := by rw [← Category.assoc]; exact hv
  have hF' : (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)).comp a'' v' 0
      (Category.comp_id _) = a' := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t (B.Ψ Λ))).bij v' x' hv' 0 0 (by omega) (done Λ (Sp Ω))).1
    simp only
    erw [assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)) a'' (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t (B.Ψ Λ))) (Category.comp_id v') rfl hv' hv'j, ha'',
      assoc0 c'' (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι (lo (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j (B.Ψ Λ))) (Category.comp_id v') (Category.id_comp j) hv'j hv'j, h22,
      ← assoc0 c'' ψ₂ (lc s'.t (B.Ψ Λ)).ι hv'j (Category.comp_id j) (Category.comp_id x') hv'j, hac']
  refine ⟨v' ≫ πY, hv, (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)).comp a₀
    (v' ≫ πY) 0 rfl, c''.comp ψ₁ (x' ≫ π) 0 hx2, ?_, ?_, ?_⟩
  · erw [← hF', assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)) a₀ (s.res (A.Ψ Λ)) rfl rfl hv hx2,
      assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)) a'' (s'.res (B.Ψ Λ)) (Category.comp_id v') rfl hv' hv'j,
      assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)) (a''.comp (s'.res (B.Ψ Λ)) j 0 rfl) (TruncationPiece.lo s' s ψ0) hv'j hπY.symm rfl hx2, key]
    rfl
  · have hB' : (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ρ v' 0 (Category.comp_id _)).comp
        (DerivedArrowOver.cartesianArrow j (B.Ψ Λ)) x' 0 hv'j = B.frm Λ x' := by
      rw [assoc0 c'' _ _ (Category.comp_id v') (Category.id_comp j) hv'j hv'j, ← h21,
        ← assoc0 c'' ψ₂ _ hv'j (Category.comp_id j) (Category.comp_id x') hv'j, hc']
    rw [assoc0 c'' ψ₁ _ hx2 (Category.comp_id _) (Category.comp_id _) hx2, h11,
      ← assoc0 c'' _ _ (Category.comp_id v') (Category.id_comp _) hx2 hx2,
      ← assoc0 _ (DerivedArrowOver.cartesianArrow j (B.Ψ Λ)) ψ0 hv'j hπY.symm rfl hx2, hB', hfrm]
  · refine (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι v' 0 (Category.comp_id _)) a₀ (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t (A.Ψ Λ))) rfl rfl hv hx2).trans ?_
    erw [ha₀]
    refine (assoc0 c'' (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj (B.Ψ Λ))).ι (lo hT ((DerivedArrowOver.cartesianArrow j (B.Ψ Λ)).comp ψ0 (πY ≫ s.Y.ι) 0 hπY.symm)) (Category.comp_id v') (Category.id_comp _) hx2 hx2).trans ?_
    rw [h12]
    exact (assoc0 c'' ψ₁ (lc s.t (A.Ψ Λ)).ι hx2 (Category.comp_id _) (Category.comp_id _) hx2).symm

end FrameUniquenessNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem InverseWeightOfNaturality.frNat (hP : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hRF : LimitPieceFrameCartesian Λ l) : NQVRsa.FrNat Λ l := by
  intro O K _ _ _ _ _ hl hL B A p s s' hs hs' hLe hF hYle x' hx' hx
  have : IsAlgClosed (ResidueField O) := (inferInstance : Trait O K).cl'
  have hMB := (hMd O K hl hL).1 B
  have hMA := (hMd O K hl hL).1 A
  have h4' := hs'.2.2.2
  have h4 := hs.2.2.2
  obtain ⟨Y₀', hsm', hL'⟩ := h4'
  obtain ⟨Y₀, hsm, hL0⟩ := h4
  have hη' := (hMd O K hl hL).2.2.2.2 B Y₀'.ι (B.eta Λ) (PointLiftFrameNaturality.eta_spec hMB.2.2.2.1)
  have hη := (hMd O K hl hL).2.2.2.2 A Y₀.ι (A.eta Λ) (PointLiftFrameNaturality.eta_spec hMA.2.2.2.1)
  have hpsi := ((hMd O K hl hL).2.2.2.1 B A p.π p.d p.w).1
  have hfrm := PointLiftFrameNaturality.frm_nat p.π p.d p.w hMB.2.2.2.1 hMA.2.2.2.1 hpsi Y₀' hη' Y₀ hη x'.1 (hL' hx') (hL0 hx)
  have he' := ((hRF O K hl hL B s' hs').2 (GPt.mk (ResidueField O) x'.1) hx').1
  have hnat := FrameUniquenessNaturality.fr_nat hP p.π (psi Λ p.π p.d p.w) s s' hLe hF hYle ⟨0, hMB.2.2.1⟩ ⟨0, hMA.2.2.1⟩ x'.1 _ he'
    hfrm
  have he := ((hRF O K hl hL A s hs).2 (GPt.mk (ResidueField O) (x'.1 ≫ p.π)) hx).1
  exact FrameUniquenessNaturality.fr_uniq s (GPt.mk (ResidueField O) (x'.1 ≫ p.π)) hx.2.1 _ _ hnat he

theorem InverseWeightOfNaturality.wtInv (hP : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hRF : LimitPieceFrameCartesian Λ l) : InverseCoverWeights.WtInv Λ l :=
  NQVRsa.wtInv (InverseWeightOfNaturality.frNat hP hMd hRF)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem PiecePullbackStalkIso.cartPt (hRF : LimitPieceFrameCartesian Λ l) : FibreSupportOfCartesian.PullbackStalkIso Λ l := by
  intro hP hMd O K _ _ _ _ _ hl hL B A p s s' β hA hB hs hs' hLe hF hY hβf hβ x hx M ε hε
  have : IsAlgClosed (ResidueField O) := (inferInstance : Trait O K).cl'
  have hxL : ((β x).map p.π p.ov).pt ∈ s.L := by rw [(hβ x hx).2]; exact hx
  have hfr := InverseWeightOfNaturality.frNat hP hMd hRF O K hl hL B A p s s' hs hs' hLe hF (le_of_eq hY) (β x) (hβ x hx).1 hxL
  have hc' := ((hRF O K hl hL B s' hs').2 (GPt.mk (ResidueField O) (β x).1) (hβ x hx).1).2
  have hc := ((hRF O K hl hL A s hs).2 (GPt.mk (ResidueField O) ((β x).1 ≫ p.π)) hxL).2
  have hx1 : (β x).1 ≫ p.π = x.1 := congrArg Subtype.val (hβ x hx).2
  obtain ⟨θ, hθ⟩ := (hc'.bij (𝟙 _) (β x).1 (Category.id_comp _) 0 0 (by omega) M).2 ε
  simp only at hθ
  have hθc : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ ▸ hε) hc'
  subst hθ
  rw [FrameUniquenessNaturality.assoc0 θ (s'.fr Λ (β x).1) (InverseCoverWeights.ψp Λ p s s') (Category.id_comp _) rfl hx1
    (by rw [Category.id_comp]; exact hx1), hfr]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hθc hc _ _
end NearbyCycles
end
end
