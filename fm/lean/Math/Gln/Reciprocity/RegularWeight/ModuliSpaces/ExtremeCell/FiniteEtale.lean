import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.ChainTypeLocal
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GaloisAction
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel.ExtremeCellEtale
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA IsCell OkJ OkT)

theorem extremePattern_admissible (ι : Type) : OkJ (fun _ : ι => jA) := fun _ =>
  ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega), le_rfl⟩

theorem okT_extreme_pattern (c : AllPlacesAboveLSetting) : OkT (c := c) (fun _ => jA) (extA c.ι) := by
  intro a
  refine ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_, Or.inl ⟨rfl, ?_, Finset.card_range _⟩⟩
  · simp only [extA, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  · ext x; simp only [extA, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega

theorem etCell (hS : UnitaryVanishing.CellSmoothness) (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (V : Y.C.Opens) (Ys : SmallScheme₂) (e : Ys ⟶ V)
    (π' : Ys ⟶ c.A.Xs) (hV : IsCell (Jf := fun _ => jA) Y (extA c.ι) V)
    (hP : IsPullback e π' (V.ι ≫ Y.π) c.toCy.ia) : Etale π' :=
  (hS c _ Y (extA c.ι) V (extremePattern_admissible c.ι) (okT_extreme_pattern c) hV).2 (fun _ => ⟨rfl, rfl⟩) Ys e π' hP

theorem finEt {X Z : SmallScheme₂} (U : Z.Opens) (π' : X ⟶ Z) (him : ∀ t, π' t ∈ U) [Etale π']
    (hp : ∀ π₀ : X ⟶ U.toScheme, π₀ ≫ U.ι = π' → IsProper π₀) :
    ∃ π₀ : X ⟶ U.toScheme, π₀ ≫ U.ι = π' ∧ IsFinite π₀ ∧ Etale π₀ := by
  have hr : Set.range π' ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨t, rfl⟩; exact him t
  let π₀ := IsOpenImmersion.lift U.ι π' hr
  have hf : π₀ ≫ U.ι = π' := IsOpenImmersion.lift_fac _ _ _
  have : Etale (π₀ ≫ U.ι) := by rw [hf]; infer_instance
  have : Etale π₀ := Etale.of_comp π₀ U.ι
  have : IsProper π₀ := hp π₀ hf
  exact ⟨π₀, hf, IsFinite.of_isProper_of_locallyQuasiFinite π₀, inferInstance⟩

end IwahoriModel.ExtremeCellEtale
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel.ExtremeCellEtale
open IwahoriModel.SG (NaiveModuliObject)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction pcl)
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA IsCell HasStepTypesAtClosedPoint IsogenyChainsAtPoint)

instance algK (c : AllPlacesAboveLSetting) : IsAlgClosed c.κ := c.tr.cl'

theorem card_torsion_eq_pow (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (c : AllPlacesAboveLSetting) (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ) (hu : c.toCy.AtK x u)
    (C : ∀ a, UnitaryVanishing.IsogenyChainAtPlace c.L (c.w a) c.i.t (toAbelianSchemeWithAction u) (pcl u) jA)
    (hT : ∀ a, (∀ b ∈ Finset.range Rank.r, (C a).StM c.κ b (b + 1)) ∧
      ∀ b ∈ Finset.Ico Rank.r (2 * Rank.r), (C a).StE c.κ b (b + 1)) :
    Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g := by
  have hκ : (c.L.l : c.κ) = 0 := by
    have := (residue_eq_zero_iff _).2 (map_nonunit c.r _ c.ov.1)
    simpa using this
  have hc : Fintype.card c.D.I * Rank.r = c.D.g := by rw [c.D.cardI, mul_comm]; exact c.D.rk
  have hI : 0 < Fintype.card c.D.I := Nat.pos_of_ne_zero fun h => by
    have := c.D.g_pos; rw [← hc, h] at this; simp at this
  have hsm := fun w => (hK.strMem c.toCy w).2.2.2 x u hu
  obtain ⟨w₀⟩ : Nonempty c.D.I := Fintype.card_pos_iff.1 hI
  rw [← (hK.ordCM _ _ c.L _ c.κ hκ (toAbelianSchemeWithAction u) (hsm w₀).2.1 hc).1]
  obtain ⟨E, -, -⟩ := hDK.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have hW : ∀ a, c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u) := fun a => by
    have ht := hDK.degreeStepTypeClassification _ _ c.L _ c.κ hκ (E.map c.sκ) (c.w a) c.i.t (toAbelianSchemeWithAction u) (pcl u) jA (C a) c.ht (hsm w₀).2.1
    have hiff : ∀ b, (b < 2 * Rank.r ∧ (C a).StE c.κ b (b + 1)) ↔ b ∈ Finset.Ico Rank.r (2 * Rank.r) := by
      intro b
      constructor
      · rintro ⟨hb, hE⟩
        rw [Finset.mem_Ico]
        refine ⟨?_, hb⟩
        by_contra hlt
        exact (ht.1 b (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))).1
          ⟨hE, (hT a).1 b (Finset.mem_range.2 (by omega))⟩
      · intro hb
        exact ⟨(Finset.mem_Ico.1 hb).2, (hT a).2 b hb⟩
    have hn : Nat.card {b // b < 2 * Rank.r ∧ (C a).StE c.κ b (b + 1)} = Rank.r := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]
      omega
    have h3 := (ht.2.2 rfl).1
    rw [hn] at h3
    exact h3
  intro w'
  obtain ⟨a, ha | ha⟩ := c.rep w'
  · subst ha; exact hW a
  · subst ha; exact ((hsm (c.w a)).2.2.2.2.2).1 (hW a)

theorem specMap_residue_comp (c : AllPlacesAboveLSetting) : specMapOfRingHom₂ c.sκ = specMapOfRingHom₂ (residue c.𝒪) ≫ specMapOfRingHom₂ c.r := by
  rw [EtaleCohomologyTheory.specMapOfRingHom₂, EtaleCohomologyTheory.specMapOfRingHom₂, EtaleCohomologyTheory.specMapOfRingHom₂, ← Spec.map_comp]; rfl

theorem cell_residue_point_mem_open (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (V : Y.C.Opens)
    (U : c.A.Xs.Opens) (Ys : SmallScheme₂) (e : Ys ⟶ V) (π' : Ys ⟶ c.A.Xs)
    (hV : IsCell (Jf := fun _ => jA) Y (extA c.ι) V) (hU : ∀ (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.toCy.AtK x u →
      (x.pt ∈ U ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g))
    (hP : IsPullback e π' (V.ι ≫ Y.π) c.toCy.ia) (y : EtaleCohomologyTheory.Sp c.κ ⟶ Ys) (hy : y ≫ π' ≫ c.A.fs = 𝟙 _) :
    π' (y (closedPoint c.κ)) ∈ U := by
  let x : c.A.Pts := ⟨y ≫ π', by rw [Category.assoc]; exact hy⟩
  let z : EtaleCohomologyTheory.Sp c.κ ⟶ Y.C := y ≫ e ≫ V.ι
  have hzπ : z ≫ Y.π = x.1 ≫ c.toCy.ia := by
    show (y ≫ e ≫ V.ι) ≫ Y.π = (y ≫ π') ≫ c.toCy.ia
    simp only [Category.assoc]
    rw [hP.w]
  have hzf : z ≫ Y.toXL₀.f = specMapOfRingHom₂ c.sκ := by
    have e2 : x.1 ≫ c.A.fs = 𝟙 _ := x.2
    have e1 : z ≫ Y.toXL₀.f = x.1 ≫ c.A.i ≫ c.a ≫ c.S.f := by
      show z ≫ Y.π ≫ c.S.f = _
      rw [← Category.assoc, hzπ]
      simp [IwahoriModel.IsogenyCorrespondence.Cy.ia]
    rw [e1, c.sq.w, ← Category.assoc c.A.i, c.A.sqs.w]
    have e3 : x.1 ≫ (c.A.fs ≫ specMapOfRingHom₂ (residue c.𝒪)) ≫ UnitaryShimuraModels.spm c.r =
        (x.1 ≫ c.A.fs) ≫ specMapOfRingHom₂ (residue c.𝒪) ≫ UnitaryShimuraModels.spm c.r := by simp only [Category.assoc]
    rw [e3, e2, Category.id_comp]
    exact (specMap_residue_comp c).symm
  have hzV : z (closedPoint c.κ) ∈ V := by
    have : z (closedPoint c.κ) = V.ι ((y ≫ e) (closedPoint c.κ)) := rfl
    rw [this]
    exact (Scheme.Opens.range_ι V).subset ⟨_, rfl⟩
  have hT := (hV.2 z hzf).1 hzV
  obtain ⟨K⟩ := (hCh c _ Y c.κ c.sκ (extremePattern_admissible c.ι)).1 z hzf
  have hu : c.toCy.AtK x K.u := by
    unfold IwahoriModel.IsogenyCorrespondence.Cy.AtK
    rw [← hzπ]
    exact K.hu
  exact (hU x K.u hu).2 (card_torsion_eq_pow hK hDK c x K.u hu K.C fun a => ⟨(hT K a).1, (hT K a).2⟩)

theorem cell_special_fibre_image_subset (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (hCS : UnitaryVanishing.CellSmoothness) (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA))
    (V : Y.C.Opens) (U : c.A.Xs.Opens) (Ys : SmallScheme₂) (e : Ys ⟶ V) (π' : Ys ⟶ c.A.Xs)
    (hV : IsCell (Jf := fun _ => jA) Y (extA c.ι) V) (hU : ∀ (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.toCy.AtK x u →
      (x.pt ∈ U ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g))
    (hP : IsPullback e π' (V.ι ≫ Y.π) c.toCy.ia) : ∀ t, π' t ∈ U := by
  have : SmoothOfRelativeDimension c.dm c.A.fs := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.dm)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c.dm) c.A.sqs c.A.sm
  have : Etale π' := etCell hCS c Y V Ys e π' hV hP
  have : Smooth c.A.fs := SmoothOfRelativeDimension.smooth c.dm _
  have : LocallyOfFiniteType c.A.fs := inferInstance
  have : LocallyOfFiniteType π' := inferInstance
  have : LocallyOfFiniteType (π' ≫ c.A.fs) := inferInstance
  intro t
  by_contra ht
  have hZ : IsClosed (π' ⁻¹' (U : Set c.A.Xs)ᶜ) := U.isOpen.isClosed_compl.preimage π'.continuous
  obtain ⟨y, hy⟩ := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed (π' ≫ c.A.fs) ⟨t, ht⟩ hZ.isLocallyClosed
  exact hy (cell_residue_point_mem_open hK hDK hCh c Y V U Ys e π' hV hU hP y.1 y.2)

end IwahoriModel.ExtremeCellEtale
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel.ExtremeCellEtale
open IwahoriModel.SG (NaiveModuliObject)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction pcl)
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA IsCell HasStepTypesAtClosedPoint IsogenyChainsAtPoint)

def Full (c : AllPlacesAboveLSetting) (A : c.ι → Finset ℕ × Finset ℕ) : Prop := ∀ a, Disjoint (A a).1 (A a).2 ∧
  (A a).1 ∪ (A a).2 = Finset.range (2 * Rank.r) ∧ (A a).1.card = Rank.r

theorem fullExt (c : AllPlacesAboveLSetting) : Full c (extA c.ι) := fun a =>
  ⟨((okT_extreme_pattern c) a).1, by ext x; simp only [extA, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega,
    Finset.card_range _⟩

theorem step_mem_of_full (c : AllPlacesAboveLSetting) (A : c.ι → Finset ℕ × Finset ℕ) (h : Full c A) :
    ∀ a, ∀ b ∈ (A a).1 ∪ (A a).2, b ∈ jA ∧ b + 1 ∈ jA := by
  intro a b hb
  rw [(h a).2.1, Finset.mem_range] at hb
  exact ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩

theorem point_comp_eq_specMap_residue (c : AllPlacesAboveLSetting) (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.a ≫ c.S.f = specMapOfRingHom₂ c.sκ := by
  have e2 : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  rw [c.sq.w, ← Category.assoc c.A.i, c.A.sqs.w]
  have e3 : x.1 ≫ (c.A.fs ≫ specMapOfRingHom₂ (residue c.𝒪)) ≫ UnitaryShimuraModels.spm c.r =
      (x.1 ≫ c.A.fs) ≫ specMapOfRingHom₂ (residue c.𝒪) ≫ UnitaryShimuraModels.spm c.r := by simp only [Category.assoc]
  rw [e3, e2, Category.id_comp]
  exact (specMap_residue_comp c).symm

theorem sndEq (P : Finset ℕ × Finset ℕ) (h : Disjoint P.1 P.2) (h' : P.1 ∪ P.2 = Finset.range (2 * Rank.r)) :
    P.2 = Finset.range (2 * Rank.r) \ P.1 := by
  ext x
  constructor
  · intro hx
    exact Finset.mem_sdiff.2 ⟨h' ▸ Finset.mem_union_right _ hx, Finset.disjoint_right.1 h hx⟩
  · intro hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    rw [← h'] at h1
    exact (Finset.mem_union.1 h1).resolve_left h2

theorem full_type_unique (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA))
    (y : EtaleCohomologyTheory.Sp c.κ ⟶ (pullback Y.π c.toCy.ia : Scheme)) (hy : y ≫ pullback.snd Y.π c.toCy.ia ≫ c.A.fs = 𝟙 _)
    (hz : (y ≫ pullback.fst Y.π c.toCy.ia) ≫ Y.toXL₀.f = specMapOfRingHom₂ c.sκ)
    (A B : c.ι → Finset ℕ × Finset ℕ) (hA : Full c A) (hB : Full c B) (hAB : A ≠ B)
    (h1 : HasStepTypesAtClosedPoint (Jf := fun _ => jA) Y A (y ≫ pullback.fst Y.π c.toCy.ia))
    (h2 : HasStepTypesAtClosedPoint (Jf := fun _ => jA) Y B (y ≫ pullback.fst Y.π c.toCy.ia)) : False := by
  obtain ⟨K⟩ := (hCh c _ Y c.κ c.sκ (extremePattern_admissible c.ι)).1 _ hz
  let x : c.A.Pts := ⟨y ≫ pullback.snd _ _, by simpa only [Category.assoc] using hy⟩
  have hu : c.toCy.AtK x K.u := by
    show c.cx.IsObjectAtPoint c.sκ ((y ≫ pullback.snd _ _) ≫ c.toCy.ia) K.u
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact K.hu
  have hκ : (c.L.l : c.κ) = 0 := by
    have := (residue_eq_zero_iff _).2 (map_nonunit c.r _ c.ov.1)
    simpa using this
  have hc : Fintype.card c.D.I * Rank.r = c.D.g := by rw [c.D.cardI, mul_comm]; exact c.D.rk
  have hI : 0 < Fintype.card c.D.I := Nat.pos_of_ne_zero fun h => by
    have := c.D.g_pos; rw [← hc, h] at this; simp at this
  obtain ⟨w₀⟩ : Nonempty c.D.I := Fintype.card_pos_iff.1 hI
  have hRk := ((hK.strMem c.toCy w₀).2.2.2 x K.u hu).2.1
  obtain ⟨E, -, -⟩ := hDK.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hAB
  have h1' : (A a).1 ≠ (B a).1 := by
    intro he
    apply ha
    refine Prod.ext he ?_
    rw [sndEq (A a) (hA a).1 (hA a).2.1, sndEq (B a) (hB a).1 (hB a).2.1, he]
  obtain ⟨b, hbA, hbB⟩ := Finset.not_subset.1 fun hs =>
    h1' (Finset.eq_of_subset_of_card_le hs (by rw [(hA a).2.2, (hB a).2.2]))
  have hbr : b ∈ Finset.range (2 * Rank.r) := (hA a).2.1 ▸ Finset.mem_union_left _ hbA
  have hbB2 : b ∈ (B a).2 := by
    rw [sndEq (B a) (hB a).1 (hB a).2.1]
    exact Finset.mem_sdiff.2 ⟨hbr, hbB⟩
  have hM := (h1 K a).1 b hbA
  have hE := (h2 K a).2 b hbB2
  have ht := hDK.degreeStepTypeClassification _ _ c.L _ c.κ hκ (E.map c.sκ) (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) jA (K.C a) c.ht hRk
  rw [Finset.mem_range] at hbr
  exact (ht.1 b (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))).1 ⟨hE, hM⟩

theorem stepType_independent_of_chain (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (z : EtaleCohomologyTheory.Sp c.κ ⟶ Y.C) (hz : z ≫ Y.toXL₀.f = specMapOfRingHom₂ c.sκ) (K K' : IsogenyChainsAtPoint Y c.sκ z) (a : c.ι) (b : ℕ)
    (hb : b < 2 * Rank.r) : ((K.C a).StE c.κ b (b + 1) ↔ (K'.C a).StE c.κ b (b + 1)) ∧
      ((K.C a).StM c.κ b (b + 1) ↔ (K'.C a).StM c.κ b (b + 1)) := by
  have h1 : b ∈ jA := Finset.mem_range.2 (by omega)
  have h2 : b + 1 ∈ jA := Finset.mem_range.2 (by omega)
  exact ⟨UnitaryVanishing.InvertibleLocusCharts.etaleStep_chain_independent hK hDK hCh Y (extremePattern_admissible c.ι) a b h1 h2 z hz K K',
    UnitaryVanishing.InvertibleLocusCharts.stM_indep hK hDK hCh Y (extremePattern_admissible c.ι) a b h1 h2 z hz K K'⟩

theorem natCard_subtype_lt_eq_card_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {b // b < n ∧ P b} = ((Finset.range n).filter P).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun b =>
    (by simp [Finset.mem_filter] : (b < n ∧ P b) ↔ b ∈ (Finset.range n).filter P)))]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem exists_full_pattern (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (U : c.A.Xs.Opens)
    (hU : ∀ (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.toCy.AtK x u →
      (x.pt ∈ U ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g))
    (y : EtaleCohomologyTheory.Sp c.κ ⟶ (pullback Y.π c.toCy.ia : Scheme)) (hy : y ≫ pullback.snd Y.π c.toCy.ia ≫ c.A.fs = 𝟙 _)
    (hz : (y ≫ pullback.fst Y.π c.toCy.ia) ≫ Y.toXL₀.f = specMapOfRingHom₂ c.sκ)
    (hq : pullback.snd Y.π c.toCy.ia (y (closedPoint c.κ)) ∈ U) :
    ∃ A, Full c A ∧ HasStepTypesAtClosedPoint (Jf := fun _ => jA) Y A (y ≫ pullback.fst Y.π c.toCy.ia) := by
  classical
  obtain ⟨K⟩ := (hCh c _ Y c.κ c.sκ (extremePattern_admissible c.ι)).1 _ hz
  let x : c.A.Pts := ⟨y ≫ pullback.snd _ _, by simpa only [Category.assoc] using hy⟩
  have hu : c.toCy.AtK x K.u := by
    show c.cx.IsObjectAtPoint c.sκ ((y ≫ pullback.snd _ _) ≫ c.toCy.ia) K.u
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact K.hu
  have hκ : (c.L.l : c.κ) = 0 := by
    have := (residue_eq_zero_iff _).2 (map_nonunit c.r _ c.ov.1)
    simpa using this
  have hc : Fintype.card c.D.I * Rank.r = c.D.g := by rw [c.D.cardI, mul_comm]; exact c.D.rk
  have hI : 0 < Fintype.card c.D.I := Nat.pos_of_ne_zero fun h => by
    have := c.D.g_pos; rw [← hc, h] at this; simp at this
  obtain ⟨w₀⟩ : Nonempty c.D.I := Fintype.card_pos_iff.1 hI
  have hRk := ((hK.strMem c.toCy w₀).2.2.2 x K.u hu).2.1
  obtain ⟨E, -, -⟩ := hDK.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have hOrd := (hK.ordCM _ _ c.L _ c.κ hκ (toAbelianSchemeWithAction K.u) hRk hc).1.2 ((hU x K.u hu).1 hq)
  have hl : 2 ≤ c.L.l := c.L.prime.two_le
  refine ⟨fun a => ((Finset.range (2 * Rank.r)).filter fun b => (K.C a).StM c.κ b (b + 1),
    (Finset.range (2 * Rank.r)).filter fun b => (K.C a).StE c.κ b (b + 1)), fun a => ?_, fun K' a => ?_⟩
  · have ht := hDK.degreeStepTypeClassification _ _ c.L _ c.κ hκ (E.map c.sκ) (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) jA (K.C a) c.ht hRk
    have hE : ((Finset.range (2 * Rank.r)).filter fun b => (K.C a).StE c.κ b (b + 1)).card = Rank.r := by
      have h3 := (ht.2.2 rfl).1
      rw [natCard_subtype_lt_eq_card_filter] at h3
      exact Nat.pow_right_injective hl (h3.symm.trans (hOrd (c.w a)))
    have hM : ((Finset.range (2 * Rank.r)).filter fun b => (K.C a).StM c.κ b (b + 1)).card = Rank.r := by
      have h3 := (ht.2.2 rfl).2
      rw [natCard_subtype_lt_eq_card_filter] at h3
      exact Nat.pow_right_injective hl (h3.symm.trans (hOrd (c.L.c (c.w a))))
    have hdj : Disjoint ((Finset.range (2 * Rank.r)).filter fun b => (K.C a).StM c.κ b (b + 1))
        ((Finset.range (2 * Rank.r)).filter fun b => (K.C a).StE c.κ b (b + 1)) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      rw [Finset.mem_filter, Finset.mem_range] at h1 h2
      exact (ht.1 b (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))).1 ⟨h2.2, h1.2⟩
    refine ⟨hdj, Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) ?_, hM⟩
    rw [Finset.card_union_of_disjoint hdj, hM, hE, Finset.card_range]
    omega
  · refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hb
      exact (stepType_independent_of_chain hK hDK hCh c Y _ hz K K' a b hb.1).2.1 hb.2
    · rw [Finset.mem_filter, Finset.mem_range] at hb
      exact (stepType_independent_of_chain hK hDK hCh c Y _ hz K K' a b hb.1).1.1 hb.2

theorem cell_closed_in_special_fibre (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (hCE : UnitaryVanishing.CellEx)
    (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (V : Y.C.Opens) (U : c.A.Xs.Opens)
    (hV : IsCell (Jf := fun _ => jA) Y (extA c.ι) V) (hU : ∀ (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.toCy.AtK x u →
      (x.pt ∈ U ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g)) (q : ↥(pullback Y.π c.toCy.ia : Scheme)) (hq : pullback.snd Y.π c.toCy.ia q ∈ U)
    (hc : q ∈ closure (pullback.fst Y.π c.toCy.ia ⁻¹' (V : Set Y.C))) : pullback.fst Y.π c.toCy.ia q ∈ V := by
  classical
  have := Y.isProperProj
  have : SmoothOfRelativeDimension c.dm c.A.fs := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.dm)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c.dm) c.A.sqs c.A.sm
  have : Smooth c.A.fs := SmoothOfRelativeDimension.smooth c.dm _
  have : LocallyOfFiniteType c.A.fs := inferInstance
  have : LocallyOfFiniteType (pullback.snd Y.π c.toCy.ia) := inferInstance
  have : LocallyOfFiniteType (pullback.snd Y.π c.toCy.ia ≫ c.A.fs) := inferInstance
  have hpt : ∀ y : MiddleDegreeVanishing.HeckeCorrespondence.RationalPointOver (pullback.snd Y.π c.toCy.ia ≫ c.A.fs),
      (y.1 ≫ pullback.fst Y.π c.toCy.ia) ≫ Y.toXL₀.f = specMapOfRingHom₂ c.sκ := fun y => by
    show y.1 ≫ pullback.fst Y.π c.toCy.ia ≫ Y.π ≫ c.S.f = _
    rw [← Category.assoc (pullback.fst _ _), pullback.condition]
    simp only [IwahoriModel.IsogenyCorrespondence.Cy.ia, Category.assoc]
    exact point_comp_eq_specMap_residue c ⟨y.1 ≫ pullback.snd _ _, by simpa only [Category.assoc] using y.2⟩
  have hVA : ∀ A, Full c A → ∃ W : Y.C.Opens, IsCell (Jf := fun _ => jA) Y A W := fun A hA =>
    hCE c _ Y A (extremePattern_admissible c.ι) (step_mem_of_full c A hA)
  let O : Set ↥(pullback Y.π c.toCy.ia : Scheme) := ⋃ (A) (hA : Full c A ∧ A ≠ extA c.ι),
    pullback.fst Y.π c.toCy.ia ⁻¹' ((hVA A hA.1).choose : Set Y.C)
  have hO : IsOpen O := isOpen_iUnion fun A => isOpen_iUnion fun hA =>
    (hVA A hA.1).choose.isOpen.preimage (pullback.fst Y.π c.toCy.ia).continuous
  have hVo : IsOpen (pullback.fst Y.π c.toCy.ia ⁻¹' (V : Set Y.C)) :=
    V.isOpen.preimage (pullback.fst Y.π c.toCy.ia).continuous
  have hdis : Disjoint (pullback.fst Y.π c.toCy.ia ⁻¹' (V : Set Y.C)) O := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨y, hy1, hy2⟩ := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed (pullback.snd Y.π c.toCy.ia ≫ c.A.fs)
      (Set.nonempty_iff_ne_empty.2 hne) (hVo.inter hO).isLocallyClosed
    simp only [O, Set.mem_iUnion] at hy2
    obtain ⟨A, hA, hyA⟩ := hy2
    have h1 := (hV.2 (y.1 ≫ pullback.fst _ _) (hpt y)).1 hy1
    have h2 := ((hVA A hA.1).choose_spec.2 (y.1 ≫ pullback.fst _ _) (hpt y)).1 hyA
    exact full_type_unique hK hDK hCh c Y y.1 y.2 (hpt y) _ _ (fullExt c) hA.1 (Ne.symm hA.2) h1 h2
  have hcov : pullback.snd Y.π c.toCy.ia ⁻¹' (U : Set c.A.Xs) ⊆
      pullback.fst Y.π c.toCy.ia ⁻¹' (V : Set Y.C) ∪ O := by
    intro q' hq'
    by_contra hn
    obtain ⟨y, hy⟩ := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed (pullback.snd Y.π c.toCy.ia ≫ c.A.fs)
      (Z := pullback.snd Y.π c.toCy.ia ⁻¹' (U : Set c.A.Xs) ∩ (pullback.fst Y.π c.toCy.ia ⁻¹' (V : Set Y.C) ∪ O)ᶜ)
      ⟨q', hq', hn⟩
      ((U.isOpen.preimage (pullback.snd Y.π c.toCy.ia).continuous).isLocallyClosed.inter
        (hVo.union hO).isClosed_compl.isLocallyClosed)
    obtain ⟨A, hA, hT⟩ := exists_full_pattern hK hDK hCh c Y U hU y.1 y.2 (hpt y) hy.1
    by_cases hAe : A = extA c.ι
    · subst hAe
      exact hy.2 (Or.inl ((hV.2 _ (hpt y)).2 hT))
    · exact hy.2 (Or.inr (Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨⟨hA, hAe⟩,
        ((hVA A hA).choose_spec.2 _ (hpt y)).2 hT⟩⟩))
  rcases hcov hq with h | h
  · exact h
  · exact absurd h (Set.disjoint_left.1 (hdis.closure_left hO) hc)

theorem cell_specialFibre_proper (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (hCE : UnitaryVanishing.CellEx)
    (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (V : Y.C.Opens) (U : c.A.Xs.Opens)
    (hV : IsCell (Jf := fun _ => jA) Y (extA c.ι) V) (hU : ∀ (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.toCy.AtK x u →
      (x.pt ∈ U ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g)) (Ys : SmallScheme₂) (e : Ys ⟶ V) (π' : Ys ⟶ c.A.Xs)
    (hP : IsPullback e π' (V.ι ≫ Y.π) c.toCy.ia) (π₀ : Ys ⟶ U.toScheme) (h : π₀ ≫ U.ι = π') : IsProper π₀ := by
  have := Y.isProperProj
  have hw : (e ≫ V.ι) ≫ Y.π = π' ≫ c.toCy.ia := by simpa using hP.w
  let ι' : Ys ⟶ pullback Y.π c.toCy.ia := pullback.lift (e ≫ V.ι) π' hw
  have h1 : ι' ≫ pullback.fst _ _ = e ≫ V.ι := pullback.lift_fst _ _ _
  have h2 : ι' ≫ pullback.snd _ _ = π' := pullback.lift_snd _ _ _
  have hsq : IsPullback e ι' V.ι (pullback.fst Y.π c.toCy.ia) :=
    IsPullback.of_bot (by rw [h2]; exact hP) h1.symm (IsPullback.of_hasPullback _ _)
  have hr : Set.range ι' = pullback.fst Y.π c.toCy.ia ⁻¹' (V : Set Y.C) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      show (ι' ≫ pullback.fst _ _) t ∈ V
      rw [h1]
      exact (Scheme.Opens.range_ι V).subset ⟨e t, rfl⟩
    · intro q hq
      have : q ∈ Set.range (pullback.snd V.ι (pullback.fst Y.π c.toCy.ia)) := by
        rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]; exact hq
      obtain ⟨s, rfl⟩ := this
      refine ⟨hsq.isoPullback.inv s, ?_⟩
      rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_snd]
  have hc2 : ι' ≫ pullback.snd Y.π c.toCy.ia = π₀ ≫ U.ι := by rw [h2, h]
  let j : Ys ⟶ pullback (pullback.snd Y.π c.toCy.ia) U.ι := pullback.lift ι' π₀ hc2
  have j1 : j ≫ pullback.fst _ _ = ι' := pullback.lift_fst _ _ _
  have j2 : j ≫ pullback.snd _ _ = π₀ := pullback.lift_snd _ _ _
  have hclo : IsClosed (Set.range j) := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have ha : pullback.fst (pullback.snd Y.π c.toCy.ia) U.ι p ∈ closure (Set.range ι') :=
      map_mem_closure (pullback.fst (pullback.snd Y.π c.toCy.ia) U.ι).continuous hp (by
        rintro _ ⟨t, rfl⟩
        exact ⟨t, by rw [← j1, Scheme.Hom.comp_apply]⟩)
    have haU : pullback.snd Y.π c.toCy.ia (pullback.fst (pullback.snd Y.π c.toCy.ia) U.ι p) ∈ U := by
      have : pullback.snd Y.π c.toCy.ia (pullback.fst (pullback.snd Y.π c.toCy.ia) U.ι p) =
          U.ι (pullback.snd (pullback.snd Y.π c.toCy.ia) U.ι p) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      rw [this]
      exact (Scheme.Opens.range_ι U).subset ⟨_, rfl⟩
    rw [hr] at ha
    have hV' := cell_closed_in_special_fibre hK hDK hCh hCE c Y V U hV hU _ haU ha
    obtain ⟨t, ht⟩ : pullback.fst (pullback.snd Y.π c.toCy.ia) U.ι p ∈ Set.range ι' := by rw [hr]; exact hV'
    refine ⟨t, (pullback.fst (pullback.snd Y.π c.toCy.ia) U.ι).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, j1, ht]
  have : IsOpenImmersion ι' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq inferInstance
  have : IsOpenImmersion (j ≫ pullback.fst _ _) := by rw [j1]; infer_instance
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j (pullback.fst _ _)
  have : IsClosedImmersion j := IsClosedImmersion.of_isPreimmersion j hclo
  rw [← j2]
  infer_instance

end IwahoriModel.ExtremeCellEtale
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
namespace IwahoriModel

theorem extFin_of (hK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) (hCE : UnitaryVanishing.CellEx) (hCS : UnitaryVanishing.CellSmoothness) :
    ExtFin := by
  intro c Y V U Ys e π' hV hU hP
  have : Etale π' := ExtremeCellEtale.etCell hCS c Y V Ys e π' hV hP
  exact ExtremeCellEtale.finEt U π' (ExtremeCellEtale.cell_special_fibre_image_subset hK hDK hCh hCS c Y V U Ys e π' hV hU hP)
    fun π₀ h => ExtremeCellEtale.cell_specialFibre_proper hK hDK hCh hCE c Y V U hV hU Ys e π' hP π₀ h

end IwahoriModel
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω} {i₁ i₂ : Lev D}

theorem isogeny_square_comm_charZero (tl : IsogenyThroughLevelPoints.HeckeInputs) {p p' q q' : InfiniteLevelPoint D s} {u u₁ : NaiveModuliObject i₁ Ω} {v v₁ : NaiveModuliObject i₂ Ω}
    {θp : Hom p.X u.X} {θp' : Hom p'.X u₁.X} {θq : Hom q.X v.X} {θq' : Hom q'.X v₁.X} (hθ : IwahoriModel.SG.IsLevelImageBy i₁ p u θp)
    {φ' : Hom u.X u₁.X} {ψ : Hom u.X v.X} {ψ₁ : Hom u₁.X v₁.X} {φ : Hom v.X v₁.X} {G δ : D.G} (hc : Commute δ G)
    {l m : ℕ}
    (hφ' : ∀ y, Hom.app φ' _ (Hom.app θp _ (p.μ.η (G • y))) = Hom.app θp' _ (p'.μ.η (l • y)))
    (hψ : ∀ y, Hom.app ψ _ (Hom.app θp _ (p.μ.η (δ • y))) = Hom.app θq _ (q.μ.η (m • y)))
    (hψ₁ : ∀ y, Hom.app ψ₁ _ (Hom.app θp' _ (p'.μ.η (δ • y))) = Hom.app θq' _ (q'.μ.η (m • y)))
    (hφ : ∀ y, Hom.app φ _ (Hom.app θq _ (q.μ.η (G • y))) = Hom.app θq' _ (q'.μ.η (l • y))) :
    Hom.comp ψ₁ φ' = Hom.comp φ ψ := by
  refine IsogenyThroughLevelPoints.rel_uniq tl hθ (G * δ) fun y => ?_
  rw [Hom.comp_app, Hom.comp_app]
  calc _ = Hom.app ψ₁ _ (Hom.app φ' _ (Hom.app θp _ (p.μ.η (G • δ • y)))) := by rw [mul_smul]
    _ = Hom.app θq' _ (q'.μ.η (m • l • y)) := by rw [hφ', smul_comm l δ y, hψ₁]
    _ = Hom.app θq' _ (q'.μ.η (l • m • y)) := by rw [smul_smul, smul_smul, mul_comm]
    _ = Hom.app φ _ (Hom.app θq _ (q.μ.η (G • m • y))) := by rw [hφ]
    _ = Hom.app φ _ (Hom.app ψ _ (Hom.app θp _ (p.μ.η (δ • G • y)))) := by rw [hψ, smul_comm m G y]
    _ = _ := by rw [← mul_smul, hc.eq]

theorem charZero_condition_baseChange (bh : HomBaseChange) (ob : ObjectBaseChange₂) {R A : Type} [CommRing R] [CommRing A] {s₀ : 𝓞 k →+* R} {sA : R →+* A}
    {δ : D.G} {m : ℕ} {u : NaiveModuliObject i₁ A} {u' : NaiveModuliObject i₂ A} {φ : Hom u.X u'.X} (hC : IsogenyChartGluing.IsogenyClauseCharZero s₀ sA δ m u u' φ)
    {τ : A →+* Ω} (hinj : Function.Injective (τ.comp sA)) {v : NaiveModuliObject i₁ Ω} {v' : NaiveModuliObject i₂ Ω} {g g'}
    (hg : IsBaseChangeUpToLocallyTrivial τ u v g) (hg' : IsBaseChangeUpToLocallyTrivial τ u' v' g') {φΩ : Hom v.X v'.X} (eφ : Hom.m φΩ ≫ g' = g ≫ Hom.m φ)
    {p p' : InfiniteLevelPoint D ((τ.comp sA).comp s₀)} (hr : Rel δ p p') {θ : Hom p.X v.X} {θ' : Hom p'.X v'.X}
    (hθ : IwahoriModel.SG.IsLevelImageBy i₁ p v θ) (hθ' : IwahoriModel.SG.IsLevelImageBy i₂ p' v' θ') (y : D.V) :
    Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y)) := by
  obtain ⟨v₂, gs, bs⟩ := (ob k D A Ω τ).1 i₁ u
  obtain ⟨v₂', gs', bs'⟩ := (ob k D A Ω τ).1 i₂ u'
  obtain ⟨φ₂, e₂⟩ := exists_baseChange_hom₂ bh bs.1 bs'.1 φ
  obtain ⟨c, hc, ec⟩ := LevelIsoBaseChangeTransport.objBaseChange_unique (LevelIsoBaseChangeTransport.objBaseChange_of_baseChange bs) hg
  obtain ⟨c', hc', ec'⟩ := LevelIsoBaseChangeTransport.objBaseChange_unique (LevelIsoBaseChangeTransport.objBaseChange_of_baseChange bs') hg'
  have e : Hom.m φ₂ ≫ c' = c ≫ Hom.m φΩ := by
    apply hg'.1.pb.hom_ext
    · rw [Category.assoc, ec', e₂, Category.assoc, eφ, ← Category.assoc, ec]
    · simp only [Category.assoc, Hom.over]
      rw [hc'.1.pb.w, hc.1.pb.w, ← Category.assoc, Hom.over]
  exact LevelIsoBaseChangeTransport.omega_tr bh hc hc' e hθ hθ' δ m
    (fun θ₂ θ₂' h₂ h₂' => hC Ω τ v₂ v₂' gs gs' φ₂ p p' θ₂ θ₂' hinj bs bs' e₂ hr h₂ h₂') y
end

theorem exists_nbc_of_at (hO : ObjAt) {c : Cx} {T T' : Type} [CommRing T] [CommRing T'] (s : c.O₀ →+* T) (σ : T →+* T')
    {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} {v : NaiveModuliObject c.i T'} (hu : c.IsObjectAtPoint s x u) (hv : c.IsObjectAtPoint (σ.comp s) (spm σ ≫ x) v) :
    ∃ g, IsBaseChangeUpToLocallyTrivial σ u v g := ((hO c).2.2.1 T T' s σ x u v hu).1 hv

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G} {A : Type} [CommRing A]
  [IsNoetherianRing A] {w₀ : Sp A ⟶ J'.C}

theorem pt_core (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (tl : IsogenyThroughLevelPoints.HeckeInputs) (C : ChartA J' a δ A w₀) {B : Type} [CommRing B]
    {β : A →+* B} {y₀ : Sp B ⟶ J.C} {I : Ideal B} (hI : Crit C β y₀ I) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] (σ : B →+* Ω) (hinj : Function.Injective ((σ.comp β).comp C.s)) {G : b.D.G} (hc : Commute δ G)
    {p p' q q' : InfiniteLevelPoint b.D (((σ.comp β).comp C.s).comp b.s₀)}
    (h' : IsPt J' ((σ.comp β).comp C.s) G (spm (σ.comp β) ≫ w₀) p p') (hq : Rel δ p q) (hq' : Rel δ p' q')
    (h : IsPt J ((σ.comp β).comp C.s) G (spm σ ≫ y₀) q q') : I ≤ RingHom.ker σ := by
  obtain ⟨l₂, l₁, hI⟩ := hI
  obtain ⟨-, u'', u₁'', φ'', ⟨θp, θp', hθp, hθp', hφ''⟩, r'⟩ := h'
  obtain ⟨-, v, v₁, φv, ⟨θq, θq', hθq, hθq', hφv⟩, r⟩ := h
  have eσ : spm σ ≫ spm β = spm (σ.comp β) := (specMap_comp_three_rings β σ).symm
  have A₂' : X'.cx.IsObjectAtPoint ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀ ≫ J'.c₂) u'' := by
    have := J'.at₂ r'; rwa [Category.assoc] at this
  have A₁' : X'.cx.IsObjectAtPoint ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀ ≫ J'.c₁) u₁'' := by
    have := J'.at₁ r'; rwa [Category.assoc] at this
  have A₂ : X.cx.IsObjectAtPoint ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀ ≫ J'.c₂ ≫ a) v := by
    have := J.at₂ r; rwa [Category.assoc, l₂, reassoc_of% eσ] at this
  have A₁ : X.cx.IsObjectAtPoint ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀ ≫ J'.c₁ ≫ a) v₁ := by
    have := J.at₁ r; rwa [Category.assoc, l₁, reassoc_of% eσ] at this
  obtain ⟨g', n'⟩ := exists_nbc_of_at (c := X'.cx) hO C.s (σ.comp β) C.a' A₂'
  obtain ⟨g₁', n₁'⟩ := exists_nbc_of_at (c := X'.cx) hO C.s (σ.comp β) C.a₁' A₁'
  obtain ⟨g, n⟩ := exists_nbc_of_at (c := X.cx) hO C.s (σ.comp β) C.au A₂
  obtain ⟨g₁, n₁⟩ := exists_nbc_of_at (c := X.cx) hO C.s (σ.comp β) C.au₁ A₁
  obtain ⟨ψ'', eψ⟩ := exists_baseChange_hom₂ bh n'.1 n.1 C.ψ
  obtain ⟨ψ₁'', eψ₁⟩ := exists_baseChange_hom₂ bh n₁'.1 n₁.1 C.ψ₁
  obtain ⟨φ₃, eφ₃⟩ := exists_baseChange_hom₂ bh n'.1 n₁'.1 C.φ'
  have r₃ := J'.bc (σ.comp β) u'' u₁'' φ₃ g' g₁' C.rep n' n₁' eφ₃
  obtain rfl : φ'' = φ₃ := (J'.eq_iff r' r₃).1 rfl
  refine (hI Ω σ u'' u₁'' v v₁ g' g₁' g g₁ ψ'' ψ₁'' φ'' φv n' n₁' n n₁ eψ eψ₁ eφ₃ r).1 ?_
  exact isogeny_square_comm_charZero tl hθp hc hφ'' (charZero_condition_baseChange bh ob C.gψ hinj n' n eψ hq hθp hθq)
    (charZero_condition_baseChange bh ob C.gψ₁ hinj n₁' n₁ eψ₁ hq' hθp' hθq') hφv
end

end IsogenyChartGluing
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G}

theorem legs_core (hk : HeckePointDescription X.S X'.S δ a) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : b.O₀ →+* Ω}
    (hs : Function.Injective s) {G : b.D.G} {z : Sp Ω ⟶ J'.C} {z' : Sp Ω ⟶ J.C} {p p' q q' : InfiniteLevelPoint b.D (s.comp b.s₀)}
    (h' : IsPt J' s G z p p') (hq : Rel δ p q) (hq' : Rel δ p' q') (h : IsPt J s G z' q q') :
    z' ≫ J.c₂ = z ≫ J'.c₂ ≫ a ∧ z' ≫ J.c₁ = z ≫ J'.c₁ ≫ a := by
  obtain ⟨-, u'', u₁'', φ'', ⟨θp, θp', hθp, hθp', -⟩, r'⟩ := h'
  obtain ⟨-, v, v₁, φv, ⟨θq, θq', hθq, hθq', -⟩, r⟩ := h
  have := HeckeLevelMaps.HeckeMapGenericPoints.mono_c' X.S
  have e₂ := hk.2 Ω s p q u'' v (z ≫ J'.c₂) hs hq ⟨θp, hθp⟩ ⟨θq, hθq⟩ (J'.at₂ r')
  have e₁ := hk.2 Ω s p' q' u₁'' v₁ (z ≫ J'.c₁) hs hq' ⟨θp', hθp'⟩ ⟨θq', hθq'⟩ (J'.at₁ r')
  refine ⟨?_, ?_⟩
  · rw [← cancel_mono X.S.c]
    exact (J.at₂ r).trans (by rw [← e₂]; simp only [Category.assoc])
  · rw [← cancel_mono X.S.c]
    exact (J.at₁ r).trans (by rw [← e₁]; simp only [Category.assoc])

variable {A : Type} [CommRing A] [IsNoetherianRing A] {w₀ : Sp A ⟶ J'.C}

theorem mono_core (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (tl : IsogenyThroughLevelPoints.HeckeInputs) (C : ChartA J' a δ A w₀) {B : Type} [CommRing B]
    {β : A →+* B} {y₀ : Sp B ⟶ J.C} {I : Ideal B} (hI : Crit C β y₀ I) {T : Type} [CommRing T] [IsNoetherianRing T]
    (σ₁ σ₂ : B →+* T) (h₁ : I ≤ RingHom.ker σ₁) (h₂ : I ≤ RingHom.ker σ₂) (e : σ₂.comp β = σ₁.comp β) :
    spm σ₁ ≫ y₀ = spm σ₂ ≫ y₀ := by
  obtain ⟨l₂, l₁, hI⟩ := hI
  obtain ⟨v', g', n', A'⟩ := obj_B hO ob (σ₁.comp β) C.a'
  obtain ⟨v₁', g₁', n₁', -⟩ := obj_B hO ob (σ₁.comp β) C.a₁'
  obtain ⟨v, g, n, A₂⟩ := obj_B hO ob (σ₁.comp β) C.au
  obtain ⟨v₁, g₁, n₁, A₁⟩ := obj_B hO ob (σ₁.comp β) C.au₁
  obtain ⟨ψ'', eψ⟩ := exists_baseChange_hom₂ bh n'.1 n.1 C.ψ
  obtain ⟨χ'', eχ⟩ := exists_baseChange_hom₂ bh n.1 n'.1 C.χ
  obtain ⟨ψ₁'', eψ₁⟩ := exists_baseChange_hom₂ bh n₁'.1 n₁.1 C.ψ₁
  obtain ⟨φ'', eφ⟩ := exists_baseChange_hom₂ bh n'.1 n₁'.1 C.φ'
  have at₂ : ∀ σ : B →+* T, σ.comp β = σ₁.comp β →
      X.cx.IsObjectAtPoint ((σ.comp β).comp C.s) ((spm σ ≫ y₀) ≫ J.c₂) v := fun σ h => by
    rw [Category.assoc, l₂, ← Category.assoc (spm σ), ← specMap_comp_three_rings, h]; simpa only [Category.assoc] using A₂
  have at₁ : ∀ σ : B →+* T, σ.comp β = σ₁.comp β →
      X.cx.IsObjectAtPoint ((σ.comp β).comp C.s) ((spm σ ≫ y₀) ≫ J.c₁) v₁ := fun σ h => by
    rw [Category.assoc, l₁, ← Category.assoc (spm σ), ← specMap_comp_three_rings, h]; simpa only [Category.assoc] using A₁
  obtain ⟨φ₁, r₁⟩ := J.ex _ _ v v₁ (at₂ σ₁ rfl) (at₁ σ₁ rfl)
  obtain ⟨φ₂, r₂⟩ := J.ex _ _ v v₁ (at₂ σ₂ e) (at₁ σ₂ e)
  have q₁ := (hI T σ₁ v' v₁' v v₁ g' g₁' g g₁ ψ'' ψ₁'' φ'' φ₁ n' n₁' n n₁ eψ eψ₁ eφ r₁).2 h₁
  have q₂ := (hI T σ₂ v' v₁' v v₁ g' g₁' g g₁ ψ'' ψ₁'' φ'' φ₂ (by rw [e]; exact n') (by rw [e]; exact n₁')
    (by rw [e]; exact n) (by rw [e]; exact n₁) eψ eψ₁ eφ r₂).2 h₂
  have cq := comp_eq_nsmul_id_baseChange bh n' eψ eχ C.cψ
  have hiso := (tl.isog T b.D.g v'.X v.X ψ'' χ'' C.n C.pos cq).1
  obtain ⟨χ, -, hχ⟩ := tl.fac T b.D.g b.D.g b.D.g v'.X v.X v₁.X ψ'' (Hom.comp φ₁ ψ'') hiso
    (fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero])
  have e₁₂ : φ₁ = φ₂ := (hχ φ₁ rfl).trans (hχ φ₂ (q₂.symm.trans q₁)).symm
  subst e₁₂
  rw [e] at r₂
  exact (J.eq_iff r₁ r₂).2 rfl

theorem exists_linear_isogeny_square (hO : ObjAt) (bh : HomBaseChange) (C : ChartA J' a δ A w₀) {B : Type} [CommRing B] {β : A →+* B}
    {y₀ : Sp B ⟶ J.C} {I : Ideal B} (hI : Crit C β y₀ I) {T : Type} [CommRing T] [IsNoetherianRing T] (σ : B →+* T)
    (hσ : I ≤ RingHom.ker σ) {u' u₁' : NaiveModuliObject i' T} {u u₁ : NaiveModuliObject i T} {g : u'.X.A ⟶ C.u'.X.A} {gu : u.X.A ⟶ C.u.X.A}
    (ng : IsBaseChangeUpToLocallyTrivial (σ.comp β) C.u' u' g) (nu : IsBaseChangeUpToLocallyTrivial (σ.comp β) C.u u gu) {ψ : Hom u'.X u.X}
    (eψ : Hom.m ψ ≫ gu = g ≫ Hom.m C.ψ) {φ' : Hom u'.X u₁'.X} {φ : Hom u.X u₁.X}
    (r' : J'.Rep ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀) u' u₁' φ')
    (r : J.Rep ((σ.comp β).comp C.s) (spm σ ≫ y₀) u u₁ φ) :
    ∃ (ψ₁ : Hom u₁'.X u₁.X) (χ₁ : Hom u₁.X u₁'.X), IsOrderLinearHom u₁'.ι u₁.ι ψ₁ ∧ Hom.comp χ₁ ψ₁ = C.n • Hom.id _ ∧
      Hom.comp ψ₁ φ' = Hom.comp φ ψ := by
  obtain ⟨-, l₁, hI⟩ := hI
  have eσ : spm σ ≫ spm β = spm (σ.comp β) := (specMap_comp_three_rings β σ).symm
  have A₁' : X'.cx.IsObjectAtPoint ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀ ≫ J'.c₁) u₁' := by
    have := J'.at₁ r'; rwa [Category.assoc] at this
  have A₁ : X.cx.IsObjectAtPoint ((σ.comp β).comp C.s) (spm (σ.comp β) ≫ w₀ ≫ J'.c₁ ≫ a) u₁ := by
    have := J.at₁ r; rwa [Category.assoc, l₁, reassoc_of% eσ] at this
  obtain ⟨g₁', n₁'⟩ := exists_nbc_of_at (c := X'.cx) hO C.s (σ.comp β) C.a₁' A₁'
  obtain ⟨g₁, n₁⟩ := exists_nbc_of_at (c := X.cx) hO C.s (σ.comp β) C.au₁ A₁
  obtain ⟨ψ₁, eψ₁⟩ := exists_baseChange_hom₂ bh n₁'.1 n₁.1 C.ψ₁
  obtain ⟨χ₁, eχ₁⟩ := exists_baseChange_hom₂ bh n₁.1 n₁'.1 C.χ₁
  obtain ⟨φ₃, eφ₃⟩ := exists_baseChange_hom₂ bh ng.1 n₁'.1 C.φ'
  have r₃ := J'.bc (σ.comp β) u' u₁' φ₃ g g₁' C.rep ng n₁' eφ₃
  obtain rfl : φ' = φ₃ := (J'.eq_iff r' r₃).1 rfl
  exact ⟨ψ₁, χ₁, oLin_baseChange bh n₁' n₁ eψ₁ C.lψ₁, comp_eq_nsmul_id_baseChange bh n₁' eψ₁ eχ₁ C.cψ₁,
    (hI T σ u' u₁' u u₁ g g₁' gu g₁ ψ ψ₁ φ' φ ng n₁' nu n₁ eψ eψ₁ eφ₃ r).2 hσ⟩
end

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G} {A : Type} [CommRing A] {w₀ : Sp A ⟶ J'.C}

def ChartIsogenySquare (C : ChartA J' a δ A w₀) (mW : Sp A ⟶ J.C) : Prop :=
  ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (τ : A →+* T) (u' u₁' : NaiveModuliObject i' T) (u u₁ : NaiveModuliObject i T)
    (g : u'.X.A ⟶ C.u'.X.A) (gu : u.X.A ⟶ C.u.X.A) (ψ : Hom u'.X u.X) (φ' : Hom u'.X u₁'.X) (φ : Hom u.X u₁.X),
    IsBaseChangeUpToLocallyTrivial τ C.u' u' g → IsBaseChangeUpToLocallyTrivial τ C.u u gu → Hom.m ψ ≫ gu = g ≫ Hom.m C.ψ →
    J'.Rep (τ.comp C.s) (spm τ ≫ w₀) u' u₁' φ' → J.Rep (τ.comp C.s) (spm τ ≫ mW) u u₁ φ →
    ∃ (ψ₁ : Hom u₁'.X u₁.X) (χ₁ : Hom u₁.X u₁'.X), IsOrderLinearHom u₁'.ι u₁.ι ψ₁ ∧ Hom.comp χ₁ ψ₁ = C.n • Hom.id _ ∧
      Hom.comp ψ₁ φ' = Hom.comp φ ψ

def PtZero {E : Type} [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace b.D b.L w v) (J' : HeckeCorrespondenceScheme X'.cx w j)
    (J : HeckeCorrespondenceScheme X.cx w j) (δ : b.D.G) {Y : SmallScheme₄} (ι : Y ⟶ J'.C) (mW : Y ⟶ J.C) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : b.O₀ →+* Ω), Function.Injective s →
    ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ (t : Sp Ω ⟶ Y) (p p' q q' : InfiniteLevelPoint b.D (s.comp b.s₀)),
      IsPt J' s (lw.inc g) (t ≫ ι) p p' → Rel δ p q → Rel δ p' q' → IsPt J s (lw.inc g) (t ≫ mW) q q'
end

end IsogenyChartGluing
end IwahoriModel
end
end
