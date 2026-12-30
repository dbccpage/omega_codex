import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.FieldExtensionPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.SubgroupSchemeMap
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace IwahoriCellOpenSets
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount IwahoriDegreeMonotone IwahoriBaseDatum

variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪}

theorem uq_comp_structureMap {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (x : M.A.SpecialFibrePoints₂) :
    M.uq x ≫ X.toXL₀.f = _root_.UnitaryShimuraModels.spm c.sκ := by
  show (x.1 ≫ M.b) ≫ X.toXL₀.f = _
  rw [Category.assoc, M.sq.w, ← Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem jump_mono {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {W W' : Subs u} (h : W ≤ W') (b : Ixh) :
    Jmp W b → Jmp W' b := fun ⟨y, hy, r⟩ => ⟨y, h hy, r⟩

def pat (I : c.ι → Finset Ixh) : c.ι → Finset ℕ × Finset ℕ :=
  fun a => ((I a).image Fin.val, Finset.range (2 * Rank.r) \ (I a).image Fin.val)

theorem le_W (B : Base c ν) (p : B.R.P) (a : c.ι) : B.R.W₁ p a ≤ B.R.W₂ p a := by
  by_cases h : c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction (B.R.u p))
  · exact le_of_eq (B.hW.ord p a h).1
  · exact (B.hW.non p a h).1

theorem hasType_pattern_iff_hasJumpPatternOn (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (B : Base c ν) (I : c.ι → Finset Ixh) (p : B.R.P) :
    HasStepTypesAtClosedPoint B.X (pat I) (B.M.uq (B.pt p).red) ↔ ∀ a, HasJumpPatternOn (fun _ => True) (tyW (I a)) (B.R.W₁ p a) (B.R.W₂ p a) := by
  obtain ⟨K⟩ := (hm.chainExists c (fun _ => jA) B.X c.κ c.sκ (admissible_allVertices _)).1 _ (uq_comp_structureMap B.M _)
  have typ := hp.stepTypesFromSubspaces₂ c B.R (fun _ => jA) B.X B.M B.pt (admissible_allVertices _) B.hM p
  have hj : ∀ b : Ixh, b.val ∈ (jA : Finset ℕ) ∧ b.val + 1 ∈ (jA : Finset ℕ) := fun b =>
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  constructor
  · intro h a b _
    have hK := h K a
    by_cases hb : b ∈ I a
    · have h1 : Jmp (B.R.W₁ p a) b :=
        ((typ K a b (hj b).1 (hj b).2).2).1 (hK.1 b.val (Finset.mem_image_of_mem _ hb))
      simp only [tyW, if_pos hb]
      exact ⟨iff_of_true h1 trivial, iff_of_true (jump_mono (le_W B p a) b h1) (by decide)⟩
    · have h2 : ¬ Jmp (B.R.W₂ p a) b := ((typ K a b (hj b).1 (hj b).2).1).1 (hK.2 b.val (by
        simp only [pat, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, not_exists, not_and]
        exact ⟨b.2, fun b' hb' e => hb (Fin.ext e ▸ hb')⟩))
      simp only [tyW, if_neg hb]
      exact ⟨iff_of_false (fun h1 => h2 (jump_mono (le_W B p a) b h1)) (by decide), iff_of_false h2 (by decide)⟩
  · intro h K' a
    have typ' := typ K' a
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      refine ((typ' b' (hj b').1 (hj b').2).2).2 ?_
      exact ((h a b' trivial).1).2 (by simp [tyW, hb'])
    · simp only [pat, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hb
      let b' : Ixh := ⟨b, hb.1⟩
      have hb' : b' ∉ I a := fun m => hb.2 b' m rfl
      refine ((typ' b' (hj b').1 (hj b').2).1).2 ?_
      intro hJ
      have := ((h a b' trivial).2).1 hJ
      simp [tyW, hb'] at this

theorem card_lt (N m : ℕ) : (Finset.univ.filter fun b : Fin N => b.val < m).card = min m N := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have : (Finset.univ.filter fun b : Fin N => b.val < m).image Fin.val = Finset.range (min m N) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact lt_min hb b.2
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx (min_le_right _ _)⟩, lt_of_lt_of_le hx (min_le_left _ _), rfl⟩
  rw [this, Finset.card_range]

theorem limOf (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hw : WordsAndTubes) (B : Base c ν) (I : c.ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r)
    (V : B.X.C.Opens) (hV : IsCell B.X (pat I) V) : B.Δ.Lim c.dm (cellDegreeVector I) (B.M.b ⁻¹ᵁ V) := by
  have okT : OkT (fun _ : c.ι => jA) (pat I) := fun a => by
    refine ⟨Finset.disjoint_sdiff, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · refine Finset.union_sdiff_of_subset fun x hx => ?_
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 b.2
    · show ((I a).image Fin.val).card = _
      rw [Finset.card_image_of_injective _ Fin.val_injective, hI]
  refine hp.limP c _ B.X B.M ν (InnerVertexIndex c.ι) B.Δ (cellDegreeVector I) V B.hν B.hF
    (hm.cellSmooth c _ B.X (pat I) V (admissible_allVertices _) okT hV).1 hV.1 fun y => ?_
  obtain ⟨p, rfl⟩ := B.hs y
  rw [hV.2 _ (uq_comp_structureMap B.M _), hasType_pattern_iff_hasJumpPatternOn hm hp B I p]
  have hW := ((hw c.E c.ι c.v c.L.l (B.T hp)).2.2.2.2.2.2.2.2.2.2 p I hI).1
  exact hW.symm.trans (forall_congr' fun j => by rw [tow_deg B.R B.pt B.Δ B.hW _ p j])

theorem cellsY (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hw : WordsAndTubes) (B : Base c ν) :
    ∃ Y : (InnerVertexIndex c.ι → ℕ) → B.M.A.M.Opens, (∀ d ∈ cells c.ι, B.Δ.Lim c.dm d (Y d)) ∧
      ∃ V, IsCell B.X (extP c.ι) V ∧ Y (dMax c.ι) = B.M.b ⁻¹ᵁ V := by
  have hV : ∀ I : c.ι → Finset Ixh, ∃ V, IsCell B.X (pat I) V := fun I =>
    hm.cellEx c _ B.X (pat I) (admissible_allVertices _) fun a b hb => by
      have : b < 2 * Rank.r := by
        rcases Finset.mem_union.1 hb with h | h
        · obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 h; exact b'.2
        · exact Finset.mem_range.1 (Finset.mem_sdiff.1 h).1
      exact ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  choose V hV using hV
  have hI : ∀ d ∈ cells c.ι, ∃ I : c.ι → Finset Ixh, (∀ a, (I a).card = Rank.r) ∧ cellDegreeVector I = d := fun d hd => by
    obtain ⟨I, hI, e⟩ := Finset.mem_image.1 hd
    exact ⟨I, (Finset.mem_filter.1 hI).2, e⟩
  choose! Ic hIc hIce using hI
  let I₀ : c.ι → Finset Ixh := fun _ => Finset.univ.filter fun b => b.val < Rank.r
  have hI₀ : ∀ a, (I₀ a).card = Rank.r := fun a => by
    rw [card_lt]; exact min_eq_left (by omega)
  have hp₀ : pat I₀ = extP c.ι := by
    funext a
    refine Prod.ext ?_ ?_
    · ext x; simp only [pat, I₀, extP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    · ext x; simp only [pat, I₀, extP, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_range, Finset.mem_Ico, not_exists, not_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by_contra fun h => h2 ⟨x, h1⟩ (by simpa using h) rfl, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun b hb e => by rw [← e] at h1; omega⟩
  have hd₀ : cellDegreeVector I₀ = dMax c.ι := by
    funext j
    simp only [cellDegreeVector, I₀, dMax, Finset.filter_filter]
    have e : (Finset.univ.filter fun a : Ixh => a.val < Rank.r ∧ a.val < j.2.val + 1) =
        Finset.univ.filter fun a : Ixh => a.val < min (j.2.val + 1) Rank.r := by
      ext b; simp [lt_min_iff, and_comm]
    rw [e, card_lt]
    exact min_eq_left (le_trans (min_le_right _ _) (by omega))
  refine ⟨fun d => if d = dMax c.ι then B.M.b ⁻¹ᵁ V I₀ else B.M.b ⁻¹ᵁ V (Ic d), fun d hd => ?_,
    V I₀, hp₀ ▸ hV I₀, if_pos rfl⟩
  by_cases h : d = dMax c.ι
  · simp only [if_pos h]; rw [h, ← hd₀]; exact limOf hm hp hw B I₀ hI₀ _ (hV I₀)
  · simp only [if_neg h]
    have := limOf hm hp hw B (Ic d) (hIc d hd) _ (hV (Ic d))
    rw [hIce d hd] at this
    exact this

end IwahoriCellOpenSets
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels (Sp spm)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace ParahoricDegreeMonotone
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount IwahoriDegreeMonotone IwahoriBaseDatum

variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪}

abbrev parahoricVertices (i : InnerVertexIndex c.ι) : c.ι → Finset ℕ := fun a' => if a' = i.1 then jP (i.2.val + 1) else jA

theorem parahoricVertices_self (i : InnerVertexIndex c.ι) : parahoricVertices i i.1 = jP (i.2.val + 1) := if_pos rfl
theorem parahoricVertices_of_ne (i : InnerVertexIndex c.ι) {a : c.ι} (h : a ≠ i.1) : parahoricVertices i a = jA := if_neg h

theorem admissible_parahoricVertices (i : InnerVertexIndex c.ι) : OkJ (parahoricVertices i) := fun a => by
  have := i.2.2
  by_cases h : a = i.1
  · rw [h, parahoricVertices_self]
    exact ⟨by simp, by simp; omega, Finset.erase_subset _ _⟩
  · rw [parahoricVertices_of_ne i h]; exact admissible_allVertices c.ι a

theorem vertexSet_subset_allVertices {Jf : c.ι → Finset ℕ} (hJ : OkJ Jf) : sJ Jf ⊆ sJ (fun _ : c.ι => jA) :=
  fun x hx => ⟨hx.1, hx.2.1, (hJ x.1).2.2 hx.2.2⟩

theorem sJ_subset_SIw (Jf : c.ι → Finset ℕ) : sJ Jf ⊆ SIw c.ι := fun _ hx => ⟨hx.1, hx.2.1⟩

theorem vtx_mem_sJ_parahoricVertices (i : InnerVertexIndex c.ι) (j : {j : InnerVertexIndex c.ι // j ≠ i}) : indexVertex j.1 ∈ sJ (parahoricVertices i) := by
  have h0 := vtx_mem_sJ_const c j.1
  refine ⟨h0.1, h0.2.1, ?_⟩
  by_cases h : j.1.1 = i.1
  · show j.1.2.val + 1 ∈ parahoricVertices i j.1.1
    rw [h, parahoricVertices_self]
    refine Finset.mem_erase.2 ⟨fun e => j.2 (Prod.ext h (Fin.ext (by omega))), h0.2.2⟩
  · show j.1.2.val + 1 ∈ parahoricVertices i j.1.1
    rw [parahoricVertices_of_ne i h]; exact h0.2.2

def restrictChains {Jf : c.ι → Finset ℕ} (hJ : OkJ Jf) {X : FlagLevelScheme c (sJ fun _ => jA)} {X' : FlagLevelScheme c (sJ Jf)} (m : X.C ⟶ X'.C)
    (hπ : m ≫ X'.π = X.π) (hpr : ∀ x hx, m ≫ X'.pr x hx = X.pr x (vertexSet_subset_allVertices hJ hx)) {T : Type} [CommRing T]
    {s : c.O₀ →+* T} {z : Sp T ⟶ X.C} (K : IsogenyChainsAtPoint (Jf := fun _ => jA) X s z) : IsogenyChainsAtPoint X' s (z ≫ m) where
  u := K.u
  hu := by rw [Category.assoc, hπ]; exact K.hu
  C a := { y := (K.C a).y, pol := (K.C a).pol, hgt := (K.C a).hgt, bot := (hJ a).1, top := (hJ a).2.1
           typ := fun b hb => (K.C a).typ b ((hJ a).2.2 hb)
           dv := fun b hb b' hb' => (K.C a).dv b ((hJ a).2.2 hb) b' ((hJ a).2.2 hb') }
  rep x hx := by
    rw [Category.assoc, hpr]; exact K.rep x (vertexSet_subset_allVertices hJ hx)
  fr E hE := ⟨(K.fr E hE).1, fun a b hb => (K.fr E hE).2 a b ((hJ a).2.2 hb)⟩

theorem locallyOfFiniteType_structure_map {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) : LocallyOfFiniteType X.toXL₀.f := by
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have := X.isProperProj
  show LocallyOfFiniteType (X.π ≫ c.S.f); infer_instance

theorem up_f {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (y : M.A.Pt) :
    M.up y ≫ X.toXL₀.f = spm c.r := by
  rw [ModelBaseChange₃.up, Category.assoc, M.sq.w, ← Category.assoc, y.2, Category.id_comp]

structure Par (B : Base c ν) (i : InnerVertexIndex c.ι) : Type 2 where
  X : FlagLevelScheme c (sJ (parahoricVertices i))
  M : ModelBaseChange₃ c.toCy X.toXL₀.f
  qp : M.A.QP
  p : NearbyCycles.Cov B.M.A M.A
  pt : B.R.P → M.A.Pt
  hM : B.R.IsPtM M pt
  hs : Function.Surjective pt
  hi : ∀ q a, ∀ k ∈ c.lv (sJ (parahoricVertices i)) a, pt (B.R.mv q a k) = pt q
  hl : ∀ x : M.A.SpecialFibrePoints₂, ∃ y : M.A.Pt, y.red = x
  Δ : NearbyCycles.DegreeFunctions ν M.A {j : InnerVertexIndex c.ι // j ≠ i}
  hF : LocalFunctionsComeFromModel M Δ
  deg_p : ∀ j (y : B.M.A.Pt), Δ.deg j (y.map p.π p.ov) = B.Δ.deg j.1 y
  pt_p : ∀ q, pt q = (B.pt q).map p.π p.ov

theorem par_ex (hd : DK) (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (B : Base c ν) (i : InnerVertexIndex c.ι) : Nonempty (Par B i) := by
  obtain ⟨X⟩ := hm.levelModelExists c (sJ (parahoricVertices i)) (sJ_subset_SIw _)
  obtain ⟨M, qp⟩ := (hm.modelBaseChangeExists₂ c).2.1 _ X
  obtain ⟨pt, hM, hs, hi, hl⟩ := hp.ptS c B.R _ X M (sJ_subset_SIw _)
  obtain ⟨Δ, hΔ, hF⟩ := hm.degreesExist c (parahoricVertices i) X M ν {j : InnerVertexIndex c.ι // j ≠ i} (fun j => indexVertex j.1) (vtx_mem_sJ_parahoricVertices i)
  obtain ⟨m, p, hπ, hpr, hb⟩ := (hm.modelBaseChangeExists₂ c).2.2.2.1 _ _ B.X X (vertexSet_subset_allVertices (admissible_parahoricVertices i)) B.M M
  have hup : ∀ y : B.M.A.Pt, M.up (y.map p.π p.ov) = B.M.up y ≫ m := fun y => by
    show (y.1 ≫ p.π) ≫ M.b = (y.1 ≫ B.M.b) ≫ m
    rw [Category.assoc, hb, Category.assoc]
  refine ⟨⟨X, M, qp, p, pt, hM, hs, hi, hl, Δ, hF, fun j y => ?_, fun q => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hd.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
    have := locallyOfFiniteType_structure_map B.X
    obtain ⟨T, _, _, _, ρ, s, z, -, -, hρs, hz, hzf⟩ := hm.dvrPoint c.toCy B.X.C B.X.toXL₀.f (B.M.up y) (up_f B.M y)
    obtain ⟨K⟩ := (hm.chainExists c (fun _ => jA) B.X T s (admissible_allVertices _)).1 z hzf
    obtain ⟨⟨F⟩, hF⟩ := K.fr E hE
    obtain ⟨F'⟩ := hF (indexVertex j.1).1 (indexVertex j.1).2 (vtx_mem_sJ_const c j.1).2.2
    have hδ : IsDifferentialDetAt (E.map s) (c.w (indexVertex j.1).1) ((K.C (indexVertex j.1).1).y (indexVertex j.1).2).f _ := ⟨F, F', rfl⟩
    rw [B.hΔ E hE T ρ s z K y j.1 _ hρs hz hδ]
    exact hΔ E hE T ρ s (z ≫ m) (restrictChains (admissible_parahoricVertices i) m hπ hpr K) _ j _ hρs (by rw [hup, ← hz, Category.assoc]) hδ
  · refine MarkedPointToModelPoint.pt_ext X M ?_ ?_
    · rw [hup, (hM q).1, Category.assoc, hπ, (B.hM q).1]
    · refine MarkedPointToModelPoint.gen_eq hm X (sJ_subset_SIw _) (MarkedPointToModelPoint.one_mem_KS₂ _) (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one _) (hM q).2 ?_
      obtain ⟨h1, h2⟩ := (B.hM q).2
      rw [hup]
      refine ⟨?_, fun x hx => ?_⟩
      · simpa only [Category.assoc, hπ] using h1
      · simpa only [Category.assoc, hpr] using h2 x (vertexSet_subset_allVertices (admissible_parahoricVertices i) hx)

variable (hp : PointHypotheses₃) {B : Base c ν} {i : InnerVertexIndex c.ι} (P : Par B i)

abbrev Par.L : IntegralPointsOfModel (B.T hp) (levelForgettingVertex i) P.M.A :=
  lay B.R B.pt B.Δ B.hW _ (σ := levelForgettingVertex i) (setOf_mem_sJ_eq_sigP i) P.pt P.hs P.hi P.hl

theorem rdP : (P.L hp).ReductionInvariance i.1 :=
  rd_lay B.R B.pt B.Δ B.hW _ (setOf_mem_sJ_eq_sigP i) P.pt P.hs P.hi P.hl hp (admissible_parahoricVertices i) P.hM i.1 (fun _ h => parahoricVertices_of_ne i h)
    (Or.inr ⟨i.2.val + 1, by omega, by have := i.2.2; omega, parahoricVertices_self i⟩)

theorem exists_parahoric_correspondence_count (hm : ModelSchemeHypotheses) (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    ∃ Γ : NearbyCycles.ModelCorrespondence P.M.A P.M.A, (P.L hp).Cnt Γ a ((B.T hp).lm a j) := by
  by_cases h : j = 0
  · have e : (B.T hp).lm a j = 1 := by
      show lam _ _ _ j = 1
      rw [h]; exact lam_zero _ _ _
    obtain ⟨Γ, hu⟩ := (hm.modelBaseChangeExists₂ c).2.2.2.2.2 P.M.A
    have hf : ∀ p, ∀ k ∈ (B.T hp).lev a (levelForgettingVertex i a),
        Finsupp.single (P.pt (B.R.mv p a k)) (1 : ℤ) = Finsupp.single (P.pt (B.R.mv p a 1)) 1 := by
      intro p k hk
      rw [mv_one]
      exact congrArg (fun q => Finsupp.single q (1 : ℤ)) ((P.L hp).inv p a k hk)
    refine ⟨Γ, fun p => ?_, fun p => ?_, fun p y' hy => ?_⟩
    · rw [hu.1, LinearMap.id_apply, e]
      refine (dcOp_one_apply_one _ (fun x => Finsupp.single (P.pt (B.R.mv p a x)) (1 : ℤ)) (hf p)).trans ?_ |>.symm
      exact congrArg (fun q => Finsupp.single (P.pt q) (1 : ℤ)) (mv_one B.R (p : B.R.P) a)
    · rw [hu.2.1, LinearMap.id_apply, e, inv_one]
      refine (dcOp_one_apply_one _ (fun x => Finsupp.single (P.pt (B.R.mv p a x)) (1 : ℤ)) (hf p)).trans ?_ |>.symm
      exact congrArg (fun q => Finsupp.single (P.pt q) (1 : ℤ)) (mv_one B.R (p : B.R.P) a)
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [(hu.2.2.1 _ _).1 hy, e, one_mul]
      exact (congrArg P.pt (mv_one B.R p a)).symm
  · have h1 : 1 ≤ j := by omega
    have hT := ((hm.grpM c).1 a j hj).2
    obtain ⟨γ⟩ := hm.correspondenceModelExists c _ _ P.X P.X a j hj (sJ_subset_SIw _) (sJ_subset_SIw _) h1 _ hT
    obtain ⟨Γ, hΓ⟩ := (hm.modelBaseChangeExists₂ c).2.2.1 _ _ P.X P.X a j hj _ γ P.M P.M
    exact ⟨Γ, cnt_lay_of_correspondenceBaseChange B.R B.pt B.Δ B.hW _ (setOf_mem_sJ_eq_sigP i) P.pt P.hs P.hi P.hl hp (sJ_subset_SIw _) P.hM a j hj _ γ Γ h1 hT hΓ⟩

include hp in
theorem monoB (hm : ModelSchemeHypotheses) (q : B.R.P) (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) (k : InnerVertexIndex c.ι) :
    B.Δ.deg k (B.pt q) ≤ B.Δ.deg k (B.pt (B.R.mv q a (c.lm a j))) := by
  rw [deg_eq_extendedDegree_succ, deg_eq_extendedDegree_succ]
  have hmo := hp.monoP c B.R B.X B.M B.pt ν B.Δ B.hν B.hM B.hΔ q a
  by_cases ha : k.1 = a
  · rw [ha]; exact ((hmo.1 j hj).1 _)
  by_cases h0 : j = 0
  · have e : c.lm a j = 1 := by
      show lam _ _ _ j = 1
      rw [h0]; exact lam_zero _ _ _
    rw [e, mv_one]
  · exact le_of_eq ((hmo.2 j (by omega) hj _ ((hm.grpM c).1 a j hj).2 k.1 ha _).symm)

theorem monoPar (hm : ModelSchemeHypotheses) (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) (Γ : NearbyCycles.ModelCorrespondence P.M.A P.M.A)
    (hΓ : (P.L hp).Cnt Γ a ((B.T hp).lm a j)) (k : {j : InnerVertexIndex c.ι // j ≠ i}) (y' y : P.M.A.Pt) (h : Γ.Rel y' y) :
    P.Δ.deg k y ≤ P.Δ.deg k y' := by
  obtain ⟨q, rfl⟩ := P.hs y
  obtain ⟨u, hu, e⟩ := hΓ.rel q y' h
  have e1 : P.pt (B.R.mv q a u) = P.pt q := (P.L hp).inv q a u hu
  have e2 : y' = P.pt (B.R.mv (B.R.mv q a u) a (c.lm a j)) := by rw [← mv_mul]; exact e
  rw [e2, ← e1, P.pt_p, P.pt_p, P.deg_p, P.deg_p]
  exact monoB hp hm _ a j hj k.1

end ParahoricDegreeMonotone
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels (Sp spm)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace OffBlockPattern
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount IwahoriDegreeMonotone IwahoriBaseDatum IwahoriCellOpenSets ParahoricDegreeMonotone

variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪}

def Keep (i : InnerVertexIndex c.ι) (a : c.ι) (b : ℕ) : Prop := a = i.1 → b ≠ i.2.val ∧ b ≠ i.2.val + 1

def patternOffBlock (i : InnerVertexIndex c.ι) (I : c.ι → Finset Ixh) : c.ι → Finset ℕ × Finset ℕ :=
  fun a => ((pat I a).1.filter (Keep i a), (pat I a).2.filter (Keep i a))

theorem mem_pattern_fst (I : c.ι → Finset Ixh) (a : c.ι) (b : ℕ) : b ∈ (pat I a).1 ↔ ∃ h : b < 2 * Rank.r, ⟨b, h⟩ ∈ I a := by
  simp only [pat, Finset.mem_image]
  exact ⟨fun ⟨b', h, e⟩ => e ▸ ⟨b'.2, h⟩, fun ⟨h, m⟩ => ⟨_, m, rfl⟩⟩

theorem mem_pattern_snd (I : c.ι → Finset Ixh) (a : c.ι) (b : ℕ) : b ∈ (pat I a).2 ↔ ∃ h : b < 2 * Rank.r, ⟨b, h⟩ ∉ I a := by
  have := mem_pattern_fst I a b
  show b ∈ Finset.range (2 * Rank.r) \ (pat I a).1 ↔ _
  rw [Finset.mem_sdiff, this, Finset.mem_range]
  exact ⟨fun ⟨h, n⟩ => ⟨h, fun m => n ⟨h, m⟩⟩, fun ⟨h, n⟩ => ⟨h, fun ⟨_, m⟩ => n m⟩⟩

theorem keep_mem (i : InnerVertexIndex c.ι) (a : c.ι) (b : ℕ) (hb : b < 2 * Rank.r) (hk : Keep i a b) :
    b ∈ parahoricVertices i a ∧ b + 1 ∈ parahoricVertices i a := by
  by_cases h : a = i.1
  · have := hk h
    rw [h, parahoricVertices_self]
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  · rw [parahoricVertices_of_ne i h]
    simp only [Finset.mem_range]; omega

theorem admissible_patternOffBlock (i : InnerVertexIndex c.ι) (I : c.ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r)
    (hA : AtB (tyW (I i.1)) (i.2.val + 1) 2 0) : OkT (parahoricVertices i) (patternOffBlock i I) := fun a => by
  have hi := i.2.2
  have hc : (pat I a).1.card = Rank.r := by
    show ((I a).image Fin.val).card = _
    rw [Finset.card_image_of_injective _ Fin.val_injective, hI]
  have hu : (pat I a).1 ∪ (pat I a).2 = Finset.range (2 * Rank.r) :=
    Finset.union_sdiff_of_subset fun x hx => Finset.mem_range.2 ((mem_pattern_fst I a x).1 hx).1
  refine ⟨Finset.disjoint_filter_filter Finset.disjoint_sdiff, ?_⟩
  by_cases h : a = i.1
  · refine Or.inr ⟨i.2.val, by omega, by rw [h, parahoricVertices_self], ?_, ?_⟩
    · show (pat I a).1.filter _ ∪ (pat I a).2.filter _ = _
      rw [← Finset.filter_union, hu]
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Keep, h, forall_const]
      tauto
    · have h1 : i.2.val + 1 ∈ (pat I a).1 := (mem_pattern_fst I a _).2 ⟨by omega, by
        have := (hA ⟨i.2.val + 1, by omega⟩).2 rfl
        rw [h]; by_contra n; simp [tyW, n] at this⟩
      have h2 : i.2.val ∉ (pat I a).1 := fun m => by
        obtain ⟨l, m⟩ := (mem_pattern_fst I a _).1 m
        have := (hA ⟨i.2.val, l⟩).1 rfl
        rw [h] at m; simp [tyW, m] at this
      have e : (patternOffBlock i I a).1 = (pat I a).1.erase (i.2.val + 1) := by
        ext x
        simp only [patternOffBlock, Finset.mem_filter, Finset.mem_erase, Keep]
        exact ⟨fun ⟨m, k⟩ => ⟨(k h).2, m⟩, fun ⟨n, m⟩ => ⟨m, fun _ => ⟨fun e => h2 (e ▸ m), n⟩⟩⟩
      rw [e, Finset.card_erase_add_one h1, hc]
  · have e : ∀ s : Finset ℕ, s.filter (Keep i a) = s := fun s => Finset.filter_true_of_mem fun _ _ e => absurd e h
    refine Or.inl ⟨parahoricVertices_of_ne i h, ?_, ?_⟩
    · show (pat I a).1.filter _ ∪ (pat I a).2.filter _ = _
      rw [e, e, hu]
    · show ((pat I a).1.filter _).card = _
      rw [e, hc]

variable {B : Base c ν} {i : InnerVertexIndex c.ι} (P : Par B i)

theorem hasType_patternOffBlock_iff (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (I : c.ι → Finset Ixh) (p : B.R.P) :
    HasStepTypesAtClosedPoint P.X (patternOffBlock i I) (P.M.uq (P.pt p).red) ↔
      ∀ a, HasJumpPatternOn (fun b => Keep i a b.val) (tyW (I a)) (B.R.W₁ p a) (B.R.W₂ p a) := by
  obtain ⟨K⟩ := (hm.chainExists c (parahoricVertices i) P.X c.κ c.sκ (admissible_parahoricVertices i)).1 _ (uq_comp_structureMap P.M (P.pt p).red)
  have typ := hp.stepTypesFromSubspaces₂ c B.R (parahoricVertices i) P.X P.M P.pt (admissible_parahoricVertices i) P.hM p
  constructor
  · intro h a b hk
    have hK := h K a
    have hj := keep_mem i a b.val b.2 hk
    by_cases hb : b ∈ I a
    · have h1 : Jmp (B.R.W₁ p a) b := ((typ K a b hj.1 hj.2).2).1
        (hK.1 b.val (Finset.mem_filter.2 ⟨(mem_pattern_fst I a _).2 ⟨b.2, hb⟩, hk⟩))
      simp only [tyW, if_pos hb]
      exact ⟨iff_of_true h1 trivial, iff_of_true (jump_mono (le_W B p a) b h1) (by decide)⟩
    · have h2 : ¬ Jmp (B.R.W₂ p a) b := ((typ K a b hj.1 hj.2).1).1
        (hK.2 b.val (Finset.mem_filter.2 ⟨(mem_pattern_snd I a _).2 ⟨b.2, hb⟩, hk⟩))
      simp only [tyW, if_neg hb]
      exact ⟨iff_of_false (fun h1 => h2 (jump_mono (le_W B p a) b h1)) (by decide), iff_of_false h2 (by decide)⟩
  · intro h K' a
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨m, hk⟩ := Finset.mem_filter.1 hb
      obtain ⟨l, m⟩ := (mem_pattern_fst I a b).1 m
      have hj := keep_mem i a b l hk
      refine ((typ K' a ⟨b, l⟩ hj.1 hj.2).2).2 ?_
      exact ((h a ⟨b, l⟩ hk).1).2 (by simp [tyW, m])
    · obtain ⟨m, hk⟩ := Finset.mem_filter.1 hb
      obtain ⟨l, m⟩ := (mem_pattern_snd I a b).1 m
      have hj := keep_mem i a b l hk
      refine ((typ K' a ⟨b, l⟩ hj.1 hj.2).1).2 fun hJ => ?_
      have := ((h a ⟨b, l⟩ hk).2).1 hJ
      simp [tyW, m] at this

theorem exists_isCell_patternOffBlock (hm : ModelSchemeHypotheses) (I : c.ι → Finset Ixh) : ∃ V, IsCell P.X (patternOffBlock i I) V :=
  hm.cellEx c _ P.X (patternOffBlock i I) (admissible_parahoricVertices i) fun a b hb => by
    rcases Finset.mem_union.1 hb with h | h
    · obtain ⟨m, hk⟩ := Finset.mem_filter.1 h
      exact keep_mem i a b ((mem_pattern_fst I a b).1 m).1 hk
    · obtain ⟨m, hk⟩ := Finset.mem_filter.1 h
      exact keep_mem i a b ((mem_pattern_snd I a b).1 m).1 hk

theorem limOfP (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hw : WordsAndTubes) (I : c.ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r)
    (hA : AtB (tyW (I i.1)) (i.2.val + 1) 2 0) (V : P.X.C.Opens) (hV : IsCell P.X (patternOffBlock i I) V) :
    P.Δ.Lim c.dm (fun j => cellDegreeVector I j.1) (P.M.b ⁻¹ᵁ V) := by
  refine hp.limP c _ P.X P.M ν _ P.Δ _ V B.hν P.hF
    (hm.cellSmooth c _ P.X (patternOffBlock i I) V (admissible_parahoricVertices i) (admissible_patternOffBlock i I hI hA) hV).1 hV.1 fun y => ?_
  obtain ⟨p, rfl⟩ := P.hs y
  rw [hV.2 _ (uq_comp_structureMap P.M _), hasType_patternOffBlock_iff P hm hp I p]
  have hW := (((hw c.E c.ι c.v c.L.l (B.T hp)).2.2.2.2.2.2.2.2.2.2 p I hI).2.2 i hA).1
  have e : ∀ j : {j : InnerVertexIndex c.ι // j ≠ i}, P.Δ.deg j (P.pt p) = (B.T hp).dg p j.1.1 (j.1.2.val + 1) := fun j => by
    rw [P.pt_p, P.deg_p, tow_deg B.R B.pt B.Δ B.hW _ p j.1]
  simp only [e]
  refine Iff.trans ?_ (hW.symm.trans ⟨fun H j => H j.1 j.2, fun H j hj => H ⟨j, hj⟩⟩)
  constructor
  · intro H
    exact ⟨fun a ha b _ => H a b fun e => absurd e ha, fun b hb => H i.1 b fun _ => ⟨fun e => hb.1 (by omega), hb.2⟩⟩
  · rintro ⟨H₁, H₂⟩ a b hb
    by_cases ha : a = i.1
    · subst ha
      exact H₂ b ⟨fun e => (hb rfl).1 (by omega), (hb rfl).2⟩
    · exact H₁ a ha b trivial

theorem word_ex (i : InnerVertexIndex c.ι) : ∃ I : c.ι → Finset Ixh, (∀ a, (I a).card = Rank.r) ∧
    AtB (tyW (I i.1)) (i.2.val + 1) 2 0 := by
  have hi := i.2.2
  have hr := Rank.pos (self := inferInstance)
  let b₀ : Ixh := ⟨i.2.val, by omega⟩
  let b₁ : Ixh := ⟨i.2.val + 1, by omega⟩
  have hne : b₀ ≠ b₁ := fun e => by have := congrArg Fin.val e; simp [b₀, b₁] at this
  have hc : Rank.r - 1 ≤ ((Finset.univ.erase b₁).erase b₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hs, hcs⟩ := Finset.exists_subset_card_eq hc
  have n₀ : b₀ ∉ s := fun m => (Finset.mem_erase.1 (hs m)).1 rfl
  have n₁ : b₁ ∉ s := fun m => (Finset.mem_erase.1 (Finset.mem_erase.1 (hs m)).2).1 rfl
  refine ⟨fun _ => insert b₁ s, fun _ => by rw [Finset.card_insert_of_notMem n₁, hcs]; omega, fun b => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have : b = b₀ := Fin.ext (by simp only [b₀]; omega)
    rw [this]; simp [tyW, n₀, hne]
  · have : b = b₁ := Fin.ext e
    rw [this]; simp [tyW]

theorem at_red (q : B.R.P) : c.cx.IsObjectAtPoint c.sκ (P.M.uq (P.pt q).red ≫ P.X.π) (B.R.u q) := by
  have h : (B.R.pt q).red.1 ≫ c.A.i = spm (residue c.𝒪) ≫ (B.R.pt q).1 := c.A.sqs.lift_fst _ _ _
  have e : P.M.uq (P.pt q).red ≫ P.X.π = (B.R.pt q).red.1 ≫ c.toCy.ia := by
    have e1 : P.M.uq (P.pt q).red = spm (residue c.𝒪) ≫ P.M.up (P.pt q) := Category.assoc _ _ _
    rw [e1, Category.assoc, (P.hM q).1, Cy.ia, ← Category.assoc, ← Category.assoc, h]
  rw [e]; exact B.R.holds_at_field q

theorem non_iff (q : B.R.P) (a : c.ι) : ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction (B.R.u q)) ↔ B.R.W₁ q a ≠ B.R.W₂ q a := by
  refine ⟨fun h e => ?_, fun h o => h (B.hW.ord q a o).1⟩
  have := B.hW.non q a h
  rw [e] at this; omega

theorem nonempty_parahoricLevel (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hw : WordsAndTubes) (B : Base c ν) (i : InnerVertexIndex c.ι) :
    Nonempty (ParahoricLevelData ν c.dm B.Δ (B.L hp) i) := by
  obtain ⟨P⟩ := par_ex hd hm hp B i
  have hi := i.2.2
  choose Γ hΓ using exists_parahoric_correspondence_count hp P hm
  choose V hV using exists_isCell_patternOffBlock P hm
  have hI : ∀ d, Swb d i → ∃ I : c.ι → Finset Ixh, (∀ a, (I a).card = Rank.r) ∧ d = cellDegreeVector I ∧
      AtB (tyW (I i.1)) (i.2.val + 1) 2 0 := fun d hd => by
    obtain ⟨I, h1, h2, h3, -⟩ := (hw c.E c.ι c.v c.L.l (B.T hp)).2.2.2.2.2.2.1 d i hd
    exact ⟨I, h1, h2, h3⟩
  choose! Ic hIc hIe hIA using hI
  obtain ⟨I₀, hI₀, hA₀⟩ := word_ex i
  obtain ⟨Z, clZ, Zs, hZ, -⟩ := hm.zLoc c _ P.X _ (V I₀) P.M i.1 i.2.val (admissible_parahoricVertices i) (admissible_patternOffBlock i I₀ hI₀ hA₀) (hV I₀)
    (parahoricVertices_self i) (by omega)
  refine ⟨{
    XP := P.M.A, qp := P.qp, p := P.p, ΔP := P.Δ, deg_p := P.deg_p, LP := P.L hp, pt_p := P.pt_p, rd := rdP hp P
    UP := fun g => g.elim (Γ i.1 (i.2.val + 1) (by omega)) fun g => Γ g.1.1 g.1.2.val (by have := g.1.2.2; omega)
    mono := fun g j y' y hr => ?_
    cntT := hΓ _ _ _
    cntU := fun g => hΓ _ _ _
    YP := fun d => P.M.b ⁻¹ᵁ V (Ic d)
    lim := fun d hd => ?_
    Z := Z, clZ := clZ, Zs := Zs
    Z_mem := fun q => (hZ _ _ (at_red P q)).trans (non_iff q i.1)
    Z_loc := fun d hd x hx hxZ => ?_ }⟩
  · cases g with
    | none => exact monoPar hp P hm _ _ (by omega) _ (hΓ i.1 (i.2.val + 1) (by omega)) j y' y hr
    | some g =>
      have hg : g.1.2.val ≤ 2 * Rank.r := by have := g.1.2.2; omega
      exact monoPar hp P hm _ _ hg _ (hΓ g.1.1 g.1.2.val hg) j y' y hr
  · have := limOfP P hm hp hw (Ic d) (hIc d hd) (hIA d hd) _ (hV (Ic d))
    rw [← hIe d hd] at this
    exact this
  · obtain ⟨Z', -, -, hZ', hl⟩ := hm.zLoc c _ P.X _ (V (Ic d)) P.M i.1 i.2.val (admissible_parahoricVertices i)
      (admissible_patternOffBlock i _ (hIc d hd) (hIA d hd)) (hV _) (parahoricVertices_self i) (by omega)
    have e : ∀ x : P.M.A.SpecialFibrePoints₂, x.pt ∈ Z ↔ x.pt ∈ Z' := fun x => by
      obtain ⟨u, hu⟩ := (h.objAt c.cx).1 c.κ c.sκ (P.M.uq x ≫ P.X.π) (by rw [Category.assoc]; exact uq_comp_structureMap P.M x)
      exact (hZ x u hu).trans (hZ' x u hu).symm
    obtain ⟨W, f, h1, h2, h3⟩ := hl x hx ((e x).1 hxZ)
    exact ⟨W, f, h1, fun x' hx' => (e x').trans (h2 x' hx'), h3⟩

end OffBlockPattern
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace RotationParahoricLevels
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount IwahoriDegreeMonotone IwahoriBaseDatum MarkedPointToModelPoint

variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪}

theorem chainRotation_mem_heckeSet (hh : LocalHeckeResults) (a : c.ι) : chainRotation (c.v a) c.L.l c.lne ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) (2 * Rank.r - Rank.r) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hT, -⟩ := hh.jumpNormalForm c.E (c.v a) c.L.l c.lne (c.lw a).deg
  have e : 2 * Rank.r - Rank.r = Rank.r := by omega
  rw [e]; exact hT

def rotationCorrespondence (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (X : FlagLevelScheme c (sJ fun _ => jA)) (a : c.ι) :
    HeckeCorrespondenceScheme₃ X X a (2 * Rank.r - Rank.r) (Nat.sub_le _ _) (chainRotation (c.v a) c.L.l c.lne) :=
  Classical.choice (hm.correspondenceModelExists c _ _ X X a _ _ (allVertices_subset_iwahori c) (allVertices_subset_iwahori c) (by have := Rank.pos (self := inferInstance); omega)
    _ (chainRotation_mem_heckeSet hh a))

def modelRotationCorrespondence (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (B : Base c ν) (a : c.ι) : NearbyCycles.ModelCorrespondence B.M.A B.M.A :=
  ((hm.modelBaseChangeExists₂ c).2.2.1 _ _ B.X B.X a _ _ _ (rotationCorrespondence hm hh B.X a) B.M B.M).choose

theorem modelRotationCorrespondence_isBaseChange (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (B : Base c ν) (a : c.ι) :
    IsCorrespondenceBaseChange (rotationCorrespondence hm hh B.X a).toXC₀ B.M B.M (modelRotationCorrespondence hm hh B a) :=
  ((hm.modelBaseChangeExists₂ c).2.2.1 _ _ B.X B.X a _ _ _ (rotationCorrespondence hm hh B.X a) B.M B.M).choose_spec

theorem modelRotationCorrespondence_count (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hh : LocalHeckeResults) (B : Base c ν) (a : c.ι) :
    (B.L hp).Cnt (modelRotationCorrespondence hm hh B a) a (chainRotation (c.v a) c.L.l c.lne) :=
  cnt_lay_of_correspondenceBaseChange B.R B.pt B.Δ B.hW _ setOf_mem_sJ_eq_sAll B.pt B.hs B.hi B.hl hp (allVertices_subset_iwahori c) B.hM a _ _ _ (rotationCorrespondence hm hh B.X a) _
    (by have := Rank.pos (self := inferInstance); omega) (chainRotation_mem_heckeSet hh a) (modelRotationCorrespondence_isBaseChange hm hh B a)

theorem rk_mem (a : c.ι) : (a, Rank.r) ∈ sJ (fun _ : c.ι => jA) := by
  have := Rank.pos (self := inferInstance)
  exact ⟨this, by omega, Finset.mem_range.2 (by omega)⟩

theorem rotation_subgroup_map_eq_proj (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (X : FlagLevelScheme c (sJ fun _ => jA)) (a : c.ι) :
    (rotationCorrespondence hm hh X a).m = (rotationCorrespondence hm hh X a).c₂ ≫ X.pr (a, Rank.r) (rk_mem a) :=
  DeltaRotationPoint.m_eq h hm _ (rk_mem a)

theorem modelRotationCorrespondence_ext (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (B : Base c ν) (a : c.ι) (z z' : (modelRotationCorrespondence hm hh B a).C.SpecialFibrePoints₂)
    (h₂ : z.map (modelRotationCorrespondence hm hh B a).c₂ (modelRotationCorrespondence hm hh B a).o₂ = z'.map (modelRotationCorrespondence hm hh B a).c₂ (modelRotationCorrespondence hm hh B a).o₂)
    (h₁ : z.map (modelRotationCorrespondence hm hh B a).c₁ (modelRotationCorrespondence hm hh B a).o₁ = z'.map (modelRotationCorrespondence hm hh B a).c₁ (modelRotationCorrespondence hm hh B a).o₁) : z = z' := by
  obtain ⟨bb, hsq2, hsq1⟩ := modelRotationCorrespondence_isBaseChange hm hh B a
  have e1 : z.1 ≫ (modelRotationCorrespondence hm hh B a).c₁ = z'.1 ≫ (modelRotationCorrespondence hm hh B a).c₁ := congrArg Subtype.val h₁
  have e2 : z.1 ≫ (modelRotationCorrespondence hm hh B a).c₂ = z'.1 ≫ (modelRotationCorrespondence hm hh B a).c₂ := congrArg Subtype.val h₂
  have f2 : z.1 ≫ bb ≫ (rotationCorrespondence hm hh B.X a).c₂ = z'.1 ≫ bb ≫ (rotationCorrespondence hm hh B.X a).c₂ := by
    rw [hsq2.w, ← Category.assoc, e2, Category.assoc]
  have f1 : z.1 ≫ bb ≫ (rotationCorrespondence hm hh B.X a).c₁ = z'.1 ≫ bb ≫ (rotationCorrespondence hm hh B.X a).c₁ := by
    rw [hsq1.w, ← Category.assoc, e1, Category.assoc]
  have fb : z.1 ≫ bb = z'.1 ≫ bb := by
    refine (rotationCorrespondence hm hh B.X a).ext _ _ _ (by simpa using f1) (by simpa using f2) ?_
    rw [rotation_subgroup_map_eq_proj h hm hh B.X a, ← Category.assoc, ← Category.assoc, Category.assoc z.1, Category.assoc z'.1, f2]
  exact Subtype.ext (hsq2.hom_ext fb e2)

theorem modelRotationCorrespondence_exists_lift (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (B : Base c ν) (a : c.ι) (z : (modelRotationCorrespondence hm hh B a).C.SpecialFibrePoints₂) :
    ∃ y : (modelRotationCorrespondence hm hh B a).C.Pt, y.red = z := by
  obtain ⟨bb, hsq, -⟩ := modelRotationCorrespondence_isBaseChange hm hh B a
  have P : IsPullback bb (modelRotationCorrespondence hm hh B a).C.f ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.toXL₀.f) (_root_.UnitaryShimuraModels.spm c.r) := by
    have := hsq.paste_vert B.M.sq
    rw [(modelRotationCorrespondence hm hh B a).o₂] at this; exact this
  let _ := c.sΩ.toAlgebra
  have : Flat ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.toXL₀.f) := (rotationCorrespondence hm hh B.X a).flat
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have := B.X.isProperProj
  have := (rotationCorrespondence hm hh B.X a).pr₂
  have : LocallyOfFiniteType ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.toXL₀.f) := by
    show LocallyOfFiniteType ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.π ≫ c.S.f); infer_instance
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 inj_sΩ
  have := IwahoriModel.IsogenyCorrespondence.AmbientCorrespondenceLifts.alg_sΩ c.toCy
  have hz : (z.1 ≫ bb) ≫ ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.toXL₀.f) = _root_.UnitaryShimuraModels.spm c.sκ := by
    rw [Category.assoc, P.w, ← Category.assoc, z.2, ← Spec.map_comp]; rfl
  have hg := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 (rotationCorrespondence hm hh B.X a).C _ ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.toXL₀.f) _ _
    (IsPullback.of_hasPullback _ (_root_.UnitaryShimuraModels.spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1
      ((z.1 ≫ bb) (closedPoint _))
  obtain ⟨w, hw1, hw2⟩ := _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl (rotationCorrespondence hm hh B.X a).C ((rotationCorrespondence hm hh B.X a).c₂ ≫ B.X.toXL₀.f) (z.1 ≫ bb) hz hg
  refine ⟨⟨P.lift w (𝟙 _) (by rw [hw1, Category.id_comp]), P.lift_snd _ _ _⟩, Subtype.ext ?_⟩
  show _root_.UnitaryShimuraModels.spm (residue c.𝒪) ≫ P.lift w (𝟙 _) _ = z.1
  refine P.hom_ext ?_ ?_
  · rw [Category.assoc, P.lift_fst]; exact hw2
  · rw [Category.assoc, P.lift_snd, Category.comp_id, z.2]

theorem nonempty_parahoric_level (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hh : LocalHeckeResults) (hw : WordsAndTubes) (B : Base c ν) (i : InnerVertexIndex c.ι) :
    Nonempty (ParahoricLevelData ν c.dm B.Δ (B.L hp) i) :=
  have _ := hh
  OffBlockPattern.nonempty_parahoricLevel h hd hm hp hw B i

end RotationParahoricLevels
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]
namespace ModelSystemConstruction
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount IwahoriDegreeMonotone IwahoriBaseDatum IwahoriCellOpenSets RotationParahoricLevels

variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪}

def iwahoriModelSystem (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hh : LocalHeckeResults) (hw : WordsAndTubes) (B : Base c ν)
    (Y : (InnerVertexIndex c.ι → ℕ) → B.M.A.M.Opens) (hY : ∀ d ∈ cells c.ι, B.Δ.Lim c.dm d (Y d)) :
    GeometricHeckeSystem c.v c.L.l c.Ω ν c.dm where
  T := B.T hp
  X := B.M.A
  qp := B.qp
  Δ := B.Δ
  L := B.L hp
  deg_eq j p := tow_deg B.R B.pt B.Δ B.hW _ p j
  rd a := rdI hp B.R B.hW B.M B.pt B.hM B.hs B.hi B.hl B.hν B.Δ B.hΔ a
  U := B.U hm
  cnt g := iwahori_count_modelCorrespondenceOperator hm hp B.R B.hW B.M B.pt B.hM B.hs B.hi B.hl B.hν B.Δ B.hΔ g
  mono g j y' y hr := deg_le_deg_of_rel hm hp B.R B.hW B.M B.pt B.hM B.hs B.hi B.hl B.hν B.Δ B.hΔ g j y' y hr
  strict j y' y hr he := strictI hm hp B.R B.hW B.M B.pt B.hM B.hs B.hi B.hl B.hν B.Δ B.hΔ j y' y hr he
  Y := Y
  lim := hY
  ParahoricLevels i := Classical.choice (RotationParahoricLevels.nonempty_parahoric_level h hd hm hp hh hw B i)

end ModelSystemConstruction

theorem modelSystem_exists (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hh : LocalHeckeResults) (hw : WordsAndTubes) : ModelSystemExists := by
  intro c ν hν
  obtain ⟨B⟩ := IwahoriBaseDatum.base_ex hm hp c ν hν
  obtain ⟨Y, hY, V, hc, hV⟩ := IwahoriCellOpenSets.cellsY hm hp hw B
  exact ⟨{
    G := ModelSystemConstruction.iwahoriModelSystem h hd hm hp hh hw B Y hY
    X := B.X
    b := B.M.b
    sq := B.M.sq
    γ := fun g h1 => DoubleCosetCorrespondence.xcU hm g.1 g.2.val _ h1
    hγ := fun g h1 => DoubleCosetCorrespondence.uCr_pos hm B.M g h1
    hU₀ := fun g h0 => ⟨(DoubleCosetCorrespondence.uCr_zero hm B.M g h0).2.2.2.1, (DoubleCosetCorrespondence.uCr_zero hm B.M g h0).2.2.2.2⟩
    V := V
    cell := hc
    hV := hV
    rot := RotationParahoricLevels.modelRotationCorrespondence hm hh B
    cntR := RotationParahoricLevels.modelRotationCorrespondence_count hm hp hh B
    rotI := fun a z z' _ _ _ h₂ h₁ => RotationParahoricLevels.modelRotationCorrespondence_ext h hm hh B a z z' h₂ h₁
    rotL := RotationParahoricLevels.modelRotationCorrespondence_exists_lift hm hh B }⟩

end UnitaryVanishing
end
end
