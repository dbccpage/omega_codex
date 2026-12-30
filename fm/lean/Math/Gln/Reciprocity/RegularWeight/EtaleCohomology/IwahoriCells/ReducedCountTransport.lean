import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.CornerCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.IwahoriModelModification
section
noncomputable section
namespace NearbyCycles
namespace TransportedCounts
open Classical
variable {P P₀ : Type} (φ : P → P₀) (L₀ : Set P₀)
theorem inj_filter (hφ : Set.InjOn φ (φ ⁻¹' L₀)) (f : P₀ →₀ ℤ) :
    Set.InjOn φ (φ ⁻¹' ↑(f.filter (· ∈ L₀)).support) := by
  refine hφ.mono fun x hx => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
  exact hx.2
def pullbackCount (hφ : Set.InjOn φ (φ ⁻¹' L₀)) (r : P₀ → P₀ →₀ ℤ) (x : P) : P →₀ ℤ :=
  if φ x ∈ L₀ then Finsupp.comapDomain φ ((r (φ x)).filter (· ∈ L₀)) (inj_filter φ L₀ hφ _) else 0
theorem pullbackCount_apply (hφ : Set.InjOn φ (φ ⁻¹' L₀)) (r : P₀ → P₀ →₀ ℤ) (x x' : P) :
    pullbackCount φ L₀ hφ r x x' = if φ x ∈ L₀ ∧ φ x' ∈ L₀ then r (φ x) (φ x') else 0 := by
  unfold pullbackCount
  by_cases h : φ x ∈ L₀
  · by_cases h' : φ x' ∈ L₀
    · simp [h, h', Finsupp.comapDomain_apply]
    · simp [h, h', Finsupp.comapDomain_apply]
  · simp [h]
theorem lin_pullbackCount (hφ : Set.InjOn φ (φ ⁻¹' L₀)) (hs : ∀ x₀ ∈ L₀, ∃ x, φ x = x₀) (r₁ r₂ : P₀ → P₀ →₀ ℤ) (x x' : P)
    (hx : φ x ∈ L₀) (hx' : φ x' ∈ L₀) (hsupp : ↑(r₁ (φ x)).support ⊆ L₀) :
    lin (pullbackCount φ L₀ hφ r₂) (pullbackCount φ L₀ hφ r₁ x) x' = lin r₂ (r₁ (φ x)) (φ x') := by
  have hfe : (r₁ (φ x)).filter (· ∈ L₀) = r₁ (φ x) := by
    rw [Finsupp.filter_eq_self_iff]
    intro a ha
    exact hsupp (Finsupp.mem_support_iff.2 ha)
  have e1 : pullbackCount φ L₀ hφ r₁ x = Finsupp.comapDomain φ ((r₁ (φ x)).filter (· ∈ L₀)) (inj_filter φ L₀ hφ _) := by
    unfold pullbackCount; rw [if_pos hx]
  rw [lin, lin, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, e1]
  rw [Finsupp.sum_apply, Finsupp.sum_apply]
  have hsub : ∀ i ∈ (Finsupp.comapDomain φ ((r₁ (φ x)).filter (· ∈ L₀)) (inj_filter φ L₀ hφ _)).support,
      φ i ∈ L₀ := by
    intro i hi
    rw [Finsupp.comapDomain_support, Finset.mem_preimage, Finsupp.support_filter, Finset.mem_filter] at hi
    exact hi.2
  rw [Finsupp.sum_congr (g2 := fun i a => (fun b c => (c • r₂ b) (φ x')) (φ i) a) (fun i hi => by
    simp only [Finsupp.smul_apply, pullbackCount_apply, hsub i hi, hx', and_self, if_true])]
  conv_rhs => rw [← hfe]
  exact Finsupp.sum_comapDomain φ _ (fun b c => (c • r₂ b) (φ x')) ⟨fun a ha => ha, (inj_filter φ L₀ hφ _),
    fun b hb => by
      obtain ⟨a, rfl⟩ := hs b (by
        simp only [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hb; exact hb.2)
      exact ⟨a, hb, rfl⟩⟩
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem gen_g {A : IntegralModel₂ O K} (z : A.Pt) : z.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ z.1 := by
  unfold Pt.gen
  exact IsPullback.lift_fst _ _ _ _
theorem fin_aux {A C : IntegralModel₂ O K} (c : C.M ⟶ A.M) (o : c ≫ A.f = C.f) (d : C.G ⟶ A.G) [IsFinite d]
    (w : d ≫ A.g = C.g ≫ c) (hg : Function.Injective (Pt.gen : C.Pt → _)) (y : A.Pt) :
    {z : C.Pt | z.map c o = y}.Finite := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
  by_cases h : ∃ z : C.Pt, z.map c o = y
  · obtain ⟨z₀, hz₀⟩ := h
    have key : ∀ z : C.Pt, z.map c o = y → z.gen ≫ d = z₀.gen ≫ d := by
      intro z hz
      rw [← cancel_mono A.g, Category.assoc, Category.assoc, w, ← Category.assoc, ← Category.assoc, gen_g, gen_g,
        Category.assoc, Category.assoc]
      have e1 : z.1 ≫ c = (z.map c o).1 := rfl
      have e2 : z₀.1 ≫ c = (z₀.map c o).1 := rfl
      rw [e1, e2, hz, hz₀]
    refine ((MiddleDegreeVanishing.FiniteOfFinitePoints.pts_finite d (z₀.gen ≫ d)).preimage hg.injOn).subset fun z hz => ?_
    exact key z hz
  · refine Set.finite_empty.subset fun z hz => h ⟨z, hz⟩
end
end TransportedCounts
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem correspondence_finite_fibres {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (hg : Function.Injective (Pt.gen : γ.C.Pt → _)) :
    (∀ y : A.Pt, {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) ∧
      ∀ y' : A'.Pt, {z : γ.C.Pt | z.map γ.c₁ γ.o₁ = y'}.Finite :=
  ⟨TransportedCounts.fin_aux γ.c₂ γ.o₂ γ.d₂ γ.w₂ hg, TransportedCounts.fin_aux γ.c₁ γ.o₁ γ.d₁ γ.w₁ hg⟩
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ReducedHeckeEvaluation
open IntegralModel₂ Classical
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A)
theorem hecke_red_apply (y₀ : A.Pt) [Fintype {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y₀}] (x : A'.SpecialFibrePoints₂) :
    ((γ.hk (Finsupp.single y₀ 1)).mapDomain Pt.red) x =
      ∑ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y₀}, if (z.1.map γ.c₁ γ.o₁).red = x then 1 else 0 := by
  rw [ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, Finsupp.mapDomain_finsetSum,
    Finsupp.finsetSum_apply]
  simp only [Finsupp.mapDomain_single, Finsupp.single_apply]
theorem transposeHecke_red_apply (y₀ : A'.Pt) [Fintype {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = y₀}] (x : A.SpecialFibrePoints₂) :
    ((γ.kh (Finsupp.single y₀ 1)).mapDomain Pt.red) x =
      ∑ z : {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = y₀}, if (z.1.map γ.c₂ γ.o₂).red = x then 1 else 0 := by
  rw [ModelCorrespondence.kh, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, Finsupp.mapDomain_finsetSum,
    Finsupp.finsetSum_apply]
  simp only [Finsupp.mapDomain_single, Finsupp.single_apply]
theorem mapDomain_red_hk_ne_zero_of_rel {y₀ : A.Pt} (hf : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y₀}.Finite) {y' : A'.Pt} (hr : γ.Rel y' y₀) :
    ((γ.hk (Finsupp.single y₀ 1)).mapDomain Pt.red) y'.red ≠ 0 := by
  have : Fintype {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y₀} := hf.fintype
  rw [hecke_red_apply]
  obtain ⟨z, h1, h2⟩ := hr
  refine (Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨⟨z, h2⟩, Finset.mem_univ _, ?_⟩).ne'
  simp [h1]
theorem exists_rel_of_mapDomain_red_hk_ne_zero {y₀ : A.Pt} (hf : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y₀}.Finite) {x : A'.SpecialFibrePoints₂}
    (h : ((γ.hk (Finsupp.single y₀ 1)).mapDomain Pt.red) x ≠ 0) : ∃ y' : A'.Pt, γ.Rel y' y₀ ∧ y'.red = x := by
  have : Fintype {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y₀} := hf.fintype
  rw [hecke_red_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : (z.1.map γ.c₁ γ.o₁).red = x
  · exact ⟨_, ⟨z.1, rfl, z.2⟩, e⟩
  · simp [e] at hz
theorem mapDomain_red_kh_ne_zero_of_rel {y₀ : A'.Pt} (hf : {z : γ.C.Pt | z.map γ.c₁ γ.o₁ = y₀}.Finite) {y : A.Pt} (hr : γ.Rel y₀ y) :
    ((γ.kh (Finsupp.single y₀ 1)).mapDomain Pt.red) y.red ≠ 0 := by
  have : Fintype {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = y₀} := hf.fintype
  rw [transposeHecke_red_apply]
  obtain ⟨z, h1, h2⟩ := hr
  refine (Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨⟨z, h1⟩, Finset.mem_univ _, ?_⟩).ne'
  simp [h2]
theorem exists_rel_of_mapDomain_red_kh_ne_zero {y₀ : A'.Pt} (hf : {z : γ.C.Pt | z.map γ.c₁ γ.o₁ = y₀}.Finite) {x : A.SpecialFibrePoints₂}
    (h : ((γ.kh (Finsupp.single y₀ 1)).mapDomain Pt.red) x ≠ 0) : ∃ y : A.Pt, γ.Rel y₀ y ∧ y.red = x := by
  have : Fintype {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = y₀} := hf.fintype
  rw [transposeHecke_red_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : (z.1.map γ.c₂ γ.o₂).red = x
  · exact ⟨_, ⟨z.1, z.2, rfl⟩, e⟩
  · simp [e] at hz
theorem mapDomain_at {α β : Type} (f : α → β) (v : α →₀ ℤ) (a₀ : α) (h : ∀ a, f a = f a₀ → a = a₀) :
    v.mapDomain f (f a₀) = v a₀ := by
  rw [Finsupp.mapDomain_apply_eq_sum]
  by_cases ha : a₀ ∈ v.support
  · rw [Finset.sum_eq_single a₀]
    · intro b hb hne; exact absurd (h b (Finset.mem_filter.1 hb).2) hne
    · intro hn; exact absurd (Finset.mem_filter.2 ⟨ha, (rfl : f a₀ = f a₀)⟩) hn
  · rw [Finset.sum_eq_zero, eq_comm, ← Finsupp.notMem_support_iff]
    · exact ha
    · intro b hb; obtain rfl := h b (Finset.mem_filter.1 hb).2; exact absurd (Finset.mem_filter.1 hb).1 ha
theorem injOn_iso {X Y : SmallScheme₂} (a : X ⟶ Y) (V : Y.Opens) [IsIso (a ∣_ V)] :
    Set.InjOn a (a ⁻¹' (V : Set Y)) := by
  intro p hp q hq e
  obtain ⟨p', rfl⟩ : p ∈ Set.range (a ⁻¹ᵁ V).ι := by rw [Scheme.Opens.range_ι]; exact hp
  obtain ⟨q', rfl⟩ : q ∈ Set.range (a ⁻¹ᵁ V).ι := by rw [Scheme.Opens.range_ι]; exact hq
  have h1 : ∀ t, V.ι ((a ∣_ V) t) = a ((a ⁻¹ᵁ V).ι t) := fun t => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  rw [← h1, ← h1] at e
  rw [(a ∣_ V).isOpenEmbedding.injective (V.ι.isOpenEmbedding.injective e)]
end ReducedHeckeEvaluation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GoodModificationReduction
open IntegralModel₂
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} (w : DegreeSwap ν n q X Δ U st Y Q d i)
structure Good (μ : ModelModification Λ w.XP) : Prop where
  lift : ∀ (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂), ∃ y : A.Pt, y.red = x
  ptInjective : Function.Injective (SpecialFibrePoints₂.pt : μ.B.SpecialFibrePoints₂ → _)
  surj : Function.Surjective (fun y : μ.B.Pt => y.map μ.a μ.ov)
  iso : IsIso (μ.a ∣_ w.YP)
  dens : ∀ T : Set μ.B.M, IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T
variable {w}
theorem red_map_eq_map_red {A B : IntegralModel₂ O K} (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) (y : A.Pt) :
    y.red.map a h = (y.map a h).red := Subtype.ext (Category.assoc _ _ _)
theorem integralModel_closedPoint_map_pt {A B : IntegralModel₂ O K} (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) (x : A.SpecialFibrePoints₂) : (x.map a h).pt = a x.pt := by
  simp only [SpecialFibrePoints₂.pt, SpecialFibrePoints₂.map]; rfl
theorem red_mem_parahoricOpen_iff (y : w.XP.Pt) : y.red.pt ∈ w.YP ↔ y ∉ w.tN := by
  rw [w.lim.mem y]
  simp [DegreeSwap.tN]
variable {μ : ModelModification Λ w.XP} (hg : Good w μ)
include hg
theorem mem_pieceOpen_iff_map_mem_parahoricOpen {s : TruncationPiece μ.B.M} (hs : μ.Rep (s.Y : Set μ.B.M)ᶜ w.tN) (x : μ.B.SpecialFibrePoints₂) :
    x.pt ∈ s.Y ↔ (x.map μ.a μ.ov).pt ∈ w.YP := by
  obtain ⟨y, rfl⟩ := hg.lift μ.B x
  have := hs.2.2 y
  rw [red_map_eq_map_red, red_mem_parahoricOpen_iff, ← this]
  simp
theorem mem_iff_map_mem_divisor {T : Set μ.B.M} (hs : μ.Rep T w.pointsReducingIntoZ) (x : μ.B.SpecialFibrePoints₂) : x.pt ∈ T ↔ (x.map μ.a μ.ov).pt ∈ w.Z := by
  obtain ⟨y, rfl⟩ := hg.lift μ.B x
  rw [(hs.2.2 y), red_map_eq_map_red]
  rfl
theorem notMem_of_rep_empty {T : Set μ.B.M} (hs : μ.Rep T (∅ : Set w.XP.Pt)) (x : μ.B.SpecialFibrePoints₂) : x.pt ∉ T := by
  obtain ⟨y, rfl⟩ := hg.lift μ.B x
  rw [(hs.2.2 y)]
  simp
theorem mem_locallyClosed_iff_map_mem_divisor {s : TruncationPiece μ.B.M} (hs : μ.Reps s w.pZ) (x : μ.B.SpecialFibrePoints₂) :
    x.pt ∈ s.L ↔ (x.map μ.a μ.ov).pt ∈ w.YP ∧ (x.map μ.a μ.ov).pt ∈ w.Z := by
  have h1 := mem_pieceOpen_iff_map_mem_parahoricOpen hg hs.2.1 x
  have h2 := mem_iff_map_mem_divisor hg hs.2.2.1 x
  have h3 := notMem_of_rep_empty hg hs.2.2.2 x
  simp only [TruncationPiece.L, Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe] at h1 ⊢
  tauto
theorem closedPoint_eq_of_map_mem_parahoricOpen {x x' : μ.B.SpecialFibrePoints₂} (hx : (x.map μ.a μ.ov).pt ∈ w.YP) (e : x'.map μ.a μ.ov = x.map μ.a μ.ov) : x' = x := by
  have := hg.iso
  apply hg.ptInjective
  have e' := congrArg SpecialFibrePoints₂.pt e
  rw [integralModel_closedPoint_map_pt, integralModel_closedPoint_map_pt] at e'
  rw [integralModel_closedPoint_map_pt] at hx
  refine ReducedHeckeEvaluation.injOn_iso μ.a w.YP ?_ hx e'
  show μ.a x'.pt ∈ (w.YP : Set w.XP.M)
  rw [e']; exact hx
theorem parahoric_closedPoint_map_surjective (x₀ : w.XP.SpecialFibrePoints₂) : ∃ x : μ.B.SpecialFibrePoints₂, x.map μ.a μ.ov = x₀ := by
  obtain ⟨y₀, rfl⟩ := hg.lift w.XP x₀
  obtain ⟨y, rfl⟩ := hg.surj y₀
  exact ⟨y.red, red_map_eq_map_red _ _ _⟩
theorem pieceOpen_subset_preimage_parahoricOpen {s : TruncationPiece μ.B.M} (hs : μ.Rep (s.Y : Set μ.B.M)ᶜ w.tN) : (s.Y : Set μ.B.M) ⊆ μ.a ⁻¹' (w.YP : Set w.XP.M) := by
  by_contra hc
  rw [Set.not_subset] at hc
  obtain ⟨p, hp, hp'⟩ := hc
  have hlc : IsLocallyClosed ((s.Y : Set μ.B.M) ∩ (μ.a ⁻¹' (w.YP : Set w.XP.M))ᶜ) :=
    s.Y.isOpen.isLocallyClosed.inter (w.YP.isOpen.preimage μ.a.continuous).isClosed_compl.isLocallyClosed
  have hsp : (s.Y : Set μ.B.M) ∩ (μ.a ⁻¹' (w.YP : Set w.XP.M))ᶜ ⊆ μ.B.sp := by
    rintro t ⟨-, ht⟩ ⟨t', rfl⟩
    apply ht
    show μ.a (μ.B.g t') ∈ w.YP
    rw [← Scheme.Hom.comp_apply, ← μ.w, Scheme.Hom.comp_apply]
    exact w.lim.gen ⟨_, rfl⟩
  obtain ⟨y, hy1, hy2⟩ := hg.dens _ hlc hsp ⟨p, hp, hp'⟩
  apply hy2
  have := (mem_pieceOpen_iff_map_mem_parahoricOpen hg hs y.red).1 hy1
  rw [integralModel_closedPoint_map_pt] at this
  exact this
end GoodModificationReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ReducedCountTransport
open IntegralModel₂ GoodModificationReduction Classical
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} {w : DegreeSwap ν n q X Δ U st Y Q d i} {μ : ModelModification Λ w.XP}
variable (w) in
def LZs : Set w.XP.SpecialFibrePoints₂ := {x₀ | x₀.pt ∈ w.YP ∧ x₀.pt ∈ w.Z}
variable (hg : Good w μ)
include hg
theorem injOn_closedPoint_map_divisorLocus : Set.InjOn (fun x : μ.B.SpecialFibrePoints₂ => x.map μ.a μ.ov) ((fun x : μ.B.SpecialFibrePoints₂ => x.map μ.a μ.ov) ⁻¹' LZs w) :=
  fun _ hx _ _ e => (closedPoint_eq_of_map_mem_parahoricOpen hg hx.1 e.symm).symm
def transportedCount (r : w.XP.SpecialFibrePoints₂ → w.XP.SpecialFibrePoints₂ →₀ ℤ) : μ.B.SpecialFibrePoints₂ → μ.B.SpecialFibrePoints₂ →₀ ℤ := TransportedCounts.pullbackCount _ (LZs w) (injOn_closedPoint_map_divisorLocus hg) r
theorem rc_apply (r : w.XP.SpecialFibrePoints₂ → w.XP.SpecialFibrePoints₂ →₀ ℤ) (x x' : μ.B.SpecialFibrePoints₂) :
    transportedCount hg r x x' = if x.map μ.a μ.ov ∈ LZs w ∧ x'.map μ.a μ.ov ∈ LZs w then r (x.map μ.a μ.ov) (x'.map μ.a μ.ov) else 0 :=
  TransportedCounts.pullbackCount_apply _ _ _ _ _ _
variable (hfin : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₂ (w.UP g).o₂ = y}.Finite)
include hfin
theorem supp_sub {g} (hg3 : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) (x₀ : w.XP.SpecialFibrePoints₂) (hx₀ : x₀ ∈ LZs w) :
    ↑(w.ρ g x₀).support ⊆ LZs w := by
  obtain ⟨y₀, rfl⟩ := hg.lift w.XP x₀
  intro x₁ hx₁
  have hne : w.ρ g y₀.red x₁ ≠ 0 := Finsupp.mem_support_iff.1 hx₁
  have hR := ((w.hρ g hg3).1 y₀ hx₀.1)
  by_cases hY : x₁.pt ∈ w.YP
  · rw [hR.1 x₁ hY] at hne
    obtain ⟨y', hr, rfl⟩ := ReducedHeckeEvaluation.exists_rel_of_mapDomain_red_hk_ne_zero _ (hfin g y₀) hne
    exact ⟨hY, (w.Z_st g y' y₀ hr hY hx₀.1).2 hx₀.2⟩
  · exact absurd (hR.2 x₁ hY) hne
theorem rc_count {g} (hg3 : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) {s : TruncationPiece μ.B.M} (hs : μ.Reps s w.pZ)
    (G : WeightedCorrespondence μ.B μ.B) (hG : IsLift (w.UP g) μ μ G) (y : μ.B.Pt) (hy : y.red.pt ∈ s.L) (x' : μ.B.SpecialFibrePoints₂) (hx' : x'.pt ∈ s.L) :
    transportedCount hg (w.ρ g) y.red x' = (G.hk (Finsupp.single y 1)).mapDomain Pt.red x' := by
  have hy' := (mem_locallyClosed_iff_map_mem_divisor hg hs _).1 hy
  have hx'' := (mem_locallyClosed_iff_map_mem_divisor hg hs _).1 hx'
  rw [rc_apply, if_pos ⟨hy', hx''⟩, red_map_eq_map_red, ((w.hρ g hg3).1 _ (by rw [← red_map_eq_map_red]; exact hy'.1)).1 _ hx''.1,
    ← hG.2.1 y, ← Finsupp.mapDomain_comp]
  have : (Pt.red ∘ fun y : μ.B.Pt => y.map μ.a μ.ov) = (fun x : μ.B.SpecialFibrePoints₂ => x.map μ.a μ.ov) ∘ Pt.red :=
    funext fun y => (red_map_eq_map_red _ _ y).symm
  rw [this, Finsupp.mapDomain_comp]
  exact ReducedHeckeEvaluation.mapDomain_at _ _ _ fun a e => closedPoint_eq_of_map_mem_parahoricOpen hg hx''.1 e
theorem quasiFinite_of_isLift_divisorPiece {g} (hg3 : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) {s : TruncationPiece μ.B.M} (hs : μ.Reps s w.pZ)
    (G : WeightedCorrespondence μ.B μ.B) (hG : IsLift (w.UP g) μ μ G) : G.HasFiniteTargets s.L s.Y := by
  intro x hx
  have hxY := (mem_pieceOpen_iff_map_mem_parahoricOpen hg hs.2.1 x).1 hx
  refine (((w.ρ g (x.map μ.a μ.ov)).support.finite_toSet.inter_of_left {x₀ : w.XP.SpecialFibrePoints₂ | x₀.pt ∈ w.YP}).preimage
    (fun x₁ h₁ x₂ _ e => (closedPoint_eq_of_map_mem_parahoricOpen hg h₁.2 e.symm).symm)).subset ?_
  rintro x' ⟨hx', y', y, hr, rfl, rfl⟩
  have hL := (mem_locallyClosed_iff_map_mem_divisor hg hs _).1 hx'
  refine ⟨?_, hL.1⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  show w.ρ g (y.red.map μ.a μ.ov) (y'.red.map μ.a μ.ov) ≠ 0
  rw [red_map_eq_map_red, red_map_eq_map_red,
    ((w.hρ g hg3).1 _ (by rw [← red_map_eq_map_red]; exact hxY)).1 _ (by rw [← red_map_eq_map_red]; exact hL.1)]
  exact ReducedHeckeEvaluation.mapDomain_red_hk_ne_zero_of_rel _ (hfin g _) ((hG.1 y' y).1 hr)
end ReducedCountTransport
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace LimitPieceOperatorVanishing
open IntegralModel₂ GoodModificationReduction ReducedCountTransport Classical
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} {w : DegreeSwap ν n q X Δ U st Y Q d i} {μ : ModelModification Λ w.XP}
theorem isLimitPiece_of_reps_divisorPiece (hg : Good w μ) {s : TruncationPiece μ.B.M} (hs : μ.Reps s w.pZ) : IsSmoothLocusPiece μ.B s := by
  have := hg.iso
  have := w.lim.sm
  have : Smooth (w.YP.ι ≫ w.XP.f) := SmoothOfRelativeDimension.smooth n _
  refine ⟨hs.1.2.1, Set.compl_subset_comm.1 hs.2.1.2.1, hs.2.2.1.2.1, μ.a ⁻¹ᵁ w.YP, ?_, ?_⟩
  · rw [← μ.ov, ← morphismRestrict_ι_assoc]; infer_instance
  · exact fun x hx => pieceOpen_subset_preimage_parahoricOpen hg hs.2.1 hx.1
theorem dp_zero {l : ℕ} (h : NearbyCycleOperatorFacts Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K) (hg : Good w μ)
    (hfin : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₂ (w.UP g).o₂ = y}.Finite)
    (hpb : μ.B.HasProperBaseChange Λ) {s : TruncationPiece μ.B.M} (hs : μ.Reps s w.pZ) (b : ℤ)
    (ρ : MvPolynomial (Option {g // g ≠ st i}) ℤ →+* Module.End Λ (HS Λ μ.B s b)) (hρ : IsAct w.UP μ s b ρ)
    (hadm : ∀ g (G : WeightedCorrespondence μ.B μ.B), IsLift (w.UP g) μ μ G → G.Adm s s) : ρ w.QuadraticRelationPoly = 0 := by
  obtain ⟨Rl, c1, c2, c3, c4, -⟩ := h.rl O K hl hL
  have hlift : ∀ g, ∃ G : WeightedCorrespondence μ.B μ.B, IsLift (w.UP g) μ μ G := fun g => by
    obtain ⟨G, h1, h2, h3, -⟩ := (h.gc O K hl hL).1 w.XP w.XP (w.UP g) μ μ
    exact ⟨G, h1, h2, h3⟩
  obtain ⟨Gn, hGn⟩ := hlift none
  obtain ⟨G1, hG1⟩ := hlift (some w.g₁)
  obtain ⟨G2, hG2⟩ := hlift (some w.g₂)
  have lt := isLimitPiece_of_reps_divisorPiece hg hs
  have R : ∀ g, (g = none ∨ g = some w.g₁ ∨ g = some w.g₂) → ∀ G : WeightedCorrespondence μ.B μ.B, IsLift (w.UP g) μ μ G →
      Rl μ.B μ.B s s (G.op Λ s s) (transportedCount hg (w.ρ g)) := fun g hg3 G hG =>
    c1 _ _ G s s _ hpb lt lt (hadm g G hG) (quasiFinite_of_isLift_divisorPiece hg hfin hg3 hs G hG)
      (fun y hy x' hx' => rc_count hg hfin hg3 hs G hG y hy x' hx')
  have side : ∀ g, ∀ x : μ.B.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : μ.B.SpecialFibrePoints₂, x'.pt ∉ s.L → transportedCount hg (w.ρ g) x x' = 0 := by
    intro g x _ x' hx'
    rw [rc_apply, if_neg]
    exact fun hh => hx' ((mem_locallyClosed_iff_map_mem_divisor hg hs x').2 hh.2)
  have Rnn := c2 _ _ _ s s s _ _ _ _ hpb hpb (R _ (Or.inl rfl) Gn hGn) (R _ (Or.inl rfl) Gn hGn) (side none)
  have R21 := c2 _ _ _ s s s _ _ _ _ hpb hpb (R _ (Or.inr (Or.inl rfl)) G1 hG1) (R _ (Or.inr (Or.inr rfl)) G2 hG2)
    (side (some w.g₂))
  have Rall := c3 _ _ s s _ _ _ _ 1 (-w.c) hpb Rnn R21
  have hz := c4 _ _ s s _ _ Rall (by
    intro x hx x' hx'
    have hx₀ := (mem_locallyClosed_iff_map_mem_divisor hg hs x).1 hx
    have hx₀' := (mem_locallyClosed_iff_map_mem_divisor hg hs x').1 hx'
    have hsurj : ∀ x₀ ∈ LZs w, ∃ x : μ.B.SpecialFibrePoints₂, x.map μ.a μ.ov = x₀ := fun x₀ _ => parahoric_closedPoint_map_surjective hg x₀
    have e1 := TransportedCounts.lin_pullbackCount _ (LZs w) (injOn_closedPoint_map_divisorLocus hg) hsurj (w.ρ none) (w.ρ none) x x' hx₀ hx₀'
      (supp_sub hg hfin (Or.inl rfl) _ hx₀)
    have e2 := TransportedCounts.lin_pullbackCount _ (LZs w) (injOn_closedPoint_map_divisorLocus hg) hsurj (w.ρ (some w.g₂)) (w.ρ (some w.g₁)) x x' hx₀ hx₀'
      (supp_sub hg hfin (Or.inr (Or.inr rfl)) _ hx₀)
    have e3 := congrArg (fun f => f (x'.map μ.a μ.ov)) (w.Z_ρ _ hx₀.1 hx₀.2)
    simp only [Finsupp.smul_apply, smul_eq_mul] at e3
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, one_mul]
    unfold transportedCount at *
    rw [e1, e2, e3]; ring) b
  rw [← hρ none Gn hGn, ← hρ (some w.g₁) G1 hG1, ← hρ (some w.g₂) G2 hG2] at hz
  have hC : ρ (MvPolynomial.C w.c) = (w.c : Module.End Λ (HS Λ μ.B s b)) := by
    rw [eq_intCast MvPolynomial.C, map_intCast]
  have hcomm : ρ (MvPolynomial.X (some w.g₁)) * ρ (MvPolynomial.X (some w.g₂)) =
      ρ (MvPolynomial.X (some w.g₂)) * ρ (MvPolynomial.X (some w.g₁)) := by
    rw [← map_mul, mul_comm, map_mul]
  rw [DegreeSwap.QuadraticRelationPoly, map_sub, map_pow, map_mul, map_mul, hC, hcomm, pow_two, ← zsmul_eq_mul, sub_eq_add_neg, ← neg_smul]
  rw [one_smul] at hz
  exact hz
end LimitPieceOperatorVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GoodModificationExistence
open IntegralModel₂ GoodModificationReduction Classical
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} (w : DegreeSwap ν n q X Δ U st Y Q d i)
theorem mem_tF_of_rel {g y' y} (hr : (w.UP g).Rel y' y) (h : y ∈ w.tF) : y' ∈ w.tF := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, lt_of_lt_of_le hj (w.mono g j y' y hr)⟩
theorem not_mem_tN_of_rel {g y' y} (hr : (w.UP g).Rel y' y) (h : y ∉ w.tN) (h' : y' ∉ w.tF) : y' ∉ w.tN := by
  simp only [DegreeSwap.tN, DegreeSwap.tF, Set.mem_setOf_eq, not_exists, not_lt, not_not] at h h' ⊢
  intro j
  exact le_antisymm (h' j) ((h j) ▸ w.mono g j y' y hr)
theorem mem_tZ_iff_of_rel {g y' y} (hr : (w.UP g).Rel y' y) (h : y ∉ w.tN) (h' : y' ∉ w.tN) : y' ∈ w.pointsReducingIntoZ ↔ y ∈ w.pointsReducingIntoZ :=
  w.Z_st g y' y hr ((red_mem_parahoricOpen_iff y').2 h') ((red_mem_parahoricOpen_iff y).2 h)
theorem stable_pm_UP : w.pm.IsStablePiece w.UP := fun g y' y hr =>
  ⟨mem_tF_of_rel w hr, fun h h' => ⟨not_mem_tN_of_rel w hr h h', fun _ => trivial, fun hz => (mem_tZ_iff_of_rel w hr h (not_mem_tN_of_rel w hr h h')).2 hz⟩⟩
theorem stable_pP_UP : w.pP.IsStablePiece w.UP := fun g y' y hr =>
  ⟨mem_tF_of_rel w hr, fun h h' => ⟨not_mem_tN_of_rel w hr h h', fun _ => trivial, fun hz => hz⟩⟩
theorem stable_pZ_UP : w.pZ.IsStablePiece w.UP := fun g y' y hr =>
  ⟨mem_tF_of_rel w hr, fun h h' => ⟨not_mem_tN_of_rel w hr h h', fun hz => (mem_tZ_iff_of_rel w hr h (not_mem_tN_of_rel w hr h h')).2 hz, fun hz => hz⟩⟩
theorem stable_pe_UP : w.pe.IsStablePiece w.UP := fun g y' y hr => by
  refine ⟨mem_tF_of_rel w hr, fun h h' => ⟨?_, fun _ => trivial, fun hz => hz⟩⟩
  have h1 : y ∉ w.tN := fun hh => h (Or.inl hh)
  have h2 := not_mem_tN_of_rel w hr h1 h'
  rintro (hh | hh)
  · exact h2 hh
  · exact h (Or.inr ((mem_tZ_iff_of_rel w hr h1 h2).1 hh))
theorem pieces_triple : AbstractPiece.IsAbstractPieceTriple w.pm w.pP w.pZ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Set.empty_subset _, Set.subset_univ _⟩
theorem isCuttable_iUnion {A : IntegralModel₂ O K} {J' : Type} {Δ' : DegreeFunctions ν A J'} {ι : Type} [Fintype ι] (S : ι → Set A.Pt)
    (h : ∀ j, IsCuttable Δ' (S j)) : IsCuttable Δ' (⋃ j, S j) := by
  have : ∀ s : Finset ι, IsCuttable Δ' (⋃ j ∈ s, S j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IsCuttable.emp
    | insert a s _ ih => rw [Finset.set_biUnion_insert]; exact IsCuttable.sup (h a) ih
  simpa using this Finset.univ
theorem isCuttable_tF [Fintype J] : IsCuttable w.ΔP w.tF := by
  have e : w.tF = ⋃ j : {j // j ≠ i}, {y | ((d j.1 : ℚ) : ℝ) < w.ΔP.deg j y} := by
    ext y; simp [DegreeSwap.tF]
  rw [e]; exact isCuttable_iUnion _ fun j => IsCuttable.up j _
theorem isCuttable_tN [Fintype J] : IsCuttable w.ΔP w.tN := by
  have e : w.tN = ⋃ j : {j // j ≠ i}, ({y | w.ΔP.deg j y < ((d j.1 : ℚ) : ℝ)} ∪ {y | ((d j.1 : ℚ) : ℝ) < w.ΔP.deg j y}) := by
    ext y
    simp only [DegreeSwap.tN, Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, Rat.cast_natCast]
    exact ⟨fun ⟨j, h⟩ => ⟨j, lt_or_gt_of_ne h⟩, fun ⟨j, h⟩ => ⟨j, h.elim ne_of_lt ne_of_gt⟩⟩
  rw [e]; exact isCuttable_iUnion _ fun j => IsCuttable.sup (IsCuttable.dn j _) (IsCuttable.up j _)
theorem map_id' {A : IntegralModel₂ O K} (y : A.Pt) (h : 𝟙 A.M ≫ A.f = A.f) : y.map (𝟙 _) h = y :=
  Subtype.ext (Category.comp_id _)
theorem refl_modification_rep_divisor_tube : (ModelModification.refl Λ w.XP).Rep w.Z w.pointsReducingIntoZ := by
  refine ⟨w.clZ, fun x hx hx' => Set.disjoint_left.1 w.Zs hx hx', fun y => ?_⟩
  have e : ∀ y : w.XP.Pt, y.map (𝟙 w.XP.M) (Category.id_comp _) = y := fun y => map_id' y _
  exact Iff.of_eq (congrArg (fun t : w.XP.Pt => t.red.pt ∈ w.Z) (e y)).symm
theorem good_mod {l : ℕ} (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K) [Fintype J] :
    ∃ μ : ModelModification Λ w.XP, Good w μ ∧ μ.B.HasProperBaseChange Λ ∧ (∃ T, μ.Rep T w.tF) ∧ (∃ T, μ.Rep T w.tN) ∧ (∃ T, μ.Rep T w.pointsReducingIntoZ) := by
  have md := h.md O K hl hL
  have mo := h.mo O K hl hL ν w.XP _ w.ΔP
  obtain ⟨μ, o, hfine, hreps⟩ := (h1 O K hl hL w.XP).1 ν _ w.ΔP (ModelModification.refl Λ w.XP) {w.tF, w.tN} (by
    intro S hS
    rcases Finset.mem_insert.1 hS with rfl | hS
    · exact isCuttable_tF w
    · rw [Finset.mem_singleton.1 hS]; exact isCuttable_tN w)
  have hF := hfine mo.2.2.2.2.1
  refine ⟨μ, ⟨fun A x => ?_, (md.1 μ.B).2.2.2.2.2.1, ((md.2.2.1 w.XP μ).2.1).2, hF n _ w.YP w.lim,
    (md.1 μ.B).2.2.2.2.2.2.2.2⟩, (md.2.2.1 w.XP μ).1 (md.2.1 w.XP w.qp), hreps _ (by simp), hreps _ (by simp),
    ⟨_, (mo.2.1 μ (ModelModification.refl Λ w.XP) o).2.2.2.1 _ _ (refl_modification_rep_divisor_tube w)⟩⟩
  obtain ⟨y, hy, -⟩ := hL A x ⊤ (by simp)
  exact ⟨y, hy⟩
end GoodModificationExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open IntegralModel₂ GoodModificationReduction LimitPieceOperatorVanishing GoodModificationExistence
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem stB2 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) : SwapAnnihilationFirstStep Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w f b hf
  have md := h.md O K hl hL
  have A1 := h1 O K hl hL w.XP
  obtain ⟨μ, hg, hpb, ⟨TF, hTF⟩, ⟨TN, hTN⟩, ⟨TZ, hTZ⟩⟩ := good_mod w h h1 hl hL
  have fam : Fam Λ w.UP := ⟨md.2.1 w.XP w.qp, w.comm⟩
  have c4 := A1.2.2.2.1 μ
  obtain ⟨s₁, r1⟩ := A1.2.1 μ w.pm ⟨_, hTF⟩ ⟨_, hTN⟩ ⟨_, c4.2⟩ ⟨_, hTZ⟩
  obtain ⟨s₂, r2⟩ := A1.2.1 μ w.pP ⟨_, hTF⟩ ⟨_, hTN⟩ ⟨_, c4.2⟩ ⟨_, c4.1⟩
  obtain ⟨s₃, r3⟩ := A1.2.1 μ w.pZ ⟨_, hTF⟩ ⟨_, hTN⟩ ⟨_, hTZ⟩ ⟨_, c4.1⟩
  refine ((h2 O K hl hL w.XP _ w.UP fam w.uP f w.QuadraticRelationPoly b).1 w.pm w.pP w.pZ (pieces_triple w) (stable_pm_UP w) (stable_pP_UP w) (stable_pZ_UP w)
    ⟨μ, s₁, s₂, s₃, r1, r2, r3⟩).1 hf ?_
  have c10 := A1.2.2.2.2.2.2.2.2.2 _ w.UP fam
  obtain ⟨ρ, hρ, -⟩ := c10.1 μ s₃ w.pZ b r3 (stable_pZ_UP w)
  have hfin : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₂ (w.UP g).o₂ = y}.Finite :=
    fun g y => (correspondence_finite_fibres (w.UP g) (md.1 (w.UP g).C).2.2.2.2.2.2.1).1 y
  have hadm : ∀ g (G : WeightedCorrespondence μ.B μ.B), IsLift (w.UP g) μ μ G → G.Adm s₃ s₃ := fun g G hG =>
    A1.2.2.2.2.2.2.2.2.1 w.XP μ μ G s₃ s₃ w.pZ w.pZ r3 r3 (w.UP g).Rel (fun y' y hr => (hG.1 y' y).1 hr) (stable_pZ_UP w g)
  refine c10.2.2.1 μ s₃ w.pZ b ρ w.uP w.QuadraticRelationPoly r3 (stable_pZ_UP w) hρ fun z => ⟨0, ?_⟩
  rw [pow_zero, one_mul, dp_zero h hl hL hg hfin hpb r3 b ρ hρ hadm]
  rfl
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SmoothDivisorOverLimitOpen
open IntegralModel₂ GoodModificationReduction
theorem dn_pt {k : Type} [Field k] (p p' : Sp (DualNumber k)) : p = p' := by
  have key : ∀ P : PrimeSpectrum (DualNumber k),
      P.asIdeal = RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom := by
    intro P
    have hM := RingHom.ker_isMaximal_of_surjective (TrivSqZeroExt.fstHom k k k).toRingHom
      (fun a => ⟨TrivSqZeroExt.inl a, rfl⟩)
    refine (hM.eq_of_le P.isPrime.ne_top fun x hx => ?_).symm
    have h0 : x.fst = 0 := hx
    have hxx : x * x = 0 := by
      ext
      · simp [h0]
      · simp [h0]
    exact P.isPrime.mem_of_pow_mem 2 (by rw [pow_two, hxx]; exact P.asIdeal.zero_mem)
  show (p : PrimeSpectrum (DualNumber k)) = p'
  exact PrimeSpectrum.ext (by rw [key p, key p'])
theorem spec_field_point_eq {k : Type} [Field k] (p p' : Sp k) : p = p' := by
  have := p.isPrime
  have := p'.isPrime
  exact PrimeSpectrum.ext (by rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime p'.asIdeal])
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} {w : DegreeSwap ν n q X Δ U st Y Q d i} {μ : ModelModification Λ w.XP}
theorem divLoc (hg : Good w μ) {TZ : Set μ.B.M} (hTZ : μ.Rep TZ w.pointsReducingIntoZ) (V : μ.B.M.Opens)
    (hV : (V : Set μ.B.M) ⊆ μ.a ⁻¹' (w.YP : Set w.XP.M)) : DivLoc μ.B V TZ := by
  have := hg.iso
  intro x hxV hxZ
  have hx₀ : (x.map μ.a μ.ov).pt ∈ w.YP := by rw [integralModel_closedPoint_map_pt]; exact hV hxV
  have hz₀ : (x.map μ.a μ.ov).pt ∈ w.Z := (mem_iff_map_mem_divisor hg hTZ x).1 hxZ
  obtain ⟨W₀, h₀, hW₀, hcond, ξ₀, hξ₀, e1, e2, e3⟩ := w.Z_loc _ hx₀ hz₀
  refine ⟨μ.a ⁻¹ᵁ W₀, μ.a.app W₀ h₀, ?_, fun x' hx' => ?_, ?_⟩
  · show μ.a x.pt ∈ W₀
    rw [← integralModel_closedPoint_map_pt]; exact hW₀
  · have hx'' : (x'.map μ.a μ.ov).pt ∈ W₀ := by rw [integralModel_closedPoint_map_pt]; exact hx'
    rw [mem_iff_map_mem_divisor hg hTZ x', hcond _ hx'', integralModel_closedPoint_map_pt, ← Scheme.preimage_basicOpen]
    rfl
  · have hpt : ∀ p, ξ₀ p = (x.map μ.a μ.ov).pt := fun p => by
      rw [dn_pt p ((specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom) (closedPoint _))]
      simp only [SpecialFibrePoints₂.pt, ← e2]; rfl
    have hr : Set.range ξ₀ ⊆ Set.range w.YP.ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι, hpt]; exact hx₀
    have hrx : Set.range x.1 ⊆ Set.range (μ.a ⁻¹ᵁ w.YP).ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι, spec_field_point_eq p (closedPoint _)]
      exact hV hxV
    set ξ₁ := IsOpenImmersion.lift w.YP.ι ξ₀ hr with hξ₁
    set x₁ := IsOpenImmersion.lift (μ.a ⁻¹ᵁ w.YP).ι x.1 hrx with hx₁
    have hξa : (ξ₁ ≫ inv (μ.a ∣_ w.YP) ≫ (μ.a ⁻¹ᵁ w.YP).ι) ≫ μ.a = ξ₀ := by
      simp only [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hξ₁, IsOpenImmersion.lift_fac]
    have hξ : ⊤ ≤ (ξ₁ ≫ inv (μ.a ∣_ w.YP) ≫ (μ.a ⁻¹ᵁ w.YP).ι) ⁻¹ᵁ (μ.a ⁻¹ᵁ W₀) := fun p _ => by
      show μ.a ((ξ₁ ≫ inv (μ.a ∣_ w.YP) ≫ (μ.a ⁻¹ᵁ w.YP).ι) p) ∈ W₀
      rw [← Scheme.Hom.comp_apply, hξa]; exact hξ₀ trivial
    refine ⟨_, hξ, ?_, ?_, ?_⟩
    · rw [← μ.ov, ← Category.assoc, hξa, e1]
    · have hxf : x₁ ≫ (μ.a ⁻¹ᵁ w.YP).ι = x.1 := by rw [hx₁]; exact IsOpenImmersion.lift_fac _ _ _
      rw [← hxf]
      simp only [← Category.assoc]
      congr 1
      rw [← cancel_mono ((μ.a ∣_ w.YP) ≫ w.YP.ι)]
      simp only [Category.assoc, IsIso.inv_hom_id_assoc, hξ₁, IsOpenImmersion.lift_fac, e2]
      rw [morphismRestrict_ι, ← Category.assoc]
      rw [hxf]
      rfl
    · have key : ∀ (f g : Sp (DualNumber (ResidueField O)) ⟶ w.XP.M) (hfg : f = g) (e : ⊤ ≤ f ⁻¹ᵁ W₀)
          (e' : ⊤ ≤ g ⁻¹ᵁ W₀), f.appLE W₀ ⊤ e h₀ = g.appLE W₀ ⊤ e' h₀ := by
        intro f g hfg e e'; subst hfg; rfl
      have hc := Scheme.Hom.comp_appLE (ξ₁ ≫ inv (μ.a ∣_ w.YP) ≫ (μ.a ⁻¹ᵁ w.YP).ι) μ.a W₀ ⊤ hξ
      have hc' := congrArg (fun t => t h₀) hc
      simp only [CommRingCat.comp_apply] at hc'
      rw [← hc']
      exact fun h => e3 ((key _ _ hξa hξ hξ₀).symm.trans h)
end SmoothDivisorOverLimitOpen
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HeckeTransposeEvaluation
open IntegralModel₂ GoodModificationReduction Classical
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K}
theorem hecke_apply_eq_sum₂ (G : WeightedCorrespondence A' A) (v : A.Pt →₀ ℤ) (y' : A'.Pt) :
    G.hk v y' = v.sum fun m c => c * G.hk (Finsupp.single m 1) y' := by
  rw [WeightedCorrespondence.hk, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.linearCombination_single, one_smul]
theorem kh_apply_eq_sum (G : WeightedCorrespondence A' A) (v : A'.Pt →₀ ℤ) (y : A.Pt) :
    G.kh v y = v.sum fun m c => c * G.kh (Finsupp.single m 1) y := by
  rw [WeightedCorrespondence.kh, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.linearCombination_single, one_smul]
theorem tr_comp {A'' : IntegralModel₂ O K} (G : WeightedCorrespondence A'' A') (G' : WeightedCorrespondence A' A)
    (hG : ∀ y y', G.hk (Finsupp.single y 1) y' = G.kh (Finsupp.single y' 1) y)
    (hG' : ∀ y y', G'.hk (Finsupp.single y 1) y' = G'.kh (Finsupp.single y' 1) y) (y : A.Pt) (y'' : A''.Pt) :
    G.hk (G'.hk (Finsupp.single y 1)) y'' = G'.kh (G.kh (Finsupp.single y'' 1)) y := by
  rw [hecke_apply_eq_sum₂, kh_apply_eq_sum]
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := (G.kh (Finsupp.single y'' 1)).support)) _
      (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := (G'.hk (Finsupp.single y 1)).support)) _
      (fun _ _ => zero_mul _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hG, hG', mul_comm]
end
end HeckeTransposeEvaluation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TransposeKernelCount
open IntegralModel₂ GoodModificationReduction HeckeTransposeEvaluation Classical
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} {w : DegreeSwap ν n q X Δ U st Y Q d i} {μ : ModelModification Λ w.XP}
theorem middle_mem_parahoricOpen {g g'} {y' m y : w.XP.Pt} (h1 : (w.UP g).Rel y' m) (h2 : (w.UP g').Rel m y) (hy' : y'.red.pt ∈ w.YP)
    (hy : y.red.pt ∈ w.YP) : m.red.pt ∈ w.YP := by
  rw [w.lim.mem] at hy' hy ⊢
  intro j
  exact le_antisymm ((w.mono g j y' m h1).trans (hy' j).le) ((hy j).symm.le.trans (w.mono g' j m y h2))
def TrG {A' A : IntegralModel₂ O K} (G : WeightedCorrespondence A' A) : Prop :=
  (∀ y y', G.hk (Finsupp.single y 1) y' = G.kh (Finsupp.single y' 1) y) ∧
    ∀ y y', G.hk (Finsupp.single y 1) y' ≠ 0 → G.Rel y' y
theorem exists_rel_of_reduced_count_ne_zero {A' A : IntegralModel₂ O K} (G : WeightedCorrespondence A' A) (hT : TrG G) (m : A'.Pt) (x : A.SpecialFibrePoints₂)
    (h : (G.kh (Finsupp.single m 1)).mapDomain Pt.red x ≠ 0) : ∃ y, G.Rel m y ∧ y.red = x := by
  have hx : x ∈ ((G.kh (Finsupp.single m 1)).mapDomain Pt.red).support := Finsupp.mem_support_iff.2 h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  refine ⟨y, hT.2 _ _ ?_, rfl⟩
  rw [hT.1]; exact Finsupp.mem_support_iff.1 hy
theorem mapDomain_red_kh_eq_sum {A' A : IntegralModel₂ O K} (G : WeightedCorrespondence A' A) (v : A'.Pt →₀ ℤ) (x : A.SpecialFibrePoints₂) :
    (G.kh v).mapDomain Pt.red x = v.sum fun m c => c * (G.kh (Finsupp.single m 1)).mapDomain Pt.red x := by
  have e : ∀ u : A.Pt →₀ ℤ, u.mapDomain Pt.red = Finsupp.mapDomain.addMonoidHom Pt.red u := fun _ => rfl
  rw [WeightedCorrespondence.kh, Finsupp.linearCombination_apply, e, map_finsuppSum, Finsupp.sum_apply]
  simp only [← e, Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.linearCombination_single, one_smul]
variable (hg : Good w μ)
include hg
theorem reduced_count_eq_sigma {g} (hg3 : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) (G : WeightedCorrespondence μ.B μ.B) (hG : IsLift (w.UP g) μ μ G)
    (m : μ.B.Pt) (hm : (m.map μ.a μ.ov).red.pt ∈ w.YP) (x : μ.B.SpecialFibrePoints₂) (hx : (x.map μ.a μ.ov).pt ∈ w.YP) :
    (G.kh (Finsupp.single m 1)).mapDomain Pt.red x = w.σ g (m.map μ.a μ.ov).red (x.map μ.a μ.ov) := by
  rw [((w.hρ g hg3).2 _ hm).1 _ hx, ← hG.2.2 m, ← Finsupp.mapDomain_comp]
  have : (Pt.red ∘ fun y : μ.B.Pt => y.map μ.a μ.ov) = (fun x : μ.B.SpecialFibrePoints₂ => x.map μ.a μ.ov) ∘ Pt.red :=
    funext fun y => (red_map_eq_map_red _ _ y).symm
  rw [this, Finsupp.mapDomain_comp]
  exact (ReducedHeckeEvaluation.mapDomain_at _ _ _ fun a e => closedPoint_eq_of_map_mem_parahoricOpen hg hx e).symm
theorem reduced_transposed_count_comp_lifts {a b} (ha3 : a = none ∨ a = some w.g₁ ∨ a = some w.g₂) (hb3 : b = none ∨ b = some w.g₁ ∨ b = some w.g₂)
    (Ga Gb : WeightedCorrespondence μ.B μ.B) (hGa : IsLift (w.UP a) μ μ Ga) (hGb : IsLift (w.UP b) μ μ Gb) (hTa : TrG Ga) (hTb : TrG Gb)
    (y' : μ.B.Pt) (hy' : (y'.map μ.a μ.ov).red.pt ∈ w.YP) (x : μ.B.SpecialFibrePoints₂) (hx : (x.map μ.a μ.ov).pt ∈ w.YP) :
    (Gb.kh (Ga.kh (Finsupp.single y' 1))).mapDomain Pt.red x =
      lin (w.σ b) (w.σ a (y'.map μ.a μ.ov).red) (x.map μ.a μ.ov) := by
  rw [mapDomain_red_kh_eq_sum]
  set T' : w.XP.SpecialFibrePoints₂ → ℤ := fun x₁ => if x₁.pt ∈ w.YP then w.σ b x₁ (x.map μ.a μ.ov) else 0 with hT'
  rw [Finsupp.sum_congr (g2 := fun m c => c * T' (m.map μ.a μ.ov).red) (fun m hm => by
    simp only [hT']
    by_cases hmY : (m.map μ.a μ.ov).red.pt ∈ w.YP
    · rw [if_pos hmY, reduced_count_eq_sigma hg hb3 Gb hGb m hmY x hx]
    · rw [if_neg hmY]
      by_cases h0 : (Gb.kh (Finsupp.single m 1)).mapDomain Pt.red x = 0
      · rw [h0]
      · exfalso
        obtain ⟨y, hr, rfl⟩ := exists_rel_of_reduced_count_ne_zero Gb hTb m _ h0
        have hr' : Ga.Rel y' m := hTa.2 _ _ (by rw [hTa.1]; exact Finsupp.mem_support_iff.1 hm)
        refine hmY (middle_mem_parahoricOpen ((hGa.1 _ _).1 hr') ((hGb.1 _ _).1 hr) hy' ?_)
        rw [← red_map_eq_map_red]; exact hx)]
  rw [← Finsupp.sum_mapDomain_index (h := fun x₁ c => c * T' x₁) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  have hκ : (Ga.kh (Finsupp.single y' 1)).mapDomain (fun m : μ.B.Pt => (m.map μ.a μ.ov).red) =
      ((w.UP a).kh (Finsupp.single (y'.map μ.a μ.ov) 1)).mapDomain Pt.red := by
    rw [← hGa.2.2 y', ← Finsupp.mapDomain_comp]; rfl
  rw [hκ, lin, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  have hD := (w.hρ a ha3).2 _ hy'
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left (fun x₁ c => c * T' x₁) (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  simp only [hT', Finsupp.smul_apply, smul_eq_mul]
  by_cases h1 : x₁.pt ∈ w.YP
  · rw [if_pos h1, hD.1 _ h1]
  · rw [if_neg h1, hD.2 _ h1, mul_zero, zero_mul]
end TransposeKernelCount
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ReducedPathStability
open IntegralModel₂ GoodModificationReduction TransposeKernelCount Classical
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} {w : DegreeSwap ν n q X Δ U st Y Q d i} {μ : ModelModification Λ w.XP}
theorem path_red (hfin : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₂ (w.UP g).o₂ = y}.Finite)
    {g g'} (h3 : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) (h3' : g' = none ∨ g' = some w.g₁ ∨ g' = some w.g₂)
    {y' m y : w.XP.Pt} (h1 : (w.UP g).Rel y' m) (h2 : (w.UP g').Rel m y) (hy' : y'.red.pt ∈ w.YP)
    (hy : y.red.pt ∈ w.YP) : y'.red ∈ (w.ρ g' y.red).support.biUnion fun x₁ => (w.ρ g x₁).support := by
  have hm := middle_mem_parahoricOpen h1 h2 hy' hy
  refine Finset.mem_biUnion.2 ⟨m.red, ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, ((w.hρ g' h3').1 y hy).1 _ hm]
    exact ReducedHeckeEvaluation.mapDomain_red_hk_ne_zero_of_rel _ (hfin g' y) h2
  · rw [Finsupp.mem_support_iff, ((w.hρ g h3).1 m hm).1 _ hy']
    exact ReducedHeckeEvaluation.mapDomain_red_hk_ne_zero_of_rel _ (hfin g m) h1
theorem path_der (hfin : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₁ (w.UP g).o₁ = y}.Finite)
    {g g'} (h3 : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) (h3' : g' = none ∨ g' = some w.g₁ ∨ g' = some w.g₂)
    {y m y' : w.XP.Pt} (h1 : (w.UP g).Rel y m) (h2 : (w.UP g').Rel m y') (hy : y.red.pt ∈ w.YP)
    (hy' : y'.red.pt ∈ w.YP) : y'.red ∈ (w.σ g y.red).support.biUnion fun x₁ => (w.σ g' x₁).support := by
  have hm := middle_mem_parahoricOpen h1 h2 hy hy'
  refine Finset.mem_biUnion.2 ⟨m.red, ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, ((w.hρ g h3).2 y hy).1 _ hm]
    exact ReducedHeckeEvaluation.mapDomain_red_kh_ne_zero_of_rel _ (hfin g y) h1
  · rw [Finsupp.mem_support_iff, ((w.hρ g' h3').2 m hm).1 _ hy']
    exact ReducedHeckeEvaluation.mapDomain_red_kh_ne_zero_of_rel _ (hfin g' m) h2
variable (hg : Good w μ)
include hg
theorem finite_related_closedPoints_of_bound {s : TruncationPiece μ.B.M} (hs : μ.Rep (s.Y : Set μ.B.M)ᶜ w.tN) (R : μ.B.Pt → μ.B.Pt → Prop)
    (S : w.XP.SpecialFibrePoints₂ → Finset w.XP.SpecialFibrePoints₂)
    (hR : ∀ y' y, R y' y → y'.red.pt ∈ s.Y → y.red.pt ∈ s.Y → (y'.map μ.a μ.ov).red ∈ S (y.map μ.a μ.ov).red)
    (x : μ.B.SpecialFibrePoints₂) (hx : x.pt ∈ s.Y) :
    {x' : μ.B.SpecialFibrePoints₂ | x'.pt ∈ s.Y ∧ ∃ y' y, R y' y ∧ y'.red = x' ∧ y.red = x}.Finite := by
  refine (((S (x.map μ.a μ.ov)).finite_toSet.inter_of_left {x₀ : w.XP.SpecialFibrePoints₂ | x₀.pt ∈ w.YP}).preimage
    (fun x₁ h₁ x₂ _ e => (closedPoint_eq_of_map_mem_parahoricOpen hg h₁.2 e.symm).symm)).subset ?_
  rintro x' ⟨hx', y', y, hr, rfl, rfl⟩
  refine ⟨?_, (mem_pieceOpen_iff_map_mem_parahoricOpen hg hs _).1 hx'⟩
  have := hR y' y hr hx' hx
  rw [← red_map_eq_map_red, ← red_map_eq_map_red] at this
  exact this
theorem z_stab {s : TruncationPiece μ.B.M} (hs : μ.Rep (s.Y : Set μ.B.M)ᶜ w.tN) {TZ : Set μ.B.M} (hTZ : μ.Rep TZ w.pointsReducingIntoZ) {g g'}
    (G G' : WeightedCorrespondence μ.B μ.B) (hG : IsLift (w.UP g) μ μ G) (hG' : IsLift (w.UP g') μ μ G') {y' m y : μ.B.Pt}
    (h1 : G.Rel y' m) (h2 : G'.Rel m y) (hy' : y'.red.pt ∈ s.Y) (hy : y.red.pt ∈ s.Y) :
    (y'.red.pt ∈ TZ ↔ y.red.pt ∈ TZ) := by
  have e1 := (mem_pieceOpen_iff_map_mem_parahoricOpen hg hs _).1 hy'
  have e2 := (mem_pieceOpen_iff_map_mem_parahoricOpen hg hs _).1 hy
  rw [red_map_eq_map_red] at e1 e2
  have h1' := (hG.1 _ _).1 h1
  have h2' := (hG'.1 _ _).1 h2
  have hm := middle_mem_parahoricOpen h1' h2' e1 e2
  rw [mem_iff_map_mem_divisor hg hTZ, mem_iff_map_mem_divisor hg hTZ, red_map_eq_map_red, red_map_eq_map_red]
  exact (w.Z_st g _ _ h1' e1 hm).trans (w.Z_st g' _ _ h2' hm e2)
end ReducedPathStability
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TruncationPieceSmoothness
open IntegralModel₂ MiddleDegreeVanishing GoodModificationReduction LimitPieceOperatorVanishing GoodModificationExistence HeckeTransposeEvaluation TransposeKernelCount ReducedPathStability Classical
theorem pair_eq_closedPair {X : SmallScheme₂} (t : ClosedPair X) (A : Set X) (hA : IsClosed A) (h1 : t.T = A) (h2 : t.T' = ∅) : t = ClosedPair.cl A hA := by
  obtain ⟨T, T', _, _⟩ := t
  cases h1; cases h2; rfl
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ}
  {J Gn : Type} [DecidableEq J] {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens}
  {Q : MvPolynomial Gn ℤ} {d : J → ℕ} {i : J} {w : DegreeSwap ν n q X Δ U st Y Q d i} {μ : ModelModification Λ w.XP}
theorem smooth_s (hg : Good w μ) {s : TruncationPiece μ.B.M} (hs : μ.Rep (s.Y : Set μ.B.M)ᶜ w.tN) :
    SmoothOfRelativeDimension n (s.Y.ι ≫ μ.B.f) := by
  have := hg.iso
  have := w.lim.sm
  have hle : s.Y ≤ μ.a ⁻¹ᵁ w.YP := fun p hp => pieceOpen_subset_preimage_parahoricOpen hg hs hp
  have e : s.Y.ι ≫ μ.B.f = μ.B.M.homOfLE hle ≫ (μ.a ∣_ w.YP) ≫ w.YP.ι ≫ w.XP.f := by
    rw [← Category.assoc (μ.a ∣_ w.YP), morphismRestrict_ι, Category.assoc, μ.ov, ← Category.assoc,
      Scheme.homOfLE_ι]
  rw [e]
  have : SmoothOfRelativeDimension (0 + (0 + n)) (μ.B.M.homOfLE hle ≫ (μ.a ∣_ w.YP) ≫ w.YP.ι ≫ w.XP.f) :=
    inferInstance
  simpa using this
end TruncationPieceSmoothness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing GoodModificationReduction LimitPieceOperatorVanishing GoodModificationExistence HeckeTransposeEvaluation TransposeKernelCount ReducedPathStability TruncationPieceSmoothness Classical
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem stB3 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) : SwapAnnihilationSecondStep Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w f b hf
  have md := h.md O K hl hL
  have A1 := h1 O K hl hL w.XP
  obtain ⟨μ, hg, hpb, ⟨TF, hTF⟩, ⟨TN, hTN⟩, ⟨TZ, hTZ⟩⟩ := good_mod w h h1 hl hL
  have fam : Fam Λ w.UP := ⟨md.2.1 w.XP w.qp, w.comm⟩
  have c4 := A1.2.2.2.1 μ
  have c3 := A1.2.2.1 μ
  have req : ∀ {T T' : Set μ.B.M} {S' : Set w.XP.Pt}, μ.Rep T S' → μ.Rep T' S' → T = T' := fun h h' =>
    subset_antisymm ((c3 _ _ _ _ h h').1.2 subset_rfl) ((c3 _ _ _ _ h' h).1.2 subset_rfl)
  obtain ⟨sP, rP⟩ := A1.2.1 μ w.pP ⟨_, hTF⟩ ⟨_, hTN⟩ ⟨_, c4.2⟩ ⟨_, c4.1⟩
  obtain ⟨sE, rE⟩ := A1.2.1 μ w.pe ⟨_, hTF⟩ ⟨_, (c3 _ _ _ _ hTN hTZ).2.1⟩ ⟨_, c4.2⟩ ⟨_, c4.1⟩
  have c10 := A1.2.2.2.2.2.2.2.2.2 _ w.UP fam
  obtain ⟨ρ', hρ', -⟩ := c10.1 μ sE w.pe b rE (stable_pe_UP w)
  obtain ⟨ρ, hρ, -⟩ := c10.1 μ sP w.pP b rP (stable_pP_UP w)
  have hadm : ∀ g (G : WeightedCorrespondence μ.B μ.B), IsLift (w.UP g) μ μ G → G.Adm sP sP ∧ G.Adm sE sE := fun g G hG =>
    ⟨A1.2.2.2.2.2.2.2.2.1 w.XP μ μ G sP sP w.pP w.pP rP rP (w.UP g).Rel (fun y' y hr => (hG.1 y' y).1 hr)
      (stable_pP_UP w g),
    A1.2.2.2.2.2.2.2.2.1 w.XP μ μ G sE sE w.pe w.pe rE rE (w.UP g).Rel (fun y' y hr => (hG.1 y' y).1 hr)
      (stable_pe_UP w g)⟩
  have hlift : ∀ g, ∃ G : WeightedCorrespondence μ.B μ.B, IsLift (w.UP g) μ μ G ∧ TrG G := fun g => by
    obtain ⟨G, h1, h2, h3, -⟩ := (h.gc O K hl hL).1 w.XP w.XP (w.UP g) μ μ
    obtain ⟨-, t1, t2, -⟩ := (h.gc O K hl hL).2.2.2 μ.B μ.B G
    exact ⟨G, ⟨h1, h2, h3⟩, t1, t2⟩
  obtain ⟨Gn, hGn, TGn⟩ := hlift none
  obtain ⟨G1, hG1, TG1⟩ := hlift (some w.g₁)
  obtain ⟨G2, hG2, TG2⟩ := hlift (some w.g₂)
  obtain ⟨Dnn, rnn, knn, -, onn⟩ := h.operatorComposition O K hl hL μ.B μ.B μ.B Gn Gn hpb hpb
  obtain ⟨D12, r12, k12, -, o12⟩ := h.operatorComposition O K hl hL μ.B μ.B μ.B G1 G2 hpb hpb
  obtain ⟨δ, rδ, kδ, oδ⟩ := h.ol O K hl hL μ.B μ.B Dnn D12 1 (-w.c) hpb
  obtain ⟨-, Tδ1, -, -⟩ := (h.gc O K hl hL).2.2.2 μ.B μ.B δ
  have anP := onn sP sP sP (hadm _ _ hGn).1 (hadm _ _ hGn).1
  have anE := onn sE sE sE (hadm _ _ hGn).2 (hadm _ _ hGn).2
  have a1P := o12 sP sP sP (hadm _ _ hG1).1 (hadm _ _ hG2).1
  have a1E := o12 sE sE sE (hadm _ _ hG1).2 (hadm _ _ hG2).2
  have aδP := oδ sP sP anP.1 a1P.1
  have aδE := oδ sE sE anE.1 a1E.1
  have hsY : (sE.Y : Set μ.B.M) = (sP.Y : Set μ.B.M) \ TZ := by
    have e : (sE.Y : Set μ.B.M)ᶜ = (sP.Y : Set μ.B.M)ᶜ ∪ TZ := req rE.2.1 ((c3 _ _ _ _ rP.2.1 hTZ).2.1)
    rw [Set.diff_eq, ← compl_compl (sE.Y : Set μ.B.M), e, Set.compl_union, compl_compl]
  have htP : sP.t = spP μ.B := pair_eq_closedPair _ _ _ (req rP.2.2.1 c4.2) (req rP.2.2.2 c4.1)
  have htE : sE.t = spP μ.B := pair_eq_closedPair _ _ _ (req rE.2.2.1 c4.2) (req rE.2.2.2 c4.1)
  have hF : sE.F = sP.F := req rE.1 rP.1
  have hfin2 : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₂ (w.UP g).o₂ = y}.Finite :=
    fun g y => (correspondence_finite_fibres (w.UP g) (md.1 (w.UP g).C).2.2.2.2.2.2.1).1 y
  have hfin1 : ∀ g (y : w.XP.Pt), {z : (w.UP g).C.Pt | z.map (w.UP g).c₁ (w.UP g).o₁ = y}.Finite :=
    fun g y => (correspondence_finite_fibres (w.UP g) (md.1 (w.UP g).C).2.2.2.2.2.2.1).2 y
  have hYP : ∀ y : μ.B.Pt, y.red.pt ∈ sP.Y → (y.map μ.a μ.ov).red.pt ∈ w.YP := fun y hy => by
    rw [← red_map_eq_map_red]; exact (mem_pieceOpen_iff_map_mem_parahoricOpen hg rP.2.1 _).1 hy
  have path : ∀ y' y, δ.Rel y' y → (∃ m, Gn.Rel y' m ∧ Gn.Rel m y) ∨ (∃ m, G1.Rel y' m ∧ G2.Rel m y) := by
    intro y' y hr
    rcases (rδ y' y).1 hr with h | h
    · exact Or.inl ((rnn y' y).1 h)
    · exact Or.inr ((r12 y' y).1 h)
  have hqf : δ.HasFiniteTargets sP.Y sP.Y := fun x hx => finite_related_closedPoints_of_bound hg rP.2.1 δ.Rel
      (fun x₀ => ((w.ρ none x₀).support.biUnion fun x₁ => (w.ρ none x₁).support) ∪
        ((w.ρ (some w.g₂) x₀).support.biUnion fun x₁ => (w.ρ (some w.g₁) x₁).support))
      (fun y' y hr hy' hy => by
        rcases path y' y hr with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
        · exact Finset.mem_union_left _ (path_red hfin2 (Or.inl rfl) (Or.inl rfl) ((hGn.1 _ _).1 h1)
            ((hGn.1 _ _).1 h2) (hYP _ hy') (hYP _ hy))
        · exact Finset.mem_union_right _ (path_red hfin2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            ((hG1.1 _ _).1 h1) ((hG2.1 _ _).1 h2) (hYP _ hy') (hYP _ hy))) x hx
  have hqf' : δ.flip.HasFiniteTargets sP.Y sP.Y := fun x hx => finite_related_closedPoints_of_bound hg rP.2.1 δ.flip.Rel
      (fun x₀ => ((w.σ none x₀).support.biUnion fun x₁ => (w.σ none x₁).support) ∪
        ((w.σ (some w.g₁) x₀).support.biUnion fun x₁ => (w.σ (some w.g₂) x₁).support))
      (fun y' y hr hy' hy => by
        obtain ⟨z, hz1, hz2⟩ := hr
        rcases path y y' ⟨z, hz2, hz1⟩ with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
        · exact Finset.mem_union_left _ (path_der hfin1 (Or.inl rfl) (Or.inl rfl) ((hGn.1 _ _).1 h1)
            ((hGn.1 _ _).1 h2) (hYP _ hy) (hYP _ hy'))
        · exact Finset.mem_union_right _ (path_der hfin1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            ((hG1.1 _ _).1 h1) ((hG2.1 _ _).1 h2) (hYP _ hy) (hYP _ hy'))) x hx
  have hzs : ∀ y' y, δ.Rel y' y → y'.red.pt ∈ sP.Y → y.red.pt ∈ sP.Y → (y'.red.pt ∈ TZ ↔ y.red.pt ∈ TZ) := by
    intro y' y hr hy' hy
    rcases path y' y hr with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
    · exact z_stab hg rP.2.1 hTZ Gn Gn hGn hGn h1 h2 hy' hy
    · exact z_stab hg rP.2.1 hTZ G1 G2 hG1 hG2 h1 h2 hy' hy
  have hkv : ∀ y' : μ.B.Pt, y'.red.pt ∈ sP.Y → y'.red.pt ∈ TZ → ∀ x : μ.B.SpecialFibrePoints₂, x.pt ∈ sP.Y →
      (δ.kh (Finsupp.single y' 1)).mapDomain Pt.red x = 0 := by
    intro y' hy' hz x hx
    have hform : δ.kh (Finsupp.single y' 1) = Gn.kh (Gn.kh (Finsupp.single y' 1)) +
        (-w.c) • G2.kh (G1.kh (Finsupp.single y' 1)) := by
      ext y
      rw [← Tδ1 y y', kδ, knn, k12]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.add_apply,
        Finsupp.smul_apply, one_smul, smul_eq_mul]
      rw [tr_comp Gn Gn TGn.1 TGn.1, tr_comp G1 G2 TG1.1 TG2.1]
    have hxY : (x.map μ.a μ.ov).pt ∈ w.YP := (mem_pieceOpen_iff_map_mem_parahoricOpen hg rP.2.1 x).1 hx
    have hy'Z : (y'.map μ.a μ.ov).red.pt ∈ w.Z := by rw [← red_map_eq_map_red]; exact (mem_iff_map_mem_divisor hg hTZ _).1 hz
    rw [hform, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.add_apply, Finsupp.smul_apply,
      reduced_transposed_count_comp_lifts hg (Or.inl rfl) (Or.inl rfl) Gn Gn hGn hGn TGn TGn y' (hYP _ hy') x hxY,
      reduced_transposed_count_comp_lifts hg (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) G1 G2 hG1 hG2 TG1 TG2 y' (hYP _ hy') x hxY]
    have e3 := congrArg (fun f => f (x.map μ.a μ.ov)) (w.Z_σ _ (hYP _ hy') hy'Z)
    simp only [Finsupp.smul_apply, smul_eq_mul] at e3
    rw [e3, smul_eq_mul]; ring
  have := smooth_s hg rP.2.1 (n := n)
  have hsh := h.sh O K hl hL μ.B δ n sP sE TZ hpb hTZ.1 hTZ.2.1 (SmoothDivisorOverLimitOpen.divLoc hg hTZ sP.Y (pieceOpen_subset_preimage_parahoricOpen hg rP.2.1))
    rP.1.2.1 (Set.compl_subset_comm.1 rP.2.1.2.1) htP htE hF hsY aδP.1 aδE.1 hqf hqf' hzs hkv b
  have hDP : ρ' w.QuadraticRelationPoly = δ.op Λ sE sE b := by
    have hC : ρ' (MvPolynomial.C w.c) = (w.c : Module.End Λ (HS Λ μ.B sE b)) := by
      rw [eq_intCast MvPolynomial.C, map_intCast]
    have hcomm : ρ' (MvPolynomial.X (some w.g₁)) * ρ' (MvPolynomial.X (some w.g₂)) =
        ρ' (MvPolynomial.X (some w.g₂)) * ρ' (MvPolynomial.X (some w.g₁)) := by
      rw [← map_mul, mul_comm, map_mul]
    rw [DegreeSwap.QuadraticRelationPoly, map_sub, map_pow, map_mul, map_mul, hC, hcomm, pow_two, ← zsmul_eq_mul, sub_eq_add_neg, ← neg_smul,
      aδE.2, anE.2, a1E.2, one_smul, hρ' none Gn hGn, hρ' _ G1 hG1, hρ' _ G2 hG2]
    rfl
  obtain ⟨o, -, ho⟩ := ((h.mo O K hl hL ν w.XP _ w.ΔP).2.2.2.1 μ).1
  have hto : w.pP.HasPieceMap w.pe := fun y' y e => by
    subst e
    exact ⟨id, fun h _ => ⟨fun hh => h (Or.inl hh), fun _ => trivial, id⟩⟩
  refine c10.2.2.1 μ sE w.pe b ρ' w.uP (f * w.QuadraticRelationPoly) rE (stable_pe_UP w) hρ' fun z => ?_
  obtain ⟨x, hx⟩ := hsh z
  obtain ⟨m, hm⟩ := hf μ sP ρ rP hρ x
  refine ⟨m, ?_⟩
  have heq := c10.2.1 μ μ o sP sE w.pP w.pe b ρ ρ' rP rE hto (stable_pP_UP w) (stable_pe_UP w) hρ hρ' (w.uP ^ m * f) x
  rw [ho, hm, map_zero] at heq
  rw [← mul_assoc, map_mul, Module.End.mul_apply, hDP, ← hx, ← heq]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace ReducedRelationSupport
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

theorem rel_of_red {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (y : A.Pt) (hfin : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite)
    (x' : A'.SpecialFibrePoints₂) (h : (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x' ≠ 0) : ∃ y', γ.Rel y' y ∧ y'.red = x' := by
  classical
  have : Fintype {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} := hfin.fintype
  rw [ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, Finsupp.mapDomain_finset_sum,
    Finsupp.finset_sum_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.mapDomain_single, Finsupp.single_apply] at hz
  split_ifs at hz with he
  · exact ⟨_, ⟨z.1, rfl, z.2⟩, he⟩
  · exact absurd rfl hz

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i}

include h hl hL in
theorem supp (g : Option {g // g ≠ S.st i}) (hg : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) (x₀ : w.XP.SpecialFibrePoints₂)
    (h₀ : x₀.pt ∈ w.YP ∧ x₀.pt ∉ w.Z) (x₀' : w.XP.SpecialFibrePoints₂) (hne : w.ρ g x₀ x₀' ≠ 0) : x₀'.pt ∈ w.YP ∧ x₀'.pt ∉ w.Z := by
  obtain ⟨y, rfl⟩ := LocusPointBijection.lift hL x₀
  have hR := (w.hρ g hg).1 y h₀.1
  have hY : x₀'.pt ∈ w.YP := by
    by_contra hn; exact hne (hR.2 x₀' hn)
  refine ⟨hY, fun hz => ?_⟩
  rw [hR.1 x₀' hY] at hne
  have hg' : Function.Injective (Pt.gen : (w.UP g).C.Pt → _) := ((h.md O K hl hL).1 (w.UP g).C).2.2.2.2.2.2.1
  obtain ⟨y', hr, rfl⟩ := rel_of_red _ y ((correspondence_finite_fibres _ hg').1 y) x₀' hne
  exact h₀.2 ((w.Z_st g y' y hr hY h₀.1).mp hz)

end ReducedRelationSupport
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace CountSupportInjectivity
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
  (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b)

include h hl hL in
theorem injOn_parahoric_closedPoint_map : Set.InjOn (fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) {x | x.pt ∈ c.sP.L} :=
  fun _ h₁ _ _ he => LocusPointBijection.parahoric_closedPoint_map_inj h hl hL c h₁ he

include h hl hL hd' in
theorem injOn_iwahori_closedPoint_map : Set.InjOn (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) {x | x.pt ∈ c.s.L} :=
  fun _ h₁ _ _ he => LocusPointBijection.iwahori_closedPoint_map_inj h hl hL hd' c h₁ he

def parahoricPulledBackCount (g : Option {g // g ≠ S.st i}) (x : c.μP.B.SpecialFibrePoints₂) : c.μP.B.SpecialFibrePoints₂ →₀ ℤ :=
  FinsuppPullbackInjOn.pull _ _ (injOn_parahoric_closedPoint_map h hl hL c) (w.ρ g (x.map c.μP.a c.μP.ov))

def cU (x : c.μ.B.SpecialFibrePoints₂) : c.μ.B.SpecialFibrePoints₂ →₀ ℤ :=
  FinsuppPullbackInjOn.pull _ _ (injOn_iwahori_closedPoint_map h hl hL hd' c) (w.ρU true (x.map c.μ.a c.μ.ov))

include h hl hL in
theorem mapDomain_parahoricCount (g : Option {g // g ≠ S.st i}) (hg : g = none ∨ g = some w.g₁ ∨ g = some w.g₂) {x : c.μP.B.SpecialFibrePoints₂}
    (hx : x.pt ∈ c.sP.L) : (parahoricPulledBackCount h hl hL c g x).mapDomain (fun x => x.map c.μP.a c.μP.ov) = w.ρ g (x.map c.μP.a c.μP.ov) := by
  refine FinsuppPullbackInjOn.map_pull _ fun y hy => ?_
  have hm := ReducedRelationSupport.supp h hl hL g hg _ ((LocusPointBijection.mem_parahoricLocus_iff hL c x).mp hx) y hy
  obtain ⟨x', rfl⟩ := PointMapFunctoriality.exists_closedPoint_map_eq hL c.μP ((h.md O K hl hL).2.2.1 w.XP c.μP).2.1 y
  exact ⟨x', (LocusPointBijection.mem_parahoricLocus_iff hL c x').mpr hm, rfl⟩

include h hl hL hd' in
theorem mapDomain_iwahoriOperatorCount {x : c.μ.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.s.L) :
    (cU h hl hL hd' c x).mapDomain (fun x => x.map c.μ.a c.μ.ov) = w.ρU true (x.map c.μ.a c.μ.ov) := by
  refine FinsuppPullbackInjOn.map_pull _ fun y hy => ?_
  have hx' := (LocusPointBijection.mem_locus_iff_map_mem_stratum hL hd' c x).mp hx
  obtain ⟨y₀, hy₀⟩ := LocusPointBijection.lift hL (x.map c.μ.a c.μ.ov)
  have hR := w.hρU true y₀ (by rw [hy₀, LocusPointBijection.yd]; exact hx')
  have hm : y.pt ∈ S.Y (fun j => d j + if j = i then 1 else 0) := by
    by_contra hn
    rw [← hy₀] at hy
    exact hy (hR.2 y (by rw [LocusPointBijection.yd]; exact hn))
  obtain ⟨x', rfl⟩ := PointMapFunctoriality.exists_closedPoint_map_eq hL c.μ ((h.md O K hl hL).2.2.1 S.X c.μ).2.1 y
  exact ⟨x', (LocusPointBijection.mem_locus_iff_map_mem_stratum hL hd' c x').mpr hm, rfl⟩

theorem lin_single {α β : Type} (f : α → β) (v : α →₀ ℤ) : lin (fun x => Finsupp.single (f x) 1) v = v.mapDomain f := by
  simp [lin, Finsupp.linearCombination_apply, Finsupp.mapDomain]

def cS [Nonempty c.μ.B.SpecialFibrePoints₂] (x : c.μP.B.SpecialFibrePoints₂) : c.μP.B.SpecialFibrePoints₂ →₀ ℤ :=
  (cU h hl hL hd' c (CoverClosedPointInverse.bt c x)).mapDomain fun x => x.map c.p'.π c.p'.ov

include h hl hL hd' in
theorem cS_supp [Nonempty c.μ.B.SpecialFibrePoints₂] (x x' : c.μP.B.SpecialFibrePoints₂) (hx' : x'.pt ∉ c.sP.L) : cS h hl hL hd' c x x' = 0 :=
  FinsuppPullbackInjOn.mapDomain_eq_zero_of_forall_ne (L := {x | x.pt ∈ c.s.L}) (fun z hz => by by_contra hn; exact hz (FinsuppPullbackInjOn.pull_eq_zero_of_notMem hn))
    fun z hz he => hx' (he ▸ LocusPointBijection.cover_map_mem_locallyClosed hL hd' c hz)

include h hl hL hd' in
theorem mapDomain_swapCount [Nonempty c.μ.B.SpecialFibrePoints₂] {x : c.μP.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.sP.L) :
    (cS h hl hL hd' c x).mapDomain (fun x => x.map c.μP.a c.μP.ov) = w.ρS true (x.map c.μP.a c.μP.ov) := by
  obtain ⟨hb1, hb2⟩ := CoverClosedPointInverse.bt2 h hl hL hd' c hx
  have hb1' := (LocusPointBijection.mem_locus_iff_map_mem_stratum hL hd' c _).mp hb1
  rw [cS, ← Finsupp.mapDomain_comp]
  have e : ((fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) ∘ fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.p'.π c.p'.ov) =
      (fun x : S.X.SpecialFibrePoints₂ => x.map w.p.π w.p.ov) ∘ fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov := by
    funext z; exact LocusPointBijection.parahoricModification_closedPoint_map_comm c z
  rw [e, Finsupp.mapDomain_comp, mapDomain_iwahoriOperatorCount h hl hL hd' c hb1, ← w.hρS true _ (by rw [LocusPointBijection.yd]; exact hb1'),
    ← LocusPointBijection.parahoricModification_closedPoint_map_comm, hb2]

end CountSupportInjectivity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace CountSupportEvaluation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
  (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b)

theorem pt_mem_of_cP_ne_zero (g : Option {g // g ≠ S.st i}) (x x' : c.μP.B.SpecialFibrePoints₂) (hne : CountSupportInjectivity.parahoricPulledBackCount h hl hL c g x x' ≠ 0) :
    x'.pt ∈ c.sP.L := by
  by_contra hn; exact hne (FinsuppPullbackInjOn.pull_eq_zero_of_notMem hn)

theorem cS_supp' [Nonempty c.μ.B.SpecialFibrePoints₂] (x x' : c.μP.B.SpecialFibrePoints₂) (hne : CountSupportInjectivity.cS h hl hL hd' c x x' ≠ 0) :
    x'.pt ∈ c.sP.L := by
  by_contra hn; exact hne (CountSupportInjectivity.cS_supp h hl hL hd' c x x' hn)

theorem evalP (g : Option {g // g ≠ S.st i}) {x'' : c.μP.B.SpecialFibrePoints₂} (hx'' : x''.pt ∈ c.sP.L) (u : c.μP.B.SpecialFibrePoints₂ →₀ ℤ)
    (hu : ∀ x, u x ≠ 0 → x.pt ∈ c.sP.L) :
    lin (CountSupportInjectivity.parahoricPulledBackCount h hl hL c g) u x'' = lin (w.ρ g) (u.mapDomain fun x => x.map c.μP.a c.μP.ov)
      (x''.map c.μP.a c.μP.ov) :=
  FinsuppPullbackInjOn.lin_pull (f := fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) (L := {x : c.μP.B.SpecialFibrePoints₂ | x.pt ∈ c.sP.L}) _ _ u hu hx'' fun _ _ => FinsuppPullbackInjOn.pull_mem hx''

include hd' in
theorem lin_swapCount_eq [Nonempty c.μ.B.SpecialFibrePoints₂] {x'' : c.μP.B.SpecialFibrePoints₂} (hx'' : x''.pt ∈ c.sP.L) (u : c.μP.B.SpecialFibrePoints₂ →₀ ℤ)
    (hu : ∀ x, u x ≠ 0 → x.pt ∈ c.sP.L) :
    lin (CountSupportInjectivity.cS h hl hL hd' c) u x'' = lin (w.ρS true) (u.mapDomain fun x => x.map c.μP.a c.μP.ov)
      (x''.map c.μP.a c.μP.ov) := by
  refine FinsuppPullbackInjOn.lin_pull (f := fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) (L := {x : c.μP.B.SpecialFibrePoints₂ | x.pt ∈ c.sP.L}) _ _ u hu hx'' fun x' hx' => ?_
  rw [← FinsuppPullbackInjOn.mapDomain_mem (CountSupportInjectivity.injOn_parahoric_closedPoint_map h hl hL c) (cS_supp' h hl hL hd' c x') hx'',
    CountSupportInjectivity.mapDomain_swapCount h hl hL hd' c hx']

end CountSupportEvaluation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace CountInversion

theorem coverInverseSwapRelation_holds (Λ : Type) [CommRing Λ] (l : ℕ) (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) : CoverInverseSwapRelation Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w b c hQ
  obtain ⟨Rl, r1, r2, r3, r4, r5⟩ := h.rl O K hl hL
  have pbP := ParahoricModificationData.pbP h hl hL c
  have pbX := ParahoricModificationData.pbX h hl hL c
  have lX := DegreeLocusLimit.parahoricModification_isLimitPiece h h1 hl hL hd' c
  have lP := CoverClosedPointInverse.parahoric_isLimit_and_subset_preimage h1 hl hL c
  obtain ⟨T, hT, hRT⟩ := r5 c.μ.B c.μP.B c.p' c.γ c.sP c.s (CoverClosedPointInverse.bt c) pbP pbX lP.1 lX.1 c.rel c.hk
    (CoverClosedPointInverse.le h1 hl hL c) (ParahoricModificationData.adm_γ h h1 hl hL c) (CoverClosedPointInverse.sF h1 hl hL c) (CoverClosedPointInverse.sY h1 hl hL c)
    (Or.inr (CoverClosedPointInverse.preimage_inter_closure_subset h1 hl hL c)) (fun x' hx' => CoverClosedPointInverse.bt1 h hl hL hd' c hx')
    (fun x hx => CoverClosedPointInverse.bt2 h hl hL hd' c hx)
  have Rγ : Rl c.μP.B c.μ.B c.sP c.s (fun b => c.γ.op Λ c.sP c.s b)
      (fun x => Finsupp.single (x.map c.p'.π c.p'.ov) 1) := by
    refine r1 _ _ c.γ c.sP c.s _ pbP lP.1 lX.1 (ParahoricModificationData.adm_γ h h1 hl hL c) ?_ ?_
    · intro x _
      refine (Set.finite_singleton (x.map c.p'.π c.p'.ov)).subset ?_
      rintro x' ⟨-, y', y, hr, rfl, rfl⟩
      rw [Set.mem_singleton_iff, ← (c.rel y' y).mp hr, PointMapFunctoriality.red_map]
    · intro y _ x' _
      rw [c.hk, Finsupp.mapDomain_single, PointMapFunctoriality.red_map]
  obtain ⟨Gi, hGi1, hGi2, hGi3, -⟩ := (h.gc O K hl hL).1 S.X S.X (S.U (S.st i)) c.μ c.μ
  have hGiL : IsLift (S.U (S.st i)) c.μ c.μ Gi := ⟨hGi1, hGi2, hGi3⟩
  have hρU : (S.U (S.st i)).Red (S.Y fun j => d j + if j = i then 1 else 0) (S.Y fun j => d j + if j = i then 1 else 0)
      (w.ρU true) := by
    have := w.hρU true; rw [LocusPointBijection.yd] at this; exact this
  have RGi : Rl c.μ.B c.μ.B c.s c.s (fun b => Gi.op Λ c.s c.s b) (CountSupportInjectivity.cU h hl hL hd' c) := by
    have := c.isoX
    have hinj := ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.1
    have hfin := (correspondence_finite_fibres (S.U (S.st i)) (((h.md O K hl hL).1 (S.U (S.st i)).C).2.2.2.2.2.2.1)).1
    refine r1 _ _ Gi c.s c.s _ pbX lX.1 lX.1 ?_ ?_ ?_
    · exact (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X c.μ c.μ Gi c.s c.s _ _ c.reps c.reps _
        (fun y' y hR => (hGi1 y' y).mp hR) (CellStability₂.cell_piece_stable S _ (S.st i))
    · exact PointMapFunctoriality.quasiFinite_lift_of_base_counts _ c.μ c.μ Gi hGiL _ _ hinj _ hρU hfin c.s.L c.s.Y (fun x hx => lX.2 hx.1)
        (fun x hx => lX.2 hx)
    · intro y hy x' hx'
      rw [CountSupportInjectivity.cU, FinsuppPullbackInjOn.pull_mem (L := {x : c.μ.B.SpecialFibrePoints₂ | x.pt ∈ c.s.L}) hx']
      refine PointMapFunctoriality.red_lift _ c.μ c.μ Gi hGiL _ _ hinj _ hρU y ?_ x' ?_
      · have := (LocusPointBijection.mem_locus_iff_map_mem_stratum hL hd' c _).mp hy; rwa [PointMapFunctoriality.closedPoint_map_pt] at this
      · have := (LocusPointBijection.mem_locus_iff_map_mem_stratum hL hd' c _).mp hx'; rwa [PointMapFunctoriality.closedPoint_map_pt] at this
  have mkP : ∀ g, (g = none ∨ g = some w.g₁ ∨ g = some w.g₂) → ∃ G : WeightedCorrespondence c.μP.B c.μP.B,
      IsLift (w.UP g) c.μP c.μP G ∧ Rl c.μP.B c.μP.B c.sP c.sP (fun b => G.op Λ c.sP c.sP b) (CountSupportInjectivity.parahoricPulledBackCount h hl hL c g) := by
    intro g hg
    obtain ⟨G, hG1, hG2, hG3, -⟩ := (h.gc O K hl hL).1 w.XP w.XP (w.UP g) c.μP c.μP
    have hGL : IsLift (w.UP g) c.μP c.μP G := ⟨hG1, hG2, hG3⟩
    have : IsIso (c.μP.a ∣_ w.YP) := c.fineP n _ _ w.lim
    have hinj := ((h.md O K hl hL).1 c.μP.B).2.2.2.2.2.1
    have hfin := (correspondence_finite_fibres (w.UP g) (((h.md O K hl hL).1 (w.UP g).C).2.2.2.2.2.2.1)).1
    have hR := (w.hρ g hg).1
    refine ⟨G, hGL, r1 _ _ G c.sP c.sP _ pbP lP.1 lP.1 ?_ ?_ ?_⟩
    · exact (h1 O K hl hL w.XP).2.2.2.2.2.2.2.2.1 w.XP c.μP c.μP G c.sP c.sP _ _ c.repsP c.repsP _
        (fun y' y hr => (hG1 y' y).mp hr) (CuttableCoverAdmissibility.pe_stable w g)
    · exact PointMapFunctoriality.quasiFinite_lift_of_base_counts _ c.μP c.μP G hGL _ _ hinj _ hR hfin c.sP.L c.sP.Y (fun x hx => lP.2 hx.1)
        (fun x hx => lP.2 hx)
    · intro y hy x' hx'
      rw [CountSupportInjectivity.parahoricPulledBackCount, FinsuppPullbackInjOn.pull_mem (L := {x : c.μP.B.SpecialFibrePoints₂ | x.pt ∈ c.sP.L}) hx']
      refine PointMapFunctoriality.red_lift _ c.μP c.μP G hGL _ _ hinj _ hR y ?_ x' ?_
      · have := ((LocusPointBijection.mem_parahoricLocus_iff hL c _).mp hy).1; rwa [PointMapFunctoriality.closedPoint_map_pt] at this
      · have := ((LocusPointBijection.mem_parahoricLocus_iff hL c _).mp hx').1; rwa [PointMapFunctoriality.closedPoint_map_pt] at this
  obtain ⟨GT, hGT, RT⟩ := mkP none (Or.inl rfl)
  obtain ⟨G1, hG1, R1⟩ := mkP (some w.g₁) (Or.inr (Or.inl rfl))
  obtain ⟨G2, hG2, R2⟩ := mkP (some w.g₂) (Or.inr (Or.inr rfl))
  have RGγ := r2 _ _ _ _ _ _ _ _ _ _ pbP pbX Rγ RGi (fun x _ x' hx' => FinsuppPullbackInjOn.pull_eq_zero_of_notMem hx')
  have RS0 := r2 _ _ _ _ _ _ _ _ _ _ pbP pbX RGγ hRT (fun x hx x' hx' => Finsupp.single_eq_of_ne
    (fun e => hx' (e ▸ (CoverClosedPointInverse.bt2 h hl hL hd' c hx).1)))
  have eS : (fun x => lin (fun x => lin (fun x => Finsupp.single (x.map c.p'.π c.p'.ov) 1) (CountSupportInjectivity.cU h hl hL hd' c x))
      (Finsupp.single (CoverClosedPointInverse.bt c x) 1)) = CountSupportInjectivity.cS h hl hL hd' c := by
    funext x
    rw [lin, Finsupp.linearCombination_single, one_smul, CountSupportInjectivity.lin_single]
    rfl
  rw [eS] at RS0
  have Scnt : ∀ x, x.pt ∈ c.sP.L → ∀ x', CountSupportInjectivity.cS h hl hL hd' c x x' ≠ 0 → x'.pt ∈ c.sP.L :=
    fun x _ x' => CountSupportEvaluation.cS_supp' h hl hL hd' c x x'
  have Pcnt : ∀ g x, x.pt ∈ c.sP.L → ∀ x', CountSupportInjectivity.parahoricPulledBackCount h hl hL c g x x' ≠ 0 → x'.pt ∈ c.sP.L :=
    fun g x _ x' => CountSupportEvaluation.pt_mem_of_cP_ne_zero h hl hL c g x x'
  rw [c.act (S.st i) Gi hGiL, c.actP none GT hGT, c.actP (some w.g₁) G1 hG1, c.actP (some w.g₂) G2 hG2]
  refine ⟨T b, (hT b).1, (hT b).2, fun z => ?_, fun z => ?_⟩
  · have RA := r2 _ _ _ _ _ _ _ _ _ _ pbP pbP RT RS0 (fun x _ x' hx' => CountSupportInjectivity.cS_supp h hl hL hd' c x x' hx')
    have RB := r2 _ _ _ _ _ _ _ _ _ _ pbP pbP RS0 RT (fun x _ x' hx' => FinsuppPullbackInjOn.pull_eq_zero_of_notMem hx')
    have RD := r3 _ _ _ _ _ _ _ _ 1 (-1) pbP RA RB
    have hz := r4 _ _ _ _ _ _ RD (fun x hx x'' hx'' => by
      have m := (LocusPointBijection.mem_parahoricLocus_iff hL c x).mp hx
      simp only [Finsupp.add_apply, Finsupp.smul_apply, one_smul, neg_smul, Finsupp.neg_apply]
      rw [CountSupportEvaluation.evalP h hl hL c _ hx'' _ (Scnt x hx), CountSupportInjectivity.mapDomain_swapCount h hl hL hd' c hx,
        CountSupportEvaluation.lin_swapCount_eq h hl hL hd' c hx'' _ (Pcnt _ x hx), CountSupportInjectivity.mapDomain_parahoricCount h hl hL c none (Or.inl rfl) hx,
        (w.rel true _ m.1 m.2).1, add_neg_cancel]) b
    have := congrArg (fun f => f z) hz
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply, one_smul,
      neg_smul, neg_one_smul] at this
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact this)
  · have RA := r2 _ _ _ _ _ _ _ _ _ _ pbP pbP RT RS0 (fun x _ x' hx' => CountSupportInjectivity.cS_supp h hl hL hd' c x x' hx')
    have RSS := r2 _ _ _ _ _ _ _ _ _ _ pbP pbP RS0 RS0 (fun x _ x' hx' => CountSupportInjectivity.cS_supp h hl hL hd' c x x' hx')
    have R21 := r2 _ _ _ _ _ _ _ _ _ _ pbP pbP R1 R2 (fun x _ x' hx' => FinsuppPullbackInjOn.pull_eq_zero_of_notMem hx')
    have RD1 := r3 _ _ _ _ _ _ _ _ 1 (-(w.a true)) pbP RA RSS
    have RD := r3 _ _ _ _ _ _ _ _ 1 (-((q : ℤ) ^ w.b true)) pbP RD1 R21
    have hz := r4 _ _ _ _ _ _ RD (fun x hx x'' hx'' => by
      have m := (LocusPointBijection.mem_parahoricLocus_iff hL c x).mp hx
      have e := congrArg (fun v => v (x''.map c.μP.a c.μP.ov)) (w.rel true _ m.1 m.2).2
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e
      simp only [Finsupp.add_apply, Finsupp.smul_apply, one_smul, smul_eq_mul]
      rw [CountSupportEvaluation.evalP h hl hL c _ hx'' _ (Scnt x hx), CountSupportInjectivity.mapDomain_swapCount h hl hL hd' c hx,
        CountSupportEvaluation.lin_swapCount_eq h hl hL hd' c hx'' _ (Scnt x hx), CountSupportInjectivity.mapDomain_swapCount h hl hL hd' c hx,
        CountSupportEvaluation.evalP h hl hL c _ hx'' _ (Pcnt _ x hx), CountSupportInjectivity.mapDomain_parahoricCount h hl hL c _ (Or.inr (Or.inr rfl)) hx, e]
      ring) b
    have hcomm : G2.op Λ c.sP c.sP b (G1.op Λ c.sP c.sP b z) = G1.op Λ c.sP c.sP b (G2.op Λ c.sP c.sP b z) := by
      have e := congrArg c.ρ' (mul_comm (X (some w.g₂) : MvPolynomial (Option {g // g ≠ S.st i}) ℤ) (X (some w.g₁)))
      rw [map_mul, map_mul, c.actP _ G1 hG1, c.actP _ G2 hG2] at e
      exact congrArg (fun f => f z) e
    have hid : ∀ v, c.γ.op Λ c.sP c.s b (T b v) = v := fun v => congrArg (fun f => f v) (hT b).2
    have := congrArg (fun f => f z) hz
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply, one_smul,
      hid, hcomm] at this
    rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub, sub_eq_zero] at this
    exact this

end CountInversion
variable (Λ : Type) [CommRing Λ] {l k : ℕ}
theorem stB4 [Coef Λ l k] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (_h2 : AnnihilationTransfer Λ l) (h7 : SwapAlgebra Λ) : SwapAnnihilationReturn Λ l :=
  stB4_of_inv Λ l h h1 h7 (CountInversion.coverInverseSwapRelation_holds Λ l h h1)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace ParahoricKernelRealisation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

def φP (c : IwahoriCoverData.SwapTransportData Λ w b) : c.μP.B.SpecialFibrePoints₂ → w.XP.SpecialFibrePoints₂ := fun x => x.map c.μP.a c.μP.ov
def ParahoricPointsInLocus (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) : Set w.XP.SpecialFibrePoints₂ := {x₀ | x₀.pt ∈ w.YP}
def φX (c : IwahoriCoverData.SwapTransportData Λ w b) : c.μ.B.SpecialFibrePoints₂ → S.X.SpecialFibrePoints₂ := fun x => x.map c.μ.a c.μ.ov
def PointsInDegreeLocus (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) : Set S.X.SpecialFibrePoints₂ := {x₀ | x₀.pt ∈ S.Y d}

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
include h h1 hl hL

theorem iwahoriCover_injOn_parahoricMap (c : IwahoriCoverData.SwapTransportData Λ w b) : Set.InjOn (φP c) (φP c ⁻¹' ParahoricPointsInLocus w) := by
  have := c.fineP _ _ _ w.lim
  intro x₁ h₁ x₂ _ e
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μP.a c.μP.ov w.YP ((h.md O K hl hL).1 c.μP.B).2.2.2.2.2.1 h₁ e

theorem iwahoriCover_injOn_iwahoriMap (c : IwahoriCoverData.SwapTransportData Λ w b) : Set.InjOn (φX c) (φX c ⁻¹' PointsInDegreeLocus S d) := by
  have := c.isoX
  intro x₁ h₁ x₂ _ e
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μ.a c.μ.ov (S.Y d) ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.1 h₁ e

theorem isRealisedByCorrespondence_parahoric_op (c : IwahoriCoverData.SwapTransportData Λ w b)
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
    (r1 : PieceMapKernelRelation.R1 Λ Rl) (g : Option {g // g ≠ S.st i}) (hg : g = none ∨ g = some w.g₁ ∨ g = some w.g₂)
    (G : WeightedCorrespondence c.μP.B c.μP.B) (hG : IsLift (w.UP g) c.μP c.μP G) :
    Rl c.μP.B c.μP.B c.sP c.sP (G.op Λ c.sP c.sP) (TransportedCounts.pullbackCount (φP c) (ParahoricPointsInLocus w) (iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ g)) := by
  have hI := c.fineP _ _ _ w.lim
  have hinj := ((h.md O K hl hL).1 c.μP.B).2.2.2.2.2.1
  have hρ := (w.hρ g hg).1
  have lP := RestrictedPieceLimit.iwahoriCover_isLimitPiece_parahoric h h1 hl hL c
  have hsubY : ∀ x ∈ c.sP.Y, c.μP.a x ∈ w.YP := fun x hx => lP.2 hx
  have hsubL : ∀ x ∈ c.sP.L, c.μP.a x ∈ w.YP := fun x hx => lP.2 hx.1
  have hfin := (NearbyCycles.correspondence_finite_fibres (w.UP g) ((h.md O K hl hL).1 (w.UP g).C).2.2.2.2.2.2.1).1
  refine r1 _ _ G c.sP c.sP _ (PieceMapBijectivity.pbP h h1 hl hL c) lP.1 lP.1 ?_
    (PointMapFunctoriality.quasiFinite_lift_of_base_counts (w.UP g) c.μP c.μP G hG w.YP w.YP (h.md O K hl hL |>.1 c.μP.B).2.2.2.2.2.1 (w.ρ g) hρ hfin
      c.sP.L c.sP.Y hsubL hsubY) ?_
  · exact (h1 O K hl hL w.XP).2.2.2.2.2.2.2.2.1 w.XP c.μP c.μP G c.sP c.sP _ _ c.repsP c.repsP _
      (fun y' y hR => (hG.1 y' y).mp hR) (CornerStability.pm_stable₂ w g)
  · intro y hy x' hx'
    rw [TransportedCounts.pullbackCount_apply, if_pos ⟨by show (y.red.map c.μP.a c.μP.ov).pt ∈ w.YP; rw [PointMapFunctoriality.closedPoint_map_pt]; exact hsubL _ hy,
      by show (x'.map c.μP.a c.μP.ov).pt ∈ w.YP; rw [PointMapFunctoriality.closedPoint_map_pt]; exact hsubL _ hx'⟩]
    exact PointMapFunctoriality.red_lift (w.UP g) c.μP c.μP G hG w.YP w.YP hinj (w.ρ g) hρ y (hsubL _ hy) x' (hsubL _ hx')

end ParahoricKernelRealisation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace CornerKernelRealisation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
include h h1 hl hL

theorem isRealisedByCorrespondence_corner_op (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b)
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
    (r1 : PieceMapKernelRelation.R1 Λ Rl) (G : WeightedCorrespondence c.μ.B c.μ.B) (hG : IsLift (S.U (S.st i)) c.μ c.μ G) :
    Rl c.μ.B c.μ.B c.sc c.sc (G.op Λ c.sc c.sc)
      (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φX c) (ParahoricKernelRealisation.PointsInDegreeLocus S d) (ParahoricKernelRealisation.iwahoriCover_injOn_iwahoriMap h h1 hl hL c) (w.ρU false)) := by
  have hI := c.isoX
  have hinj := ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.1
  have hρ : (S.U (S.st i)).Red (S.Y d) (S.Y d) (w.ρU false) := by
    have := w.hρU false; rw [SpecialPointUniqueness.degree_add_ite_false] at this; exact this
  have lC := PieceMapKernelRelation.iwahoriCover_isLimitPiece_corner h h1 hl hL hd c
  have hsubL : ∀ x ∈ c.sc.L, c.μ.a x ∈ S.Y d := fun x hx => lC.2 hx
  have hfin := (NearbyCycles.correspondence_finite_fibres (S.U (S.st i)) ((h.md O K hl hL).1 (S.U (S.st i)).C).2.2.2.2.2.2.1).1
  have hqf := PointMapFunctoriality.quasiFinite_lift_of_base_counts (S.U (S.st i)) c.μ c.μ G hG (S.Y d) (S.Y d) hinj (w.ρU false) hρ hfin
      c.sc.L (c.μ.a ⁻¹' (S.Y d : Set S.X.M)) hsubL (fun x hx => hx)
  refine r1 _ _ G c.sc c.sc _ (PieceMapBijectivity.pbX h h1 hl hL c) lC.1 lC.1 ?_ ?_ ?_
  · exact (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X c.μ c.μ G c.sc c.sc _ _ c.repsC c.repsC _
      (fun y' y hR => (hG.1 y' y).mp hR) (CornerStability.corner_stable S d i (S.st i))
  · intro x hx
    by_cases hY : c.μ.a x.pt ∈ S.Y d
    · exact hqf x hY
    · refine Set.finite_empty.subset ?_
      rintro x' ⟨hx', y', y, hr, rfl, rfl⟩
      exfalso
      apply hY
      have hR := (hG.1 y' y).mp hr
      have hdeg' := PieceMapKernelRelation.sc_pts h h1 hl hL c y' hx'
      have hN : y.map c.μ.a c.μ.ov ∉ (S.starShriekPiece d i).N := fun hn => (c.repsC.2.1.2.2 y).mpr hn hx
      have hj := (CornerBoundaryAdmissibility.not_N _).mp hN
      have hi : S.Δ.deg i (y.map c.μ.a c.μ.ov) = d i :=
        le_antisymm ((S.mono _ i _ _ hR).trans (hdeg' i).le) (CornerStability.deg_ge w _ hj)
      rw [← PointMapFunctoriality.red_map_pt y c.μ.a c.μ.ov]
      refine ((S.lim d hd).mem _).mpr fun j => ?_
      by_cases e : j = i
      · subst e; exact hi
      · exact hj j e
  · intro y hy x' hx'
    rw [TransportedCounts.pullbackCount_apply, if_pos ⟨by show (y.red.map c.μ.a c.μ.ov).pt ∈ S.Y d; rw [PointMapFunctoriality.closedPoint_map_pt]; exact hsubL _ hy,
      by show (x'.map c.μ.a c.μ.ov).pt ∈ S.Y d; rw [PointMapFunctoriality.closedPoint_map_pt]; exact hsubL _ hx'⟩]
    exact PointMapFunctoriality.red_lift (S.U (S.st i)) c.μ c.μ G hG (S.Y d) (S.Y d) hinj (w.ρU false) hρ y (hsubL _ hy) x' (hsubL _ hx')

end CornerKernelRealisation
end NearbyCycles
end
end
