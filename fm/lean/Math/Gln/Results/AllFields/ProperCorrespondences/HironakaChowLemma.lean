import Gln.Results.AllFields.ProperCorrespondences.ProjectiveBlowUpSequence
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Dimension
import Gln.Results.Clauses.Schemes.Modifications.ChowResolutionCover
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.AlgebraicGeometry.Resolution.Resolution.KollarPrincipalization
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothRegular

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Proper

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Tower

theorem dim_le_quotient (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (a : A) (h : Ideal.span {a} ≠ ⊤) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span {a}) + 1 := by
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) k) A := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin n) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ h
  have h₁ := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (m.under (MvPolynomial (Fin n) k)) m
  rw [Hironaka.height_maximalIdeal_mvPolynomial k (Fin n) _ inferInstance, Nat.card_eq_fintype_card, Fintype.card_fin] at h₁
  have h₂ : (n : ℕ∞) ≤ m.height := h₁ ▸ le_self_add
  rw [Chow.Dimension.ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin n) k) A, Chow.Dimension.ringKrullDim_mvPolynomial]
  exact le_trans (by exact_mod_cast h₂) (Ideal.height_le_ringKrullDim_quotient_add_one (le (Ideal.mem_span_singleton_self a)))

variable {K : Type} [Field K] {S X X' Z E : Scheme.{0}} {d : ℕ}

theorem IsPrincipal.mul {I J : S.IdealSheafData} (hI : IsPrincipal I) (hJ : IsPrincipal J) : IsPrincipal (I * J) := by
  intro x W hW
  obtain ⟨V, hV, le, a, ha⟩ := hI x W hW
  obtain ⟨U, hU, le', b, hb⟩ := hJ x V.1 hV
  refine ⟨U, hU, le'.trans le, (S.presheaf.map (homOfLE le').op).hom a * b, ?_⟩
  have e : (I * J).ideal U = I.ideal U * J.ideal U := rfl
  rw [e, hb, ← I.map_ideal' (U := U) (V := V) (homOfLE le').op, ha, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]

theorem isPrincipal_top : IsPrincipal (⊤ : S.IdealSheafData) := by
  intro x W hW
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, le⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hW W.2
  exact ⟨⟨U, hU⟩, hx, le, 1, Ideal.span_singleton_one.symm⟩

theorem components (g : Z ⟶ Spec (.of K)) [Smooth g] [QuasiCompact g] : ∃ (n : ℕ) (V : Fin n → Z.Opens),
    (∀ a, IsIntegral (V a) ∧ IsClosed (V a : Set Z)) ∧ (∀ x, ∃ a, x ∈ V a) ∧ ∀ a b x, x ∈ V a → x ∈ V b → a = b := by
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian g }
  have : Finite (irreducibleComponents Z) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (irreducibleComponents Z)
  have hc (x : Z) : ∃ a, x ∈ (e.symm a).1 := ⟨e ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, by
    rw [e.symm_apply_apply]
    exact mem_irreducibleComponent⟩
  exact ⟨n, fun a => ⟨(e.symm a).1, PerfectRingCohomology.T.comp_open (PerfectRingCohomology.T.stalk_dom g) (fun a => (e.symm a).1) (fun a => (e.symm a).2) hc a⟩,
    fun a => ⟨PerfectRingCohomology.T.int_open (PerfectRingCohomology.T.stalk_dom g) _ (e.symm a).2.1, isClosed_of_mem_irreducibleComponents _ (e.symm a).2⟩, hc,
    fun a b x ha hb => e.symm.injective (Subtype.ext (PerfectRingCohomology.T.comp_eq (PerfectRingCohomology.T.stalk_dom g) (e.symm a).2 (e.symm b).2 ha hb))⟩

theorem dim_lt [IsIntegral X] [Nonempty Z] (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension d f] (i : Z ⟶ X) [IsClosedImmersion i] {T : Set X} (hT : T ≠ Set.univ)
    (sub : Set.range i ⊆ T) {e : ℕ} (h : SmoothOfRelativeDimension e (i ≫ f)) : e < d := by
  have h₁ := Dimension.dim_lt i.isClosedEmbedding.isClosed_range (fun q => hT (Set.eq_univ_of_univ_subset (q ▸ sub))) (Chow.Dimension.smooth_le f d)
  have h₂ := (i.isClosedEmbedding.isInducing.codRestrict (s := Set.range i) fun z => ⟨z, rfl⟩).topologicalKrullDim_le
  rw [Dimension.smooth _ e h inferInstance] at h₂
  exact_mod_cast h₂.trans_lt h₁

theorem divisor [IsIntegral X] (f : X ⟶ Spec (.of K)) [hf : SmoothOfRelativeDimension d f] [QuasiCompact f] {D : X.IdealSheafData} (hD : FlatteningTheory.IsCartier D)
    [Smooth (D.subschemeι ≫ f)] : SmoothOfRelativeDimension (d - 1) (D.subschemeι ≫ f) := by
  have := SmoothOfRelativeDimension.smooth d f
  obtain ⟨n, C, hC, cov, -⟩ := components (D.subschemeι ≫ f)
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d - 1)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (d - 1)))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension (d - 1)) C (top_le_iff.1 fun x _ => Opens.mem_iSup.2 (cov x)) fun c => ?_
  obtain ⟨_, cl⟩ := hC c
  have : IsClosedImmersion (C c).ι := .of_isPreimmersion _ ((C c).range_ι ▸ cl)
  obtain ⟨e, he⟩ := exists_dimension ((C c).ι ≫ D.subschemeι ≫ f)
  have lt : e < d := dim_lt f ((C c).ι ≫ D.subschemeι) (Set.nonempty_compl.1 (dense_compl hD).nonempty)
    (by
      rintro _ ⟨y, rfl⟩
      rw [← D.range_subschemeι]
      exact ⟨y.1, rfl⟩) (by rwa [Category.assoc])
  obtain ⟨W, hW, eW⟩ := D.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1 (C c).2
  obtain ⟨y, hy⟩ : (C c).toScheme := Classical.arbitrary _
  obtain ⟨V, hV, le, a, ha⟩ := isPrincipal_of_isCartier hD (D.subschemeι y) ⟨W, hW⟩ (eW.ge hy)
  have : Nonempty V.1 := ⟨⟨_, hV⟩⟩
  have hA : IsAffineOpen V.1 := V.2
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hA.fromSpec ≫ f)
  have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
  let _ : Algebra K Γ(X, V.1) := φ.hom.toAlgebra
  have : Algebra.FiniteType K Γ(X, V.1) := HasRingHomProperty.Spec_iff.mp this
  obtain ⟨u, hu, r⟩ : ∃ u : Spec (.of (Γ(X, V.1) ⧸ D.ideal V)) ⟶ D.subscheme, IsOpenImmersion u ∧ Set.range u = D.subschemeι ⁻¹' V.1 :=
    ⟨D.subschemeCover.f V, D.subschemeCover.map_prop V, congrArg SetLike.coe (D.opensRange_subschemeCover_map V)⟩
  obtain ⟨p, -⟩ := r.ge (show y ∈ D.subschemeι ⁻¹' V.1 from hV)
  have nt : Nontrivial (Γ(X, V.1) ⧸ D.ideal V) := PrimeSpectrum.nontrivial p
  have h₁ := dim_le_quotient K Γ(X, V.1) a (ha ▸ Ideal.Quotient.nontrivial_iff.1 nt)
  have h₂ : ringKrullDim Γ(X, V.1) = d := by
    rw [← Chow.Dimension.topologicalKrullDim_spec, Dimension.smooth (hA.fromSpec ≫ f) (0 + d) inferInstance inferInstance, zero_add]
  have h₃ := (u.isOpenEmbedding.isInducing.codRestrict (s := (C c : Set D.subscheme))
    fun q => eW.le (le (r.le ⟨q, rfl⟩))).topologicalKrullDim_le
  have h₄ : topologicalKrullDim (C c : Set D.subscheme) = e := Dimension.smooth _ e he inferInstance
  have h₅ : ringKrullDim (Γ(X, V.1) ⧸ D.ideal V) ≤ e := (Chow.Dimension.topologicalKrullDim_spec (.of (Γ(X, V.1) ⧸ D.ideal V))).ge.trans (h₃.trans h₄.le)
  rw [h₂] at h₁
  rw [ha] at h₅
  have h₆ : (d : WithBot ℕ∞) ≤ e + 1 := h₁.trans (by gcongr)
  have h₇ : d ≤ e + 1 := by exact_mod_cast h₆
  obtain rfl : e = d - 1 := by omega
  exact he

theorem step [IsIntegral X] {f : X ⟶ Spec (.of K)} {β : X' ⟶ X} (hf : IsSmoothProper d f) (hf' : IsSmoothProper d (β ≫ f)) (i : Z ⟶ X) (j : E ⟶ X') (ρ : E ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion j] (w : ρ ≫ i = j ≫ β) [Smooth (i ≫ f)] [SmoothOfRelativeDimension (d - 1) (j ≫ β ≫ f)] (hj : Set.range j = β ⁻¹' Set.range i)
    (W : X.Opens) (hW : (W : Set X) = (Set.range i)ᶜ) (ne : (W : Set X).Nonempty) (de : Dense ((β ⁻¹ᵁ W : X'.Opens) : Set X')) (iso : IsIso (β ∣_ W))
    (h : Reach d (β ≫ f)) : Reach d f := by
  have := hf.1
  have := hf.2
  have := hf'.2
  obtain ⟨n, V, hV, cov, dis⟩ := components (i ≫ f)
  have : ∀ a, IsIntegral (V a) := fun a => (hV a).1
  have : ∀ a, IsClosedImmersion (V a).ι := fun a => .of_isPreimmersion _ ((V a).range_ι ▸ (hV a).2)
  have : ∀ a, IsClosedImmersion (ρ ⁻¹ᵁ V a).ι := fun a => .of_isPreimmersion _ ((ρ ⁻¹ᵁ V a).range_ι ▸ (hV a).2.preimage ρ.continuous)
  choose e he using fun a => exists_dimension ((V a).ι ≫ i ≫ f)
  have pt (x : E) : i (ρ x) = β (j x) := by rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]
  have inj := i.isClosedEmbedding.injective
  have sq (a) : ((ρ ⁻¹ᵁ V a).ι ≫ j) ≫ β = ρ ∣_ V a ≫ (V a).ι ≫ i := by rw [morphismRestrict_ι_assoc, w, Category.assoc]
  refine .step f (β ≫ f) β (Z := fun a => V a) (E := fun a => ρ ⁻¹ᵁ V a) e (fun a => (V a).ι ≫ i ≫ f) (fun a => (ρ ⁻¹ᵁ V a).ι ≫ j ≫ β ≫ f)
    (fun a => (V a).ι ≫ i) (fun a => (ρ ⁻¹ᵁ V a).ι ≫ j) (fun a => ρ ∣_ V a)
    ⟨rfl, fun a => Category.assoc _ _ _, fun a => Category.assoc _ _ _, fun a => ?_, sq, hf, hf', fun a => ⟨⟨he a, inferInstance⟩, ?_, inferInstance⟩,
      fun a => ⟨⟨?_, inferInstance⟩, inferInstance, subset_antisymm ?_ ?_⟩, fun a b ab => Set.disjoint_left.2 ?_, W, ?_, W.2.dense ne, de, iso⟩ h
  · rw [morphismRestrict_ι_assoc, ← Category.assoc ρ, w, Category.assoc]
  · refine dim_lt f ((V a).ι ≫ i) (T := Set.range i) (Set.nonempty_compl.1 (hW ▸ ne)) ?_ (by rw [Category.assoc]; exact he a)
    rintro _ ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · have : SmoothOfRelativeDimension (0 + (d - 1)) ((ρ ⁻¹ᵁ V a).ι ≫ j ≫ β ≫ f) := inferInstance
    rwa [zero_add] at this
  · rintro _ ⟨y, rfl⟩
    exact ⟨⟨ρ y.1, y.2⟩, pt y.1⟩
  · rintro x ⟨v, hv⟩
    obtain ⟨y, rfl⟩ := hj.ge (show β x ∈ Set.range i from ⟨v.1, hv⟩)
    have q : ρ y = v.1 := inj ((pt y).trans (Eq.symm hv))
    exact ⟨⟨y, show ρ y ∈ V a from q ▸ v.2⟩, rfl⟩
  · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have q : v.1 = u.1 := inj hv
    exact ab (dis a b u.1 u.2 (q ▸ v.2))
  · rw [hW]
    refine congrArg _ (subset_antisymm ?_ (Set.iUnion_subset ?_))
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, ha⟩ := cov x
      exact Set.mem_iUnion.2 ⟨a, ⟨x, ha⟩, rfl⟩
    · rintro a _ ⟨y, rfl⟩
      exact ⟨y.1, rfl⟩

theorem blowup [IsIntegral X] {f : X ⟶ Spec (.of K)} {β : X' ⟶ X} (hf : IsSmoothProper d f) {C : X.IdealSheafData} {B : List X.IdealSheafData} (hβ : Hironaka.IsBlowup β C)
    (ne : (C.support : Set X) ≠ Set.univ) (sm : Smooth (C.subschemeι ≫ f)) (snc : Hironaka.CoordinatesDef1 f C B) :
    IsIntegral X' ∧ IsDominant β ∧ IsSmoothProper d (β ≫ f) ∧ (Reach d (β ≫ f) → Reach d f) := by
  have := hf.1
  have := hf.2
  have := SmoothOfRelativeDimension.smooth d f
  have hb := isBlowup_of hβ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsProper β := ((BlowUps.blowup X C).2 X' β hb).2.2 fun V => by
    have := IsLocallyNoetherian.component_noetherian V
    exact IsNoetherian.noetherian _
  let W : X.Opens := C.support.compl
  have iso : IsIso (β ∣_ W) := ((BlowUps.blowup X C).2 X' β hb).2.1 W disjoint_compl_left
  obtain ⟨x, hx⟩ := Set.nonempty_compl.2 ne
  have y : (β ⁻¹ᵁ W).toScheme := inv (β ∣_ W) ⟨x, hx⟩
  have : Nonempty X' := ⟨y.1⟩
  have := isIntegral_of_isBlowup hb
  have de : Dense ((β ⁻¹ᵁ W : X'.Opens) : Set X') := (β ⁻¹ᵁ W).2.dense ⟨y.1, y.2⟩
  have := Hironaka.smooth_comp_of_isBlowup snc hβ
  have : SmoothOfRelativeDimension d (β ≫ f) := by
    refine Chow.Dimension.smoothOfRelativeDimension _ d ?_
    rw [← Chow.Dimension.dense (β ≫ f) _ (β ⁻¹ᵁ W).2 de, ← zero_add d]
    exact Dimension.smooth ((β ∣_ W ≫ W.ι) ≫ f) (0 + d) inferInstance ⟨y⟩
  have hf' : IsSmoothProper d (β ≫ f) := ⟨this, inferInstance⟩
  have : Smooth ((C.comap β).subschemeι ≫ β ≫ f) := (Hironaka.isSmoothDivisor_exceptionalIdeal snc hβ).2
  have := divisor (d := d) (β ≫ f) hb.cartier
  refine ⟨inferInstance, isDominant hb, hf', step hf hf' C.subschemeι (C.comap β).subschemeι _
    (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ β (C.le_map_comap β)) ?_ W ?_ ⟨x, hx⟩ de iso⟩
  · rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    rfl
  · rw [Scheme.IdealSheafData.range_subschemeι]
    rfl

theorem levels [IsIntegral X] {f : X ⟶ Spec (.of K)} (hf : IsSmoothProper d f) {I : X.IdealSheafData} (ne : (I.support : Set X) ≠ Set.univ) {B : List X.IdealSheafData}
    (s : Hironaka.MarkedSeq f I B) (i : ℕ) : i ≤ s.length → IsIntegral (s.toBlowupSeq.obj i) ∧ IsDominant (s.structMap i) ∧ IsSmoothProper d (s.structMap i ≫ f) ∧
      (Reach d (s.structMap i ≫ f) → Reach d f) ∧ ∃ D, IsPrincipal D ∧ I.comap (s.structMap i) = D * s.ideal i := by
  induction i with
  | zero =>
    intro _
    have := hf.1
    have := hf.2
    have : IsIso (s.structMap 0) := by
      rw [s.structMap_zero]
      infer_instance
    have : Nonempty (s.toBlowupSeq.obj 0) := ⟨inv (s.structMap 0) (Classical.arbitrary X)⟩
    have sm : SmoothOfRelativeDimension (0 + d) (s.structMap 0 ≫ f) := inferInstance
    rw [zero_add] at sm
    have hf' : IsSmoothProper d (s.structMap 0 ≫ f) := ⟨sm, inferInstance⟩
    refine ⟨isIntegral_of_isOpenImmersion (s.structMap 0), inferInstance, hf', fun h => ?_, ⊤, isPrincipal_top, by rw [Scheme.IdealSheafData.top_mul, s.ideal_zero]⟩
    exact .step f _ (s.structMap 0) (n := 0) (Z := Fin.elim0) (E := Fin.elim0) Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
      ⟨rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, hf, hf', fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
        ⊤, by simp, dense_univ, dense_univ, inferInstance⟩ h
  | succ i ih =>
    intro hi
    obtain ⟨_, _, hf', down, D, hD, eD⟩ := ih (Nat.le_of_succ_le hi)
    have hβ := s.isBlowup_blowupMap i hi
    have le : I.comap (s.structMap i) ≤ s.center i := by
      rw [eD]
      exact fun U => (Ideal.mul_le_right (I := D.ideal U)).trans (s.ideal_vanishes i hi U)
    obtain ⟨h₁, _, h₃, h₄⟩ := blowup hf' hβ (fun q => support_comap_ne ne (s.structMap i)
      (Set.eq_univ_of_univ_subset (q.ge.trans (Scheme.IdealSheafData.support_antitone le)))) (s.center_smooth i hi) (s.markedOrderReductionField1 i hi)
    rw [s.structMap_succ, Category.assoc]
    refine ⟨h₁, inferInstance, h₃, fun h => down (h₄ h), D.comap (s.blowupMap i) * (s.center i).comap (s.blowupMap i),
      (hD.comap _).mul (isPrincipal_of_isCartier (isBlowup_of hβ).cartier), ?_⟩
    rw [Scheme.IdealSheafData.comap_comp, eD, Scheme.IdealSheafData.comap_mul_res, ← s.ideal_succ i hi, mul_assoc]
    rfl

end Tower

theorem integral_reach : St_Ideal → St_Top → St_Integral := by
  intro ideal top K _ _ X f d _ hf
  have := hf.1
  have := hf.2
  have := SmoothOfRelativeDimension.smooth d f
  obtain ⟨_, Y, O, g, j, π, W, ⟨-, n, c, _, hc⟩, -, _, -, w, ⟨x, hx⟩, -, sur, iso, hj⟩ := SchemeModifications.st_cover BlowUps.chow resolution K X f
  have := hj ‹_›
  have hp : Resolution.IsProjective (π ≫ f) := ⟨n, j ≫ c, inferInstance, by rw [Category.assoc, hc, w]⟩
  obtain ⟨y, rfl⟩ := π.surjective x
  have hm : IsModification π := ⟨W, W.2.dense ⟨_, hx⟩, (π ⁻¹ᵁ W).2.dense ⟨y, hx⟩, iso⟩
  obtain ⟨I, ne, hI⟩ := ideal K X O f π ‹_› ‹_› ‹_› hp hm
  have nz : Hironaka.NonzeroOnComponents I := fun T hT sub => ne (Set.eq_univ_of_univ_subset ((hT.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ T)).trans sub))
  obtain ⟨s, hs⟩ : ∃ s : Hironaka.MarkedSeq f I [], s.ideal s.length = ⊤ :=
    ⟨_, Hironaka.isPrincAlg_kollarPrincipalization.final_eq_top K X f I nz [] (Hironaka.coordinates_lemma29 f)⟩
  obtain ⟨_, _, hf', down, D, hD, eD⟩ := Tower.levels hf ne s _ le_rfl
  rw [hs, Scheme.IdealSheafData.mul_top] at eD
  have ca : FlatteningTheory.IsCartier (I.comap (s.structMap s.length)) := Tower.IsPrincipal.isCartier (eD ▸ hD) (Tower.support_comap_ne ne _)
  exact down (.base _ ⟨hf'.1, top K X O f π ‹_› ‹_› ‹_› hp hm s.toBlowupSeq inferInstance (hI _ _ ‹_› ‹_› ca)⟩)

end MainClauses.ArithmeticGeometry.ProperChow
