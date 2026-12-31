import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ProjectiveModification
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnion

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.ProperChow

open Proper (IsSmoothProper)
open Proper.Cover (forall_coprod range_desc isOpenImmersion_desc)

namespace Union

variable {K : Type} [Field K] {d : ℕ} {X X' A A' B B' : Scheme.{0}}

theorem map_inl (p : A' ⟶ A) (q : B' ⟶ B) (x) : coprod.map p q ((coprod.inl : A' ⟶ A' ⨿ B') x) = (coprod.inl : A ⟶ A ⨿ B) (p x) := by
  rw [← Scheme.Hom.comp_apply, coprod.inl_map, Scheme.Hom.comp_apply]

theorem map_inr (p : A' ⟶ A) (q : B' ⟶ B) (x) : coprod.map p q ((coprod.inr : B' ⟶ A' ⨿ B') x) = (coprod.inr : B ⟶ A ⨿ B) (q x) := by
  rw [← Scheme.Hom.comp_apply, coprod.inr_map, Scheme.Hom.comp_apply]

theorem inl_injective : Function.Injective (coprod.inl : A ⟶ A ⨿ B) := (coprod.inl : A ⟶ A ⨿ B).isOpenEmbedding.injective

theorem inl_mem (p : X ⟶ A) (x) : (coprod.inl : A ⟶ A ⨿ B) x ∈ Set.range (p ≫ (coprod.inl : A ⟶ A ⨿ B)) ↔ x ∈ Set.range p :=
  exists_congr fun y => by rw [Scheme.Hom.comp_apply, inl_injective.eq_iff]

theorem inr_notMem (p : X ⟶ A) (x) : (coprod.inr : B ⟶ A ⨿ B) x ∉ Set.range (p ≫ (coprod.inl : A ⟶ A ⨿ B)) := by
  rintro ⟨y, h⟩
  rw [Scheme.Hom.comp_apply] at h
  exact inl_ne_inr _ _ _ _ h

theorem inl_mem_map (U : A.Opens) (x) : (coprod.inl : A ⟶ A ⨿ B) x ∈ Set.range (coprod.map U.ι (𝟙 B)) ↔ x ∈ U := by
  refine ⟨fun ⟨y, h⟩ => ?_, fun h => ⟨_, map_inl U.ι (𝟙 B) ⟨x, h⟩⟩⟩
  revert y
  refine forall_coprod (fun y h => ?_) fun y h => ?_
  · rw [map_inl] at h
    exact inl_injective h ▸ y.2
  · rw [map_inr] at h
    exact (inl_ne_inr _ _ _ _ h.symm).elim

theorem inr_mem_map (U : A.Opens) (x) : (coprod.inr : B ⟶ A ⨿ B) x ∈ Set.range (coprod.map U.ι (𝟙 B)) := ⟨_, map_inr U.ι (𝟙 B) x⟩

theorem dense_map (U : A.Opens) (h : Dense (U : Set A)) : Dense (Set.range (coprod.map U.ι (𝟙 B))) :=
  forall_coprod (fun x => map_mem_closure (coprod.inl : A ⟶ A ⨿ B).continuous (h x) fun y m => (inl_mem_map U y).2 m) fun x => subset_closure (inr_mem_map U x)

theorem isClosedImmersion_inl : IsClosedImmersion (coprod.inl : A ⟶ A ⨿ B) :=
  .of_isPreimmersion _ ⟨(isCompl_range_inl_inr A B).compl_eq ▸ (coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.isOpen_range⟩

theorem isIso_restrict (g : A' ⟶ A) (t : A' ⟶ X') (u : A ⟶ X) (π : X' ⟶ X) [IsIso g] [IsOpenImmersion t] [IsOpenImmersion u] (w : t ≫ π = g ≫ u)
    (e : π ⁻¹ᵁ u.opensRange = t.opensRange) : IsIso (π ∣_ u.opensRange) := by
  have sq := IsOpenImmersion.isPullback (g ≫ u.isoOpensRange.hom) t u.opensRange.ι π (by rw [Category.assoc, u.isoOpensRange_hom_ι, w]) (by rw [Scheme.Opens.opensRange_ι, e])
  rw [← (isPullback_morphismRestrict π _).isoIsPullback_hom_fst _ _ sq]
  infer_instance

theorem smooth_desc {S : Scheme.{0}} {g : A ⟶ S} {h : B ⟶ S} (hg : IsSmoothProper d g) (hh : IsSmoothProper d h) : IsSmoothProper d (coprod.desc g h) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  refine ⟨IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) (coprodOpenCover.{0, 0} A B) ?_, ?_⟩
  · rintro (_ | _)
    · exact (congrArg (SmoothOfRelativeDimension d) (coprod.inl_desc g h)).mpr hg.1
    · exact (congrArg (SmoothOfRelativeDimension d) (coprod.inr_desc g h)).mpr hh.1
  · have : IsProper (coprod.map g h) := IsZariskiLocalAtTarget.coprodMap (P := @IsProper) g h hg.2 hh.2
    have e : coprod.desc g h = coprod.map g h ≫ coprod.desc (𝟙 S) (𝟙 S) := by rw [coprod.map_desc, Category.comp_id, Category.comp_id]
    rw [e]
    infer_instance

theorem smooth {f : X ⟶ Spec (.of K)} (h : Reach d f) : IsSmoothProper d f := by
  cases h with
  | base _ h => exact ⟨h.1, h.isProper⟩
  | step _ _ _ _ _ _ _ _ _ S _ => exact S.base

theorem iso {f : X ⟶ Spec (.of K)} (β : X' ⟶ X) [IsIso β] (hf : IsSmoothProper d f) (h : Reach d (β ≫ f)) : Reach d f :=
  .step f (β ≫ f) β (n := 0) (Z := Fin.elim0) (E := Fin.elim0) Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
    ⟨rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, hf, smooth h, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      ⊤, by simp, dense_univ, dense_univ, inferInstance⟩ h

theorem step {f : X ⟶ Spec (.of K)} {f' : X' ⟶ Spec (.of K)} {β : X' ⟶ X} {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y} {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a}
    (S : IsStep d f f' β e z y i j ρ) {h : B ⟶ Spec (.of K)} (hh : IsSmoothProper d h) :
    IsStep d (coprod.desc f h) (coprod.desc f' h) (coprod.map β (𝟙 B)) e z y (fun a => i a ≫ coprod.inl) (fun a => j a ≫ coprod.inl) ρ where
  hβ := by rw [coprod.map_desc, S.hβ, Category.id_comp]
  hi a := by rw [Category.assoc, coprod.inl_desc, S.hi]
  hj a := by rw [Category.assoc, coprod.inl_desc, S.hj]
  hρ := S.hρ
  w a := by rw [Category.assoc, coprod.inl_map, ← Category.assoc, S.w, Category.assoc]
  base := smooth_desc S.base hh
  top := smooth_desc S.top hh
  centre a := by
    obtain ⟨h₁, h₂, _⟩ := S.centre a
    have := isClosedImmersion_inl (A := X) (B := B)
    exact ⟨h₁, h₂, inferInstance⟩
  divisor a := by
    obtain ⟨h₁, _, h₃⟩ := S.divisor a
    have := isClosedImmersion_inl (A := X') (B := B)
    refine ⟨h₁, inferInstance, Set.ext (forall_coprod (fun x => ?_) fun x => ?_)⟩
    · rw [Set.mem_preimage, map_inl, inl_mem, inl_mem, h₃, Set.mem_preimage]
    · rw [Set.mem_preimage, map_inr]
      exact iff_of_false (inr_notMem _ _) (inr_notMem _ _)
  disjoint a b ne := Set.disjoint_left.2 (forall_coprod (fun x m m' => Set.disjoint_left.1 (S.disjoint a b ne) ((inl_mem _ x).1 m) ((inl_mem _ x).1 m'))
    fun x m _ => inr_notMem _ x m)
  iso := by
    obtain ⟨W, hW, d₁, d₂, _⟩ := S.iso
    have pre : coprod.map β (𝟙 B) ⁻¹ᵁ (coprod.map W.ι (𝟙 B)).opensRange = (coprod.map (β ⁻¹ᵁ W).ι (𝟙 B)).opensRange := by
      refine Opens.ext (Set.ext (forall_coprod (fun x => ?_) fun x => ?_))
      · change coprod.map β (𝟙 B) _ ∈ Set.range _ ↔ _ ∈ Set.range _
        rw [map_inl, inl_mem_map, inl_mem_map]
        rfl
      · change coprod.map β (𝟙 B) _ ∈ Set.range _ ↔ _ ∈ Set.range _
        rw [map_inr]
        exact iff_of_true (inr_mem_map _ _) (inr_mem_map _ _)
    refine ⟨(coprod.map W.ι (𝟙 B)).opensRange, Set.ext (forall_coprod (fun x => ?_) fun x => ?_), dense_map W d₁, ?_,
      isIso_restrict (coprod.map (β ∣_ W) (𝟙 B)) _ _ _ (by rw [coprod.map_map, coprod.map_map, morphismRestrict_ι]) pre⟩
    · refine (inl_mem_map W x).trans ?_
      rw [← SetLike.mem_coe, hW, Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iUnion]
      exact not_congr (exists_congr fun a => (inl_mem _ x).symm)
    · exact iff_of_true (inr_mem_map W x) fun m => (Set.mem_iUnion.1 m).elim fun a => inr_notMem _ x
    · rw [pre]
      exact dense_map _ d₂

theorem left {g : A ⟶ Spec (.of K)} {h : B ⟶ Spec (.of K)} (hg : Reach d g) (hh : IsSmoothProper d h)
    (base : ∀ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of K)), IsVariety d p → Reach d (coprod.desc p h)) : Reach d (coprod.desc g h) := by
  induction hg with
  | base f hf => exact base _ f hf
  | step _ _ _ _ _ _ _ _ _ S _ ih => exact .step _ _ _ _ _ _ _ _ _ (step S hh) ih

theorem union {g : A ⟶ Spec (.of K)} {h : B ⟶ Spec (.of K)} (hg : Reach d g) (hh : Reach d h) : Reach d (coprod.desc g h) := by
  refine left hg (smooth hh) fun Y p hp => ?_
  have hp' : IsSmoothProper d p := ⟨hp.1, hp.isProper⟩
  refine iso (coprod.braiding B Y).hom (smooth_desc hp' (smooth hh)) ?_
  have e : (coprod.braiding B Y).hom ≫ coprod.desc p h = coprod.desc h p := by
    rw [coprod.braiding_hom, coprod.desc_comp, coprod.inl_desc, coprod.inr_desc]
  rw [e]
  exact left hh hp' fun _ q hq => .base _ ((Proper.union K d).2 q p hq hp)

end Union

theorem tower : St_Integral → St_Tower := by
  intro int K _ _ X f d hf
  obtain ⟨_, _⟩ := id hf
  have := SmoothOfRelativeDimension.smooth d f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨V, ⟨hc, A, a, _, ha, hA⟩, max⟩ := (wellFounded_gt (α := Opens X)).has_min
    {V | IsClosed (V : Set X) ∧ ∃ (A : Scheme.{0}) (a : A ⟶ X), IsOpenImmersion a ∧ Set.range a = V ∧ Reach d (a ≫ f)}
    ⟨⊥, isClosed_empty, ∅, Scheme.emptyTo X, inferInstance, Set.range_eq_empty _, .base _ (Scheme.eq_emptyTo (Scheme.emptyTo X ≫ f) ▸ (Proper.union K d).1)⟩
  have all : (V : Set X) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => by_contra fun hx => ?_
    let C : X.Opens := ⟨irreducibleComponent x, PerfectRingCohomology.T.comp_open (PerfectRingCohomology.T.stalk_dom f) (fun C : irreducibleComponents X => C.1) (fun C => C.2)
      (fun x => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩) ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩⟩
    have hi : _root_.IsIrreducible (C : Set X) := isIrreducible_irreducibleComponent
    have hC : IsClosed (C : Set X) := isClosed_irreducibleComponent
    have hxC : x ∈ C := mem_irreducibleComponent
    have := PerfectRingCohomology.T.int_open (PerfectRingCohomology.T.stalk_dom f) C hi
    have : IsClosedImmersion C.ι := .of_isPreimmersion _ (C.range_ι ▸ hC)
    have hR : Reach d (C.ι ≫ f) := int K C _ d ‹_› ⟨by simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (C.ι ≫ f)), inferInstance⟩
    refine max ⟨V ∪ C, V.2.union C.2⟩ ⟨hc.union hC, _, coprod.desc a C.ι, isOpenImmersion_desc _ _ fun p q e => ?_, ?_, coprod.desc_comp f a C.ι ▸ Union.union hA hR⟩
      (lt_of_le_not_ge (fun a ha => .inl ha) fun h => hx (h (.inr hxC)))
    · have h₁ : a p ∈ (C : Set X) := C.range_ι ▸ ⟨q, e.symm⟩
      have h₂ : a p ∈ (V : Set X) := ha ▸ ⟨p, rfl⟩
      obtain ⟨b, -, h₃, h₄⟩ := hi.2 _ _ V.2 hc.isOpen_compl ⟨a p, h₁, h₂⟩ ⟨x, hxC, hx⟩
      exact h₄ h₃
    · rw [range_desc, ha, C.range_ι]
      rfl
  have : IsIso a := isIso_of_isOpenImmersion_of_opensRange_eq_top a (Opens.ext (ha.trans all))
  exact Union.iso a hf hA

end MainClauses.ArithmeticGeometry.ProperChow
