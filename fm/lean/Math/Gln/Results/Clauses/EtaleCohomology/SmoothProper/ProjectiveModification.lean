import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Dimension
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnionSteps
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

namespace Cover

variable {K : Type} [Field K] {X A B : Scheme.{0}}

theorem forall_coprod {p : (A ⨿ B : Scheme.{0}) → Prop} (l : ∀ a, p ((coprod.inl : A ⟶ A ⨿ B) a)) (r : ∀ b, p ((coprod.inr : B ⟶ A ⨿ B) b)) (z) : p z := by
  obtain ⟨a | b, rfl⟩ := (coprodMk A B).surjective z
  · exact coprodMk_inl A B a ▸ l a
  · exact coprodMk_inr A B b ▸ r b

theorem desc_inl (a : A ⟶ X) (b : B ⟶ X) (x) : coprod.desc a b ((coprod.inl : A ⟶ A ⨿ B) x) = a x := by
  rw [← Scheme.Hom.comp_apply, coprod.inl_desc]

theorem desc_inr (a : A ⟶ X) (b : B ⟶ X) (x) : coprod.desc a b ((coprod.inr : B ⟶ A ⨿ B) x) = b x := by
  rw [← Scheme.Hom.comp_apply, coprod.inr_desc]

theorem range_desc (a : A ⟶ X) (b : B ⟶ X) : Set.range (coprod.desc a b) = Set.range a ∪ Set.range b := by
  refine subset_antisymm (Set.range_subset_iff.2 (forall_coprod (fun x => .inl ⟨x, (desc_inl a b x).symm⟩) fun x => .inr ⟨x, (desc_inr a b x).symm⟩)) ?_
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  exacts [⟨_, desc_inl a b x⟩, ⟨_, desc_inr a b x⟩]

theorem isOpenImmersion_desc (a : A ⟶ X) (b : B ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b] (h : ∀ x y, a x ≠ b y) : IsOpenImmersion (coprod.desc a b) := by
  let α (i : ULift.{0} WalkingPair) : (i.1.casesOn A B : Scheme.{0}) ⟶ X := i.1.casesOn (motive := fun j => (j.casesOn A B : Scheme.{0}) ⟶ X) a b
  have : ∀ i, IsOpenImmersion (α i) := by
    rintro ⟨_ | _⟩
    exacts [‹IsOpenImmersion a›, ‹IsOpenImmersion b›]
  have d : Disjoint (Set.range a) (Set.range b) := Set.disjoint_range_iff.2 h
  have : IsOpenImmersion (Sigma.desc α) := by
    refine isOpenImmersion_sigmaDesc _ α ?_
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ne
    exacts [(ne rfl).elim, d, d.symm, (ne rfl).elim]
  have e : (coprodIsoSigma A B).inv ≫ coprod.desc a b = Sigma.desc α := by
    refine Sigma.hom_ext _ _ ?_
    rintro ⟨_ | _⟩
    · rw [← Category.assoc, ι_left_coprodIsoSigma_inv, coprod.inl_desc, Sigma.ι_comp_desc]
    · rw [← Category.assoc, ι_right_coprodIsoSigma_inv, coprod.inr_desc, Sigma.ι_comp_desc]
  rw [(Iso.inv_comp_eq _).1 e]
  infer_instance

theorem isSmall_union {f : X ⟶ Spec (.of K)} {d : ℕ} {S T U : Set X} (hS : IsSmall f S d) (hT : IsSmall f T d) (h : U ⊆ S ∪ T) : IsSmall f U d :=
  fun Ω _ _ x hx p m => (h m).elim (hS Ω x hx p) (hT Ω x hx p)

variable (f : X ⟶ Spec (.of K)) (d : ℕ)

def HasCover (V : Set X) : Prop := ∃ (Y T : Scheme.{0}) (π : Y ⟶ X) (t : T ⟶ Y), IsVariety d (π ≫ f) ∧ IsOpenImmersion t ∧ IsOpenImmersion (t ≫ π) ∧ (∀ y, π y ∈ V) ∧
  (∀ y z, π (t z) = π y → y ∈ Set.range t) ∧ IsSmall f (V \ Set.range (t ≫ π)) d ∧ IsSmall (π ≫ f) (Set.range t)ᶜ d

variable {f d}

theorem empty (un : St_Union) : HasCover f d ∅ :=
  ⟨∅, ∅, Scheme.emptyTo X, 𝟙 _, Scheme.eq_emptyTo (Scheme.emptyTo X ≫ f) ▸ (un K d).1, inferInstance, inferInstance, isEmptyElim, isEmptyElim,
    fun _ _ _ _ _ _ m => m.1.elim, fun _ _ _ x _ _ _ => isEmptyElim (x (IsLocalRing.closedPoint _))⟩

theorem union (bc : SchemeBaseChangeLaws) (un : St_Union) {V V' : Set X} (dis : Disjoint V V') : HasCover f d V → HasCover f d V' → HasCover f d (V ∪ V') := by
  rintro ⟨Y, T, π, t, var, _, _, mem, sat, s₁, s₂⟩ ⟨Y', T', π', t', var', _, _, mem', sat', s₁', s₂'⟩
  have ne (y y') : π y ≠ π' y' := dis.ne_of_mem (mem y) (mem' y')
  have e : coprod.desc (t ≫ coprod.inl) (t' ≫ coprod.inr) ≫ coprod.desc π π' = coprod.desc (t ≫ π) (t' ≫ π') := by simp
  have l (y) (h : y ∈ Set.range t) : (coprod.inl : Y ⟶ Y ⨿ Y') y ∈ Set.range (coprod.desc (t ≫ coprod.inl) (t' ≫ coprod.inr)) := by
    obtain ⟨z, rfl⟩ := h
    exact ⟨_, desc_inl _ _ z⟩
  have r (y) (h : y ∈ Set.range t') : (coprod.inr : Y' ⟶ Y ⨿ Y') y ∈ Set.range (coprod.desc (t ≫ coprod.inl) (t' ≫ coprod.inr)) := by
    obtain ⟨z, rfl⟩ := h
    exact ⟨_, desc_inr _ _ z⟩
  refine ⟨Y ⨿ Y', T ⨿ T', coprod.desc π π', coprod.desc (t ≫ coprod.inl) (t' ≫ coprod.inr), coprod.desc_comp f π π' ▸ (un K d).2 _ _ var var',
    isOpenImmersion_desc _ _ fun _ _ => inl_ne_inr _ _ _ _, e ▸ isOpenImmersion_desc _ _ fun _ _ => ne _ _,
    forall_coprod (fun y => .inl (desc_inl π π' y ▸ mem y)) fun y => .inr (desc_inr π π' y ▸ mem' y), ?_, isSmall_union s₁ s₁' ?_, ?_⟩
  · refine forall_coprod (fun y => forall_coprod (fun z h => ?_) fun z h => ?_) fun y => forall_coprod (fun z h => ?_) fun z h => ?_ <;>
      simp only [desc_inl, desc_inr, Scheme.Hom.comp_apply] at h
    exacts [l y (sat y z h), (ne _ _ h.symm).elim, (ne _ _ h).elim, r y (sat' y z h)]
  · rw [e, range_desc]
    exact fun x h => h.1.imp (fun m => ⟨m, fun n => h.2 (.inl n)⟩) fun m => ⟨m, fun n => h.2 (.inr n)⟩
  · refine isSmall_union ((bc.restrict _ coprod.inl _ d).1 ?_) ((bc.restrict _ coprod.inr _ d).1 ?_)
      (forall_coprod (fun y h => .inl ⟨h, y, rfl⟩) fun y h => .inr ⟨h, y, rfl⟩)
    · rw [coprod.inl_desc_assoc]
      exact isSmall_union s₂ s₂ fun y h => .inl fun m => h (l y m)
    · rw [coprod.inr_desc_assoc]
      exact isSmall_union s₂' s₂' fun y h => .inl fun m => h (r y m)

theorem integral [CharZero K] (bc : SchemeBaseChangeLaws) (md : St_Modification) (a : A ⟶ X) [IsOpenImmersion a] [IsIntegral A] [SmoothOfRelativeDimension d f] [IsProper (a ≫ f)] :
    HasCover f d (Set.range a) := by
  obtain ⟨e, Y, O, g, j, π, W, var, -, -, -, w, -, ⟨-, _, s₁, s₂⟩, dim, -, -, iso⟩ := md K (a ≫ f) ⟨inferInstance, inferInstance, inferInstance⟩ ‹_›
  have := iso ‹_›
  obtain rfl : e = d := by
    rw [Dimension.smooth (a ≫ f) (0 + d) inferInstance inferInstance, zero_add] at dim
    exact_mod_cast dim.symm
  have h : (π ⁻¹ᵁ W).ι ≫ π ≫ a = π ∣_ W ≫ W.ι ≫ a := (morphismRestrict_ι_assoc π W a).symm
  refine ⟨O, π ⁻¹ᵁ W, π ≫ a, (π ⁻¹ᵁ W).ι, ?_, inferInstance, h ▸ inferInstance, fun y => ⟨_, rfl⟩, fun y z h => ?_, ?_, ?_⟩
  · obtain ⟨_, n, c, _, hc⟩ := var
    rw [Category.assoc, ← w]
    exact ⟨by simpa using (inferInstance : SmoothOfRelativeDimension (0 + e) (j ≫ g)), n, j ≫ c, inferInstance, by rw [Category.assoc, hc]⟩
  · rw [Scheme.Opens.range_ι]
    exact show π y ∈ W from a.isOpenEmbedding.injective h ▸ z.2
  · rw [Set.sdiff_eq_compl_inter, ← bc.restrict]
    refine isSmall_union s₁ s₁ fun x hx => .inl fun m => hx ?_
    obtain ⟨z, hz⟩ := (π ∣_ W).surjective ⟨x, m⟩
    exact ⟨z, by rw [h, Scheme.Hom.comp_apply, hz]; rfl⟩
  · rwa [Category.assoc, Scheme.Opens.range_ι]

theorem univ [CharZero K] (bc : SchemeBaseChangeLaws) (md : St_Modification) (un : St_Union) [SmoothOfRelativeDimension d f] [IsProper f] : HasCover f d Set.univ := by
  have := SmoothOfRelativeDimension.smooth d f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨V, ⟨hc, hV⟩, max⟩ := (wellFounded_gt (α := Opens X)).has_min {V | IsClosed (V : Set X) ∧ HasCover f d V} ⟨⊥, isClosed_empty, empty un⟩
  refine Set.eq_univ_of_forall (s := (V : Set X)) (fun x => by_contra fun hx => ?_) ▸ hV
  let C : X.Opens := ⟨irreducibleComponent x, PerfectRingCohomology.T.comp_open (PerfectRingCohomology.T.stalk_dom f) (fun C : irreducibleComponents X => C.1) (fun C => C.2)
    (fun x => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩) ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  have hi : IsIrreducible (C : Set X) := isIrreducible_irreducibleComponent
  have hC : IsClosed (C : Set X) := isClosed_irreducibleComponent
  have hxC : x ∈ C := mem_irreducibleComponent
  have := PerfectRingCohomology.T.int_open (PerfectRingCohomology.T.stalk_dom f) C hi
  have : IsClosedImmersion C.ι := .of_isPreimmersion _ (C.range_ι ▸ hC)
  refine max ⟨V ∪ C, V.2.union C.2⟩ ⟨hc.union hC, union bc un (Set.disjoint_left.2 fun a h₂ h₁ => ?_) hV (C.range_ι ▸ integral bc md C.ι)⟩
    (lt_of_le_not_ge (fun a ha => .inl ha) fun h => hx (h (.inr hxC)))
  obtain ⟨b, -, h₃, h₄⟩ := hi.2 _ _ V.2 hc.isOpen_compl ⟨a, h₁, h₂⟩ ⟨x, hxC, hx⟩
  exact h₄ h₃

end Cover

theorem cover : SchemeBaseChangeLaws → St_Modification → St_Union → St_Cover := by
  intro bc md un K _ _ X f d _ _
  obtain ⟨Y, T, π, t, var, _, _, -, sat, s₁, s₂⟩ := Cover.univ (f := f) (d := d) bc md un
  have := var.isProper
  have : IsProper π := .of_comp π f
  have e : π ⁻¹ᵁ (t ≫ π).opensRange = t.opensRange := le_antisymm (fun y ⟨z, h⟩ => sat y z h) fun y ⟨z, h⟩ => ⟨z, congrArg π h⟩
  refine ⟨Y, π, (t ≫ π).opensRange, var, SchemeModifications.isRelProj var (𝟙 Y) π (Category.id_comp _), ?_, by rwa [← Set.compl_eq_univ_sdiff] at s₁, by rwa [e]⟩
  have sq := IsOpenImmersion.isPullback (t ≫ π).isoOpensRange.hom t (t ≫ π).opensRange.ι π (t ≫ π).isoOpensRange_hom_ι.symm (by rw [Scheme.Opens.opensRange_ι, e])
  rw [← (isPullback_morphismRestrict π _).isoIsPullback_hom_fst _ _ sq]
  infer_instance

end MainClauses.ArithmeticGeometry.Proper
