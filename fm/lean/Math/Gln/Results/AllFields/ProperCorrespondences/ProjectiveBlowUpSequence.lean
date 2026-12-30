import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.BlowupSequence
import Gln.AlgebraicGeometry.Flattening.Comap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory MainClauses.ArithmeticGeometry.Proper

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Tower

variable {S T X X' : Scheme.{0}}

def IsPrincipal (I : S.IdealSheafData) : Prop := ∀ (x : S) (W : S.Opens), x ∈ W → ∃ V : S.affineOpens, x ∈ V.1 ∧ V.1 ≤ W ∧ ∃ a, I.ideal V = Ideal.span {a}

theorem IsPrincipal.comap' {I : S.IdealSheafData} (h : ∀ x : S, ∃ V : S.affineOpens, x ∈ V.1 ∧ ∃ a, I.ideal V = Ideal.span {a}) (g : T ⟶ S) :
    IsPrincipal (I.comap g) := by
  intro x W hW
  obtain ⟨V, hV, a, ha⟩ := h (g x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, le⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ W ⊓ g ⁻¹ᵁ V.1 from ⟨hW, hV⟩) (W ⊓ g ⁻¹ᵁ V.1).2
  have e : U ≤ g ⁻¹ᵁ V.1 := fun y hy => (le hy).2
  refine ⟨⟨U, hU⟩, hx, fun y hy => (le hy).1, (g.appLE V.1 U e).hom a, ?_⟩
  rw [FlatteningTheory.rowComap S T I g V ⟨U, hU⟩ e, ha, Ideal.map_span, Set.image_singleton]

theorem IsPrincipal.comap {I : S.IdealSheafData} (h : IsPrincipal I) (g : T ⟶ S) : IsPrincipal (I.comap g) :=
  .comap' (fun x => let ⟨V, hV, _, ha⟩ := h x ⊤ trivial; ⟨V, hV, ha⟩) g

theorem isPrincipal_of_isCartier {I : S.IdealSheafData} (h : FlatteningTheory.IsCartier I) : IsPrincipal I := by
  have := IsPrincipal.comap' (I := I) (fun x => let ⟨V, hV, a, _, ha⟩ := h x; ⟨V, hV, a, ha⟩) (𝟙 S)
  rwa [Scheme.IdealSheafData.comap_id] at this

theorem IsPrincipal.isCartier [IsIntegral S] {I : S.IdealSheafData} (h : IsPrincipal I) (ne : (I.support : Set S) ≠ Set.univ) : FlatteningTheory.IsCartier I := by
  intro x
  obtain ⟨V, hV, -, a, ha⟩ := h x ⊤ trivial
  have : Nonempty V.1 := ⟨⟨x, hV⟩⟩
  refine ⟨V, hV, a, mem_nonZeroDivisors_of_ne_zero ?_, ha⟩
  rintro rfl
  refine ne (Set.eq_univ_of_univ_subset ?_)
  rw [← (V.1.2.dense ⟨x, hV⟩).closure_eq]
  refine closure_minimal (fun y hy => (I.mem_support_iff_of_mem (U := V) hy).2 ?_) I.support.isClosed
  rw [ha, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Scheme.basicOpen_zero]
  exact fun h => h

theorem support_comap_ne {I : S.IdealSheafData} (ne : (I.support : Set S) ≠ Set.univ) (g : T ⟶ S) [IsDominant g] : ((I.comap g).support : Set T) ≠ Set.univ := by
  obtain ⟨t, ht⟩ := g.denseRange.exists_mem_open I.support.isClosed.isOpen_compl (Set.nonempty_compl.2 ne)
  intro e
  have m : t ∈ ((I.comap g).support : Set T) := e ▸ Set.mem_univ t
  rw [Scheme.IdealSheafData.support_comap] at m
  exact ht m

theorem dense_compl {I : S.IdealSheafData} (h : FlatteningTheory.IsCartier I) : Dense (I.support : Set S)ᶜ := by
  let U : S.Opens := I.support.compl
  obtain ⟨_, _⟩ := FlatteningTheory.Mono.cart (U := U) h (compl_compl _).symm
  have hd : DenseRange U.ι := U.ι.denseRange
  rwa [DenseRange, U.range_ι] at hd

theorem isCartier_comap [IsIntegral T] {I : S.IdealSheafData} (h : FlatteningTheory.IsCartier I) (g : T ⟶ S) [IsDominant g] : FlatteningTheory.IsCartier (I.comap g) :=
  have : Nonempty S := ⟨g (Classical.arbitrary T)⟩
  ((isPrincipal_of_isCartier h).comap g).isCartier (support_comap_ne (Set.nonempty_compl.1 (dense_compl h).nonempty) g)

theorem isDominant [IsIntegral X] [Nonempty X'] {b : X' ⟶ X} {I : X.IdealSheafData} (h : FlatteningTheory.IsBlowup I b) : IsDominant b := by
  let U : X.Opens := I.support.compl
  have : IsIso (b ∣_ U) := ((BlowUps.blowup X I).2 X' b h).2.1 U disjoint_compl_left
  obtain ⟨y, hy⟩ := (dense_compl h.cartier).nonempty
  rw [Scheme.IdealSheafData.support_comap] at hy
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, U.range_ι]
    exact U.2.dense ⟨b y, hy⟩⟩
  have : IsDominant ((b ⁻¹ᵁ U).ι ≫ b) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact .of_comp (b ⁻¹ᵁ U).ι b

theorem isIntegral_obj [IsIntegral X] (s : Hironaka.BlowupSeq X) [Nonempty s.top] (i : ℕ) : i ≤ s.length → IsIntegral (s.obj i) := by
  induction i with
  | zero =>
    intro h
    have : Nonempty (s.obj 0) := ⟨s.down h (Classical.arbitrary s.top)⟩
    exact isIntegral_of_isOpenImmersion s.isoZero.hom
  | succ i ih =>
    intro h
    have : Nonempty (s.obj (i + 1)) := ⟨s.down h (Classical.arbitrary s.top)⟩
    have := ih (Nat.le_of_succ_le h)
    exact isIntegral_of_isBlowup (isBlowup_of (s.isBlowup_blowupMap i h))

theorem isDominant_down [IsIntegral X] (s : Hironaka.BlowupSeq X) [Nonempty s.top] {i j : ℕ} (h : i ≤ j) : j ≤ s.length → IsDominant (s.down h) := by
  induction j, h using Nat.le_induction with
  | base =>
    intro _
    rw [s.down_self]
    infer_instance
  | succ j h ih =>
    intro hj
    have := ih (Nat.le_of_succ_le hj)
    have := isIntegral_obj s j (Nat.le_of_succ_le hj)
    have := isIntegral_obj s (j + 1) hj
    have : IsDominant (s.down (Nat.le_succ j)) := isDominant (isBlowup_of (s.isBlowup_blowupMap j hj))
    have e : s.down (Nat.le_succ j) ≫ s.down h = s.down (Nat.le_succ_of_le h) := s.down_trans h _
    rw [← e]
    infer_instance

theorem exists_projective {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Spec (.of K)) (π : Y ⟶ X) (hp : Resolution.IsProjective (π ≫ f))
    (s : Hironaka.BlowupSeq X) [Nonempty s.top] (t : s.top ⟶ Y) (ht : t ≫ π = s.topMap) (i : ℕ) : ∀ h : i ≤ s.length,
    ∃ (Z : Scheme.{0}) (p : Z ⟶ s.obj i) (u : s.top ⟶ Z), IsIntegral Z ∧ Resolution.IsProjective (p ≫ s.structMap i ≫ f) ∧ u ≫ p = s.down h := by
  induction i with
  | zero =>
    intro h
    refine ⟨Y, π ≫ s.isoZero.inv, t, inferInstance, ?_, ?_⟩
    · rwa [s.structMap_zero, Category.assoc, s.isoZero.inv_hom_id_assoc]
    · rw [← Category.assoc, ht, Iso.comp_inv_eq]
      rfl
  | succ i ih =>
    intro h
    obtain ⟨Z, p, u, _, hZ, hu⟩ := ih (Nat.le_of_succ_le h)
    have hβ := isBlowup_of (s.isBlowup_blowupMap i h)
    obtain ⟨Z', b, hb⟩ := (BlowUps.blowup Z ((s.center i).comap p)).1
    have := isIntegral_obj s _ le_rfl
    have := isDominant_down s h le_rfl
    have e : s.down h ≫ s.blowupMap i = u ≫ p := (s.down_trans _ h).trans hu.symm
    have c : FlatteningTheory.IsCartier ((s.center i).comap (u ≫ p)) := by
      rw [← e, Scheme.IdealSheafData.comap_comp]
      exact isCartier_comap hβ.cartier _
    obtain ⟨p', hp', -⟩ := hβ.univ Z' (b ≫ p) (by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hb.cartier)
    obtain ⟨u', hu', -⟩ := hb.univ _ u (by rwa [Scheme.IdealSheafData.comap_comp] at c)
    have : Nonempty Z' := ⟨u' (Classical.arbitrary s.top)⟩
    have := isIntegral_of_isBlowup hb
    refine ⟨Z', p', u', this, ?_, (hβ.univ _ _ c).unique ?_ e⟩
    · rw [s.structMap_succ, Category.assoc, ← Category.assoc p', hp', Category.assoc]
      exact (SchemeModifications.isHProjective_iff _).1 (BlowUps.bp K _ _ _ _ _ ((SchemeModifications.isHProjective_iff _).2 hZ) hb)
    · rw [Category.assoc, hp', ← Category.assoc, hu']

end Tower

theorem top : St_Top := by
  rintro K _ X Y f π _ _ _ hp - s _ ⟨t, ht⟩
  obtain ⟨Z, p, u, -, ⟨n, e, _, he⟩, hu⟩ := Tower.exists_projective f π hp s t ht _ le_rfl
  rw [s.down_self] at hu
  have := ReciprocityAllWeights.EtaleCohomologyOfVarieties.Space.isProper K n
  have : IsSeparated (p ≫ s.structMap s.length ≫ f) := he ▸ inferInstance
  have : IsSeparated p := .of_comp p (s.structMap s.length ≫ f)
  have : IsClosedImmersion (u ≫ p) := hu ▸ inferInstance
  have : IsClosedImmersion u := .of_comp u p
  refine ⟨n, u ≫ e, inferInstance, ?_⟩
  rw [Category.assoc, he, ← Category.assoc, hu]
  exact Category.id_comp _

end MainClauses.ArithmeticGeometry.ProperChow
