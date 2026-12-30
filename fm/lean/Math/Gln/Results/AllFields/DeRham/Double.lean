import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.SegreEmbedding
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

namespace Double

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ : Type} [Field κ] {Y P : Scheme.{0}}

theorem exists_union {A B : Scheme.{0}} (a : A ⟶ P) (b : B ⟶ P) [IsClosedImmersion a] [IsClosedImmersion b] :
    ∃ (E : Scheme.{0}) (e : E ⟶ P) (a' : A ⟶ E) (b' : B ⟶ E), IsClosedImmersion e ∧ a' ≫ e = a ∧ b' ≫ e = b ∧ Set.range e = Set.range a ∪ Set.range b := by
  have ha : (a.ker * b.ker).subschemeι.ker ≤ a.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact fun U => Ideal.mul_le_left
  have hb : (a.ker * b.ker).subschemeι.ker ≤ b.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact fun U => Ideal.mul_le_right
  refine ⟨_, (a.ker * b.ker).subschemeι, _, _, inferInstance, IsClosedImmersion.lift_fac _ _ ha, IsClosedImmersion.lift_fac _ _ hb, ?_⟩
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, a.support_ker, b.support_ker,
    a.isClosedEmbedding.isClosed_range.closure_eq, b.isClosedEmbedding.isClosed_range.closure_eq]

theorem exists_line (κ : Type) [Field κ] : ∃ (L : Scheme.{0}) (α : L ⟶ Spec (.of κ)) (t : Fin 1 → Γ(L, ⊤)) (a : L ⟶ Space κ 1) (p₀ p₁ : Spec (.of κ) ⟶ L),
    EtaleCohomologyTheory.IsAff α t ∧ a ≫ Space.π κ 1 = α ∧ p₀ ≫ α = 𝟙 _ ∧ p₁ ≫ α = 𝟙 _ ∧ ∀ x y, a (p₀ x) ≠ a (p₁ y) := by
  obtain ⟨L, α, t, _, hα⟩ : ∃ (L : Scheme.{0}) (α : L ⟶ Spec (.of κ)) (t : Fin 1 → Γ(L, ⊤)), IsAffine L ∧ EtaleCohomologyTheory.IsAff α t :=
    ⟨_, _, _, inferInstance, EtaleCohomologyTheory.isAff_affineSpace_g1 _ (Fin 1)⟩
  obtain ⟨b, hb, base⟩ := exists_of_coords (N := 1) (a := ![1, t 0]) (L.isoSpec.inv ≫ α) (i := 0) isUnit_one
  obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (L.isoSpec.inv ≫ α)
  have key (x : L) : (L.isoSpec.hom ≫ b) x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) κ) (MvPolynomial.X 1) ↔ x ∈ L.basicOpen (t 0) := by
    rw [Scheme.Hom.comp_apply, hb.mem_basicOpen (base.trans hρ) (MvPolynomial.isHomogeneous_X κ 1) one_pos, MvPolynomial.eval₂_X, ← L.toSpecΓ_preimage_basicOpen]
    rfl
  obtain ⟨p₀, ⟨h₀, k₀⟩, -⟩ := hα _ (𝟙 _) fun _ => 0
  obtain ⟨p₁, ⟨h₁, k₁⟩, -⟩ := hα _ (𝟙 _) fun _ => 1
  refine ⟨L, α, t, L.isoSpec.hom ≫ b, p₀, p₁, hα, by rw [Category.assoc, base, Iso.hom_inv_id_assoc], h₀, h₁, fun x y e => ?_⟩
  have m₁ : y ∈ p₁ ⁻¹ᵁ L.basicOpen (t 0) := by
    rw [Scheme.preimage_basicOpen_top, show p₁.appTop (t 0) = 1 from k₁ 0, Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial
  have m₀ : x ∈ p₀ ⁻¹ᵁ L.basicOpen (t 0) := (key _).1 (e ▸ (key _).2 m₁)
  rw [Scheme.preimage_basicOpen_top, show p₀.appTop (t 0) = 0 from k₀ 0, Scheme.basicOpen_zero] at m₀
  exact m₀

theorem smooth_empty {g : Y ⟶ Spec (.of κ)} {d : ℕ} (h : IsVariety d g) : IsSmoothSet g ∅ := by
  obtain ⟨-, n, e, _, he⟩ := h
  exact ⟨∅, Scheme.emptyTo Y, 0, inferInstance, ⟨inferInstance, n, Scheme.emptyTo _, inferInstance, Scheme.empty_ext _ _⟩, Set.range_eq_empty _⟩

theorem smooth_prod {g : Y ⟶ Spec (.of κ)} {π : P ⟶ Spec (.of κ)} {d : ℕ} (h : IsVariety d π) {T : Set Y} (hT : IsSmoothSet g T) :
    IsSmoothSet (pullback.fst g π ≫ g) (pullback.fst g π ⁻¹' T) := by
  obtain ⟨Z, i, d', _, hi, rfl⟩ := hT
  refine ⟨_, (pullbackRightPullbackFstIso g π i).inv ≫ pullback.snd i (pullback.fst g π), d' + d, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst_assoc]
    exact WeightMonodromyEveryPrime.isVariety_prod hi h
  · rw [← Scheme.Pullback.range_snd, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (pullbackRightPullbackFstIso g π i).inv.homeomorph.surjective.range_comp _

theorem smooth_section {g : Y ⟶ Spec (.of κ)} {r : P ⟶ Y} {σ : Y ⟶ P} [IsClosedImmersion σ] (h : σ ≫ r = 𝟙 Y) {T : Set Y} (hT : IsSmoothSet g T) :
    IsSmoothSet (r ≫ g) (r ⁻¹' T ∩ Set.range σ) := by
  obtain ⟨Z, i, d, _, hi, rfl⟩ := hT
  have back (y : Y) : r (σ y) = y := by rw [← Scheme.Hom.comp_apply, h]; rfl
  refine ⟨Z, i ≫ σ, d, inferInstance, by rwa [Category.assoc, reassoc_of% h], Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ⟨⟨w, (back _).symm⟩, _, rfl⟩
  · rintro ⟨⟨w, hw⟩, y, rfl⟩
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, back]⟩

theorem isUnion {g : Y ⟶ Spec (.of κ)} {π : P ⟶ Spec (.of κ)} {d : ℕ} (hπ : IsVariety d π) {Q} {W : Y.Opens} (hQ : IsSmoothFamily Q g) (hW : IsCovered Q W)
    {σ₀ σ₁ : Y ⟶ pullback g π} [IsClosedImmersion σ₀] [IsClosedImmersion σ₁] (h₀ : σ₀ ≫ pullback.fst g π = 𝟙 Y) (h₁ : σ₁ ≫ pullback.fst g π = 𝟙 Y)
    (apart : Set.range σ₀ ∩ Set.range σ₁ = ∅) {E : Scheme.{0}} (e : E ⟶ pullback g π) [IsClosedImmersion e]
    (he : Set.range e = pullback.fst g π ⁻¹' (W : Set Y)ᶜ ∪ Set.range σ₁ ∪ Set.range σ₀) : IsUnion (e ≫ pullback.fst g π ≫ g) := by
  obtain ⟨d', hg⟩ := hQ.2 _ _ hQ.1.top
  rw [Category.id_comp] at hg
  have hP := WeightMonodromyEveryPrime.isVariety_prod hg hπ
  obtain ⟨n, Z, i, hi, cover⟩ := hW
  let G : Set (Set ↥(pullback g π)) := (Set.range fun a => pullback.fst g π ⁻¹' Set.range (i a)) ∪ {Set.range σ₁} ∪ {Set.range σ₀}
  let U : Set (Set ↥(pullback g π)) := {∅, Set.range σ₀, Set.range σ₁, Set.univ}
  have hU : InfClosed U := by
    have apart' := (Set.inter_comm _ _).trans apart
    rintro _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl) <;> simp [U, apart, apart']
  let S : Set (Set ↥(pullback g π)) := {T | ∃ Z i, Q Z i ∧ ∃ u ∈ U, T = pullback.fst g π ⁻¹' Set.range i ∩ u}
  have hS : InfClosed S := by
    rintro _ ⟨Z, i, h, u, hu, rfl⟩ _ ⟨Z', i', h', u', hu', rfl⟩
    obtain ⟨Z'', i'', h'', r⟩ := hQ.1.inter _ _ _ _ h h'
    exact ⟨Z'', i'', h'', _, hU hu hu', by rw [r, Set.preimage_inter]; exact Set.inter_inter_inter_comm _ _ _ _⟩
  have top (u) (hu : u ∈ U) : u ∈ S := ⟨Y, 𝟙 Y, hQ.1.top, u, hu, Set.ext fun x => ⟨fun h => ⟨⟨_, rfl⟩, h⟩, And.right⟩⟩
  have sub : G ⊆ S := by
    rintro _ ((⟨a, rfl⟩ | rfl) | rfl)
    · exact ⟨_, _, hi a, Set.univ, by simp [U], (Set.inter_univ _).symm⟩
    · exact top _ (by simp [U])
    · exact top _ (by simp [U])
  refine ⟨_, _, _, e, infClosure G, hP, ‹_›, rfl, (((Set.finite_range _).union (Set.finite_singleton _)).union (Set.finite_singleton _)).infClosure,
    infClosed_infClosure, fun T hT => ?_, ?_⟩
  · obtain ⟨Z, i, h, u, hu, rfl⟩ := infClosure_min sub hS hT
    obtain ⟨m, hm⟩ := hQ.2 _ _ h
    have s : IsSmoothSet g (Set.range i) := ⟨Z, i, m, hQ.1.closed _ _ h, hm, rfl⟩
    obtain rfl | rfl | rfl | rfl := hu
    · rw [Set.inter_empty]
      exact smooth_empty hP
    · exact smooth_section h₀ s
    · exact smooth_section h₁ s
    · rw [Set.inter_univ]
      exact smooth_prod hπ s
  · have hG : Set.range e = ⋃₀ G := by
      rw [he, cover, Set.sUnion_union, Set.sUnion_union, Set.sUnion_singleton, Set.sUnion_singleton, Set.sUnion_range, Set.preimage_iUnion]
    rw [hG]
    refine (Set.sUnion_mono subset_infClosure).antisymm (Set.sUnion_subset fun T hT => ?_)
    exact infClosure_min (t := {T | T ⊆ ⋃₀ G}) (fun T hT => Set.subset_sUnion_of_mem hT) (fun T hT T' _ => Set.inter_subset_left.trans hT) hT

end Double

open Double in
theorem double : St_Double := by
  intro κ _ Y g Q W hQ hW
  obtain ⟨L, α, t, a, p₀, p₁, hα, ha, h₀, h₁, ne⟩ := exists_line κ
  have hπ : IsVariety 1 (Space.π κ 1) := ⟨DeRhamComparison.smooth_proj κ 1, 1, 𝟙 _, inferInstance, Category.id_comp _⟩
  generalize Space.π κ 1 = π at ha hπ
  have := hπ.isProper
  have sec (p : Spec (.of κ) ⟶ L) (h : p ≫ α = 𝟙 _) : ∃ σ : Y ⟶ pullback g π, IsClosedImmersion σ ∧ σ ≫ pullback.fst g π = 𝟙 Y ∧ σ ≫ pullback.snd g π = g ≫ p ≫ a := by
    have w : 𝟙 Y ≫ g = (g ≫ p ≫ a) ≫ π := by simp [ha, h]
    have : IsClosedImmersion (pullback.lift _ _ w ≫ pullback.fst g π) := by
      rw [pullback.lift_fst]
      infer_instance
    exact ⟨_, IsClosedImmersion.of_comp _ (pullback.fst g π), pullback.lift_fst _ _ w, pullback.lift_snd _ _ w⟩
  obtain ⟨σ₀, _, f₀, g₀⟩ := sec p₀ h₀
  obtain ⟨σ₁, _, f₁, g₁⟩ := sec p₁ h₁
  have apart (x y : Y) : σ₀ x ≠ σ₁ y := fun e => ne (g x) (g y) (by
    have := congrArg (pullback.snd g π) e
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, g₀, g₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this)
  obtain ⟨Z, z, _, hz⟩ : ∃ (Z : Scheme.{0}) (z : Z ⟶ Y), IsClosedImmersion z ∧ Set.range z = (W : Set Y)ᶜ :=
    ⟨_, (Scheme.IdealSheafData.vanishingIdeal ⟨(W : Set Y)ᶜ, W.2.isClosed_compl⟩).subschemeι, inferInstance, by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl⟩
  obtain ⟨E', e', m, e₁, _, hm, he₁, r'⟩ := exists_union (pullback.snd z (pullback.fst g π)) σ₁
  obtain ⟨E, e, c, e₀, _, hc, he₀, r⟩ := exists_union e' σ₀
  rw [Scheme.Pullback.range_snd, hz] at r'
  have : IsClosedImmersion (c ≫ e) := by rwa [hc]
  have : IsClosedImmersion (e₀ ≫ e) := by rwa [he₀]
  have cc := IsClosedImmersion.of_comp c e
  have inj := e.isClosedEmbedding.injective
  have w : (pullback.fst (z ≫ g) α ≫ z) ≫ g = (pullback.snd (z ≫ g) α ≫ a) ≫ π := by simp [ha, pullback.condition]
  have w' (p : Spec (.of κ) ⟶ L) (h : p ≫ α = 𝟙 _) : 𝟙 Z ≫ z ≫ g = (z ≫ g ≫ p) ≫ α := by simp [h]
  refine ⟨E, e ≫ pullback.fst g π ≫ g, isUnion hπ hQ hW f₀ f₁ ?_ e (by rw [r, r']), ⟨(Set.range c)ᶜ, c.isClosedEmbedding.isClosed_range.isOpen_compl⟩,
    e₀, Z, E', pullback (z ≫ g) α, z, c, e₁, pullback.fst _ _, _, pullback.lift _ _ (pullback.lift_fst _ _ w).symm ≫ m, pullback.lift _ _ (w' p₀ h₀), pullback.lift _ _ (w' p₁ h₁),
    IsClosedImmersion.of_comp e₀ e, by rw [reassoc_of% he₀, reassoc_of% f₀], fun x hx => ?_, ?_, ‹_›, hz, cc, (compl_compl _).symm,
    by rw [reassoc_of% hc, reassoc_of% he₁, reassoc_of% f₁], hα.bc' (IsPullback.of_hasPullback (z ≫ g) α).flip, ?_, pullback.lift_fst _ _ _, pullback.lift_fst _ _ _, ?_, ?_⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨x, rfl⟩, y, e⟩
    exact apart x y e.symm
  · obtain ⟨y, hy⟩ | ⟨y, hy⟩ := r.le ⟨x, rfl⟩
    · exact (hx ⟨y, inj (by rw [← Scheme.Hom.comp_apply, hc, hy])⟩).elim
    · exact ⟨y, inj (by rw [← Scheme.Hom.comp_apply, he₀, hy])⟩
  · have back (y : Y) : pullback.fst g π (σ₀ y) = y := by rw [← Scheme.Hom.comp_apply, f₀]; rfl
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ⟨fun hy => by_contra fun hn => ?_, fun hy ⟨x, hx⟩ => ?_⟩)
    · obtain ⟨x, hx⟩ : σ₀ y ∈ Set.range e' := r'.ge (Or.inl (by rwa [Set.mem_preimage, back]))
      exact hy ⟨x, inj (by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc, he₀, hx])⟩
    · have hx' : e' x = σ₀ y := by rw [← hc, ← he₀, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx]
      obtain h | ⟨y', h⟩ := r'.le ⟨x, hx'⟩
      · rw [Set.mem_preimage, back] at h
        exact h hy
      · exact apart y y' h.symm
  · rw [Category.assoc, reassoc_of% hc, reassoc_of% hm, pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc]
  · rw [← cancel_mono e]
    simp only [Category.assoc]
    rw [hc, hm, he₀, pullback.lift_snd]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, f₀, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, g₀, Category.assoc, Category.assoc]
  · rw [← cancel_mono e']
    simp only [Category.assoc]
    rw [hm, he₁, pullback.lift_snd]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, f₁, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, g₁, Category.assoc, Category.assoc]

end MainClauses.ArithmeticGeometry.Mixed.Dr
