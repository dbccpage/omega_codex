import Gln.Results.AllFields.NormalCrossings.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution Scheme.IdealSheafData

namespace MainClauses.ArithmeticGeometry.SchemeModifications

namespace Family

def Part {Y : Scheme.{0}} {n : ℕ} (D : Fin n → Y.IdealSheafData) (Z : Scheme.{0}) (i : Z ⟶ Y) : Prop :=
  ∃ (J : Y.IdealSheafData) (I : Finset (Fin n)) (c : Z ⟶ J.subscheme), J = I.sup D ∧ IsOpenImmersion c ∧
    IsClosed (Set.range c) ∧ i = c ≫ J.subschemeι

theorem part_opens {Y : Scheme.{0}} {n : ℕ} (D : Fin n → Y.IdealSheafData) (J : Y.IdealSheafData) (I : Finset (Fin n))
    (h : J = I.sup D) (V : J.subscheme.Opens) (hV : IsClosed (V : Set J.subscheme)) : Part D V (V.ι ≫ J.subschemeι) :=
  ⟨J, I, V.ι, h, inferInstance, by rwa [Scheme.Opens.range_ι], rfl⟩

theorem incl_apply {Y : Scheme.{0}} {I J : Y.IdealSheafData} (h : I ≤ J) (x : J.subscheme) :
    I.subschemeι (inclusion h x) = J.subschemeι x := by
  rw [← Scheme.Hom.comp_apply, inclusion_subschemeι]

theorem part_inter {Y : Scheme.{0}} {n : ℕ} (D : Fin n → Y.IdealSheafData) (Z : Scheme.{0}) (i : Z ⟶ Y) (Z' : Scheme.{0})
    (i' : Z' ⟶ Y) (h : Part D Z i) (h' : Part D Z' i') :
    ∃ Z'' i'', Part D Z'' i'' ∧ Set.range i'' = Set.range i ∩ Set.range i' := by
  obtain ⟨J, I, c, hJ, ho, hc, rfl⟩ := h
  obtain ⟨J', I', c', hJ', ho', hc', rfl⟩ := h'
  have h1 : J ≤ J ⊔ J' := le_sup_left
  have h2 : J' ≤ J ⊔ J' := le_sup_right
  let V : (J ⊔ J').subscheme.Opens := (inclusion h1) ⁻¹ᵁ c.opensRange ⊓ (inclusion h2) ⁻¹ᵁ c'.opensRange
  have hV : (V : Set (J ⊔ J').subscheme) = (inclusion h1) ⁻¹' Set.range c ∩ (inclusion h2) ⁻¹' Set.range c' := rfl
  refine ⟨V, V.ι ≫ (J ⊔ J').subschemeι, part_opens D _ (I ∪ I') (by rw [Finset.sup_union, hJ, hJ']) V ?_, ?_⟩
  · rw [hV]
    exact (hc.preimage (inclusion h1).continuous).inter (hc'.preimage (inclusion h2).continuous)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : V.ι x ∈ (V : Set (J ⊔ J').subscheme) := by
        rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
      rw [hV] at hx
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
      · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ha, incl_apply]
      · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hb, incl_apply]
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      rw [Scheme.Hom.comp_apply] at ha hb
      have hy : y ∈ Set.range (J ⊔ J').subschemeι := by
        rw [range_subschemeι, support_sup, TopologicalSpace.Closeds.coe_inf, ← range_subschemeι, ← range_subschemeι]
        exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
      obtain ⟨w, rfl⟩ := hy
      have hw : w ∈ Set.range V.ι := by
        rw [Scheme.Opens.range_ι, hV]
        refine ⟨⟨a, J.subschemeι.isEmbedding.injective ?_⟩, ⟨b, J'.subschemeι.isEmbedding.injective ?_⟩⟩
        · rw [incl_apply]; exact ha
        · rw [incl_apply]; exact hb
      obtain ⟨v, rfl⟩ := hw
      exact ⟨v, Scheme.Hom.comp_apply _ _ _⟩

end Family

theorem st_family : St_family := by
  intro κ _ Y g d n D hg hD
  refine ⟨Family.Part D, ?_, ?_, Family.part_inter D, fun a V hV => Family.part_opens D _ {a} (Finset.sup_singleton).symm V hV⟩
  · rintro Z i ⟨J, I, c, rfl, ho, hc, rfl⟩
    have : IsClosedImmersion c := .of_isPreimmersion c hc
    have hs := (hD I).1
    obtain ⟨-, m, e, he, hπ⟩ := hg
    refine ⟨inferInstance, 0 + (d - I.card), ?_, m, (c ≫ (I.sup D).subschemeι) ≫ e, inferInstance, ?_⟩
    · rw [Category.assoc]
      infer_instance
    · rw [Category.assoc, hπ]
  · refine ⟨⊥, ∅, inv (subschemeι ⊥), Finset.sup_empty.symm, inferInstance, ?_, (IsIso.inv_hom_id _).symm⟩
    exact (IsClosedImmersion.iff_isPreimmersion.mp inferInstance).2

end MainClauses.ArithmeticGeometry.SchemeModifications
