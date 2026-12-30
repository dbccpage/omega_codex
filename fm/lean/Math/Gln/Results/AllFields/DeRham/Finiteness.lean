import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DualGysinClasses

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

namespace Finiteness

variable {Λ : Type} [CommRing Λ]

theorem ext {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module Λ A] [Module Λ B] [Module Λ C]
    {u : A →ₗ[Λ] B} {v : B →ₗ[Λ] C} (h : Exact u v) (_ : Finite A) (_ : Finite C) : Finite B := by
  refine Finite.of_surjective (fun z : A × C => u z.1 + invFun v z.2) fun b => ?_
  obtain ⟨a, ha⟩ := (h (b - invFun v (v b))).1 (by rw [map_sub, invFun_eq (f := v) ⟨b, rfl⟩, sub_self])
  exact ⟨(a, v b), eq_sub_iff_add_eq.1 ha⟩

variable (M : ModuleCat.{0} Λ) {Y Z : Scheme.{0}}

def All (U : Y.Opens) : Prop := ∀ i, Finite (RelativeEtaleCohomology₂ U M i)

def Off (S : Set Y) : Prop := ∃ U : Y.Opens, (U : Set Y) = Sᶜ ∧ All M U

variable {M}

theorem top : All M (⊤ : Y.Opens) ↔ ∀ i, Finite (EtaleCohomologyTheory.ConstantSheafCohomology Y M i) :=
  forall_congr' fun i => ((hrs subs Λ).top ⊤ M i rfl).finite_iff

theorem left {i : Z ⟶ Y} {V' V W} (t : IsTriple i V' V W) (hW : All M W) (hV : All M V) : All M V' := by
  obtain ⟨δ, h⟩ := longExactSequence_of_openClosedFunctorLaws subs (hrs subs) Λ
  obtain ⟨h₀, h⟩ := (h i V' V W t).1 M
  rintro (_ | n)
  · have := hV 0
    exact Finite.of_injective _ h₀
  · exact ext (h n).2.2 (hW n) (hV _)

theorem right {i : Z ⟶ Y} {V' V W} (t : IsTriple i V' V W) (hV' : All M V') (hV : All M V) : All M W := by
  obtain ⟨δ, h⟩ := longExactSequence_of_openClosedFunctorLaws subs (hrs subs) Λ
  exact fun n => ext (((h i V' V W t).1 M).2 n).2.1 (hV n) (hV' _)

theorem triple (i : Z ⟶ Y) [IsClosedImmersion i] {U : Y.Opens} (h : (U : Set Y) = (Set.range i)ᶜ) : IsTriple i U ⊤ ⊤ :=
  ⟨‹_›, h.trans (Set.compl_eq_univ_diff _), rfl⟩

theorem range (i : Z ⟶ Y) [IsClosedImmersion i] (hZ : All M (⊤ : Z.Opens)) (hY : All M (⊤ : Y.Opens)) : Off M (Set.range i) :=
  ⟨⟨_, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩, rfl, left (triple i rfl) hZ hY⟩

theorem union (i : Z ⟶ Y) [IsClosedImmersion i] {S : Set Y} :
    Off M (Set.range i) → Off M S → Off M (Set.range i ∩ S) → Off M (Set.range i ∪ S) := by
  rintro ⟨U, hU, aU⟩ ⟨V, hV, aV⟩ ⟨W, hW, aW⟩
  have t : IsTriple i U W (i ⁻¹ᵁ V) := by
    refine ⟨‹_›, ?_, TopologicalSpace.Opens.ext (Set.ext fun z => ?_)⟩
    · rw [hU, hW]
      exact Set.ext fun x => ⟨fun h => ⟨fun h' => h h'.1, h⟩, fun h => h.2⟩
    · change i z ∈ (V : Set Y) ↔ i z ∈ (W : Set Y)
      rw [hV, hW]
      exact ⟨fun h h' => h h'.2, fun h h' => h ⟨⟨z, rfl⟩, h'⟩⟩
  have t' : IsTriple i (U ⊓ V) V (i ⁻¹ᵁ V) := ⟨‹_›, by rw [TopologicalSpace.Opens.coe_inf, hU]; exact Set.inter_comm .., rfl⟩
  exact ⟨U ⊓ V, by rw [TopologicalSpace.Opens.coe_inf, hU, hV, Set.compl_union], left t' (right t aU aW) aV⟩

theorem sUnion {𝒯 : Set (Set Y)} (inf : InfClosed 𝒯) (hY : All M (⊤ : Y.Opens))
    (h : ∀ T ∈ 𝒯, ∃ (Z : Scheme.{0}) (i : Z ⟶ Y), IsClosedImmersion i ∧ All M (⊤ : Z.Opens) ∧ Set.range i = T)
    {s : Set (Set Y)} (fin : s.Finite) : s ⊆ 𝒯 → ∀ A : Set Y, (∀ T ∈ 𝒯, A ∩ T ∈ 𝒯) → Off M (A ∩ ⋃₀ s) := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact fun _ A _ => ⟨⊤, by simp, hY⟩
  | @insert T s _ _ ih =>
    intro hs A hA
    obtain ⟨hT, hs⟩ := Set.insert_subset_iff.1 hs
    obtain ⟨Z, i, hi, hZ, e⟩ := h _ (hA T hT)
    rw [Set.sUnion_insert, Set.inter_union_distrib_left, ← e]
    refine union i (range i hZ hY) (ih hs A hA) ?_
    rw [e, ← Set.inter_assoc, Set.inter_right_comm A, Set.inter_self]
    exact ih hs _ fun T' hT' => inf (hA T hT) hT'

end Finiteness

open Finiteness in
theorem fin : St_Fin := by
  rintro ℓ _ κ _ _ _ E _ ⟨Y, g, d, e, 𝒯, hg, he, rfl, finite, inf, sm, un⟩ n
  have hY : All (EtaleCohomologyTheory.Zn ℓ n) (⊤ : Y.Opens) := top.2 (cohomology_finite_of_smooth_proper hg.sp n)
  obtain ⟨U, hU, aU⟩ := sUnion inf hY (fun T hT => by
    obtain ⟨Z, i, c, hi, hZ, e⟩ := sm T hT
    exact ⟨Z, i, hi, top.2 (cohomology_finite_of_smooth_proper hZ.sp n), e⟩) finite le_rfl Set.univ fun T hT => by rwa [Set.univ_inter]
  rw [Set.univ_inter, ← un] at hU
  exact top.1 (right (triple e hU) aU hY)

end MainClauses.ArithmeticGeometry.Mixed.Dr
