import Gln.Results.AllFields.ProperCorrespondences.Modifications
import Gln.Results.AllFields.ProperMotives.EquivariantChowLemma
import Gln.Results.Clauses.Motives.Correspondences.ChowUnconditionalSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Topology ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H pull component primeTrace IsPrime IsBirational)
open Chow.Natural (pull_pull)
open Complete.ChowLemma (IsModel)
open SchemeModifications.Cover (isIso_of_le)

namespace TraceMap

theorem exists_equiv {A B T : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T] {π : A → B} (hπ : Continuous π) {j : T → A} (hj : IsOpenEmbedding j)
    (hk : IsOpenEmbedding (π ∘ j)) (hA : ∀ D : irreducibleComponents A, (D.1 ∩ Set.range j).Nonempty) (hB : ∀ C : irreducibleComponents B, (C.1 ∩ Set.range (π ∘ j)).Nonempty) :
    ∃ e : irreducibleComponents A ≃ irreducibleComponents B, ∀ D, π '' D.1 ⊆ (e D).1 ∧ ∀ t, π (j t) ∈ (e D).1 → j t ∈ D.1 := by
  choose f hf sub using fun D : irreducibleComponents A => exists_mem_irreducibleComponents_subset_of_isIrreducible _ (D.2.1.image π hπ.continuousOn)
  have irr (C : irreducibleComponents B) : _root_.IsIrreducible (j '' ((π ∘ j) ⁻¹' C.1)) := (C.2.1.preimage hk (hB C)).image j hj.continuous.continuousOn
  have key (D : irreducibleComponents A) : D.1 = closure (j '' ((π ∘ j) ⁻¹' f D)) := by
    have le : D.1 ⊆ closure (j '' ((π ∘ j) ⁻¹' f D)) := by
      refine (subset_closure_inter_of_isPreirreducible_of_isOpen D.2.1.2 hj.isOpen_range (hA D)).trans (closure_mono ?_)
      rintro _ ⟨m, t, rfl⟩
      exact ⟨t, sub D ⟨_, m, rfl⟩, rfl⟩
    exact le.antisymm (D.2.2 (irr ⟨_, hf D⟩).closure le)
  refine ⟨.ofBijective (fun D => ⟨f D, hf D⟩) ⟨fun D D' h => Subtype.ext ?_, fun C => ?_⟩, fun D => ⟨sub D, fun t m => (key D).ge (subset_closure ⟨t, m, rfl⟩)⟩⟩
  · have h' : f D = f D' := congrArg Subtype.val h
    exact (key D).trans (h' ▸ (key D').symm)
  · obtain ⟨D, hD, le⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ (irr C)
    have le' : C.1 ⊆ f ⟨D, hD⟩ := by
      refine (subset_closure_inter_of_isPreirreducible_of_isOpen C.2.1.2 hk.isOpen_range (hB C)).trans
        (closure_minimal ?_ (isClosed_of_mem_irreducibleComponents _ (hf _)))
      rintro _ ⟨m, t, rfl⟩
      exact sub _ ⟨_, le ⟨t, m, rfl⟩, rfl⟩
    exact ⟨⟨D, hD⟩, Subtype.ext (Set.Subset.antisymm (C.2.2 (hf _).1 le') le')⟩

variable {κ : Type} [Field κ] {A B C J Y Y' Z : Scheme.{0}} {d : ℕ}

theorem birational {z : Z ⟶ Sp κ} {π : Y ⟶ Z} {O U : Z.Opens} [IsIso (π ∣_ O)] (ne : (O : Set Z).Nonempty) (le : O ≤ U) (smooth : SmoothOfRelativeDimension d (U.ι ≫ z))
    (a : A ⟶ Y) (c : C ⟶ Z) [IsClosedImmersion a] [IsClosedImmersion c] (ha : ((π ⁻¹ᵁ O : Y.Opens) : Set Y) ⊆ Set.range a) (hc : (O : Set Z) ⊆ Set.range c)
    (ε : A ⟶ C) (w : ε ≫ c = a ≫ π) : IsBirational ε := by
  have := ProperModifications.isReduced le smooth
  have := isReduced_of_isOpenImmersion (π ∣_ O)
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, rfl⟩ := hc hx
  refine ⟨c ⁻¹ᵁ O, ⟨⟨y, hx⟩⟩, ProperModifications.isIso_cancel ε c O ?_ (ProperModifications.isIso_of_subset c O hc)⟩
  rw [w]
  exact ProperModifications.isIso_comp a π O (ProperModifications.isIso_of_subset a _ ha) ‹_›

open Chow.Sheets in
theorem components {z : Z ⟶ Sp κ} (hz : IsPure d z) {π : Y ⟶ Z} [Finite (irreducibleComponents Y)] (hπ : IsModification π) :
    ∃ e : irreducibleComponents Z ≃ irreducibleComponents Y, ∀ C, ∃ ε, ε ≫ component C = component (e C) ≫ π ∧ IsBirational ε := by
  obtain ⟨_, U, hU, smooth⟩ := hz
  obtain ⟨W, hW, hW', _⟩ := hπ
  have := ProperModifications.finite z
  have := ProperModifications.isOpenImmersion π W
  obtain ⟨e, he⟩ := exists_equiv π.continuous (π ⁻¹ᵁ W).ι.isOpenEmbedding ((π ⁻¹ᵁ W).ι ≫ π).isOpenEmbedding
    (fun D => meets D (hW'.mono (π ⁻¹ᵁ W).range_ι.ge)) fun C => meets C (hW.mono (ProperModifications.range_eq π W).ge)
  refine ⟨e.symm, fun C => ?_⟩
  obtain ⟨sub, back⟩ := he (e.symm C)
  rw [e.apply_symm_apply] at sub back
  generalize e.symm C = D at sub back
  have key : (component C).ker ≤ (component D ≫ π).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.map_vanishingIdeal]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono (Closeds.closure_le.2 sub)
  obtain ⟨x, hC, hx⟩ := meets C (hW.inter_of_isOpen_right hU U.2)
  have := isIso_of_le π (show W ⊓ U ⊓ complOtherComponents C ≤ W from fun _ m => m.1.1)
  exact ⟨_, IsClosedImmersion.lift_fac _ _ key, birational (O := W ⊓ U ⊓ complOtherComponents C) ⟨x, hx, mem_complOtherComponents.2 fun C' m => eq_of_mem (isDomain smooth hx.2) m hC⟩ (fun _ m => m.1.2) smooth
    (component D) (component C) (fun y m => (range_component D).ge (back ⟨y, m.1.1⟩ (mem_component_of_mem_own m.2))) (fun _ m => (range_component C).ge (mem_component_of_mem_own m.2)) _
    (IsClosedImmersion.lift_fac _ _ key)⟩

theorem isModel {c : C ⟶ Sp κ} {a : A ⟶ C} (h : IsPrime d (a ≫ c)) (h' : IsBirational a) : IsModel c a := by
  obtain ⟨W, ⟨⟨x, hx⟩⟩, iso⟩ := h'
  exact ⟨h.2.1, W, ⟨x, hx⟩, iso⟩

theorem isPrime [IsIntegral C] [IsIntegral J] {c : C ⟶ Sp κ} {a : A ⟶ C} (h : IsPrime d (a ≫ c)) (h' : IsBirational a) (ρ : J ⟶ A) (hρ : IsModel c (ρ ≫ a)) :
    IsPrime d (ρ ≫ a ≫ c) ∧ IsBirational ρ := by
  obtain ⟨-, W, ne, _⟩ := isModel h h'
  obtain ⟨proj, W', ne', _⟩ := hρ
  obtain ⟨-, -, U, dense, smooth⟩ := h
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter W.2 W'.2 ne ne'
  obtain ⟨y, rfl⟩ := ProperModifications.exists_mem a W hx.1
  have iso := ProperModifications.isIso_cancel ρ a (W ⊓ W') (isIso_of_le _ inf_le_right) (isIso_of_le _ inf_le_left)
  obtain ⟨y', hU, hy⟩ := dense.exists_mem_open (a ⁻¹ᵁ (W ⊓ W')).2 ⟨y, hx⟩
  obtain ⟨u, rfl⟩ := ProperModifications.exists_mem ρ (a ⁻¹ᵁ (W ⊓ W')) hy
  have := isIso_of_le ρ (inf_le_left : a ⁻¹ᵁ (W ⊓ W') ⊓ U ≤ _)
  rw [Category.assoc] at proj
  exact ⟨⟨‹_›, proj, ρ ⁻¹ᵁ (a ⁻¹ᵁ (W ⊓ W') ⊓ U), (ρ ⁻¹ᵁ (a ⁻¹ᵁ (W ⊓ W') ⊓ U)).2.dense ⟨u, hy, hU⟩, ProperModifications.smooth_preimage ρ inf_le_right smooth⟩, _, ⟨⟨y, hx⟩⟩, iso⟩

attribute [local irreducible] EtaleCohomologyTheory.W

variable [IsAlgClosed κ] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : κ) ≠ 0)
include hℓ

theorem prime_pull [IsIntegral C] [IsIntegral J] {c : C ⟶ Sp κ} {a : A ⟶ C} (h : IsPrime d (a ≫ c)) (h' : IsBirational a) (ρ : J ⟶ A) {p : J ⟶ C} (w : ρ ≫ a = p)
    (hp : IsModel c p) (x : H ℓ C (2 * d)) : primeTrace ℓ d (p ≫ c) (pull p _ x) = primeTrace ℓ d (a ≫ c) (pull a _ x) := by
  subst w
  obtain ⟨h₁, h₂⟩ := isPrime h h' ρ hp
  rw [← ((Chow.Leaves.prime κ ℓ hℓ d A).1 _ h).2.2.2 J ρ h₁ h₂, LinearMap.comp_apply, pull_pull, Category.assoc]

theorem prime_eq [IsIntegral C] {c : C ⟶ Sp κ} [IsSeparated c] {a : A ⟶ C} {b : B ⟶ C} (ha : IsPrime d (a ≫ c)) (ha' : IsBirational a) (hb : IsPrime d (b ≫ c))
    (hb' : IsBirational b) (x : H ℓ C (2 * d)) : primeTrace ℓ d (a ≫ c) (pull a _ x) = primeTrace ℓ d (b ≫ c) (pull b _ x) := by
  obtain ⟨J, s, _, hs, -⟩ := ((isModel ha ha').prod (isModel hb hb')).strict
  exact (prime_pull hℓ ha ha' (s ≫ pullback.fst a b) (by rw [Category.assoc, pullback.condition]) hs x).symm.trans
    (prime_pull hℓ hb hb' (s ≫ pullback.snd a b) (Category.assoc _ _ _) hs x)

theorem term_eq [IsIntegral C] {z : Z ⟶ Sp κ} [IsProper z] (c : C ⟶ Z) [IsClosedImmersion c] {π : Y ⟶ Z} {π' : Y' ⟶ Z} {a : A ⟶ Y} {b : B ⟶ Y'} {ε : A ⟶ C} {ε' : B ⟶ C}
    (w : ε ≫ c = a ≫ π) (w' : ε' ≫ c = b ≫ π') (ha : IsPrime d (a ≫ π ≫ z)) (hb : IsPrime d (b ≫ π' ≫ z)) (hε : IsBirational ε) (hε' : IsBirational ε') (x : H ℓ Z (2 * d)) :
    primeTrace ℓ d (a ≫ π ≫ z) (pull a _ (pull π _ x)) = primeTrace ℓ d (b ≫ π' ≫ z) (pull b _ (pull π' _ x)) := by
  have e : a ≫ π ≫ z = ε ≫ c ≫ z := by rw [reassoc_of% w]
  have e' : b ≫ π' ≫ z = ε' ≫ c ≫ z := by rw [reassoc_of% w']
  rw [e] at ha
  rw [e'] at hb
  rw [pull_pull a, pull_pull b, e, e', ← w, ← w', ← pull_pull ε, ← pull_pull ε']
  exact prime_eq hℓ ha hε hb hε' _

theorem trace_eq {z : Z ⟶ Sp κ} (hz : IsPure d z) {π : Y ⟶ Z} {π' : Y' ⟶ Z} (h : Chow.IsPure d (π ≫ z)) (m : IsModification π) (h' : Chow.IsPure d (π' ≫ z))
    (m' : IsModification π') : Chow.trace ℓ d (π ≫ z) ∘ₗ pull π (2 * d) = Chow.trace ℓ d (π' ≫ z) ∘ₗ pull π' (2 * d) := by
  obtain ⟨_, p, -⟩ := (Chow.st_sheets κ d Y).2 _ h
  obtain ⟨_, p', -⟩ := (Chow.st_sheets κ d Y').2 _ h'
  obtain ⟨e, he⟩ := components hz m
  obtain ⟨e', he'⟩ := components hz m'
  have := hz.1
  have := ProperModifications.finite z
  have := Fintype.ofFinite (irreducibleComponents Y)
  have := Fintype.ofFinite (irreducibleComponents Y')
  have := Fintype.ofFinite (irreducibleComponents Z)
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Chow.trace, Chow.trace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply, ← e.sum_comp, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun C _ => ?_
  obtain ⟨ε, w, hε⟩ := he C
  obtain ⟨ε', w', hε'⟩ := he' C
  have := Chow.Sheets.isIntegral C
  exact term_eq hℓ (component C) w w' (p _) (p' _) hε hε' x

end TraceMap

theorem traceMap : St_Geo → St_Trace := by
  intro geo ℓ _ d Z z hz
  obtain ⟨Y, π, var, m⟩ := geo.cover _ z d hz
  exact Classical.epsilon_spec (p := IsTrace z)
    ⟨_, fun _ _ h' m' => TraceMap.trace_eq (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) hz (Chow.Natural.isPure var) m h' m'⟩

end MainClauses.ArithmeticGeometry.ProperChow
