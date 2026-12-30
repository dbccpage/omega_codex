import Gln.Results.AllFields.SenTheory.SenTheorem
import Gln.Reciprocity.FontaineMazur.WeightZeroFiniteImage
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition
import Gln.Reciprocity.FontaineMazur.Comparison.Ramification.Examples
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Applications
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Main

set_option autoImplicit false

open NumberField Matrix Filter Topology PadicHodge IntermediateField

noncomputable section
namespace SectionsAndComplements.Close.SenTheory
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Ring FontaineMazurTheory.Checks.DeRhamExamples FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Character.Adic

variable {F : Type} [Field F] [NumberField F] {ℓ n : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}
  {e : AlgebraicClosure F →+* PadicAlgCl ℓ}

variable (F) in
theorem isGalois : IsGalois ℚ (AlgebraicClosure F) :=
  have : IsAlgClosure ℚ (AlgebraicClosure F) := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F _⟩
  {}

theorem degree_zero {g : Γ ℓ} (h : ∀ a : 𝓞 (AlgebraicClosure F), ‖g (e a) - e a‖ < 1) : Ring.HasDegree g 0 0 := fun x le => by
  rw [pow_zero, pow_one, pow_one]
  obtain ⟨_, int, near⟩ := dense_isIntegral_rat.exists_dist_lt x one_pos
  obtain ⟨y, rfl⟩ := AtEll.exists_preimage e int
  rw [dist_eq_norm] at near
  have hy : ‖e y‖ ≤ 1 := sub_sub_cancel x (e y) ▸ (Unramified.norm_sub_max _ _).trans (max_le le near.le)
  obtain ⟨a, b, out, eq⟩ : ∃ a b : 𝓞 (AlgebraicClosure F), ¬ ‖e b‖ < 1 ∧ y * b = a := by
    have := isGalois F
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) y)
    have := NumberField.of_module_finite ℚ ℚ⟮y⟯
    obtain ⟨a, b, out, eq⟩ := exists_fraction (j := e.comp (algebraMap ℚ⟮y⟯ _)) (z := AdjoinSimple.gen ℚ y) hy
    exact ⟨algebraMap _ _ a, algebraMap _ _ b, out, congrArg Subtype.val eq⟩
  have small : ‖g (e y) - e y‖ < 1 := by
    have k : (g (e y) - e y) * g (e b) = g (e a) - e a - e y * (g (e b) - e b) := by
      rw [← eq, map_mul, map_mul]; ring
    refine (le_mul_of_one_le_right (norm_nonneg _) ((not_lt.1 out).trans_eq (norm_gal g _).symm)).trans_lt ?_
    rw [← norm_mul, k]
    refine (Unramified.norm_sub_max _ _).trans_lt (max_lt (h a) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans_lt (h b)
  rw [show g x - x = g (x - e y) - (x - e y) - (e y - g (e y)) by rw [map_sub]; ring]
  exact (Unramified.norm_sub_max _ _).trans_lt (max_lt ((Unramified.norm_sub_max _ _).trans_lt (max_lt (by rwa [norm_gal]) near)) (by rwa [norm_sub_rev]))

theorem finiteInertia_iff (ex : ∀ e, ∃ K r, IsLocal ρ e K r) :
    FiniteInertia ρ ↔ ∀ e K r, IsLocal ρ e K r → (r '' {g | g ∈ K.fixingSubgroup ∧ Ring.HasDegree g 0 0}).Finite := by
  have := isGalois F
  refine ⟨fun fin e K r h => ?_, fun fin 𝔓 max mem => ?_⟩
  · obtain rfl : K = localField e := h.1
    obtain ⟨I, max, mem, iff⟩ := AtEll.exists_ideal e
    refine (fin I max mem).subset ?_
    rintro _ ⟨g, ⟨m, d⟩, rfl⟩
    obtain ⟨s, hs⟩ := (exists_restriction_iff e g).2 m
    refine ⟨s, fun x => (iff _).2 ?_, (h.2 g s hs).symm⟩
    have := d _ (norm_integer_le e x)
    rw [pow_zero, pow_one, pow_one, ← hs, ← map_sub] at this
    exact this
  · let P : PrimeAbove (AlgebraicClosure F) ⟨ℓ, Fact.out⟩ := ⟨𝔓, max, mem⟩
    obtain ⟨E⟩ := AtEll.nonempty_embedding (ℓ := ℓ) P rfl
    obtain ⟨K, r, h⟩ := ex E.e
    refine (fin _ K r h).subset ?_
    obtain rfl : K = localField E.e := h.1
    rintro _ ⟨s, i, rfl⟩
    obtain ⟨g, hg⟩ := E.exists_restrict_eq ⟨s.restrictScalars ℚ, P.mem_group_iff.2 fun x =>
      show s⁻¹ • x ∈ 𝔓 ↔ x ∈ 𝔓 by rw [← Submodule.sub_mem_iff_left 𝔓 (y := s⁻¹ • x - x) (inv_mem i x), sub_sub_cancel]⟩
    have hs (x) : E.e (s x) = g (E.e x) := (congrArg E.e (DFunLike.congr_fun hg x)).symm.trans (Periods.restrict_apply ..)
    refine ⟨g, ⟨(exists_restriction_iff _ g).1 ⟨s, hs⟩, degree_zero (e := E.e) fun a => ?_⟩, h.2 g s hs⟩
    have := (E.mem_iff _).1 (i a)
    rw [← hs, ← map_sub]
    exact this

theorem finitelyRamified (h : ∀ᶠ g in 𝓝 1, ρ g = 1) : FinitelyRamified ρ := by
  obtain ⟨E, _, _, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).1 h
  have : IsGalois F E := {}
  have e := (AlgEquiv.restrictNormalHom E).liftOfRightInverse_comp _
    (Function.rightInverse_surjInv (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))) ⟨ρ, E.restrictNormalHom_ker.le.trans sub⟩
  exact (FontaineMazurTheory.Checks.ArtinExamples.artin E _ ρ e.symm).2.1

omit [NumberField F] in
theorem semisimple [CharZero F] (h : ∀ᶠ g in 𝓝 1, ρ g = 1) : IsSemisimple ρ := fun W st => by
  have : Finite (_ ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ (ρ.ker.isOpen_of_mem_nhds h)
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨W', c⟩ := W.exists_isCompl
  refine System.Clifford.maschke (System.Induce.act ρ) ρ.ker st (fun g m v z => ?_) c
  show (ρ g).val *ᵥ v ∈ W'
  rwa [MonoidHom.mem_ker.1 m, Units.val_one, one_mulVec]

theorem three {a b c : Prop} (h : [a, b, c].TFAE) : (a ↔ b) ∧ (b ↔ c) := ⟨h.out 1 2, h.out 2 3⟩

theorem four {a b c d : Prop} (h : [a, b, c, d].TFAE) : (a ↔ b) ∧ (b ↔ c) ∧ (c ↔ d) := ⟨h.out 1 2, h.out 2 3, h.out 3 4⟩

theorem everyField : SenTheory.EveryField := fun F _ _ ℓ _ n ρ c => by
  obtain ⟨ne, ex, rep, dR, -, wt⟩ := fieldsAgree.1 F ℓ n ρ c
  have loc (e K r) (h : IsLocal ρ e K r) := three (localSen ℓ n K r (rep e K r h))
  have T : [FiniteInertia ρ, ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0),
      ∀ e K r, IsLocal ρ e K r → ∀ τ, PadicHodge.HasHT K.fixingSubgroup r τ (Multiset.replicate n 0),
      FontaineMazurTheory.IsDeRham ρ ∧ ∀ e K r, IsLocal ρ e K r → ∀ a, gradedPieceDim (deRhamEmbeddingPart K r 1) a = (Multiset.replicate n 0).count a].TFAE := by
    tfae_have 1 ↔ 3 := (finiteInertia_iff ex).trans (forall₄_congr fun e K r h => (loc e K r h).1)
    tfae_have 2 → 3 := fun w e K r h τ => by
      obtain ⟨K', r', h'⟩ := ex ((τ : PadicAlgCl ℓ →+* PadicAlgCl ℓ).comp e)
      obtain ⟨a, eq, k⟩ := (RingField.signed_iff h'.2).1 (w _)
      have l := isRepL (rep e K r h)
      refine eq ▸ (W.HasWeightEigenbasis₂.res (X := 1) (s := τ⁻¹) (δ := τ) l.1 (fun g m => ?_) (by rwa [mul_inv_cancel])).has l
      obtain rfl : K = localField e := h.1
      obtain ⟨s, hs⟩ := (exists_restriction_iff e g).2 m
      rw [h.2 g s hs, h'.2 _ s fun x => by simp [hs], inv_one, mul_one, one_mul]
    tfae_have 3 → 4 := fun w =>
      have k (e K r) (h : IsLocal ρ e K r) := (loc e K r h).2.1 (w e K r h)
      ⟨dR.2 fun e K r h => (k e K r h).1, fun e K r h => (k e K r h).2 1⟩
    tfae_have 4 → 2 := fun ⟨d, w⟩ e =>
      have ⟨K, r, h⟩ := ex e
      ((wt e K r h (dR.1 d e K r h)).1 _).2 (w e K r h)
    tfae_finish
  have T' : FiniteInertia ρ ↔ ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0) := (four T).1
  have : T1Space (PadicAlgCl ℓ) := T2Space.t1Space
  exact ⟨ne, ex, T, ⟨fun fin => ⟨finitelyRamified (Formal.near_adic c fin), T'.1 fun _ _ _ => fin.subset (Set.image_subset_range ..)⟩,
    fun h => FontaineMazurTheory.weightZeroImpliesFiniteImage F ℓ n ρ c h.1 (T'.2 h.2)⟩, fun fin => semisimple (Formal.near_adic c fin)⟩

theorem sums : ContinuousRepresentationEquivalences := fun k _ ℓ n _ => by
  obtain ⟨-, X, -, -, -, -, -, -, -, -, -, adic, iso⟩ := Formal.result
  refine ⟨Formal.nonempty_move k, iso ℓ, ⟨(IsAlgClosed.lift (R := ℚ) (S := CharactersWithLocalConditions.Qb) (M := PadicAlgCl ℓ)).toRingHom⟩, fun i σ τ c => ?_⟩
  obtain ⟨-, -, T, iff, ss⟩ := SenTheory.everyField k ℓ n τ c
  have sum (fin : (Set.range τ).Finite) : ∃ A, FunctorialOperations.Corresponds i σ τ A :=
    have w := iff.1 fin
    have d := (four T).2.2.1 ((four T).2.1.1 w.2)
    ((X k i ℓ σ).2 n τ ⟨c, w.1, d.1⟩ (ss fin)).1.exists
  have old (A h) := four ((adic k i ℓ n σ A).2 τ h)
  tfae_have 1 → 2 := fun ⟨A, h, t⟩ =>
    have ⟨ρ, e⟩ := (old A h).1.1 t
    ⟨ρ, A, e⟩
  tfae_have 2 → 3 := fun ⟨ρ, A, e, h⟩ =>
    (old A (by rw [e]; exact ((adic k i ℓ n σ A).1 ρ h.continuous).1 h)).2.1.1 ⟨ρ, e, h⟩
  tfae_have 3 → 1 := fun fin =>
    have ⟨A, h⟩ := sum fin
    ⟨A, h, (old A h).1.2 ((old A h).2.1.2 fin)⟩
  tfae_have 3 → 4 := fun fin =>
    have ⟨A, h⟩ := sum fin
    ⟨(iff.1 fin).1, (old A h).2.2.1 fin⟩
  tfae_have 4 → 3 := fun ⟨ram, w⟩ => iff.2 ⟨ram, fun e => by
    obtain ⟨x, a, eq, near⟩ := w (e.comp (i : CharactersWithLocalConditions.Qb →+* AlgebraicClosure k))
    exact ⟨x, a, eq, near.mono fun g ⟨s, hs, h⟩ => ⟨i.autCongr s, fun y => (hs (i.symm y)).trans (congrArg (fun z => g (e z)) (i.apply_symm_apply y)), h⟩⟩⟩
  tfae_finish

theorem result : Result := ⟨localSen, SenTheory.everyField, sums⟩

end SectionsAndComplements.Close.SenTheory
