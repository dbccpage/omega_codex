import Gln.Motives.AbelianVarieties.ClassicalResults.Schemes.AffineLemmas.EmbeddingSumsField
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Localization

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open scoped nonZeroDivisors

structure FullSystem (P : Type) {A W : Type} [CommRing P] [CommRing A] [CommRing W] [Algebra P A] [Algebra P W] {D : ℕ}
    (b : Fin D → A →ₐ[P] W) : Prop where
  sum (f : A) : ∃ p, algebraMap P W p = ∑ i, b i f
  part (I : Finset (Fin D)) : (∀ f, ∃ p, algebraMap P W p = ∑ i ∈ I, b i f) → (∀ i, i ∉ I) ∨ ∀ i, i ∈ I
  dvd (a : A) (S : Submonoid W) : (∀ i, b i a ∈ S) → ∃ p, algebraMap P W p ∈ S ∧ a ∣ algebraMap P A p

variable {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A] [Algebra P A]
  [Module.Finite P A] [FaithfulSMul P A]

theorem fullSystem_field (F E : Type) {Ω : Type} [Field F] [Field E] [Field Ω] [IsAlgClosed Ω] [Algebra P F] [IsFractionRing P F]
    [Algebra A E] [IsFractionRing A E] [Algebra P E] [Algebra F E] [IsScalarTower P A E] [IsScalarTower P F E]
    [Algebra P Ω] [Algebra F Ω] [IsScalarTower P F Ω] {D : ℕ} (b : Fin D → A →ₐ[P] Ω) (hb : Function.Injective b)
    (hD : Module.finrank P A ≤ D) : FullSystem P b := by
  classical
  have : FiniteDimensional F E := .of_isLocalization P A P⁰
  have hPΩ : Function.Injective (algebraMap P Ω) := by
    rw [IsScalarTower.algebraMap_eq P F Ω]
    exact (algebraMap F Ω).injective.comp (IsFractionRing.injective P F)
  have hinj (i) : Function.Injective (b i) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    obtain ⟨r, hr, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := P) a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
    refine hr (hPΩ ?_)
    rw [← (b i).commutes, hc, map_mul, ha, zero_mul, map_zero]
  have hex (i) : ∃ σ : E →ₐ[F] Ω, ∀ a, σ (algebraMap A E a) = b i a := by
    let τ : E →+* Ω := IsFractionRing.lift (g := (b i).toRingHom) (hinj i)
    have hτ (a) : τ (algebraMap A E a) = b i a := IsFractionRing.lift_algebraMap (g := (b i).toRingHom) (hinj i) a
    have h : τ.comp (algebraMap F E) = algebraMap F Ω := IsLocalization.ringHom_ext P⁰ (by
      ext p
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply P A E, hτ,
        AlgHom.commutes])
    exact ⟨⟨τ, fun c => RingHom.congr_fun h c⟩, hτ⟩
  choose σ hσ using hex
  have hσi : Function.Injective σ := fun i j h => hb (by ext a; rw [← hσ, ← hσ, h])
  obtain ⟨hsep, hbij⟩ := lConn_bijective σ hσi ((IsFractionRing.finrank_eq P F A E).trans_le hD)
  refine ⟨fun f => ?_, fun I hI => ?_, fun a S hS => ?_⟩
  · obtain ⟨c, hc, h⟩ := lConn_sum_integral (P := P) (F := F) (Ω := Ω) (algebraMap A E f)
      (Algebra.IsIntegral.isIntegral (R := P) f).algebraMap
    obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    refine ⟨p, ?_⟩
    rw [IsScalarTower.algebraMap_apply P F Ω, h, ← hbij.sum_comp]
    simp only [hσ]
  · have := lConn_empty_or_univ (I.map ⟨σ, hσi⟩) fun z => by
      obtain ⟨⟨a, _, r, hr, rfl⟩, h⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A P⁰) z
      obtain ⟨p, hp⟩ := hI a
      have hr0 : algebraMap P Ω r ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hr (hPΩ (h0.trans (map_zero _).symm))
      refine ⟨algebraMap P F p / algebraMap P F r, ?_⟩
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, div_eq_iff hr0, hp, Finset.sum_map,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h' : z * algebraMap A E (algebraMap P A r) = algebraMap A E a := h
      rw [← hσ, ← h', map_mul, hσ, AlgHom.commutes]
      rfl
    exact this.imp (fun h i hi => h _ (Finset.mem_map_of_mem _ hi)) fun h i => (Finset.mem_map' ⟨σ, hσi⟩).1 (h _)
  · have ha : IsIntegral P a := Algebra.IsIntegral.isIntegral a
    have hq := minpoly.isIntegrallyClosed_eq_field_fractions F E ha
    have hm : ((minpoly P a).map (algebraMap P Ω)).Monic := (minpoly.monic ha).map _
    have h0 := (IsAlgClosed.splits ((minpoly P a).map (algebraMap P Ω))).coeff_zero_eq_prod_roots_of_monic hm
    refine ⟨(-1) ^ ((minpoly P a).map (algebraMap P Ω)).natDegree * (minpoly P a).coeff 0, ?_, ?_⟩
    · rw [map_mul, ← Polynomial.coeff_map, h0, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
        one_mul]
      refine S.multiset_prod_mem _ fun r hr => ?_
      have : r ∈ (minpoly F (algebraMap A E a)).rootSet Ω := by
        rw [hq, Polynomial.mem_rootSet', Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.aeval_map_algebraMap]
        exact ⟨hm.ne_zero, by simpa [Polynomial.eval_map_algebraMap] using (Polynomial.mem_roots hm.ne_zero).1 hr⟩
      rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
      obtain ⟨ψ, rfl⟩ := this
      obtain ⟨i, rfl⟩ := hbij.2 ψ
      simpa only [hσ] using hS i
    · rw [map_mul]
      refine Dvd.dvd.mul_left ⟨-Polynomial.aeval a (minpoly P a).divX, ?_⟩ _
      have h := minpoly.aeval P a
      rw [← Polynomial.X_mul_divX_add (minpoly P a), map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
      linear_combination h

theorem fullSystem {W : Type} [CommRing W] [IsDomain W] [Algebra P W] [FaithfulSMul P W] {D : ℕ} (b : Fin D → A →ₐ[P] W)
    (hb : Function.Injective b) (hD : Module.finrank P A ≤ D) : FullSystem P b := by
  obtain ⟨Ω, _, _, ι, hι⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (ι : W →+* Ω), Function.Injective ι :=
    ⟨AlgebraicClosure (FractionRing W), inferInstance, inferInstance,
      (algebraMap (FractionRing W) _).comp (algebraMap W (FractionRing W)),
      (algebraMap (FractionRing W) _).injective.comp (IsFractionRing.injective W _)⟩
  let : Algebra P Ω := (ι.comp (algebraMap P W)).toAlgebra
  have hΩ (p) : algebraMap P Ω p = ι (algebraMap P W p) := rfl
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective P Ω).2 (hι.comp (FaithfulSMul.algebraMap_injective P W))
  let ι' : W →ₐ[P] Ω := ⟨ι, fun _ => rfl⟩
  let := FractionRing.liftAlgebra P Ω
  let := FractionRing.liftAlgebra P (FractionRing A)
  have h := fullSystem_field (FractionRing P) (FractionRing A) (fun i => ι'.comp (b i))
    (fun i j h => hb (AlgHom.ext fun a => hι (AlgHom.congr_fun h a))) hD
  have hc (i a) : ι'.comp (b i) a = ι (b i a) := rfl
  refine ⟨fun f => (h.sum f).imp fun p hp => hι ?_, fun I hI => h.part I fun f => (hI f).imp fun p hp => ?_, fun a S hS => ?_⟩
  · rw [map_sum]; exact hp
  · rw [hΩ, hp, map_sum]; rfl
  · obtain ⟨p, ⟨w, hw, hp⟩, hd⟩ := h.dvd a (S.map ι) fun i => ⟨_, hS i, rfl⟩
    exact ⟨p, hι hp ▸ hw, hd⟩

end AbelianMotives.ClassicalResults₂.Cv
