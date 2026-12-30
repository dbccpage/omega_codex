import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre
open scoped TensorProduct

section Algebra
variable {R : Type} [CommRing R]

theorem exists_etale_baseChange {P D : Type} [CommRing P] [CommRing D] (e : P →+* R) (he : Function.Surjective e) (j : P →+* D)
    (hj : j.Etale) : ∃ (F : Type) (_ : CommRing F) (_ : Algebra R F) (ρ : D →+* F), Algebra.Etale R F ∧ Function.Surjective ρ ∧
      ρ.comp j = (algebraMap R F).comp e ∧ ∀ (K : Type) [CommRing K] (φ : R →+* K) (β : D →+* K), β.comp j = φ.comp e →
        ∃ ψ : F →+* K, ψ.comp ρ = β := by
  let := e.toAlgebra
  let := j.toAlgebra
  have : Algebra.Etale P D := hj
  refine ⟨R ⊗[P] D, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight (R := P) (A := R) (B := D)).toRingHom,
    inferInstance, Algebra.TensorProduct.includeRight_surjective _ he, ?_, fun K _ φ β h => ?_⟩
  · ext x
    exact (Algebra.TensorProduct.includeRight (R := P) (A := R) (B := D)).commutes x
  · let := (φ.comp e).toAlgebra
    refine ⟨(Algebra.TensorProduct.lift (R := P) (S := P) { φ with commutes' := fun _ => rfl }
      { β with commutes' := fun x => RingHom.congr_fun h x } fun _ _ => .all _ _).toRingHom, ?_⟩
    ext x
    simp

theorem exists_fibre {B κ : Type} [CommRing B] [Algebra R B] (t : κ → B) (h : B) (hf : (aeval (R := R) t).toRingHom.Finite)
    (hh : h - 1 ∈ Ideal.span (Set.range t))
    (he : (aeval (R := R) fun k => algebraMap B (Localization.Away h) (t k)).toRingHom.Etale) :
    ∃ (F : Type) (_ : CommRing F) (_ : Algebra R F) (π : B →+* F), Module.Finite R F ∧ Algebra.Etale R F ∧
      Function.Surjective π ∧ π.comp (algebraMap R B) = algebraMap R F ∧ (∀ k, π (t k) = 0) ∧
      ∀ (K : Type) [CommRing K] (α : B →+* K), (∀ k, α (t k) = 0) → ∃ ψ : F →+* K, ψ.comp π = α := by
  obtain ⟨F, _, _, ρ, h1, h2, h3, h4⟩ := exists_etale_baseChange (constantCoeff (σ := κ) (R := R))
    (fun r => ⟨C r, constantCoeff_C _ _⟩) _ he
  have hone : ∀ (K : Type) [CommRing K] (α : B →+* K), (∀ k, α (t k) = 0) → α h = 1 := fun K _ α hα => by
    have hle : Ideal.span (Set.range t) ≤ RingHom.ker α := Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hα k)
    have := hle hh
    rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  let π := ρ.comp (algebraMap B (Localization.Away h))
  have ht : ∀ k, π (t k) = 0 := fun k => by simpa [π] using RingHom.congr_fun h3 (X k)
  have hc : π.comp (algebraMap R B) = algebraMap R F := by
    ext r
    have := RingHom.congr_fun h3 (C r)
    simp only [RingHom.comp_apply, constantCoeff_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C] at this
    rw [← this, IsScalarTower.algebraMap_apply R B (Localization.Away h)]
    rfl
  have hs : Function.Surjective π := fun x => by
    obtain ⟨z, rfl⟩ := h2 x
    obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj h z
    have := congrArg ρ hb
    rw [map_mul, map_pow, show ρ (algebraMap B _ h) = 1 from hone F π ht, one_pow, mul_one] at this
    exact ⟨b, this.symm⟩
  refine ⟨F, inferInstance, inferInstance, π, ?_, h1, hs, hc, ht, fun K _ α hα => ?_⟩
  · have e : π.comp (aeval (R := R) t).toRingHom = (algebraMap R F).comp constantCoeff := by
      refine ringHom_ext (fun r => ?_) fun k => ?_
      · simpa using RingHom.congr_fun hc r
      · simpa using ht k
    exact RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite (e ▸ (RingHom.Finite.of_surjective π hs).comp hf))
  · have hu : IsUnit (α h) := by rw [hone K α hα]; exact isUnit_one
    obtain ⟨ψ, hψ⟩ := h4 K (α.comp (algebraMap R B)) (IsLocalization.Away.lift h hu) (by
      refine ringHom_ext (fun r => ?_) fun k => ?_
      · simp only [RingHom.comp_apply, constantCoeff_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [IsScalarTower.algebraMap_apply R B (Localization.Away h), IsLocalization.Away.lift_eq]
      · simpa using hα k)
    exact ⟨ψ, by rw [← RingHom.comp_assoc, hψ, IsLocalization.Away.lift_comp]⟩

theorem card_algHom_eq_rankAtStalk (F K : Type) [CommRing F] [Algebra R F] [Module.Finite R F] [Algebra.Etale R F] [Field K]
    [IsAlgClosed K] [Algebra R K] :
    Nat.card (F →ₐ[R] K) = Module.rankAtStalk F ((⊥ : PrimeSpectrum K).comap (algebraMap R K)) := by
  have : IsArtinianRing (K ⊗[R] F) := isArtinian_of_tower K inferInstance
  have := Fintype.ofFinite (PrimeSpectrum (K ⊗[R] F))
  rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free,
    (Algebra.FormallyEtale.equivPiOfIsSepClosed K (K ⊗[R] F)).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_congr ((AlgHom.liftEquiv R K F K).trans (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum K (K ⊗[R] F))),
    Nat.card_eq_fintype_card]
  rfl

theorem card_near (F K : Type) [CommRing F] [Algebra R F] [Module.Finite R F] [Algebra.Etale R F] [Field K]
    [IsAlgClosed K] (φ₀ : R →+* K) : ∃ (f : R) (d : ℕ), φ₀ f ≠ 0 ∧ ∀ φ : R →+* K, φ f ≠ 0 →
      Nat.card {ψ : F →+* K // ψ.comp (algebraMap R F) = φ} = d := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R F
  have ho := (Module.isLocallyConstant_rankAtStalk (R := R) (M := F)).isOpen_fiber
    (Module.rankAtStalk F ((⊥ : PrimeSpectrum K).comap φ₀))
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := (⊥ : PrimeSpectrum K).comap φ₀) (by exact rfl) ho
  refine ⟨f, _, h1, fun φ hφ => Eq.trans ?_ (h2 (a := (⊥ : PrimeSpectrum K).comap φ) hφ)⟩
  let := φ.toAlgebra
  refine Eq.trans (Nat.card_congr ?_) (card_algHom_eq_rankAtStalk F K)
  exact ⟨fun ψ => { ψ.1 with commutes' := fun r => RingHom.congr_fun ψ.2 r }, fun ψ => ⟨ψ.toRingHom, ψ.comp_algebraMap⟩,
    fun _ => rfl, fun _ => rfl⟩

end Algebra

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem pencilCount_of (hM : M.IsModel g) (hB : RepBasic M) (hF : PencilFinite M g) (hE : PencilEtale M g) :
    PencilCount M g := by
  intro s φ₀
  have hu : IsUnit ((1 : ℕ) : R) := by simp
  obtain ⟨B⟩ := hB.nonempty (RingHom.id R) s.τ s.υ 1 hu
  obtain ⟨-, h, hh, he⟩ := (hE _ _ _ s.pencil.symm R (RingHom.id R) 1 hu).2 B
  obtain ⟨F, _, _, π, _, _, hs, hc, ht, hl⟩ := exists_fibre _ h ((hF _ _ _ s.pencil.symm R (RingHom.id R) 1 hu).2 B).2 hh he
  obtain ⟨f, d, hf, hd⟩ := card_near F Qbar φ₀
  refine ⟨f, d, hf, fun φ hφ => Eq.trans (Nat.card_eq_of_bijective ?_ ?_).symm (hd φ hφ)⟩
  · refine fun ψ => ⟨ψ.1.comp π ∘ B.p, ?_⟩
    have hb : (ψ.1.comp π).comp ((algebraMap R B.B).comp (RingHom.id R)) = φ := by
      rw [RingHom.comp_id, RingHom.comp_assoc, hc, ψ.2]
    refine ⟨(hM.has_on B.fits.1).2.map hb, by rw [← map_lin hb, B.fits.2.1, map_one], ?_,
      fun k => by rw [← map_lin hb, B.fits.2.2 k, map_zero]⟩
    rw [← map_lin hb]
    exact (congrArg ψ.1 (ht ())).trans (map_zero _)
  · refine ⟨fun ψ ψ' e => Subtype.ext (RingHom.ext fun x => ?_), fun p => ?_⟩
    · obtain ⟨b, rfl⟩ := hs x
      obtain ⟨c, rfl⟩ := (hB.one B).1 b
      have e' : ψ.1.comp π ∘ B.p = ψ'.1.comp π ∘ B.p := congrArg Subtype.val e
      refine (eval₂_comp_left (ψ.1.comp π) (algebraMap R B.B) B.p c).trans
        (Eq.trans ?_ (eval₂_comp_left (ψ'.1.comp π) (algebraMap R B.B) B.p c).symm)
      rw [e', RingHom.comp_assoc, RingHom.comp_assoc, hc, ψ.2, ψ'.2]
    · obtain ⟨p, h1, h2, h3, h4⟩ := p
      obtain ⟨P, hP⟩ := hM.exists_fits h1 h2 h4
      rw [← one_nsmul P] at hP
      obtain ⟨α, ⟨a1, a2⟩, -⟩ := B.univ Qbar φ φ P p φ.comp_id hP
      obtain ⟨ψ, rfl⟩ := hl Qbar α fun _ => (hM.rep_fn B a2 hP.1 h2 s.σ).trans h3
      exact ⟨⟨ψ, by rw [← hc, ← RingHom.comp_assoc, a1]⟩, Subtype.ext (hM.rep_p B a2 hP.1 h2)⟩

end AbelianMotives.ClassicalResults₂.Cv
