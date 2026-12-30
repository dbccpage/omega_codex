import Mathlib

noncomputable section

open RingHom

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace JacobianCriterion₂

open KaehlerDifferential TensorProduct

variable {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q] [Algebra R S] [Algebra S Q] [Algebra R Q]
  [IsScalarTower R S Q] {h : S}

theorem exists_derivation (transverse : ∀ 𝔭 : Ideal S, 𝔭.IsPrime → h ∈ 𝔭 → ∃ D : Derivation R S S, D h ∉ 𝔭) :
    ∃ (δ : Derivation R S S) (a : S), δ h + a * h = 1 := by
  let J : Ideal S :=
    { carrier := {x | ∃ (δ : Derivation R S S) (a : S), δ h + a * h = x}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨δ, a, rfl⟩ ⟨ε, b, rfl⟩
        exact ⟨δ + ε, a + b, by simp only [Derivation.add_apply]; ring⟩
      smul_mem' := by
        rintro c _ ⟨δ, a, rfl⟩
        exact ⟨c • δ, c * a, by simp only [Derivation.smul_apply, smul_eq_mul]; ring⟩ }
  by_contra H
  have hJ : J ≠ ⊤ := fun e => H ((Ideal.eq_top_iff_one J).mp e)
  obtain ⟨m, hm, le⟩ := J.exists_le_maximal hJ
  obtain ⟨δ, hδ⟩ := transverse m hm.isPrime (le ⟨0, 1, by simp⟩)
  exact hδ (le ⟨δ, 0, by simp⟩)

theorem exists_form (zero : algebraMap S Q h = 0) {δ : Derivation R S S} {a : S} (e : δ h + a * h = 1) :
    ∃ π : Q ⊗[S] Ω[S⁄R] →ₗ[Q] Q, π (1 ⊗ₜ D R S h) = 1 := by
  refine ⟨(AlgebraTensorModule.rid S Q Q).toLinearMap ∘ₗ δ.liftKaehlerDifferential.baseChange Q, ?_⟩
  have := congrArg (algebraMap S Q) e
  rw [map_add, map_mul, zero, mul_zero, add_zero, map_one] at this
  simp [← Algebra.algebraMap_eq_smul_one, this]

theorem cotangent_eq (ker : RingHom.ker (algebraMap S Q) = Ideal.span {h}) (hh : h ∈ RingHom.ker (algebraMap S Q))
    (x : (RingHom.ker (algebraMap S Q)).Cotangent) : ∃ a : S, x = a • Ideal.toCotangent _ ⟨h, hh⟩ := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (ker ▸ hx)
  exact ⟨a, by rw [← map_smul]; rfl⟩

theorem formallySmooth [Algebra.FormallySmooth R S] (surj : Function.Surjective (algebraMap S Q))
    (ker : RingHom.ker (algebraMap S Q) = Ideal.span {h}) (π : Q ⊗[S] Ω[S⁄R] →ₗ[Q] Q) (hπ : π (1 ⊗ₜ D R S h) = 1) :
    Algebra.FormallySmooth R Q := by
  have hh : h ∈ RingHom.ker (algebraMap S Q) := ker ▸ Ideal.mem_span_singleton_self h
  rw [Algebra.FormallySmooth.iff_split_injection (P := S) surj]
  let f := π.restrictScalars S ∘ₗ kerCotangentToTensor R S Q
  have hf (a : S) : f (a • Ideal.toCotangent _ ⟨h, hh⟩) = algebraMap S Q a := by
    rw [map_smul, Algebra.algebraMap_eq_smul_one, ← hπ]; rfl
  have bij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := cotangent_eq ker hh x
      rw [hf] at hx
      rw [← map_smul, Ideal.toCotangent_eq_zero, pow_two]
      exact Ideal.mul_mem_mul hx hh
    · intro q
      obtain ⟨a, rfl⟩ := surj q
      exact ⟨_, hf a⟩
  refine ⟨(LinearEquiv.ofBijective f bij).symm.toLinearMap ∘ₗ π.restrictScalars S, ?_⟩
  refine LinearMap.ext fun x => ?_
  exact (LinearEquiv.ofBijective f bij).symm_apply_apply x

theorem bijective_prod (surj : Function.Surjective (algebraMap S Q))
    (ker : RingHom.ker (algebraMap S Q) = Ideal.span {h}) (π : Q ⊗[S] Ω[S⁄R] →ₗ[Q] Q) (hπ : π (1 ⊗ₜ D R S h) = 1) :
    Function.Bijective ((mapBaseChange R S Q).prod π) := by
  have hh : h ∈ RingHom.ker (algebraMap S Q) := ker ▸ Ideal.mem_span_singleton_self h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : mapBaseChange R S Q x = 0 := congrArg Prod.fst hx
    have h2 : π x = 0 := congrArg Prod.snd hx
    obtain ⟨y, rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange R S Q surj x).mp h1
    obtain ⟨a, rfl⟩ := cotangent_eq ker hh y
    rw [map_smul, kerCotangentToTensor_toCotangent, ← algebraMap_smul Q a] at h2 ⊢
    rw [map_smul, hπ, smul_eq_mul, mul_one] at h2
    rw [h2, zero_smul]
  · rintro ⟨ω, q⟩
    obtain ⟨x, rfl⟩ := mapBaseChange_surjective R S Q surj ω
    have h0 : mapBaseChange R S Q (1 ⊗ₜ D R S h) = 0 := by
      rw [mapBaseChange_tmul, map_D, RingHom.mem_ker.mp hh, map_zero, smul_zero]
    refine ⟨x + (q - π x) • (1 ⊗ₜ D R S h), Prod.ext ?_ ?_⟩
    · change mapBaseChange R S Q _ = mapBaseChange R S Q x
      rw [map_add, map_smul, h0, smul_zero, add_zero]
    · change π _ = q
      rw [map_add, map_smul, hπ, smul_eq_mul, mul_one, add_sub_cancel]

theorem standardSmooth {d : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension (d + 1) R S]
    (e : Q ⊗[S] Ω[S⁄R] ≃ₗ[Q] Ω[Q⁄R] × Q) (A : Type) [CommRing A] [Algebra R A] [Algebra Q A] [IsScalarTower R Q A]
    [Algebra.FormallyEtale Q A] [Nontrivial A] [Algebra.IsStandardSmooth R A] :
    Algebra.IsStandardSmoothOfRelativeDimension d R A := by
  have : Nontrivial Q := (algebraMap Q A).domain_nontrivial
  have : Nontrivial S := (algebraMap S Q).domain_nontrivial
  have : Algebra.IsStandardSmooth R S := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (d + 1)
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  have e' : A ⊗[Q] (Q ⊗[S] Ω[S⁄R]) ≃ₗ[A] Ω[A⁄R] × A :=
    (e.baseChange Q A _ _).trans ((prodRight Q A A _ _).trans
      ((tensorKaehlerEquivOfFormallyEtale R Q A).prodCongr (AlgebraTensorModule.rid Q A A)))
  have r := e'.rank_eq
  rw [Module.rank_baseChange, Module.rank_baseChange, rank_prod',
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (d + 1), Module.rank_self,
    ← Module.finrank_eq_rank] at r
  rw [← Module.finrank_eq_rank]
  simp only [Cardinal.lift_id] at r
  norm_cast at r ⊢
  omega

end JacobianCriterion₂

theorem locally_smooth_quotient {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension (d + 1) R S] {h : S}
    (transverse : ∀ 𝔭 : Ideal S, 𝔭.IsPrime → h ∈ 𝔭 → ∃ D : Derivation R S S, D h ∉ 𝔭) :
    Locally (IsStandardSmoothOfRelativeDimension d) (algebraMap R (S ⧸ Ideal.span {h})) := by
  have : Algebra.IsStandardSmooth R S := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (d + 1)
  have surj : Function.Surjective (algebraMap S (S ⧸ Ideal.span {h})) := Ideal.Quotient.mk_surjective
  have ker : RingHom.ker (algebraMap S (S ⧸ Ideal.span {h})) = Ideal.span {h} := Ideal.mk_ker
  obtain ⟨δ, a, e⟩ := JacobianCriterion₂.exists_derivation transverse
  obtain ⟨π, hπ⟩ := JacobianCriterion₂.exists_form (Q := S ⧸ Ideal.span {h})
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self h)) e
  have : Algebra.Smooth R (S ⧸ Ideal.span {h}) :=
    ⟨JacobianCriterion₂.formallySmooth surj ker π hπ,
      Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton h)⟩
  obtain ⟨s, hs, hs'⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R (S ⧸ Ideal.span {h})
  refine ⟨{x | x ∈ s ∧ ¬ IsNilpotent x}, ?_, ?_⟩
  · by_contra H
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ H
    refine hm.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr fun x hx => ?_))
    by_cases hn : IsNilpotent x
    · obtain ⟨n, hn⟩ := hn
      exact hm.isPrime.mem_of_pow_mem n (hn ▸ m.zero_mem)
    · exact le (Ideal.subset_span ⟨hx, hn⟩)
  · rintro x ⟨hx, hn⟩
    have := hs' x hx
    have : Nontrivial (Localization.Away x) := by
      rw [← not_subsingleton_iff_nontrivial, IsLocalization.subsingleton_iff (M := Submonoid.powers x)]
      exact hn
    have : Algebra.FormallyEtale (S ⧸ Ideal.span {h}) (Localization.Away x) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers x)
    rw [← IsScalarTower.algebraMap_eq, isStandardSmoothOfRelativeDimension_algebraMap]
    exact JacobianCriterion₂.standardSmooth
      (LinearEquiv.ofBijective _ (JacobianCriterion₂.bijective_prod surj ker π hπ)) _

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
