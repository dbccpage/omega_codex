import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Rational

set_option synthInstance.maxHeartbeats 200000

namespace FontaineMazurTheory.Automorphy.Serre

open Character Character.Euler Traces.Galois Local.Parameters

namespace Tate

open DeRham.Kummer (CoefficientsIn)

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)}

variable (F) in
theorem exists_cosets (e : Ω →+* PadicAlgCl ℓ) : ∃ x : (F →+* PadicAlgCl ℓ) → Gal(Ω/ℚ),
    ∀ φ (g : Gal(Ω/ℚ)), (x φ)⁻¹ * g ∈ (inclusion Ω F).range ↔ (e.comp g.toRingHom).comp (algebraMap F Ω) = φ := by
  have : Algebra.IsAlgebraic F Ω := .tower_top (K := ℚ) F
  have lift (φ : F →+* PadicAlgCl ℓ) : ∃ x : Gal(Ω/ℚ), ∀ a, e (x (algebraMap F Ω a)) = φ a := by
    let := φ.toAlgebra
    have f : Ω →ₐ[F] PadicAlgCl ℓ := IsAlgClosed.lift
    obtain ⟨x, eq⟩ := DeRham.Kummer.exists_eq_comp e f.toRingHom
    exact ⟨x, fun a => (RingHom.congr_fun eq (algebraMap F Ω a)).symm.trans (f.commutes a)⟩
  choose x eq using lift
  refine ⟨x, fun φ g => ?_⟩
  rw [mem_range_inclusion_iff, RingHom.ext_iff]
  exact forall_congr' fun a => eq φ a ▸ (x φ).symm_apply_eq.trans e.injective.eq_iff.symm

theorem extendedTrace_mem (h : CoefficientsIn (ℓ := ℓ) ⊤ ρ) (a b : Gal(Ω/ℚ)) : (fun g => extendedTrace ρ (a * g * b)) ∈ Local.Periods.deRhamAlgClosure ℓ Ω := fun l => by
  have extend (i : Fin r) : ∃ f : Gal(Ω/ℚ) → ℚ_[ℓ], (∀ σ, f (inclusion Ω F σ) = l ((ρ σ).val i i)) ∧ ∀ x ∉ (inclusion Ω F).range, f x = 0 :=
    ⟨Function.extend (inclusion Ω F) (fun σ => l ((ρ σ).val i i)) 0, (isOpenEmbedding_inclusion Ω F).injective.extend_apply _ _,
      fun _ no => Function.extend_apply' _ _ _ no⟩
  choose f inside outside using extend
  have eq x : l (extendedTrace ρ x) = ∑ i, f i x := by
    rcases em (x ∈ (inclusion Ω F).range) with ⟨σ, rfl⟩ | no
    · simp only [extendedTrace_inclusion, inside, Matrix.trace, map_sum, Matrix.diag]
    · simp [extendedTrace_of_notMem ρ x no, outside _ x no]
  have := Subalgebra.sum_mem _ (t := .univ) fun i _ => DeRham.Kummer.conj_mem_deRham
    (h.extend_mem le_top (l ∘ₗ .proj i) (Pi.single i 1) (f := f i) (fun σ => (inside i σ).trans (by simp)) (outside i) (a * b)) a⁻¹
  simpa only [Finset.sum_fn, eq, mul_assoc, inv_inv, inv_mul_cancel_left] using this

end Tate

open Tate in

theorem exists_totalWeights [Inputs.EllipticCurves] {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]
    [Algebra F Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔}
    {σ : PadicAlgCl ℓ →+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮)
    (e : Ω ≃ₐ[F] AlgebraicClosure F) (cont : Continuous ρ) (deRham : IsDeRham ρ)
    (ar : IsArithmetic bad (inclusion Ω F).range w (extendedTrace (ρ.comp e.autCongr.toMonoidHom)))
    (belongs : Belongs σ 𝒮 w (ind (inclusion Ω F).range (extendedTrace (ρ.comp e.autCongr.toMonoidHom))) P) :
    ∃ h, HasTotalWeights ρ h ∧ P.angles = h.map fun a : ℕ => (2 * a - w : ℤ) := by
  have j : Ω →+* PadicAlgCl ℓ := (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl ℓ).toRingHom
  obtain ⟨x, cosets⟩ := exists_cosets F j
  have induced := IsTransversal.ind_eq (x := x) ⟨le_top, fun _ => trivial, fun g _ => by simpa only [cosets] using existsUnique_eq'⟩ ar.isTrace.conj
  have coefficients : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp e.autCongr.toMonoidHom) := fun f φ v =>
    (deRham.coefficientsIn (f.comp e.symm.toRingHom) φ v).imp fun _ h =>
      ⟨h.1, fun g s comm => h.2 g (e.autCongr s) fun y => (congrArg f (e.symm_apply_apply _)).trans (comm (e.symm y))⟩
  obtain ⟨h, weights, angles⟩ := exists_weights sys j ar.induce (fun γ => by
    simpa only [induced, Finset.sum_fn, mul_assoc] using
      Submodule.sum_mem _ (t := .univ) fun φ _ => extendedTrace_mem coefficients ((x φ)⁻¹ * γ) (x φ)) belongs
  choose k trace splits using exists_hasWeightsAt deRham e
  have total : h.map Nat.cast = ∑ φ, k (j.comp (x φ).toRingHom) := weights.unique <| by
    simpa only [Finset.sum_fn, ← induced] using HasWeightsAt.sum fun φ => hasWeightsAt_comp.1 (trace (j.comp (x φ).toRingHom))
  have label (f : Ω →+* PadicAlgCl ℓ) : k f = k (j.comp (x (f.comp (algebraMap F Ω))).toRingHom) := by
    obtain ⟨b, rfl⟩ := DeRham.Kummer.exists_eq_comp j f
    have mem := (cosets _ b).2 rfl
    generalize x _ = c at mem
    refine (hasWeightsAt_comp.1 (trace _)).unique ?_
    convert hasWeightsAt_comp.1 (trace (j.comp c.toRingHom)) using 2 with g
    exact (congrArg _ (by group)).trans (ar.isTrace.conj _ mem _)
  have nonneg f a (mem : a ∈ k f) : 0 ≤ a := by
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 (total ▸ Multiset.mem_sum.2 ⟨f.comp (algebraMap F Ω), Finset.mem_univ _, label f ▸ mem⟩ : a ∈ h.map Nat.cast)
    exact n.cast_nonneg
  refine ⟨h, ⟨fun φ => (k (j.comp (x φ).toRingHom)).map Int.toNat, fun f => ?_, ?_⟩, angles⟩
  · have := splits (f.comp e.toRingHom) (nonneg _)
    rwa [label, show (f.comp e.toRingHom).comp e.symm.toRingHom = f from RingHom.ext fun y => congrArg f (e.apply_symm_apply y),
      show (f.comp e.toRingHom).comp (algebraMap F Ω) = f.comp (algebraMap F _) from RingHom.ext fun a => congrArg f (e.commutes a)] at this
  · exact .trans (by simp) ((congrArg _ total).trans (map_sum (Multiset.mapAddMonoidHom Int.toNat) _ _))

end FontaineMazurTheory.Automorphy.Serre
