import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.Descent
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.SignedWeights
import Gln.Reciprocity.FontaineMazur.Local.Parameters.TateTwist

set_option synthInstance.maxHeartbeats 200000

open NumberField IsDedekindDomain Matrix Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Weights

open Character Character.Euler Traces.Galois Local.Parameters Checks.DeRhamExamples

variable {F : Type} [Field F] [NumberField F] {ℓ r m w : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {E : Type} [Field E] [NumberField E] {j : E →+* PadicAlgCl ℓ} {S : Finset (HeightOneSpectrum (𝓞 F))} {P : HeightOneSpectrum (𝓞 F) → Polynomial E}

local notation "𝕜" => PadicAlgCl ℓ

theorem pure_of_twist (h : Checks.TateTwistExamples.Hypotheses j w (twist ρ (-m)) S P) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        ∀ α ∈ (ρ σ⁻¹).val.charpoly.roots, ∀ ι : 𝕜 →+* ℂ, ‖ι α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((w - 2 * m : ℤ) : ℝ) / 2) := by
  obtain ⟨-, good, -, pure⟩ := h
  filter_upwards [S.eventually_cofinite_notMem, eventually_notMem ℓ F] with 𝔭 out away 𝔓 max lies σ frob α root ι
  have ne : Ideal.absNorm 𝔭.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot
  have size := pure 𝔭 out (ι.comp j) (ι ((Ideal.absNorm 𝔭.asIdeal : 𝕜) ^ m * α)) <| by
    rw [← Polynomial.map_map, ← (good 𝔭 out 𝔓 max lies).2 σ frob, Polynomial.mem_roots ((charpoly_monic _).map ι).ne_zero,
      twist_frob away ((Checks.TateTwistExamples.frob_iff 𝔭 𝔓 σ).1 frob)]
    exact (mem_spectrum_iff_isRoot_charpoly.1 ((spectrum.smul_mem_smul_iff (r := .mk0 _ (pow_ne_zero m (Nat.cast_ne_zero (R := 𝕜).2 ne)))).2
      (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots root)))).map
  rw [show ((w - 2 * m : ℤ) : ℝ) / 2 = w / 2 - m by push_cast; ring, Real.rpow_sub_natCast (Nat.cast_ne_zero.2 ne), ← size]
  simp [ne]

variable (ρ) in
structure Descends (w : ℤ) (h : (F →+* 𝕜) → Multiset ℤ) : Prop where
  weights : ∀ e, HasSignedWeights ρ e (h (e.comp (algebraMap F _)))
  same : ∀ e e' : F →+* 𝕜, (∀ x ∈ realOrCMPart F, e' x = e x) → h e' = h e
  symmetric : ∀ (e e' : F →+* 𝕜) (ι : 𝕜 →+* ℂ), (∀ x ∈ realOrCMPart F, ι (e' x) = conj (ι (e x))) → h e' = (h e).map (w - ·)

variable [Inputs.EllipticCurves] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)}

theorem exists_descends (sys : ∀ σ : 𝕜 →+* ℂ, IsComplete σ 𝒮) (h : Checks.TateTwistExamples.Hypotheses j w ρ S P) (deRham : IsDeRham ρ) :
    ∃ h, Descends ρ w h := by
  obtain ⟨cont, good, integral, pure⟩ := h
  obtain ⟨_⟩ : Nonempty (Algebra F Ω) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Ω).toAlgebra⟩
  have : Algebra.IsAlgebraic F Ω := .tower_top (K := ℚ) F
  have : IsAlgClosure F Ω := ⟨‹_›, ‹_›⟩
  have i : Ω ≃ₐ[F] AlgebraicClosure F := IsAlgClosure.equiv ..
  choose W trace signed using exists_signedWeights deRham i
  have coefficients : Automorphy.CMFields.HasDeRhamCoefficients (ρ.comp i.autCongr.toMonoidHom) := fun f φ v =>
    (deRham.coefficientsIn (f.comp i.symm.toRingHom) φ v).imp fun _ h =>
      ⟨h.1, fun g s comm => h.2 g (i.autCongr s) fun y => (congrArg f (i.symm_apply_apply _)).trans (comm (i.symm y))⟩
  have geometric : IsGeometricTrace (inclusion Ω F).range w (extendedTrace (ρ.comp i.autCongr.toMonoidHom)) W :=
    ⟨⟨_, (HasPolynomials.comp good i).isArithmetic (cont.comp (Euler.continuous_autCongr i)) integral (by simpa only [absNorm_rpow] using pure)⟩,
      Automorphy.CMFields.hasDeRhamTranslates coefficients, trace⟩
  have extension (e : F →+* 𝕜) : ∃ f : Ω →+* 𝕜, ∀ x, f (algebraMap F Ω x) = e x :=
    let _ := e.toAlgebra
    ⟨(IsAlgClosed.lift : Ω →ₐ[F] 𝕜).toRingHom, IsAlgClosed.lift.commutes⟩
  choose f lifts using extension
  refine ⟨fun e => W (f e), fun e => ?_, fun e e' same => geometric.descends sys (by simpa only [lifts] using same), fun e e' ι same => ?_⟩
  · have := signed (e.comp i.toRingHom)
    rwa [show (e.comp i.toRingHom).comp i.symm.toRingHom = e from RingHom.ext fun y => congrArg e (i.apply_symm_apply y),
      geometric.descends sys (e := f (e.comp (algebraMap F _))) (e' := e.comp i.toRingHom) fun x _ => by simp [lifts]] at this
  · obtain ⟨c, hc⟩ := exists_isConj_at (ι.comp (f e))
    refine (geometric.descends sys fun x mem => ι.injective ?_).trans (geometric.symmetric sys hc (f e))
    rw [lifts, same x mem, ← lifts e]
    exact (hc.eq _).symm

theorem descend_of_isComplete (sys : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ), IsComplete σ 𝒮) : HodgeTateWeightsDescend := by
  intro F _ _ ℓ _ r ρ cont _ irr ramified deRham
  obtain ⟨E, _, _, j, m, w, S, P, arithmetic⟩ :=
    (Checks.DeRhamExamples.conclusion_iff cont ramified).1 (geometricRepresentationsAreArithmetic F ℓ r ρ cont irr ramified deRham)
  obtain ⟨h, weights, same, symmetric⟩ := exists_descends (sys ℓ) arithmetic (isDeRham_twist deRham _)
  refine ⟨w - 2 * m, fun e => (h e).map (· + -(m : ℤ)), pure_of_twist arithmetic,
    fun e k => ⟨fun has => has.unique (weights e).of_twist, fun eq => eq ▸ (weights e).of_twist⟩,
    fun e e' k => congrArg _ (same e e' k), fun e e' ι k => ?_⟩
  simp only [symmetric e e' ι k, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun a _ => by ring

end FontaineMazurTheory.Weights
