import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Separated
open Filter Polynomial Weights.Field
open Weights.Examples (ofMatrix ofMatrix_apply ofMatrix_eq_one isContinuous_ofMatrix)
open Weights.Statement (NumberFieldGaloisGroup Place ResidueFieldSize IsFrobeniusAt IsInertiaAt IsLikeCohomology)

theorem exists_field {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (g : GalQ) (φ : NumberFieldGaloisGroup K →* H), Function.Surjective φ ∧ ∀ σ, (φ σ).1 = g * toQ K σ * g⁻¹ := by
  obtain ⟨K, _, e⟩ := Galois.exists_fixingSubgroup o
  obtain ⟨g, hg⟩ : ∃ g : GalQ, ∀ x : K, g (embed K x) = x := by
    have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
    have : IsAlgClosure K Qbar := ⟨inferInstance, this⟩
    let f := IsAlgClosure.equiv K (AlgebraicClosure K) Qbar
    refine ⟨AlgEquiv.ofRingEquiv (f := (closureEquiv K).symm.trans f.toRingEquiv) fun x => by simp, fun x => ?_⟩
    exact (congrArg f ((closureEquiv K).symm_apply_apply _)).trans (f.commutes x)
  have mem (τ) : g * τ * g⁻¹ ∈ H ↔ τ ∈ (toQ K).range := by
    rw [mem_range_toQ, ← e]
    refine forall_congr' fun x : K => ?_
    change g (τ (g.symm x)) = x ↔ _
    rw [← hg x, g.symm_apply_apply, g.injective.eq_iff]
  refine ⟨K, inferInstance, inferInstance, g,
    ((MulAut.conj g).toMonoidHom.comp (toQ K)).codRestrict H fun σ => (mem _).2 ⟨σ, rfl⟩, fun τ => ?_, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ := (mem (g⁻¹ * τ * g)).1 (by simp [mul_assoc])
  exact ⟨σ, Subtype.ext (by simp [hσ, mul_assoc])⟩

theorem conj_frobenius {K : Type} [Field K] [NumberField K] {u : Place K} {σ τ : NumberFieldGaloisGroup K} (h : IsFrobeniusAt u σ)
    (h' : IsFrobeniusAt u τ) : ∃ g, IsInertiaAt u (g * σ * g⁻¹ * τ⁻¹) := by
  obtain ⟨P, _, l, h⟩ := h
  obtain ⟨P', p, l', h'⟩ := h'
  obtain ⟨g, hg⟩ := exists_smul_mem_iff _ P P' l l'
  refine ⟨g, P', p, l', fun x => ?_⟩
  simpa [mul_smul, smul_sub] using sub_mem ((hg _).2 (h (g⁻¹ • τ⁻¹ • x))) (h' (τ⁻¹ • x))

theorem exists_system {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (φ : NumberFieldGaloisGroup K →* V.H) (Q : Place K → ℤ[X]) (S : Finset (Place K)), Function.Surjective φ ∧ Continuous φ ∧
    IsLikeCohomology (ofMatrix (V.ρ.comp φ)) Q S 1 ∧
    ∀ (v : AlgebraicPrime) σ, v.IsFrob (φ σ) → ∃ u, ResidueFieldSize u = v.p ∧ IsFrobeniusAt u σ := by
  obtain ⟨K, _, _, g, φ, surj, hφ⟩ := exists_field V.isOpen
  have cont : Continuous φ := continuous_induced_rng.2
    (((continuous_const.mul continuous_toQ).mul continuous_const).congr fun σ => (hφ σ).symm)
  have large := (tendsto_below (K := K)).eventually_ge_atTop V.p₀
  have unr (u : Place K) (hu : V.p₀ ≤ below u) (σ) (h : IsInertiaAt u σ) : V.ρ.comp φ σ = 1 := by
    obtain ⟨v, e, i⟩ := Galois.isInertia_of_place h
    have i := i.conj g
    rw [← hφ] at i
    exact (V.unramified ((g • v).isPrimeOver i.1) (hu.trans e.ge) i.toAbs).2
  choose F hF using exists_isFrobeniusAt (K := K)
  have weil (u : Place K) (hu : V.p₀ ≤ below u) : ∃ P : ℤ[X], (V.ρ.comp φ (F u)).charpoly = P.map (Int.castRingHom _) ∧
      ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = below u ^ resDegree u := by
    obtain ⟨v, e, h⟩ := (AlgebraicPrime.exists_pow_iff (below_prime u) _).1 (conj_aux (up_aux (hF u)) g)
    have p := e ▸ below_prime u
    rw [← hφ, placeNorm_eq_below_pow] at h
    exact V.weil (e ▸ v.isPrimeOver p) hu fun a ha => AlgebraicPrime.abs_lt_of_pow p h (pow_ne_zero _ (below_prime u).ne_zero) ha
  choose! Q h1 h2 using weil
  refine ⟨K, _, inferInstance, φ, Q, (eventually_cofinite.1 large).toFinset, surj, cont,
    ⟨⟨isContinuous_ofMatrix (V.continuous.comp cont), large.mono fun u hu σ h => ofMatrix_eq_one (unr u hu σ h)⟩,
      large.mono fun u hu σ h => ?_, fun u hu z hz => ?_⟩, fun v σ h => ?_⟩
  · obtain ⟨k, hk⟩ := conj_frobenius h (hF u)
    have := (V.ρ.comp φ).map_mul (k * σ * k⁻¹ * (F u)⁻¹) (F u)
    rw [unr u hu _ hk, one_mul, inv_mul_cancel_right] at this
    rw [ofMatrix_apply, Matrix.charpoly_toLin', ← h1 u hu, ← this, map_mul, Matrix.charpoly_mul_comm, ← map_mul,
      inv_mul_cancel_left]
  · rw [Nat.cast_one, ← Real.sqrt_eq_rpow, placeNorm_eq_below_pow, Nat.cast_pow, ← h2 u (by simpa using hu) z (mem_aroots.1 hz).2,
      Real.sqrt_sq (norm_nonneg _)]
  · exact Galois.place_of_isFrob (v := g⁻¹ • v) (by simpa [hφ, mul_assoc] using h.conj g⁻¹)

end ShtukaTheory.Abelian.Reference.Separated
