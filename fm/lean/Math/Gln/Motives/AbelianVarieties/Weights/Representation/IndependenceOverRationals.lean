import Gln.Motives.AbelianVarieties.Weights.Representation.IndependenceOfEll

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.Rep
open Weights.Statement Weights.Field Filter Polynomial Module NumberField

variable {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {K V : Type} [Field K] [NumberField K]
  [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]

theorem charpoly_frobenius {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V} {v : Place K} (u : ∀ σ, IsInertiaAt v σ → ρ σ = 1)
    {σ τ} (h : IsFrobeniusAt v σ) (h' : IsFrobeniusAt v τ) : (ρ σ).charpoly = (ρ τ).charpoly := by
  obtain ⟨P, _, l, h⟩ := h
  obtain ⟨P', p', l', h'⟩ := h'
  obtain ⟨g, hg⟩ := exists_smul_mem_iff _ P P' l l'
  have e := u (g * σ * g⁻¹ * τ⁻¹) ⟨P', p', l', fun x => by
    simpa [mul_smul, smul_sub] using P'.sub_mem ((hg _).2 (h (g⁻¹ • τ⁻¹ • x))) (h' (τ⁻¹ • x))⟩
  have e : ρ τ = ρ (g * σ) * ρ g⁻¹ := by rw [← map_mul, ← inv_mul_cancel_right (g * σ * g⁻¹) τ, map_mul, e, one_mul]
  let b := finBasis ℚ_[ℓ] V
  rw [← (ρ τ).charpoly_toMatrix b, e, LinearMap.toMatrix_mul, Matrix.charpoly_mul_comm, ← LinearMap.toMatrix_mul,
    ← map_mul, inv_mul_cancel_left, LinearMap.charpoly_toMatrix]

theorem exists_system {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V} (h : IsNumberFieldGaloisRepresentation ρ) {Q : Place K → ℤ[X]} {C : ℕ}
    (hQ : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → (ρ σ).charpoly = (Q v).map (Int.castRingHom _))
    (small : ∀ᶠ v in cofinite, ∀ i, |((Q v).coeff i : ℝ)| ≤ (ResidueFieldSize v : ℝ) ^ C) :
    ∃ (d : ℕ) (R : Reps ℓ K ℚ d), IsSystem (fun v => (Q v).map (Int.castRingHom ℚ)) R ∧
      ∀ ι, (R ι).character = (overClosure ρ).character := by
  let b := finBasis ℚ_[ℓ] V
  obtain ⟨R, hR⟩ : ∃ R : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin (finrank ℚ_[ℓ] V) → PadicAlgCl ℓ),
      ∀ σ, R σ = ((LinearMap.toMatrix b b (ρ σ)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).toLin' :=
    ⟨⟨⟨fun σ => ((LinearMap.toMatrix b b (ρ σ)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).toLin', by
      simp [End.one_eq_id]⟩, fun σ τ => by
      simp only [map_mul, LinearMap.toMatrix_mul, Matrix.map_mul, Matrix.toLin'_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨_, fun _ => R, ⟨fun _ => ⟨fun v l => l.continuous_on_pi.comp ?_, h.unramified.mono fun v h σ hσ => ?_⟩,
    fun ι => hQ.mono fun v h σ hσ => ?_, C, small.mono fun v h i => ⟨?_, fun e => by simpa using h i⟩⟩, fun _ => ?_⟩
  · simp only [hR, Matrix.toLin'_apply]
    refine .matrix_mulVec (.matrix_map (continuous_matrix fun i j => ?_) (continuous_algebraMap _ _)) continuous_const
    simp only [LinearMap.toMatrix_apply]
    exact h.continuous _ (b.coord i)
  · rw [← map_one R, hR, hR, h σ hσ, map_one ρ]
  · rw [hR, Matrix.charpoly_toLin', Matrix.charpoly_map, LinearMap.charpoly_toMatrix, h σ hσ, Polynomial.map_map, Polynomial.map_map,
      RingHom.ext_int (RingHom.comp _ _) (ι.comp (Int.castRingHom ℚ))]
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap (R := ℤ)
  · ext σ
    rw [character_overClosure, Representation.character, Representation.character, hR, Matrix.trace_toLin'_eq,
      LinearMap.trace_eq_matrix_trace _ b, AddMonoidHom.map_trace]

omit [FiniteDimensional ℚ_[ℓ] V] in
theorem isGaloisRepK_rat {ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V} (h : IsGaloisRep ρ) : IsNumberFieldGaloisRepresentation (K := ℚ) ρ :=
  ⟨h.continuous, (tendsto_below.eventually h.unramified).mono fun v h σ hσ =>
    h (below_prime v) σ ((isInertiaAt_rat v σ).1 hσ)⟩

theorem theoremF {p₀ : ℕ} (A : MostPrimesBoundEveryPrime ℓ p₀) (H : TraceSumTheorem ℓ) (H' : TraceSumTheorem ℓ')
    (D : Purity.WeightDecomposition ℓ) (D' : Purity.WeightDecomposition ℓ') : IndependenceOfEllOverRat ℓ ℓ' := by
  intro V V' _ _ _ _ _ _ ρ ρ' θ h h' sm same
  set d := finrank ℚ_[ℓ] V
  have ex : ∀ᶠ v : Place ℚ in cofinite, ∃ Q : ℤ[X],
      (∀ σ, IsFrobeniusAt v σ → (ρ σ).charpoly = Q.map (Int.castRingHom _)) ∧
      ∀ i, |(Q.coeff i : ℝ)| ≤ (ResidueFieldSize v : ℝ) ^ (⌈θ⌉₊ * d + 1) := by
    filter_upwards [tendsto_below.eventually h.unramified, (isGaloisRepK_rat h).unramified,
      tendsto_below.eventually_ge_atTop p₀, tendsto_below.eventually_ne_atTop ℓ,
      tendsto_below.eventually_ge_atTop (d.choose (d / 2))] with v u u' h0 hl big
    obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt v
    have p := below_prime v
    obtain ⟨Q, e, r⟩ := A V ρ θ h sm _ σ ⟨p, h0, hl, u p⟩ ((isFrobeniusAt_rat v σ).1 hσ)
    have m : Q.Monic := (Int.castRingHom ℚ_[ℓ]).injective_int.monic_map_iff.2 (e ▸ (ρ σ).charpoly_monic)
    have deg : Q.natDegree = d := by rw [← m.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e, LinearMap.charpoly_natDegree]
    have one : (1 : ℝ) ≤ below v := mod_cast p.one_le
    refine ⟨Q, fun τ hτ => (charpoly_frobenius u' hτ hσ).trans e, fun i => ?_⟩
    have := coeff_bdd_of_roots_le (B := (below v : ℝ) ^ ⌈θ⌉₊) (algebraMap ℤ ℂ) m (IsAlgClosed.splits _) deg.le
      (fun z hz => (r z (mem_aroots'.1 hz).2).trans
        ((Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil θ)).trans (Real.rpow_natCast _ _).le)) i
    rw [max_eq_left (one_le_pow₀ one), Polynomial.coeff_map, eq_intCast, Complex.norm_intCast] at this
    rw [placeNorm_rat_eq_below, pow_succ, pow_mul]
    exact this.trans (by gcongr)
  obtain ⟨Q, hQ⟩ := ex.choice
  obtain ⟨hQ, small⟩ := eventually_and.1 hQ
  obtain ⟨_, R, s, e⟩ := exists_system (isGaloisRepK_rat h) hQ small
  obtain ⟨_, R', s', e'⟩ := exists_system (isGaloisRepK_rat h') (Q := Q) (by
    filter_upwards [hQ, tendsto_below.eventually same] with v hQ same σ hσ
    obtain ⟨P, e, e'⟩ := same (below_prime v) σ ((isFrobeniusAt_rat v σ).1 hσ)
    have : P = (Q v).map (Int.castRingHom ℚ) := map_injective _ (Rat.castHom ℚ_[ℓ]).injective (by
      rw [← e, hQ σ hσ, Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)])
    exact e'.trans (by rw [this, Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)])) small
  have := sameCoeffs (Rat.castHom _) (Rat.castHom _) H H' D D' s s'
  rw [e, e'] at this
  exact this.alike

end Weights.Rep
