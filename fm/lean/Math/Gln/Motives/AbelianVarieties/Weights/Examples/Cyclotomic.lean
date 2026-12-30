import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.Examples
open Weights.Statement NumberField Filter Polynomial Topology

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

def cyc : AbsoluteGaloisGroupOfRationals →* ℤ_[ℓ] :=
  (Units.coeHom _).comp ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp (MulSemiringAction.toRingAut AbsoluteGaloisGroupOfRationals _))

theorem coe_cyc (σ : AbsoluteGaloisGroupOfRationals) : (cyc ℓ σ : ℚ_[ℓ]) = χ ℓ σ := rfl

theorem eq_of_sub_mem {S : Type} [CommRing S] [IsDomain S] {P : Ideal S} {x y : S} {m : ℕ}
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hm : (m : S) ∉ P) (h : x - y ∈ P) : x = y := by
  have h1 := geom_sum₂_mul x y m
  rw [hx, hy, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h1 => hm ?_
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 := congr(Ideal.Quotient.mk P $h1)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  rw [(((IsUnit.of_pow_eq_one hy m0).map _).pow _).mul_left_eq_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)

variable {ℓ} in
theorem cyc_eq {p e : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} {P : Ideal (𝓞 (AlgebraicClosure ℚ))}
    (hP : P.IsPrime) (hpP : ↑p ∈ P) (h : ∀ x, σ • x - x ^ e ∈ P) : cyc ℓ σ = e := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have pos := hℓ.out.pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (ℓ ^ n)
  let z : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, hζ.isIntegral (by positivity)⟩
  have hz : z ^ ℓ ^ n = 1 := RingOfIntegers.ext hζ.1
  have hn : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) ∉ P := fun hn =>
    ne (eq_of_mem hP hp hℓ.out hpP (hP.mem_of_pow_mem n (by simpa using hn)))
  have h1 : σ ζ = ζ ^ e := RingOfIntegers.ext_iff.1 (eq_of_sub_mem
    (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) hn (h z))
  have h3 : σ ζ = ζ ^ ((cyc ℓ σ).toZModPow n).val := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.1
  have h4 := ((hζ.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq).1 (h3.symm.trans h1)
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h4
  simpa using h4

variable {ℓ} in
theorem cyc_frobenius {p : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p σ) : cyc ℓ σ = p := by
  obtain ⟨P, hP, hpP, h⟩ := h
  exact cyc_eq hp ne hP hpP h

variable {ℓ} in
theorem cyc_inertia {p : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} (h : IsInertia p σ) : cyc ℓ σ = 1 := by
  obtain ⟨P, hP, hpP, h⟩ := h
  simpa using cyc_eq (e := 1) hp ne hP hpP (by simpa using h)

def cycRep (k : ℕ) : AbsoluteGaloisGroupOfRationals →* Matrix (Fin 1) (Fin 1) ℚ_[ℓ] :=
  ((Matrix.scalar (Fin 1)).comp PadicInt.Coe.ringHom).toMonoidHom.comp (cyc ℓ ^ k)

theorem cycRep_apply (k σ) : cycRep ℓ k σ = Matrix.diagonal fun _ => (cyc ℓ σ : ℚ_[ℓ]) ^ k := rfl

theorem isExample_cycRep (k : ℕ) : IsExample (2 * k) (fun p => X - C ((p : ℤ) ^ k)) (cycRep ℓ k) where
  continuous := by
    have : Continuous (cyc ℓ) := Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ))
    exact Continuous.matrix_diagonal (continuous_pi fun _ => (continuous_subtype_val.comp this).pow k)
  unramified := (eventually_ne_atTop ℓ).mono fun p ne hp σ hσ => by simp [cycRep_apply, cyc_inertia hp ne hσ]
  charpoly := (eventually_ne_atTop ℓ).mono fun p ne hp σ hσ => by
    simp [cycRep_apply, cyc_frobenius hp ne hσ, Matrix.charpoly_diagonal]
  monic _ := monic_X_sub_C _
  degree _ := natDegree_X_sub_C _
  pure := .of_forall fun p _ z hz => by
    rw [Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.mem_singleton] at hz
    simp [hz]

theorem hasEuler_zeta {z : ℂ} (h : 1 < z.re) : HasEuler (K := ℚ) (fun _ => {1}) ∅ z (riemannZeta z) := by
  have := (((Equiv.subtypeUnivEquiv Finset.notMem_empty).trans prime).hasProd_iff).2
    (riemannZeta_eulerProduct_hasProd h)
  exact this.congr_fun fun v => by simp [placeNorm_rat_eq_prime₂]

theorem meromorphic_completed : Meromorphic completedRiemannZeta := fun z => by
  have := (differentiable_completedZeta₀.analyticAt z).meromorphicAt
  rw [funext completedRiemannZeta_eq]
  fun_prop

theorem isCompleted_zeta : IsCompleted (K := ℚ) (fun _ => {1}) completedRiemannZeta := by
  refine ⟨meromorphic_completed, ∅, _, 1, Complex.differentiable_Gammaℝ_inv, fun z hz => ?_⟩
  rw [inv_mul_eq_div, ← riemannZeta_def_of_ne_zero (Complex.ne_zero_of_one_lt_re hz)]
  exact hasEuler_zeta hz

theorem isCuspidal_zeta : IsCuspidal (K := ℚ) 1 0 (fun _ => {1}) completedRiemannZeta where
  central := by simp
  rankinSelberg := by
    refine ⟨∅, riemannZeta, 1, 1, fun z hz => (differentiableAt_riemannZeta ?_).differentiableWithinAt,
      fun z hz => by simpa using hasEuler_zeta hz, one_ne_zero, ?_⟩
    · rintro rfl; simp at hz
    have : Tendsto (fun t : ℝ => (1 + t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht.ne'⟩
    exact (riemannZeta_residue_one.comp this).congr fun t => by simp
  completed := isCompleted_zeta
  equation := ⟨completedRiemannZeta, fun _ => 1, by simpa using isCompleted_zeta, by fun_prop, by simp,
    .of_forall fun z => by simp [completedRiemannZeta_one_sub]⟩

theorem riemannHypothesis (T : CuspFormTheorem ℓ) : RiemannHypothesis := fun s zero triv ne => by
  have r : (fun v => rootsIn (Rat.castHom ℂ) (polys (fun p => X - C ((p : ℤ) ^ 0)) v)) = fun _ => {1} := by
    ext1 v
    rw [rootsIn, map_polys, Polynomial.map_sub, map_X, map_C, roots_X_sub_C]
    simp
  have h := (T ℚ ℚ 1 0 _ _ (Rat.castHom ℂ) _ one_pos (isExample_cycRep ℓ 0).isSystem (r ▸ isCuspidal_zeta)).2.2 s
  have s0 : s ≠ 0 := by rintro rfl; simp [riemannZeta_zero] at zero
  rw [riemannZeta_def_of_ne_zero s0, div_eq_zero_iff, Complex.Gammaℝ_eq_zero_iff] at zero
  rcases zero with zero | ⟨_ | n, rfl⟩
  · simpa using h ((tendsto_zero_iff_meromorphicOrderAt_pos (meromorphic_completed s)).1
      (zero ▸ (differentiableAt_completedZeta s0 ne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  · simp at s0
  · exact (triv ⟨n, by simp⟩).elim

end Weights.Examples
